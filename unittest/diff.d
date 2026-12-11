module diff;

/**
 * Writes a line diff, marking removed lines with '-' and added lines with '+'.
 * Unchanged lines are prefixed with a space. Each output line ends with a newline.
 */
void diff(Writer)(ref Writer writer, string expected, string actual)
{
    import std.range : back, empty, front, popBack, popFront;
    import std.string : split;

    void writeLine(char marker, string line)
    {
        import std.range : put;

        writer.put(marker);
        writer.put(line);
        writer.put('\n');
    }

    void writeChanges(const(string)[] before, const(string)[] after)
    {
        import std.algorithm.comparison : EditOp, levenshteinDistanceAndPath;

        // For better alignment, consider the customizable path costs in
        // https://github.com/funkwerk-mobility/dshould/blob/master/src/dshould/stringcmp.d
        const path = levenshteinDistanceAndPath(before, after)[1];
        size_t beforeIndex = 0;
        size_t afterIndex = 0;

        size_t pathIndex = 0;

        while (pathIndex < path.length)
        {
            if (pathIndex + 1 < path.length && path[pathIndex] == EditOp.substitute
                && path[pathIndex + 1] == EditOp.substitute)
            {
                if (before[beforeIndex + 1] == after[afterIndex])
                {
                    writeLine('-', before[beforeIndex++]);
                    writeLine(' ', before[beforeIndex++]);
                    ++afterIndex;
                    writeLine('+', after[afterIndex++]);
                    pathIndex += 2;
                    continue;
                }
                if (before[beforeIndex] == after[afterIndex + 1])
                {
                    writeLine('+', after[afterIndex++]);
                    writeLine(' ', before[beforeIndex++]);
                    ++afterIndex;
                    writeLine('-', before[beforeIndex++]);
                    pathIndex += 2;
                    continue;
                }
            }

            final switch (path[pathIndex++])
            {
                case EditOp.none:
                    writeLine(' ', before[beforeIndex++]);
                    ++afterIndex;
                    break;
                case EditOp.substitute:
                    writeLine('-', before[beforeIndex++]);
                    writeLine('+', after[afterIndex++]);
                    break;
                case EditOp.remove:
                    writeLine('-', before[beforeIndex++]);
                    break;
                case EditOp.insert:
                    writeLine('+', after[afterIndex++]);
                    break;
            }
        }
    }

    const originalBefore = expected.split("\n");
    const originalAfter = actual.split("\n");
    const(string)[] before = originalBefore;
    const(string)[] after = originalAfter;
    size_t commonPrefixLength = 0;
    size_t commonSuffixLength = 0;

    while (!before.empty && !after.empty && before.front == after.front)
    {
        before.popFront;
        after.popFront;
        ++commonPrefixLength;
    }
    while (!before.empty && !after.empty && before.back == after.back)
    {
        before.popBack;
        after.popBack;
        ++commonSuffixLength;
    }

    foreach (line; originalBefore[0 .. commonPrefixLength])
        writeLine(' ', line);
    writeChanges(before, after);
    foreach (line; originalBefore[$ - commonSuffixLength .. $])
        writeLine(' ', line);
}

@("diff compares single lines")
unittest
{
    import std.array : appender, join;

    const before = "before";
    const after = "after";
    auto writer = appender!string;

    diff(writer, before, after);

    const actual = writer.data;
    const expected = [
        "-before",
        "+after",
        "",
    ].join("\n");

    assert(actual == expected);
}

@("diff compares empty text")
unittest
{
    import std.array : appender;

    const before = "";
    const after = "";
    auto writer = appender!string;

    diff(writer, before, after);

    const actual = writer.data;
    const expected = "";

    assert(actual == expected);
}

@("diff inserts a line into empty text")
unittest
{
    import std.array : appender, join;

    const before = "";
    const after = "a";
    auto writer = appender!string;

    diff(writer, before, after);

    const actual = writer.data;
    const expected = [
        "+a",
        "",
    ].join("\n");

    assert(actual == expected);
}

@("diff removes all lines including a blank line")
unittest
{
    import std.array : appender, join;

    const before = [
        "a",
        "",
        "c",
    ].join("\n");
    const after = "";
    auto writer = appender!string;

    diff(writer, before, after);

    const actual = writer.data;
    const expected = [
        "-a",
        "-",
        "-c",
        "",
    ].join("\n");

    assert(actual == expected);
}

@("diff preserves trailing newlines")
unittest
{
    import std.array : appender, join;

    const before = [
        "a",
        "",
    ].join("\n");
    const after = "a";
    auto writer = appender!string;

    diff(writer, before, after);

    const actual = writer.data;
    const expected = [
        " a",
        "-",
        "",
    ].join("\n");

    assert(actual == expected);
}

@("diff preserves a shifted line between matching prefix and suffix")
unittest
{
    import std.array : appender, join;

    const before = [
        "prefix",
        "a",
        "b",
        "suffix",
    ].join("\n");
    const after = [
        "prefix",
        "b",
        "c",
        "suffix",
    ].join("\n");
    auto writer = appender!string;

    diff(writer, before, after);

    const actual = writer.data;
    const expected = [
        " prefix",
        "-a",
        " b",
        "+c",
        " suffix",
        "",
    ].join("\n");

    assert(actual == expected);
}

@("diff inserts a line between matching lines")
unittest
{
    import std.array : appender, join;

    const before = [
        "prefix",
        "suffix",
    ].join("\n");
    const after = [
        "prefix",
        "a",
        "suffix",
    ].join("\n");
    auto writer = appender!string;

    diff(writer, before, after);

    const actual = writer.data;
    const expected = [
        " prefix",
        "+a",
        " suffix",
        "",
    ].join("\n");

    assert(actual == expected);
}

@("diff inserts lines on both sides of a matching line")
unittest
{
    import std.array : appender, join;

    const before = "b";
    const after = [
        "a",
        "b",
        "c",
    ].join("\n");
    auto writer = appender!string;

    diff(writer, before, after);

    const actual = writer.data;
    const expected = [
        "+a",
        " b",
        "+c",
        "",
    ].join("\n");

    assert(actual == expected);
}

@("diff preserves a matching line between substitutions")
unittest
{
    import std.array : appender, join;

    const before = [
        "a",
        "b",
        "c",
    ].join("\n");
    const after = [
        "c",
        "b",
        "a",
    ].join("\n");
    auto writer = appender!string;

    diff(writer, before, after);

    const actual = writer.data;
    const expected = [
        "-a",
        "+c",
        " b",
        "-c",
        "+a",
        "",
    ].join("\n");

    assert(actual == expected);
}

@("diff preserves a line shifted in the other direction")
unittest
{
    import std.array : appender, join;

    const before = [
        "b",
        "c",
    ].join("\n");
    const after = [
        "a",
        "b",
    ].join("\n");
    auto writer = appender!string;

    diff(writer, before, after);

    const actual = writer.data;
    const expected = [
        "+a",
        " b",
        "-c",
        "",
    ].join("\n");

    assert(actual == expected);
}
