module set;

/**
 * An unordered set backed by an associative array.
 * Assignment and parameter passing share any existing membership storage.
 * A default-initialized set allocates its storage on the first insertion.
 */
public struct Set(Key)
{
    private bool[Key] entries;

    /// Copies membership storage. Reference keys retain their original identities.
    public Set dup() const
    {
        return Set(this.entries.dup);
    }

    public void add(Key key)
    {
        this.entries[key] = true;
    }

    public void remove(Key key)
    {
        this.entries.remove(key);
    }

    public bool opBinaryRight(string op : "in")(Key key) const
    {
        return (key in this.entries) !is null;
    }

    public bool empty() const
    {
        return this.entries.length == 0;
    }

    /**
     * Iterates over keys by value in unspecified order.
     * Adding or removing keys invalidates the range.
     */
    public auto byKey()
    {
        import std.algorithm : map;

        return this.entries.byKey.map!"a";
    }
}

@("add, remove, and test membership")
unittest
{
    Set!string keys;

    assert("first" !in keys);

    keys.remove("first");
    keys.add("first");
    keys.add("first");
    keys.add("second");

    assert("first" in keys);

    keys.remove("first");

    assert("first" !in keys);

    keys.remove("first");

    assert("second" in keys);
}

@("iterate keys by value and test emptiness")
unittest
{
    import std.algorithm : equal, sort;
    import std.array : array;

    Set!string keys;

    assert(keys.empty);
    assert(keys.byKey.empty);

    keys.add("first");
    keys.add("second");
    keys.add("first");

    static assert(!__traits(compiles, keys.byKey.front = "changed"));
    assert(!keys.empty);
    assert(keys.byKey.array.sort.equal(["first", "second"]));

    keys.remove("first");
    keys.remove("second");

    assert(keys.empty);
}

@("a value parameter shares membership storage")
unittest
{
    void removeFirst(Set!string keys)
    {
        keys.remove("first");
    }

    Set!string keys;

    keys.add("first");
    removeFirst(keys);

    assert("first" !in keys);
}

@("dup copies membership storage independently")
unittest
{
    Set!string keys;

    keys.add("first");

    const original = keys;
    auto copy = original.dup;

    assert("first" in copy);

    keys.remove("first");

    assert("first" in copy);

    copy.add("second");

    assert("second" !in keys);
}
