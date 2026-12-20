module gamma.parsgen.ell1.TokenSet;

import std.algorithm : canFind;

package bool merge(ref int[] target, const int[] source)
{
    const oldLength = target.length;

    foreach (token; source)
        if (!target.canFind(token))
            target ~= token;
    return target.length != oldLength;
}

package int[] unionTokens(const int[] lhs, const int[] rhs)
{
    import std.algorithm : sort;

    auto tokens = lhs.dup;

    cast(void) merge(tokens, rhs);
    tokens.sort;
    return tokens;
}
