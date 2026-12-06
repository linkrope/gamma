module gamma.grammar.hyper.GrammarNotationParser;

import gamma.grammar.TestGrammarBuilder : GrammarSetupException;

bool isNonterminal(string name)
{
    return name.length && ((name[0] >= 'A' && name[0] <= 'Z') || name[0] == '_');
}

struct GrammarNotationParser
{
    string text;
    string context;
    size_t offset;

    void skip()
    {
        import std.ascii : isWhite;

        while (this.offset < this.text.length && this.text[this.offset].isWhite)
            ++this.offset;
    }

    bool done()
    {
        skip;
        return this.offset == this.text.length;
    }

    bool take(char token)
    {
        skip;
        if (this.offset < this.text.length && this.text[this.offset] == token)
        {
            ++this.offset;
            return true;
        }
        return false;
    }

    void expect(char token)
    {
        import std.format : format;

        if (!take(token))
            fail(format!"expected '%s'"(token));
    }

    string name()
    {
        import std.ascii : isAlpha, isAlphaNum, isDigit;

        skip;

        const start = this.offset;

        if (this.offset < this.text.length && this.text[this.offset] == '_')
        {
            ++this.offset;
            while (this.offset < this.text.length && this.text[this.offset].isDigit)
                ++this.offset;
            if (this.offset == start + 1)
                fail("expected digits after '_'");
        }
        else
        {
            if (this.offset == this.text.length || !this.text[this.offset].isAlpha)
                fail("expected a name");
            ++this.offset;
            while (this.offset < this.text.length && this.text[this.offset].isAlphaNum)
                ++this.offset;
        }
        return this.text[start .. this.offset];
    }

    void finish()
    {
        if (!done)
            fail("unexpected input");
    }

    void fail(string reason)
    {
        import std.format : format;

        throw new GrammarSetupException(format!"%s, column %s in '%s': %s"(
                this.context, this.offset + 1, this.text, reason));
    }
}
