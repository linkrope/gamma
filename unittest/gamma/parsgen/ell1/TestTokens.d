module gamma.parsgen.ell1.TestTokens;

import gamma.grammar.Grammar : Grammar;

/**
 * Returns the grammar terminal corresponding to a user token number.
 */
package auto terminalForToken(Grammar grammar, size_t tokenNumber)
{
    import gamma.lexgen.Token : firstUserToken;

    return grammar.terminal(tokenNumber - firstUserToken);
}
