module test.lexer;

import std.file : write;
import std.path : buildPath;
import test.helper;

@("report unknown character in generated ELL lexer")
unittest
{
    with (sandbox)
    {
        const grammar = `
            S = .

            S <+ : S>: ['a'].
            `;
        const fileName = buildPath(directory, "unknown-character.eag");

        write(fileName, grammar);
        run!"%s --space %s --output-directory %s"(gamma, fileName, directory)
            .shouldPassWith("S grammar is SLAG");
        write(buildPath(directory, "input"), "\u0081");
        run!"cd %s && %s input"(directory, dotSlash("S"))
            .shouldFailWith("^error: syntax error,");
    }
}
