module test.build;

import std.format : format;
import std.path : buildPath;
import std.process : executeShell;
import test.helper;

@("generate a compiler without building it")
unittest
{
    import std.file : exists;

    with (sandbox)
    {
        const command = format!"%s --generate --output-directory %s %s"(
            gamma, directory, buildPath("example", "abc.eag"));
        const result = executeShell(command, ["DFLAGS": "-gamma-invalid-compiler-option"]);

        result.shouldPass;
        assert(buildPath(directory, "dub.json").exists);
    }
}

@("forward DFLAGS when building a compiler")
unittest
{
    with (sandbox)
    {
        const flag = "-gamma-invalid-compiler-option";
        const command = format!"%s --output-directory %s %s"(
            gamma, directory, buildPath("example", "abc.eag"));
        const result = executeShell(command, ["DFLAGS": flag]);

        result.shouldFailWith(flag);
    }
}

@("generated compiler handles help and multiple input files")
unittest
{
    with (sandbox)
    {
        run!"%s --sweep %s --output-directory %s"(
            gamma, buildPath("example", "hello-world.eag"), directory).shouldPass;
        run!"cd %s && %s --help"(directory, dotSlash("S")).shouldPassWith("Usage:", "Compile each file");
        run!"cd %s && %s --unknown"(directory, dotSlash("S")).shouldFailWith("Unrecognized option");
        run!"cd %s && touch empty1 empty2 && %s empty1 empty2"(directory, dotSlash("S"))
            .shouldPassWith("Hello World![\\s\\S]*Hello World!");
    }
}
