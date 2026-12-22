module test.build;

import std.format : format;
import std.path : buildPath;
import std.process : executeShell;
import test.helper;

@("forward DFLAGS when building an ELL compiler")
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

@("generate an ELL compiler without building it")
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
