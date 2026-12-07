//===- ExtAPI.cpp -- External functions -----------------------------------------//
//
//                     SVF: Static Value-Flow Analysis
//
// Copyright (C) <2013-2017>  <Yulei Sui>
//

// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU Affero General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.

// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU Affero General Public License for more details.

// You should have received a copy of the GNU Affero General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.
//
//===----------------------------------------------------------------------===//

/*
 * ExtAPI.cpp
 *
 *  Created on: July 1, 2022
 *      Author: Shuangxiang Kan
 */

#include "Util/ExtAPI.h"
#include "Util/SVFUtil.h"
#include "Util/Options.h"
#include "Util/config.h"
#include "SVFValues/SVFVariables.h"
#include "Graphs/ICFGNode.h"
#include <unordered_map>
#include <unordered_set>
#include <algorithm>
#include <ostream>

using namespace SVF;

ExtAPI* ExtAPI::extOp = nullptr;
std::string ExtAPI::extBcPath = "";

ExtAPI* ExtAPI::getExtAPI()
{
    if (extOp == nullptr)
    {
        extOp = new ExtAPI;
    }
    return extOp;
}

void ExtAPI::destory()
{
    if (extOp != nullptr)
    {
        delete extOp;
        extOp = nullptr;
    }
}

// Set extapi.bc file path
bool ExtAPI::setExtBcPath(const std::string& path)
{
    if (!path.empty() && SVFUtil::fileExists(path))
    {
        extBcPath = path;
        return true;
    }
    return false;
}

// Get extapi.bc file path from SVF_DIR or npm installation
static std::string getFilePath(const std::string& path)
{
    std::string bcFilePath;

    if (path == "SVF_DIR")
    {
        const char* svfdir = getenv("SVF_DIR");
        if (!svfdir)
            return "";

        bcFilePath = svfdir;

        if (!bcFilePath.empty() && bcFilePath.back() != '/')
            bcFilePath.push_back('/');

        bcFilePath.append(SVF_BUILD_TYPE "-build/lib/extapi.bc");
    }
    else if (path == "npm root")
    {
        // Check npm exists before calling `npm root`.
        // If npm is missing, this command returns empty.
        bcFilePath = SVFUtil::getStdoutFromCommand(
                         "command -v npm >/dev/null 2>&1 && npm root"
                     );

        if (bcFilePath.empty())
            return "";

        if (!bcFilePath.empty() && bcFilePath.back() != '/')
            bcFilePath.push_back('/');

        bcFilePath.append("SVF/lib/extapi.bc");
    }

    return bcFilePath;
}

// Get extapi.bc path
std::string ExtAPI::getExtBcPath()
{
    // Try to locate extapi.bc in the following order:
    // 1. If setExtBcPath() has been called, use that path.
    // 2. If the command line argument -extapi=path/to/extapi.bc is provided, use that path.
    // 3. If SVF is being developed and used directly from a build directory, try the build dir (SVF_BUILD_DIR).
    // 4. If the SVF_DIR environment variable is set, try $SVF_DIR with the standard relative path.
    // 5. If installed via npm, use `npm root` and append the standard relative path.
    // 6. As a last resort, use the directory of the loaded libSVFCore.so (or .dylib) and append extapi.bc.

    std::vector<std::string> candidatePaths;

    // 1. Use path set by setExtBcPath()
    if (!extBcPath.empty())
        return extBcPath;

    // 2. Use command line argument -extapi=...
    if (setExtBcPath(Options::ExtAPIPath()))
    {
        return extBcPath;
    }
    else
    {
        candidatePaths.push_back(Options::ExtAPIPath());
    }

    // 3. SVF developer: try build directory (SVF_BUILD_DIR)
    if (setExtBcPath(SVF_BUILD_DIR "/lib/extapi.bc"))
    {
        return extBcPath;
    }
    else
    {
        candidatePaths.push_back(SVF_BUILD_DIR "/lib/extapi.bc");
    }

    // 4. Use $SVF_DIR environment variable + standard relative path
    if (setExtBcPath(getFilePath("SVF_DIR")))
    {
        return extBcPath;
    }
    else
    {
        candidatePaths.push_back(getFilePath("SVF_DIR"));
    }

    // 5. Use npm root + standard relative path (for npm installations)
    std::string npmPath = getFilePath("npm root");
    if (setExtBcPath(npmPath))
    {
        return extBcPath;
    }
    else
    {
        candidatePaths.push_back(npmPath.empty() ? "npm root unavailable" : npmPath);
    }

    // 6. Use the directory of the loaded libSVFCore.so/.dylib + extapi.bc
    std::string soPath = SVFUtil::getCurrentSOPath();
    if (!soPath.empty())
    {
        std::string dir = soPath.substr(0, soPath.find_last_of('/'));
        std::string candidate = dir + "/extapi.bc";
        if (setExtBcPath(candidate))
        {
            return extBcPath;
        }
        else
        {
            candidatePaths.push_back(candidate);
        }
    }

    // If all candidate paths failed, print error and suggestions
    SVFUtil::errs() << "ERROR: Failed to locate \"extapi.bc\". Tried the following candidate paths:" << std::endl;
    for (const auto& path : candidatePaths)
    {
        SVFUtil::errs() << "    " << path << std::endl;
    }
    SVFUtil::errs() << "To override the default locations for \"extapi.bc\", you can:" << std::endl
                    << "\t1. Use the command line argument \"-extapi=path/to/extapi.bc\"" << std::endl
                    << "\t2. Use the \"setExtBcPath()\" function *BEFORE* calling \"buildSVFModule()\"" << std::endl
                    << "\t3. Override the paths in \"include/SVF/Util/config.h\" (WARNING: will be overwritten "
                    << "when rebuilding SVF (generated by CMakeLists.txt))" << std::endl;
    abort();
}


void ExtAPI::setExtFuncAnnotations(const FunObjVar* fun, const std::vector<std::string>& funcAnnotations)
{
    assert(fun && "Null FunObjVar* pointer");
    funObjVar2Annotations[fun] = funcAnnotations;
}

bool ExtAPI::hasExtFuncAnnotation(const FunObjVar *fun, const std::string &funcAnnotation)
{
    assert(fun && "Null FunObjVar* pointer");
    auto it = funObjVar2Annotations.find(fun);
    if (it != funObjVar2Annotations.end())
    {
        for (const std::string& annotation : it->second)
            if (annotation.find(funcAnnotation) != std::string::npos)
                return true;
    }
    return false;
}


std::string ExtAPI::getExtFuncAnnotation(const FunObjVar* fun, const std::string& funcAnnotation)
{
    assert(fun && "Null FunObjVar* pointer");
    auto it = funObjVar2Annotations.find(fun);
    if (it != funObjVar2Annotations.end())
    {
        for (const std::string& annotation : it->second)
            if (annotation.find(funcAnnotation) != std::string::npos)
                return annotation;
    }
    return "";
}

const std::vector<std::string>& ExtAPI::getExtFuncAnnotations(const FunObjVar* fun)
{
    assert(fun && "Null FunObjVar* pointer");
    auto it = funObjVar2Annotations.find(fun);
    if (it != funObjVar2Annotations.end())
        return it->second;
    return funObjVar2Annotations[fun];
}

bool ExtAPI::is_memcpy(const FunObjVar *F)
{
    return F &&
           (hasExtFuncAnnotation(F, "MEMCPY") ||  hasExtFuncAnnotation(F, "STRCPY")
            || hasExtFuncAnnotation(F, "STRCAT"));
}

bool ExtAPI::is_memset(const FunObjVar *F)
{
    return F && hasExtFuncAnnotation(F, "MEMSET");
}

bool ExtAPI::is_alloc(const FunObjVar* F)
{
    return F && hasExtFuncAnnotation(F, "ALLOC_HEAP_RET");
}

// Does (F) allocate a new object and assign it to one of its arguments?
bool ExtAPI::is_arg_alloc(const FunObjVar* F)
{
    return F && hasExtFuncAnnotation(F, "ALLOC_HEAP_ARG");
}

bool ExtAPI::is_alloc_stack_ret(const FunObjVar* F)
{
    return F && hasExtFuncAnnotation(F, "ALLOC_STACK_RET");
}

// Get the position of argument which holds the new object
s32_t ExtAPI::get_alloc_arg_pos(const FunObjVar* F)
{
    std::string allocArg = getExtFuncAnnotation(F, "ALLOC_HEAP_ARG");
    assert(!allocArg.empty() && "Not an alloc call via argument or incorrect extern function annotation!");

    std::string number;
    for (char c : allocArg)
    {
        if (isdigit(c))
            number.push_back(c);
    }
    assert(!number.empty() && "Incorrect naming convention for svf external functions(ALLOC_HEAP_ARG + number)?");
    return std::stoi(number);
}

// Does (F) reallocate a new object?
bool ExtAPI::is_realloc(const FunObjVar* F)
{
    return F && hasExtFuncAnnotation(F, "REALLOC_HEAP_RET");
}
bool ExtAPI::is_ext(const FunObjVar *F)
{
    assert(F && "Null FunObjVar* pointer");
    if (F->isDeclaration() || F->isIntrinsic())
        return true;
    else if (hasExtFuncAnnotation(F, "OVERWRITE") && getExtFuncAnnotations(F).size() == 1)
        return false;
    else
        return !getExtFuncAnnotations(F).empty();
}

// ===----------------------------------------------------------------------===//
//  Writes of external calls without a write model (Room #2249/#2253/#2260)
// ===----------------------------------------------------------------------===//


namespace
{
using Rule = ExternalArgWrite::Rule;

struct WriteSpec
{
    u32_t arg;
    Rule rule;
    s32_t size = -1;
    s32_t count = -1;
};

constexpr ExternalArgWrite::Rule W = ExternalArgWrite::Whole;
constexpr ExternalArgWrite::Rule B = ExternalArgWrite::Bounded;
constexpr ExternalArgWrite::Rule N = ExternalArgWrite::Nested;
constexpr ExternalArgWrite::Rule AO = ExternalArgWrite::AliasOut;
constexpr s32_t NEW = ExternalArgWrite::MayBeNew;
constexpr s32_t NUL = ExternalArgWrite::MayBeNull;
constexpr s32_t SELF = ExternalArgWrite::Self;
constexpr s32_t WRS = ExternalArgWrite::WritesSource;

/// Functions whose written arguments are listed; every other pointer
/// argument is read only. Reviewed against the C library contracts.
const std::unordered_map<std::string, std::vector<WriteSpec>>& namedWrites()
{
    static const std::unordered_map<std::string, std::vector<WriteSpec>> table = {
        // Input into a caller buffer, bounded by a size argument.
        {"recv", {{1, B, 2}}},
        {"recvfrom", {{1, B, 2}, {4, W}, {5, W}}},
        {"read", {{1, B, 2}}},
        {"pread", {{1, B, 2}}},
        {"fread", {{0, B, 1, 2}, {3, W}}},
        {"fgets", {{0, B, 1}, {2, W}}},
        {"gzgets", {{1, B, 2}}},
        {"gzread", {{1, B, 2}}},
        {"readlink", {{1, B, 2}}},
        {"getcwd", {{0, B, 1}}},
        {"strerror_r", {{1, B, 2}}},
        {"snprintf", {{0, B, 1}}},
        {"vsnprintf", {{0, B, 1}}},
        {"strftime", {{0, B, 1}}},
        {"inet_ntop", {{2, B, 3}}},
        {"getmntent_r", {{1, W}, {2, B, 3}}},
        {"getpwnam_r", {{1, W}, {2, B, 3}, {4, W}}},
        {"getpwuid_r", {{1, W}, {2, B, 3}, {4, W}}},
        {"getgrnam_r", {{1, W}, {2, B, 3}, {4, W}}},
        {"getgrgid_r", {{1, W}, {2, B, 3}, {4, W}}},
        {"regerror", {{2, B, 3}}},
        {"mbstowcs", {{0, W}}},
        {"wcstombs", {{0, B, 2}}},
        // Unbounded or whole-object writes.
        {"gets", {{0, W}}},
        {"sprintf", {{0, W}}},
        {"vsprintf", {{0, W}}},
        {"getline", {{0, AO, -1, NEW | SELF | WRS}, {1, W}, {2, W}}},
        {"getdelim", {{0, AO, -1, NEW | SELF | WRS}, {1, W}, {3, W}}},
        {"getaddrinfo", {{3, W}}},
        {"stat", {{1, W}}},
        {"lstat", {{1, W}}},
        {"fstat", {{1, W}}},
        {"fstatat", {{2, W}}},
        {"statfs", {{1, W}}},
        {"fstatfs", {{1, W}}},
        {"statvfs", {{1, W}}},
        {"time", {{0, W}}},
        {"gettimeofday", {{0, W}, {1, W}}},
        {"clock_gettime", {{1, W}}},
        {"times", {{0, W}}},
        {"uname", {{0, W}}},
        {"getrlimit", {{1, W}}},
        {"getrusage", {{1, W}}},
        {"strtol", {{1, AO, 0}}},
        {"strtoul", {{1, AO, 0}}},
        {"strtoll", {{1, AO, 0}}},
        {"strtoull", {{1, AO, 0}}},
        {"strtoimax", {{1, AO, 0}}},
        {"strtoumax", {{1, AO, 0}}},
        {"strtod", {{1, AO, 0}}},
        {"strtod_l", {{1, AO, 0}}},
        {"strtof_l", {{1, AO, 0}}},
        {"wcstol", {{1, AO, 0}}},
        {"wcstoul", {{1, AO, 0}}},
        {"strtof", {{1, AO, 0}}},
        {"strtold", {{1, AO, 0}}},
        {"inet_pton", {{2, W}}},
        {"inet_aton", {{1, W}}},
        {"pipe", {{0, W}}},
        {"pipe2", {{0, W}}},
        {"socketpair", {{3, W}}},
        {"accept", {{1, W}, {2, W}}},
        {"accept4", {{1, W}, {2, W}}},
        {"getsockname", {{1, W}, {2, W}}},
        {"getpeername", {{1, W}, {2, W}}},
        {"getsockopt", {{3, W}, {4, W}}},
        {"select", {{1, W}, {2, W}, {3, W}, {4, W}}},
        {"pselect", {{1, W}, {2, W}, {3, W}, {4, W}}},
        {"poll", {{0, W}}},
        {"wait", {{0, W}}},
        {"waitpid", {{1, W}}},
        {"sigaction", {{2, W}}},
        {"sigprocmask", {{2, W}}},
        {"sigemptyset", {{0, W}}},
        {"sigfillset", {{0, W}}},
        {"sigaddset", {{0, W}}},
        {"sigdelset", {{0, W}}},
        {"mktime", {{0, W}}},
        {"qsort", {{0, W}}},
        {"regcomp", {{0, W}}},
        {"regexec", {{3, W}}},
        {"tmpnam_r", {{0, W}}},
        {"asctime_r", {{1, W}}},
        {"ctime_r", {{1, W}}},
        {"gmtime_r", {{1, W}}},
        {"localtime_r", {{1, W}}},
        {"realpath", {{1, W}}},
        {"gcvt", {{2, W}}},
        {"readdir_r", {{1, W}, {2, W}}},
        {"strtok", {{0, W}}},
        {"strtok_r", {{0, W}, {2, AO, 0, SELF | WRS}}},
        {"strptime", {{2, W}}},
        {"ctermid", {{0, W}}},
        {"getgroups", {{1, W}}},
        {"getifaddrs", {{0, W}}},
        {"pthread_create", {{0, W}}},
        // Scatter input: the buffers sit behind the argument.
        {"readv", {{1, N}}},
        {"preadv", {{1, N}}},
        {"recvmsg", {{1, N}}},
        {"recvmmsg", {{1, N}, {4, W}}},
        {"strsep", {{0, AO, -1, SELF | NUL | WRS}}},
    };
    return table;
}

/// Externals that only read memory through their pointer arguments, or whose
/// writes another model already applies (free, the AE checkpoints).
const std::unordered_set<std::string>& readOnlyFunctions()
{
    static const std::unordered_set<std::string> names = {
        "strlen", "strnlen", "wcslen", "strcmp", "strncmp", "strcasecmp", "strncasecmp",
        "strcoll", "wcscmp", "wcsncmp", "memcmp", "bcmp", "strspn", "strcspn", "strdup",
        "strndup", "atoi", "atol", "atoll", "atof", "bsearch", "strerror",
        "printf", "fprintf", "dprintf", "vprintf", "vfprintf", "vdprintf", "puts", "fputs",
        "fputc", "putc", "putchar", "fwrite", "fflush", "perror", "syslog", "vsyslog",
        "write", "send", "sendto", "sendmsg", "writev", "pwrite",
        "open", "openat", "creat", "access", "faccessat", "unlink", "unlinkat", "remove",
        "rename", "mkdir", "rmdir", "chdir", "chmod", "chown", "lchown", "truncate",
        "fopen", "fdopen", "popen", "opendir", "setenv", "unsetenv", "system",
        "execv", "execvp", "execve", "execl", "execlp", "execle",
        "exit", "_exit", "abort", "__assert_fail", "__assert_rtn", "err", "errx", "warn",
        "warnx", "verr", "verrx", "vwarn", "vwarnx",
        "connect", "bind", "inet_addr", "isatty", "close", "fclose", "pclose", "closedir",
        "fseek", "fseeko", "ftell", "ftello", "rewind", "feof", "ferror", "clearerr", "fileno",
        "realloc", "free", "cfree", "freeaddrinfo", "globfree", "xfree", "safe_free",
        "svf_assert", "svf_assert_eq", "svf_print", "set_value", "UNSAFE_BUFACCESS",
        "SAFE_BUFACCESS", "UNSAFE_LOAD", "SAFE_LOAD",
    };
    return names;
}

/// Library globals: modelled for getopt, counted for the rest.
const std::unordered_map<std::string, std::vector<std::string>>& globalWriters()
{
    static const std::unordered_map<std::string, std::vector<std::string>> table = {
        {"getopt", {"optind", "optarg", "optopt"}},
        {"getopt_long", {"optind", "optarg", "optopt"}},
        {"getopt_long_only", {"optind", "optarg", "optopt"}},
    };
    return table;
}

const std::unordered_set<std::string>& unmodelledGlobalWriters()
{
    static const std::unordered_set<std::string> names = {
        "setenv", "putenv", "unsetenv", "clearenv", "tzset", "localtime", "gmtime", "ctime",
        "mktime", "strftime", "gethostbyname", "gethostbyaddr", "gethostbyname2", "srand",
        "srandom", "setlocale",
    };
    return names;
}

bool hasPrefix(const std::string& s, const char* prefix)
{
    return s.rfind(prefix, 0) == 0;
}

bool hasSuffix(const std::string& s, const std::string& suffix)
{
    return s.size() >= suffix.size() && s.compare(s.size() - suffix.size(), suffix.size(), suffix) == 0;
}
} // namespace

std::string ExtAPI::externalBaseName(const std::string& raw)
{
    std::string name = raw;
    if (!name.empty() && name.front() == '\1')
    {
        name.erase(0, 1);
        if (!name.empty() && name.front() == '_')
            name.erase(0, 1);
    }
    for (const char* prefix : {"__isoc99_", "__isoc23_"})
        if (hasPrefix(name, prefix))
            name.erase(0, std::string(prefix).size());
    if (hasPrefix(name, "__") && hasSuffix(name, "_chk") && name.size() > 6)
        name = name.substr(2, name.size() - 6);
    if (hasSuffix(name, "_unlocked"))
        name.erase(name.size() - 9);
    if (hasSuffix(name, "64") && name.size() > 2)
    {
        const std::string shorter = name.substr(0, name.size() - 2);
        if (namedWrites().count(shorter) || readOnlyFunctions().count(shorter))
            name = shorter;
    }
    return name;
}

ExtAPI::ExternalWriteKind ExtAPI::externalWriteKind(const FunObjVar* callee)
{
    if (!callee)
        return NoExternalWrite;
    if (hasExtFuncAnnotation(callee, "OVERWRITE_EXTAPI_BODY"))
        return ExternalBody;
    if (callee->isIntrinsic() || hasPrefix(callee->getName(), "llvm.") || !is_ext(callee))
        return NoExternalWrite;
    return ExternalDeclaration;
}

std::vector<ExternalArgWrite> ExtAPI::externalArgWrites(const CallICFGNode* call)
{
    std::vector<ExternalArgWrite> result;
    const FunObjVar* callee = call ? call->getCalledFunction() : nullptr;
    const ExternalWriteKind kind = externalWriteKind(callee);
    if (kind == NoExternalWrite)
        return result;
    const std::string name = externalBaseName(callee->getName());
    const auto named = namedWrites().find(name);
    // An extapi.c body models the call except for the writes listed here.
    if (kind == ExternalBody && named == namedWrites().end())
        return result;

    bool annotated = false;
    if (kind == ExternalDeclaration)
        for (const std::string& annotation : getExtFuncAnnotations(callee))
            for (const char* model : {"MEMCPY", "MEMSET", "STRCPY", "STRCAT", "STORE_TOP", "SCANF",
                                      "ALLOC_HEAP_ARG", "STRLEN"})
                annotated |= annotation.find(model) != std::string::npos;
    const bool listed = readOnlyFunctions().count(name) != 0;
    const auto attributes = readOnlyArgs.find(call);
    const u64_t readOnly = attributes == readOnlyArgs.end() ? 0 : attributes->second;

    for (u32_t index = 0; index < call->arg_size(); ++index)
    {
        const SVFVar* arg = call->getArgument(index);
        if (!arg || !arg->isPointer())
            continue;
        ExternalArgWrite write;
        write.arg = index;
        if (annotated)
            write.rule = ExternalArgWrite::ExemptAnnotation;
        else if (named != namedWrites().end())
        {
            write.rule = ExternalArgWrite::ExemptList;
            for (const WriteSpec& spec : named->second)
                if (spec.arg == index)
                {
                    write.rule = spec.rule;
                    write.size = spec.size;
                    write.count = spec.count;
                }
        }
        else if (listed)
            write.rule = ExternalArgWrite::ExemptList;
        else if (index < 64 && (readOnly >> index & 1))
            write.rule = ExternalArgWrite::ExemptReadOnly;
        else
            write.rule = ExternalArgWrite::Whole;
        result.push_back(write);
    }
    return result;
}

const std::vector<std::string>& ExtAPI::externalGlobalWrites(const FunObjVar* callee)
{
    static const std::vector<std::string> none;
    if (externalWriteKind(callee) == NoExternalWrite)
        return none;
    const auto found = globalWriters().find(externalBaseName(callee->getName()));
    return found == globalWriters().end() ? none : found->second;
}

bool ExtAPI::returnsUnknownObject(const FunObjVar* callee)
{
    // realpath(p, NULL) returns a new buffer; the extapi.c body returns p.
    return externalWriteKind(callee) != NoExternalWrite &&
           externalBaseName(callee->getName()) == "realpath";
}

bool ExtAPI::writesUnmodelledGlobals(const FunObjVar* callee)
{
    return externalWriteKind(callee) != NoExternalWrite &&
           unmodelledGlobalWriters().count(externalBaseName(callee->getName())) != 0;
}
