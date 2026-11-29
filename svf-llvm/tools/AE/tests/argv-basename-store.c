/* Minimal gzip.c:432-436 shape under the analyzer's no-standard-c main entry. */
extern char *strrchr(const char *, int);
extern __SIZE_TYPE__ strlen(const char *);
extern int strcmp(const char *, const char *);

char ifname[1024];
char ofname[1024];

char *basename(char *fname)
{
    char *slash = strrchr(fname, '/');
    return slash ? slash + 1 : fname;
}

int main(int argc, char **argv)
{
    char *progname = basename(argv[0]);
    int proglen = (int)strlen(progname);
    if (proglen > 4 && strcmp(progname + proglen - 4, ".exe") == 0)
        *(progname + (proglen - 4)) = '\0';
    ifname[0] = 0;
    ofname[0] = 0;
    return argc;
}
