// A natural loop with loop-carried memory (global s) read before it is written in the body.
int s;
int b[16];
int main(int argc, char** argv)
{
    for (int i = 0; i < 16; i++)
    {
        b[i] = s;
        s = s + argc;
    }
    return b[3];
}
