// Two loop-carried scalars: after mem2reg the header holds phi_i (the WTO head) and phi_j (its second node).
int a[64];
int main(int argc, char** argv)
{
    int j = 0;
    for (int i = 0; i < argc; i++, j += 2)
        a[j % 64] = i;
    return a[0];
}
