/* D-086 tiny 2: one function, two inputs, alternating; the input key must keep both stored inputs. */
int tab[8];
int get(int i) { return tab[i]; }          /* L3: bo May (i = 9) */
int main(void)
{
    int s = get(1);
    s += get(9);
    s += get(1);
    s += get(9);
    return s;
}
