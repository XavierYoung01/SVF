/* Farzan and Kincaid, POPL 2012, Figure 1. Scheduling primitives have
 * no program-variable effects. The test checks Algorithm 2's partition. */
extern int choose(void);
extern void check(int);
extern void acquire(unsigned);
extern void release(unsigned);

int counter;

int producer(int batch)
{
    acquire(2);
    acquire(1);
    if (choose())
    {
        if (counter <= 0)
            return 0;
        ++counter;
        release(1);
        release(2);
        return 1;
    }

    if (counter > 0)
        return 0;
    release(1);
    counter = 0;
    while (choose())
    {
        if (batch <= 0)
            return 0;
        ++counter;
        --batch;
    }
    if (batch > 0)
        return 0;
    release(2);
    return batch;
}

void consumer(void)
{
    acquire(1);
    while (choose())
    {
        release(1);
        acquire(1);
    }
    if (counter <= 0)
        return;
    --counter;
    check(counter >= 0);
    release(1);
}

int main(int batch, char **argv)
{
    (void)argv;
    counter = 0;
    producer(batch);
    consumer();
    return 0;
}
