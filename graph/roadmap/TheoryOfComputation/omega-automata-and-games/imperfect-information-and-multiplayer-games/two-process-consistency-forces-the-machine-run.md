# Two-process consistency forces the machine run

**Lemma (Jacobs and Bloem, §3.3, proof of Theorem 3.4).** Let $M$ be a deterministic Turing machine, and let $C_1,C_2,\ldots$ be its successive configurations on the empty tape, starting with the initial configuration $C_1$. Consider two synchronous processes whose outputs at each step depend only on their own strictly earlier inputs, so that the test whether both are outputting blanks is fixed before the current start signals. Process $i$ receives a private start signal $\mathsf{start}_i$ from the environment and cannot observe the other process's inputs or outputs. Its outputs can encode configurations as blocks of symbols, with blank outputs between blocks. Write $L_i$ for the number of start signals sent to process $i$ so far.

Suppose the processes meet the following requirements on every execution in which the environment sends starts only when both processes are outputting blanks and always keeps $|L_1-L_2|\le 1$:

- Each process outputs blanks before its first start. After each start, beginning at the next step, it outputs a legal configuration of $M$ and then blanks until the next start. Its first configuration is $C_1$.
- If both processes receive a start in the same step, their new configurations must be equal when $L_1=L_2$. If one process has received one more start than the other, its new configuration must be a legal successor of the other's new configuration, counting a halted configuration as its own successor.

Then on every execution satisfying the environment assumptions, the block produced after the $j$-th start of either process encodes $C_j$, for each $j$ for which that start occurs and $C_j$ is defined. The comparison works because a process cannot observe whether its start count matches the other process's count or is one ahead.

## Depends on

- [Realizability of specifications over infinite words](../reactive-synthesis/realizability-of-specifications-over-infinite.md)

## Sources

- S. Jacobs and R. Bloem, “Parameterized synthesis”, *Logical Methods in Computer Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; §3.3, proof of Theorem 3.4, “Standard undecidability proof,” pp. 7–8, specifically requirements (1)–(4) and the consequence attributed there to Pnueli and Rosner, Lemma 4.3. https://arxiv.org/pdf/1401.3588v2
