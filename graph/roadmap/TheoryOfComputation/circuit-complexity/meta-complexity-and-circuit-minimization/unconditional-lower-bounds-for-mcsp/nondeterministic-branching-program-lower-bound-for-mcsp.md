# Nondeterministic branching program lower bound for MCSP

Every nondeterministic, co-nondeterministic or parity branching program computing MCSP on $N$-bit truth tables has size at least $N^{1.5-o(1)}$. These are the first nontrivial bounds for MCSP against these models.

**Theorem (Cheraghchi–Hirahara–Myrisiotis–Yoshida).** The size of any nondeterministic, co-nondeterministic, or parity branching program computing MCSP is at least $N^{1.5-o(1)}$, where $N=2^n$ is the truth-table length.

Here size is the number of labeled edges. A nondeterministic program may have vertices of any outdegree, edges leaving one vertex that query different variables, and unlabeled edges; a computation that reaches a vertex with no edge consistent with the input rejects. Such a program accepts if some computation consistent with the input reaches the accepting sink; a co-nondeterministic program accepts if every computation consistent with the input does; a parity program accepts if the number of source-to-accepting-sink paths consistent with the input is odd.

Nečiporuk's method, which gives the corresponding bound for MKTP, does not apply directly to MCSP because the relation between circuit size and KT complexity is too loose; the proof instead uses pseudorandomness.

## Expansion

The local hitting-set lemma isolates the distinguishing argument. A correct program for the chosen MCSP threshold accepts every generator output if all output truth tables have circuit size within that threshold. By Shannon's counting bound, a threshold of $o(N/\log N)$ makes the program reject all but an $o(1)$ fraction of uniform truth tables. Its complement therefore accepts at least half of all truth tables but misses the generator's entire range, contradicting hitting-set security for the complement class.

The generator-specific steps are to prove that the Impagliazzo–Meka–Zuckerman construction used in Theorem 5 fools nondeterministic, co-nondeterministic, and parity branching programs of size $s$ with seed length $s^{2/3+o(1)}$ and error small enough to give the requisite hitting-set guarantee for their complements; to bound the circuit size of every generated truth table by the chosen MCSP threshold; and to choose the parameters relative to $N$ so that this threshold is $o(N/\log N)$ and the resulting lower bound is $N^{1.5-o(1)}$.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)

## Proof depends on


- [Shannon: most Boolean functions need exponential circuits](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)
- [Local hitting sets give MCSP lower bounds for the complement class](local-hitting-sets-exclude-mcsp.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", *Theory of Computing Systems*, 2022, https://doi.org/10.1007/s00224-022-10113-9; theorem numbers from the conference version, *Symposium on Theoretical Aspects of Computer Science (STACS)*, 2021, https://doi.org/10.4230/LIPIcs.STACS.2021.23 (Section 2.4, Theorem 5, Section 1.1.2).
