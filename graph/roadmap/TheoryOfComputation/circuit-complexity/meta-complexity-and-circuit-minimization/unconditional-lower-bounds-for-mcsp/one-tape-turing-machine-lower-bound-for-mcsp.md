# One-tape Turing machine lower bound for MCSP

A randomized one-tape Turing machine with a separate one-way input tape cannot compute $\mathrm{MCSP}[2^{\mu n}]$ in time $N^{1.99}$ for some constant $\mu<1$, nearly matching the best lower bounds known for this model.

Let $\mathrm{BPTIME}_1[t(N)]$ be the class of languages decided, with error at most $1/3$, by a two-sided-error randomized Turing machine with a one-way read-only input tape and one two-way read/write work tape running in time $t(N)$ on inputs of length $N$.

**Theorem (Cheraghchi–Hirahara–Myrisiotis–Yoshida).**

1. There is a constant $0<\mu<1$ such that $\mathrm{MCSP}[2^{\mu n}]\notin\mathrm{BPTIME}_1[N^{1.99}]$, where $N=2^n$.
2. For every oracle $O$ and every constant $1/2<\mu<1$ there is a constant $\mu'>0$ such that $\mathrm{MCSP}[2^{\mu n}]$ on truth tables of size $N$ is not in $\mathrm{BPTIME}_1^{O}[N^{1+\mu'}]$ by machines whose oracle queries all have length $N^{o(1)}$.

By contrast, a hardness magnification theorem implicit in McKay, Murray and Williams gives a constant $\mu_1>0$ such that $\mathrm{MCSP}[2^{\mu_1 n}]\notin\mathrm{DTIME}_1[N^{1.01}]$ would imply $\mathrm{P}\ne\mathrm{NP}$; item 1 has the much larger running time but needs a threshold exponent $\mu$ close to $1$. Item 2 shows that magnification proofs via near-linear-time oracle algorithms with short queries cannot reach thresholds $2^{\mu n}$ with $\mu>1/2$.

## Expansion

The local-generator reduction explains why a bounded-error MCSP decider distinguishes generator outputs from uniform truth tables: it accepts each generated truth table with probability at least $2/3$, while the counting estimate makes the mean acceptance probability on uniform strings less than $1/2$ for large $n$. The finite-control simulation handles fixed coin strings and bounded query buffers.

Remaining proof prerequisites and steps:

- Establish Viola’s decomposition of a time-bounded deterministic one-work-tape machine into a sum of read-once branching programs, with the number and width bounds in Lemma 20.
- Establish the Forbes–Kelley fooling guarantee for read-once oblivious branching programs and the output-bit circuit-size bound after fixing the seed. In particular, justify Theorem 21’s local generator and seed-length bound for deterministic one-work-tape machines. The STACS version defers the locality proof.
- Match Proposition 8’s exact uniform counting estimate, $\Pr[\mathrm{CC}(X)\leq s(n)]=o(1)$ for $s(n)=o(2^n/n)$ and $X$ uniform on $\{0,1\}^{2^n}$, to the existing Shannon dependency in the required circuit basis.
- Match the bounded query-buffer simulation to the oracle-tape convention of the lower bound. Use averaging over the fixed coin string to obtain Corollary 23’s oracle fooling guarantee, and check that the resulting seed-length and circuit-size bounds give both claimed running-time thresholds under the stated query-length restriction.

The combinatorial-rectangle generators mentioned alongside this argument are used for the separate hitting-set result for read-once nondeterministic branching programs, not as a substitute for Theorem 21. Their construction and the conversion to a hitting set are separate from the one-tape proof.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on


- [Shannon: most Boolean functions need exponential circuits](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)
- [Local generators yield a one-tape MCSP lower bound](local-prg-implies-mcsp-lower-bound.md)
- [Finite-control simulation with fixed coins and short oracle queries](fixing-coins-and-short-oracle-queries.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", *Theory of Computing Systems*, 2022, https://doi.org/10.1007/s00224-022-10113-9; theorem numbers from the conference version, *Symposium on Theoretical Aspects of Computer Science (STACS)*, 2021, https://doi.org/10.4230/LIPIcs.STACS.2021.23 (Theorems 1 to 3 and 16, Lemmas 14 and 15).
