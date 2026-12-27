# One-tape Turing machine lower bound for MCSP

A randomized one-tape Turing machine with a separate one-way input tape cannot compute $\mathrm{MCSP}[2^{\mu n}]$ in time $N^{1.99}$ for some constant $\mu<1$, nearly matching the best lower bounds known for this model.

Let $\mathrm{BPTIME}_1[t(N)]$ be the class of languages decided, with error at most $1/3$, by a two-sided-error randomized Turing machine with a one-way read-only input tape and one two-way read/write work tape running in time $t(N)$ on inputs of length $N$.

**Theorem (Cheraghchi–Hirahara–Myrisiotis–Yoshida).**

1. There is a constant $0<\mu<1$ such that $\mathrm{MCSP}[2^{\mu n}]\notin\mathrm{BPTIME}_1[N^{1.99}]$, where $N=2^n$.
2. For every oracle $O$ and every constant $1/2<\mu<1$ there is a constant $\mu'>0$ such that $\mathrm{MCSP}[2^{\mu n}]$ on truth tables of size $N$ is not in $\mathrm{BPTIME}_1^{O}[N^{1+\mu'}]$ by machines whose oracle queries all have length $N^{o(1)}$.

By contrast, a hardness magnification theorem implicit in McKay, Murray and Williams gives a constant $\mu_1>0$ such that $\mathrm{MCSP}[2^{\mu_1 n}]\notin\mathrm{DTIME}_1[N^{1.01}]$ would imply $\mathrm{P}\ne\mathrm{NP}$; item 1 has the much larger running time but needs a threshold exponent $\mu$ close to $1$. Item 2 shows that magnification proofs via near-linear-time oracle algorithms with short queries cannot reach thresholds $2^{\mu n}$ with $\mu>1/2$.

## Expansion

A pseudorandom generator whose outputs are truth tables of circuit size at most $s(n)$ and which fools a class $\mathcal{C}$ shows that $\mathrm{MCSP}[s]\notin\mathcal{C}$, since MCSP would accept every output and reject most uniform strings. Local generators of Viola, and generators for combinatorial rectangles and read-once branching programs of Forbes and Kelley, fool time-bounded one-tape machines (Lemma 20 and Theorem 21; Lemma 22 folds short oracle queries and fixed coins into the states of a deterministic machine) and have each output bit computable from a short part of the seed, which bounds the circuit size of their outputs.

- Prove that, for every function $s$ with $s(n)=o(2^n/n)$, a uniformly random truth table $x\in\{0,1\}^{2^n}$ has circuit complexity at most $s(n)$ with probability $o(1)$ (used without proof in Cheraghchi et al., 2021, Proposition 8, p. 23:8, citing C. E. Shannon, *The synthesis of two-terminal switching circuits*, 1949).
- Prove that, for every $q$-state time-$t$ deterministic one-tape Turing machine $M$ on $n$-bit inputs, there is a family $\{P_\alpha\}_{\alpha\in A}$ of $n$-input read-once branching programs of width $\exp(O(\sqrt t\cdot\log(tq)))$ with $M(x)=\sum_{\alpha\in A}P_\alpha(x)$ for every $x$ and $|A|\le(tq)^{O(\sqrt t)}$ (used without proof in Cheraghchi et al., 2021, Lemma 20, p. 23:13, citing E. Viola, *Pseudorandom bits and lower bounds for randomized Turing machines*, 2019).
- Prove that there is a local pseudorandom generator with seed length $\tilde O((\sqrt t+\log(1/\varepsilon))\cdot\log q)$ that $\varepsilon$-fools $q$-state time-$t$ $n$-input deterministic one-tape Turing machines for every $t\ge n$ (stated without proof in Cheraghchi et al., 2021, Theorem 21, p. 23:13).
- Prove that, for every $q$-state time-$t$ oracle randomized one-tape Turing machine $M$ whose oracle queries have length at most $\ell$, every oracle $O$ and every coin sequence $r\in\{0,1\}^t$, some $(q\cdot2^\ell\cdot t)$-state time-$t$ deterministic machine $M'$ has $M'(x)=M^O(x,r)$ for every $n$-bit input $x$ (stated without proof in Cheraghchi et al., 2021, Lemma 22, p. 23:13).
- Prove that there is a local pseudorandom generator with seed length $\tilde O((\sqrt t+\log(1/\varepsilon))\cdot\log(q\cdot2^\ell\cdot t))$ that $\varepsilon$-fools $q$-state time-$t$ $n$-input oracle randomized one-tape Turing machines whose queries have length at most $\ell$, for every $t\ge n$ (Cheraghchi et al., 2021, Corollary 23 and its proof, pp. 23:13–23:14).
- Prove that, for functions $s,t$ with $s(n)=o(2^n/n)$ and $N=2^n$, if a family of local pseudorandom generators $G_n:\{0,1\}^{s(n)}\to\{0,1\}^N$ each $(1/6)$-fools time-$t(N)$ randomized one-tape Turing machines, then $\mathrm{MCSP}[s(n)]\notin\mathrm{BPTIME}_1[t(N)]$ (Cheraghchi et al., 2021, Lemma 15 and its proof, p. 23:11).
- Prove that, for constants $1/2<\mu'<\mu<1$, $t(N)=N^{2(\mu'-o(1))}$, $s(n)=2^{\mu n}$ and $\ell(n)=2^{o(n)}$, the seed length $\tilde O(\sqrt{t(N)}\cdot(\log q+\ell(n)))$ of the generator above with $\varepsilon=1/6$ is at most $s(n)$ (stated without proof in Cheraghchi et al., 2021, proof of Theorem 16, p. 23:14).

Known unstated proof prerequisites needed before this node is ready for formalization:

- Forbes–Kelley pseudorandom generator for read-once branching programs (Cheraghchi et al. Theorem 21)

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [The complexity class NP](../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Shannon: most Boolean functions need exponential circuits](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", *Theory of Computing Systems*, 2022, https://doi.org/10.1007/s00224-022-10113-9; theorem numbers from the conference version, *Symposium on Theoretical Aspects of Computer Science (STACS)*, 2021, https://doi.org/10.4230/LIPIcs.STACS.2021.23 (Theorems 1 to 3 and 16, Lemmas 14 and 15).
- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", *38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021)*, LIPIcs 187, Article 23, https://doi.org/10.4230/LIPIcs.STACS.2021.23, read; the step locators follow this published version.
