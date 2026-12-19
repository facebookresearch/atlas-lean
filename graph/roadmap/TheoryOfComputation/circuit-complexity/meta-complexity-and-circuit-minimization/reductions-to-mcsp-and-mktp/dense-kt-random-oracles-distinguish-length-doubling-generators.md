# Dense oracles of KT-random strings distinguish polynomial-time length-doubling generators

A language $L$ has *polynomial density* when for some $k$ it contains at least $2^n/n^k$ strings of each length $n$.

**Theorem.** Let $L$ be a language of polynomial density such that, for some $c$, every $x \in L$ has [$\mathrm{KT}(x)$](kt-complexity-and-mktp.md) $\ge |x|^{1/c}$. Let $G(y, x)$ be computable uniformly in time polynomial in $|x|$, with $G_n(y, \cdot) : \{0,1\}^n \to \{0,1\}^{2n}$ for every $y$. Then there are a polynomial-time probabilistic [oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md) machine $M$ and a polynomial $p$ such that for every $n$ and $y$

$$\Bigl|\Pr_{r \in U_{2n},\, s}[M^L(y, r, s) = 1] - \Pr_{x \in U_n,\, s}[M^L(y, G(y, x), s) = 1]\Bigr| \ge \frac{1}{p(n)}.$$

Here $U_m$ is the uniform distribution on $\{0,1\}^m$, and $s$ denotes the internal coin flips of the probabilistic machine.

## Depends on

- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)
- [Polynomial time with an oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)

## Proof depends on

- [Razborov-Rudich: the natural proofs barrier](../../../hierarchy-theorems-and-barriers/natural-proofs-barrier/razborov-rudich-natural-proofs.md)
- [One-way functions imply adaptively secure pseudorandom functions](../../../pseudorandomness-and-one-way-functions/hard-core-predicates-and-stretch/one-way-functions-imply-pseudorandom-functions.md)

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994; read in ECCC TR02-028 revision 1 (May 16, 2002), <https://eccc.weizmann.ac.il/report/2002/028/revision/1/>, whose numbering the locators follow: Section 5, Lemma 25 and its proof, which builds from $G$, by the construction of Goldreich, Goldwasser and Micali as in the proof of Theorem 4.1 of Razborov and Rudich, a generator $G'_n(y, \cdot) : \{0,1\}^n \to \{0,1\}^{2^k}$ with $\mathrm{SIZE}(G'(y, x)) = (n + k)^{O(1)}$, and takes $k = O(\log n)$ so that $\mathrm{KT}(G'(y, x)) < |G'(y, x)|^{1/c}$.
- Eric Allender, Bireswar Das, "Zero Knowledge and Circuit Minimization", *Information and Computation* 256, 2017, https://doi.org/10.1016/j.ic.2017.04.004; read in ECCC TR14-068, <https://eccc.weizmann.ac.il/report/2014/068/>: Section 2, the meaning of "polynomial density" ("$L$ contains at least $2^n/n^k$ strings of each length $n$, for some $k$").
