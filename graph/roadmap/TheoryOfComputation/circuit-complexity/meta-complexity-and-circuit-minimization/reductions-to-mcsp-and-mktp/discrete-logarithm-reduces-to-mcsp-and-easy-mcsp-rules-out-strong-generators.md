# Discrete logarithm reduces to MCSP, and easy MCSP rules out strong pseudorandom generators

Discrete logarithm over prime fields is solvable in bounded-error randomized polynomial time with an oracle for the KT-random strings, hence with an MCSP oracle. If MCSP is in P/poly, no strong pseudorandom generator is computable in P/poly, so in particular the generator based on factoring Blum integers can be broken.

The *discrete logarithm problem* takes a prime $p$, an element $g$ and an element $z$ of $\mathbb{Z}_p^*$, and asks for an $i$ with $g^i\equiv z \pmod p$, or reports that $z$ is not in the orbit of $g$.

**Theorem (Allender–Buhrman–Koucký–van Melkebeek–Ronneburger).** There is a probabilistic polynomial-time oracle Turing machine $M$ such that, on every input $(p, g, z)$ with $p$ prime and $0 < g < p$, $0 < z < p$, with probability at least $2/3$ the machine $M^{R_{\mathrm{KT}}}$ outputs a positive integer $i$ with $g^i \equiv z \pmod p$ when there is one, and $0$ when there is none. The same holds for some probabilistic polynomial-time oracle Turing machine with an oracle for $\mathrm{MCSP}$ in place of $R_{\mathrm{KT}}$.

The *hardness* $H(G_k)$ of a generator $G_k:\{0,1\}^k\to\{0,1\}^{2k}$ is the least $s$ such that some circuit $D$ of size at most $s$ satisfies $|\Pr_{x\in\{0,1\}^k}[D(G_k(x))=1]-\Pr_{y\in\{0,1\}^{2k}}[D(y)=1]|\ge 1/s$, and the generator is *strong* if $H(G_k)>2^{k^{\Omega(1)}}$. This is the notion of [pseudorandom generators against circuits](../../../pseudorandomness-and-one-way-functions/derandomization/pseudorandom-generators-against-circuits.md) with $\varepsilon = 1/s$, under Kabanets and Cai's convention that a circuit of size $s$ distinguishes when its advantage is at least $1/s$, so that $H(G_k) > s$ says that no circuit of any size $s' \le s$ has advantage at least $1/s'$. A family $(G_k)$ is *in P/poly* when $G_k$ is computed by circuits of size polynomial in $k$.

**Theorem (Kabanets–Cai).** If $\mathrm{MCSP}\in\mathrm{P/poly}$, then there is no strong pseudorandom generator in P/poly.

## Remarks

The source's claims beyond the statement above. Allender, Buhrman, Koucký, van Melkebeek and Ronneburger write: "As will be clear from the proof, $R_{\mathrm{KT}}$ can be replaced by any suitably dense language containing no strings of KT-complexity less than $n^\epsilon$ for some $\epsilon > 0$." (Section 5). Kabanets and Cai write: "An example of a generator which is believed to be strong pseudorandom is the generator based on factoring Blum integers (recall that a Blum integer is a product of two primes, each congruent to 3 mod 4). Breaking this generator implies being able to factor Blum integers well on the average." and state "Corollary 3 If MCSP is in P, then, for any $\epsilon > 0$, there is an algorithm running in time $2^{n^\epsilon}$ that factors Blum integers well on the average." (Section 2.1).

## Depends on

- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [BPP](../../../complexity-classes/time-and-space-complexity-classes/bpp.md)
- [Polynomial time with polynomial advice](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)
- [Pseudorandom generators against circuits](../../../pseudorandomness-and-one-way-functions/derandomization/pseudorandom-generators-against-circuits.md)

## Proof depends on

- [Dense KT-random oracles invert polynomial-time functions](kt-random-oracles-invert-polynomial-time-functions.md)
- [Natural property](../../../hierarchy-theorems-and-barriers/natural-proofs-barrier/natural-property.md)
- [Usefulness against P/poly](../../../hierarchy-theorems-and-barriers/natural-proofs-barrier/useful-against-ppoly.md)
- [Natural proofs barrier for strong pseudorandom generators](../../../hierarchy-theorems-and-barriers/natural-proofs-barrier/natural-proofs-barrier-for-strong-pseudorandom-generators.md)
- [Shannon: most Boolean functions need exponential circuits](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994 (Theorem 15, stated with its bounded-error form at the start of Section 5, and Corollary 16 for the MCSP clause, numbering of the ECCC TR02-028 revision 1 edition).
- Valentine Kabanets, Jin-Yi Cai, "Circuit Minimization Problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC)*, 2000, https://doi.org/10.1145/335305.335314 (Section 2.1, Theorems 1 and 2, Corollary 3, numbering of the full version dated 15 November 1999, ECCC TR99-045).
