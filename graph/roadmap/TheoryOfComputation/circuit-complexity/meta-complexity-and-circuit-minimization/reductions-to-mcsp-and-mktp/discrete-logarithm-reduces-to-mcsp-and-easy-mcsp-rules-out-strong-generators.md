# Discrete logarithm reduces to MCSP, and easy MCSP rules out strong pseudorandom generators

Discrete logarithm over prime fields is solvable in bounded-error randomized polynomial time with an oracle for the KT-random strings, hence with an MCSP oracle. If MCSP is in P/poly, no strong pseudorandom generator is computable in P/poly, so in particular the generator based on factoring Blum integers can be broken.

The *discrete logarithm problem* takes a prime $p$, an element $g$ and an element $z$ of $\mathbb{Z}_p^*$, and asks for an $i$ with $g^i\equiv z \pmod p$, or reports that $z$ is not in the orbit of $g$.

**Theorem (Allender–Buhrman–Koucký–van Melkebeek–Ronneburger).** The discrete logarithm problem is solvable in $\mathrm{BPP}^{R_{\mathrm{KT}}}$, and therefore in $\mathrm{BPP}^{\mathrm{MCSP}}$.

The *hardness* $H(G_k)$ of a generator $G_k:\{0,1\}^k\to\{0,1\}^{2k}$ is the least $s$ such that some circuit $C$ of size at most $s$ satisfies $|\Pr_{x\in\{0,1\}^k}[C(G_k(x))=1]-\Pr_{y\in\{0,1\}^{2k}}[C(y)=1]|\ge 1/s$, and the generator is *strong* if $H(G_k)>2^{k^{\Omega(1)}}$. A family $(G_k)$ is *in P/poly* when $G_k$ is computed by circuits of size polynomial in $k$.

**Theorem (Kabanets–Cai).** If $\mathrm{MCSP}\in\mathrm{P/poly}$, then there is no strong pseudorandom generator in P/poly.

## Remarks

The source's claims beyond the statement above. Allender, Buhrman, Koucký, van Melkebeek and Ronneburger write: "As will be clear from the proof, $R_{\mathrm{KT}}$ can be replaced by any suitably dense language containing no strings of KT-complexity less than $n^\epsilon$ for some $\epsilon > 0$. In particular, the Discrete Log is in $\mathrm{BPP}^{\mathrm{MCSP}}$." (Section 5). Kabanets and Cai write: "An example of a generator which is believed to be strong pseudorandom is the generator based on factoring Blum integers (recall that a Blum integer is a product of two primes, each congruent to 3 mod 4). Breaking this generator implies being able to factor Blum integers well on the average." and state "Corollary 3 If MCSP is in P, then, for any $\epsilon > 0$, there is an algorithm running in time $2^{n^\epsilon}$ that factors Blum integers well on the average." (Section 2.1).

## Depends on

- [KT complexity and the minimum KT problem MKTP](kt-complexity-and-mktp.md)
- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](../../minimum-circuit-size-problem/minimum-circuit-size-problem.md)
- [BPP](../../../complexity-classes/time-and-space-complexity-classes/bpp.md)
- [Polynomial time with an oracle](../../../complexity-classes/time-and-space-complexity-classes/pwith-oracle.md)
- [Polynomial time with polynomial advice](../../../complexity-classes/time-and-space-complexity-classes/ppoly.md)
- [Circuit complexity of a Boolean function and truth tables](../../minimum-circuit-size-problem/circuit-complexity-of-a-boolean-function.md)

## Proof depends on

- [Dense KT-random oracles invert polynomial-time functions](kt-random-oracles-invert-polynomial-time-functions.md)
- [Natural property](../../../hierarchy-theorems-and-barriers/natural-proofs-barrier/natural-property.md)
- [Usefulness against P/poly](../../../hierarchy-theorems-and-barriers/natural-proofs-barrier/useful-against-ppoly.md)
- [Natural proofs barrier for strong pseudorandom generators](natural-proofs-barrier-for-strong-pseudorandom-generators.md)
- [Shannon: most Boolean functions need exponential circuits](../../shannon-s-circuit-size-lower-bound/shannon-hard-function.md)

## Sources

- Eric Allender, Harry Buhrman, Michal Koucký, Dieter van Melkebeek, Detlef Ronneburger, "Power from Random Strings", *SIAM Journal on Computing* 35(6), 2006, https://doi.org/10.1137/050628994 (Theorem 15 and Corollary 16, numbering of the ECCC TR02-028 revision 1 edition).
- Valentine Kabanets, Jin-Yi Cai, "Circuit Minimization Problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC)*, 2000, https://doi.org/10.1145/335305.335314 (Section 2.1, Theorems 1 and 2, Corollary 3, numbering of the full version dated 15 November 1999, ECCC TR99-045).
