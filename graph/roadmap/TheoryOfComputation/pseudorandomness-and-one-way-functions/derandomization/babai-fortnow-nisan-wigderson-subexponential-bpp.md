# Babai–Fortnow–Nisan–Wigderson: BPP has subexponential simulations unless EXP = MA

Babai, Fortnow, Nisan and Wigderson proved that either bounded-error probabilistic polynomial time has subexponential deterministic simulations on infinitely many lengths, or exponential time collapses to Merlin–Arthur.

**Theorem (Babai–Fortnow–Nisan–Wigderson, 1993).** At least one of the following holds: (a) $\mathrm{EXP} = \mathrm{MA}$; (b) for every $\varepsilon > 0$, every language in $\mathrm{BPP}$ agrees on infinitely many input lengths with some language in $\mathrm{DTIME}(2^{n^{\varepsilon}})$, that is, $\mathrm{BPP} \subseteq \bigcap_{\varepsilon > 0} \mathrm{io}\mbox{-}\mathrm{DTIME}(2^{n^{\varepsilon}})$. More precisely, if $\mathrm{EXP} \not\subseteq \mathrm{P/poly}$ then (b) holds, and if $\mathrm{EXP} \subseteq \mathrm{P/poly}$ then (a) holds.

## Expansion

Case $\mathrm{EXP} \not\subseteq \mathrm{P/poly}$: take an $\mathrm{EXP}$-complete function and its multilinear extension $g$ over a field of polynomial size, which is random self-reducible and still in $\mathrm{EXP}$, computable in time $2^{\ell^{a}}$ on inputs of length $\ell$ for some constant $a$. Since $g$ has no polynomial-size circuits, for every constant $c$ there are infinitely many $\ell$ on which $g$ requires circuits of size $\ell^c$ even to compute it correctly on a large fraction of inputs (random self-reducibility converts average-case into worst-case circuits). Fix $\varepsilon$, choose $\ell = n^{\varepsilon/a'}$ and plug $g$ restricted to length $\ell$, after Yao's XOR lemma style amplification to near-$1/2$ hardness, into the Nisan–Wigderson generator with seed length $\mathrm{poly}(\ell)$, which fools circuits of size $n$ whenever $c$ is large enough; enumerating seeds and computing $g$ takes time $2^{n^{O(\varepsilon)}}$, and the infinitely-many-lengths quantifier is inherited from the hardness. Case $\mathrm{EXP} \subseteq \mathrm{P/poly}$: every $L \in \mathrm{EXP}$ has a multiprover interactive proof (Babai–Fortnow–Lund) in which the honest provers answer with values of a low-degree extension of an exponential-time computation tableau, a function computable in exponential time and hence by polynomial-size circuits; Merlin sends such a circuit and Arthur runs the multiprover verifier against it, so $L \in \mathrm{MA}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Random self-reducibility of low-degree extensions and worst-case to average-case hardness.
- The Nisan–Wigderson generator and its hardness–randomness tradeoff.
- Exponential-time computable honest prover strategies in the Babai–Fortnow–Lund multiprover protocol.

## Depends on

None.

## Proof depends on

- [Nisan–Wigderson generator](nisanwigderson-generator.md)
- [Babai–Fortnow–Lund theorem: $\mathrm{MIP} = \mathrm{NEXP}$](../../randomized-and-quantum-complexity/interactive-proofs/multiprover-interactive-proofs-mip-equals-nexp/bfl-mip-equals-nexp.md)

## Sources

- L. Babai, L. Fortnow, N. Nisan and A. Wigderson, "BPP has subexponential time simulations unless EXPTIME has publishable proofs", Computational Complexity 3(4) (1993), 307–318, [doi:10.1007/BF01275486](https://doi.org/10.1007/BF01275486) (main theorem).
