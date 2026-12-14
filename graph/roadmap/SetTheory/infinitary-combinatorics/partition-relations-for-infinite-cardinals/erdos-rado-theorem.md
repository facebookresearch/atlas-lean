# Erdős–Rado theorem

For an infinite cardinal $\kappa$ define the iterated exponentials $2^\kappa_0 = \kappa$ and $2^\kappa_{m+1} = 2^{2^\kappa_m}$. For every infinite cardinal $\kappa$ and every positive integer $n$, $(2^\kappa_{n-1})^+ \to (\kappa^+)^n_\kappa$: for every colouring $f : [(2^\kappa_{n-1})^+]^n \to \kappa$ of the $n$-element subsets of $(2^\kappa_{n-1})^+$ with $\kappa$ colours there is a set of cardinality $\kappa^+$ all of whose $n$-element subsets have the same colour.

For $n = 2$ this is $(2^\kappa)^+ \to (\kappa^+)^2_\kappa$, for example $(2^{\aleph_0})^+ \to (\aleph_1)^2_{\aleph_0}$. The bound is optimal for pairs: by Monk's Theorem 24.9 and Corollary 24.10, $2^\kappa \not\to (3)^2_\kappa$ and hence $2^\kappa \not\to (\kappa^+)^2_\kappa$. The proof is by induction on $n$, the case $n = 1$ being the pigeonhole principle for the regular cardinal $\kappa^+$.

## Informally uses

- [Erdős–Rado closure set](erdos-rado-closure-set.md), claim (1) in Monk's proof of Theorem 24.7 (p. 450): with it, a sequence $\langle x_\alpha : \alpha < (2^\kappa_{n-1})^+ \rangle$ in $A$ on which $f$ depends only on the lower $n$ points, to which the inductive hypothesis applies

## Remarks

The paragraph below was this page's list of proof prerequisites under `## Expansion`. The step page above now states the closure construction, and, as `docs/graph/maintaining.md` (ll. 405–408) says, `## Expansion` goes with the last pending prerequisite; the paragraph is kept here unchanged.

Monk, Theorem 24.7, uses regularity of the successor cardinal in the inductive step, a bound on the number of colourings of the smaller configurations, and the pigeonhole principle at $\kappa^+$ for the base case. The cardinal power calculation and the closure construction at the successor are separate proof inputs, not part of the partition relation being defined.

## Sources

- J. D. Monk, *Notes on Set Theory*, lecture notes, University of Colorado Boulder, edition of July 22, 2024, <http://euclid.colorado.edu/~monkd/full.pdf>: Chapter 24, the definition of $2^\kappa_n$, Theorem 24.7 (Erdős–Rado) with its proof, Corollary 24.8, Theorem 24.9 and Corollary 24.10.
