# Folding an LTL requirement into a universal trace block

Let $(\psi,Q.\,\phi)$ be a specification over a finite set of atomic propositions. Suppose $Q$ has $n\ge 1$ universal trace quantifiers followed by $m\ge 0$ existential trace quantifiers on pairwise distinct variables, with $\pi_1$ the first universal variable. Let $\psi_{\pi_1}$ be obtained by replacing each atomic proposition $a$ in the LTL formula $\psi$ with the indexed atom $a_{\pi_1}$, leaving the Boolean and temporal operators unchanged. For every nonempty trace set $T$, the formula $Q.\,(\psi_{\pi_1}\land\phi)$ holds on $T$ if and only if every trace in $T$ satisfies $\psi$ and $T$ satisfies $Q.\,\phi$.

## Depends on

- [HyperLTL](../hyperltl.md)
- [LTL and HyperLTL specifications](ltl-and-hyperltl-specifications.md)

## Proof depends on

None.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, "Deciding Hyperproperties Combined with Functional Specifications", LICS 2022 (ACM, 2022), doi:10.1145/3531130.3533369, arXiv:2205.15138v1, Section 4.2, paragraph immediately after the proof of Theorem 4.3.
