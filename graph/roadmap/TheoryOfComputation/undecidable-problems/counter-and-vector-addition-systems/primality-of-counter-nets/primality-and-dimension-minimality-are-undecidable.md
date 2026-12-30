# Primality and dimension-minimality of counter nets are undecidable

No algorithm decides whether a two-dimensional counter net is prime, that is, whether its language is not an intersection of one-counter-net languages, nor whether some one-counter net accepts the same language.

**Theorem.** The following problems are undecidable, already for $2$-dimensional [counter nets](counter-nets.md):

1. (*primality*) given a $k$-CN $\mathcal A$, is $\mathcal A$ [prime](prime-and-dimension-minimal-counter-nets.md)?
2. (*dimension-minimality*) given a $k$-CN $\mathcal A$, is $\mathcal A$ dimension-minimal?

(Theorem 2 of the source.)

## Depends on

- [Counter nets](counter-nets.md)
- [Prime and dimension-minimal counter nets](prime-and-dimension-minimal-counter-nets.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Trace inclusion and trace equivalence of one-counter nets are undecidable](../trace-equivalence-of-one-counter-nets/trace-inclusion-of-one-counter-nets-is-undecidable.md): undecidability of containment for one-counter nets.
- [The reduction net of two one-counter nets](reduction-net-of-two-one-counter-nets.md): the reduction.
- [Under containment, the reduction net accepts a one-counter language](reduction-net-under-containment.md): the case $L(\mathcal A)\subseteq L(\mathcal B)$.
- [Primality of the reduction net without containment](primality-of-the-reduction-net-without-containment.md)
- A trace problem from a given state and zero counter is a language problem with that state initial and every state accepting.
- Decidable predicates are closed under complementation and precomposition by a computable map.

## Expansion

Check the acceptance convention against the source. Apply the reduction to the all-accepting nets for zero-initial trace inclusion. In the noncontainment case recover the prime block language by a fixed prefix and a letter substitution. In the containment case use the one-counter presentation. Thus either decision procedure, with its answer negated, would decide trace inclusion.

## Remarks

The source's claims beyond the statement above.

For $1$-dimensional counter nets, deciding either property amounts to deciding whether the language is regular, which is undecidable for one-counter nets, so both problems are undecidable already in dimension $1$ (Introduction, p. 3). Regularity of deterministic $k$-CNs is decidable (Theorem 3, Section 5, p. 15).

## Sources

- Shaull Almagor, Guy Avni, Henry Sinclair-Banks and Asaf Yeshurun, "Dimension-Minimality and Primality of Counter Nets", in *Foundations of Software Science and Computation Structures (FoSSaCS 2024)*, Lecture Notes in Computer Science, Springer, 2024, pp. 229–249, doi:[10.1007/978-3-031-57231-9_11](https://doi.org/10.1007/978-3-031-57231-9_11) (not read; unverified); read in arXiv:2307.14492v2 ([arXiv](https://arxiv.org/abs/2307.14492v2)), whose numbering is used: Theorem 2 (Section 5, undecidability of both problems for $2$-CNs) and its proof, Theorem 1 (Section 4, the $2$-CN $\mathcal P$ is prime), the discussion of $1$-CNs and regularity in the introduction, and Theorem 3 (end of Section 5, decidability of regularity for deterministic counter nets).
