# Uniform partial word-problem algorithm under residual finiteness

Use the [encoded inputs and Boolean outputs](uniform-word-problem-inputs-and-outputs.md). There is one partial computable function on pairs $(P,w)$, where $P=\langle A\mid R\rangle$ is a finite presentation of a group $\pi$ and $w\in F(A)$ is a word. If $\pi$ is [residually finite](../../../Geometry/geometric-group-theory/branch-and-thompson-groups/just-infinite-groups/is-residually-finite.md), this function halts with $\mathrm{true}$ exactly when $w$ represents the identity of $\pi$, and with $\mathrm{false}$ exactly when it represents a nonidentity element.

The same function works for every such presentation. No procedure recognizing residual finiteness is asserted, and no termination guarantee is made for presentations of groups that are not residually finite.

## Depends on

- [Inputs and outputs for the uniform word problem](uniform-word-problem-inputs-and-outputs.md)
- [Finitely presented group](../finite-generation-and-presentation/finitely-presented-group.md)
- [Word](word.md)
- [Free group](../../free-groups/free-group.md)
- [Residually finite groups](../../../Geometry/geometric-group-theory/branch-and-thompson-groups/just-infinite-groups/is-residually-finite.md)
- [Word problem for groups](README.md)

## Proof depends on

- [Identity-word detection by relator consequences](identity-word-detection-by-relators.md)
- [Nonidentity-word detection by finite morphisms](nonidentity-word-detection-by-finite-morphisms.md)
- [Finite morphisms separate nonidentity elements](finite-morphisms-separate-residually-finite-groups.md)
- [Simultaneous execution of the two word-problem searches](simultaneous-word-problem-searches.md)

## Expansion

Complete the encoding, enumeration and simultaneous-search prerequisites linked above. Separate the termination and correctness assertion for their simultaneous execution under the residual-finiteness promise. Retain the presentation and the word as inputs; the assertion is uniform across presentations.

## Sources

- M. Aschenbrenner, S. Friedl and H. Wilton, *Decision problems for 3-manifolds and their fundamental groups*, Geom. Topol. Monogr. **19** (2015), 201–236, [doi:10.2140/gtm.2015.19.201](https://doi.org/10.2140/gtm.2015.19.201), [arXiv:1405.6274](https://arxiv.org/abs/1405.6274), Section 1, Definition 1.2(1) and the paragraph defining uniform solvability, PDF pp. 5–6; Section 4, Lemma 4.3 and its proof, PDF p. 15.
