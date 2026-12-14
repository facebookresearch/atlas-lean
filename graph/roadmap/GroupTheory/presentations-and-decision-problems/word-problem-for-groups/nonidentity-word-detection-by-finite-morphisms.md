# Nonidentity-word detection by finite morphisms

For a finite presentation $P=\langle A\mid R\rangle$ of a group $\pi$ and a word $w\in F(A)$, use the [input and output conventions](uniform-word-problem-inputs-and-outputs.md), and let $g\in\pi$ be represented by $w$. There is a procedure, uniform in $(P,w)$, that searches morphisms from $\pi$ to finite groups and halts with $\mathrm{false}$ exactly when there exist a finite group $H$ and a morphism $\alpha:\pi\to H$ with $\alpha(g)\ne 1_H$. Here $1_H$ denotes the identity of $H$. No residual-finiteness hypothesis is needed to run this search.


## Depends on

- [Inputs and outputs for the uniform word problem](uniform-word-problem-inputs-and-outputs.md)
- [Finitely presented group](../finite-generation-and-presentation/finitely-presented-group.md)
- [Word](word.md)
- [Free group](../../free-groups/free-group.md)

## Proof depends on

- [Inputs and outputs for the uniform word problem](uniform-word-problem-inputs-and-outputs.md)
- [Finitely presented group](../finite-generation-and-presentation/finitely-presented-group.md)

## Expansion

Separate the effective enumeration of finite groups and morphisms invoked by the proof. Specify finite data representing the groups and maps, the test that a proposed map respects the presentation, and the test for a nonidentity image of $w$. State soundness and completeness for detection of such a finite image. The proof uses these facts without separately stating their encoding or enumeration conventions.

## Sources

- M. Aschenbrenner, S. Friedl and H. Wilton, *Decision problems for 3-manifolds and their fundamental groups*, Geom. Topol. Monogr. **19** (2015), 201–236, [doi:10.2140/gtm.2015.19.201](https://doi.org/10.2140/gtm.2015.19.201), [arXiv:1405.6274](https://arxiv.org/abs/1405.6274), Section 4, proof of Lemma 4.3, PDF p. 15.
