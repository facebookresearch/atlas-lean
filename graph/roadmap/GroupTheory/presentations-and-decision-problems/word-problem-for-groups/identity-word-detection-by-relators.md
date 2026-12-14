# Identity-word detection by relator consequences

For a finite presentation $P=\langle A\mid R\rangle$ of a group $\pi$ and a word $w\in F(A)$, use the [input and output conventions](uniform-word-problem-inputs-and-outputs.md). There is a procedure, uniform in $(P,w)$, that searches the consequences of the relators and halts with $\mathrm{true}$ exactly when $w$ represents the identity of $\pi$. No residual-finiteness hypothesis is needed for this search.


## Depends on

- [Inputs and outputs for the uniform word problem](uniform-word-problem-inputs-and-outputs.md)
- [Finitely presented group](../finite-generation-and-presentation/finitely-presented-group.md)
- [Word](word.md)
- [Free group](../../free-groups/free-group.md)

## Proof depends on

- [Finitely presented group](../finite-generation-and-presentation/finitely-presented-group.md)
- [Free group](../../free-groups/free-group.md)

## Expansion

Separate the effective enumeration and the soundness and completeness of identity detection that the cited proof uses. Specify how inverse relators are treated and how the comparison with $w$ is made in $F(A)$; the phrase “products of conjugates of elements in R” in the source must not be interpreted as literal equality of unreduced word strings. The proof invokes this search without separately stating these effectiveness facts.

## Sources

- M. Aschenbrenner, S. Friedl and H. Wilton, *Decision problems for 3-manifolds and their fundamental groups*, Geom. Topol. Monogr. **19** (2015), 201–236, [doi:10.2140/gtm.2015.19.201](https://doi.org/10.2140/gtm.2015.19.201), [arXiv:1405.6274](https://arxiv.org/abs/1405.6274), Section 4, proof of Lemma 4.3, PDF p. 15.
