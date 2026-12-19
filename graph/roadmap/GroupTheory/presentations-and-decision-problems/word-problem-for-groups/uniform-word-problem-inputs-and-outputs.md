# Inputs and outputs for the uniform word problem

Let $\mathcal G$ be a class of [finitely presented groups](../finite-generation-and-presentation/finitely-presented-group.md). The [word problem](README.md) in $\mathcal G$ takes as input a finite presentation $P=\langle A\mid R\rangle$ of a group $\pi$ in $\mathcal G$ and a [word](word.md) $w\in F(A)$, where $F(A)$ is the [free group](../../free-groups/free-group.md) on the finite set of generators $A$ and $R$ is a finite list of relators. Its output determines whether $w$ represents the identity of $\pi$: the Boolean output is $\mathrm{true}$ for identity and $\mathrm{false}$ for nonidentity.

The word problem is **uniformly solvable** in $\mathcal G$ if one algorithm solves this problem for every such input. This definition does not require an algorithm deciding whether a finite presentation describes a group in $\mathcal G$.

## Depends on

- [Finitely presented group](../finite-generation-and-presentation/finitely-presented-group.md)
- [Word](word.md)
- [Free group](../../free-groups/free-group.md)
- [Word problem for groups](README.md)

## Proof depends on

None (definition).

## Expansion

Specify an effective encoding of finite generator lists, finite relator lists, words and Boolean outputs, including the empty lists and the empty word. Specify the conventions for partial computability on encoded presentation–word pairs. Definition 1.2 specifies the inputs and the question to be answered but does not fix a coding scheme.

## Sources

- M. Aschenbrenner, S. Friedl and H. Wilton, *Decision problems for 3-manifolds and their fundamental groups*, Geom. Topol. Monogr. **19** (2015), 201–236, [doi:10.2140/gtm.2015.19.201](https://doi.org/10.2140/gtm.2015.19.201), [arXiv:1405.6274](https://arxiv.org/abs/1405.6274), Section 1, Definition 1.2(1) and the paragraph defining uniform solvability, PDF pp. 5–6.
