# Representation of a set

A *representation* of a set $X$ is a surjective partial function
$\delta_X:\subseteq\mathbb N^{\mathbb N}\to X$. Here $\mathbb N^{\mathbb N}$ is the
set of sequences of natural numbers. Surjectivity says that for every $x\in X$
there is a sequence $p$ in the domain of $\delta_X$ with $\delta_X(p)=x$.
Such a sequence is a *name* of $x$. Not every sequence has to name a point,
and a point may have more than one name.

## Related topics

- [Represented space](represented-space.md)
- [Realizers of multivalued problems](represented-spaces-and-realizers.md)

## Sources

- [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*, arXiv:1707.03202v4, 7 December 2018](https://arxiv.org/abs/1707.03202v4): Definition 2.1 and the naming convention following it (p. 4). Published in V. Brattka and P. Hertling (eds.), *Handbook of Computability and Complexity in Analysis*, Springer, 2021, pp. 367–417, [doi:10.1007/978-3-030-59234-9_11](https://doi.org/10.1007/978-3-030-59234-9_11). Locators refer to arXiv v4.
