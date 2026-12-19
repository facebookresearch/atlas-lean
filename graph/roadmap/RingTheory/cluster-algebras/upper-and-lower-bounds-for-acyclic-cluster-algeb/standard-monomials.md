# Standard monomials in exchange pairs

Let $\Sigma$ be a BFZ seed and take its $n$ exchange pairs $(x_j,x'_j)$. A monomial in these $2n$ generators is **standard** when it does not use both members of any one pair. More explicitly, for exponents $u_j,v_j\geq0$, the monomial $\prod_j x_j^{u_j}(x'_j)^{v_j}$ is standard if for every $j$ at least one of $u_j,v_j$ is zero.

## Depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [The lower bound from one-step exchange variables](one-step-lower-bound.md)

## Proof depends on

None; this page defines the object.

## Expansion

The indexing is by formal monomials in the paired generators; their values in the lower bound are the elements compared for independence. For a totally mutable acyclic seed, the [standard monomial basis of the cluster algebra](standard-monomial-basis-of-the-cluster-algebra.md) uses those same evaluations as a basis of the algebra generated across the mutation class. The underlying construction still rests on the [one-step exchange variables](one-step-exchanges.md) and the [lower bound they generate with the initial variables](one-step-lower-bound.md).

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), arXiv:math/0305434v3 (21 January 2004), §1.4, Definition 1.15, p. 7. Published in *Duke Mathematical Journal* 126 (2005), 1–52.
