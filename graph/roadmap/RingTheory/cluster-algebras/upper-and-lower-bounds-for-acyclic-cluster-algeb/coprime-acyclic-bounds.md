# The two seed bounds agree for a coprime acyclic seed

Let $\Sigma$ be an acyclic BFZ seed over $D=\mathbb Z[\mathbb P]$. Assume that its exchange polynomials $P_1,\ldots,P_n$ are pairwise coprime in $D[x_1,\ldots,x_n]$ (BFZ’s coprime-seed condition). This means that for $i\ne j$ every common divisor of $P_i$ and $P_j$ is a unit, of the form $\pm p$ with $p\in\mathbb P$. It does not require the Bézout condition $(P_i,P_j)=D[\mathbf x]$. Then the two subalgebras of the ambient field are equal:

$$L(\Sigma)=U(\Sigma).$$

This compares the bounds at one seed, using its initial cluster and its one-step exchanges.

## Depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [The upper bound from the adjacent Laurent rings](seed-laurent-intersection.md)
- [The lower bound from one-step exchange variables](one-step-lower-bound.md)
- [Acyclicity of a seed from its exchange matrix](acyclic-seed.md)

## Proof depends on

- [One-step cluster exchanges over a coefficient group ring](one-step-exchanges.md)
- [The upper bound from the adjacent Laurent rings](seed-laurent-intersection.md)
- [Standard monomials in exchange pairs](standard-monomials.md)
- [Standard monomials span the lower bound](straightening.md)
- [A finite digraph is acyclic if and only if it has a topological order](../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/is-acyclic-iff-exists-is-topological-ord.md)

## Expansion

The rank induction in §6 uses an acyclic numbering, specialization of one variable, and the divisibility step in Lemma 6.7 that uses coprimality.

## Sources

- A. Berenstein, S. Fomin and A. Zelevinsky, [*Cluster algebras III: Upper bounds and double Bruhat cells*](https://arxiv.org/pdf/math/0305434v3), arXiv:math/0305434v3 (21 January 2004), §1.2, Definition 1.4, p. 4; §1.4, Theorem 1.18, p. 7; proof in §6, pp. 30–35. Published in *Duke Mathematical Journal* 126 (2005), 1–52.
