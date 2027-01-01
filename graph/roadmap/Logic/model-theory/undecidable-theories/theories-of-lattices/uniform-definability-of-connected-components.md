# Uniform first-order definability of connectedness in effectively open Euclidean lattices

For each integer $n\ge1$, let $L_n=(\mathcal U_n;\subseteq)$ be the [lattice of effectively open subsets](effectively-open-euclidean-lattice.md) of $\mathbb R^n$ in the inclusion language. Connectedness refers to the ordinary Euclidean topology, with the empty set counted as connected. A connected component of a set $V$ is a maximal nonempty connected subset of $V$; the empty set has no components.

There are parameter-free first-order formulas $C(u)$ and $K(u,v)$ in the language with equality and inclusion, the same formulas for all dimensions, such that for every integer $n\ge1$ and every $U,V\in\mathcal U_n$,

$$
L_n\models C(U)\quad\Longleftrightarrow\quad U\text{ is connected},
$$

and

$$
L_n\models K(U,V)\quad\Longleftrightarrow\quad U\text{ is a connected component of }V.
$$

The components of a member of $\mathcal U_n$ belong to $\mathcal U_n$ by [Connected components of effectively open Euclidean sets are effectively open](components-of-effectively-open-euclidean-sets-are-effectively-open.md).

## Depends on

- [The lattice of effectively open Euclidean sets](effectively-open-euclidean-lattice.md)

## Proof depends on

- [Connected components of effectively open Euclidean sets are effectively open](components-of-effectively-open-euclidean-sets-are-effectively-open.md)

## Expansion

Add intermediate pages for recognizing finite sets of computable points and for recognizing bounded connected effectively closed sets, where effectively closed sets are complements of effectively open sets. Then compare the statement with the cited article.

## Sources

- Oleg Kudinov and Victor Selivanov, "First Order Theories of Some Lattices of Open Sets", <https://arxiv.org/abs/1705.04564v3>: Section 4.2, Corollary 10 and the discussion of definability preceding it.
