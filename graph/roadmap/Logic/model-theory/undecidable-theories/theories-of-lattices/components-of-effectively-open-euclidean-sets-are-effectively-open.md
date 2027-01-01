# Connected components of effectively open Euclidean sets are effectively open

Let $n\ge1$ and use the [lattice of effectively open subsets](effectively-open-euclidean-lattice.md) $\mathcal U_n$ of $\mathbb R^n$, with the rational balls $\beta_n(i)$ and the sets $\pi_n(e)$. Connectedness refers to the Euclidean topology, and a connected component of a set $V$ is a maximal nonempty connected subset of $V$.

For every $V\in\mathcal U_n$, each connected component of $V$ belongs to $\mathcal U_n$. Moreover, there is an algorithm that takes an index $e$ with $V=\pi_n(e)$ and a point $x\in\mathbb Q^n\cap V$ and returns an index of the component of $V$ that contains $x$.

Every component contains a point of $\mathbb Q^n$, since it is open and nonempty.

## Depends on

- [The lattice of effectively open Euclidean sets](effectively-open-euclidean-lattice.md)

## Proof depends on

- [Connected sets](../../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md), for the components and for unions of chains of balls: the union of two connected sets that meet is connected (`IsConnected.union` in Mathlib)
- [Path-connected space](../../../../Topology/general-topology/connectedness/path-connected-space.md): a nonempty open Euclidean ball is path connected by line segments, hence connected
- [The rationals embed densely into the real line](../../../../Topology/ordered-topological-spaces/the-rational-numbers-as-a-dense-subspace-of-the/the-rationals-embed-densely-into-the-real-line.md), applied in each of the $n$ coordinates, for a rational point in every nonempty open subset of $\mathbb R^n$
- [Standard enumeration of the recursively enumerable sets](../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/enum-re.md) and the [Parametrized s-m-n theorem](../../../../TheoryOfComputation/computability/exists-computable-code.md), for computing an index of the component uniformly from $e$ and $x$

## Expansion

A source check compares the statement with the cited article.

## Sources

- Oleg Kudinov and Victor Selivanov, "First Order Theories of Some Lattices of Open Sets", <https://arxiv.org/abs/1705.04564v3>, Section 4.1, Lemma 8 (not read; unverified), as background.

The statement in this form and its proof are derived here.
