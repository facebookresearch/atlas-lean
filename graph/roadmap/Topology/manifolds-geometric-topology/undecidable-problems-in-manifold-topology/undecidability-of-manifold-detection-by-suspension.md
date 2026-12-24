# Deciding whether a finite simplicial complex is a manifold is undecidable

There is no algorithm that halts on every finite abstract simplicial complex $M$ and decides whether its geometric realization $|M|$ is homeomorphic to a topological manifold.

The input is a finite list of faces, with no prescribed dimension and no promise that the realization is a manifold. For the vertex set $V=\bigcup_{\sigma\in M}\sigma$, take $|M|$ to be the union in $\mathbb R^V$ of the convex hulls of $\{e_v:v\in\sigma\}$ over the nonempty faces $\sigma\in M$, with the subspace topology. Here $e_v$ is the coordinate unit vector at $v$. The union is empty when there are no nonempty faces.

A topological manifold here is Hausdorff, second countable and locally Euclidean of some fixed dimension, without boundary. Connectedness is not required.

## Depends on

- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Subspace topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Closed manifold, not required to be connected](../closed-topological-manifold.md)
- [Homeomorphism](../../topological-spaces/homeomorphism.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Homology spheres indexed by group words](homology-spheres-indexed-by-group-words.md)
- [Simplicial suspension of the word complexes](simplicial-suspension-of-the-word-complexes.md)
- [Essential loops near a suspension vertex](essential-loops-near-a-suspension-vertex.md)
- [Novikov–Boone theorem (unsolvability of the word problem)](../../../GroupTheory/presentations-and-decision-problems/word-problem-for-groups/novikov-unsolvable.md)

## Sources

- Bjorn Poonen, [*Undecidable problems: a sampler*](https://doi.org/10.1017/CBO9780511756306.015), in *Interpreting Gödel: Critical Essays*, Cambridge University Press, 2014, pp. 211–241, [§7.2, p. 11 of arXiv:1204.0299v2](https://arxiv.org/pdf/1204.0299v2#page=11) (manifold detection on arbitrary finite complexes and the reduction by suspension).
- *Combinatorial Methods in Algebraic Topology*, lecture notes (PDF of 9 July 2009), [§1, pp. 2–3, construction after Exercise 1.9](https://math.ucr.edu/~jbergner/SPWM09.pdf#page=3) (coordinate simplices of nonempty faces), and [§2, p. 5](https://math.ucr.edu/~jbergner/SPWM09.pdf#page=5) (subspace topology).
