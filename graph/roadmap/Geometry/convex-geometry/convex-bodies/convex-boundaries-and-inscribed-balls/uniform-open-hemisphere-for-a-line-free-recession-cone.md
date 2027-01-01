# Uniform open hemisphere for a line-free recession cone

Let $C\subseteq\mathbb R^3$ be nonempty, closed, convex and unbounded. Suppose
$C$ contains no affine line: there are no $p\in C$ and $w\ne 0$ such that
$p+tw\in C$ for all $t\in\mathbb R$. No interior point of $C$ is required.

A unit recession direction of $C$ is a vector $v$ with $\|v\|=1$ such that
$p+tv\in C$ for every $p\in C$ and every $t\ge 0$.

There are a unit vector $u\in\mathbb R^3$ and a number $a>0$ such that

$$
\langle u,v\rangle\ge a
$$

for every unit recession direction $v$ of $C$. Thus all these directions lie
in the same open hemisphere, with one positive lower bound for their inner
products with its center.

## Depends on

- [Convex set](../../convex-set.md)
- [Recession cone](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/recession-cone.md)

## Proof depends on

- [A closed unbounded convex set has a recession direction](recession-direction-of-closed-unbounded-convex-set.md)
- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md)
- [Convex hull of a compact set is compact](../../exposed-and-extreme-faces/straszewicz-s-theorem/convex-hull-of-compact.md)
- [Strict separation of a point from a closed convex set](../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md)
- [Riesz representation theorem for Hilbert spaces](../../../../Analysis/hilbert-spaces/riesz-representation-hilbert.md)

## Expansion

Distinguish two questions: why does the convex hull of the unit directions
miss the origin, and how large a common margin can one choose?

## Sources

The uniform bound is derived here. The exercise below gives the surface problem
that motivates it.

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), arXiv:2012.11814v7, §12D, Exercise 12.19, p. 109, with its semisolution, p. 198 (not read; unverified).
