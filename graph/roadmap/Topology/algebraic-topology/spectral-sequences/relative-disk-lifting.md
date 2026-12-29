# Lifting a disk homotopy with prescribed boundary values

Let $p\colon E\to B$ be a Serre fibration and $I=[0,1]$. For an integer $n\ge 0$, let $D^n$ be the closed unit disk in $\mathbb R^n$. Set

$$
A=(D^n\times\{0\})\cup(\partial D^n\times I)\subset D^n\times I.
$$

Suppose $H\colon D^n\times I\to B$ and $g\colon A\to E$ are continuous and $p\circ g=H|_A$. There exists a continuous map $L\colon D^n\times I\to E$ with

$$
p\circ L=H,\qquad L|_A=g.
$$

The lift on the boundary may vary with time. For $n=0$ the boundary is empty and only the starting point is prescribed.

## Depends on

- [Serre fibrations](../homotopy-theory/serre-fibration.md)
- [The disk and its boundary](../../not-yet-classified/disk-boundary/disk-boundary-pair.md)
- [Homotopy of continuous maps](../homotopy-theory/homotopy.md)
- [Subspace topology](../../topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): the two parts of $A$ carry a single prescribed lift.

## Proof depends on

- [Homeomorphisms](../../topological-spaces/homeomorphism.md): the two cylinder pairs have the same ambient cylinder, with distinguished subspaces $D^n\times\{0\}$ and $A$ respectively.
- [Path lifting for a Serre fibration](../homotopy-theory/serre-fibrations/exists-path-lift.md): the case $n=0$.

## Sources

- Haynes Miller, [*Lectures on Algebraic Topology*](https://math.mit.edu/~hrm/papers/lectures-905-906.pdf#page=163), MIT, August 27, 2021, Definition 48.2 and Proposition 48.6 (2)–(3), pp. 157–158, for the lifting property of the disk relative to its boundary.
