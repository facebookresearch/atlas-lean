# Replacing an oriented local diagram inside a disk

Let $\Delta\subset\mathbb R^2$ be a closed disk with smooth boundary. An *oriented local diagram* $P$ in $\Delta$ consists of finitely many labelled smooth immersed arcs $\tau_1,\dots,\tau_m:[0,1]\to\Delta$ with the following properties. The arc $\tau_k$ meets $\partial\Delta$ only at $\tau_k(0)$ and $\tau_k(1)$, and it is transverse to $\partial\Delta$ there; these $2m$ points are different. There are finitely many double points, all in the interior of $\Delta$; at each of them two branches cross transversely, one of the two is marked as the branch that passes over, and no third branch passes through it. Two local diagrams $P$ and $P'$ in $\Delta$ *agree at the boundary* if they have the same number of arcs and, for every $k$, the arcs $\tau_k$ and $\tau'_k$ are equal near $0$ and near $1$.

Let $D$ be a regular [oriented link diagram](oriented-link-diagram-and-crossing-sign.md) of a smooth link $L$ with labelled components, and suppose that the parts of $D$ in $\Delta$ are, with their orientations and over/under markings, the arcs of a local diagram $P$. Let $P'$ be a local diagram in $\Delta$ that agrees with $P$ at the boundary, and let $D'$ be obtained from $D$ by replacing each arc $\tau_k$ by $\tau'_k$. Then:

1. $D'$ is a regular oriented link diagram with the same labelled components as $D$. It is the diagram of a smooth oriented link $L'$ that equals $L$ outside $\Delta\times\mathbb R$.
2. The crossings of $D'$ outside $\Delta$ are those of $D$, with the same signs, and its crossings in $\Delta$ are those of $P'$. So, with $c$ the number of crossings and $w$ the writhe, $c(D')-c(D)=c(P')-c(P)$ and $w(D')-w(D)=w(P')-w(P)$.
3. Replacing $P'$ by $P$ in $D'$ gives $D$.

## Depends on

- [Oriented link diagram, crossing sign, and writhe](oriented-link-diagram-and-crossing-sign.md)
- [Regular projections](../knot-diagrams/is-regular-projection.md)
- [Parametrized link](../knots-links-and-ambient-isotopy/parametrized-link.md)

## Proof depends on

- [Regular projections](../knot-diagrams/is-regular-projection.md), for the conditions that are checked
- A smooth function on an interval with given values at finitely many points and given behaviour near the ends exists, by smooth bump functions (`exists_contDiff_tsupport_subset` in Mathlib), for the heights of the link $L'$

## Expansion

Compare the definition of a local diagram with the usual definition of a tangle diagram, and cite one with an exact locator.

## Sources

- G. Burde, H. Zieschang and M. Heusener, *Knots*, 3rd ed., De Gruyter Studies in Mathematics 5 (2014), Chapter 1, [doi:10.1515/9783110270785](https://doi.org/10.1515/9783110270785) (not read; unverified): background, for regular projections and local changes of a diagram.
- The definitions in this form, the three items and their proofs are derived here.
