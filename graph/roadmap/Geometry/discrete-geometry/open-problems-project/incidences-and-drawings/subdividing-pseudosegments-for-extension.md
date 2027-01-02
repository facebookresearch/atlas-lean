# Subdividing pseudosegments for extension

**Question as posed (TOPP 34).** Given $n$ planar pseudosegments (finite-length arcs, any two meeting at most once), choose distinct original intersection points to designate as vertices and subdivide the incident arcs there. What is the worst-case minimum number of selected points needed for the resulting pieces to extend to a pseudoline arrangement? Each selected point counts once, even when it subdivides two arcs.

Precisely, an *arc* is a set $\gamma=\varphi([0,1])$ for an injective [continuous map](../../../../Topology/topological-spaces/continuous-map.md) $\varphi:[0,1]\to\mathbb R^2$ into the [plane](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/plane.md) that has [bounded variation](../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md) on $[0,1]$, so that the arc has finite length, and a *pseudosegment arrangement* of size $n\ge1$ is a set $\Gamma$ of $n$ arcs any two of which have at most one common point. Its *intersection points* are the points that lie on at least two arcs of $\Gamma$. For a set $M$ of intersection points, the *pieces* of $\Gamma$ at $M$ are the closures of the [connected](../../../../Topology/general-topology/connectedness/connected-space.md) components of $\gamma\setminus M$, for $\gamma\in\Gamma$. A *pseudoline* is a set $\ell=\psi(\mathbb R)$ for an injective continuous map $\psi:\mathbb R\to\mathbb R^2$ with $|\psi(t)|\to\infty$ as $t\to\infty$ and as $t\to-\infty$. The pieces at $M$ *extend* if there are pseudolines $\ell_P$, one for each piece $P$, such that $P\subseteq\ell_P$ and any two of them have at most one common point; they need not cross at that point.

Let $f(\Gamma)$ be the least number of points of a set $M$ at which the pieces extend, and $f(\Gamma)=\infty$ if there is no such set. A point of $M$ counts once however many arcs pass through it, and the number of pieces plays no part. The question asks for the worst case

$$
g(n)=\sup\{f(\Gamma):\Gamma\text{ a pseudosegment arrangement of size }n\}\in\{0,1,2,\dots\}\cup\{\infty\}
$$

as a function of $n$. It does not assume that every arrangement has a set $M$ at which the pieces extend.

## Depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): arcs and pseudolines are images of injective continuous maps.
- [The Euclidean plane](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the pieces are closures of connected components.
- [Function of bounded variation on a set](../../../../MeasureTheory/real-functions/bounded-variation-and-total-variation/bounded-variation-on.md): finite length of the parametrised arcs.

## Proof depends on

The question does not assume an answer.

## Sources

- [The Open Problems Project, problem 34](https://topp.openproblem.net/p34).
