# Reading a row label at a vertex of an admissible path

Let $\pi=(v_0,\ldots,v_r)$ be an admissible path in a simple graph on a finite totally ordered vertex set $V$. Take an integer $d>1$ and a position labelling $\kappa:\{0,\ldots,r\}\to\{1,\ldots,d\}$. On the set $V_\pi=\{v_0,\ldots,v_r\}$ of visited vertices define the **vertex labelling** by

$$
\kappa_\pi(z)=\kappa(i)\quad\text{for the unique }i\in\{0,\ldots,r\}\text{ with }v_i=z.
$$

Rauh's Theorem 2 writes $\kappa(x)$ and $\kappa(y)$ for these values at the endpoints, that is, $\kappa_\pi(x)=\kappa(0)$ and $\kappa_\pi(y)=\kappa(r)$ for $x=v_0$ and $y=v_r$.

## Depends on

- [Admissible paths for generalized binomial edge ideals](admissible-path.md), for the injective position map.
- [The vertex list of a walk in a simple graph](../../../../GraphTheory/paths-cycles-connectivity/walks-and-paths/vertex-list-of-a-walk.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md), for the position map with codomain restricted to the visited vertices.

## Proof depends on

None; this is a definition.

## Sources

- J. Rauh, [*Generalized binomial edge ideals*](https://arxiv.org/pdf/1210.7960v1), arXiv:1210.7960v1 (30 October 2012), §1, p. 1, for the row count; §2, p. 2, the vertex notation following Definition 1 and its use in Theorem 2. [Journal version](https://doi.org/10.1016/j.aam.2012.08.009), *Advances in Applied Mathematics* **50** (2013), no. 3, 409–414 (not read; unverified).
