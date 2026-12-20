# Reading a row label at a vertex of an admissible path

Let $\pi=(v_0,\ldots,v_r)$ be an admissible path in a simple graph on a finite totally ordered vertex set $V$. Take an integer $d>1$ and a position labelling $\kappa:\{0,\ldots,r\}\to\{1,\ldots,d\}$. On the set $V_\pi=\{v_0,\ldots,v_r\}$ of visited vertices define the **vertex labelling** by

$$
\kappa_\pi(z)=\kappa(i)\quad\text{for the unique }i\in\{0,\ldots,r\}\text{ with }v_i=z.
$$

Theorem 2 of Rauh’s arXiv version writes $\kappa(x)$ and $\kappa(y)$ for these values at the endpoints, that is, $\kappa_\pi(x)=\kappa(0)$ and $\kappa_\pi(y)=\kappa(r)$ for $x=v_0$ and $y=v_r$.

## Depends on

- [Admissible paths for generalized binomial edge ideals](admissible-path.md), for the injective position map.
- [The vertex list of a walk in a simple graph](../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/vertex-list-of-a-walk.md)
- [Bijective function](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md), for the position map with codomain restricted to the visited vertices.
- [A function on a nonempty set has a left inverse if and only if it is injective](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/one-sided-inverses.md), for recovering the position of a visited vertex.

## Proof depends on

None; this is a definition.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Equiv.ofInjective` and `Equiv.ofInjective_symm_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Set.lean#L544-L557), for the inverse on the range of $i\mapsto v_i$ and its value on $v_i$. The vertex labelling is the position labelling composed with this inverse.
- F. Chaudhry and R. Irfan, [*On the generalized binomial edge ideals of generalized block graphs*](https://imar.ro/journals/Mathematical_Reports/Pdfs/2020/3_4/16.pdf), *Mathematical Reports* **22** (72) (2020), nos. 3–4, 381–394, §2, p. 384, the path product assigning the row at each internal position and the basis display using $\kappa(j),\kappa(i)$ at the endpoint vertices $j,i$. Definition 2.1(1) on the same page requires distinct vertices.
- J. Rauh, [*Generalized binomial edge ideals*](https://arxiv.org/pdf/1210.7960v1), arXiv:1210.7960v1 (30 October 2012), §1, p. 1, for the row count; §2, p. 2, the vertex notation following Definition 1 and its use in Theorem 2. [Journal version](https://doi.org/10.1016/j.aam.2012.08.009), *Advances in Applied Mathematics* **50** (2013), no. 3, 409–414 (not read; unverified).
