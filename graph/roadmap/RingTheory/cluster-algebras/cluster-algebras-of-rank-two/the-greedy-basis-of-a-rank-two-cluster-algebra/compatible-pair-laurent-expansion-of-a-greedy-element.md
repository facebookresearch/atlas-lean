# Compatible pairs give the Laurent expansion of a greedy element

**Theorem (Lee–Li–Zelevinsky, Theorem 1.11).** Let $b,c$ be positive integers and $(a_1,a_2)\in\mathbb Z^2$. In the coefficient-free rank-two cluster algebra $\mathcal A(b,c)$, take the greedy element $x[a_1,a_2]$ relative to the initial cluster $\{x_1,x_2\}$ with $x_0x_2=1+x_1^b$ and $x_1x_3=1+x_2^c$.

Put $w=\max(a_1,0)$ and $h=\max(a_2,0)$. Let $D$ be the maximal Dyck path of size $w\times h$: the highest lattice path from $(0,0)$ to $(w,h)$ using unit east and north steps without going above the joining segment. Let $D_1$ and $D_2$ be its horizontal and vertical edge sets. For vertices $P,Q$ on $D$, follow the path forward from $P$ to $Q$, wrapping from the end to the start when needed. If $P=Q$, make a full circuit. Regard the starting and ending vertices of $D$ as the same vertex for this traversal. Write $(PQ)_1$ and $(PQ)_2$ for the horizontal and vertical edges traversed and $PQ^\circ$ for the interior vertices of that subpath.

Call $S_1\subseteq D_1$ and $S_2\subseteq D_2$ compatible if the following holds for every $u\in S_1$ and $v\in S_2$. With $E$ the left endpoint of $u$ and $F$ the upper endpoint of $v$, there is a vertex $A\in EF^\circ$ for which at least one of the equalities holds:

$$
|(AF)_1|=b|(AF)_2\cap S_2|,\qquad |(EA)_2|=c|(EA)_1\cap S_1|.
$$

Then the Laurent expansion is

$$
x[a_1,a_2]=x_1^{-a_1}x_2^{-a_2}\sum_{(S_1,S_2)\,\text{compatible}} x_1^{b|S_2|}x_2^{c|S_1|}.
$$

## Depends on

- [Existence and uniqueness for the greedy coefficient recurrence](pointed-coefficients-determine-a-greedy-element.md)
- [Rank-two exchange recurrence](../rank-two-seq.md)

## Sources

- Kyungyong Lee, Li Li and Andrei Zelevinsky, [*Greedy elements in rank 2 cluster algebras*](https://doi.org/10.1007/s00029-012-0115-1), *Selecta Mathematica (N.S.)* **20** (2014), no. 1, 57–82. [arXiv:1208.2391v3](https://arxiv.org/pdf/1208.2391v3), §1, Dyck path and subpath conventions, pp. 5–6; Definition 1.10, (1.14), and Theorem 1.11, (1.15), p. 6.
