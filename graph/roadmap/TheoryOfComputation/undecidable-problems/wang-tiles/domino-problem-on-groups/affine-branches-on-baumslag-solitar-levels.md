# Computing affine branches on Baumslag–Solitar levels

Use Aubrun and Kari's presentation $BS(m,n)=\langle a,b\mid a^m b=b a^n\rangle$, with $m,n>0$. The level $L_g$ is the subgraph of the Cayley graph induced by the coset $g\langle a\rangle$. The level $L_{gb}$ is a predecessor of $L_g$. A tile at $g$ colors the edges of the two paths spelled by $a^m b$ and $b a^n$ starting at $g$.

In the scalar construction a level represents a real number by the limit of label averages along a sequence of intervals of increasing length. In the $BS(3,2)$ example, let $u_1,u_2$ be the top labels, $v_1,v_2,v_3$ the bottom labels and $c,d$ the left and right carries. A tile multiplying by $q$ satisfies

$$
q\,\frac{u_1+u_2}{2}+c=\frac{v_1+v_2+v_3}{3}+d.
$$

## Depends on

- [Baumslag–Solitar groups](../../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/baumslag-solitar-group.md)
- [Cayley digraph](../../../../GraphTheory/algebraic-graph-theory/part-01/directed-cayley-graph.md)
- [Wang tilings of finitely generated groups and the domino problem](wang-tilings-of-finitely-generated-groups-and-th.md)
- [Immortal points of rational piecewise affine maps](immortal-points-of-rational-piecewise-affine-maps.md)

## Proof depends on

None.

## Expansion

The construction to break down is the adaptation in §4 from scalar labels to a rational affine branch $f_i$ on its square $U_i$: the top edge labels represent a vector in $U_i$ and the tiles compute $f_i$. Distinguish the local constraint from the assembly of a valid tiling on the whole group.

## Sources

- Nathalie Aubrun and Jarkko Kari, [“Tiling problems on Baumslag-Solitar groups”](https://doi.org/10.4204/EPTCS.128.12), MCU 2013, EPTCS 128, §2.1, pp. 37–38 (levels and allowed edge patterns), §§3.1–3.2, pp. 39–40 (interval averages and equation (1)), and §4, pp. 44–45 (affine branches on squares).
