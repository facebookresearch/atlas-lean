# Continuity and compatibility equations

Take finite nonempty simple undirected graphs $G,H$ with vertex sets $U,V$ and adjacency
matrices $A,B$. For a positive integer $t$, use variables $X_p$ indexed by **all** subsets
$p\subseteq U\times V$ of size at most $t$. Put $p+ab=p\cup\{(a,b)\}$, so adjoining an
existing pair leaves the index unchanged.

The equation $\mathrm{Cont}(0)$ is $X_\varnothing=1$. For $1\le \ell\le t$, use every
$p$ of size $\ell-1$, $a\in U$ and $b\in V$. The continuity equations $\mathrm{Cont}(\ell)$ are

$$
 X_p=\sum_{b'\in V} X_{p+ab'}=\sum_{a'\in U} X_{p+a'b}.
$$

The compatibility equations $\mathrm{Comp}(\ell)$ are

$$
 \sum_{a'\in U} A_{aa'} X_{p+a'b}=\sum_{b'\in V} X_{p+ab'} B_{b'b}.
$$

Use ordinary arithmetic for nonnegative real variables. In the Boolean reading all variables
are bits, sums are disjunctions and products are conjunctions. For $\mathrm{Comp}^c(\ell)$
substitute the two loop-free complement matrices for $A,B$.

## Depends on

- [Finite simple graphs](../../../complexity-classes/weisfeiler-leman-complexity/graph.md)
- [Adjacency matrices](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/adjacency-matrix/adjacency-matrix.md)

## Proof depends on

None.

## Sources

- M. Grohe and M. Otto, [*Pebble Games and Linear Equations*](https://arxiv.org/pdf/1204.1990v3),
  *Journal of Symbolic Logic* 80(3) (2015), 797–844. Locators in arXiv:1204.1990v3: §5, pp. 20–21, set indices and displays Cont(0), Cont(ℓ), Comp(ℓ); §5.3, p. 47, complement equations; §3.1, p. 10, Boolean arithmetic.
