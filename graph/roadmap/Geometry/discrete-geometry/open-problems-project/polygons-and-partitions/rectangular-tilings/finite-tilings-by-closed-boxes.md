# Finite tilings by closed boxes

Let $d\ge 2$ and $n\ge 2$ be integers. For each $i=0,\ldots,n$, choose positive real
lengths $\ell_{i1},\ldots,\ell_{id}$ and an affine isometric bijection
$T_i:\mathbb R^d\to\mathbb R^d$. Put

$$
B_i=T_i\left(\prod_{j=1}^d[0,\ell_{ij}]\right).
$$

**Definition.** The boxes $B_1,\ldots,B_n$ form a **tiling** of the outer box $B_0$ if

$$
B_0=\bigcup_{i=1}^n B_i,\qquad
\operatorname{int}(B_i)\cap\operatorname{int}(B_j)=\varnothing
\quad(1\le i<j\le n).
$$

The interiors are in $\mathbb R^d$. The boxes may share boundary points. Each box has its
own placement, and its edge lengths are the $\ell_{ij}$, not the coordinates of its vertices.

## Depends on

- [Rigid motions](../../../part-01/platonic-solids-and-regular-polytopes/isom.md)
- [Interior of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/interior-of-subset.md)

## Proof depends on

None. This defines the tiling condition, without imposing equal volumes or rational lengths.

## Sources

- The closed-box convention is defined here for the [rectangular tiling questions](README.md),
  using the rigid images of boxes in [Equal-volume boxes with distinct surface areas](equal-volume-boxes.md).
- E. D. Demaine, J. S. B. Mitchell and J. O’Rourke (eds.), *The Open Problems Project*,
  problem 78, *Rectangling a Rectangle* (25 March 2012), Statement and Further questions
  (not read; unverified), for the questions rather than the choice of coordinates.
