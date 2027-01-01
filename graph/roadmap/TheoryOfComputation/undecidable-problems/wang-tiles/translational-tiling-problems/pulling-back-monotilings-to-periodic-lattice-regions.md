# Pulling back monotilings to periodic lattice regions

Let $r\ge 0$ and $n_1,\ldots,n_r\ge 1$ be integers. Put

$$
G_0=\prod_{i=1}^r (\mathbb Z/n_i\mathbb Z),\qquad
G=\mathbb Z^2\times G_0,\qquad H=\mathbb Z^{2+r}.
$$

The empty product is trivial. Write $\pi:H\to G$ for reduction of the last $r$ coordinates
modulo their respective $n_i$, and $s:G\to H$ for the section taking least nonnegative residues.
Let $E\subseteq G_0$, $P=\mathbb Z^2\times E$ and $F\subseteq G$ be a finite tile.

Set $I=\{0,\ldots,r\}$ and $q=r+2$. Define a region and a single tile in $H\times\mathbb Z$ by

$$
P'=\pi^{-1}(P)\times(I+q\mathbb Z),\qquad
T=\bigcup_{i\in I} (D_i\times\{i\}).
$$

Here $D_0=s(F)$. For nonempty $F$, take the first cell $f_*$ of the list specifying $F$ and put

$$
D_i=s(F\setminus\{f_*\})\cup\{s(f_*)+n_i e_{2+i}\}\qquad(1\le i\le r),
$$

where $e_j$ is the $j$th coordinate vector of $H$. For empty $F$, all $D_i$ are empty.

**Theorem.** From the moduli and the coordinate lists for $E$ and $F$, one can compute $T$ and
a basis of a finite-index sublattice and coset representatives for $P'$ in $\mathbb Z^{r+3}$. The tile
$F$ tiles $P$ by translations if and only if $T$ tiles $P'$ by translations. Each tiling must
cover its region exactly once and meet no point outside it.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md) — unique coverage and the finite input conventions.
- [Cyclic product](cyclic-product.md) — the finite abelian factor specified by its moduli.
- [Group region](group-region.md) — the region given by a lattice and representatives.
- [Turing computable equals recursive](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md) — binary computation on codes of finite data.

## Proof depends on

None.

## Expansion

The missing results are computability of the tile and period data, exact coverage by lifted
translation sets, and invariance under $\ker\pi$ of the height-zero translation set in any
tiling of $P'$ by nonempty $T$.

## Sources

The equivalence for this layered tile is derived here. The following credit is for the
monotiling and periodicity conventions only:

- R. Greenfeld, T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673). Numbering of the version read, arXiv:2309.09504v2: Section 1.1 (translational monotilings, the notation $A \oplus F = E$ and strong periodicity).
