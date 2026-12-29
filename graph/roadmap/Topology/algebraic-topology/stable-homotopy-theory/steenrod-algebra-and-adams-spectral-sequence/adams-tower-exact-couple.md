# Exact couple of the mod-p Adams tower

Let $p$ be a prime and $Y$ a bounded-below spectrum with finite-dimensional
mod-$p$ cohomology in each degree. Write the triangles of a mod-$p$ Adams
resolution of $Y$ as

$$
Y_{s+1}\xrightarrow{i_s}Y_s\xrightarrow{g_s}K_s
  \xrightarrow{\partial_s}\Sigma Y_{s+1},\qquad Y_0=Y.
$$

Extend the tower to $s<0$ by $Y_s=Y$, $i_s=\mathrm{id}_Y$ and $K_s=0$.
Write $\pi_n Z=[\Sigma^n\mathbb S,Z]$ for stable homotopy classes of maps
from the suspended sphere spectrum. For integers $s,t$, set

$$
D_1^{s,t}=\pi_{t-s}Y_s,\qquad E_1^{s,t}=\pi_{t-s}K_s.
$$

The following maps form an exact couple:

$$
D_1^{s+1,t+1}\xrightarrow{(i_s)_*}D_1^{s,t}
  \xrightarrow{(g_s)_*}E_1^{s,t}
  \xrightarrow{(\partial_s)_*}D_1^{s+1,t}.
$$

The last map uses desuspension after postcomposition. The first differential
is $(g_{s+1})_* (\partial_s)_*$. On the successive derived couples the
differentials have the form

$$
d_r:E_r^{s,t}\longrightarrow E_r^{s+r,t+r-1}\qquad (r\ge 1).
$$

## Depends on

- [Mod-p Adams resolution of a spectrum](adams-resolution.md)
- [Homotopy groups of a spectrum](../stable-homotopy-groups.md)
- [Exact couples](../../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)
- [Spectral sequence pages and indexing](../../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md)

## Proof depends on

- [Triangulated structure on the stable homotopy category](../spectra-and-framed-bordism/triangulated-structure-stable-homotopy-category.md)
- [Exact couples](../../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md)

## Sources

- J. F. Adams, *On the structure and applications of the Steenrod algebra*, Commentarii Mathematici Helvetici **32** (1958), 180–214, Theorem 2.1, for the differential grading in the case of spaces.
- D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, 2nd ed., AMS Chelsea Publishing, 2004, Chapter 2, Section 2.1, (2.1.6) and the text immediately following it.
