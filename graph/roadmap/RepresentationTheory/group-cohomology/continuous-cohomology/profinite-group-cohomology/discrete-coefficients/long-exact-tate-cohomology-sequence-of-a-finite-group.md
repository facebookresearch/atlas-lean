# The long exact Tate cohomology sequence of a finite group

Let $G$ be a finite group, $R$ a commutative ring and $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ a short exact
sequence of $R$-linear representations of $G$ (for $R = \mathbb{Z}$, of $G$-modules). For every integer $n$ let
$\delta \colon \hat H^n(G, C) \to \hat H^{n+1}(G, A)$ be the connecting homomorphism of the short exact sequence of
Tate complexes, the complete complexes in all degrees $n \in \mathbb{Z}$ obtained by joining the inhomogeneous chains
and cochains of $G$ by the norm map, whose cohomology in degree $n$ is the
[Tate cohomology group](../../../tate-cohomology-and-the-herbrand-quotient/tate-cohomology.md) $\hat H^n(G, -)$. Then the
sequence, unbounded in both directions,

$$
\cdots \to \hat H^n(G, A) \xrightarrow{f_*} \hat H^n(G, B) \xrightarrow{g_*} \hat H^n(G, C) \xrightarrow{\delta} \hat H^{n+1}(G, A) \to \cdots
\qquad (n \in \mathbb{Z})
$$

is exact: for every integer $n$ it is exact at $\hat H^n(G, B)$, at $\hat H^n(G, C)$ and at $\hat H^{n+1}(G, A)$, where
$f_*$ and $g_*$ are the maps that $f$ and $g$ induce on Tate cohomology.

## Sources

- J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic edition, version 2.3
  (May 2020), <https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/>: Chapter I, §3, the remark after Theorem
  (1.3.2), p. 27.
- R. Sharifi, *Group and Galois Cohomology*, lecture notes, <https://www.math.ucla.edu/~sharifi/groupcoh.pdf>:
  Theorem 1.6.6.
- J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., 2006, <https://www.jmilne.org/math/Books/ADTnot.pdf>:
  Chapter I, §0.
