# The upper ball derivative is Borel measurable

Let $n\ge 1$ be an integer and let $\mu$ and $\nu$ be nonnegative Radon measures on $\mathbb R^n$ (regular Borel measures finite on compact sets). For $r>0$, put $C(x,r)=\{y\in\mathbb R^n:|y-x|\le r\}$. Define $\overline D_\mu\nu(x)=+\infty$ if $\mu(C(x,r))=0$ for some $r>0$, irrespective of the numerator. Otherwise let $\overline D_\mu\nu(x)=\limsup_{r\downarrow 0}\nu(C(x,r))/\mu(C(x,r))$. Then $\overline D_\mu\nu:\mathbb R^n\to[0,\infty]$ is Borel measurable; equivalently, $\{x:\overline D_\mu\nu(x)>a\}$ is Borel for every real $a$.

## Depends on

- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)
- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

None.

## Sources

- Juha Kinnunen, Real Analysis, Department of Mathematics, Aalto University, 2026 version, §4.2, Definition 4.14 and the upper-derivative part of Lemma 4.16 and its proof, pp. 97–98, https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=100.
