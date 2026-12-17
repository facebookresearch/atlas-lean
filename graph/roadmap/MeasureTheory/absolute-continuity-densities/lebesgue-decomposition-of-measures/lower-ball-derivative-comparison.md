# A bound on the lower ball derivative bounds the measure

Let $n\ge 1$ be an integer and let $\mu$ and $\nu$ be nonnegative Radon measures on $\mathbb R^n$ (regular Borel measures finite on compact sets). For $\lambda\in\{\mu,\nu\}$ and any subset $E$, write $\lambda^*(E)$ for the infimum of $\lambda(H)$ over Borel supersets $H$ of $E$. For $r>0$, put $C(x,r)=\{y\in\mathbb R^n:|y-x|\le r\}$. Set $\underline D_\mu\nu(x)=+\infty$ if $\mu(C(x,r))=0$ for some $r>0$, irrespective of the numerator; otherwise set $\underline D_\mu\nu(x)=\liminf_{r\downarrow 0}\nu(C(x,r))/\mu(C(x,r))$. If $A\subseteq\mathbb R^n$ and $0<t<\infty$ satisfy $\underline D_\mu\nu(x)\le t$ for every $x\in A$, then $\nu^*(A)\le t\mu^*(A)$.

## Depends on

- [Regular measure](../../measures/regular-measures/radon-measures/regular.md)
- [Euclidean space $\mathbb{R}^n$](../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

- [Infinitesimal covering by disjoint closed balls](infinitesimal-closed-ball-covering.md)
- [Countable subadditivity of a measure](../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Sources

- Juha Kinnunen, Real Analysis, Department of Mathematics, Aalto University, 2026 version, §4.2, Theorem 4.17(1) and proof, with Remark 4.18 on nonmeasurable sets, pp. 98–99, https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=101.
