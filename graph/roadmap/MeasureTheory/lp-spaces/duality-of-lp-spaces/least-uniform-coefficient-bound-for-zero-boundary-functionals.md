# Least uniform coefficient bound for a zero-boundary Sobolev functional

Let $\Omega\subseteq\mathbb R^n$ be open, $n\ge1$. Work in the real space $W^{1,1}_0(\Omega)$, the closure of $C_c^\infty(\Omega)$ in $W^{1,1}(\Omega)$, with the coordinate-sum norm

$$
N(u)=\|u\|_{L^1(\Omega)}+\sum_{j=1}^n\|D_j u\|_{L^1(\Omega)}.
$$

For a bounded linear functional $L$ on this space, let $\mathcal R(L)$ consist of the arrays $a=(a_0,\ldots,a_n)$ of real $L^\infty(\Omega)$ classes such that, for every $u\in W^{1,1}_0(\Omega)$,

$$
L(u)=\int_\Omega\left(a_0u+\sum_{j=1}^n a_jD_j u\right)dx.
$$

Then $\mathcal R(L)$ is nonempty and

$$
\|L\|=\min_{a\in\mathcal R(L)}\;\max_{0\le j\le n}\|a_j\|_{L^\infty(\Omega)}.
$$

Thus one array represents $L$ with *each* coefficient bounded almost everywhere by $\|L\|$. The minimum concerns the coefficients, not a maximizing $u$ in the primal unit ball. The maximum is the endpoint product norm; it is not the essential supremum of the Euclidean length of the coefficient vector.

## Depends on

- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)
- [Weak partial derivative on an open set](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Essential supremum of a function](../essential-supremum/ess-sup.md)
- [Continuous dual of a topological module](../../../Topology/topological-modules/dual-space.md)

## Proof sketch

Set $Y=L^1(\Omega)^{n+1}$ with $\|(v_0,\ldots,v_n)\|_Y=\sum_j\|v_j\|_1$. The map $Tu=(u,D_1u,\ldots,D_nu)$ is an isometry for $N$. Transport $L$ to $T(W^{1,1}_0(\Omega))$ and use Hahn–Banach to obtain an extension $F$ to $Y$ of the same norm.

Restrict $F$ to each coordinate. Lebesgue measure on $\Omega$ is σ-finite, so scalar $L^1$ duality gives a unique $a_j\in L^\infty(\Omega)$ for that coordinate and $\|a_j\|_\infty$ equals the norm of the restriction. Summing the coordinate pairings represents $F$. With $M=\max_j\|a_j\|_\infty$, one has $|F(v)|\le M\sum_j\|v_j\|_1$. Conversely each coordinate injection is isometric, hence $\|F\|\ge\|a_j\|_\infty$ for every $j$. This proves $M=\|F\|=\|L\|$ without requiring a norm-attaining $L^1$ test. Substituting $v=Tu$ gives a minimizing array. Every other representing array satisfies $|L(u)|\le(\max_j\|a_j\|_\infty)N(u)$, proving minimality.

Uniqueness for a *fixed extension* $F$ does not give uniqueness after restriction to $Tu$. For example, on a nonempty bounded open set, the array with $a_1=1$ and all other entries zero also represents the zero functional: $\int_\Omega D_1u\,dx=0$ first for compactly supported smooth $u$, then by $W^{1,1}$ approximation. Its maximum coefficient norm is one, whereas the zero array attains the minimum zero.

## Proof depends on

- [Hahn–Banach extension with the same norm](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md)
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](dual-of-l1/l1-dual-sigma-finite.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§2.4, Theorems 2.27–2.28 and the extension argument, pp. 48–49](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=51); [Remark 2.29, minimum and nonuniqueness, pp. 50–51](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=53). The stated range includes $p=1$; the maximum above is the endpoint interpretation of the displayed finite-exponent product norm, verified in the proof sketch.

## Related topics

- [Characterization of functionals in H^{-1}(U)](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/representation-of-h-minus-one-functionals.md)
