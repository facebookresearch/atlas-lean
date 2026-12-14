# Finitely many combinatorial changes along an analytic motion

Let $m\ge 1$ and $N\ge 1$. Let $c(t)=(c_1(t),\ldots,c_N(t))$ be a real-analytic motion of $N$ centers in $\mathbb R^m$ on $[0,1]$, pairwise distinct at every time, with fixed positive radii $r_1,\ldots,r_N$ as the power weights.

**Theorem.** The interval $[0,1]$ is the union of finitely many points and finitely many open intervals, on each of which the [combinatorial type](combinatorial-type-of-a-labeled-power-diagram.md) of the labeled power diagram of $c(t)$ is constant.

## Depends on

- [Combinatorial type of a labeled power diagram](combinatorial-type-of-a-labeled-power-diagram.md).
- [Faces of a power cell](faces-of-a-power-cell.md).

## Proof sketch

Fix a site $i$, a sign, a label set $S$ and $k\in\{0,\ldots,m\}$. The face $C_i^{\pm}\cap\bigcap_{j\in S}H_{ij}$ is nonempty, respectively has dimension at least $k$, exactly when there are one point, respectively $k+1$ affinely independent points, satisfying the defining equations and inequalities. These are polynomial conditions in the coordinates of the points and of the centers, with the fixed radii as parameters, so each is a first-order formula in the coordinates of $c=(c_1,\ldots,c_N)$. A combinatorial type is a choice of one value in $\{-\infty,0,\ldots,m\}$ for each of finitely many triples $(i,\pm,S)$, so there are finitely many types, and the set of configurations $c$ of a given type is defined by a first-order formula. By the Tarski–Seidenberg theorem it is semi-algebraic, hence a finite union of sets $\{f=0,\ g_1>0,\ldots,g_k>0\}$ with $f,g_l$ polynomials in $c$. Collect the finitely many polynomials $f,g_l$ that occur, over all types.

Each function $t\mapsto f(c(t))$ or $g_l(c(t))$ is real-analytic on $[0,1]$. By the identity theorem it either vanishes identically on $[0,1]$ or has no accumulation point of zeros in $[0,1]$, hence finitely many zeros. Remove all zeros of the functions that do not vanish identically: this leaves finitely many points and open intervals. On each open interval every $g_l(c(t))$ has constant sign, and every $f(c(t))$ is either identically zero or never zero, so whether $c(t)$ lies in a given set $\{f=0,g_1>0,\ldots,g_k>0\}$ does not depend on $t$. Hence the type is constant on each interval.

## Sources

- K. Bezdek and R. Connelly, [*Pushing disks apart—the Kneser–Poulsen conjecture in the plane*](https://pi.math.cornell.edu/~connelly/pdf/10.1515_crll.2002.101.pdf), *J. reine angew. Math.* 553 (2002), 221–236, journal version in the copy hosted by Connelly, §6, p. 229: "Those values of $t$, where the combinatorial type of $C_i$ and $C^i$ changes depends on a polynomial condition on the vertices of the Voronoi regions. Thus, in the interval $[0,1]$, there are only a finite number of values of $t$, where the combinatorial type changes."
- Ta Lê Loi, [*An introduction to semi-algebraic sets*](http://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1764-05.pdf), RIMS Kôkyûroku 1764 (2011), 48–58, §1: Proposition 1.3, p. 50, "A subset of $\mathbb R^n$ is semi-algebraic if and only if it can be represented as a finite union of sets of the form: $\{x\in\mathbb R^n:f(x)=0,\ g_1(x)>0,\ldots,g_m(x)>0\}$, $f,g_i\in\mathbb R[X_1,\ldots,X_n]$."; Theorem 1.4′ (Tarski–Seidenberg), p. 51, "For every first-order formula $\Phi(x_1,\ldots,x_n)$, there exists a quantifier-free formula $\Psi(x_1,\ldots,x_n)$, such that the following formula is always true in $\mathbb R$: $\forall x_1,\ldots,x_n(\Phi(x_1,\ldots,x_n)\Leftrightarrow\Psi(x_1,\ldots,x_n))$. In particular, the set $\{x=(x_1,\ldots,x_n)\in\mathbb R^n:\Phi(x)\}$ is semi-algebraic.", with first-order formulas as in Definition 1.6, p. 50.
- The identity theorem for real-analytic functions, as the Lean theorem `AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero` of Mathlib at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` pinned by this repository's `lake-manifest.json` (statement read at that revision, depending only on `propext`, `Classical.choice` and `Quot.sound`): if $f$ is analytic on a preconnected set $U$, $z_0\in U$, and zeros of $f$ accumulate at $z_0$, then $f$ vanishes on $U$. The step from "no accumulation point of zeros in the compact interval $[0,1]$" to "finitely many zeros" is Bolzano–Weierstrass.

## Remarks

The source's claims beyond the statement above. "If, for $i\neq j$ and for infinitely many values of $t$ in the interval $[0,1]$, $p_i(t)=p_j(t)$, then they are the same point for all $t$, and those points may be identified." (§6, p. 229)
