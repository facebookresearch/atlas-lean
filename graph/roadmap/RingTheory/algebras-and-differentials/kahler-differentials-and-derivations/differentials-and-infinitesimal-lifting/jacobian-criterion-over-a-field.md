# Jacobian criterion for smoothness over a field

Let $k$ be any field, let $S$ be a finitely generated $k$-algebra, and let $x$ be the point of $X=\operatorname{Spec} S$ corresponding to a prime ideal $\mathfrak q$ of $S$. Write $S_{\mathfrak q}$ for the localization at $S\setminus\mathfrak q$, and write $\kappa=\kappa(\mathfrak q)=S_{\mathfrak q}/\mathfrak qS_{\mathfrak q}$ for its residue field. Let $\Omega_{S/k}$ be the module of Kähler differentials and let $d=\dim_x X$ be the Krull dimension of $X$ at $x$, the minimum of the dimensions of its open neighborhoods.

The following are equivalent:

1. $S$ is smooth over $k$ at $\mathfrak q$: there exists $g\in S\setminus\mathfrak q$ for which the localization $S_g=S[1/g]$ is smooth over $k$.
2. $\dim_{\kappa}(\Omega_{S/k}\otimes_S\kappa)\leq d$.
3. $\dim_{\kappa}(\Omega_{S/k}\otimes_S\kappa)=d$.

When these conditions hold, $S_{\mathfrak q}$ is a regular local ring. The prime $\mathfrak q$ need not be maximal, and the field $k$ need not be perfect. If $S$ is the zero ring, there is no prime at which to apply the criterion.

## Depends on

- [Finitely generated algebra](../../generators-and-presentations-of-algebras/finitely-generated-algebra.md)
- [Prime spectrum and residue fields of a ring](prime-spectrum-of-a-ring.md)
- [Krull dimension of a scheme at a point](krull-dimension-at-a-point.md)
- [Module of Kähler differentials](module-of-kahler-differentials.md)
- [Smooth algebra](smooth-algebra.md)
- [Regular local ring](../../../local-rings/regular-local-rings/regular-local-ring.md)

## Proof depends on

- [Smooth algebras are locally standard smooth](smooth-algebras-are-locally-standard-smooth.md)
- [Kähler differentials of a standard smooth algebra](differentials-of-a-standard-smooth-algebra.md)
- [Dimension of a relative global complete intersection over a field](relative-global-complete-intersection-dimension.md)
- [Relative global complete intersection](relative-global-complete-intersection.md)
- [Exactness at the middle of the conormal sequence](../k-hler-differentials/conormal-sequence-exact-at-the-middle.md) (for the matrix formulation)
- [Nakayama's lemma for finitely generated submodules](../../../local-rings/nakayama-lemma.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)

## Proof

Assume (1). By the local structure of smooth algebras, after shrinking to a principal open $D(g)$ containing $x$, the algebra $S_g$ admits a standard smooth presentation with $n$ variables and $c$ equations. Its differential module is free on $n-c$ generators, and the same presentation is a relative global complete intersection (Stacks Lemma 10.137.6). Consequently $D(g)$ has dimension $n-c$ at $x$. Passing to an open neighborhood leaves the dimension at $x$ unchanged. Localization of differentials (Stacks Lemma 10.131.8) identifies the two differential fibers at $x$, proving (3). Condition (3) implies (2).

Assume (2). The module $\Omega_{S/k}$ is finitely generated (Stacks Lemma 10.131.16). Nakayama's lemma lifts a basis of its fiber to at most $d$ generators of $(\Omega_{S/k})_{\mathfrak q}$. After shrinking to a principal open containing $x$, these elements, with denominators cleared, generate the localized module: the finitely generated cokernel vanishes at $\mathfrak q$ and is therefore killed by inverting one element outside $\mathfrak q$. Keep the notation $S,\mathfrak q,x$ after this shrink, which preserves smoothness at the point, its local ring, and $d$.

Let $K$ be an algebraic closure of $\kappa$, with the induced embedding of $k$, and put $S_K=K\otimes_k S$. The map $S_K\to K$ sends $a\otimes s$ to $a$ times the image of $s$ under $S\to\kappa\hookrightarrow K$. It is surjective, so its kernel $\mathfrak m$ is maximal, contracts to $\mathfrak q$, and has residue field $K$. Let $y$ be its point in $\operatorname{Spec}S_K$. Pointwise dimension is invariant under field base change (Stacks Lemma 10.116.6), and at a closed point of a finite type algebra over a field it equals the dimension of the local ring (Stacks Lemma 10.114.6). Thus $\dim((S_K)_{\mathfrak m})=\dim_y(\operatorname{Spec}S_K)=d$. The identification $\Omega_{S_K/K}\cong K\otimes_k\Omega_{S/k}$ (Stacks Lemma 10.131.12) gives at most $d$ generators after base change and hence dimension at most $d$ for the fiber at $\mathfrak m$.

The closed-point criterion over the algebraically closed field $K$ (Stacks Lemma 10.140.2) now makes $S_K$ smooth at $\mathfrak m$ and $(S_K)_{\mathfrak m}$ regular. Smoothness descends along the field extension at the point below $\mathfrak m$ (Stacks Lemma 10.137.17), giving (1). Moreover, $S_{\mathfrak q}\to(S_K)_{\mathfrak m}$ is a flat local map of Noetherian local rings, since it is induced by field base change and localization. Regularity descends along this map (Stacks Lemma 10.110.9).

## Expansion

The proof uses the facts below. The first has a page of its own, [Dimension of a relative global complete intersection over a field](relative-global-complete-intersection-dimension.md); the others are cited from the Stacks Project and need pages.

- Prove that if the presentation $A = k[x_1, \ldots, x_n]/(f_1, \ldots, f_c)$ itself witnesses that $A$ is a relative global complete intersection over the field $k$, that is, if $\operatorname{Spec}(A)$ is empty or has dimension $n - c$, then $\dim_x(\operatorname{Spec}(A)) = n - c$ at every point $x$ of $\operatorname{Spec}(A)$ (used without proof in The Stacks project authors, 2026, proof of Lemma 10.140.3).
- Prove that for a finite type algebra $S$ over a field $k$, a field extension $K/k$ and a prime of $S_K = K \otimes_k S$ lying over the prime $\mathfrak q$ of $S$, the dimension of $\operatorname{Spec}(S_K)$ at that prime equals the dimension of $\operatorname{Spec}(S)$ at $\mathfrak q$ (The Stacks project authors, 2026, Tag 00P4).
- Prove that for a finite type algebra $S$ over a field and a maximal ideal $\mathfrak m$ of $S$, the dimension of $\operatorname{Spec}(S)$ at $\mathfrak m$ equals $\dim(S_{\mathfrak m})$ (The Stacks project authors, 2026, Tag 00OU).
- Prove that for ring maps $R \to R'$ and $R \to S$, the canonical map $\Omega_{S/R} \otimes_R R' \to \Omega_{S \otimes_R R'/R'}$ is an isomorphism (The Stacks project authors, 2026, Tag 00RV).
- Prove that for a finite type algebra $S$ over an algebraically closed field $k$ and a maximal ideal $\mathfrak m$ of $S$, the following are equivalent: $S_{\mathfrak m}$ is a regular local ring; $\dim_{\kappa(\mathfrak m)} \Omega_{S/k} \otimes_S \kappa(\mathfrak m) \leq \dim(S_{\mathfrak m})$; equality holds; $S$ is smooth over $k$ at $\mathfrak m$ (The Stacks project authors, 2026, Tag 00TS).
- Prove that for a ring map $R \to S$ of finite presentation and a flat ring map $R \to R'$, the set of primes of $R' \otimes_R S$ at which $R' \to R' \otimes_R S$ is smooth is the inverse image of the set of primes of $S$ at which $R \to S$ is smooth (The Stacks project authors, 2026, Tag 00TG).
- Prove that if $R \to S$ is a flat local homomorphism of Noetherian [local rings](../../../local-rings/local-rings-and-residue-fields/local-ring.md) and $S$ is regular, then $R$ is regular (The Stacks project authors, 2026, Tag 00OF).

## Remarks

For any presentation $S=k[x_1,\ldots,x_n]/(f_1,\ldots,f_m)$ with $n,m$ nonnegative, let $J$ be the $n\times m$ matrix whose entry in row $i$ and column $j$ is the image of $\partial f_j/\partial x_i$ under $k[x_1,\ldots,x_n]\to S\to\kappa$. The conormal sequence and the free basis of polynomial differentials give $\Omega_{S/k}\otimes_S\kappa\cong\operatorname{coker}(J:\kappa^m\to\kappa^n)$. Thus the criterion is $\operatorname{rank}_{\kappa}J=n-d$. The number $m$ of listed equations is not required to equal $n-d$; the presentation may be redundant.

## Sources

- The Stacks Project Authors, *The Stacks Project* (2026), Section 10.140, “Smooth algebras over fields,” Lemmas 10.140.2 and 10.140.3, <https://stacks.math.columbia.edu/tag/00TQ>.
- The Stacks Project Authors, *The Stacks Project* (2026), Section 10.137, “Smooth ring maps,” Lemmas 10.137.6, 10.137.9, and 10.137.17, <https://stacks.math.columbia.edu/tag/00T1>.
- The Stacks Project Authors, *The Stacks Project* (2026), Section 10.131, “Differentials,” Lemmas 10.131.8, 10.131.9, 10.131.12, 10.131.14, and 10.131.16, <https://stacks.math.columbia.edu/tag/00RM>.
- The Stacks Project Authors, *The Stacks Project* (2026), Lemma 10.20.1 (Nakayama's lemma), <https://stacks.math.columbia.edu/tag/00DV>; Lemma 10.114.6 (dimension at a closed point), <https://stacks.math.columbia.edu/tag/00OO>; Lemma 10.116.6 (dimension under field extension), <https://stacks.math.columbia.edu/tag/00P4>; and Lemma 10.110.9 (flat local descent of regularity), <https://stacks.math.columbia.edu/tag/00OF>.
