# Katz algebraic modular forms and the q-expansion principle

A Katz algebraic modular form of weight $k$ and level $N$ over a $\mathbb{Z}[1/N]$-algebra $R_0$ is a formation-compatible rule assigning to each elliptic curve with invariant differential and level-$N$ structure $(E/R, \omega, \alpha_N)$ an element of $R$ homogeneous of degree $-k$ in $\omega$ and holomorphic on Tate curves.

**Definition (Katz algebraic modular forms).** Let $N \ge 1$ be an integer, let $R_0$ be a commutative $\mathbb{Z}[1/N]$-algebra, and let $k \in \mathbb{Z}$. A **Katz (holomorphic) modular form** of weight $k$ and level $\Gamma(N)$ (or $\Gamma_1(N)$, $\Gamma_0(N)$) defined over $R_0$ is a rule $f$ assigning to every $R_0$-algebra $R$ and every triple $(E/R, \omega, \alpha_N)$ — where $E \to \operatorname{Spec} R$ is an elliptic curve, $\omega$ is a nowhere-vanishing global section of $\Omega^1_{E/R}$, and $\alpha_N$ is a level-$N$ structure — an element $f(E/R, \omega, \alpha_N) \in R$ satisfying:

1. (**Isomorphism invariance and base change**) $f(E/R, \omega, \alpha_N)$ depends only on the isomorphism class of $(E/R, \omega, \alpha_N)$ and commutes with arbitrary base change $R \to R'$ of $R_0$-algebras;
2. (**Weight-$k$ homogeneity**) For every unit $\lambda \in R^\times$,

$$
f(E/R,\, \lambda\omega,\, \alpha_N) = \lambda^{-k}\,f(E/R,\, \omega,\, \alpha_N);
$$

3. (**Holomorphy at the cusps**) Evaluating $f$ on the Tate curve $(\operatorname{Tate}(q^N), \omega_{\mathrm{can}}, \alpha_N)$ over $R_0((q)) \otimes \mathbb{Z}[\zeta_N]$ yields a formal power series in $R_0[[q]] \otimes \mathbb{Z}[\zeta_N]$ (no negative powers of $q$).

## Remarks

The source's claims beyond the statement above. When $N \ge 3$, the fine moduli curve $X(N)$ over $R_0$ carries the Hodge bundle $\underline{\omega} = e^*\Omega^1_{\mathcal{E}/X(N)}$, and the $R_0$-module of Katz modular forms of weight $k$ identifies canonically with $H^0(X(N)_{R_0}, \underline{\omega}^{\otimes k})$ (Katz 1973, Chapter 1, §1.5). By Katz's $q$-expansion principle, a Katz modular form is uniquely determined by its $q$-expansions at one cusp on each connected component of $X(N)_{R_0}$, and its coefficients lie in a $\mathbb{Z}[1/N]$-subalgebra $R_1 \subseteq R_0$ if and only if the form is defined over $R_1$ (Katz 1973, Chapter 1, §1.6, Corollary 1.6.2).

## Depends on

- [Congruence subgroup Γ₀(N)](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)
- [Cusp form of weight k for a congruence subgroup](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md)

## Proof depends on

- [Congruence subgroup Γ₀(N)](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)
- [Cusp form of weight k for a congruence subgroup](../../modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/cusp-form.md)

## Sources

- Nicholas M. Katz, *$p$-adic properties of modular schemes and modular forms*, in *Modular Functions of One Variable III*, Lecture Notes in Mathematics 350, Springer, 1973, Chapter 1, §1.1–§1.6, pp. 77–85, <https://doi.org/10.1007/978-3-540-37802-0_3>.
