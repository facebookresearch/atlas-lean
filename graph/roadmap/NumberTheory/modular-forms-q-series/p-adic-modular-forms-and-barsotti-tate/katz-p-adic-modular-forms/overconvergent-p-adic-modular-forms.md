# Overconvergent p-adic modular forms and the U_p operator

A $v$-overconvergent $p$-adic modular form of weight $k$ and tame level $\Gamma_1(N)$ is a section of $\underline{\omega}^{\otimes k}$ over a strict rigid-analytic neighborhood $X_1(N)(v) = \{v_p(E_{p-1}) \le v\}$ ($0 < v < 1$) of the ordinary locus, on which summing over the $p$ non-canonical subgroups of order $p$ defines the Atkin $U_p$-operator.

**Definition (Overconvergent $p$-adic modular forms and $U_p$).** Let $p \ge 5$ be a prime (for $p = 2, 3$, replace $E_{p-1}$ by a lift of a suitable power of the Hasse invariant), let $N \ge 5$ be an integer with $p \nmid N$, and let $K/\mathbb{Q}_p$ be a complete valuation field with normalized valuation $v_p(p) = 1$. For any rational number $v \in (0, 1)$, let $X_1(N)(v)$ be the affinoid rigid-analytic subdomain of the rigid analytification $X_1(N)_K^{\mathrm{an}}$ defined by

$$
X_1(N)(v) := \Bigl\{ x \in X_1(N)_K^{\mathrm{an}} \;:\; v_p\bigl(E_{p-1}(x)\bigr) \le v \Bigr\},
$$

a strict neighborhood of the ordinary locus $X_1(N)(0)$.

1. The $K$-Banach space of **$v$-overconvergent $p$-adic modular forms** of weight $k \in \mathbb{Z}$ and tame level $\Gamma_1(N)$ is $M_k^{\dagger}(\Gamma_1(N), K; v) := H^0(X_1(N)(v), \underline{\omega}^{\otimes k})$, and the space of **overconvergent $p$-adic modular forms** is the inductive limit

$$
M_k^{\dagger}(\Gamma_1(N), K) := \varinjlim_{v \to 0^+} H^0\bigl(X_1(N)(v),\, \underline{\omega}^{\otimes k}\bigr).
$$

2. For $0 < v < \frac{1}{p+1}$, every elliptic curve $E$ represented by $x \in X_1(N)(v)$ (with $\Gamma_1(N)$-level structure $\alpha_N$) admits a unique canonical subgroup $C_1 \subset E[p]$. For each of the $p$ non-canonical order-$p$ subgroups $H \subset E[p]$ ($H \ne C_1$) with quotient projection $\pi_H \colon E \to E/H$, let $\omega'_H$ be the unique invariant differential on $E/H$ satisfying $\pi_H^* \omega'_H = \omega$ (equivalently $\omega'_H = p^{-1} \check{\pi}_H^* \omega$). The **Atkin $U_p$-operator** on $f \in M_k^{\dagger}(\Gamma_1(N), K; v)$ is defined by

$$
(U_p f)(E, \omega, \alpha_N) := \frac{1}{p} \sum_{\substack{H \subset E[p],\, |H| = p \\ H \ne C_1}} f\bigl(E/H,\, \omega'_H,\, \pi_H(\alpha_N)\bigr).
$$

## Remarks

The source's claims beyond the statement above. For $0 < v < \frac{1}{p+1}$, dividing by a non-canonical subgroup $H \ne C_1$ maps $X_1(N)(v)$ inside $X_1(N)(v/p)$ (improving overconvergence), so $U_p$ maps $M_k^{\dagger}(\Gamma_1(N), K; v)$ continuously into $M_k^{\dagger}(\Gamma_1(N), K; pv)$ and acts compactly on $M_k^{\dagger}(\Gamma_1(N), K; v)$ via the compact restriction from $X_1(N)(pv)$ to $X_1(N)(v)$; on $q$-expansions it acts by $U_p(\sum_{n \ge 0} a_n q^n) = \sum_{n \ge 0} a_{pn} q^n$ (Katz 1973, Chapter 3, §3.11; Coleman 1996, §2–§3).

## Depends on

- [Katz p-adic modular forms and the Igusa tower](katz-p-adic-modular-forms-and-igusa-tower.md)
- [Lubin–Katz canonical subgroup theorem](../barsotti-tate-and-harder-narasimhan/lubin-katz-canonical-subgroup.md)

## Proof depends on

- [Katz p-adic modular forms and the Igusa tower](katz-p-adic-modular-forms-and-igusa-tower.md)
- [Lubin–Katz canonical subgroup theorem](../barsotti-tate-and-harder-narasimhan/lubin-katz-canonical-subgroup.md)

## Sources

- Nicholas M. Katz, *$p$-adic properties of modular schemes and modular forms*, in *Modular Functions of One Variable III*, Lecture Notes in Mathematics 350, Springer, 1973, Chapter 3, §3.10–§3.11, <https://doi.org/10.1007/978-3-540-37802-0_3>.
- Robert F. Coleman, *Classical and overconvergent modular forms*, Inventiones Mathematicae 124 (1996), no. 1–3, 215–241, §2–§4, <https://doi.org/10.1007/s002220050051>.
