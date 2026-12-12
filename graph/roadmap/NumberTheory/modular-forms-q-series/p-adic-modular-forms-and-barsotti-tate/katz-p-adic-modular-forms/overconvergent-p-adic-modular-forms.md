# Overconvergent p-adic modular forms and the U_p operator

A $v$-overconvergent $p$-adic modular form of weight $k$ is a section of $\underline{\omega}^{\otimes k}$ over a strict rigid-analytic neighborhood $X(N)(v) = \{v_p(E_{p-1}) \le v\}$ ($0 < v < 1$) of the ordinary locus, on which the canonical-subgroup correspondence defines a completely continuous operator $U_p$.

**Definition (Overconvergent $p$-adic modular forms and $U_p$).** Let $p \ge 5$ be a prime (for $p = 2, 3$, replace $E_{p-1}$ by a lift of a suitable power of the Hasse invariant), let $N \ge 3$ with $p \nmid N$, and let $K/\mathbb{Q}_p$ be a complete valuation field with normalized valuation $v_p(p) = 1$. For any rational number $v \in (0, 1)$, let $X(N)(v)$ be the affinoid rigid-analytic subdomain of the rigid analytification $X(N)_K^{\mathrm{an}}$ defined by

$$
X(N)(v) := \Bigl\{ x \in X(N)_K^{\mathrm{an}} \;:\; v_p\bigl(E_{p-1}(x)\bigr) \le v \Bigr\},
$$

a strict neighborhood of the ordinary locus $X(N)(0)$.

1. The $K$-Banach space of **$v$-overconvergent $p$-adic modular forms** of weight $k \in \mathbb{Z}$ and level $N$ is $M_k^{\dagger}(N, K; v) := H^0(X(N)(v), \underline{\omega}^{\otimes k})$, and the space of **overconvergent $p$-adic modular forms** is the inductive limit

$$
M_k^{\dagger}(N, K) := \varinjlim_{v \to 0^+} H^0\bigl(X(N)(v),\, \underline{\omega}^{\otimes k}\bigr).
$$

2. For $0 < v < \frac{1}{p+1}$, every elliptic curve $E$ represented by $x \in X(N)(v)$ admits a canonical subgroup $C_1 \subset E[p]$ with $v_p(E/C_1) = p v_p(E) \le p v < \frac{p}{p+1}$; dividing by the $p$ non-canonical subgroups of order $p$ maps $X(N)(v)$ strictly inside $X(N)(v/p)$ (improving overconvergence), defining the **Atkin $U_p$-operator**

$$
(U_p f)(E, \omega, \alpha_N) := \frac{1}{p} \sum_{\substack{H \subset E[p],\, |H| = p \\ H \ne C_1}} f\bigl(E/H,\, \check{\pi}_H^* \omega,\, \pi_H(\alpha_N)\bigr),
$$

which acts on $q$-expansions by $U_p\bigl(\sum_{n \ge 0} a_n q^n\bigr) = \sum_{n \ge 0} a_{pn} q^n$ and maps $M_k^{\dagger}(N, K; v)$ continuously into $M_k^{\dagger}(N, K; pv)$ (hence acts compactly on $M_k^{\dagger}(N, K; v)$ via the compact restriction $X(N)(pv) \supset X(N)(v)$).

## Depends on

- [Katz p-adic modular forms and the Igusa tower](katz-p-adic-modular-forms-and-igusa-tower.md)
- [Lubin–Katz canonical subgroup theorem](../barsotti-tate-and-harder-narasimhan/lubin-katz-canonical-subgroup.md)

## Proof depends on

- [Katz p-adic modular forms and the Igusa tower](katz-p-adic-modular-forms-and-igusa-tower.md)
- [Lubin–Katz canonical subgroup theorem](../barsotti-tate-and-harder-narasimhan/lubin-katz-canonical-subgroup.md)

## Sources

- Nicholas M. Katz, *$p$-adic properties of modular schemes and modular forms*, in *Modular Functions of One Variable III*, Lecture Notes in Mathematics 350, Springer, 1973, Chapter 3, §3.10–§3.11, <https://doi.org/10.1007/978-3-540-37802-0_3>.
- Robert F. Coleman, *Classical and overconvergent modular forms*, Inventiones Mathematicae 124 (1996), no. 1–3, 215–241, §2–§4, <https://doi.org/10.1007/s002220050051>.
