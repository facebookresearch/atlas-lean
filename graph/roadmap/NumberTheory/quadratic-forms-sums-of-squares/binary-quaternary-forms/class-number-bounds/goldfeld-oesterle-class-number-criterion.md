# Oesterlé's form of Goldfeld's class number criterion

For Dirichlet series $A(s) = \sum_{n \ge 1} a_n n^{-s}$ and $B(s) = \sum_{n \ge 1} b_n n^{-s}$, write
$A \ll B$ if $|a_n| \le b_n$ for every $n \ge 1$. Let $F$ be a function on a vertical strip or
half-plane. The page reads Oesterlé's « à décroissance rapide à l'infini dans toute bande verticale »
as: for every $k \ge 0$ and every bounded interval $I$ such that the lines $\operatorname{Re} s = \sigma$,
$\sigma \in I$, lie in that strip or half-plane, $|F(\sigma + it)| \, |t|^k$ stays bounded as
$|t| \to \infty$, uniformly for $\sigma \in I$; $F$ is then of rapid decay at infinity in vertical strips.

Let $M > 0$ be a real number and let $\Psi(s) = \sum_{n \ge 1} \psi_n n^{-s}$ be a Dirichlet series;
put $\gamma(s) = M^s \Gamma(s)^2$. Then there is a constant $c > 0$, depending only on $M$ and $\Psi$,
with the following property.

Let $D = -d$ be a fundamental discriminant with $d > 4$, let $K = \mathbb{Q}(\sqrt{D})$, let
$\chi = \left(\frac{D}{\cdot}\right)$ be the Kronecker symbol, let $\zeta_K(s) = \zeta(s) L(s, \chi)$ be the
Dedekind zeta function of $K$, let $h(D)$ be the Gauss class number of $D$, and let $P(d)$ be the set
of primes dividing $d$ other than the largest one. Let $G$ be a Dirichlet series such that:

- **(C1)** $\Psi(s) \ll \zeta(2s - 1)^2$ and $G(s) \ll \left(\zeta_K(s - \tfrac12) / \zeta(2s - 1)\right)^2$; in particular
  $\Psi$ converges absolutely for $\operatorname{Re} s > 1$ and $G$ for $\operatorname{Re} s > \tfrac32$;
- **(C2)** $G$ is an Euler product $\prod_p G_p$ in which, for each prime $p$,
  $G_p(s) = \dfrac{(1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})}{(1 + \alpha'_p p^{-s})(1 + \beta'_p p^{-s})}$ with complex
  numbers $\alpha_p, \beta_p, \alpha'_p, \beta'_p$ of absolute value at most $\sqrt p$;
- **(C3)** the function $d^s \gamma(s) \Psi(s) G(s)$ extends to an entire function on $\mathbb{C}$, of rapid decay
  at infinity in vertical strips, invariant under $s \mapsto 2 - s$, with a zero of order at least
  $3$ at $s = 1$;
- **(C4)** $\Psi$ extends holomorphically to a neighbourhood of the half-plane $\operatorname{Re} s \ge 1$, has a
  simple zero at $s = 1$, and $\gamma \Psi$ is of rapid decay at infinity in the vertical strips of that
  half-plane.

Then

$$c \, h(D) \ge \min\Bigl(1, \prod_{p \in P(d)} \frac{|G_p(1)|}{1 + p^{-1}}\Bigr) \log d .$$

## Remarks

**The source's claims beyond the statement above.** Oesterlé states Théorème 2 for an imaginary quadratic field $K$ of discriminant $-d$, $d > 4$, and its class number $h = h(-d)$; the statement above uses the fundamental discriminant $D = -d$ and the Gauss class number $h(D)$. Oesterlé (§3.6) observes that, since the constant $c_6$ of Théorème 2 depends only on $M$ and $\Psi$, the theorem gives, for every $h \ge 1$, an effective upper bound for the $d$ with $h(-d) = h$. In §3.5 his constant $c_7(\lambda)$ depends on $\lambda$, $\Psi$ and $M$ but not on $G$, $K$, $h$ or $d$; it can be computed effectively and goes to zero as $\lambda$ goes to $+\infty$. His introduction announces, for its section 3, a much simplified proof of Goldfeld's theorem. Goldfeld (1976, Theorem 1, p. 624): for an elliptic curve E over Q of conductor N that has complex multiplication and whose L-function vanishes to order g at s = 1, an inequality (formulas elided) holds for every real primitive Dirichlet character (elided) with (d, N) = 1 and d above a bound (elided), an auxiliary quantity (elided) being suitably chosen, with constants c1, c2 > 0, computable effectively, that do not depend on g, N or d.

## Depends on

- [Gauss class number of a discriminant](kronecker-s-class-number-sums/gauss-class-number.md)
- [Fundamental imaginary quadratic discriminant](../../../algebraic-number-theory/quadratic-fields/imaginary-quadratic-discriminants/is-fundamental-imaginary-quadratic-discr.md)
- [Kronecker symbol](../../../congruences/power-residues-reciprocity/kronecker-symbol-and-quadratic-characters/kronecker-sym.md)
- [Prime number](../../../primes-primality/prime-number.md), for $P(d)$ and the Euler factors $G_p$
- [Dedekind zeta function of a quadratic field as $\zeta(s) L(s, \chi_D)$](../../../zeta-l-functions/dirichlet-l-functions/dedekind-zeta-quadratic-field-factorization.md), for $\zeta_K$
- [Euler Factor](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/euler-factor.md), for the factors $G_p$ of (C2)
- [Rapid Decay In Strips](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/rapid-decay-in-strips.md), for the decay conditions of (C3) and (C4)

## Proof depends on

The proof is Oesterlé's §§3.1–3.5, with the arithmetic inputs of §1: [the conditions give the hypotheses of the proof's steps](goldfeld-oesterle-class-number-criterion-proof/theorem-two-assembly/conditions-give-proof-hypotheses.md), and [closing the proof](goldfeld-oesterle-class-number-criterion-proof/theorem-two-assembly/closing-the-proof-of-theorem-two.md) gives the theorem with $c = \sup\bigl(\lambda, c_8(\lambda)\bigr)$ for any $\lambda \ge \lambda_0$, $c_8(\lambda)$ being a constant depending only on $\lambda$, $\Psi$ and $M$.

- [The conditions of Théorème 2 give the hypotheses of its proof](goldfeld-oesterle-class-number-criterion-proof/theorem-two-assembly/conditions-give-proof-hypotheses.md), for (C1) in coefficient form, $|Q_d^{\mathrm{réd}}| = h(D)$, $\Psi = (s - 1)\Psi_1$ with the rectangle of the evaluation of $J(U)$, and $F = (s - 1)^3 F_1$
- [Closing the proof of Théorème 2](goldfeld-oesterle-class-number-criterion-proof/theorem-two-assembly/closing-the-proof-of-theorem-two.md), for the case distinction $d \ge e^{\lambda h(D)}$ and the constant $c$

- [A split prime to the power of the class number is at least $|D|/4$](../../../algebraic-number-theory/quadratic-fields/class-groups-of-quadratic-fields/split-prime-power-class-number-bound.md), for §1.4 a) in Lemme 1 of §3.5
- [Genus theory bound on the prime divisors of a fundamental discriminant](../genus-two-power-dvd-class-number.md), for $2^{\omega(D) - 1} \mid h(D)$ in Lemme 1 of §3.5
- [Oesterlé's fundamental identity](../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for $J(U) = -J(U^*)$ (3.1.4), from (C2), (C3) and the decay in (C4)
- [Evaluation of $J(U)$ by the residue theorem](goldfeld-oesterle-class-number-criterion-proof/residue-evaluation-of-j-proof/residue-evaluation-of-j.md), for (3.2.1)–(3.2.2) and the constants $c_1 \ne 0$, $c_2$, $c_3$, which depend only on $M$ and $\Psi$, from (C4)
- [Oesterlé's bound for $J(U^*)$](goldfeld-oesterle-class-number-criterion-proof/bound-for-j-u-star.md), for $|J(U^*)| \le J_1 + J_2 + J_3$ and Proposition 1, with $c_4$, $c_5$, $c_6$ depending only on $M$, from (C1)
- [Split primes below Oesterlé's parameter $U$](goldfeld-oesterle-class-number-criterion-proof/split-primes-below-parameter.md), for Lemme 1 of §3.5 with the choice of $U$
- [The closing inequalities of Oesterlé's proof](goldfeld-oesterle-class-number-criterion-proof/closing-inequalities-proof/closing-inequalities.md), for (3.5.5), (3.5.6) and, for $\lambda \ge \lambda_0$ and $d \ge e^{\lambda h(D)}$, $\alpha_6 > 0$ and $\alpha_5/\alpha_6 \le 1 + c_7(\lambda)$ (Oesterlé's end of §3.5, where the constant $c$ is also named $c_6$)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3: conditions (C1)–(C4) (p. 314), Théorème 2 (p. 318), its proof in §§3.1–3.5 (pp. 314–319) and §3.6 (p. 319); §§1.1–1.4 (pp. 311–312) for the arithmetic inputs, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/). Displays typed from the Numdam page images: (C1), p. 314, « On a $\Psi(s) \ll \zeta(2s-1)^2$ et $G(s) \ll \left(\frac{\zeta_K(s - (1/2))}{\zeta(2s - 1)}\right)^2$ ; en particulier $\Psi$ (resp. $G$) est absolument convergente pour $\mathrm{Re}(s) > 1$ (resp. pour $\mathrm{Re}(s) > \frac32$). »; Théorème 2, p. 318, « Il existe une constante $c_6 > 0$ dépendant de $M$ et $\Psi$ (mais pas de $G$, $K$, $h$ et $d$) telle que l'on ait $c_6 h \ge \inf\Bigl(1, \prod_{p \in P(d)} \Bigl|\frac{G_p(1)}{1 + p^{-1}}\Bigr|\Bigr) \log d$. »
- Dorian M. Goldfeld, *The class number of quadratic fields and the conjectures of Birch and Swinnerton-Dyer*, Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 3 (1976), 623–663, Theorem 1 (p. 624), [https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/](https://www.numdam.org/item/ASNSP_1976_4_3_4_623_0/), for Goldfeld's original theorem.
- Dorian M. Goldfeld, *The conjectures of Birch and Swinnerton-Dyer and the class numbers of quadratic fields*, Journées Arithmétiques de Caen, Astérisque 41–42 (1977), 219–227, Theorem 1 (p. 221), [https://www.numdam.org/item/AST_1977__41-42__219_0/](https://www.numdam.org/item/AST_1977__41-42__219_0/).
