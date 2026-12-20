# Modular parametrization of Apéry's $\zeta(3)$ recurrence on $\Gamma_1(6)$

For $\tau \in \mathbb{H}$ with $q = e^{2\pi i \tau}$, define the level-$6$ modular function and weight-$2$ modular form for $\Gamma_1(6)$ (and in fact for $\Gamma_0(6) = \langle \Gamma_1(6), -I \rangle$) by

$$
t(\tau) = \left(\frac{\eta(\tau)\,\eta(6\tau)}{\eta(2\tau)\,\eta(3\tau)}\right)^{12},
\qquad
E(\tau) = \frac{\eta(2\tau)^7\,\eta(3\tau)^7}{\eta(\tau)^5\,\eta(6\tau)^5}
= \frac{1}{24}\bigl(-5 E_2(\tau) + 2 E_2(2\tau) - 3 E_2(3\tau) + 30 E_2(6\tau)\bigr).
$$

Let $F(\tau) = \frac{1}{40}\bigl(E_4(\tau) - 28 E_4(2\tau) + 63 E_4(3\tau) - 36 E_4(6\tau)\bigr) = \sum_{m=1}^{\infty} f_m q^m \in M_4(\Gamma_0(6))$ and define its Eichler integral $f(\tau) = \sum_{m=1}^{\infty} \frac{f_m}{m^3} q^m$. Then $L(F, s) = 6(1 - 28 \cdot 2^{-s} + 63 \cdot 3^{-s} - 36 \cdot 6^{-s})\zeta(s)\zeta(s-3)$ evaluates to $L(F, 3) = \zeta(3)$, and in a neighborhood of $t = 0$ (where $q = q(t) \in \mathbb{Z}[[t]]$ is the local inverse of $t(\tau) = q - 12q^2 + 66q^3 - \cdots$),

$$
E(q(t)) = \sum_{n=0}^{\infty} b_n t^n
\qquad\text{and}\qquad
E(q(t))\, f(q(t)) = \sum_{n=0}^{\infty} a_n t^n,
$$

where $(b_n)$ and $(a_n)$ are Apéry's sequences for $\zeta(3)$ (denoted `a` and `b` in [A](../../../../diophantine-approximation/transcendence-irrationality/sequences/a.md) and [B](../../../../diophantine-approximation/transcendence-irrationality/sequences/b.md)). Moreover, invariance of $E(\tau)(\zeta(3) - f(\tau))$ under the Fricke involution $\tau \mapsto -1/(6\tau)$ extends $\sum_{n=0}^{\infty} (b_n \zeta(3) - a_n) t^n$ analytically across the branch point $t(i/\sqrt{6}) = (\sqrt{2} - 1)^4$ to the disk $|t| < (\sqrt{2} + 1)^4$, recovering Beukers's modular proof of $\zeta(3) \notin \mathbb{Q}$.

## Remarks

An analogous modular parametrization on $\Gamma_1(5)$ applies to Apéry's $\zeta(2)$ sequences: with Hauptmodul $t_2(\tau) = q \prod_{m=1}^{\infty} (1 - q^m)^{5 \left(\frac{m}{5}\right)}$ and the weight-$1$ Eisenstein series $E^{(2)}(\tau) = 1 + \sum_{n=1}^{\infty} \bigl(\sum_{d \mid n} (3 \operatorname{Re}\chi(d) + \operatorname{Im}\chi(d))\bigr) q^n$ (for the order-$4$ character $\chi$ mod $5$ with $\chi(2) = i$), one has $E^{(2)}(q(t_2)) = \sum_{n=0}^{\infty} b_n^{(2)} t_2^n$ (Beukers 1983).

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [A](../../../../diophantine-approximation/transcendence-irrationality/sequences/a.md)
- [B](../../../../diophantine-approximation/transcendence-irrationality/sequences/b.md)
- [Congruence subgroup $\Gamma_1(N)$](../../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)
- [Congruence subgroup $\Gamma_0(N)$](../../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [A](../../../../diophantine-approximation/transcendence-irrationality/sequences/a.md)
- [B](../../../../diophantine-approximation/transcendence-irrationality/sequences/b.md)
- [Congruence subgroup $\Gamma_1(N)$](../../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma1.md)
- [Congruence subgroup $\Gamma_0(N)$](../../../../modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-curves-and-hecke-operators-of-level-n/congruence-subgroup-gamma0.md)
- [Picard–Fuchs differential equations for the Apéry generating functions](apery-picard-fuchs-differential-equations.md)

## Expansion

Separate the modular-form components needed for this parametrization:

1. Modularity of the Dedekind eta-quotient $t(\tau)$ on $X_0(6)$ and invariance under the Fricke involution $W_6 : \tau \mapsto -1/(6\tau)$, realizing $t$ as the degree-$2$ branched cover $X_0(6) \to X_0(6)/W_6 \cong \mathbb{P}^1$ (Hauptmodul for $\Gamma_0(6)^+ = \langle \Gamma_0(6), W_6 \rangle$) ramified at the fixed points of $W_6$ with critical values $t(i/\sqrt{6}) = (\sqrt{2} - 1)^4$ and $t(2/5 + i\sqrt{6}/30) = (\sqrt{2} + 1)^4$, together with its local inverse $q(t) \in \mathbb{Z}[[t]]$.
2. Identity between the eta-quotient $E(\tau)$ and the weight-$2$ Eisenstein combination in $M_2(\Gamma_0(6))$, together with the Picard–Fuchs differential equation $L_3 E(q(t)) = 0$ identifying $E(q(t)) = \sum_{n=0}^{\infty} b_n t^n$.
3. Fricke involution identities $E|_2 W_6 = -E$ and $F|_4 W_6 = -F$, Hecke's $L$-value transformation $(\zeta(3) - f)|_{-2} W_6 = -(\zeta(3) - f)$, and the inhomogeneous equation $L_3(E(q(t)) f(q(t))) = 6$ identifying $E(q(t)) f(q(t)) = \sum_{n=0}^{\infty} a_n t^n$.
4. Analytic continuation of $E(\tau)(\zeta(3) - f(\tau))$ as a single-valued function of $t$ on $|t| < (\sqrt{2} + 1)^4$ via Fricke invariance across the order-$2$ branch point at $\tau = i/\sqrt{6}$.

## Sources

- F. Beukers and C. A. M. Peters, [*A family of K3 surfaces and $\zeta(3)$*](https://doi.org/10.1515/crll.1984.351.42), *Journal für die reine und angewandte Mathematik* 351 (1984), pp. 42–54, Theorem 1 and Corollary 2.
- F. Beukers, [*Irrationality proofs using modular forms*](https://www.numdam.org/item/AST_1987__147-148__271_0/), *Astérisque* 147–148 (1987), pp. 271–283.
- F. Beukers, *Irrationality of $\pi^2$, periods of an elliptic curve and $\Gamma_1(5)$*, in *Diophantine Approximations and Transcendental Numbers* (Luminy, 1982), Progress in Mathematics 31, Birkhäuser, 1983, pp. 47–66.
- S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*, *Séminaire Bourbaki* 910 (2002–2003), *Astérisque* 294 (2004), pp. 27–62 ([arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1)), §1.11.
- D. Zagier, [*Integral solutions of Apéry-like recurrence equations*](https://people.mpim-bonn.mpg.de/zagier/files/tex/AperyLike/fulltext.pdf), in *Groups and Symmetries: From Neolithic Scots to John McKay*, CRM Proceedings and Lecture Notes 47, AMS, 2009, pp. 349–366, §3.
