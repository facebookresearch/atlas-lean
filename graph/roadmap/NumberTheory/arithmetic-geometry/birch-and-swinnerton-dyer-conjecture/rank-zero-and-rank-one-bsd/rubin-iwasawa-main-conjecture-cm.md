# Rubin's Iwasawa main conjecture for imaginary quadratic fields

Rubin's Iwasawa main conjecture theorem for imaginary quadratic fields equates the characteristic ideal of the inverse limit of $p$-class groups $A_\infty$ with that of global units modulo elliptic units, and equates the characteristic ideal of $\operatorname{Gal}(M_\infty / F_\infty)$ with that of local units modulo elliptic units.

Let $K$ be an imaginary quadratic field, let $p$ be a rational prime with $p \nmid |\mathcal{O}_K^\times|$ (so $p \ge 5$, or $p = 3$ when $K \ne \mathbb{Q}(\sqrt{-3})$), and let $F$ be a finite abelian extension of $K$ with $p \nmid [F : K]$.

1. **Two-variable main conjecture (Rubin 1991, Theorem 4.1(ii)).** Suppose $p$ splits in $K$ as $(p) = \mathfrak{p}\bar{\mathfrak{p}}$, let $F_\infty = F K_\infty$ where $K_\infty/K$ is the unique $\mathbb{Z}_p^2$-extension, and set $\Lambda = \mathbb{Z}_p[[\operatorname{Gal}(F_\infty / F)]]$. Choose one of the two primes, say $\mathfrak p$, for both the semilocal units and the ramification condition. Let $A_\infty = \varprojlim A_n$ be the inverse limit of $p$-class groups, $\mathcal{E}_\infty$ the inverse limit of global units completed at $p$, $\mathcal{U}_\infty$ the inverse limit of semilocal units at primes above $\mathfrak p$, $\overline{\mathcal{C}}_\infty$ the closure of the elliptic units, and $X_\infty = \operatorname{Gal}(M_\infty / F_\infty)$ for the maximal abelian pro-$p$ extension $M_\infty$ of $F_\infty$ unramified outside primes above $\mathfrak p$. Then, for every character $\chi$ of $\operatorname{Gal}(F/K)$,

$$
\operatorname{char}_{\Lambda_\chi}(A_\infty^\chi) = \operatorname{char}_{\Lambda_\chi}\bigl((\mathcal{E}_\infty / \overline{\mathcal{C}}_\infty)^\chi\bigr), \qquad \operatorname{char}_{\Lambda_\chi}(X_\infty^\chi) = \operatorname{char}_{\Lambda_\chi}\bigl((\mathcal{U}_\infty / \overline{\mathcal{C}}_\infty)^\chi\bigr).
$$

2. **One-variable main conjecture (Rubin 1991, Theorem 4.1(i)).** Suppose $p$ splits in $K$ as $(p) = \mathfrak{p}\bar{\mathfrak{p}}$, let $K_\infty'/K$ be the unique $\mathbb{Z}_p$-extension of $K$ unramified outside $\mathfrak{p}$, and set $F_\infty = F K_\infty'$ with $\Gamma = \operatorname{Gal}(F_\infty / F)$. Letting $M_\infty$ be the maximal abelian pro-$p$ extension of $F_\infty$ unramified outside primes above $\mathfrak{p}$ and $\mathcal{U}_{\infty, \mathfrak{p}}$ the inverse limit of semilocal units at primes above $\mathfrak{p}$, the same two equalities hold over $\Lambda_\chi = \mathbb{Z}_p[\chi][[\Gamma]]$:

$$
\operatorname{char}_{\Lambda_\chi}(A_\infty^\chi) = \operatorname{char}_{\Lambda_\chi}\bigl((\mathcal{E}_\infty / \overline{\mathcal{C}}_\infty)^\chi\bigr), \qquad \operatorname{char}_{\Lambda_\chi}(X_\infty^\chi) = \operatorname{char}_{\Lambda_\chi}\bigl((\mathcal{U}_{\infty, \mathfrak{p}} / \overline{\mathcal{C}}_\infty)^\chi\bigr).
$$

## Expansion

Decompose the proof following Rubin (1991, §§1–10):

- construction of the Euler system of elliptic units over ray class fields of $K$ and verification of its norm and congruence relations (Rubin §§1–2);
- Kolyvagin-style derivative classes for elliptic units and local divisibility bounds on ideal class groups at auxiliary primes chosen via Chebotarev's theorem (Rubin §§2–3);
- proof of the divisibility of the characteristic ideal of $A_\infty^\chi$ into that of $(\mathcal{E}_\infty / \overline{\mathcal{C}}_\infty)^\chi$ along the $\mathbb{Z}_p$- and $\mathbb{Z}_p^2$-towers (Rubin §§4–6) and equivalence with the $(X_\infty, \mathcal{U}_\infty / \overline{\mathcal{C}}_\infty)$ formulation via global class field theory;
- application of the analytic class number formula (via Kronecker's limit formula) to upgrade divisibility to exact equality of characteristic ideals (Rubin §§7–10).

## Depends on

- [Main theorem of complex multiplication for elliptic curves](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md), for ray class fields and abelian extensions of imaginary quadratic fields
- [Galois groups with restricted ramification and their modules](../../../algebraic-number-theory/galois-representations/galois-cohomology-of-number-fields/galois-groups-with-restricted-ramification.md), for Galois groups with restricted ramification above $p$

## Proof depends on

- [Main theorem of complex multiplication for elliptic curves](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/main-theorem-of-complex-multiplication.md), for class field theory of $K$ and construction of elliptic units
- [Kronecker's first limit formula](../../../modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/kronecker-limit-formulas-and-the-discriminant/kronecker-first-limit-formula.md), for Kronecker's first limit formula relating elliptic units to class numbers

## Sources

- Karl Rubin, [*The "main conjectures" of Iwasawa theory for imaginary quadratic fields*](https://doi.org/10.1007/BF01239508), Invent. Math. 103 (1991), 25–68, Theorem 4.1 (p. 39) and Theorem 5.1 (p. 43).
