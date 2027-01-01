# Nonnegativity of the squared character-twist distance

Let $f:\mathbb N\to\mathbb C$, let $q$ be a positive integer, let $\chi$ be a complex Dirichlet character modulo $q$, and let $t\in\mathbb R$ and $N\in\mathbb N$. If $|f(p)|\le 1$ for every prime $p\le N$, where $|\cdot|$ denotes complex modulus, then $D_f(\chi,t;N)\ge 0$. For $N<2$ the hypothesis is vacuous and the distance is $0$.

## Depends on

- [Squared distance to a character twist](character-twist-squared-distance.md)

## Proof depends on

- A Dirichlet character takes values of complex modulus at most $1$ (Mathlib, `DirichletCharacter.norm_le_one`).
- [Modulus of the complex exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md): $|\exp(ix)|=1$ for real $x$, here $x=t\log p$ (Mathlib special case, `Complex.norm_exp_ofReal_mul_I`).
- Complex modulus is multiplicative (Mathlib, `norm_mul`) and invariant under conjugation (Mathlib, `Complex.norm_conj`), and $\operatorname{Re}z\le|z|$ (Mathlib, `Complex.re_le_norm`). Multiplying $|\chi(p)|\le1$ by $|f(p)|\ge0$ bounds the product of moduli (Mathlib, `mul_le_mul_of_nonneg_right`), and $\operatorname{Re}z\le1$ gives $0\le1-\operatorname{Re}z$ (Mathlib, `sub_nonneg`).
- A quotient of a nonnegative real by a positive real is nonnegative (Mathlib, `div_nonneg`), and a finite sum of nonnegative reals is nonnegative (Mathlib, `Finset.sum_nonneg`).

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here from the linked definition; see also OpenAI (2026) (not read; unverified).
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
