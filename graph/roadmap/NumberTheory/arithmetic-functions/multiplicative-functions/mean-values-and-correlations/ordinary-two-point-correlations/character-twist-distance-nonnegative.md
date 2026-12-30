# Nonnegativity of the squared character-twist distance

Let $f:\mathbb N\to\mathbb C$, let $q$ be a positive integer, let $\chi$ be a complex Dirichlet character modulo $q$, and let $t\in\mathbb R$ and $N\in\mathbb N$. If $|f(p)|\le 1$ for every prime $p\le N$, where $|\cdot|$ denotes complex modulus, then $D_f(\chi,t;N)\ge 0$. For $N<2$ the hypothesis is vacuous and the distance is $0$.

## Depends on

- [Squared distance to a character twist](character-twist-squared-distance.md)

## Proof depends on

- A Dirichlet character takes values of complex modulus at most $1$ on $\mathbb Z/q\mathbb Z$, and $\exp(it\log p)$ has modulus $1$ for real $t\log p$.
- Complex modulus is multiplicative and invariant under conjugation, $\operatorname{Re}(z)\le |z|$, and a finite sum of nonnegative reals is nonnegative.

## Expansion

Establish the summand bound $\operatorname{Re}(f(p)\overline{\chi(p)\exp(it\log p)})\le |f(p)|\,|\chi(p)|\le 1$ for each prime $p\le N$ and sum over $p\le N$.

## Sources

- Derived here from the linked definition; see also OpenAI (2026) (not read; unverified).
- The only source given for this statement is OpenAI's published material, which we have not read; we have not checked the statement against a source.
