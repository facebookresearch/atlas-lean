# Quillen–Suslin theorem

Let $k$ be a field and let $n$ be a natural number. Every finitely
generated projective module over the polynomial ring $k[x_1, \dots, x_n]$ in $n$ variables is
free. The module's additive structure is only assumed to be a commutative monoid; over a ring it
is automatically a group, so the usual statement for an additive group is a special case.

Proof: The argument follows Quillen's induction and patching route, using Roberts'
idempotent-matrix proof of local Horrocks; see Quillen (1976), Lam, Lang, and Dicks.

## Sources

- Serre's conjecture proved by D. Quillen, Invent. Math. 36 (1976) and A. A. Suslin, Dokl. Akad. Nauk SSSR 229 (1976); Lam, Serre's Problem; Lean states field case over `MvPolynomial (Fin n) k` with PID generalization existing.
