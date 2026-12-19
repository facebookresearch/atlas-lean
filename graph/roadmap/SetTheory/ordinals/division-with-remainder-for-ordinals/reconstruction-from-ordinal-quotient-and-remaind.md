# Reconstruction from ordinal quotient and remainder

For ordinals $a$ and $b\ne 0$, the quotient $a/b$ is the largest ordinal $q$ with $bq\le a$. The remainder $a\bmod b$ is the ordinal difference $a-b(a/b)$: it is the unique tail left after the initial segment of order type $b(a/b)$. Thus $b(a/b)+(a\bmod b)=a$. For $b=0$ the quotient is zero by convention and the remainder is $a$, so the same identity holds.

## Sources

- Mathlib, [`Ordinal.div_add_mod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Ordinal/Arithmetic.lean#L732 "Ordinal.div_add_mod").
