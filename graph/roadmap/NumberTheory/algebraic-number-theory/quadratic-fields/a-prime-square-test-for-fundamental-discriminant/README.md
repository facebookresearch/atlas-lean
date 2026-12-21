# A prime-square test for fundamental discriminants

An integer $D$ is a fundamental discriminant if and only if $D\equiv0$ or $1\pmod4$ and there is no prime $p$ for which $D=p^2 e$ with an integer $e\equiv0$ or $1\pmod4$. This convention includes $D=1$.

## Idea

It is not enough to test ordinary squarefreeness: a fundamental discriminant can be divisible by four. The congruence test on the quotient distinguishes square factors allowed by that exception.

## Statements

- [Removing a prime square from a discriminant](removing-a-prime-square-from-a-discriminant.md) — `Int.isFundamentalDiscr_iff_forall_prime`.
