# Quotient and remainder in formal Weierstrass division

Fix an ideal $I$ of a commutative ring $A$ with identity, series $f,g,q\in A[[X]]$
and a polynomial $r\in A[X]$. Reduce $g$ coefficientwise modulo $I$. Let $d$ be the
least exponent with nonzero coefficient in the reduction, taking $d=0$ if the
reduction is zero. The pair $(q,r)$ is a **Weierstrass division of $f$ by $g$ at $I$**
when both

$$ f=gq+r \quad\text{in } A[[X]], \qquad \deg r<d $$

hold. The zero polynomial has degree $-\infty$, so when $d=0$ the degree bound means
$r=0$. This is a condition on a given pair, with no assumption of completeness or of
nonvanishing on $g$.

## Sources

- Marcel Mohyla, [*The Iwasawa Algebra*](https://math.uni.lu/~wiese/teaching/Iwasawa-files/IwasawaAlgebra.pdf), seminar notes of May 14, 2008, Theorem 4.2 and proof, pp. 1–2, for a divisor nonzero modulo $p$ over the $p$-adic integers (the proof takes the remainder in $\mathbb Z_p[T]$). This does not define the relation for arbitrary ideals or zero reductions.
- Pinned formal statement: [PowerSeries.IsWeierstrassDivisionAt](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L113 "PowerSeries.IsWeierstrassDivisionAt").
