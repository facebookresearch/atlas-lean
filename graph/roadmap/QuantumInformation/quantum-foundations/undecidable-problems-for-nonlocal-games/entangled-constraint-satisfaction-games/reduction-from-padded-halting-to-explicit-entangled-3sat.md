# Reduction from padded halting to explicit entangled 3SAT

There is $s\in(0,1)$ and a polynomial-time reduction from the $\exp$-padded halting problem to explicit entangled 3SAT with uniform questions.

**Theorem (Culf, Mastel, Paddock and Spirig).** There exists $s\in(0,1)$ such that there is a polynomial-time reduction from the $\exp$-[padded halting problem](padded-halting-problem.md) to [$\mathrm{CSP}_{c\text{-}v}(\mathrm{3SAT})^{\ast}_{1,s}$](constraint-system-games-and-entangled-csps.md) (Lemma 18).

## Depends on

- [The padded halting problem](padded-halting-problem.md)
- [Constraint system games and entangled constraint satisfaction problems](constraint-system-games-and-entangled-csps.md)

## Expansion

Prove that there exists a constant $0<s<1$ such that there is a polynomial-time reduction from the halting problem to $\mathrm{SuccinctCSP}_{c\text{-}v}(\mathrm{3SAT})_{1,s}^\ast$ (Culf and Mastel; Theorem 16 of the source).

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, "The quantum smooth label cover problem is undecidable", ICALP 2026, LIPIcs 374, article 71, doi:10.4230/LIPIcs.ICALP.2026.71: Lemma 18 (pp. 71:16–71:17).
