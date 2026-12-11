# Cofinal residues detect equality of functions into a separated module

Let $R$ be a commutative ring with identity and $N$ an $R$-module separated for an ideal $I$, meaning $\bigcap_{n\ge0} I^nN=0$. Let $a:\mathbb N\to\mathbb N$ be strictly increasing. Suppose two functions $f,g:S\to N$ from an arbitrary set satisfy

$$
f(s)+I^{a(n)}N=g(s)+I^{a(n)}N\qquad(s\in S,\ n\ge0).
$$

Then $f=g$. The source $S$ carries no module structure and the functions are not required to be linear.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (22.1), p. 130, for separation by the intersection of the filtration, and Exercise (22.4), p. 131, for detection by all adic residues. The declaration tests agreement of arbitrary functions on a strictly increasing family of levels.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsHausdorff.StrictMono.funext](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Basic.lean#L109 "IsHausdorff.StrictMono.funext").
