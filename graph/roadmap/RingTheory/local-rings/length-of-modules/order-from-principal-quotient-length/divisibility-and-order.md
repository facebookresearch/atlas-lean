# Divisibility gives an inequality of principal-quotient lengths

Let $R$ be a commutative ring with identity. If $a$ divides $x$ in $R$, then

$$\operatorname{ord}_R(a)\leq\operatorname{ord}_R(x)$$

in the extended natural numbers, for the order defined by lengths of principal quotients. The implication does not require that $a$, $x$, or a factor relating them be a nonzerodivisor.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (1.9), p. 4, for the quotient map attached to nested ideals, and Theorem (19.9), p. 114, for additivity of length for a submodule and its quotient.
- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.121.2, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD), for the principal-quotient interpretation on nonzero elements of a one-dimensional Noetherian local domain.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ring.ord_le_ord_of_dvd](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/OrderOfVanishing/Basic.lean#L190 "Ring.ord_le_ord_of_dvd").
