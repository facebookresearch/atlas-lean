# Length of an unrestricted product of copies of a module

Let $I$ be a set and $M$ a left module over a ring $R$ with identity. Form $M^I$, the module of all functions from $I$ to $M$ with pointwise operations; their supports may be infinite. Let $c(I)=|I|$ for a finite set and $c(I)=\infty$ for an infinite set. The length of the product is

$$\ell_R(M^I)=c(I)\,\ell_R(M).$$

The multiplication is in $\mathbb N\cup\{\infty\}$, with zero times infinity in either order equal to zero. Thus for infinite $I$ and nonzero $M$ the length is infinite; it is zero when $I$ is empty or $M$ is zero. The ring need not be commutative.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), version of 1 September 2013, (19.1), p. 112, for finite and infinite length in its commutative-ring setting, not a formula for unrestricted products. The equality here is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.length_pi](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Length.lean#L244 "Module.length_pi").
