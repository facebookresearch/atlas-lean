# Extensions of finitely presented modules

Let $0\to L\to M\to N\to 0$ be a short exact sequence of modules over a commutative ring
$A$ with identity. If both $L$ and $N$ are finitely presented, then $M$ is finitely
presented.

## Remarks

For left modules over a ring with identity, [Module.finitePresentation_of_ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L220 "Module.finitePresentation_of_ker") uses a surjective linear map
$M\to N$ and assumes finite presentation of $N$ and of the kernel. In the displayed sequence
the injection identifies $L$ with that kernel.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 2013 edition, Proposition 5.30, p. 29, for a short exact sequence of modules over a commutative ring with finitely presented end terms.
