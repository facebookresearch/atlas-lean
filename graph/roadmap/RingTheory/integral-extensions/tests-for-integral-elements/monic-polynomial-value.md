# Integrality of a monic polynomial value detects integrality of its argument

Let $A$ be a commutative algebra over a commutative ring $R$ with identity. Take $x\in A$ and a monic polynomial $p\in R[T]$ of positive degree. If the value $p(x)$, evaluated via the structure map $R\to A$, is integral over $R$, then $x$ is integral over $R$. It is the polynomial used to test $x$ that must be both monic and nonconstant.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Definition (10.21), p. 63, for the monic equation of dependence, and Theorem (10.27), p. 64, for passage down an integral tower. The pinned statement is the test using a specified nonconstant monic polynomial value.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsIntegral.of_aeval_monic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IntegralClosure/IsIntegral/Basic.lean#L133 "IsIntegral.of_aeval_monic").
