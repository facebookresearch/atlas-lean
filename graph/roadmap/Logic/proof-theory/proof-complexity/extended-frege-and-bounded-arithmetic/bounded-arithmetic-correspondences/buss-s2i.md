# Buss's theory $S^i_2$

For every integer $i\ge 0$, $S^i_2$ is the union of [the base axioms](buss-basic.md) and the [polynomial induction scheme](buss-pind.md) for all [$\Sigma^b_i$ formulas](buss-sigma-b.md), with any finite number of parameters (possibly zero):

$$
S^i_2=\mathrm{BASIC}\cup\mathrm{PIND}(\Sigma^b_i).
$$

At $i=0$ only sharply bounded quantifiers are allowed in the induction formula.

## Sources

Source: `CSLibExt.Logics.FirstOrder.BoundedArithmetic`, `Cslib.Logic.FOL.BoundedArithmetic.S2i`.

- Samuel R. Buss, [*Bounded arithmetic and propositional proof complexity*](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf), in *Logic of Computation*, Springer, 1997, §2 (not read; unverified).
