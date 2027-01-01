# Buss's theory $T^i_2$

For every integer $i\ge 0$, $T^i_2$ is the union of [the base axioms](buss-basic.md) and the [ordinary induction scheme](buss-ind.md) for all [$\Sigma^b_i$ formulas](buss-sigma-b.md), with any finite number of parameters (possibly zero):

$$
T^i_2=\mathrm{BASIC}\cup\mathrm{IND}(\Sigma^b_i).
$$

At $i=0$ only sharply bounded quantifiers are allowed in the induction formula.

## Sources

Source: `CSLibExt.Logics.FirstOrder.BoundedArithmetic`, `Cslib.Logic.FOL.BoundedArithmetic.T2i`.

- Samuel R. Buss, [*Bounded arithmetic and propositional proof complexity*](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf), in *Logic of Computation*, Springer, 1997, §2 (not read; unverified).
