# The annihilator of a semimodule

Let $R$ be a semiring with identity and $M$ a left $R$-semimodule, so addition in $M$ makes it a commutative monoid. Its **annihilator** is the kernel of the action homomorphism from $R$ to the semiring of additive endomorphisms of $M$. In element notation this ideal is

$$
\operatorname{Ann}_R(M)=\{r\in R\mid rm=0\text{ for every }m\in M\}.
$$

Multiplication in $R$ need not be commutative, and additive inverses in $M$ are not required.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 07T7](https://stacks.math.columbia.edu/tag/07T7), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, Definition 10.40.3(2), for modules over commutative rings; the semiring setting is not part of that definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.annihilator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L869 "Module.annihilator"), [Module.mem_annihilator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L871 "Module.mem_annihilator").
