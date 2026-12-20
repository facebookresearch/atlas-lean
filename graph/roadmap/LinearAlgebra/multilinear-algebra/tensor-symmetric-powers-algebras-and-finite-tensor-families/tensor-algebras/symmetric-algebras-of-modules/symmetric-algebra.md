# The symmetric algebra of a semimodule

Let $R$ be a commutative semiring and $M$ an $R$-semimodule with commutative addition. Write $j:M\to T_R(M)$ for the degree-one map into the tensor algebra. The **symmetric algebra** $\operatorname{Sym}_R(M)$ is the quotient of $T_R(M)$ by the smallest semiring congruence identifying

$$
j(x)j(y)\ \sim\ j(y)j(x)\qquad (x,y\in M).
$$

A congruence here is an equivalence relation compatible with addition and multiplication; the construction does not require subtraction in $R$ or $M$.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00DM](https://stacks.math.columbia.edu/tag/00DM), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, §10.13, paragraph defining the symmetric algebra, for modules over commutative rings, where the relations can instead be written as differences generating a two-sided ideal.
- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), §10, p. 43, tensor-algebra quotient in the ring setting; not the general semiring construction.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SymmetricAlgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SymmetricAlgebra/Basic.lean#L50 "SymmetricAlgebra").
