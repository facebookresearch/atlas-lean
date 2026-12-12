# The kernel of simultaneous reduction on a module

Let $R$ be a commutative ring with identity, $M$ any $R$-module, and $(I_j)_{j\in J}$ a finite family of pairwise comaximal ideals of $R$. Thus $I_i+I_j=R$ for distinct indices. Define the simultaneous reduction map

$$\rho:M\longrightarrow\prod_{j\in J}(R/I_j)\otimes_R M,\qquad m\longmapsto (1\otimes m)_{j\in J}.$$

Then $\ker\rho=(\bigcap_{j\in J} I_j)M$. On the right, the intersection is taken **before** multiplying by $M$: its elements are finite sums of $am$ with $a$ in every $I_j$ and $m\in M$. When $J$ is empty, the intersection is $R$ and the kernel is all of $M$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (1.14)(4)(b)–(c), p. 5, for the intersection and kernel in the regular module. The pinned kernel formula applies to every module, without a flatness or finiteness assumption.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Ideal.ker_tensorProductMk_quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/ChineseRemainder.lean#L49 "Ideal.ker_tensorProductMk_quotient").
