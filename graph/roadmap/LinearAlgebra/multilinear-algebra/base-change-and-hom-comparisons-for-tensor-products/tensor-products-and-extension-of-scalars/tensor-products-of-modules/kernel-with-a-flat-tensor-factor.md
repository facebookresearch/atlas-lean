# Tensoring with a flat module preserves the kernel of a linear map

Let $R$ and $S$ be commutative rings with identity, with $S$ an $R$-algebra. Let $M$ be an $S$-module whose action by $R$ agrees with restriction of scalars along $R\to S$. Suppose $M$ is flat over $R$. For any $R$-linear map $f:N\to P$, there is an $S$-linear isomorphism

$$M\otimes_R\ker f\ \longrightarrow\ \ker\!\left(\operatorname{id}_M\otimes f:M\otimes_R N\to M\otimes_R P\right).$$

It sends $m\otimes x$ to $m\otimes x$ in $M\otimes_R N$, now regarded as a member of the kernel. The $S$-action is on the first tensor factor. The map $f$ need not be surjective, and neither $N$ nor $P$ needs to be flat.

## Related results

- [Tensoring with a flat module preserves exactness](../../../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (9.5), p. 55, for exactness of tensoring with a flat module over the base ring. The pinned construction gives the displayed isomorphism with its additional $S$-linearity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [LinearMap.tensorKerEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Equalizer.lean#L140 "LinearMap.tensorKerEquiv").
