# The generator of the integral power basis of a cyclotomic field

Let $n$ be a positive integer and $K$ a field of characteristic zero generated over
$\mathbb Q$ by a primitive $n$th root of unity $\zeta$. Write $\theta$ for $\zeta$
viewed as an element of the ring of integers $\mathcal O_K$.

The integral power basis of $\mathcal O_K$ obtained from the power basis of
$\mathbb Z[\zeta]$ by the canonical $\mathbb Z$-algebra isomorphism
$\mathbb Z[\zeta]\simeq\mathcal O_K$ has generator $\theta$. In other words,
its $i$th vector is $\theta^i$, with indices starting at zero.

## Sources

- Mathlib, [the integral power basis](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean#L843 "IsPrimitiveRoot.integralPowerBasis") and [its generator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean#L848 "IsPrimitiveRoot.integralPowerBasis_gen").
