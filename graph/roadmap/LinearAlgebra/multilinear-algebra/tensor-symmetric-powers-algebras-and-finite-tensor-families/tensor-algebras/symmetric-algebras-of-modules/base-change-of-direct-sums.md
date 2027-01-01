# Direct sums of scalar extension maps

Let $R$ be a commutative semiring and $A$ a commutative $R$-algebra. For each $i$ in a set $I$, let $M_i$ be an $R$-semimodule, $N_i$ an $A$-semimodule with its restricted $R$-action, and $f_i:M_i\to N_i$ an $R$-linear map. Suppose that for every $i$ the map

$$
A\otimes_R M_i\longrightarrow N_i,\qquad a\otimes m\longmapsto a f_i(m)
$$

is bijective. Then the map induced by the direct sum of the $f_i$,

$$
A\otimes_R\left(\bigoplus_{i\in I}M_i\right)
\longrightarrow \bigoplus_{i\in I}N_i,\qquad
a\otimes (m_i)_{i\in I}\longmapsto (a f_i(m_i))_{i\in I},
$$

is bijective as well. The tuples have finite support; $I$ may be infinite or empty.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsBaseChange.directSum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/TensorProduct/IsBaseChangePi.lean#L120 "IsBaseChange.directSum"), with [IsBaseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsTensorProduct.lean#L323 "IsBaseChange") and [IsTensorProduct](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/IsTensorProduct.lean#L53 "IsTensorProduct").
