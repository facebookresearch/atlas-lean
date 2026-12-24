# Ring maps from a quadratic ring

Let $d$ be any integer and let $R$ be a commutative ring with identity. Write $A_d$ for the ring of formal pairs $a+bT$ with $a,b\in\mathbb Z$, with componentwise addition and multiplication determined by $T^2=d$. The two coefficients are part of the data even when $d$ is a square.

There is a bijection between the elements $r\in R$ satisfying $r^2=d\cdot 1_R$ and the unital ring homomorphisms $A_d\to R$. The map corresponding to $r$ is

$$
\varphi_r(a+bT)=a\cdot 1_R+b\cdot r.
$$

Here integers act by integer multiples in the additive group of $R$. The inverse sends a homomorphism $\varphi$ to $\varphi(T)$.

## Sources

- Mathlib, [`Zsqrtd.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/Basic.lean#L856-L880), with the [formal pairs](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/Basic.lean#L29-L37), [generator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/Basic.lean#L82-L84) and [multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Zsqrtd/Basic.lean#L122-L124).
