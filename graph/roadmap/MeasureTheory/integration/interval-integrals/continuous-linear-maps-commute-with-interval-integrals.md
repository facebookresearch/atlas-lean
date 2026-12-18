# Continuous linear maps commute with interval integrals

Let $\mathbb K$ be $\mathbb R$ or $\mathbb C$, let $E$ and $F$ be complete normed spaces over $\mathbb R$ that are also normed spaces over $\mathbb K$, let $L : E \to F$ be a continuous $\mathbb K$-linear map, let $\mu$ be a measure on $\mathbb R$ and let $a, b \in \mathbb R$. If $f : \mathbb R \to E$ is interval integrable for $\mu$ between $a$ and $b$, then

$$\int_a^b L\bigl(f(x)\bigr)\, d\mu(x) = L\Bigl(\int_a^b f(x)\, d\mu(x)\Bigr).$$

Here $\int_a^b g\, d\mu$ is the Bochner integral of $g$ over $(a, b]$ minus its integral over $(b, a]$, so that $\int_b^a = -\int_a^b$.

## Sources

- Mathlib, [`ContinuousLinearMap.intervalIntegral_comp_comm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L875 "ContinuousLinearMap.intervalIntegral_comp_comm").
