# Coordinate projections of a product of probability spaces preserve measure

For each $i$ in an arbitrary index set $I$, let $\mu_i$ be a probability measure on a measurable space
$\Omega_i$. Give $\Omega = \prod_{i \in I} \Omega_i$ the product σ-algebra and the
[product measure](infinite-pi.md) $P = \bigotimes_{i \in I} \mu_i$.

For every $i \in I$, the coordinate projection $\pi_i : \Omega \to \Omega_i$, $\pi_i(\omega) = \omega_i$,
is measurable and sends $P$ to $\mu_i$. In other words, for every measurable $A \subseteq \Omega_i$,

$$
P\{\omega \in \Omega : \omega_i \in A\} = \mu_i(A).
$$

## Sources

- Mathlib, [`measurePreserving_eval_infinitePi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/ProductMeasure.lean#L466-L475), with the definition of [`MeasureTheory.MeasurePreserving`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Dynamics/Ergodic/MeasurePreserving.lean#L42-L47).
