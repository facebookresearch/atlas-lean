# Exponential comparison between palette stages

Let $H,a,k_0,k$ be natural numbers with $H\ge3$, $\log H\le a$, $k_0\le k$, and $ak\le(a+34)k_0$. With natural logarithms, the real exponential base $e$, and natural exponents,

$$
(H/e^{38})^k\le (H/e^4)^{k_0}.
$$

The comparison permits $k_0=k=0$ and does not require either base to be at least one.

## Sources

- OpenAI, `openai/ten-proofs` at `94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`, [`palette_exponential_adjacent_transfer_sharp`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2531-L2554). The proof was checked on 11 December 2026 with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; its only axioms are `propext`, `Classical.choice`, and `Quot.sound`.
