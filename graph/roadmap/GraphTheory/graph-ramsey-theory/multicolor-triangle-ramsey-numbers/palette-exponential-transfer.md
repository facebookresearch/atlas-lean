# Exponential lower-bound transfer between color counts

Let $H,a,k_0,k$ be natural numbers with $H\ge 3$, $\log H\le a$, $k_0\le k$, and $ak\le (a+34)k_0$. Then, with real bases and natural exponents,

$$
(H/e^{38})^k\le (H/e^4)^{k_0}.
$$

Indeed $(k-k_0)\log H\le a(k-k_0)\le 34k_0$ by the assumptions. The logarithm of the left side minus the logarithm of the right side is $(k-k_0)\log H-38k+4k_0$, which is then at most $38(k_0-k)\le 0$. This comparison does not require $H/e^4\ge 1$.

## Sources

- OpenAI, [the checked Lean proof `palette_exponential_adjacent_transfer_sharp`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L2531-L2554).
