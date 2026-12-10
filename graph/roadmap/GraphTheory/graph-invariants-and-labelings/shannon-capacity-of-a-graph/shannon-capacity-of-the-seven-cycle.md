# Shannon capacity of the seven-cycle

What is the exact Shannon capacity $\Theta(C_7)$ of the cycle on $\mathbb{Z}/7\mathbb{Z}$, in which two vertices are adjacent when they differ by $1$ or $-1$?

For a positive integer $m$, two distinct length-$m$ words are adjacent in the strong power $C_7^{\boxtimes m}$ if in every coordinate their letters are equal or adjacent in $C_7$. Its independence number $\alpha(C_7^{\boxtimes m})$ is the largest size of a set of words no two of which are adjacent. In the multiplicative convention the quantity sought is

$$
\Theta(C_7)=\sup_{m\ge 1}\alpha(C_7^{\boxtimes m})^{1/m}.
$$

The corresponding zero-error communication rate is $\log_2\Theta(C_7)$ bits per channel use.

## Depends on

- [Strong power of a graph](strong-power.md)
- [Independent codes for the modular cycle](is-cycle-code.md)
- [Shannon capacity of the modular cycle](shannon-capacity-cycle.md)

## What would settle it

An exact answer must give a value and prove that it equals the supremum. A [code of size 367 in the fifth power](polak-schrijver-lower-bound.md), for example, gives the [lower bound](polak-schrijver-rate-lower-bound.md) $367^{1/5}\leq\Theta(C_7)$. This does not rule out higher rates at other block lengths. In the other direction, [Lovász's bound](lovasz1979-upper-bound.md) uses the [theta function](../theta-function-of-a-graph/lovasz-theta.md) to give

$$
\Theta(C_7)\leq\vartheta(C_7)=\frac{7\cos(\pi/7)}{1+\cos(\pi/7)}.
$$

For the [pentagon](shannon-capacity-pentagon.md) a code and the theta upper bound meet at $\sqrt{5}$. For the seven-cycle the two bounds displayed above do not meet. A matching lower bound may be a limit of code rates; no single finite code has to attain the capacity.

## Status

On July 31, 2026, Buys, Polak and Zuiddam described the exact capacity of $C_7$ as open (arXiv:2607.29681v1, §1). Their preprint discusses lower bounds, not an exact value.

## Sources

- C. E. Shannon, [*The zero error capacity of a noisy channel*](https://doi.org/10.1109/TIT.1956.1056798), IRE Transactions on Information Theory 2 (1956), 8–19, “The Zero Error Capacity” (the logarithmic rate).
- L. Lovász, [*On the Shannon capacity of a graph*](https://doi.org/10.1109/TIT.1979.1055985), IEEE Transactions on Information Theory 25 (1979), 1–7, Theorems 1 and 2 and Corollary 5 (the theta bound, the pentagon, and odd cycles).
- S. C. Polak and A. Schrijver, [*New lower bound on the Shannon capacity of C7 from circular graphs*](https://doi.org/10.1016/j.ipl.2018.11.006), Information Processing Letters 143 (2019), 37–40, §1 (strong powers and capacity) and §3 (the 367-word code).
- P. Buys, S. Polak and J. Zuiddam, [*Lean-verified lower bounds for the Shannon capacity of odd cycles*](https://arxiv.org/abs/2607.29681v1), arXiv:2607.29681v1 (2026), §1 (status of the question).
