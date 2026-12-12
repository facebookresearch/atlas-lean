# Ahlswede dichotomy for arbitrarily varying channels

The deterministic-code capacity of an arbitrarily varying channel under average error is either zero or equal to its random-code capacity, which is given by a max–min mutual information formula.

**Theorem (Ahlswede, 1978).** Let $\{W_s : s \in \mathcal{S}\}$ be a family of channels from a finite input alphabet $\mathcal{X}$ to a finite output alphabet $\mathcal{Y}$, indexed by a finite state set $\mathcal{S}$; the arbitrarily varying channel (AVC) transmits $x^n$ as $W^n_{s^n}(y^n \mid x^n) = \prod_i W_{s_i}(y_i \mid x_i)$ for an unknown, arbitrary state sequence $s^n$. For $q$ a law on $\mathcal{S}$ let $W_q = \sum_s q(s) W_s$. The random-code capacity (codes chosen at random with shared randomness, error averaged over messages, worst case over $s^n$) is

$$
C_r = \max_{P} \min_{q} I(P, W_q),
$$

and the capacity $C$ for deterministic codes under the average error criterion satisfies the dichotomy: either $C = 0$ or $C = C_r$.

## Expansion

The random-code capacity formula follows by a minimax argument (Blackwell–Breiman–Thomasian) over convex hulls of channels. For the dichotomy, Ahlswede's elimination technique shows that if $C > 0$, a random code achieving $C_r$ can be replaced by a uniform mixture of only $n^2$ deterministic codes with small error for every state sequence, via a Chernoff bound and a union bound over the $|\mathcal{S}|^n$ state sequences; the sender then transmits the index of the chosen code with a positive-rate deterministic code of negligible length.

Key unstated prerequisites needed before this node is ready for formalization:

- Arbitrarily varying channels, random versus deterministic codes, and the average error criterion.
- The minimax theorem for mutual information over convex sets of channels.
- Chernoff bounds for the elimination (derandomization) step.

## Depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Weak converse for discrete memoryless channels](../channel-coding-weak-converse.md)
- [Type class](../../../entropy-and-mutual-information/method-of-types/type-class.md)

## Sources

- R. Ahlswede, "Elimination of correlation in random codes for arbitrarily varying channels", *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 44(2) (1978), 159–175, [doi:10.1007/BF00533053](https://doi.org/10.1007/BF00533053) (main theorem).
