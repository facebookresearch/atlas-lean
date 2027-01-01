# Capacity region of the two-receiver broadcast channel (open problem)

Describe, for every [two-receiver discrete memoryless broadcast channel](two-receiver-discrete-memoryless-broadcast-channel.md), its private-message capacity region: the closure of the rate pairs at which a sender can deliver independent messages to the two receivers with average error probability tending to zero.

## What would settle it

For every such channel, a proposed region given explicitly in terms of the channel law, and not merely as a restatement of the definition as a limit over all codes, together with a proof that it, or its closure, equals the private-message capacity region: every achievable rate pair lies in the proposed region (converse), and every pair of the proposed region is a limit of achievable rate pairs (achievability). The alphabets, the channel law, the messages and the average-error convention are those of the linked definition. The proof must come from a settling source; preprints alone settle nothing. A settled answer for a smaller class of channels is progress but does not settle the question.

## Depends on

- [Two-receiver discrete memoryless broadcast channel and its private-message capacity region](two-receiver-discrete-memoryless-broadcast-channel.md)
- [Mutual information of a finite joint law](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Conditional mutual information of a finite joint law](../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Proof depends on

None.

## Status

As of 2026-12-28, from the sources below (read on 28 December 2026), no description of the capacity region has been found for general two-receiver broadcast channels: El Gamal and Kim state this in their lecture notes (Lecture Notes 5, p. 5–4; Lecture Notes 9, p. 9–2). The region is known for some classes of channels. For degraded channels, those for which some conditional probability mass function $q(y_2 \mid y_1)$ gives $p(y_2 \mid x) = \sum_{y_1} p(y_1 \mid x)\, q(y_2 \mid y_1)$ for all $x$ and $y_2$, where $p(y_1 \mid x)$ and $p(y_2 \mid x)$ are the channel's conditional marginals (Lecture Notes 5, p. 5–20), it consists of the nonnegative rate pairs with $R_1 \le I(X; Y_1 \mid U)$ and $R_2 \le I(U; Y_2)$ for some joint probability mass function $p(u, x)$ of an auxiliary variable $U$, with values in a finite set $\mathcal U$ of size $|\mathcal U| \le \min\{|\mathcal X|, |\mathcal Y_1|, |\mathcal Y_2|\} + 1$, and the input $X$ sent through the channel, so that $(U, X, Y_1, Y_2)$ has the law $p(u, x)\, p(y_1, y_2 \mid x)$ (Theorem 2, p. 5–22, and p. 5–23). Here the [mutual information](../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md) and [conditional mutual information](../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md) are in bits. For every channel, Marton's inner bound makes achievable the rate pairs with $R_1 \lt I(U_1; Y_1)$, $R_2 \lt I(U_2; Y_2)$ and $R_1 + R_2 \lt I(U_1; Y_1) + I(U_2; Y_2) - I(U_1; U_2)$, for auxiliary variables $U_1, U_2$ with values in finite sets, any joint probability mass function $p(u_1, u_2)$, and an input $X = x(U_1, U_2)$ sent through the channel (Lecture Notes 9, Theorem 2, p. 9–20); this bound is tight for semi-deterministic channels, in which $Y_1$ is a function of $X$ (p. 9–21).

The unrefereed preprint of Huang, Liu and Liu reports channels on which Marton's inner bound, which it describes as the best known achievable region and whose tightness it describes as open since 1979, falls strictly short of the capacity region (arXiv:2608.19869v1, abstract); when read, its listing showed no acceptance note or journal reference. That result would not determine the capacity region.

## Sources

- Abbas El Gamal and Young-Han Kim, *Lecture Notes on Network Information Theory*, arXiv:1001.3404v4 (2010): Lecture Notes 1, p. 1–32 (script letters denote finite sets); Lecture Notes 5, p. 5–4 (the general region is open), p. 5–20 (degraded channels), p. 5–22 (Theorem 2, the region for degraded channels) and p. 5–23 (the auxiliary variable reaches the outputs only through the input); Lecture Notes 9, p. 9–2 (the general region is open), p. 9–20 (Theorem 2, Marton's inner bound) and p. 9–21 (semi-deterministic channels). <https://arxiv.org/abs/1001.3404v4>
- Mian Huang, Yanxiao Liu and Yi Liu, *Sub-optimality of Marton's Inner Bound for the Two-Receiver Broadcast Channel*, arXiv:2608.19869v1 (2026), abstract. The paper is an unrefereed preprint. <https://arxiv.org/abs/2608.19869v1>
