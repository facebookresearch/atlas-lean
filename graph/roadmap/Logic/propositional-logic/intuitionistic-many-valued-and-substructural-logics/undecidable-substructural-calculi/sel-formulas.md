# Formulas of propositional subexponential logic and its multiplicative fragment

Fix a [subexponential signature](subexponential-signatures-for-sel.md) $\Sigma=(\Lambda,U,\leq)$. In classical propositional subexponential logic $\mathrm{SEL}_\Sigma$, let $p$ range over atoms, $u$ over $\Lambda$, and $A,B$ over formulas of either polarity. The outermost symbol determines the polarity:

$$
\begin{aligned}
\text{positive}\quad P &::= p \mid A\otimes B \mid 1 \mid A\oplus B \mid 0 \mid {!}^u A,\\
\text{negative}\quad N &::= \neg p \mid A\mathbin{\text{⅋}}B \mid \bot \mid A\mathbin{\&}B \mid \top \mid {?}^u A.
\end{aligned}
$$

The two rows pair De Morgan duals: an atom and its negation, tensor and par, their units, the additive connectives, the additive units and the two modalities at the same label. *Multiplicative subexponential logic* $\mathrm{MSEL}_\Sigma$ omits $\oplus$, $\&$, $0$ and $\top$ throughout the formula.

## Depends on

- [Subexponential signatures for classical propositional logic](subexponential-signatures-for-sel.md)

## Proof depends on

None.

## Sources

- K. Chaudhuri, “Undecidability of Multiplicative Subexponential Logic”, LINEARITY 2014, *EPTCS* 176 (2015), pp. 1–8, [arXiv:1502.04769v1](https://arxiv.org/abs/1502.04769v1), §2.1, grammar and paragraph preceding Definition 1, p. 2.
