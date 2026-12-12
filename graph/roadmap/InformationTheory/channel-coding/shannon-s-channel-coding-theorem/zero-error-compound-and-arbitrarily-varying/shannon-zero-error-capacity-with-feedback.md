# Shannon zero-error capacity with feedback

With noiseless feedback, the zero-error capacity of a discrete memoryless channel is zero if every two inputs are confusable and otherwise has an explicit single-letter formula.

**Theorem (Shannon, 1956).** Let $W$ be a discrete memoryless channel with finite input alphabet $\mathcal{X}$ and output alphabet $\mathcal{Y}$, and for $y \in \mathcal{Y}$ let $S_y = \{x : W(y \mid x) > 0\}$. Let $C_{0F}$ be the zero-error capacity with noiseless instantaneous feedback. If every two inputs are confusable (for all $x, x'$ there is $y$ with $x, x' \in S_y$), then $C_{0F} = 0$. Otherwise

$$
C_{0F} = -\log_2 \min_{P} \max_{y \in \mathcal{Y}} \sum_{x \in S_y} P(x),
$$

the minimum over probability distributions $P$ on $\mathcal{X}$. In general $C_{0F}$ can be strictly larger than the zero-error capacity $C_0$ without feedback.

## Expansion

Achievability: with feedback the encoder knows the set of messages still consistent with the outputs; using a probability assignment $P$, each output reduces the weight of consistent messages by at least the factor $\max_y \sum_{x \in S_y} P(x)$, and a final phase uses two non-confusable inputs to resolve the last ambiguity. Converse: for any feedback strategy, an adversarial choice of outputs keeps at least a fraction $\min_P \max_y P(S_y)$ of the messages consistent at each step.

Key unstated prerequisites needed before this node is ready for formalization:

- Zero-error capacity of a channel and its confusability graph.
- Adaptive (feedback) zero-error strategies and the consistent-message-set argument.

## Depends on

- [Lovász's theorem: the Shannon capacity of the pentagon](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/shannon-capacity-pentagon.md)

## Proof depends on

- [Lovász's theorem: the Shannon capacity of the pentagon](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/shannon-capacity-pentagon.md)
- [Lovász's bound on the Shannon capacity](../../../../GraphTheory/graph-invariants-and-labelings/shannon-capacity-of-a-graph/le-lovasz-theta-of-tendsto.md)

## Sources

- C. E. Shannon, "The zero error capacity of a noisy channel", *IRE Transactions on Information Theory* 2(3) (1956), 8–19, [doi:10.1109/TIT.1956.1056798](https://doi.org/10.1109/TIT.1956.1056798) (theorem on zero-error capacity with feedback).
