# Cut-set outer bound for discrete memoryless networks

In any discrete memoryless network, an achievable set of rates must satisfy, for every cut separating sources from destinations, a mutual-information bound across the cut for a common joint input distribution.

**Theorem (El Gamal, 1981).** Consider a discrete memoryless network of $m$ nodes with finite alphabets, where node $k$ sends $X_k$ (a causal function of its messages and past received symbols) and receives $Y_k$ through $p(y_1, \ldots, y_m \mid x_1, \ldots, x_m)$, and $R^{(ij)}$ is the rate of an independent message from node $i$ to node $j$. If the rates $\{R^{(ij)}\}$ are achievable, then there is a joint law $p(x_1, \ldots, x_m)$ such that for every subset $S \subset \{1, \ldots, m\}$,

$$
\sum_{i \in S,\ j \in S^c} R^{(ij)} \le I\bigl(X_S;\ Y_{S^c} \mid X_{S^c}\bigr).
$$

## Expansion

For a fixed cut $S$, give all nodes in $S$ and all in $S^c$ unlimited cooperation; the messages crossing the cut must be decodable from $Y_{S^c}^n$ and the messages originating in $S^c$. Fano's inequality and the chain rule bound the total crossing rate by $\frac1n\sum_t I(X_{S,t}; Y_{S^c,t} \mid X_{S^c,t})$, and a time-sharing variable makes the bound single-letter with one common input distribution for all cuts.

Key unstated prerequisites needed before this node is ready for formalization:

- Fano's inequality for many messages and the chain rule for mutual information.
- Time-sharing (convexification) argument giving a common input law for all cuts.

## Depends on

- [Chain rule for mutual information](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)

## Proof depends on

- [Chain rule for mutual information](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)
- [Fano's inequality](../../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Weak converse for discrete memoryless channels](../channel-coding-weak-converse.md)

## Sources

- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley (2006), [doi:10.1002/047174882X](https://doi.org/10.1002/047174882X) (Theorem 15.10.1).
- A. El Gamal, "On information flow in relay networks", *Proceedings of the IEEE National Telecommunications Conference* (1981), Vol. 2, D4.1.1–D4.1.4.
