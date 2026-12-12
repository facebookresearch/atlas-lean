# Csiszár–Körner broadcast channel with confidential messages

For a general broadcast channel with a confidential message for one receiver, the secrecy capacity is a maximum over prefixed auxiliaries of I(V;Y) minus I(V;Z), and it is positive exactly when the eavesdropper's channel is not less noisy.

**Theorem (Csiszár–Körner, 1978).** Let $p(y, z \mid x)$ be a discrete memoryless broadcast channel with finite alphabets, legitimate output $Y$ and eavesdropper output $Z$, with no common message. The secrecy capacity (reliable decoding at $Y$ and $\frac1n H(M \mid Z^n) \ge R - \varepsilon$) is

$$
C_s = \max_{V - X - (Y, Z)} \bigl[I(V; Y) - I(V; Z)\bigr],
$$

the maximum over auxiliaries $V$ on a finite alphabet such that $V - X - (Y, Z)$ is a Markov chain. In particular $C_s = 0$ if and only if $I(V; Z) \ge I(V; Y)$ for every such $V$, that is, if and only if the channel to $Z$ is less noisy than the channel to $Y$. Csiszár and Körner also determine the full capacity–equivocation region with a common message for both receivers.

## Expansion

Achievability: prefix a channel $p(x \mid v)$ to create a new wiretap channel from $V$ and apply wiretap coding with randomized codebooks. Converse: identify $V_i = (M, Y^{i-1}, Z_{i+1}^n)$, use Fano's inequality and the Csiszár sum identity to rewrite $H(M \mid Z^n)$ minus $H(M \mid Y^n)$ as a sum of single-letter differences, and bound each term.

Key unstated prerequisites needed before this node is ready for formalization:

- Channel prefixing and wiretap coding.
- The Csiszár sum identity and Fano's inequality.
- The less-noisy ordering of broadcast channel components.

## Depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Conditional mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)

## Proof depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Conditional mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-conditional-mutual-information.md)
- [Fano's inequality](../../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Chain rule for mutual information](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)
- [Wyner wiretap channel secrecy capacity](wyner-wiretap-channel.md)

## Sources

- I. Csiszár and J. Körner, "Broadcast channels with confidential messages", *IEEE Transactions on Information Theory* 24(3) (1978), 339–348, [doi:10.1109/TIT.1978.1055892](https://doi.org/10.1109/TIT.1978.1055892) (Theorem 1 and its corollaries).
