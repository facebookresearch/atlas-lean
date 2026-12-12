# Körner–Marton coding of the modulo-two sum

For a doubly symmetric binary source, the modulo-two sum can be recovered from separate encodings at rate h(p) per encoder using one common linear code, strictly less than the Slepian-Wolf sum rate needed to recover both sources.

**Theorem (Körner–Marton, 1979).** Let $p \in (0, \tfrac12)$ and let $(X_i, Z_i)$ be i.i.d. pairs of independent binary random variables with $X_i$ uniform on $\{0, 1\}$ and $Z_i \sim \mathrm{Bernoulli}(p)$; let $Y_i = X_i \oplus Z_i$ (a doubly symmetric binary source: $X_i$ and $Y_i$ are both uniform and $P(X_i \ne Y_i) = p$, with $Z_i$ independent of $X_i$). Two encoders observe $X^n$ and $Y^n$ separately and send at rates $R_1, R_2$ (bits per symbol); the decoder must recover $Z^n = X^n \oplus Y^n$ with error probability tending to $0$. The closure of the set of achievable rate pairs is exactly

$$
\{(R_1, R_2) : R_1 \ge h(p),\ R_2 \ge h(p)\},
$$

where $h(p) = -p\log_2 p - (1-p)\log_2(1-p)$. Achievability uses the same parity-check matrix $H$ (of a linear code with rate $1 - h(p) - \varepsilon$ that is good for the binary symmetric channel) at both encoders: the decoder computes $HX^n \oplus HY^n = HZ^n$ and decodes $Z^n$ from its syndrome. The sum rate $2h(p)$ is smaller than the Slepian–Wolf sum rate $H(X, Y) = 1 + h(p)$.

## Expansion

Achievability: random linear codes achieve the capacity $1 - h(p)$ of the binary symmetric channel with syndrome decoding, equivalently they compress a Bernoulli$(p)$ source to rate $h(p)$ via syndromes; linearity makes the two syndromes add to the syndrome of $Z^n$. Converse: if the decoder were also given $X^n$ (equivalently, encoder 1 sent $X^n$ uncompressed), encoder 2 would still have to convey $Z^n$, which is a function of $Y^n$ given $X^n$, so $R_2 \ge H(Z \mid X) = H(Z) = h(p)$ by the Slepian–Wolf converse and Fano's inequality; here the independence of $Z$ and $X$ is used. The symmetric argument, using that $Z$ is also independent of $Y$, gives $R_1 \ge h(p)$. Without that independence the bound fails: with $X$ uniform, $P(Y = 1 \mid X = 0) = 1/2$ and $P(Y = 0 \mid X = 1) = 0$ one has $P(X \ne Y) = 1/4$ but $H(Z \mid X) = 1/2 < h(1/4)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Linear codes and syndrome decoding achieving binary symmetric channel capacity.
- Syndrome compression of a Bernoulli source at rate equal to its entropy.
- Fano's inequality for the converse.

## Depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)

## Proof depends on

- [Shannon entropy](../../entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/shannon-entropy.md)
- [Slepian–Wolf theorem](../slepianwolf-theorem.md)
- [Fano's inequality](../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Capacity of BSC, BEC and symmetric channels](../../channel-coding/capacity-of-bsc-bec-and-symmetric-channels.md)

## Sources

- J. Körner and K. Marton, "How to encode the modulo-two sum of binary sources", *IEEE Transactions on Information Theory* 25(2) (1979), 219–221, [doi:10.1109/TIT.1979.1056022](https://doi.org/10.1109/TIT.1979.1056022) (main theorem).
