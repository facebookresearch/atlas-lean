# Gelfand–Pinsker channel with state known at the encoder

For a discrete memoryless channel whose i.i.d. state is known noncausally at the encoder but not the decoder, the capacity is the maximum over auxiliaries of I(U;Y) minus I(U;S), achieved by random binning.

**Theorem (Gelfand–Pinsker, 1980).** Let $p(y \mid x, s)$ be a discrete memoryless channel with finite input, state and output alphabets, whose state sequence $S^n$ is i.i.d. with law $p(s)$ and is known in full (noncausally) to the encoder before transmission but not to the decoder. The capacity (vanishing average error probability) is

$$
C = \max_{p(u \mid s),\ x(u, s)} \bigl[I(U; Y) - I(U; S)\bigr],
$$

the maximum over conditional laws $p(u \mid s)$ on a finite alphabet with $|\mathcal{U}| \le \min\{|\mathcal{X}||\mathcal{S}|, |\mathcal{Y}| + |\mathcal{S}| - 1\}$ and functions $x : \mathcal{U} \times \mathcal{S} \to \mathcal{X}$, where the joint law is $p(s)p(u \mid s)\mathbb{1}[x = x(u,s)]p(y \mid x, s)$.

## Expansion

Achievability: generate $2^{n(R + \tilde R)}$ codewords $U^n$ in $2^{nR}$ bins; given the message and $S^n$, find a codeword in the message bin jointly typical with $S^n$ (possible if $\tilde R > I(U;S)$ by the covering lemma) and send $x(U_i, S_i)$; the decoder finds the unique jointly typical $U^n$ (possible if $R + \tilde R < I(U;Y)$). Converse: with $U_i = (M, Y^{i-1}, S_{i+1}^n)$, Fano's inequality and the Csiszár sum identity give $nR \le \sum_i [I(U_i;Y_i) - I(U_i;S_i)] + n\varepsilon_n$, and one shows $X$ may be taken a function of $(U, S)$.

Key unstated prerequisites needed before this node is ready for formalization:

- The covering lemma (binning) and the packing lemma.
- The Csiszár sum identity.
- Functional representation of an optimal channel input in terms of $(U, S)$.

## Depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Covering lemma](../../../source-coding/covering-lemma.md)
- [Fano's inequality](../../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Chain rule for mutual information](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information-chain-rule.md)

## Sources

- S. I. Gelfand and M. S. Pinsker, "Coding for channel with random parameters", *Problems of Control and Information Theory* 9(1) (1980), 19–31 (main theorem).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press (2011), [doi:10.1017/CBO9781139030687](https://doi.org/10.1017/CBO9781139030687) (Chapter 7, Gelfand–Pinsker theorem).
