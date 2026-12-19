# Braverman–Rao theorem: internal information cost equals amortized communication

For every Boolean function $f : X \times Y \to \{0,1\}$, input distribution $\mu$, and error $\varepsilon \in (0, 1/2)$, the amortized distributional communication complexity of solving $k$ independent copies of $f$ equals its internal information complexity $\mathrm{IC}_{\mu}(f, \varepsilon)$.

## Statement

Let $X, Y$ be finite nonempty sets, let $f : X \times Y \to \{0,1\}$, let $\mu$ be a probability distribution on $X \times Y$, and let $\varepsilon \in (0, 1/2)$. Letting $\mathrm{IC}_{\mu}(\pi) = I(\Pi; X \mid Y) + I(\Pi; Y \mid X)$ denote the internal information cost of a protocol $\pi$ under $\mu$ and $\mathrm{IC}_{\mu}(f, \varepsilon)$ its infimum over protocols computing $f$ with $\mu$-error at most $\varepsilon$, we have

$$
\lim_{k \to \infty} \frac{D_{\mu^k, \varepsilon}(f^{\otimes k})}{k} = \mathrm{IC}_{\mu}(f, \varepsilon),
$$

where $D_{\mu^k, \varepsilon}(f^{\otimes k})$ is the minimum communication to solve $k$ independent copies of $f$ drawn from $\mu^k$ with per-coordinate error at most $\varepsilon$.

## Expansion

Decompose the Braverman–Rao characterization into four components:

1. *Direct-sum lower bound*: show that $D_{\mu^k, \varepsilon}(f^{\otimes k})$ is at least $k \cdot \mathrm{IC}_{\mu}(f, \varepsilon)$ by superadditivity of internal information cost on product distributions $\mu^k$.
2. *Correlated sampling protocol*: given two distributions $P, Q$ with relative entropy $D_{\mathrm{KL}}(P \| Q) = I$, construct an interactive protocol using $I + O(\sqrt{I} + 1)$ bits allowing Bob (who knows $Q$) to sample from Alice's distribution $P$ with small statistical error.
3. *Amortized interactive compression*: apply correlated sampling in parallel across $k$ copies of a protocol $\pi$ so that concentration of empirical divergences compresses the total transcript to $k \cdot \mathrm{IC}_{\mu}(\pi) + o(k)$ bits.
4. *Limit passage*: combine the upper and lower bounds and take $k \to \infty$.

## Depends on

- [Distributional communication complexity](../../randomized-and-distributional-communication/randomized-communication-protocols/dist-complexity.md)

## Proof depends on

- [Distributional communication complexity](../../randomized-and-distributional-communication/randomized-communication-protocols/dist-complexity.md)

## Background

- [BJKS information-complexity direct-sum lower bound for disjointness](bjks-information-complexity-disjointness.md): Direct-sum information-cost lower bound for set disjointness.

## Sources

- M. Braverman and A. Rao, "Information equals amortized communication", *IEEE Transactions on Information Theory* 60(10):6058–6069, 2014 (conference version in FOCS 2011, pp. 748–757, doi:10.1109/FOCS.2011.86), Theorem 1.4, [https://doi.org/10.1109/TIT.2014.2347282](https://doi.org/10.1109/TIT.2014.2347282).
