# Shokrollahi Raptor codes

Raptor codes, an LT code with a constant maximum output degree preceded by a high-rate precode, are fountain codes for which k(1+epsilon) received output symbols recover the k input symbols with high probability, with linear-time encoding and decoding.

**Theorem (Shokrollahi, 2006).** Fix $0 < \epsilon < 1$ and let $D = \lceil 4(1+\epsilon)/\epsilon \rceil$, $\mu = \epsilon/2 + (\epsilon/2)^2$ and

$$
\Omega_D(x) = \frac{1}{\mu + 1}\Bigl(\mu x + \sum_{i=2}^{D} \frac{x^i}{(i-1)i} + \frac{x^{D+1}}{D}\Bigr).
$$

Input, intermediate and output symbols are elements of a fixed vector space over $\mathbb{F}_2$, added by XOR. For $k \ge 1$ let $R = (1 + \epsilon/2)/(1 + \epsilon)$ and $n = \lceil k/R \rceil$. Then there exists a sequence of linear precodes $\mathcal{C}_n$ of dimension $k$ and block length $n$ (explicitly instantiated in Shokrollahi (2006) via Tornado/irregular LDPC erasure codes of Luby–Mitzenmacher–Shokrollahi–Spielman, with encoding and belief-propagation decoding cost $O(n(1 + \ln(1/\epsilon)))$ and capable of recovering with probability $1 - o(1)$ from any uniformly distributed random erasure subset of size at most $\lfloor \delta_0 n \rfloor$, where $\delta_0 := \frac{\epsilon}{4(1+\epsilon)}$ is strictly below the code's $1 - R = \frac{\epsilon}{2(1+\epsilon)}$ redundancy) such that the Raptor code obtained by encoding $k$ input symbols with $\mathcal{C}_n$ and then producing an unbounded stream of LT output symbols — each the XOR of a set of intermediate symbols whose size is drawn from $\Omega_D$ and whose elements are uniform, independently for each output symbol — satisfies the following as $k \to \infty$ with $\epsilon \in (0, 1)$ fixed: for any set of $\lceil k(1 + \epsilon) \rceil$ output indices fixed independently of the encoder's random choices (for example the first $\lceil k(1+\epsilon) \rceil$ symbols received over an erasure channel independent of the encoder), belief-propagation (peeling) decoding of the LT code followed by belief-propagation decoding of $\mathcal{C}_n$ recovers all $k$ input symbols with probability tending to $1$; each output symbol costs $O(1 + \ln(1/\epsilon))$ symbol operations on average to generate, and decoding costs $O(k(1 + \ln(1/\epsilon)))$ symbol operations.

## Expansion

The LT stage with degree distribution $\Omega_D$ has constant average output degree $\Omega_D'(1) = O(1 + \ln(1/\epsilon))$. By Shokrollahi's and–or tree analysis (Theorem 1 and Proposition 5 of the source), given $\lceil k(1+\epsilon) \rceil$ output symbols whose indices are independent of the encoder's random choices, peeling decoding recovers all but at most $\delta_0 n = \frac{\epsilon}{4(1+\epsilon)} n$ of the $n$ intermediate symbols with probability $1 - o(1)$. Because the LT output neighbourhoods are symmetric across the $n$ intermediate coordinates, the distribution of the residual erased coordinate set is permutation-invariant (exchangeable), so conditioned on its size it is uniformly random over subsets of that size. Since $\delta_0 < 1 - R = \frac{\epsilon}{2(1+\epsilon)}$, an LMSS-type capacity-approaching erasure precode $\mathcal{C}_n$ of rate $R$ decodes this residual random erasure pattern in $O(n(1 + \ln(1/\epsilon)))$ symbol operations with failure probability $o(1)$. Total encoding and decoding costs scale with the edge count of the LT graph plus the linear precode cost, giving $O(1 + \ln(1/\epsilon))$ per output symbol and $O(k(1 + \ln(1/\epsilon)))$ overall (the additive $1$ keeps the bound valid uniformly as $\epsilon \to 1^-$). An adversary selecting received output indices after inspecting the encoder's neighbourhoods is not covered.

Key unstated prerequisites needed before this node is ready for formalization:

- LT codes, output degree distributions and belief-propagation (peeling) decoding over the erasure channel.
- The and–or tree analysis of the fraction of intermediate symbols recovered.
- The precode condition and its linear-time decoding.

## Depends on

- [Luby–Mitzenmacher–Shokrollahi–Spielman capacity-achieving erasure codes](lmss-capacity-achieving-erasure-codes.md)

## Proof depends on

- [Luby–Mitzenmacher–Shokrollahi–Spielman capacity-achieving erasure codes](lmss-capacity-achieving-erasure-codes.md)
- [Gallager's $(n, j, k)$ matrix with $n = mk$](gallager-matrix.md)
- [Capacity of BSC, BEC and symmetric channels](../../channel-coding/capacity-of-bsc-bec-and-symmetric-channels.md)

## Sources

- A. Shokrollahi, "Raptor codes", *IEEE Transactions on Information Theory* 52(6) (2006), 2551–2567, [doi:10.1109/TIT.2006.874390](https://doi.org/10.1109/TIT.2006.874390) (main theorem on Raptor codes with constant-cost encoding and decoding).
