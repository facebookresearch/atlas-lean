# Abbe–Shpilka–Wigderson Reed–Muller codes for random erasures and errors

Reed–Muller codes of very low or very high rate achieve capacity on the binary erasure channel, and high-rate Reed–Muller codes correct random error patterns of size close to the number of erasures they can correct.

**Theorem (Abbe–Shpilka–Wigderson, 2015).** For integers $m \ge 1$ and $0 \le r \le m$ let $\binom{m}{\le r} = \sum_{j=0}^{r} \binom{m}{j}$, and for $U \subseteq \mathbb{F}_2^m$ let $E(U, r)$ be the $|U| \times \binom{m}{\le r}$ matrix whose row indexed by $u \in U$ consists of the values at $u$ of the multilinear monomials $\prod_{i \in T} x_i$, $T \subseteq [m]$, $|T| \le r$. The Reed–Muller code $\mathrm{RM}(\rho, m)$, $0 \le \rho \le m$, is the set of evaluation vectors on $\mathbb{F}_2^m$ of polynomials of degree at most $\rho$, and $\mathrm{RM}(m - r - 1, m)^{\perp} = \mathrm{RM}(r, m)$ for $0 \le r \le m - 1$.

1. (Erasures, high rate) For $0 \le r \le m - 1$, $\mathrm{RM}(m - r - 1, m)$ can correct the erasure pattern $U$ if and only if the rows of $E(U, r)$ are linearly independent. If $r = o(\sqrt{m / \log m})$ (Theorem 4.5 and Corollary 5.2 of the source), a uniformly random $U$ of size $(1 - o(1))\binom{m}{\le r}$ has this property with probability $1 - o(1)$.
2. (Erasures, low rate) $\mathrm{RM}(r, m)$ can correct the erasure pattern $U$ if and only if $E(\mathbb{F}_2^m \setminus U, r)$ has full column rank $\binom{m}{\le r}$. If $r = o(m)$ (Theorem 1.1 of the source), a uniformly random set $S$ of size $(1 + o(1))\binom{m}{\le r}$ has $\operatorname{rank} E(S, r) = \binom{m}{\le r}$ with probability $1 - o(1)$.
3. (Errors, unique minimum-weight decodability) If $2r + 2 \le m$, then every error pattern $U$ for which the rows of $E(U, r)$ are linearly independent is the unique error pattern of weight at most $|U|$ having its syndrome with respect to $\mathrm{RM}(m - 2r - 2, m)$ — i.e., $U$ is uniquely recoverable by minimum-weight (MAP) decoding (Theorems 1.8 and 6.13 of the source; unrestricted syndrome uniqueness fails because adding a nonzero codeword of $\mathrm{RM}(m - 2r - 2, m)$ preserves the syndrome, e.g. for $m = 2, r = 0$ a singleton and its complement share the same syndrome); consequently, for $r = o(\sqrt{m/\log m})$, $\mathrm{RM}(m - 2r - 2, m)$ uniquely corrects a uniformly random error pattern of size $(1 - o(1))\binom{m}{\le r}$ under minimum-weight decoding with probability $1 - o(1)$.

## Expansion

A linear code corrects the erasure pattern $U$ exactly when the columns of a parity-check matrix indexed by $U$ are linearly independent. For $\mathrm{RM}(m - r - 1, m)$ a parity-check matrix is a generator matrix of $\mathrm{RM}(r, m)$, whose columns indexed by $U$ are the rows of $E(U, r)$, which gives item 1; Abbe–Shpilka–Wigderson prove linear independence of random rows of $E(U, r)$ in the high-rate regime $r = o(\sqrt{m/\log m})$. For $\mathrm{RM}(r, m)$ itself, erasures on $U$ are correctable exactly when the generator matrix restricted to the unerased positions $S = \mathbb{F}_2^m \setminus U$ has full rank $\binom{m}{\le r}$, which Abbe–Shpilka–Wigderson establish for $r = o(m)$ (giving item 2, distinct from Kudekar et al.'s doubly transitive BEC capacity result at constant rate). For errors (item 3), the syndrome with respect to $\mathrm{RM}(m - 2r - 2, m)$ determines the sums over $U$ of all monomials of degree at most $2r + 1$; Abbe–Shpilka–Wigderson (Theorem 6.13) show that whenever $E(U, r)$ has linearly independent rows, no distinct error pattern $U'$ with $|U'| \le |U|$ can match that syndrome, so minimum-weight decoding recovers $U$ uniquely (an efficient $\mathrm{poly}(2^m)$ decoder for this regime was subsequently obtained by Kopparty and Potukuchi and is not claimed as part of the 2015 theorem).

Key unstated prerequisites needed before this node is ready for formalization:

- Reed–Muller codes, their dimension $\binom{m}{\le \rho}$ and the duality $\mathrm{RM}(\rho, m)^{\perp} = \mathrm{RM}(m - \rho - 1, m)$.
- Erasure correction criteria via parity-check and generator matrices.
- Rank of random evaluation matrices of low-degree multilinear monomials.

## Depends on

- [Reed–Muller code](code-2.md)
- [Dimension and distance of binary Reed–Muller codes](../reed-muller-codes-dimension-and-distance.md)

## Proof depends on

- [Reed–Muller code](code-2.md)
- [Dimension and distance of binary Reed–Muller codes](../reed-muller-codes-dimension-and-distance.md)
- [Dual code](../linear-codes/dual.md)
- [Capacity of BSC, BEC and symmetric channels](../../channel-coding/capacity-of-bsc-bec-and-symmetric-channels.md)

## Sources

- E. Abbe, A. Shpilka and A. Wigderson, "Reed–Muller codes for random erasures and errors", *IEEE Transactions on Information Theory* 61(10) (2015), 5229–5252, [doi:10.1109/TIT.2015.2462817](https://doi.org/10.1109/TIT.2015.2462817) (main theorems).
