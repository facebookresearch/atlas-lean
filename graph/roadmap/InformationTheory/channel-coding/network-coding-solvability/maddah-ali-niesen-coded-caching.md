# Maddah-Ali–Niesen fundamental limits of coded caching

In a shared-link caching network with N files and K users each caching M files, coded placement and coded multicast delivery achieve rate K(1-M/N)/(1+KM/N) at the corner memories, and the resulting scheme is within a factor 12 of the optimal memory-rate tradeoff.

**Theorem (Maddah-Ali–Niesen, 2014).** Let $K \ge 1$ and $N \ge 1$. A server holds $N$ files of $F$ bits each and is connected to $K$ users through an error-free shared link; each user has a cache of $MF$ bits, $0 \le M \le N$, filled before demands are known, and then each user requests one file. A memory–rate pair $(M, R)$ is achievable if for all sufficiently large $F$ there is a placement such that for every demand vector the server can satisfy all users by broadcasting at most $RF$ bits. Let $R^*(M)$ be the infimum of achievable $R$. For $M \in \{0, N/K, 2N/K, \ldots, N\}$ the rate

$$
R_C(M) = K\Bigl(1 - \frac{M}{N}\Bigr) \cdot \min\Bigl\{\frac{1}{1 + KM/N},\ \frac{N}{K}\Bigr\}
$$

is achievable, as is the lower convex envelope $R_C(M)$ of these points for general $M \in [0, N]$ (by memory sharing), and

$$
R_C(M) \le 12\, R^*(M) \qquad \text{for all } 0 \le M \le N .
$$

At $M = N$ both sides are $0$; for $M < N$ one has $R^*(M) > 0$, so the ratio $R_C(M)/R^*(M)$ is defined and at most $12$.

## Expansion

The first option in the minimum is the coded scheme: for $t = KM/N \in \{0, \ldots, K\}$, split each file into $\binom{K}{t}$ subfiles indexed by $t$-subsets of users and let each user cache the subfiles whose index contains it; for each $(t+1)$-subset $S$ of users, send the XOR of the subfiles wanted by each user in $S$ and indexed by $S$ minus that user, which each user in $S$ decodes by cancelling the others from its cache. This needs $\binom{K}{t+1}/\binom{K}{t} = K(1 - M/N)/(1 + t)$ file units. The second option, $N(1 - M/N)$, is uncoded: every user caches the same fraction $M/N$ of each file, and the server sends the uncached parts of all $N$ files. Convex combinations are achieved by splitting files and memory proportionally. The converse uses cut-set arguments over sets of users and sequences of demands, with a case analysis giving the constant $12$.

Key unstated prerequisites needed before this node is ready for formalization:

- The shared-link caching model with placement and delivery phases.
- The coded placement and XOR delivery scheme, uncoded delivery, and memory sharing.
- Cut-set lower bounds over user subsets and demand sequences.

## Depends on

- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)

## Proof depends on

- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)
- [Cut-set outer bound for discrete memoryless networks](../shannon-s-channel-coding-theorem/interference-relay-and-feedback/cut-set-bound-for-networks.md)
- [Fano's inequality](../../information-inequalities/fano-s-inequality/fano-inequality.md)

## Sources

- M. A. Maddah-Ali and U. Niesen, "Fundamental limits of caching", *IEEE Transactions on Information Theory* 60(5) (2014), 2856–2867, [doi:10.1109/TIT.2014.2306938](https://doi.org/10.1109/TIT.2014.2306938) (the achievability theorem for the coded scheme and the order-optimality theorem with constant 12).
