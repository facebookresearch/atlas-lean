# Braverman–Garg–Pankratov–Weinstein: exact communication complexity of disjointness

Braverman, Garg, Pankratov and Weinstein determined the exact leading constant of the randomized communication complexity of set disjointness with vanishing error, as the maximal information complexity of two-bit AND.

**Theorem (Braverman–Garg–Pankratov–Weinstein, 2013).** For a distribution $\mu$ on $\{0,1\}^2$, let $\mathrm{IC}_\mu(\mathrm{AND}, 0)$ be the infimum, over public-coin protocols whose output (known to both players) equals $\mathrm{AND}(x, y)$ on every input $(x, y) \in \{0,1\}^2$ with probability $1$, of the internal information cost $I(X; \Pi \mid Y) + I(Y; \Pi \mid X)$ under $(X, Y) \sim \mu$. Let

$$
C_{\mathrm{DISJ}} = \max\{\mathrm{IC}_\mu(\mathrm{AND}, 0) : \mu \text{ a distribution on } \{0,1\}^2 \text{ with } \mu(1,1) = 0\},
$$

numerically $C_{\mathrm{DISJ}} \approx 0.4827$. Let $R_\varepsilon(\mathrm{DISJ}_n)$ be the worst-case communication of public-coin protocols computing disjointness of $n$-bit inputs with error at most $\varepsilon$ on every input. Then

$$
\lim_{\varepsilon \to 0^+}\ \liminf_{n \to \infty} \frac{R_\varepsilon(\mathrm{DISJ}_n)}{n} = \lim_{\varepsilon \to 0^+}\ \limsup_{n \to \infty} \frac{R_\varepsilon(\mathrm{DISJ}_n)}{n} = C_{\mathrm{DISJ}}.
$$

## Expansion

By the Braverman–Rao theorem, amortized communication equals information complexity, and disjointness is an $\mathrm{OR}$ of $n$ copies of $\mathrm{AND}$. The authors show that the information complexity of $\mathrm{DISJ}_n$ with vanishing error is $n$ times the maximal zero-error information complexity of $\mathrm{AND}$ under distributions avoiding $(1,1)$, up to $o(n)$, using a direct-sum argument that embeds $\mathrm{AND}$ into one coordinate of disjointness under a distribution putting no mass on intersecting pairs elsewhere. They compute this maximum exactly by exhibiting an optimal continuous-time (clock) protocol, which is a limit of discrete protocols, and by proving a matching lower bound via local concavity conditions characterizing the information cost function of $\mathrm{AND}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Internal information complexity with zero error and its continuity in the error parameter.
- Direct sum for information complexity and the embedding of $\mathrm{AND}$ into disjointness.
- Concavity characterization of information-optimal protocols for two-bit functions.

## Depends on

- [Randomized communication complexity of disjointness](../randomized-communication-protocols/rand-complexity-disj-fn-ge.md)
- [Braverman–Rao theorem: internal information cost equals amortized communication](../query-and-communication-measures/query-communication-and-boolean-frontiers/braverman-rao-information-equals-amortized-communication.md)

## Proof depends on

- [Randomized communication complexity of disjointness](../randomized-communication-protocols/rand-complexity-disj-fn-ge.md)
- [Braverman–Rao theorem: internal information cost equals amortized communication](../query-and-communication-measures/query-communication-and-boolean-frontiers/braverman-rao-information-equals-amortized-communication.md)

## Sources

- M. Braverman, A. Garg, D. Pankratov and O. Weinstein, "From information to exact communication", Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC 2013), 151–160, [doi:10.1145/2488608.2488628](https://doi.org/10.1145/2488608.2488628) (main theorem on disjointness and the computation of $C_{\mathrm{DISJ}}$).
