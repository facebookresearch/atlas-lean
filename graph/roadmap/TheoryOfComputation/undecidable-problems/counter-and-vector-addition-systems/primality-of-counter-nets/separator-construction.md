# The separator construction for two one-counter nets

Let $\mathcal A$ and $\mathcal B$ be one-counter nets over the same alphabet $\Sigma$. Let $\mathcal P$ be the two-counter block-partition net over $\Lambda=\{a,b,c,\#\}$, and choose a separator $\diamond\notin\Sigma\cup\Lambda$.

Construct a two-counter net $\mathcal C$ over $\Sigma\cup\Lambda\cup\{\diamond\}$. Take disjoint copies of $\mathcal A$ and $\mathcal B$, replacing each counter update $e$ by $(e,0)$, and a copy of $\mathcal P$. Add a state $q_\top$ with a zero-effect loop on every letter of $\Lambda$. Add zero-effect transitions on $\diamond$ from the accepting states of the copy of $\mathcal A$ to the initial states of $\mathcal P$, and from the accepting states of the copy of $\mathcal B$ to $q_\top$.

The initial states of $\mathcal C$ are the initial states of the two input copies. Its only accepting states are those of $\mathcal P$ and $q_\top$; an accepting state of an input net is a place to read the separator, not a place to accept the whole word.

## Depends on

- [Counter nets](counter-nets.md)
- [The two-counter net for partitioning blocks](block-partition-net.md)

## Proof depends on

This is a definition.

## Sources

- S. Almagor, G. Avni, H. Sinclair-Banks and A. Yeshurun, [*Dimension-Minimality and Primality of Counter Nets*](https://doi.org/10.1007/978-3-031-57231-9_11), FoSSaCS 2024, §5, construction preceding Theorem 2 and Figure 3, pp. 242–243.
