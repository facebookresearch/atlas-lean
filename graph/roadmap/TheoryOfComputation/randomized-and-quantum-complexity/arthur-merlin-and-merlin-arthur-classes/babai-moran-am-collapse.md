# Babai–Moran collapse theorem for constant-round Arthur–Merlin protocols

Any constant-round public-coin interactive proof (Arthur–Merlin game) collapses to a two-message protocol in which Arthur sends a single random string and Merlin replies once.

**Theorem (Babai, 1985; Babai and Moran, 1988).** Let $\mathsf{AM}[k]$ denote the class of decision problems admitting a $k$-message Arthur–Merlin protocol (public coins, polynomial-time verifier, completeness at least $2/3$, soundness at most $1/3$, starting with Arthur). Then for every fixed integer $k \ge 2$,

$$
\mathsf{AM}[k] = \mathsf{AM}[2] = \mathsf{AM}.
$$

Equivalently, any constant number of alternating public-coin and prover rounds can be compressed into one Arthur message followed by one Merlin message.

## Depends on

- [The class $\mathsf{AM}$ (Arthur–Merlin)](../../complexity-classes/time-and-space-complexity-classes/am.md)
- [The class MA (Merlin–Arthur)](../../complexity-classes/time-and-space-complexity-classes/ma.md)

## Proof depends on

- [MA is contained in AM](ma-subset-am.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Define $k$-round Arthur–Merlin protocols $\mathsf{AM}[k]$ and $\mathsf{MA}[k]$. Prove the two key ingredients: (1) error amplification for $\mathsf{AM}[k]$ by parallel repetition and majority vote to exponentially small error $2^{-p(n)}$; and (2) the round-swapping lemma $\mathsf{MA}[k] \subseteq \mathsf{AM}[k]$ (switching one Merlin-then-Arthur pair into Arthur-then-Merlin via amplification and a union bound over Merlin's first message), which merges adjacent Merlin moves and reduces $\mathsf{AM}[k+1] \subseteq \mathsf{AM}[k]$ inductively down to $k = 2$.

## Sources

- L. Babai, "Trading group theory for randomness", *Proceedings of the 17th Annual ACM Symposium on Theory of Computing (STOC 1985)*, 421–429.
- L. Babai and S. Moran, "Arthur–Merlin games: a randomized proof system, and a hierarchy of complexity classes", *Journal of Computer and System Sciences* 36(2) (1988), 254–276.
