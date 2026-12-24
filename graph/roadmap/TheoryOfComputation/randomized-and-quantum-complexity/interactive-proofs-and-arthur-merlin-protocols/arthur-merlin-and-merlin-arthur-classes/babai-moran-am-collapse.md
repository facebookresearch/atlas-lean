# Babai–Moran collapse theorem for constant-round Arthur–Merlin protocols

Any constant-round public-coin interactive proof (Arthur–Merlin game) collapses to a two-message protocol in which Arthur sends a single random string and Merlin replies once.

**Theorem (Babai, 1985; Babai and Moran, 1988).** Let $\mathsf{AM}[k]$ denote the class of decision problems admitting a $k$-message Arthur–Merlin protocol (public coins, polynomial-time verifier, completeness at least $2/3$, soundness at most $1/3$, starting with Arthur). Then for every fixed integer $k \ge 2$,

$$
\mathsf{AM}[k] = \mathsf{AM}[2] = \mathsf{AM}.
$$

Equivalently, any constant number of alternating public-coin and prover rounds can be compressed into one Arthur message followed by one Merlin message. This proof requires $k$ to be constant: each round-swap step blows up message length polynomially, so iterating it a superconstant number of times does not stay polynomial (whereas with polynomially many public-coin rounds the class equals $\mathsf{IP}$ by Goldwasser–Sipser, which equals $\mathsf{PSPACE}$ by [Shamir's theorem](../ip-eq-pspace.md)).

## Depends on

- [The class $\mathsf{AM}$ (Arthur–Merlin)](../../../complexity-classes/time-and-space-complexity-classes/am.md)
- [Public-coin interactive-proof game](../goldwasser-sipser-theorem/pub-ipgame.md)

## Proof depends on

- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Informally uses

- [MA is contained in AM](ma-subset-am.md)
- [Goldwasser-Sipser: private coins add no power to interactive proofs](../goldwasser-sipser-theorem/goldwasser-sipser.md)
- [IP = PSPACE (Shamir)](../ip-eq-pspace.md)

## Expansion

Add planned prerequisite pages for $k$-message Arthur–Merlin protocols $\mathsf{AM}[k]$ (built on [public-coin interactive proof games](../goldwasser-sipser-theorem/pub-ipgame.md)), parallel-repetition error amplification for $\mathsf{AM}[k]$ (reducing error to $2^{-p(n)}$ via [multiplicative Chernoff bounds](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)), and the in-protocol round-swapping lemma (swapping an internal Merlin–Arthur round pair into Arthur–Merlin with polynomial message blowup via amplification and a union bound over Merlin's message). Merging the resulting adjacent Arthur messages and adjacent Merlin messages reduces $\mathsf{AM}[k+1] \subseteq \mathsf{AM}[k]$ inductively down to $k = 2$.

## Sources

- L. Babai, "Trading group theory for randomness", *Proceedings of the 17th Annual ACM Symposium on Theory of Computing (STOC 1985)*, 421–429.
- L. Babai and S. Moran, "Arthur–Merlin games: a randomized proof system, and a hierarchy of complexity classes", *Journal of Computer and System Sciences* 36(2) (1988), 254–276, Section 1.9 (Theorem 3) and Section 3 (including Lemma 11).
