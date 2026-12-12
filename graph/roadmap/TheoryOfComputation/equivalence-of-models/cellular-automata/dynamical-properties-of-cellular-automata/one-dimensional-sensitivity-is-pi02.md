# Sensitivity of one-dimensional cellular automata is in Π⁰₂

Use a computable coding of the nonempty finite state alphabet, finite neighborhood in $\mathbb Z$, and complete finite local rule table of a one-dimensional [cellular automaton](../cellular-automata-on-z-d.md). A code is valid only if these finite data are well formed; invalid codes are not in the set. The set of codes of sensitive automata is in $\Pi^0_2$.

Use the [product-topology metric and the usual sensitivity quantifiers](sensitivity-and-equicontinuity-of-cellular-automata.md). In particular, a single $\varepsilon>0$ must work for every configuration $x$ and every closeness threshold $\delta>0$, with a configuration $y$ satisfying $d(x,y)<\delta$ and an iterate $s\in\mathbb N$ satisfying $d(F^s(x),F^s(y))>\varepsilon$; $d(x,x)=0$.

In the characterization used in Proposition 11, a valid rule $F$ is sensitive exactly when

$$
\forall u\;\exists t\in\mathbb N\;\neg R_F(u,t),
$$

where $u$ ranges over centered words in its alphabet and $R_F(u,t)$ is [finite-horizon central agreement](finite-horizon-central-agreement.md). The finite syntax checks on the automaton code and the word code are decidable. This is an upper bound, as in Proposition 11.

## Depends on

- [Sensitivity and equicontinuity of cellular automata](sensitivity-and-equicontinuity-of-cellular-automata.md)
- [The arithmetical class Πₙ](../../../degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- [Blocking words characterize non-sensitivity in dimension one](one-dimensional-blocking-word-characterization.md)
- [Finite-horizon central agreement is decidable](finite-horizon-central-agreement.md)

## Sources

- M. Sablik and G. Theyssier, "Topological Dynamics of Cellular Automata: Dimension Matters", *Theory of Computing Systems* 48 (2011), 693–714, [doi:10.1007/s00224-010-9255-x](https://doi.org/10.1007/s00224-010-9255-x), §2 (metric, finite local rule and sensitivity) and Proposition 11, p. 709 (the $\Pi^0_2$ bound and its predicate); also [arXiv:0811.2731v2](https://arxiv.org/abs/0811.2731v2), §§2 and 6.
