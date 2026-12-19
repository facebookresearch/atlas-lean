# Undecidability for word pairs with a unary second alphabet

Let $F$ be free on two generators and let $G$ be free on one generator $\rho$. Given finite move sets in $F\times G$ and $w\in F$, no algorithm decides whether Attacker can force $(\varepsilon,\varepsilon)$ from $(w,\varepsilon)$. Defender moves first and appends a word only in the first component; Attacker replies by appending a word in each. This is the problem with a supplied initial word $w$, not a restriction to starting at the identity.

## Proof idea

The reduction sends an integer weight $z$ to the group word $\rho^z$. Multiplication in this coordinate adds exponents, and the word is empty after reduction exactly when the total weight is zero. The weighted word game used in the reduction has weight zero on all Defender moves.

## Depends on

- [The word game on pairs of free-group words](word-game-on-pairs.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The binary weighted word game is undecidable](binary-weighted-word-game-undecidability.md)

## Sources

- V. Halava, T. Harju, R. Niskanen and I. Potapov, [“Weighted automata on infinite words in the context of Attacker–Defender games”](https://doi.org/10.1016/j.ic.2017.05.001), *Information and Computation* 255 (2017), 27–44, [journal manuscript](https://livrepository.liverpool.ac.uk/3007966/3/HHNP15IandC_elements.pdf), §4.2, the reduction immediately before Theorem 9; [arXiv:1411.4796v3](https://arxiv.org/abs/1411.4796v3), Theorem 7 and Appendix B.
