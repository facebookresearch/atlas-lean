# Frontier: exact equilibria of rational bimatrix games

As of 4 December 2026, the [game-theory overview](../../README.md) lists exact bimatrix equilibrium search as an open question. The distinction between finding and verifying an equilibrium depends on how the input and output are encoded.

## The question

**Input encoding.** An explicitly listed $m \times n$ bimatrix game, with $m,n \ge 1$: the row player's matrix $A$ and the column player's matrix $B$, each entry a rational number given by a signed numerator and a positive denominator in binary. The input length $L$ is the total number of bits, including $m$ and $n$.

**Output.** A pair $(x, y)$ of probability vectors with rational entries, written the same way, that is a Nash equilibrium: every row $i$ with $x_i > 0$ maximizes $(Ay)_i$, and every column $j$ with $y_j > 0$ maximizes $(B^{\mathsf T} x)_j = \sum_i x_i B_{ij}$.

**Question.** Is there one deterministic algorithm that, on *every* input, outputs *some* exact rational Nash equilibrium in time bounded by a polynomial in $L$?

## Existence, certificates and verification

- **Existence.** Every input has a Nash equilibrium (week 7), since both action sets are nonempty.
- **A short rational equilibrium exists.** An equilibrium solves the support system of its own supports (week 11). That system's solution set is a nonempty closed polytope with rational data, so by the rational-vertex lemma of week 11 it has a rational solution whose numerators and denominators have bit length polynomial in $L$, and that solution is again an equilibrium. Its supports are contained in the original ones and may be smaller: the lemma produces *an* equilibrium, not one with prescribed supports.
- **Not every equilibrium is short.** In the game whose payoffs are all zero every rational pair is an equilibrium, so equilibria of arbitrarily large bit length exist. Statements about short witnesses concern the existence of one.
- **Exact verification.** Given $(A, B)$ and a candidate rational pair $(x, y)$, checking that $x$ and $y$ are probability vectors and that the support condition above holds takes a number of rational additions, multiplications and comparisons polynomial in $m$ and $n$, on numbers whose bit length is polynomial in $L$ plus the bit length of the candidate. So verification is polynomial in the length of the input *and the candidate together*. Combined with the previous point, a correct answer of polynomial length always exists and can be checked in polynomial time.
- **Conditional search.** Under an exact feasibility oracle, support enumeration returns a witness iff an equilibrium exists (week 11). The oracle's laws are hypotheses of that theorem; it is not an algorithm for the oracle and gives no time bound, and it examines up to $(2^m - 1)(2^n - 1)$ support pairs.

Neither short witnesses nor efficient verification settle whether there is a polynomial-time search algorithm. In particular, these two facts alone do not place the problem in PPAD. Casting a feasible rational witness to the reals preserves its equilibrium inequalities. The size bound needs a different argument: week 11 bounds the determinants of an active system at a rational vertex.

## What is known from the literature

- **Membership in PPAD** comes from the path-following argument behind the Lemke–Howson algorithm; see [two-player Nash equilibrium is in PPAD](../bimatrix-games-and-the-lemke-howson-algorithm/bimatrix-polyhedral-theory/two-player-nash-equilibrium-is-in-ppad.md) and the sources cited there.
- **PPAD-hardness** is due to Chen, Deng and Teng: their Theorem 1.1 (arXiv:0704.1678) states that the problem BIMATRIX, as encoded in their paper, is PPAD-complete.
- **Consequence.** With polynomial-time reductions in both directions, a deterministic polynomial-time algorithm for the question exists if and only if every problem in PPAD has a deterministic polynomial-time algorithm: "if" uses membership, "only if" uses hardness. Whether every problem in PPAD can be solved in polynomial time is not known, and PPAD-completeness does not settle it. The question is therefore open, and equivalent to that open question.
- **A tractable class.** When $B = -A$ (zero-sum), equilibria are pairs of optimal solutions of the two linear programs of week 10, and linear programs with rational data can be solved in time polynomial in their bit length; see [zero-sum value as a linear program](../von-neumann-s-minimax-theorem/zero-sum-value-as-a-linear-program.md) and the sources cited there.

## Related open questions

The [approximate version](../polynomial-time-approximate-nash-equilibria-in-bimatrix-games.md), the smallest constant error achievable in polynomial time for payoffs in [0, 1], is a separate research question recorded on its own page.

## Sources

- Tim Roughgarden, *CS261 Lecture #10: The Minimax Theorem and Algorithms for Linear Programming* (2016), §1.4 (the two matrix-game programs) and §2.3.1 (the worst-case polynomial-time guarantee). <https://timroughgarden.org/w16/l/l10.pdf>
- Xi Chen, Xiaotie Deng and Shang-Hua Teng, "Settling the Complexity of Computing Two-Player Nash Equilibria", arXiv:0704.1678, Theorem 1.1. <https://arxiv.org/abs/0704.1678>
- Rahul Savani and Bernhard von Stengel, "Hard-to-Solve Bimatrix Games", *Econometrica* 74 (2006), 397–429, §1 (support enumeration) and §2, Lemma 1 (the support condition used for verification).

## Library pointers

- [Exact rational Nash equilibria of bimatrix games are polynomially verifiable](../bimatrix-games-and-the-lemke-howson-algorithm/bimatrix-polyhedral-theory/exact-rational-nash-equilibria-of-bimatrix-games-are-polynomially-verifiable.md), [polynomial-time verification of (approximate) equilibria](../polynomial-time-verification-of-equilibria.md), [equilibrium search problems](../equilibrium-search-problems.md), [equilibrium search is total and polynomially verifiable](../equilibrium-search-is-total-and-polynomially-verifiable.md), [explicit encoding and size of finite games](../explicit-and-succinct-game-representations/explicit-encoding-and-size-of-finite-games.md).
- Lean names: `MathlibExt.GameTheory.SupportEnumeration.SupportSystem.ratCast`, `MathlibExt.GameTheory.SupportEnumeration.SupportSystem.exists_isBimatrixNash`, [`MathlibExt.GameTheory.ExplicitBimatrix.size`](https://github.com/facebookresearch/atlas-lean/blob/23bc3e90da93a818cc762d19c84d167b037d114f/MathlibExt/GameTheory/ExplicitGame.lean#L215).

- [`SupportSystem.ratCast`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExt/GameTheory/SupportEnumeration.lean#L90), [`SupportSystem.exists_isBimatrixNash`](https://github.com/facebookresearch/atlas-lean/blob/a27414b51430c88e326728ec5c8e036fcf04d7f8/MathlibExt/GameTheory/SupportEnumeration.lean#L119).

- [`exists_short_rat_isBimatrixNash`](https://github.com/facebookresearch/atlas-lean/blob/a47343d80e43ba649c885a185ad8dc8e76f20fed/MathlibExt/GameTheory/ShortRationalNash.lean#L126) proves that every explicitly listed rational bimatrix game has **some** exact rational Nash equilibrium whose weights and expected payoffs together have polynomial bit length. It does not give a polynomial-time algorithm for finding one.
