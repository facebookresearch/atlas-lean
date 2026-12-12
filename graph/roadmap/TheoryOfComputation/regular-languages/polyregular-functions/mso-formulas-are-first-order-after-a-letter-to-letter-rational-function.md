# MSO formulas become first-order after a letter-to-letter rational function

An MSO formula selecting tuples of positions can be replaced by a first-order formula on a word that a letter-to-letter rational function computes from the original word.

**Claim (Bojańczyk, Kiefer, Lhote, after Colcombet and Kazana–Segoufin).** Let $\varphi(x_1, \dots, x_k)$ be a [monadic second-order](../../omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md) formula that selects $k$-tuples of positions in strings over an alphabet $\Sigma$. There are an alphabet $\Gamma$, a [letter-to-letter rational function](letter-to-letter-rational-function.md) $f \colon \Sigma^* \to \Gamma^*$ and a first-order formula $\psi(x_1, \dots, x_k)$ that selects $k$-tuples of positions in strings over $\Gamma$, such that

$$w \models \varphi(\bar x) \iff f(w) \models \psi(\bar x)$$

for every $w \in \Sigma^*$ and every $k$-tuple $\bar x$ of positions, where the positions of $w$ and $f(w)$ are identified.

## Depends on

- [Letter-to-letter rational function](letter-to-letter-rational-function.md)
- [Monadic second-order logic over words](../../omega-automata-and-games/logic-and-tree-automata/monadic-second-order-logic-over-words.md)

## Proof depends on

None.

## Expansion

The source states the claim as the special case of Theorem 2 of Colcombet, "A combinatorial theorem for trees" (ICALP 2007), for finite strings instead of infinite trees, with a proof by factorisation forests, and cites Theorem 3.2 of Kazana and Segoufin, "Enumeration of monadic second-order queries on trees" (ACM TOCL 14(4), 2013), for another proof. The proof needs Simon's factorisation forest theorem for arbitrary finite semigroups, not the aperiodic variant that has a [page of its own](factorisation-forest-theorem-aperiodic-variant.md), and the argument of the cited works, which these sources do not reproduce.

## Sources

- the full version [arXiv:1905.13190v1](https://arxiv.org/abs/1905.13190v1) of the same paper (from Claim 10 on its numbers are one higher than in the proceedings): the proof of Lemma 9, Claim 10 and the paragraph after it.
