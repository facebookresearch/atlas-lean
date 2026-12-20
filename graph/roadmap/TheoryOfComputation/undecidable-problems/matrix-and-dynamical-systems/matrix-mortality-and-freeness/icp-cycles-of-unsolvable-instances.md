# No cycle of the encoding of an unsolvable instance is the identity

Let $W$ be the [Bell–Potapov encoding](identity-correspondence-encoding.md) of a restricted instance $P$ that has no solution, and let $Q$ be a cycle of $W$ with decomposition by parts $Q = X_1 X_2 X_3 X_4 X_5$, where $X_5$ may be empty. Then

1. deleting the initial and final border letters of the two words of a nonempty part $X_r$ leaves a pair other than $(\varepsilon, \varepsilon)$;
2. $\zeta(Q) \ge 4$;
3. $Q \ne (\varepsilon, \varepsilon)$: no single cycle is a solution of $W$

(Lemma 9 of the source).

## Depends on

- [Bell–Potapov encoding of a restricted Post correspondence instance](identity-correspondence-encoding.md)

## Proof depends on

- [Second words of a part reduced to its borders are palindromic](icp-part-second-words-are-palindromic.md)

## Proof sketch

Within a cycle the border letters between consecutive factors cancel. Between its border letters, the first word of a part over $\Gamma_p$ is $v_{p1}^{-1} u_{p1} u_{p j_1} \cdots u_{p j_h} u_{pn} v_{pn}^{-1} v_{p k_l}^{-1} \cdots v_{p k_1}^{-1}$ for some indices. If $h = l$ and $j_s = k_s$ for every $s$, this word is $\varepsilon$ only for a solution of $P$; otherwise the indices are out of order and, by the [Second words of a part reduced to its borders are palindromic](icp-part-second-words-are-palindromic.md), the second word is not $\varepsilon$. So each of the four parts with different alphabets keeps a nonidentity word, which gives $\zeta(Q) \ge 4$ and $Q \ne (\varepsilon, \varepsilon)$.

## Sources

- P. C. Bell and I. Potapov, "On the undecidability of the identity correspondence problem and its applications for word and matrix semigroups", *International Journal of Foundations of Computer Science* 21(6):963–978, 2010, doi:10.1142/S0129054110007660; read in arXiv:0902.1975v3, <https://arxiv.org/abs/0902.1975v3>: Section 2, Lemma 9 with its proof.
