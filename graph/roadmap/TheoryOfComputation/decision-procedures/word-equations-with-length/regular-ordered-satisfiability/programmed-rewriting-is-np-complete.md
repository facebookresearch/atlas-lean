# Programmed rewriting is NP-complete

Given two explicit words and a list of explicit rules, deciding whether one application of each rule, in order, takes the first word to the second is NP-complete. The hardness construction uses only three letters.

The decision problem is [rewriting with programmed rules (REP)](programmed-rewriting-reachability.md). We count all the word symbols and delimiters of the input, so even a pair of empty words in a rule takes space in the encoding.

## Depends on

- [Reachability with programmed rewriting rules](programmed-rewriting-reachability.md)
- [NP-complete decision problems](../../../complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3-PARTITION with unary input is NP-complete](../../../np-completeness/number-and-packing-problems/partition-subset-sum-and-knapsack-problems/3-partition-problem/unary-three-partition-is-np-complete.md)
- [NP-hardness transfers along reductions](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Proof outline

For membership in NP, record the start position of each selected occurrence. Every intermediate word has length at most $|u_{\mathrm{start}}|+\sum_i |w'_i|$. Check each occurrence at the given position, perform that replacement, and compare the final word with $u_{\mathrm{end}}$. The position list and the verification time are polynomial in the encoded input length.

For hardness, let $k_1,\ldots,k_{3m}$ be the unary numbers of a 3-PARTITION instance with sum $ms$. Over $\{a,b,c\}$, take $u_{\mathrm{start}}=b^m$, $u_{\mathrm{end}}=(a^sbc^3)^m$, and the $3m$ rules $b\to a^{k_i}bc$ in input order. The $j$-th occurrence of $b$ persists throughout. It records the group assigned to it: each chosen rule adds $k_i$ copies of $a$ to that group's block before its $b$ and increments its count of $c$ after the $b$. Reaching the target therefore means each group has exactly three indices and sum $s$; a partition into such groups conversely specifies which occurrence of $b$ to replace at every step. Repeated input values remain separate indices. The total output length is polynomial because $ms=\sum_i k_i$ is bounded by the unary input length, and the rule separators and repeated $b,c$ symbols contribute only $O(m)$ further symbols. Ordinary NP-completeness for binary 3-PARTITION alone does not give this bound. Malformed source inputs can be sent to a fixed negative REP instance, such as rewriting $a$ to $b$ with no rules.

## Sources

- Joel D. Day, Florin Manea and Dirk Nowotka, “The Hardness of Solving Simple Word Equations,” MFCS 2017, LIPIcs 83, Article 18, <https://doi.org/10.4230/LIPIcs.MFCS.2017.18>, Problem 3, Example 6 and Lemma 7, pp. 18:5–18:6. The omitted details of the published reduction are in the authors' appendix, [arXiv:1702.07922v2](https://arxiv.org/abs/1702.07922v2), proof of Lemma 4.
