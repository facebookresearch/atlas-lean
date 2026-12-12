# Zero-sum words and the free monoid they form

Interpret the letters of a finite alphabet $\Gamma$ as real numbers through a weighting $\sigma : \Gamma \to \mathbb{R}$, extended additively to words by $\sigma(a_1 \cdots a_m) = \sigma(a_1) + \cdots + \sigma(a_m)$, with $\sigma(\varepsilon) = 0$. A word $w \in \Gamma^*$ is *zero-sum* for $\sigma$ when $\sigma(w) = 0$.

Two facts about this notion are used to analyse one-variable word equations.

1. *(Renaming.)* Any word can be made zero-sum by a suitable choice of weighting: for every $w \in \Gamma^*$ there is a $\sigma$ with $\sigma(w) = 0$. More is true in the use made of it — a finite family of words can be made zero-sum simultaneously when the corresponding linear system admits a solution.
2. *(Freeness.)* For a fixed weighting, the zero-sum words form a free monoid: they are closed under concatenation and contain $\varepsilon$, and the submonoid they form is free, so each zero-sum word factors uniquely into the zero-sum words that are minimal for the prefix order among the nonempty ones.

## Depends on

- [Quadratic, regular and regular-ordered word equations](restricted-classes-of-word-equations.md)

## Proof depends on

None.

## Remarks

The weighting is a bookkeeping device, not a constraint on the equation: it is chosen after the equation is given, so that the words occurring in a prospective normal form become zero-sum, and the freeness of the zero-sum submonoid then licenses the code compression used to shorten a minimal counterexample.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Section 3, Lemma 11 (a word made zero-sum by renaming) and Lemma 12 (zero-sum words form a free monoid); preprint arXiv:1805.09535v1.
