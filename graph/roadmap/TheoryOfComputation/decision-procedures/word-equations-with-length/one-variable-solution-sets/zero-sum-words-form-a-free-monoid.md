# Zero-sum words form a free monoid

The set of zero-sum words over $\Gamma$ is a free monoid, that is, a submonoid of $\Gamma^*$ with a basis.

Its basis is the set of nonempty zero-sum words that are not a product of two nonempty zero-sum words, and that set is a code; the source uses it as one.

## Depends on

- [Sums of words and zero-sum words](sums-of-words-and-zero-sum-words.md)
- [Is Free Submonoid](../../word-equation-algorithms/is-free-submonoid.md)
- [Is Submonoid Basis](../../word-equation-algorithms/is-submonoid-basis.md)
- [Codes of words](codes-of-words.md)

## Proof depends on

- [Stable submonoids of a free monoid are free](../../word-equation-algorithms/systems-of-equations/free-submonoids-and-stability.md)

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Lemma 12, which cites Saarela (STACS 2017), Lemma 4; and Section 6 (the minimal zero-sum words as a code).
- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", *SIAM Journal on Computing* 51(1):1–18, 2022, <https://doi.org/10.1137/20M1310448>, Section 6, which states that the minimal zero-sum words form a code, citing Saarela (STACS 2017), Lemma 4; the extended version has no separate counterpart of Lemma 12. This is the extended version of the conference paper above, and it carries the proofs.
- Aleksi Saarela, "Word equations where a power equals a product of powers", 34th Symposium on Theoretical Aspects of Computer Science (STACS 2017), LIPIcs 66, Article 55, pp. 55:1–55:9, 2017, <https://doi.org/10.4230/LIPIcs.STACS.2017.55>, Lemma 4.
