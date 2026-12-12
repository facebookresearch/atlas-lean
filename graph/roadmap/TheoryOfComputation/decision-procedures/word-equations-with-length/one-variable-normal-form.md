# Normal form of a one-variable word equation

A one-variable word equation with more than one solution has the same number of occurrences of the variable on each side, so it can be written

$$(u_0 X u_1 \cdots X u_n,\ v_0 X v_1 \cdots X v_n)$$

with constant words $u_i, v_i \in \Gamma^*$ and $n \ge 1$. Fix a weighting of the alphabet and call a word zero-sum when its letters sum to zero ([zero-sum words](zero-sum-words.md)). Such an equation is in *normal form* when

- **(N1)** the empty word is a solution and so is at least one other zero-sum word;
- **(N2)** $|u_0 \cdots u_i| < |v_0 \cdots v_i|$ for all $i < n$;
- **(N3)** $|u_0 \cdots u_i| \le |v_0 \cdots v_{i-1}|$ for all $i \le n$.

Two statements about this form are used.

1. *(Reduction.)* Every nontrivial one-variable equation that has the empty solution and at least one further solution is equivalent, after a suitable renaming of the alphabet, to an equation in normal form that is no longer than it.
2. *(Zero-sum solutions.)* Every solution of an equation in normal form is zero-sum.

## Depends on

- [Zero-sum words and the free monoid they form](zero-sum-words.md)
- [A finite solution set shifts to one containing the empty word](one-variable-shift-to-empty-solution.md)
- [Solution of a word equation](../string-constraints-and-word-equations/ordinary-word-equations/satisfies.md)

## Proof depends on

None.

## Remarks

The source proves the reduction as its Lemma 15 and notes that the proof is omitted from the conference version; the published LIPIcs article and the preprint are the versions read here.

## Sources

- Dirk Nowotka and Aleksi Saarela, "An Optimal Bound on the Solution Sets of One-Variable Word Equations and its Consequences", 45th International Colloquium on Automata, Languages, and Programming (ICALP 2018), LIPIcs 107, Article 136, pp. 136:1–136:13, 2018, <https://doi.org/10.4230/LIPIcs.ICALP.2018.136>, Section 4 (the normal form (N1)–(N3) and Lemma 15) and Section 5 (Lemma 16, solutions of a normal-form equation are zero-sum); preprint arXiv:1805.09535v1.
