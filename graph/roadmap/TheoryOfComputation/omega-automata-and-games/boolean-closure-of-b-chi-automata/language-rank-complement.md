# The rank-based complement accepts exactly the rejected words

Let `a` be a
nondeterministic Büchi automaton whose states form a finite type with `n` elements, and let
`2 * n ≤ N`. Then `rankComplement a N` accepts exactly the infinite words that `a` does not
accept: `language (rankComplement a N) = (language a)ᶜ`.

## Sources

- O. Kupferman and M. Y. Vardi, "Weak alternating automata are not that weak", *ACM Transactions on Computational Logic* 2 (2001), 408-429, Section 5.2: Lemma 5.2 (a word is rejected exactly when the run DAG has an odd ranking with ranks in `{0, …, 2n}`) and the complementing automaton built on it, with the rank bound of Lemma 3.2 and Corollary 3.3.
