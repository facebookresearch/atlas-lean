# Rabin and Streett constructions for positive Büchi complementation

The complementation proof of Baier, Größer and Bertrand passes through two kinds of probabilistic automata on infinite words. Its intermediate objects use finitely many pairs of state sets $(H_j,K_j)$. In the journal paper's convention a Rabin run satisfies some pair: it visits $H_j$ only finitely often and $K_j$ infinitely often. The dual Streett condition requires, for each pair, infinitely many visits to $H_j$ whenever $K_j$ is visited infinitely often.

## Expansion

Separate the two effective transformations in §5 of the source. For Theorem 5.3, specify the construction from a probabilistic Büchi automaton to a probabilistic Rabin automaton whose acceptance probability is zero or one on every word, and the argument that it preserves the positive language. For Theorem 5.2, specify the transformation from probabilistic Streett acceptance back to positive Büchi acceptance. The proof of Theorem 6.3 exchanges the two acceptance conditions on the same total zero-or-one automaton.

## Depends on

- [Qualitative Büchi and co-Büchi languages](qualitative-buchi-and-co-buchi-languages.md)

## Proof depends on

- [Run-wise Rabin/Streett duality](../rabin-and-streett-automata/accepts-run-iff-not-streett.md) (the pair $(E,F)$ on that page is $(K_j,H_j)$ here).

## Sources

- C. Baier, M. Größer and N. Bertrand, [“Probabilistic ω-Automata”](https://doi.org/10.1145/2108242.2108243), *J. ACM* 59(1), 2012, Theorems 5.2 and 5.3 and the three transformations in the proof of Theorem 6.3.
