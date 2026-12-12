# Strict emptiness of simple probabilistic automata is undecidable

No algorithm decides whether a probabilistic automaton all of whose transition probabilities lie in $\{0, \tfrac12, 1\}$ accepts some word with probability greater than $\tfrac12$; the same holds for acceptance with probability at least $\tfrac12$.

Call a [probabilistic automaton](../probabilistic-automata-and-cut-point-languages.md) $\mathcal{A}$ *simple* if every entry of each of its transition matrices lies in $\{0, \tfrac12, 1\}$.

**Theorem (Paz; Gimbert and Oualhadj).** For simple probabilistic automata $\mathcal{A}$ with acceptance probabilities $P_{\mathcal{A}}(w)$, it is undecidable whether there is a word $w$ with $P_{\mathcal{A}}(w) > \tfrac12$ (the *strict emptiness problem* with cut-point $\tfrac12$), and it is undecidable whether there is a word $w$ with $P_{\mathcal{A}}(w) \ge \tfrac12$ (the *emptiness problem* with cut-point $\tfrac12$).

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Expansion

The source reaches the theorem from Bertoni's theorem that the *equality problem* for simple probabilistic automata, whether some word $w$ has $P_{\mathcal{A}}(w) = \tfrac12$, is undecidable, whose proof reduces the Post correspondence problem to it by encoding the equality of two words in the decimals of transition probabilities (Proposition 1 of the source, credited to Bertoni), and from a reduction of the equality problem to the emptiness and the strict emptiness problems (Proposition 2). A good expansion adds and links a page for each of these two steps.

## Sources

- H. Gimbert and Y. Oualhadj, "Probabilistic automata on finite words: decidable and undecidable problems", in *Automata, Languages and Programming, 37th International Colloquium (ICALP 2010)*, Part II, pp. 527–538, Springer, 2010; read in the version hal-00456538v2: Definition 1 (acceptance probabilities), Section 2 (the emptiness and strict emptiness problems, with Paz's undecidability result) and Definition 2 (simple automata), Section 2.1 (Problem 2, Propositions 1 and 2) and Theorem 1.
