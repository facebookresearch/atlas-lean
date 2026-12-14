# Strict emptiness of simple probabilistic automata is undecidable

No algorithm decides whether a probabilistic automaton all of whose transition probabilities lie in $\{0, \tfrac12, 1\}$ accepts some word with probability greater than $\tfrac12$; the same holds for acceptance with probability at least $\tfrac12$.

Call a [probabilistic automaton](../probabilistic-automata-and-cut-point-languages.md) $\mathcal{A}$ *simple* if every entry of each of its transition matrices lies in $\{0, \tfrac12, 1\}$.

**Theorem (Paz; Gimbert and Oualhadj).** For simple probabilistic automata $\mathcal{A}$ with acceptance probabilities $P_{\mathcal{A}}(w)$, it is undecidable whether there is a word $w$ with $P_{\mathcal{A}}(w) > \tfrac12$ (the *strict emptiness problem* with cut-point $\tfrac12$), and it is undecidable whether there is a word $w$ with $P_{\mathcal{A}}(w) \ge \tfrac12$ (the *emptiness problem* with cut-point $\tfrac12$).

## Depends on

- [Probabilistic automata and cut-point languages](../probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Expansion

The source's proof of the theorem has three parts. Bertoni's theorem, proved by reducing the Post correspondence problem and encoding the equality of two words in the decimals of transition probabilities, says that the *equality problem* for simple probabilistic automata, whether some word $w$ has $P_{\mathcal{A}}(w) = \tfrac12$, is undecidable (Proposition 1 of the source). From a simple automaton $\mathcal{A}$ the source computes automata $\mathcal{B}$ and $\mathcal{C}$ whose transition probabilities are multiples of $\tfrac14$ such that some nonempty word $w$ has $P_{\mathcal{A}}(w) = \tfrac12$ if and only if some nonempty word has $P_{\mathcal{B}}(w) \ge \tfrac14$, if and only if some nonempty word has $P_{\mathcal{C}}(w) > \tfrac18$ (Proposition 2). Its proof of the theorem then says that the emptiness and strict emptiness problems are undecidable for cut-point $\tfrac12$ and automata whose transition probabilities are multiples of $\tfrac18$, and that the transformation of such automata into simple automata is easy; it gives neither the passage from the cut-points $\tfrac14$ and $\tfrac18$ to the cut-point $\tfrac12$ nor that transformation. A good expansion adds and links a page for each of Propositions 1 and 2, and for the last step, which needs a source that gives it.

## Sources

- H. Gimbert and Y. Oualhadj, "Probabilistic automata on finite words: decidable and undecidable problems", in *Automata, Languages and Programming, 37th International Colloquium (ICALP 2010)*, Part II, pp. 527–538, Springer, 2010; read in the version hal-00456538v3: Definition 1 (acceptance probabilities), Section 2 (the emptiness and strict emptiness problems, with Paz's undecidability result), Section 2.1 (Definition 2 of simple automata, Problem 2, Propositions 1 and 2 and Theorem 1) and the proof of Theorem 1 in the appendix.
