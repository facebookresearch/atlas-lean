# Ehrenfeucht–Parikh–Rozenberg characterization of regular languages by pumping

A language is regular exactly when it satisfies a two-sided block pumping property: among any fixed number of cut points in a word, some block between two cut points can be removed or repeated without changing membership.

**Theorem (Ehrenfeucht, Parikh and Rozenberg, 1981).** A language $L \subseteq \Sigma^{\ast}$ over a finite alphabet satisfies the *block pumping property* if there is $k \ge 1$ such that for all words $x, y_1, \dots, y_k, z \in \Sigma^{\ast}$ with $y_1, \dots, y_k$ nonempty there are indices $0 \le i < j \le k$ such that for every $t \ge 0$,

$$
x\, y_1 \cdots y_k\, z \in L \iff x\, y_1 \cdots y_i\, (y_{i+1} \cdots y_j)^t\, y_{j+1} \cdots y_k\, z \in L.
$$

Then $L$ is regular if and only if $L$ satisfies the block pumping property.

## Expansion

If $L$ is accepted by a DFA with $k - 1$ states, the pigeonhole principle applied to the states reached after $x y_1 \cdots y_i$ for $i = 0, \dots, k$ gives indices $i < j$ with the same state, and the block can be pumped. For the converse, one shows that the block pumping property implies that $L$ has finitely many left quotients: assuming infinitely many distinct quotients, a Ramsey-type argument on long words produces a factorization into $k$ blocks for which every candidate block pumping changes membership, contradicting the property; finitely many quotients gives regularity by the Myhill–Nerode theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- DFAs and the pigeonhole principle for pumping
- Ramsey's theorem for colourings of pairs of cut points
- The Myhill–Nerode theorem in terms of left quotients

## Depends on

- [Pumping lengths of a language](../the-pumping-lemma-for-regular-languages/is-pumping-length.md)
- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md)

## Proof depends on

- [Pumping lengths of a language](../the-pumping-lemma-for-regular-languages/is-pumping-length.md)
- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md)

## Sources

- A. Ehrenfeucht, R. Parikh and G. Rozenberg, "Pumping lemmas for regular sets", *SIAM Journal on Computing* 10 (1981), 536–541, [https://doi.org/10.1137/0210039](https://doi.org/10.1137/0210039) (main theorem).
