# Polynomial values as numbers of accepting runs

Let $k\ge1$ and let $p\in\mathbb N[x_1,\ldots,x_k]$ be a nonzero polynomial. Fix a letter $a$ and a distinct padding symbol $\diamond$. For $\mathbf c=(c_1,\ldots,c_k)$ a tuple of **positive** integers, let $w_{\mathbf c}$ be the convolution of $a^{c_1},\ldots,a^{c_k}$: read the words in parallel, padding shorter words on the right up to the length of the longest. Its alphabet is $\{a,\diamond\}^k\setminus\{(\diamond,\ldots,\diamond)\}$.

From $p$ one can construct a nondeterministic finite automaton whose language is exactly the set of these convolutions and which has exactly $p(\mathbf c)$ accepting runs on $w_{\mathbf c}$ for every $\mathbf c$. A run is a sequence of consecutive transitions, one per input letter, from an initial to a final state; there are no empty-word moves.

## Proof sketch

In the authors' construction, the constant $1$ uses a deterministic recognizer. The automaton for $x_i$ chooses one of the $c_i$ occurrences of $a$ on track $i$. Disjoint union adds run counts and synchronous product multiplies them. A final product with the deterministic recognizer for valid convolutions restricts the language without changing these counts.

## Depends on

- [Convolution of words](../../../regular-languages/automata-and-expressions/rational-relations-and-transductions/regular-and-automatic-relations/regular-relations.md)
- [Encoded nondeterministic finite automata](../../../decision-procedures/encoded-finite-automata/encoded-nfa.md)

## Proof depends on

None.

## Sources

- D. Kuske, J. Liu and M. Lohrey, [*The Isomorphism Problem on Classes of Automatic Structures*](https://doi.org/10.1109/LICS.2010.10), LICS 2010, Lemma 3.9; [arXiv:1001.2086v1](https://arxiv.org/abs/1001.2086v1), Lemma 2.
- The same authors, [*The Isomorphism Problem on Classes of Automatic Structures with Transitive Relations*](https://doi.org/10.1090/S0002-9947-2013-05766-2), *Transactions of the American Mathematical Society* 365 (2013), §3, polynomial run-count lemma and proof, including the final product restricting the input language.
