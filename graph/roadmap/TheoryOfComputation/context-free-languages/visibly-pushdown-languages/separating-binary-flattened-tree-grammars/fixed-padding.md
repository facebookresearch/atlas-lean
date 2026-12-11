# Fixed bracket padding preserves and reflects regular separability

Let $G_1,G_2$ be the two context-free grammars of the separation problem over a common finite alphabet $\Sigma$, with disjoint languages containing no word of length less than two. Extend $\Sigma$ by two fresh brackets. Fix three words $e_L,e,e_R$ made only of those brackets (each may be empty). For a word $w=t_1\cdots t_n$ in either language, put $e_L$ before the first letter, $e$ between consecutive letters, and $e_R$ after the last letter:

$$
T(w)=e_Lt_1et_2e\cdots et_ne_R.
$$

Then $L(G_1)$ and $L(G_2)$ are regularly separable over $\Sigma$ if and only if their images $T(L(G_1))$ and $T(L(G_2))$ are regularly separable over the extended alphabet.

## Proof idea

In the forward direction a separating automaton ignores the additional symbols. In the reverse direction, simulate the automaton for the padded separator: on the first letter $t$ simulate $e_Lt$, on every later letter $t$ simulate $et$, and test acceptance after simulating $e_R$. The source uses an initial state with no incoming transitions to distinguish the first letter.

## Depends on

- [Context-free grammars and their generated languages](../../grammars-and-pushdown-automata/context-free-languages.md)
- [Regular separation of two word languages](regular-separation.md)

## Proof depends on

- [Regular languages are closed under inverse word morphisms](../../../regular-languages/syntactic-monoids/inverse-homomorphic-images-of-regular-languages/word-morphism-preimage-2.md)

## Sources

- E. Kopczyński, “Invisible Pushdown Languages”, *LICS 2016*, pp. 867–872, [doi:10.1145/2933575.2933579](https://doi.org/10.1145/2933575.2933579); [arXiv:1511.00289v1](https://arxiv.org/abs/1511.00289v1), §3, definition of padding after Lemma 3.3, Lemma 3.4 and its proof.
