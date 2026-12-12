# Finite-state transducers and rational relations

Let $\Sigma$ and $\Gamma$ be finite alphabets. A *finite-state transducer* is a finite automaton given by finitely many states, an initial state, final states and finitely many transitions, each labelled by a pair $(w, y) \in \Sigma^* \times \Gamma^*$. It *recognizes* the relation $R \subseteq \Sigma^* \times \Gamma^*$ of all pairs $(w_1 \cdots w_m, y_1 \cdots y_m)$ such that $(w_1, y_1), \dots, (w_m, y_m)$ are the labels of the transitions of an accepting run ($m \ge 0$). A relation $R \subseteq \Sigma^* \times \Gamma^*$ is *rational* if some finite-state transducer recognizes it. For a language $L \subseteq \Sigma^*$ and a relation $R \subseteq \Sigma^* \times \Gamma^*$ put $RL = \{v \in \Gamma^* \mid \exists (u, v) \in R : u \in L\}$, the image of $L$ under the transduction $R$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. A *counting transducer* is defined in the same way, except that the transition labels are pairs $(w, \mathbf v) \in \Sigma^* \times \mathbb Z^n$ and the vectors along an accepting run are added instead of the output words being concatenated.

## Sources

- Laura Ciobanu and Georg Zetzsche, "Slice closures of indexed languages and word equations with counting constraints", 39th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2024), 2024, <https://doi.org/10.1145/3661814.3662134>; read as the authors' preprint arXiv:2405.07911v1, Section 4 ("Transductions" and the earlier definition of counting transducers). The standard reference given there for transductions is Jean Berstel, *Transductions and Context-Free Languages*, Teubner, 1979, <https://doi.org/10.1007/978-3-663-09367-1_2>; it was not read.
