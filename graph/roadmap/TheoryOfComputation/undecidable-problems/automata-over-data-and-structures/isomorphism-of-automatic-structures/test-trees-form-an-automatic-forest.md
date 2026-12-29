# The test trees form an automatic forest

All test trees of one level, together with the comparison trees, form a single automatic forest, computable from the two polynomials, in which the root of each tree is a simple word naming it.

**Theorem.** Let $n \ge 2$, let $\ell > 2n - 3$ be an integer, let $p_1, p_2 \in \mathbb N[x_1, \dots, x_\ell]$ be nonzero, let $T^i_{\bar c}$ and $U^i_\kappa$ be the [test trees](test-trees-for-automatic-tree-isomorphism.md) built from $n$, $\ell$, $p_1$ and $p_2$, and write $\mathbb N_+ = \{1, 2, 3, \dots\}$ and $d_i = 2n - 2i + 1$. For $2 \le i \le n$ let $F^i$ be the forest made of one copy of each tree $T^i_{\bar c}$, $\bar c \in \mathbb N_+^{d_i}$, and one copy of each tree $U^i_\kappa$, $\kappa \in \mathbb N_+ \cup \{\omega\}$. Fix two letters $a$ and $b$. There is an algorithm that, given $n$, $\ell$, $p_1$, $p_2$ and $i$ with $2 \le i \le n$, computes an [automatic presentation](automatic-structure.md) of a forest $\mathcal F^i$, given by its order relation, for which there is an isomorphism $f^i \colon F^i \to \mathcal F^i$ that maps the root of $T^i_{\bar c}$ to the convolution $a^{c_1} \otimes \cdots \otimes a^{c_{d_i}}$ for every $\bar c = (c_1, \dots, c_{d_i}) \in \mathbb N_+^{d_i}$, the root of $U^i_\omega$ to the empty word, and the root of $U^i_m$ to the word $b^m$ for every $m \in \mathbb N_+$.

## Depends on

- [Test trees for the isomorphism of automatic trees](test-trees-for-automatic-tree-isomorphism.md)
- [Automatic structure](automatic-structure.md)

## Proof depends on

- [A polynomial as the number of accepting runs of an automaton](accepting-runs-counting-a-polynomial.md)
- [Unfoldings of automatic dags of bounded height are automatic](unfolding-of-automatic-dags.md)
- [Relations definable with infinity and modular quantifiers in automatic structures are computably FA recognizable](definable-relations-in-automatic-structures.md)

## Sources

- D. Kuske, J. Liu and M. Lohrey, "The Isomorphism Problem on Classes of Automatic Structures", in *Proceedings of the 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010)*, IEEE Computer Society, 2010, pp. 160–169, doi:[10.1109/LICS.2010.10](https://doi.org/10.1109/LICS.2010.10); read as arXiv:1001.2086v1, whose numbering is used here: Section 4.2, pp. 11–15 (the forest $F^i$, Proposition 16 and its reduction to an automatic dag whose unfolding is $F^i$ by an isomorphism that is the identity on roots; Lemma 17 with its proof; the automatic dag $D^2$ of Section 4.2.1 with Figure 3; and the automatic dags $D'$ and $D^{i+1}$ of Section 4.2.2 with Figures 4 to 6), and Section 3, pp. 4–5 (the automata $\mathcal A[p]$ of Lemma 2 and $\mathrm{Run}_{\mathcal A}$, used in Lemma 17).
