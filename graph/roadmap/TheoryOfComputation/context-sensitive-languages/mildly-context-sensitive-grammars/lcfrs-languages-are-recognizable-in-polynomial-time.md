# Languages of linear context-free rewriting systems are recognizable in polynomial time

For each fixed linear context-free rewriting system, an alternating Turing machine recognizes its language in logarithmic space, so membership is decidable in polynomial time.

**Theorem (Vijay-Shanker, Weir and Joshi).** Let $G$ be a [linear context-free rewriting system](linear-context-free-rewriting-system.md) over $\Sigma$ with language $L(G)$. Membership $w \in L(G)$ is decidable in time polynomial in $|w|$ for fixed $G$. More precisely, an alternating Turing machine accepts $L(G)$ in space $O(\log |w|)$, and every language accepted by an alternating Turing machine in logarithmic space is accepted by a deterministic Turing machine in polynomial time.

For recognition, the machine represents each tuple component by a pair of input positions. These are $O(\log |w|)$ bits each, and the components are contiguous and non-overlapping. The machine guesses existentially a rule and a split of the components among the arguments, and checks the arguments universally.

## Depends on

- [Linear context-free rewriting system](linear-context-free-rewriting-system.md)

## Expansion

Justify the alternating logarithmic-space recognition procedure, and add pages for alternating Turing machines and for the deterministic polynomial-time simulation of alternating logarithmic-space machines (Chandra, Kozen and Stockmeyer), neither of which is on the graph.

## Sources

- K. Vijay-Shanker, D. J. Weir and A. K. Joshi, "Characterizing structural descriptions produced by various grammatical formalisms", in *Proceedings of the 25th Annual Meeting of the Association for Computational Linguistics (ACL 1987)*, 1987, 104–111, [doi:10.3115/981175.981190](https://doi.org/10.3115/981175.981190), [ACL Anthology P87-1015](https://aclanthology.org/P87-1015/): Section 4.3 and 4.3.1–4.3.2 (logspace alternating Turing machine recognizer under the bounded-substring assumption of Section 4.3, and the inclusion, credited there to Chandra, Kozen and Stockmeyer, that a language accepted by an alternating Turing machine in logarithmic space is accepted by a deterministic Turing machine in polynomial time).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of January 2007, <https://theory.cs.princeton.edu/complexity/book.pdf>: Section 5.3 (alternating Turing machines), after Theorem 5.12 ("One can similarly consider alternating logspace machines; the set of languages accepted by them is exactly P.").
