# Regularity of one-counter ω-languages

Can a finite automaton recognize the same infinite words as a given real-time Büchi one-counter automaton? Finkel’s regularity theorem classifies the set of indices for which the answer is yes. Its upper bound uses a finite-state witness; its lower bound separates two cases that are useful even for questions other than regularity.

- [A finite-state witness for regularity](finite-state-witness.md)
- [Turing machine acceptance of type $1'$](one-prime-acceptance.md)
- [The Castro–Cucker alternative for Turing machines](turing-machine-alternative.md)
- [Coding Turing machine languages by counter automata](padded-counter-simulations.md)
- [The universal-language or nonrecognizable-complement alternative for one counter](one-counter-alternative.md)
- [Regularity for real-time Büchi one-counter automata](one-counter-regularity.md)
- [Regularity for Büchi pushdown automata](pushdown-regularity.md)

For the upper bound, Finkel uses the decidable set of indices of automata **none of whose transitions** changes the counter. The existential quantifier over such an index is a number quantifier; the remaining test is [equality of the two ω-languages](../inclusion-of-one-counter-omega-languages.md).

For the lower bound, Finkel takes the injective computable map $\varphi$ of Castro and Cucker and applies a second injective computable map $H$ to its output. The construction of $H$ passes from Turing machines to Büchi two-counter automata, to real-time eight-counter automata on padded words, and finally to real-time one-counter automata. For an index outside the fixed $\Sigma^1_2$-complete set $U_2$, the output of $H\circ\varphi$ accepts every word over $\Omega=\{a,b,E,A,B,F,0\}$. For an index inside $U_2$, not even a Turing machine accepts the complement of its language. Since ω-regular languages are closed under complementation, these are respectively a yes-instance and a no-instance of regularity. The resulting reduction is from the **complement** of $U_2$.

## Sources

- Olivier Finkel, [“Highly Undecidable Problems for Infinite Computations”](https://www.numdam.org/item/ITA_2009__43_2_339_0.pdf), *RAIRO – Theoretical Informatics and Applications* **43** (2009), 339–364, [doi:10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001). Notation 2.10; Definitions 3.1–3.5; Lemmas 3.6–3.8; Theorem 3.17 and its proof; Corollary 3.18. The [author’s version](https://arxiv.org/abs/0901.0373v1) uses the same numbering.
