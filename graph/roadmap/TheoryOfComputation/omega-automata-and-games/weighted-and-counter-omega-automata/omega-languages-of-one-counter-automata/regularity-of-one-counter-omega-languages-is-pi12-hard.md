# Regularity of real-time Büchi one-counter ω-languages is Π¹₂-hard

Every $\Pi^1_2$ set of natural numbers reduces, by a computable injection, to the set of indices of real-time Büchi one-counter automata that accept ω-regular languages.

**Theorem.** For the enumeration $(\mathcal C_z)_{z \in \mathbb N}$ of the [real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md) over the alphabet $\Omega$, the set $\{z \in \mathbb N : L(\mathcal C_z) \text{ is } \omega\text{-regular}\}$ is [$\Pi^1_2$-hard](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-hard.md): every $\Pi^1_2$ subset of $\mathbb N$ is its inverse image under some total computable injection $\mathbb N \to \mathbb N$. Here an $\omega$-language over $\Omega$ is $\omega$-regular when it is accepted by a finite-state Büchi automaton.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md)
- [$\Pi^1_n$-hardness under injective reductions](../../../degrees-and-hierarchies/analytical-hierarchy/is-analytical-pi-hard.md)

## Proof depends on

- [Complement of an ω-regular language, over any alphabet](../../boolean-closure-of-b-chi-automata/compl-any.md): non-regularity of the image languages from their complements.

## Expansion

A good expansion adds and links pages for the map $H$ of Lemmas 3.6–3.8 (pp. 9–11) from Turing machines to real-time Büchi one-counter automata, for the two properties of the composite map $H \circ \varphi$ used in the second part of Theorem 3.17's proof (p. 14), which Theorem 3.19's proof (p. 15) uses as well: $L(\mathcal C_{H \circ \varphi(z)}) = \Omega^\omega$ for $z \in U_2^-$, and for $z \in U_2$ no Turing machine with the $1'$ or Büchi acceptance condition accepts the complement of $L(\mathcal C_{H \circ \varphi(z)})$; and for the theorem of Castro and Cucker that provides $\varphi$ (as cited on p. 14), with the $\Pi^1_2$-complete set $U_2^-$ of Notation 2.10 (p. 5).

## Sources

- Olivier Finkel, "Highly Undecidable Problems For Infinite Computations", *RAIRO - Theoretical Informatics and Applications* 43(2), 2009, pp. 339–364, doi:[10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001); read in arXiv:0901.0373v1 ([arXiv](https://arxiv.org/abs/0901.0373v1)), whose numbering is used: Theorem 3.17 and the second part of its proof (pp. 13–14), with Notation 2.10 (p. 5), Definitions 3.1–3.3 (pp. 7–8) and Lemmas 3.6–3.8 (pp. 9–11).
- J. Castro and F. Cucker, "Nondeterministic ω-computations and the analytical hierarchy", *Journal Math. Logik und Grundlagen d. Math.* 35 (1989), 333–342, for the map $\varphi$, as cited on p. 14 of the paper above (not read; unverified).
