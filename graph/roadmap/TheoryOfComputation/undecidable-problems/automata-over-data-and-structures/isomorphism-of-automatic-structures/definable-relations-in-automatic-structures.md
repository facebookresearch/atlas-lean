# Relations definable with infinity and modular quantifiers in automatic structures are computably FA recognizable

In an automatic structure, every relation defined by a first-order formula, even one that also counts to infinity or counts modulo a number, is recognized by a finite automaton that can be computed from the formula.

**Theorem.** Let $\mathrm{FO} + \exists^\infty + \exists^{(r,m)}$ be first-order logic extended by the quantifier $\exists^\infty x$, which says that there are infinitely many $x$, and, for all natural numbers $r$ and $m$, the quantifier $\exists^{(r,m)} x$, which says that there are only finitely many $x$ and that their number is congruent to $r$ modulo $m$ (congruence modulo $0$ being equality). There is an algorithm that, given an [automatic presentation](automatic-structure.md) $P$, a formula $\varphi(x_1, \dots, x_n)$ of this logic in the signature of $S(P)$, and elements of $S(P)$ as values for its other free variables (parameters), computes a finite automaton accepting exactly the convolutions $a_1 \otimes \cdots \otimes a_n$ of the tuples $(a_1, \dots, a_n)$ of elements of $S(P)$ that satisfy $\varphi$ in $S(P)$ with these parameters. In particular, every relation definable with parameters in this logic in an automatic structure is FA recognizable.

The sources attribute the first-order case to Khoussainov and Nerode and to Blumensath and Grädel, and the two extra quantifiers to Khoussainov, Rubin and Stephan, with Blumensath first for $\exists^\infty$.

## Depends on

- [Automatic structure](automatic-structure.md)
- [Regular languages](../../../automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

None.

## Expansion

*First-order formulas.* The proof goes by induction on the formula. The automata of the presentation recognize the atomic relations, and from automata for FA recognizable relations one can compute automata for their complements, intersections and unions, for the relation with an added variable (cylindrification), for the relation with one variable quantified existentially (projection), and for the relation with one variable fixed to a given word (instantiation). Khoussainov and Minnes prove the first-order case in this way and list these constructions.

*The quantifiers $\exists^\infty$ and $\exists^{(r,m)}$.* Their automata come from Khoussainov, Rubin and Stephan; the lecture notes below state this case and cite it without proof. A good expansion links a page for these constructions on FA recognizable relations, a page for the first-order case, and a page for each extra quantifier, taken from its original source.

## Sources

- B. Khoussainov and M. Minnes, *Three Lectures on Automatic Structures*, notes of tutorial lectures at the Logic Colloquium 2007 in Wrocław, [arXiv:0809.3430v1](https://arxiv.org/abs/0809.3430v1), 2008 (the PDF has no printed page numbers; pages below are those of the PDF): Section 1.3, pp. 9–10 (convolution of finite words, regular relations, and their closure under cylindrification, projection, universal projection and instantiation); Section 1.6, p. 14 (Theorem 7, the first-order case for word and Büchi automatic structures, with its proof by induction on the formula, attributed to Khoussainov and Nerode and to Blumensath and Grädel; Corollary 3) and p. 15 (Theorem 8, the case of $\mathrm{FO} + \exists^\infty + \exists^{(r,m)}$ with parameters for word automatic structures, attributed to Khoussainov, Rubin and Stephan with Blumensath first for $\exists^\infty$).
- D. Kuske, J. Liu and M. Lohrey, "The Isomorphism Problem on Classes of Automatic Structures", in *Proceedings of the 25th Annual IEEE Symposium on Logic in Computer Science (LICS 2010)*, IEEE Computer Society, 2010, pp. 160–169, doi:[10.1109/LICS.2010.10](https://doi.org/10.1109/LICS.2010.10); read as arXiv:1001.2086v1, whose numbering is used here: the first sentence of Theorem 1 in Section 2, p. 3 (the same construction without parameters; the theorem is credited to Blumensath and Grädel, Hodgson, Khoussainov and Nerode, and Rubin).
