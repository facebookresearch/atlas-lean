# The Kahr class

The prefix class ∀∃∀ is undecidable already for sentences over binary relation symbols alone (Kahr, Moore and Wang, 1962), and for sentences over monadic relation symbols and a single binary relation symbol (Kahr, 1962), without equality and function symbols; both classes are conservative reduction classes, into which all first-order formulas translate computably with satisfiability and finite satisfiability preserved. Büchi had described Turing machines by ∀∃∀∃ sentences, which made the ∀∃∀∃ prefix class a reduction class; Kahr, Moore and Wang brought the prefix down to ∀∃∀ in 1962 as well, using the domino problems that Wang had introduced for this purpose. Sentences with a single universal quantifier lie in the decidable class $[\exists^*\forall\exists^*, \mathrm{all}, \mathrm{all}]$, so a second universal quantifier is needed. In the proof presented by Börger, Grädel and Gurevich, the quadrant tiling problem reduces to the Kahr–Moore–Wang class $[\forall\exists\forall, (0, \omega), (0)]$, and that class reduces conservatively to Kahr's class $[\forall\exists\forall, (\omega, 1), (0)]$.

- [The class of ∀∃∀ sentences over monadic relations and one binary relation is undecidable](kahr-class-is-undecidable.md)
- [The Kahr class is a conservative reduction class](kahr-class-is-a-conservative-reduction-class.md)
- [The Kahr–Moore–Wang class is undecidable](kahr-moore-wang-class-is-undecidable.md)
- [The Kahr–Moore–Wang class is a conservative reduction class](kahr-moore-wang-class-is-a-conservative-reduction-class.md)
- [A conservative reduction from the Kahr–Moore–Wang class to the Kahr class](conservative-reduction-to-the-kahr-class.md)
- [Quadrant tiling reduces to satisfiability in the Kahr–Moore–Wang class](quadrant-tiling-reduces-to-the-kahr-moore-wang-class.md)
- [The ∀∃∀ reduction sentence of a quadrant tiling instance](reduction-sentence-of-a-tiling-instance.md)
- [A ∀∃∀ sentence is satisfiable exactly when its Skolem form holds over the natural numbers](skolem-form-over-the-natural-numbers.md)
- [Conservative reductions](conservative-reductions.md)
- [Conservative reduction classes](conservative-reduction-classes.md)

## Sources

A. S. Kahr, E. F. Moore and H. Wang, "Entscheidungsproblem reduced to the ∀∃∀ case", *Proceedings of the National Academy of Sciences of the USA* 48(3):365–377, 1962, [doi:10.1073/pnas.48.3.365](https://doi.org/10.1073/pnas.48.3.365); read in the scan of the printed article at [Europe PMC (PMC220786)](https://europepmc.org/articles/PMC220786).

A. S. Kahr, "Improved reductions of the Entscheidungsproblem to subclasses of ∀∃∀ formulas", in *Proceedings of the Symposium on Mathematical Theory of Automata*, Polytechnic Institute of Brooklyn, 1962, pp. 57–70; cited from the last source below, not read.

Yu. Sh. Gurevich, "The decision problem for the logic of predicates and of operations", *Algebra and Logic* 8(3):160–174, 1969, [doi:10.1007/BF02306690](https://doi.org/10.1007/BF02306690); read in the [author's copy of the English translation](https://web.eecs.umich.edu/~gurevich/Opera/13en.pdf): Theorem 6, whose list of nine classes begins with $\Phi_1 = \Phi(\forall\exists\forall, (\infty, 1), \emptyset)$.

Y. Gurevich, "On the classical decision problem", *Bulletin of the EATCS* 42:140–150, 1990, reprinted in G. Rozenberg and A. Salomaa (eds.), *Current Trends in Theoretical Computer Science: Essays and Tutorials*, World Scientific, 1993, pp. 254–265; a survey read in the [author's copy](https://web.eecs.umich.edu/~gurevich/Opera/91.pdf), for the account of Büchi's ∀∃∀∃ reduction and of the Kahr–Moore–Wang theorem.

E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Perspectives in Mathematical Logic, Springer, 1997, [doi:10.1007/978-3-642-59207-2](https://doi.org/10.1007/978-3-642-59207-2), the standard reference for the classification; read in the [authors' copy](https://web.eecs.umich.edu/~gurevich/Books/00.pdf): Table 1.1, Theorem 3.0.1 and Section 3.1 (Theorem 3.1.1, the domino problems of Section 3.1.1, Corollary 3.1.8, Theorem 3.1.9 and Section 3.1.3).
