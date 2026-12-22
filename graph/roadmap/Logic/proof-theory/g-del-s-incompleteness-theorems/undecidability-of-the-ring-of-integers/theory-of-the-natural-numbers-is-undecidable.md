# The first-order theory of the natural numbers in the language of rings is undecidable

Let $\mathcal{L}_{\mathrm{ring}} = \{+, \cdot, 0, 1\}$ be the language of rings: binary function symbols $+$ and $\cdot$ and constant symbols $0$ and $1$, with equality, formulas being built from equations between terms with $\neg$, $\to$ and $\forall$ over the variables $v_0, v_1, v_2, \dots$. Let $\mathcal{N} = (\mathbb{N}, +, \cdot, 0, 1)$ be the natural numbers $\mathbb{N} = \{0, 1, 2, \dots\}$ with their addition, multiplication, zero and one, and let $\operatorname{Th}(\mathcal{N})$ be its [complete theory](../../../first-order-logic/theory-of-structure.md): the set of $\mathcal{L}_{\mathrm{ring}}$-sentences true in $\mathcal{N}$.

**Theorem (Gödel).** $\operatorname{Th}(\mathcal{N})$ is undecidable: no algorithm decides, for every $\mathcal{L}_{\mathrm{ring}}$-sentence $\alpha$, whether $\mathcal{N} \models \alpha$.

The page assumes that $\mathcal{L}_{\mathrm{ring}}$-sentences are coded by natural numbers through a coding computable in both directions: the code of a sentence is computable from the sentence, and from a number one can compute whether it codes a sentence and, if it does, the sentence. Undecidable means that the set of codes of the sentences in $\operatorname{Th}(\mathcal{N})$ is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. Koenigsmann states the theorem as Theorem 1.1, credits it to Gödel as a weak version of his first incompleteness theorem, and describes it as the absence of an algorithm answering yes on every $\mathcal{L}_{\mathrm{ring}}$-sentence true in $\mathcal{N}$ and no on every other one (Section 1, p. 6 of arXiv:1309.0441v1). His proof sketch (Section 1.3, p. 8) supposes a Turing machine deciding $\operatorname{Th}(\mathcal{N})$, forms two arithmetic functions from it, and derives a contradiction from a liar formula; his coding uses prime factorization (Section 1.2, p. 7). Grädel states the exact result as Corollary 2.15 ("$\mathrm{TA}$ is undecidable", p. 7) for $\mathrm{TA} = \operatorname{Th}(\mathbb{N}, +, \cdot, 0, 1)$ in $\tau_{\mathrm{ar}} = \{+, \cdot, 0, 1\}$ (Section 2.2, p. 3 and p. 7). The Open Logic Text proves the analogous result for true arithmetic $\mathbf{TA}$ in $\mathcal{L}_A = \{0, {}', +, \times, <\}$ by showing that no consistent theory representing every decidable relation is decidable (Section 33.4, Theorem 33.15, pp. 533–534; Chapter 36, Corollary 36.6, p. 580) and notes that $<$ is definable from the remaining symbols (Section 36.10, p. 583). Van den Dries proves Church's theorem in the general form that no consistent theory in a finite language extending $L(\underline{\mathbb{N}}) = \{<, 0, S, +, \cdot\}$ that contains his weak arithmetic $\underline{\mathbb{N}}$ is decidable (Section 5.6, Theorem 5.6.1, pp. 97–99). The page keeps the bidirectional coding assumption in place of a single fixed coding and reads the source's Turing-machine algorithms (Koenigsmann, Section 1.1, pp. 6–7) as multi-stack machines.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Soundness for theories](../../../first-order-logic/first-order-natural-deduction/models.md)
- [Every decidable relation is represented in the complete ring theory of the natural numbers](definability-gives-representability-in-th-n.md)
- [Effective Gödel numbering of the language of rings and its numerals](effective-godel-numbering-of-ring-language.md)
- [A theory that represents every recursive set of naturals is essentially undecidable](../../../model-theory/undecidable-theories/essentially-undecidable-theories/robinson-s-theory-r/representing-every-recursive-set-gives-essential-undecidability.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Computable predicates are closed under computable precomposition](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/computable-pred-comp.md)
- [Decidable predicates are closed under conjunction](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/and-3.md)

## Informally uses

- [Tarski's undefinability theorem](../tarski-s-undefinability-theorem.md)

## Sources

- Jochen Koenigsmann, "Undecidability in Number Theory", in *Model Theory in Algebra, Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, pp. 159–195, <https://doi.org/10.1007/978-3-642-54936-6_5> (not read; unverified); read as arXiv:1309.0441v1, <https://arxiv.org/abs/1309.0441v1>: Theorem 1.1 and the structure $\mathcal{N}$, Section 1, p. 6; Turing machines, Section 1.1, pp. 6–7; the coding, Section 1.2, p. 7; the proof sketch, Section 1.3, p. 8.
- Erich Grädel, *Mathematische Logik II* (RWTH Aachen, WS 2012/13), Chapter 2 ("Gödel's Incompleteness Theorems", file dated 2014-11-29), <https://www.logic.rwth-aachen.de/files/MaLo2-WS12/goedel.pdf>: Section 2.2, p. 3 and Corollary 2.15, p. 7.
- The Open Logic Project, *The Open Logic Text*, complete build, release 17052d6 (2026-11-30), <https://builds.openlogicproject.org/open-logic-complete.pdf>, CC BY 4.0: Section 33.4, Theorem 33.15, pp. 533–534; Chapter 36, Corollary 36.6, p. 580, and Section 36.10, p. 583.
- Lou van den Dries, *Mathematical Logic (Math 570) Lecture Notes*, Fall Semester 2007, <https://users.math.cas.cz/~jerabek/teaching/mathlog/vddries.pdf>: Section 5.6, Theorem 5.6.1 (Church), pp. 97–99.
- E. Jeřábek, "Recursive functions and existentially closed structures", *Journal of Mathematical Logic* 20(1):2050002, 2020, doi:10.1142/S0219061320500026 (not read; unverified); read as arXiv:1710.09864v2 (23 July 2019), <https://arxiv.org/abs/1710.09864v2>: Section 2.2, Proposition 2.3, p. 7.
- Kurt Gödel, "Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I", *Monatshefte für Mathematik und Physik* 38 (1931), 173–198, <https://doi.org/10.1007/BF01700692>: cited for attribution, as in the first source (not read; unverified).
