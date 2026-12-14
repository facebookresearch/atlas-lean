# The first-order theory of the natural numbers in the language of rings is undecidable

Let $\mathcal{L}_{\mathrm{ring}} = \{+, \cdot, 0, 1\}$ be the language of rings: binary function symbols $+$ and $\cdot$ and constant symbols $0$ and $1$, with equality, formulas being built from equations between terms with $\neg$, $\to$ and $\forall$ over the variables $v_0, v_1, v_2, \dots$. Let $\mathcal{N} = (\mathbb{N}, +, \cdot, 0, 1)$ be the natural numbers $\mathbb{N} = \{0, 1, 2, \dots\}$ with their addition, multiplication, zero and one, and let $\operatorname{Th}(\mathcal{N})$ be its [complete theory](../../../first-order-logic/theory-of-structure.md): the set of $\mathcal{L}_{\mathrm{ring}}$-sentences true in $\mathcal{N}$.

**Theorem (Gödel).** $\operatorname{Th}(\mathcal{N})$ is undecidable: no algorithm decides, for every $\mathcal{L}_{\mathrm{ring}}$-sentence $\alpha$, whether $\mathcal{N} \models \alpha$.

The page assumes that $\mathcal{L}_{\mathrm{ring}}$-sentences are coded by natural numbers through a coding computable in both directions: the code of a sentence is computable from the sentence, and from a number one can compute whether it codes a sentence and, if it does, the sentence. Undecidable means that the set of codes of the sentences in $\operatorname{Th}(\mathcal{N})$ is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states the theorem as Theorem 1.1, credited to Gödel and called a weak version of his first incompleteness theorem, and explains it as the absence of an algorithm that answers yes on every $\mathcal{L}_{\mathrm{ring}}$-sentence true in $\mathcal{N}$ and no on every other one (Section 1, p. 6 of the copy read; credited paraphrase). Its proof sketch (Section 1.3, p. 8) supposes a Turing machine that decides $\operatorname{Th}(\mathcal{N})$: the function that sends the code of a sentence true in $\mathcal{N}$ to $1$ and the code of any other sentence to $2$ is then arithmetic, so that truth in $\mathcal{N}$ is expressed by a formula, and a second arithmetic function, applied to a liar formula, gives a contradiction. It codes formulas by prime factorization in Section 1.2 (p. 7). The page adds the coding assumption above in place of that particular coding, which is computable in both directions, and reads the source's algorithms, Turing machines (Section 1.1, pp. 6–7), as multi-stack machines.

## Depends on

- [Complete theory of a first-order structure](../../../first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Computable relations are definable in the standard model of arithmetic](computable-relations-are-definable-in-the-standard-model.md)

## Informally uses

- [Tarski's undefinability theorem](../tarski-s-undefinability-theorem.md)

## Expansion

The source's sketch (Section 1.3, p. 8) uses steps that no page states. A good expansion adds pages, each resting on a source that proves it, for:

- the computability on codes of the syntactic operations that the sketch applies to a decision machine: recognizing the codes of sentences and of formulas whose only free variable is $v_0$, and sending the code of a formula $\rho(v_0)$ to the code of $\neg \rho(\lceil \rho \rceil)$, so that the two functions of the sketch are computable from the machine;
- the passage from the [definability of computable relations in the standard model](computable-relations-are-definable-in-the-standard-model.md) to defining formulas for those two functions, through their graphs;
- the translation of the language of that page, with $0$, ${}'$, $+$, $\times$ and $<$, into $\mathcal{L}_{\mathrm{ring}}$ over $\mathcal{N}$.

For the first step, the graph has pages for one fixed coding of the sentences of a first-order language over a finite alphabet: [the range of the sentence numbering is computable](../../../model-theory/undecidable-theories/computable-pred-range-code-sentence.md), [forming a negation is computable on codes](../../../model-theory/undecidable-theories/computable-negate-code.md) and [decoding the code of a sentence returns it](../../../model-theory/undecidable-theories/decode-sentence-code-sentence.md); none covers the substitution of a numeral or the page's own coding.

## Sources

- Jochen Koenigsmann, "Undecidability in Number Theory", in *Model Theory in Algebra, Analysis and Arithmetic*, Lecture Notes in Mathematics 2111, Springer, 2014, pp. 159–195, <https://doi.org/10.1007/978-3-642-54936-6_5>; read as arXiv:1309.0441v1, <https://arxiv.org/abs/1309.0441v1>, its only arXiv version, since the published copy could not be read: Theorem 1.1 and the structure $\mathcal{N}$, Section 1, p. 6; the proof sketch, Section 1.3, p. 8; the coding, Section 1.2, p. 7.
- Kurt Gödel, "Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I", *Monatshefte für Mathematik und Physik* 38 (1931), 173–198, <https://doi.org/10.1007/BF01700692>: cited for attribution, as in the first source.
