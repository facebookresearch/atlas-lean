# The theory of equality and one irreflexive symmetric predicate is 5-inseparable

In the first-order language with equality and a single binary predicate symbol $P$, the theory axiomatizing $P$ as irreflexive and symmetrical is $5$-inseparable.

**Theorem (Gurevich).** Let $T_0$ be the first-order theory of equality and one irreflexive symmetrical binary predicate $P$. Then $T_0$ is [$5$-inseparable](gurevich-p-inseparability.md): the set $FS(T_0)$ of $\forall^5\exists\dots\exists$ sentences in $\{=, P\}$ that hold in some finite model of $T_0$ and the set $US(T_0)$ of $\forall^5\exists\dots\exists$ sentences in $\{=, P\}$ that are unsatisfiable in $T_0$ are effectively inseparable (Section 8, Theorem 1, pp. 116–117).

## Depends on

- [p-inseparability of a first-order theory](gurevich-p-inseparability.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. By Section 2, Corollary 1 (p. 109), effectively inseparable sets are recursively inseparable, so no recursive set contains one and is disjoint from the other. The Introduction (p. 103) states that the set of logically false $\forall^5\exists\dots\exists$ sentences in the language of the theory of one irreflexive symmetrical predicate and the set of $\forall^5\exists\dots\exists$ sentences satisfiable in its finite models are effectively inseparable. Section 9, Theorem 1 (pp. 118–119) further proves that the theory of one irreflexive symmetrical binary predicate without equality is $5$-inseparable.

## Expansion

Gurevich (1982) proves Section 8, Theorem 1 by a chain of $p$-reductions (existential interpretations) through Sections 1–8. A good expansion breaks out and links: the preservation lemmas for $p$-reducibility ($p$-extensions, neutral definitions, introducing equality, accurate restrictions, accurate sublanguage reductions and embeddings; Section 1, Lemmas 1–9, pp. 105–109); the effective inseparability properties of Section 2 (Theorems 3–6, pp. 109–110, where the proofs cite Smullyan, 1961, Chapter V) (not read; unverified); Büchi's Turing-machine reduction to $\forall^3\exists\dots\exists$ sentences in a language with four binary and infinitely many unary predicates (Section 3, Lemma 1 and Corollary 2, pp. 110–111, citing Büchi, 1962) (not read; unverified); transfer of $p$-inseparability along $p$-reducibility (Section 4, Theorem 1, p. 111); $3$-inseparability of five binary predicates with equality and of one binary predicate (Section 5, Theorems 1 and 2, pp. 112–113); $3$-inseparability of one irreflexive symmetrical predicate with three partition predicates and with one unary predicate (Section 6, Lemma 1 and Theorem 2, pp. 113–115); $3$-inseparability of one irreflexive binary predicate (Section 7, Theorem 1, pp. 115–116); and the triangle-and-point existential interpretation reducing the theory of one irreflexive binary predicate to $T_0$ (Section 8, Theorem 1, pp. 116–117).

## Sources

- Y. Gurevich, "Existential interpretation. II", *Archiv für mathematische Logik und Grundlagenforschung* 22, pp. 103–120, 1982, read in a scan of the published article posted on the author's web page, <https://web.eecs.umich.edu/~gurevich/Opera/36.pdf>: Introduction, p. 103; Section 1, Lemmas 1–9, pp. 105–109; Section 2, Corollary 1 and Theorems 3–6, pp. 109–110; Section 3, Lemma 1 and Corollary 2, pp. 110–111; Section 4, Theorem 1, p. 111; Section 5, Theorems 1 and 2, pp. 112–113; Section 6, Lemma 1 and Theorem 2, pp. 113–115; Section 7, Theorem 1, pp. 115–116; Section 8, Theorem 1, pp. 116–117; Section 9, Theorem 1, pp. 118–119.
- J. R. Büchi, "Turing machines and the Entscheidungsproblem", *Mathematische Annalen* 148, pp. 201–213, 1962: cited by Gurevich (1982, Section 3, p. 110) for the Turing-machine sentences $\alpha_M$ (not read; unverified).
- R. M. Smullyan, *Theory of Formal Systems*, Annals of Mathematics Studies 47, Princeton University Press, 1961: cited by Gurevich (1982, Section 2, p. 109) for Chapter V, Section 1, Section 17 and Proposition 4 (not read; unverified).
