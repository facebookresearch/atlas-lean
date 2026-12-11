# The logics $L_\emptyset(\mathsf{H}_{12})$ and $L_\emptyset(\mathsf{E}_{10})$ are undecidable

Adding the Henkin quantifier $\mathsf{H}_{12}$, or the Henkin quantifier $\mathsf{E}_{10}$, to first-order logic with only equality makes its set of valid sentences undecidable.

**Theorem (Zdanowski).** For $n \ge 1$, $\mathsf{H}_n$ and $\mathsf{E}_n$ are the [Henkin quantifiers](henkin-quantifiers.md) of that page, the prefixes of [H](h.md) and [E](e.md): $\mathsf{H}_n$ has universal variables $x_1, \dots, x_n$ and existential variables $y_1, \dots, y_n$, each $y_i$ depending only on $x_i$, and $\mathsf{E}_n$ has universal variables $x_1, x_2$ and existential variables $y_1, \dots, y_n, z_1, \dots, z_n$, each $y_i$ depending only on $x_1$ and each $z_i$ only on $x_2$. For a Henkin quantifier $Q$, $L_\emptyset(Q)$ is first-order logic with equality and no other non-logical symbol, extended by $Q$, as on [Henkin quantifiers](henkin-quantifiers.md), with its [formulas](formula.md) and [sentences](sentence.md); a sentence is [valid](a-sentence-is-valid-if-it-is-true-in-eve.md) if it is true in every structure with a nonempty universe, and $L_\emptyset(Q)$ is *decidable* when its validity is decidable as on [Decidability of validity for the extended language, with...](decidability-of-validity-for-the-extende.md), for the language with no non-logical symbol and the allowed quantifiers $\{Q\}$: some [multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) decides, from the code of a sentence under the encoding of sentences by natural numbers, whether the sentence is valid. Then neither $L_\emptyset(\mathsf{H}_{12})$ nor $L_\emptyset(\mathsf{E}_{10})$ is decidable (Theorem 8 of the source).

The page assumes that this encoding is a coding of the sentences of $L_\emptyset(Q)$ by natural numbers computable in both directions: the code of a sentence is computable from the sentence, and from a number one can compute whether it codes a sentence and, if it does, the sentence.

## Remarks

The source states: "**Theorem 8** *The logics $L_\emptyset(\mathsf{H}_{12})$ and $L_\emptyset(\mathsf{E}_{10})$ are undecidable.*" (p. 8). It states: "For a family of Henkin quantifiers $\mathcal{Q}$, $L(\mathcal{Q})$ is an extensions of the first order logic by quantifiers in $\mathcal{Q}$. For a single quantifier $Q$ we write $L(Q)$ for $L(\{Q\})$." (p. 3), and "Krynicki and Mostowski gave in [9] a reduction of the word problem for semigroups to the tautology problem for $L_\emptyset(\mathsf{H}_\omega)$." (p. 5).

The source fixes no coding of sentences; the page adds the coding above.

The source's claims beyond the statement above. "However, there is a considerable gap between the decidable logic $L_\emptyset(\mathsf{H}_2)$ (see [8]) and undecidable logics $L_\emptyset(\mathsf{H}_{12})$ and $L_\emptyset(\mathsf{E}_{10})$." (p. 10).

## Depends on

- [Henkin quantifiers](henkin-quantifiers.md)
- [H](h.md)
- [E](e.md)
- [Formula](formula.md)
- [Sentence](sentence.md)
- [A sentence is valid if it is true in every nonempty...](a-sentence-is-valid-if-it-is-true-in-eve.md)
- [Decidability of validity for the extended language, with...](decidability-of-validity-for-the-extende.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The word problem of Tseitin's semigroup is undecidable](word-problem-of-tseitin-s-semigroup-is-undecidable.md)
- [Holds In iff forall hom](../../../GroupTheory/semigroups-and-monoids/decision-problems-in-semigroups/holds-in-iff-forall-hom.md)
- [The problem $C \not\models v = w$ for Tseitin's semigroup reduces to satisfiability in $L_\emptyset(\mathsf{H}_{12})$ and $L_\emptyset(\mathsf{E}_{10})$](tseitin-semigroup-reduces-to-h12-and-e10-satisfiability.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- K. Zdanowski, "One Henkin quantifier in the empty vocabulary suffices for undecidability", *Fundamenta Informaticae* 164(4), 2019, pp. 375–386, doi:10.3233/FI-2019-1774; read as [arXiv:1612.07154v1](https://arxiv.org/abs/1612.07154v1), the only version on arXiv, whose page numbers are used here (the published version could not be read): Section 2, pp. 2–4 (Henkin quantifiers, $L(\mathcal{Q})$, $\mathsf{H}_n$ and $\mathsf{E}_n$), Section 3, pp. 5–7 (the proof of Theorem 6, which the proof of Theorem 8 follows), Section 4, pp. 7–9 (Theorem 8 and its proof), and Section 5, p. 10.
- M. Krynicki and A. H. Lachlan, "On the semantics of the Henkin quantifier", *Journal of Symbolic Logic* 44 (1979), pp. 184–200: the source's reference [8] (not read).
