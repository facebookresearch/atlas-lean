# For some $n$, the logics $L_\emptyset(\mathsf{H}_n)$ and $L_\emptyset(\mathsf{E}_n)$ are undecidable

For some $n$, adding the single Henkin quantifier $\mathsf{H}_n$ to first-order logic with only equality makes its set of valid sentences undecidable, and so does adding $\mathsf{E}_n$.

**Theorem (Zdanowski).** For $n \ge 1$, $\mathsf{H}_n$ and $\mathsf{E}_n$ are the [Henkin quantifiers](henkin-quantifiers.md) of that page, the prefixes of [H](h.md) and [E](e.md): $\mathsf{H}_n$ has universal variables $x_1, \dots, x_n$ and existential variables $y_1, \dots, y_n$, each $y_i$ depending only on $x_i$, and $\mathsf{E}_n$ has universal variables $x_1, x_2$ and existential variables $y_1, \dots, y_n, z_1, \dots, z_n$, each $y_i$ depending only on $x_1$ and each $z_i$ only on $x_2$. For a Henkin quantifier $Q$, $L_\emptyset(Q)$ is first-order logic with equality and no other non-logical symbol, extended by $Q$, as on [Henkin quantifiers](henkin-quantifiers.md), with its [formulas](formula.md) and [sentences](sentence.md); a sentence is [valid](a-sentence-is-valid-if-it-is-true-in-eve.md) if it is true in every structure with a nonempty universe, and $L_\emptyset(Q)$ is *decidable* when its validity is decidable as on [Decidability of validity for the extended language, with...](decidability-of-validity-for-the-extende.md), for the language with no non-logical symbol and the allowed quantifiers $\{Q\}$: some [multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) decides, from the code of a sentence under the encoding of sentences by natural numbers, whether the sentence is valid. Then there is $n$ such that neither $L_\emptyset(\mathsf{H}_n)$ nor $L_\emptyset(\mathsf{E}_n)$ is decidable (Theorem 6 of the source).

The page assumes that this encoding is a coding of the sentences of $L_\emptyset(Q)$ by natural numbers computable in both directions: the code of a sentence is computable from the sentence, and from a number one can compute whether it codes a sentence and, if it does, the sentence.

## Remarks

The source states: "**Theorem 6** *There is $n$ such that logics $L_\emptyset(\mathsf{H}_n)$ and $L_\emptyset(\mathsf{E}_n)$ are undecidable.*" (p. 5). It states: "For a family of Henkin quantifiers $\mathcal{Q}$, $L(\mathcal{Q})$ is an extensions of the first order logic by quantifiers in $\mathcal{Q}$. For a single quantifier $Q$ we write $L(Q)$ for $L(\{Q\})$." (p. 3), and "Krynicki and Mostowski gave in [9] a reduction of the word problem for semigroups to the tautology problem for $L_\emptyset(\mathsf{H}_\omega)$." (p. 5).

The source fixes no coding of sentences; the page adds the coding above.

The source's claims beyond the statement above. "As far as the empty vocabulary is concern it was not known whether there exists a single Henkin quantifier $Q$ such that $L_\emptyset(Q)$ is undecidable. The only undecidability results were established for the infinite families $\mathsf{H}_\omega$ ([9]) and $\mathsf{E}_\omega$ ([13])." and "**Theorem 5** ([9],[13]) *Logics $L_\emptyset(\mathsf{H}_\omega)$ and $L_\emptyset(\mathsf{E}_\omega)$ are undecidable.*" (p. 4), where "By $\mathsf{H}_\omega$ we denote the family of Henkin quantifiers $\{\mathsf{H}_n\}_{n=2,3,\ldots}$ and similarly for $\mathsf{E}_\omega$." (p. 4).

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

- K. Zdanowski, "One Henkin quantifier in the empty vocabulary suffices for undecidability", *Fundamenta Informaticae* 164(4), 2019, pp. 375–386, doi:10.3233/FI-2019-1774; read as [arXiv:1612.07154v1](https://arxiv.org/abs/1612.07154v1), the only version on arXiv, whose page numbers are used here (the published version could not be read): Section 2, pp. 2–4 (Henkin quantifiers, $L(\mathcal{Q})$, $\mathsf{H}_n$, $\mathsf{E}_n$, $\mathsf{H}_\omega$, $\mathsf{E}_\omega$ and Theorem 5), and Section 3, pp. 5–7 (Theorem 6 and its proof).
- M. Krynicki and M. Mostowski, "Decidability problems in language with Henkin quantifiers", *Annals of Pure and Applied Logic* 58 (1992), pp. 149–172, and M. Mostowski and K. Zdanowski, "Degrees of logics with Henkin quantifiers in poor vocabularies", *Archive for Mathematical Logic* 43 (2004), pp. 691–702: the source's references [9] and [13] for Theorem 5 (not read).
