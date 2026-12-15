# The multiplicative Lambek calculus with subexponentials and the unit is undecidable when a subexponential allows contraction

**Theorem (Kanovich, Kuznetsov, Nigam and Scedrov).** Let $\Sigma = \langle \mathcal{I}, \preceq, \mathcal{W}, \mathcal{C}, \mathcal{E} \rangle$ be a subexponential signature with $\mathcal{C} \neq \varnothing$, that is, at least one label allows non-local contraction. Then derivability in the calculus $\mathrm{SLC}^{\mathbf{1}}_\Sigma$ of the [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md) is undecidable: the set of sequents of $\mathrm{SLC}^{\mathbf{1}}_\Sigma$ that are derivable in $\mathrm{SLC}^{\mathbf{1}}_\Sigma$ is not decidable. The signature is fixed, and the input is a sequent; the sets $\mathcal{W}$ and $\mathcal{E}$ may be empty.

The page assumes that sequents of $\mathrm{SLC}^{\mathbf{1}}_\Sigma$ are coded by natural numbers through a Gödel numbering under which forming a formula from the variables $p_1, p_2, \dots$, the unit $\mathbf{1}$, the connectives $\cdot$, $\backslash$ and $/$ and the modalities ${!}^s$, forming a finite sequence of formulas and pairing an antecedent with a succedent are computable on codes, the antecedent and the succedent, and the parts of each formula, are computable from a code, and the set of codes is decidable. A set of sequents is decidable when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), and undecidable otherwise.

## Remarks

The source states: "Theorem 8. If $\mathcal{C} \ne \varnothing$ (i.e., at least one subexponential allows the non-local contraction rule), then the derivability problem in $\mathrm{SLC}^{\mathbf{1}}_\Sigma$ is undecidable." (p. 21). The page adds the coding of sequents; the source does not fix one.

## Depends on

- [Lambek calculus with subexponentials](../lambek-calculus-with-subexponentials.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A subexponential allowing contraction encodes an r.e.-complete word rewriting system in the Lambek calculus with the unit](rewriting-encoding.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- M. Kanovich, S. Kuznetsov, V. Nigam and A. Scedrov, "Subexponentials in non-commutative linear logic", *Mathematical Structures in Computer Science* 29(8), 2019, pp. 1217–1249, [doi:10.1017/S0960129518000117](https://doi.org/10.1017/S0960129518000117); read as the authors' preprint [arXiv:1709.03607v1](https://arxiv.org/abs/1709.03607v1), 30 pp., the only version on arXiv, since the published version could not be opened; locators and quotes refer to that preprint: Section 7, Theorem 8, p. 21, and its proof from Theorem 9 and Lemma 10, pp. 21–24.
