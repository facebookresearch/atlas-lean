# WMSO of the naturals with a non-regular cardinality relation is undecidable

Adding to weak monadic second-order logic of $(\mathbb{N},<)$ any cardinality relation that is not already definable there makes addition and multiplication definable, so the resulting theory is undecidable; in particular this holds for "$|X| \in A$" whenever $A$ is not ultimately periodic.

**Theorem (Bès).** Let $n \geq 1$ and let $R \subseteq \mathcal{F}^n$ be a [cardinality relation](cardinality-relations-on-finite-sets.md) that is not WMSO-definable in $(\mathbb{N},<)$. Then the graphs of $+$ and $\times$ on $\mathbb{N}$ are WMSO-definable in $(\mathbb{N},<,R)$, and the WMSO theory $\mathrm{WMSO}(\mathbb{N},<,R)$ is undecidable (Theorem 3.6).

Here $\mathcal{F}$ is the set of finite subsets of $\mathbb{N}$, and set quantifiers range over $\mathcal{F}$. Special cases stated in the source: $R = \mathrm{EqCard}$ (Proposition 3.1), and every unary cardinality relation $R$ with $\mathcal{I}(R)$ not ultimately periodic (Proposition 3.2).

## Depends on

- [Cardinality relations on finite sets of naturals](cardinality-relations-on-finite-sets.md)
- [Ultimately periodic sets of natural numbers](../../../../NumberTheory/digits-numeration/numeration-automatic/cobham-s-theorems-on-recognizable-sets/is-ultimately-periodic-set.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Tarski's undefinability theorem](../../../proof-theory/g-del-s-incompleteness-theorems/tarski-s-undefinability-theorem.md)
- [A non-definable cardinality relation defines a non-definable unary one](non-definable-cardinality-relations-define-a-non-definable-unary-one.md)
- [A non-definable unary cardinality relation defines equicardinality](non-definable-unary-cardinality-relations-define-equicardinality.md)
- [Equicardinality defines addition and multiplication in WMSO of the naturals](equicardinality-defines-addition-and-multiplication-in-wmso-of-the-naturals.md)

## Remarks

Earlier, Klaedtke and Ruess had proved undecidability for their linear-inequality predicates.

## Sources

- Alexis Bès, "Expansions of MSO by cardinality relations", *Logical Methods in Computer Science* 9(4):18, 2013, doi:10.2168/LMCS-9(4:18)2013; read as arXiv:1310.8182v2, <https://arxiv.org/abs/1310.8182v2>: Theorem 3.6, Propositions 3.1 and 3.2 and Theorem 3.4 of arXiv:1310.8182v2.
