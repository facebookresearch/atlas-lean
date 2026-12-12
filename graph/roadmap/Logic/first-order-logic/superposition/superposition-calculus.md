# The ordered superposition inference relation

Fix a ranked first-order signature $\Sigma$ with at least one constant. Equality is the only predicate and is interpreted as identity. Clauses are finite multisets of positive and negative equations between finite terms, with variables universally quantified. The constant ensures a nonempty ground term algebra; this is a convention for the chapter. Write the rules modulo symmetry of equality. For an inference with two premises, choose copies with disjoint variable sets, including for two copies of the same clause. The displayed conclusion uses the common substitution on both premises.

The inference rules are:

- **Positive superposition:** from $D' \vee t \approx t'$ and $C' \vee s[u] \approx s'$ derive $(D' \vee C' \vee s[t'] \approx s')\sigma$;
- **Negative superposition:** from $D' \vee t \approx t'$ and $C' \vee s[u] \not\approx s'$ derive $(D' \vee C' \vee s[t'] \not\approx s')\sigma$;
- **Equality resolution:** from $C' \vee s \not\approx s'$ derive $C'\sigma$, where $\sigma$ is a most general unifier of $s$ and $s'$;
- **Equality factoring:** from $C' \vee s' \approx t' \vee s \approx t$ derive $(C' \vee t \not\approx t' \vee s \approx t')\sigma$, where $\sigma$ is a most general unifier of $s$ and $s'$;

where in the superposition rules $\sigma$ is a most general unifier of $t$ and $u$ and $u$ is not a variable.

Fix a reduction ordering on terms that is total on ground terms. Represent a positive equation by the multiset of its two sides and a negative equation by two copies of each side. The multiset extension orders literals by these multisets; its next multiset extension gives the clause ordering. Check eligibility **after** applying the displayed most general unifier. In a superposition inference the left premise must not be greater than or equal to the right one. The last displayed literal of each premise must be maximal: no other occurrence is greater. For a positive last literal in a superposition inference it must be strictly maximal: no other occurrence is greater or equal. Except in equality resolution, the left side of each such literal must not be smaller than or equal to its right side. These are restrictions on inference instances, not conclusions about satisfiability.

## Depends on

- [Ranked first-order terms](../../../Algebra/algebraic-identities/undecidable-properties-of-finite-algebras/terms-of-a-first-order-language.md)
- [Reduction ordering](../term-rewriting/reduction-ordering.md)
- [Multiset extension of an ordering](../term-rewriting/termination/multiset-extension-of-an-ordering.md)
- [Most general unifier](../first-order-unification/is-mgu.md)

## Proof depends on

None. This page defines the object or relation above.

## Sources

- U. Waldmann, [*Automated Reasoning II*](https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf), summer term 2024, §3.2, p. 49 (symmetry convention), §3.3, pp. 52–53 (the four schemata, the two multiset orderings and their restrictions). The nonempty ground signature and fresh premise variables are conventions of this presentation.
