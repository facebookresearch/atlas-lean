# Finitely many elements of a nonzero algebra over an algebraically closed field lie in a subring with a homomorphism to the field

Let $K$ be an algebraically closed field, let $T$ be a nonzero commutative ring, let $g:K\to T$ be a ring homomorphism, and let $S\subseteq T$ be a finite set.

**Lemma.** There is a subring $A$ of $T$ with $S\subseteq A$ and a ring homomorphism $A\to K$.

## Depends on

None.

## Proof depends on

- [Weak Nullstellensatz: every proper ideal of a polynomial ring over an algebraically closed field has a zero](../../../RingTheory/ideals-and-constructions/hilbert-s-nullstellensatz/proper-ideal-has-a-zero.md)

## Sources

- Anthropic, [`exists_specialisation`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Rate/Transfer.lean#L42-L52): "Zariski's lemma, in the form of Hilbert's Nullstellensatz: finitely many elements of a nonzero ring T that contains an image of the algebraically closed field KK lie in a subring of T that has a homomorphism to KK." The Lean proof maps the polynomial ring over $K$ on $S$ to $T$, takes a maximal ideal containing the kernel, and uses the Nullstellensatz of Mathlib to get a point of $K^S$.
- Why the statement is settled: it is used in the proof of `lem_transfer` ([Transfer.lean L27](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Transfer.lean#L27)), which is used by `thm_allfields` at [Fields.lean L104 and L108](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Fields.lean#L102-L110), which is used by `Solution.mainTheorem`, whose Lean proof the repository's [comparator.json](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/comparator.json) checks (see the page on the same-characteristic transfer). The repository's `paper.pdf` does not settle it.
