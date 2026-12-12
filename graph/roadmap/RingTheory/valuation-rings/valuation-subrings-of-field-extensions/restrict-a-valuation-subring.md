# Pulling back a valuation subring along a field homomorphism

Let $f:K\to L$ be a unital homomorphism of fields, and let $W$ be a valuation subring of $L$. Its pullback is the valuation subring of $K$ whose elements are

$$f^{-1}(W)=\{x\in K:f(x)\in W\}.$$

There is no algebraicity or finiteness assumption on the field extension defined by $f$.

## Sources

- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Lemma 10.50.7, Tag 052L](https://stacks.math.columbia.edu/tag/052L), for intersection with a subfield. The source allows a valuation domain contained in the larger field without requiring it to have that field as its fraction field; the pullback here starts with a valuation subring of the whole field and uses an arbitrary field homomorphism.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [ValuationSubring.comap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationSubring.lean#L852 "ValuationSubring.comap"), [ValuationSubring.coe_comap](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationSubring.lean#L856 "ValuationSubring.coe_comap").
