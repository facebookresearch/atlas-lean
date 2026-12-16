# Surjective cellular automata over countable amenable groups cannot increase alphabet size

Let $G$ be a countable amenable group, let $A,B$ be finite nonempty alphabets, and let $\tau:A^G\to B^G$ be a surjective cellular automaton. Then $|B|\le |A|$.

## Proof sketch

Choose a right Følner sequence $\mathcal F=(F_n)$. Entropy monotonicity and the full-shift formula give

$$
\log|B|=h_{\mathcal F}(B^G)
=h_{\mathcal F}(\tau(A^G))
\le h_{\mathcal F}(A^G)=\log|A|.
$$

Since both cardinalities are positive, strict monotonicity of the logarithm yields the claim.

## Depends on

- [Amenable group (Følner condition)](../../../../../Geometry/geometric-group-theory/amenable-groups/is-amenable.md)
- [Cellular automata between subshifts over a group](../group-foundations/cellular-automata-on-groups.md)

## Proof depends on

- [The countable Følner criterion](../../../../../Geometry/geometric-group-theory/amenable-groups/folner-sequences/countable-folner-criterion.md)
- [Entropy of the full shift](entropy-of-full-shift.md)
- [Cellular automata do not increase pattern entropy](entropy-does-not-increase.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), Corollary 5.12 and its proof, expressed in contrapositive form.
