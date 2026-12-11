# Separable algebraic extensions are formally étale

Let $K\subseteq L$ be a field extension. Suppose every element of $L$ is algebraic and separable over $K$: its minimal polynomial over $K$ has no repeated root in a splitting field. Then $L$ is formally étale as a $K$-algebra. There is no bound on the degree $[L:K]$.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.158.7, proof of (2), Tag 0320](https://stacks.math.columbia.edu/tag/0320), for the formal étaleness of a separable algebraic extension in the proof of formal smoothness; the assertion here is about algebraic extensions, not separability of arbitrary transcendental extensions.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.150.4, Tag 031N](https://stacks.math.columbia.edu/tag/031N), for the passage to a directed union used in that proof.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Algebra.FormallyEtale.of_isSeparable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Etale/Field.lean#L97 "Algebra.FormallyEtale.of_isSeparable").
