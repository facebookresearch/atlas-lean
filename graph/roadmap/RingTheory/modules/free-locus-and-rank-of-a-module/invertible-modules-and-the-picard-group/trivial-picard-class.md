# An invertible semimodule has trivial Picard class exactly when it is free

Let $R$ be a commutative semiring with identity. Let $L$ be an invertible $R$-semimodule. Then $[L]=1$ in $\operatorname{Pic}(R)$ if and only if $L$ is a free $R$-semimodule. The $1$ on the left is the group identity, not an assertion that a particular element of $L$ is a generator.

## Sources

- Charles A. Weibel, [*The K-book*, Chapter I](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.I.pdf), author’s chapter PDF of 1 September 2012, §3, opening paragraph and definition following Lemma 3.1, pp. 15–16, for the neutral class and rank-one line bundles over a commutative ring.
- The Stacks Project, *More on Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 15.119.1, Tag 0B8H](https://stacks.math.columbia.edu/tag/0B8H), for triviality as an isomorphism with the base. The pinned statement tests the class by freeness over a semiring.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [CommRing.Pic.mk_eq_one_iff_free](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PicardGroup.lean#L494 "CommRing.Pic.mk_eq_one_iff_free").
