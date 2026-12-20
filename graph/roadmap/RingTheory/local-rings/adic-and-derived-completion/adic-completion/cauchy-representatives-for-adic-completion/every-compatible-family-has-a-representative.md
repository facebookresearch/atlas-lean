# Every element of the adic completion has a Cauchy representative of prescribed precision

Let $R$ be a commutative ring with identity, $I$ an ideal of $R$, and $M$ an $R$-module. The $I$-adic completion $\widehat M_I$ consists of families of residues $q_n\in M/I^nM$ compatible under reduction. For each $q\in\widehat M_I$ there exists a sequence $x:\mathbb N\to M$ satisfying $x_n-x_m\in I^mM$ whenever $m\le n$, such that $x_n+I^nM=q_n$ for all $n$. Here $q_n$ denotes the $n$th residue of $q$. The elements $x_n$ may vary with $n$; surjectivity here is from sequences, not from $M$ itself.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (22.8), proof of surjectivity, p. 133: the lifts of the individual residue classes obey the congruences for pairs of indices. The book allows a general decreasing filtration; this declaration uses the powers of $I$.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdicCompletion.mk_surjective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdicCompletion/Basic.lean#L556 "AdicCompletion.mk_surjective").
