# Testing a Jacobson ring on prime ideals

For a commutative ring $R$ with identity, the Jacobson condition is equivalent to requiring that for every prime ideal $\mathfrak p$,

$$
\mathfrak p=\bigcap_{\substack{\mathfrak m\text{ maximal in }R\\ \mathfrak p\subseteq\mathfrak m}}\mathfrak m.
$$

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, (15.20), p. 93, prime-ideal criterion following (15.20.1).
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, Lemma 10.35.3 (sufficiency), <https://stacks.math.columbia.edu/tag/00G2>.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [isJacobsonRing_iff_prime_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Jacobson/Ring.lean#L73 "isJacobsonRing_iff_prime_eq").
