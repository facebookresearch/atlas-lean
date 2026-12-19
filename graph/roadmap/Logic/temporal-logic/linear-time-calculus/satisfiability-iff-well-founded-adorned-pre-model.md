# Linear-time μ-calculus satisfiability via well-founded adorned pre-models

Let $\mathcal{P}$ be a finite set of atomic propositions, and let $\varphi$ be a [closed](closed.md) [linear-time μ-calculus formula](linear-mu-formula.md) over $\mathcal{P}$. Then $\varphi$ is satisfiable over infinite words $\sigma : \mathbb{N} \to 2^{\mathcal{P}}$ (viewed as valuations $(t, p) \mapsto (p \in \sigma(t))$), meaning that there exist $\sigma : \mathbb{N} \to 2^{\mathcal{P}}$ and $i \in \mathbb{N}$ such that $\varphi$ [holds](sat.md) at position $i$ of $\sigma$ in the empty environment (agreeing with [satisfiability of a linear μ-calculus formula](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-sat.md) when $\mathcal{P} \subseteq \mathbb{N}$ contains the atoms of $\varphi$), if and only if $\varphi$ has a well-founded [adorned pre-model](adorned-pre-model.md).

Degenerate cases are included: when $\mathcal{P} = \emptyset$, the unique word over $2^\emptyset = \{\emptyset\}$ is $\emptyset^\omega$; when $\varphi = \bot$, no atom contains $\bot$ and no adorned pre-model exists; when $\varphi$ contains no disjunctions, the unique choice function is the empty map.

## Depends on

- [Formulas of the linear-time μ-calculus](linear-mu-formula.md)
- [Closed linear μ-calculus formula](closed.md)
- [Satisfaction of linear μ-calculus formulas](sat.md)
- [Adorned pre-models and well-foundedness for the linear-time μ-calculus](adorned-pre-model.md)
- [Satisfiability of a linear μ-calculus formula](../../../TheoryOfComputation/completeness-other-classes/satisfiability-and-model-checking-for-the-linear/linear-mu-sat.md)

## Proof depends on

- [The μ unfolding](sat-mu-unfold.md)
- [The ν unfolding](sat-nu-unfold.md)
- [Park induction](mu-induction.md)
- [Coinduction](nu-coinduction.md)
- [Closed formulas do not depend on the environment](sat-closed-env.md)

## Sources

- M. Y. Vardi, "A temporal fixpoint calculus", in *Proceedings of the 15th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 1988)*, ACM, 1988, pp. 250-259, [doi:10.1145/73560.73582](https://doi.org/10.1145/73560.73582); read in the [author's copy](https://www.cs.rice.edu/~vardi/papers/popl88rj.pdf), Section 2.1 (pp. 4-5) and Section 3, Theorem 3.1 (p. 8; with the atom definition corrected as on the linked definition page), crediting R. S. Streett and E. A. Emerson, *The propositional mu-calculus is elementary*, ICALP 1984, LNCS 172, pp. 465-472 (not read; unverified).
- J. Bradfield and C. Stirling, "Modal mu-calculi", in P. Blackburn, J. van Benthem and F. Wolter (eds.), *Handbook of Modal Logic*, Elsevier, 2007, pp. 721-756, [doi:10.1016/S1570-2464(07)80015-2](https://doi.org/10.1016/S1570-2464%2807%2980015-2); read in the [authors' copy](https://www.pure.ed.ac.uk/ws/files/16483207/Modal_Mu_Calculi.pdf), Section 3.6, Theorems 3.1 and 3.2 (pp. 10-12), for the modal μ-calculus well-founded pre-model characterization and its ordinal-signature proof.
