# A summation-free sequent for conditional independence counterexamples

Let $k,\ell$ be positive integers. For each $0\le i\le\ell$ let $A_i,B_i,C_i$ be pairwise disjoint subsets of $\{1,\ldots,k\}$. For jointly distributed discrete variables $X_1,\ldots,X_k$, write $X_S$ for the subtuple indexed by $S$ in increasing order. Let $I_i$ mean that $X_{A_i}$ and $X_{B_i}$ are conditionally independent given $X_{C_i}$: at each conditioning value of positive probability their conditional joint law is the product of its marginals. The empty tuple has a single value.

Use one free range variable $x_j$ for each $X_j$. Put $E_S=\bigwedge_{j\in S}(X_j=x_j)$, with $E_\varnothing$ the sure event. In the [probability language](probability-and-causal-languages-with-summation.md), let $p_i$ be the formula

$$
\mathbf P(E_{A_i\cup B_i\cup C_i})\cdot\mathbf P(E_{C_i})
\;\approx\;
\mathbf P(E_{A_i\cup C_i})\cdot\mathbf P(E_{B_i\cup C_i}).
$$

Write $p_0^c$ for $p_0$ with each $x_j$ replaced throughout by the first constant of $X_j$. Consider the [sequent](range-variable-sequent-satisfiability.md) with no premises

$$
\varnothing\ \Rightarrow\ \left(\bigwedge_{i=1}^{\ell}p_i\right)\wedge\neg p_0^c.
$$

This computable translation has the following property in both the probability language and its causal counterpart with empty interventions. The sequent is satisfiable over $\mathcal M_{\mathrm{fin}}$ if and only if some joint law with finite support satisfies $I_1,\ldots,I_\ell$ but not $I_0$. Over $\mathcal M$ the same equivalence holds with finite or countably infinite support allowed.

## Depends on

- [Satisfiability of sequents with free range variables](range-variable-sequent-satisfiability.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Conditional independence given a discrete variable](../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/cond-indep-discrete.md) for the events $X_{A_i}=a$

## Proof depends on

- [Conditional independence in ratio form](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-eq-mul.md) for finite weights
- [A probability measure on a countable space is the measure of its point masses](../../../Probability/distributions/discrete/finite-distributions-as-probability-measures/to-pmf-to-measure.md)

## Expansion

The remaining ingredients are the product criterion at all tuple values, including null conditioning values, and realization of a discrete joint law in a closed-world model with a common range size in the finite case.

## Sources

The equivalence for this sequent is derived here. The sources supply the following conventions and definitions only.

- C. T. Li, “Undecidability of network coding, conditional information inequalities, and conditional independence implication”, *IEEE Transactions on Information Theory* 69 (2023), no. 6, 3493–3510; read in [arXiv:2205.11461v3](https://arxiv.org/abs/2205.11461v3), Notations, p. 2, and Theorem 3 and footnote 1, p. 3, for the input triples and the two support conventions.
- D. Ibeling, T. Icard and M. Mossé, “On probabilistic and causal reasoning with summation operators”, *Journal of Logic and Computation* 35 (2025), no. 8, exae068; read in [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §1, (3)–(4) for tuple notation, §2.1.4 and Definitions 1–11 for the language conventions, models and satisfaction.
