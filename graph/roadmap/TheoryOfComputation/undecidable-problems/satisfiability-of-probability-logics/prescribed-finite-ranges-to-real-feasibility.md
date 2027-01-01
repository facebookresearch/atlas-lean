# Satisfiability with prescribed finite ranges reduces to real polynomial feasibility

Take a [finite sequent](range-variable-sequent-satisfiability.md) of the probability or causal language, a positive integer $N$ and, for every random variable $V$ mentioned in the sequent, a list of $N$ distinct positive integers specifying its range $D_V$. This includes the variables to which constants, range variables and summation binders belong. Interpretations of constants are not supplied, and the input may use any finite number of constant symbols for each $V$.

There is an algorithm taking these data to an existential sentence in the language of ordered rings with integer coefficients. The sentence is true over $\mathbb R$ if and only if some [closed-world model in $\mathcal M_N$](closed-world-models.md) with the prescribed ranges satisfies the sequent. The algorithm is uniform in $N$ and in the actual lists of values.

## Depends on

- [Satisfiability of sequents with free range variables](range-variable-sequent-satisfiability.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Formulas of the language of ordered rings](../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/formula.md)
- [Existential quantification of formulas](../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/ex.md)
- [Satisfaction of formulas over the reals](../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/holds.md)

## Proof depends on

- [Finite recursive structural causal model](../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/finite-scm.md)
- [Intervention on a set of nodes](../../../ComputerScience/machine-learning/probabilistic-graphical-models/structural-causal-models-and-counterfactuals/do-set-2.md)

## Expansion

The missing results are finite response-table representation of the joint outcomes of interventions on the mentioned variables and polynomial definability of term evaluation with an undefined value.

## Sources

The uniform reduction with the range lists as input is derived here.

- D. Ibeling, T. Icard and M. Mossé, “On probabilistic and causal reasoning with summation operators”, *Journal of Logic and Computation* 35 (2025), no. 8, exae068; read in [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §§2.1–2.2, Definitions 1–11, and §2.3, p. 8, for the languages, models, sequent semantics and existential fragment only.
