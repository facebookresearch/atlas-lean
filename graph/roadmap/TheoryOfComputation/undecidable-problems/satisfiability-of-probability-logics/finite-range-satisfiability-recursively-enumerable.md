# Satisfiability over models of common finite range size is recursively enumerable

For each of the [probability and causal languages with summation](probability-and-causal-languages-with-summation.md), the set of [finite sequents](range-variable-sequent-satisfiability.md) satisfiable in [the class $\mathcal M_{\mathrm{fin}}$](closed-world-models.md) is recursively enumerable. That is, a machine halts on a sequent exactly when some such model satisfies it. Free range variables are read universally in each formula.

The input does not prescribe the ranges. In a witnessing model all variables have ranges of one common size $N\ge 1$, but $N$ may vary between models and the values may be arbitrary positive integers. The language has infinitely many constant symbols per variable, not just $N$.

## Depends on

- [Satisfiability of sequents with free range variables](range-variable-sequent-satisfiability.md)
- [Recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Satisfiability with prescribed finite ranges reduces to real polynomial feasibility](prescribed-finite-ranges-to-real-feasibility.md)
- [Decidable predicates are recognizable by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-recognizable-2.md)
- [Existential projection preserves recursive enumerability](../../computability/decidable-and-recognizable-predicates/exists.md)
- [Multi-stack recognizable predicates are exactly the recursively enumerable predicates](../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)

## Expansion

The missing result is decidability of existential sentences over the ordered real field, for example by an effective form of [quantifier elimination over the reals](../../../Logic/model-theory/quantifier-elimination-for-real-closed-fields/qe.md).

## Sources

- D. Ibeling, T. Icard and M. Mossé, “On probabilistic and causal reasoning with summation operators”, *Journal of Logic and Computation* 35 (2025), no. 8, exae068; read in [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §§2.1.2–2.1.3, Definitions 9–11, and §3, Theorem 4, p. 9, and its proof, p. 11.
