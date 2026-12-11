# Satisfiable sequents over finite ranges are recursively enumerable

For either $\mathcal L_{\mathrm{prob}}$ or $\mathcal L_{\mathrm{causal}}$, the set of finite sequents satisfiable over $\mathcal M_{\mathrm{fin}}$ is recursively enumerable. The input is a finite set of formulas $\Gamma$ and a formula $\varphi$. A yes-instance has a closed-world model in which some premise is not valid or the conclusion is valid; validity quantifies over all assignments to the free value variables. All endogenous variables in that model have ranges of the same finite cardinality $N\ge1$, with no bound on $N$ across models. The procedure need only halt and accept on yes-instances.

## Proof sketch

Ibeling, Icard and Mossé enumerate the possible finite ranges of the variables appearing in the input. For each choice they apply a finite-range satisfiability test, accepting on a positive answer. A satisfying model’s ranges occur in the enumeration. This argument concerns $\mathcal M_{\mathrm{fin}}$, not the class allowing countably infinite ranges.

## Depends on

- [Satisfiability of finite sequents with free value variables](finite-sequent-satisfiability.md)
- [Evaluation on finite ranges](finite-range-evaluation.md)
- [Conflicting intervention descriptions in the causal language](conflicting-intervention-descriptions.md)
- [Recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [The satisfiability test for a choice of finite value ranges](specified-finite-range-test.md)

## Sources

- D. Ibeling, T. Icard and M. Mossé, [On probabilistic and causal reasoning with summation operators](https://doi.org/10.1093/logcom/exae068), *Journal of Logic and Computation* **35** (2025), no. 8, exae068; [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §2.2.2, Definitions 9–11, and §3, Theorem 4 and its proof.
