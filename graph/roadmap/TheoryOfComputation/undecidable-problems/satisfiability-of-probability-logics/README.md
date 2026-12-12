# Satisfiability of probability logics

A range variable can be bound by summation or left free. With free variables, validity in a model means truth under **every** value assignment. Satisfiability of a sequent asks for **one** model in which it holds. These two quantifiers play different roles in the reduction from conditional independence.

- [Probability languages with value variables and summation](probability-languages-with-value-variables.md)
- [Closed-world causal models and their range classes](closed-world-models-and-range-classes.md)
- [Conflicting intervention descriptions](conflicting-intervention-descriptions.md)
- [Evaluation of probability formulas on finite ranges](finite-range-evaluation.md)
- [Summation over countably infinite value ranges](countably-infinite-range-sums.md)
- [Satisfiability of finite sequents with free value variables](finite-sequent-satisfiability.md)

Ibeling, Icard and Mossé state undecidability for both languages over both model classes: finite ranges of unbounded common cardinality, and ranges that may be countably infinite (Theorem 2). Their lower bound uses Li’s conditional independence implication problem. For the finite-range class they also give a semidecision procedure (Theorem 4).

- [Undecidability of sequent satisfiability: the conditional independence argument](conditional-independence-reduction.md)
- [The satisfiability test for a choice of finite value ranges](specified-finite-range-test.md)
- [Satisfiable sequents over finite ranges are recursively enumerable](finite-range-recursive-enumerability.md)

## Sources

- D. Ibeling, T. Icard and M. Mossé, [On probabilistic and causal reasoning with summation operators](https://doi.org/10.1093/logcom/exae068), *Journal of Logic and Computation* **35** (2025), no. 8, exae068; numbering from [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §§1–3.
- C. T. Li, [Undecidability of network coding, conditional information inequalities, and conditional independence implication](https://doi.org/10.1109/TIT.2023.3247570), *IEEE Transactions on Information Theory* **69** (2023), no. 6, 3493–3510; [arXiv:2205.11461v3](https://arxiv.org/abs/2205.11461v3), Theorem 3 and footnote 1.
