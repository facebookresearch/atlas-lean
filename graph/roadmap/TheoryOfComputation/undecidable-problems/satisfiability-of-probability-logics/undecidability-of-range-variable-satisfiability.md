# Satisfiability of probability logic with summation and free range variables is undecidable

Choose either the [probability language $\mathcal L_{\mathrm{prob}}$ or the causal language $\mathcal L_{\mathrm{causal}}$](probability-and-causal-languages-with-summation.md), with no fixed bound on the number of random variables in an input. Choose either [all closed-world models $\mathcal M$ or the class $\mathcal M_{\mathrm{fin}}$](closed-world-models.md). In the latter class all variables in one model have the same finite range size, with no bound on that size across models.

For each of these four choices, no algorithm decides [satisfiability of finite sequents](range-variable-sequent-satisfiability.md). The input is a finite set of formulas $\Gamma$ and a formula $\varphi$. The question is whether some model in the chosen class validates $\varphi$ or fails to validate at least one member of $\Gamma$, with free range variables universally quantified in each formula. The result holds for any convention for infinite sums left unspecified by the term semantics.

## Depends on

- [Satisfiability of sequents with free range variables](range-variable-sequent-satisfiability.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Conditional independence implication is undecidable](../../../InformationTheory/information-inequalities/undecidability-of-information-inequalities/conditional-independence-implication-is-undecidable.md) for finite and discrete laws
- [A summation-free sequent for conditional independence counterexamples](conditional-independence-counterexamples-as-sequents.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Computable predicates are closed under computable precomposition](../../degrees-and-hierarchies/arithmetical-hierarchy/computable-pred-comp.md)
- [Decidability by multi-stack machines is closed under complement](../../computability/decidable-and-recognizable-predicates/not.md)

## Sources

- D. Ibeling, T. Icard and M. Mossé, “On probabilistic and causal reasoning with summation operators”, *Journal of Logic and Computation* 35 (2025), no. 8, exae068; read in [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §1, Theorem 1 and the discussion of (3)–(4), §2, Definitions 8–11, and §3, Theorem 2. The summation-free sequent linked above uses unconditional probabilities rather than (4).
- C. T. Li, “Undecidability of network coding, conditional information inequalities, and conditional independence implication”, *IEEE Transactions on Information Theory* 69 (2023), no. 6, 3493–3510; read in [arXiv:2205.11461v3](https://arxiv.org/abs/2205.11461v3), Theorem 3 and footnote 1, p. 3.
