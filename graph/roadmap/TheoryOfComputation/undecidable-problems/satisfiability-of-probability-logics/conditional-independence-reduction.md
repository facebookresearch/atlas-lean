# Undecidability of sequent satisfiability: the conditional independence argument

**Theorem (Ibeling, Icard and Mossé, Theorem 2).** For each of the languages $\mathcal L_{\mathrm{prob}}$ and $\mathcal L_{\mathrm{causal}}$, satisfiability of finite sequents is undecidable both over $\mathcal M_{\mathrm{fin}}$ and over $\mathcal M$. In each of these four cases no algorithm decides whether some model in the given class satisfies the input sequent. A model satisfies $\Gamma\Rightarrow\varphi$ when some premise is not valid in it or the conclusion is valid in it; validity in a model quantifies over all assignments to the free value variables. In $\mathcal M_{\mathrm{fin}}$ all endogenous ranges have one common finite size, unbounded across models; in $\mathcal M$ they may be countably infinite.

## Proof obligations

The reduction takes as input finitely many triples $(U_i,V_i,W_i)$ of subsets of a finite list of jointly distributed random variables ($0\le i\le\ell$, with the three sets pairwise disjoint for each $i$). It must turn failure of the implication from the conditional independences indexed by $1,\ldots,\ell$ to the one indexed by $0$ into existence of a model satisfying a finite sequent, and conversely. The two cases to treat are finite supports of unbounded size and discrete supports that may be countably infinite. The target model classes are respectively $\mathcal M_{\mathrm{fin}}$ and $\mathcal M$.

Ibeling, Icard and Mossé start with Li’s conditional independence implication problem. Their equation (4), in the purely observational language, is

$$
\mathbf P(x\land y\mid z)\approx\mathbf P(x\mid z)\,\mathbf P(y\mid z).
$$

Here $x,y,z$ denote conjunctions assigning free value variables to the random variables in $U_i,V_i,W_i$, respectively. The source puts the expressions for the premises on the left of an entailment and the expression for the conclusion on the right. The causal language also admits observational events, using the empty intervention.

An expansion must specify which sequent is the satisfiability instance, the two directions of its correctness under separate universal closure of each formula, and the treatment of conditioning events of probability zero. It must account for the common finite range cardinality in the finite case and for the discrete version of the implication problem in the unrestricted case.

## Depends on

- [Satisfiability of finite sequents with free value variables](finite-sequent-satisfiability.md)
- [Evaluation on finite ranges](finite-range-evaluation.md)
- [Conflicting intervention descriptions in the causal language](conflicting-intervention-descriptions.md)
- [Summation over countably infinite value ranges](countably-infinite-range-sums.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Conditional independence for a finite weight](../../../Probability/random-fields/conditional-independence-on-finite-configuration/cond-indep.md)
- [Li’s undecidability theorem for conditional independence implication](../../../InformationTheory/information-inequalities/undecidability-of-information-inequalities/conditional-independence-implication-is-undecidable.md)

## Sources

- D. Ibeling, T. Icard and M. Mossé, [On probabilistic and causal reasoning with summation operators](https://doi.org/10.1093/logcom/exae068), *Journal of Logic and Computation* **35** (2025), no. 8, exae068; [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §1, Theorem 1, (3)–(4) and the following paragraph; §2.2.2, Definitions 8–11; §3, Theorem 2.
- C. T. Li, [Undecidability of network coding, conditional information inequalities, and conditional independence implication](https://doi.org/10.1109/TIT.2023.3247570), *IEEE Transactions on Information Theory* **69** (2023), no. 6, 3493–3510; [arXiv:2205.11461v3](https://arxiv.org/abs/2205.11461v3), Theorem 3 and footnote 1.
