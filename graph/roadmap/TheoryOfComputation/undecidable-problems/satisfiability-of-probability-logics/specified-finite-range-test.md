# The satisfiability test for a choice of finite value ranges

The finite-range enumeration in the proof of Theorem 4 of Ibeling, Icard and Mossé calls for a test on a sequent $\Gamma\Rightarrow\varphi$ after choosing possible finite ranges for the random variables occurring in it. The choices are actual subsets of the positive integers, of one common size $N$, and the constants occurring in the sequent must be interpreted in those sets. Value symbols are allowed as numerical terms as well as in event formulas.

For comparison, the paper’s bounded language $\mathcal L_*(N)$ has $N$ constant symbols for each endogenous variable, while $\mathcal M_N$ specifies a cardinality. The proof of Theorem 3 treats free variables by expanding over assignments and treats summation over finite ranges by writing out the summands. Its causal test uses complete descriptions of the outcomes of interventions on the variables in the formula.

An expansion should identify a uniform decision procedure for the *specified ranges* case used by the enumeration, including how it handles the interpretations of the finitely many symbols in the input sequent. The model is required to satisfy the sequent; it is not required to validate each premise.

## Depends on

- [Satisfiability of finite sequents with free value variables](finite-sequent-satisfiability.md)
- [Evaluation on finite ranges](finite-range-evaluation.md)
- [Conflicting intervention descriptions in the causal language](conflicting-intervention-descriptions.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- D. Ibeling, T. Icard and M. Mossé, [On probabilistic and causal reasoning with summation operators](https://doi.org/10.1093/logcom/exae068), *Journal of Logic and Computation* **35** (2025), no. 8, exae068; [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §§2.1.2–2.1.3, §2.2.2, Definitions 8–11, and §3, Definition 18, Lemma 1 and the proofs of Theorems 3–4.
