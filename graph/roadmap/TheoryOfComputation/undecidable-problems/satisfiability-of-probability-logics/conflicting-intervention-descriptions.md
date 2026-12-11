# Conflicting intervention descriptions

An intervention description can conjoin several assignments. To evaluate a base formula $[\alpha]\delta$ by replacing structural equations, $\alpha$ must specify one value for each variable it targets. In particular, $[X=c_1\land X=c_2]\delta$ describes a single intervention if the two constants denote the same value of $X$. The case in question is when they denote **different** values. The same compatibility condition concerns range variables after the range-variable assignment is fixed.

An expansion must identify a source-backed treatment of such conflicting descriptions for causal formulas. The compatible case uses the tuple of assigned values in Definition 3; this obligation assigns no truth value to the conflicting case.

## Depends on

- [The syntax of intervention descriptions](probability-languages-with-value-variables.md)
- [Structural equations and interventions in closed-world models](closed-world-models-and-range-classes.md)

## Proof depends on

None.

## Sources

- D. Ibeling, T. Icard and M. Mossé, [On probabilistic and causal reasoning with summation operators](https://doi.org/10.1093/logcom/exae068), *Journal of Logic and Computation* **35** (2025), no. 8, exae068; [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §2.1.2 (intervention grammar), §2.2.1, Definitions 3–4, and §2.2.2, Definitions 6–7.
