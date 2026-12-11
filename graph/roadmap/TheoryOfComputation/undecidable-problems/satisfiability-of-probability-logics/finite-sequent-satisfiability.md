# Satisfiability of finite sequents with free value variables

Fix a probability or causal language $\mathcal L$, a class $\mathcal C$ of closed-world models and its assignment-level truth relation $M,\iota\models\psi$. A formula $\psi$ is **valid in $M$**, written $M\models\psi$, if it holds for every assignment $\iota$ of values to its free range variables. For instance, the formula $\mathbf P(V=v)>0$ is valid in $M$ exactly when each value in $\operatorname{Val}(V)$ has positive probability.

Given a finite set $\Gamma$ of formulas and a formula $\varphi$, the model $M$ **satisfies the sequent** $\Gamma\Rightarrow\varphi$ if some $\gamma\in\Gamma$ is not valid in $M$, or $\varphi$ is valid in $M$. Thus free variables are universally interpreted in each formula separately, not by a single universal closure of a material implication. For $\Gamma=\varnothing$, satisfaction is validity of $\varphi$ in $M$.

The problem $\mathsf{SAT}_{\mathcal L}$ over $\mathcal C$ asks whether **some** $M\in\mathcal C$ satisfies the input sequent. Entailment $\Gamma\models\varphi$ over $\mathcal C$ instead requires **every** $M\in\mathcal C$ to satisfy it.

## Depends on

- [Probability languages with value variables and summation](probability-languages-with-value-variables.md)
- [Closed-world causal models and their range classes](closed-world-models-and-range-classes.md)

## Proof depends on

None.

## Sources

- D. Ibeling, T. Icard and M. Mossé, [On probabilistic and causal reasoning with summation operators](https://doi.org/10.1093/logcom/exae068), *Journal of Logic and Computation* **35** (2025), no. 8, exae068; [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §1 (universal reading of free variables), §2.2.2, Definitions 9 and 11, and §2.2.3 (free and bound range variables).
