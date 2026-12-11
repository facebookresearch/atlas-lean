# Evaluation of probability formulas on finite ranges

Fix a model $M\in\mathcal M_{\mathrm{fin}}$ and a partial range-variable assignment $\iota$ whose domain contains the free variables of the expression being evaluated. It sends each variable $v$ in its domain to a member of $\operatorname{Val}(V)$ for its sort $V$. A value constant denotes its interpretation in $M$, and a range variable in the domain of $\iota$ denotes its assigned value. As numerical terms both denote those positive integers.

For causal formulas the clauses below apply when, at each assignment used in the evaluation (including under a summation), every intervention description denotes a single compatible intervention. In a base event, $V=d$ selects the interpreted value of $d$; under $[\alpha]$ the event is evaluated after replacing the equations targeted by $\alpha$. [Conflicting intervention descriptions](conflicting-intervention-descriptions.md) are a separate obligation.

Let $P_M(\delta)$ be the probability of the base event $\delta$ under this assignment. The denotation of $\mathbf P(\delta\mid\delta')$ is $P_M(\delta\land\delta')/P_M(\delta')$ if the denominator is nonzero, and the undefined value $\bot$ otherwise. Addition, multiplication and unary minus act on the denotations, with $\bot$ propagated. The denotation of $\sum_v t$ for $v\in R_V$ is the finite sum of the denotations of $t$ under $\iota[v\mapsto n]$, one for each $n\in\operatorname{Val}(V)$, not one for each symbol naming $n$. A single $\bot$ summand makes the sum $\bot$.

A same-sort equality $d\equiv d'$ tests equality of denotations. A comparison $t\succsim t'$ is true exactly when neither denotation is $\bot$ and the first is at least the second. Conjunction and negation have their ordinary truth conditions: a comparison involving a null conditioning event is false, and its negation is true.

## Depends on

- [Probability languages with value variables and summation](probability-languages-with-value-variables.md)
- [Closed-world causal models and their range classes](closed-world-models-and-range-classes.md)

## Proof depends on

None.

## Sources

- D. Ibeling, T. Icard and M. Mossé, [On probabilistic and causal reasoning with summation operators](https://doi.org/10.1093/logcom/exae068), *Journal of Logic and Computation* **35** (2025), no. 8, exae068; [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §2.2.1, Definition 3 (interventions), and §2.2.2, Definitions 7–8 and footnote 4 (partial assignments and their updates), restricted to the finite-range class of Definition 10.
