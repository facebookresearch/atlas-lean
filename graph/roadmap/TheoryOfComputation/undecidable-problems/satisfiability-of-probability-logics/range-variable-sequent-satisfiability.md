# Satisfiability of sequents with free range variables

Fix one of the [two languages with summation](probability-and-causal-languages-with-summation.md) and a class of [closed-world models](closed-world-models.md). In a model $M$, an assignment gives each free range variable of $V$ a value in $D_V$. Constants take their interpretations in $M$. A base atom $V=d$ tests the value of $V$ against the value of $d$; $[\alpha]\delta$ tests $\delta$ after intervention $\alpha$. Write $P$ for event probabilities at the given assignment.

Terms take values in $\mathbb R\cup\{-\infty,+\infty,\bot\}$. Value symbols denote their positive integer values. A conditional probability $\mathbf P(\delta\mid\delta')$ denotes $P(\delta\wedge\delta')/P(\delta')$ when $P(\delta')>0$ and $\bot$ otherwise. Arithmetic uses the extended real operations with $0\cdot(\pm\infty)=0$ and $+\infty+(-\infty)=0$ in either order. Any operand or summand equal to $\bot$ gives $\bot$.

The sum $\sum_{v_i}t$ ranges over $D_V$, evaluating $t$ with $v_i$ set to each value in increasing order. In the absence of $\bot$, use the limit of the partial sums when it exists, including either infinite limit. For any remaining sums, fix a rule assigning them values in the term domain as a parameter; Definition 8 specifies no further case.

Symbol equality compares values. The comparison $t\succsim t'$ holds precisely when neither term denotes $\bot$ and the first value is at least the second. Negation and conjunction have their classical truth tables.

Write $M\models\psi$ when $\psi$ holds for **every** assignment to its free range variables. For a finite set of formulas $\Gamma$ and a formula $\varphi$, the model satisfies the sequent $\Gamma\Rightarrow\varphi$ exactly when

$$
(\exists\gamma\in\Gamma,\ M\not\models\gamma)\quad\text{or}\quad M\models\varphi.
$$

The sequent is satisfiable if some model in the chosen class satisfies it. In particular, with no premises it asks for a model validating the conclusion, not just an assignment making it true.

## Depends on

- [Probability and causal languages with summation](probability-and-causal-languages-with-summation.md)
- [Closed-world models for probability logic with summation](closed-world-models.md)

## Sources

- D. Ibeling, T. Icard and M. Mossé, “On probabilistic and causal reasoning with summation operators”, *Journal of Logic and Computation* 35 (2025), no. 8, exae068; read in [arXiv:2405.03069v2](https://arxiv.org/abs/2405.03069v2), §2.2.2, Definitions 7–11. The parameter for any remaining sums is a convention here, not a rule given in Definition 8.
