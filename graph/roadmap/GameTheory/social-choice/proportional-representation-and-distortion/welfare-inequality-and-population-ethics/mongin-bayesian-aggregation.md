# Mongin's consistent Bayesian aggregation impossibility

Take all acts that assign a lottery over consequences to each state. If individuals and society are subjective expected utility maximizers on these acts, the individuals' beliefs are not all equal and their utilities are linearly independent modulo constants, then social preferences cannot respect the strong Pareto principle.

**Setting.** Acts are maps $f:S\to X$ from a set of states to a set of consequences in a Savage-type framework. Individuals $i=1,\dots,n$, $n\ge 2$, and society $i=0$ have subjective expected utility preferences represented by

$$
V_i(f)=\int_S u_i(f(s))\,dp_i(s),
$$

with bounded nonconstant utilities $u_i:X\to\mathbb{R}$ and probabilities $p_i$ on $S$. Strong Pareto: if $V_i(f)\ge V_i(g)$ for all $i\ge 1$ then $V_0(f)\ge V_0(g)$, strictly if moreover some inequality is strict.

**Theorem (finite lottery-act version of the Bayesian aggregation obstruction).** Let the state and consequence sets be finite and admit all acts assigning an arbitrary consequence lottery to each state. Suppose the classes of $u_1,\dots,u_n$ in the vector space of consequence utilities modulo constants are linearly independent, and at least two individual probabilities differ. Then no social subjective expected utility on these acts satisfies strong Pareto.

**Conventions.** Lottery acts are needed: with two states, beliefs $(0.9,0.1)$ and $(0.8,0.2)$ and utilities $(0,1,2)$ and $(0,1,3)$ on three consequences, both individuals rank the deterministic acts in the same way, first by the consequence in the first state and then by that in the second. The independence hypothesis means that no nontrivial linear combination of the $u_i$ is constant. Different beliefs together with different tastes are not enough: for four individuals with beliefs $p,q$ and utilities $u,v$ in all four combinations, $u+v$ not constant, $\sum_iV_i$ is twice the expected utility of $u+v$ under the belief $(p+q)/2$, and this satisfies strong Pareto. If all probabilities coincide, Harsanyi-type aggregation with positive weights on utilities and the common probability satisfies strong Pareto; if all utilities coincide up to positive affine transforms, linear pooling of probabilities with positive weights does.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Use Pareto indifference and the expected utility forms to show that the social evaluation is an affine combination of individual evaluations, $V_0=\sum_i a_iV_i+b$.
- Subtract from every utility its mean over the consequences, which changes each $V_i$ by a constant only. Then evaluate on simple acts to obtain the identity of measures $p_0\otimes u_0=\sum_i a_i\,p_i\otimes u_i$ on events times consequences.
- Linear independence of the $u_i$ modulo constants forces $p_i=p_0$ whenever $a_i\neq 0$, while strong Pareto forces every $a_i>0$, contradicting distinct beliefs.

## Sources

- Mongin, P. (1995). [Consistent Bayesian Aggregation](https://doi.org/10.1006/jeth.1995.1044). Journal of Economic Theory 66, 313-351.
