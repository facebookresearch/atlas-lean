# Counting CTL

Counting CTL extends CTL with until modalities constrained by linear conditions on how many states along the path, before the target state, satisfy given subformulas.

**Definition.** Over a type of atoms, [formulas](formula.md) and [constraints](constraint.md) are defined by mutual recursion:

$$
\varphi, \psi ::= p \mid \varphi \wedge \psi \mid \neg\varphi \mid \mathsf E\varphi\,\mathsf U_{[C]}\,\psi \mid \mathsf A\varphi\,\mathsf U_{[C]}\,\psi, \qquad C, D ::= \Big(\sum_{i=1}^m \alpha_i \cdot \sharp\varphi_i\Big) \sim k \mid \neg C \mid C \wedge D,
$$

with $p$ an atom, a finite list of integer coefficients $\alpha_i$ and formulas $\varphi_i$, ${\sim} \in \{<, \le, =, \ge, >\}$ and $k \in \mathbb Z$.

Let $M$ be a [Kripke structure](../temporal-specification/kripke-structures-with-initial-states.md) with finitely many states and a total transition relation; its initial states play no role. Given a satisfaction relation $\models$ and an infinite run $\rho = \rho(0)\rho(1)\cdots$ of $M$:

- the [count](prefix-count.md) of $\varphi$ in the prefix of length $n$ is the number of positions $j < n$ with $\rho(j) \models \varphi$, repeated visits included;
- a [constraint holds](holds.md) at $n$ when, with each $\sharp\varphi_i$ replaced by that count, the comparison holds, $\neg$ and $\wedge$ being read as usual;
- the [constrained until](until-on-run.md) $\varphi\,\mathsf U_{[C]}\,\psi$ holds on $\rho$ when there is $i \ge 0$ with $\rho(i) \models \psi$, $C$ holding at $i$ (over the empty prefix when $i = 0$) and $\rho(j) \models \varphi$ for every $j < i$.

*Counting CTL* is a [semantics](semantics.md): a satisfaction relation, defined from the transitions and the labelling, that on every such $M$ obeys the [satisfaction laws](satisfaction-laws.md). An atom holds at a state $q$ iff it labels $q$, $\wedge$ and $\neg$ are Boolean, $\mathsf E\varphi\,\mathsf U_{[C]}\,\psi$ holds at $q$ iff some infinite run from $q$ satisfies the constrained until, and $\mathsf A\varphi\,\mathsf U_{[C]}\,\psi$ iff every infinite run from $q$ does.

The logics are the [fragments](in-fragment.md) that restrict every constraint, at any depth and inside counted formulas too ([constraint fragments](constraint-in-fragment.md)), by [coefficient variant](coefficients.md):

- *CCTL*: coefficients and constants $\ge 0$;
- *CCTL$_1$*: every coefficient equal to $1$, constants $\ge 0$;
- *CCTL$_\pm$*: any integer coefficients and constants;
- *CCTL$_{\pm 1}$*: coefficients $-1$ or $1$, any constant;

with no $\neg$ or $\wedge$ of constraints. Allowing them gives the corresponding CCTL$_\wedge$ variant, CCTL$_\wedge$, CCTL$_{\wedge 1}$, CCTL$_{\wedge\pm}$ and CCTL$_{\wedge\pm 1}$. Integers are represented in [binary](binary-encoding.md), by a sign and their binary digits. The [model-checking problem](model-checking.md) asks, given such an $M$, a state $q$ and a formula $\Phi$ of the fragment, whether $q \models \Phi$; a formula $\Phi$ of the fragment is [satisfiable](satisfiable.md) when some state of some finite Kripke structure with a total transition relation satisfies it.

## Remarks

The source's claims beyond the statement above.

- "We make use of the standard abbreviations $\vee$, $\Rightarrow$, $\Leftrightarrow$, $\bot$, $\top$, as well as the additional modalities $\mathsf{EF}_{[C]}\,\varphi = \mathsf E\top\mathsf U_{[C]}\,\varphi$, $\mathsf{AF}_{[C]}\,\varphi = \mathsf A\top\mathsf U_{[C]}\,\varphi$, and their duals $\mathsf{AG}_{[C]}\,\varphi = \neg\mathsf{EF}_{[C]}\,\neg\varphi$ and $\mathsf{EG}_{[C]}\,\varphi = \neg\mathsf{AF}_{[C]}\,\neg\varphi$." (after Definition 2.2).
- "For example, $\mathsf{EF}_{[\sharp P + \sharp P' = 10]}\,P''$ belongs to $\mathrm{CCTL}_1$." (after Definition 2.2).
- "The model-checking problem for $\mathrm{CCTL}_{\pm 1}$ is P-complete." (Theorem 4.4).
- "The model-checking problem for CCTL, $\mathrm{CCTL}_{\wedge 1}$, $\mathrm{CCTL}_{\wedge}$ is $\Delta^{\mathrm P}_2$-complete." (Corollary 4.11).
- "The satisfiability problems for logics ranging from $\mathrm{CCTL}_1$ to $\mathrm{CCTL}_\wedge$ are 2-EXPTIME-complete." (Theorem 5.2).

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, "Counting CTL", *Logical Methods in Computer Science* 9(1), 2013, paper 3, <https://doi.org/10.2168/LMCS-9(1:3)2013>; numbers from arXiv:1211.4651v4, <https://arxiv.org/abs/1211.4651v4>: Definitions 2.1 to 2.3, Theorem 4.4, Corollary 4.11 and Theorem 5.2.
