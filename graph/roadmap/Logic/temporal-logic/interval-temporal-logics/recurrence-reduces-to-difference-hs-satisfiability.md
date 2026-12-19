# Recurrence of two-counter machines reduces to satisfiability of difference HS

For each of the Allen relations A, L, O and their inverses, recurrence of nondeterministic two-counter machines reduces in polynomial time to satisfiability of the fragment of difference HS with constrained modalities for that relation.

**Setting.** Over a linear order, an interval is $[x, y]$ with $x \le y$ (point intervals included), and the source's Allen relations (Table 1) are: $[x,y]\,A\,[v,z]$ iff $y = v$ (meets); $L$ iff $y < v$ (before); $B$ iff $x = v$ and $z < y$ (started-by); $E$ iff $y = z$ and $x < v$ (finished-by); $D$ iff $x < v$ and $z < y$ (contains); $O$ iff $x < v < y < z$ (overlaps); and $\overline{X}$ is the inverse of $X$. Halpern and Shoham's logic HS has an existential modality $\langle X\rangle$ for each $X \in \{A, L, B, E, D, O, \overline{A}, \overline{L}, \overline{B}, \overline{E}, \overline{D}, \overline{O}\}$. Under the trace-based semantics, formulas are evaluated on the finite intervals of the infinite paths (traces) of a finite [Kripke structure](../temporal-specification/kripke-structures-with-initial-states.md), with a homogeneous valuation (a proposition holds on an interval when it holds at all its positions). *Difference HS* (DHS) adds, for every relation $X$, constrained modalities $\langle X\rangle_{\Delta \sim c}$ with $\sim \in \{<, \le, =, >, \ge\}$ and $c \in \mathbb{Z}$ given in binary: $I \models \langle X\rangle_{\Delta \sim c}\varphi$ if some interval $J$ with $I\, X\, J$ and $|J| - |I| \sim c$ satisfies $\varphi$, where $|[i, j]| = j - i + 1$. $\mathrm{DHS}_X$ is the fragment with constrained modalities for the relation $X$ only. For a finite set $\mathrm{AP}$ of propositions, a trace $w$ (an infinite word over $2^{\mathrm{AP}}$) satisfies $\varphi$ if $\varphi$ holds at its initial interval $[0, 0]$. Model checking asks, for a finite Kripke structure $K$ with a left-total transition relation and an initial state, and a formula $\varphi$, whether every trace of an infinite path of $K$ from its initial state satisfies $\varphi$; satisfiability asks whether some trace over $\mathrm{AP}$ satisfies $\varphi$.

A *non-deterministic Minsky two-counter machine* is a tuple $M = (Q, \Delta, \delta_{\mathit{init}}, \delta_{\mathit{rec}})$ with a finite set $Q$ of locations, a transition relation $\Delta \subseteq Q \times (\{\mathsf{inc}, \mathsf{dec}, \mathsf{if\_zero}\} \times \{1, 2\}) \times Q$, and two designated transitions $\delta_{\mathit{init}}, \delta_{\mathit{rec}} \in \Delta$. A configuration $(\delta, \nu)$ is a transition with a valuation $\nu : \{1, 2\} \to \mathbb N$ of the counters; a *computation* is an infinite sequence of configurations $((q_i, (\mathit{op}_i, c_i), q_{i+1}), \nu_i)_{i \ge 0}$ in which $\nu_{i+1}(3 - c_i) = \nu_i(3 - c_i)$, and $\nu_{i+1}(c_i)$ is $\nu_i(c_i) + 1$ if $\mathit{op}_i = \mathsf{inc}$, $\nu_i(c_i) - 1$ if $\mathit{op}_i = \mathsf{dec}$, and $\nu_{i+1}(c_i) = \nu_i(c_i) = 0$ if $\mathit{op}_i = \mathsf{if\_zero}$. A *recurrent computation* starts at $(\delta_{\mathit{init}}, \nu_0)$ with $\nu_0 = 0$ and visits $\delta_{\mathit{rec}}$ infinitely often.

**Lemma (Bozzelli and Peron).** Let $X \in \{A, L, O, \overline{A}, \overline{L}, \overline{O}\}$. For every non-deterministic Minsky two-counter machine $M$ one can construct, in polynomial time, a $\mathrm{DHS}_X$ formula $\varphi_{X,M}$ whose constraints use only the constant $0$, and for $X \in \{A, O, \overline{A}, \overline{O}\}$ only the constraint $\ge 0$, such that $\varphi_{X,M}$ is satisfiable if and only if $M$ has a recurrent computation.

## Depends on

- [Kripke structures with initial states](../temporal-specification/kripke-structures-with-initial-states.md)

## Proof depends on

None.

## Proof sketch

Recurrent computations are first characterized by well-formed sequences encoding the transitions and counter values along a trace (Lemma 4.2 of arXiv:2206.13920v2). Constrained modalities with constant $0$ compare the lengths of the intervals that encode consecutive counter values, so that the formula forces the increments, decrements and zero tests; the source gives the constructions for $L$, $A$ and $O$ and states that the inverse relations are similar.

## Sources

- Laura Bozzelli and Adriano Peron, "A quantitative extension of interval temporal logic over infinite words", in *29th International Symposium on Temporal Representation and Reasoning (TIME 2022)*, LIPIcs 247, 11:1–11:16, 2022, doi:[10.4230/LIPIcs.TIME.2022.11](https://doi.org/10.4230/LIPIcs.TIME.2022.11). Numbering of arXiv:2206.13920v2: Section 4 (Theorem 4.1 and its proof, Lemma 4.2), the definition of non-deterministic Minsky two-counter machines and their recurrence problem, the reduction for $\mathrm{DHS}_L$, and the reductions for $\mathrm{DHS}_A$ and $\mathrm{DHS}_O$ in the appendix.
