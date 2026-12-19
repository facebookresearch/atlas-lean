# Halting of two-counter machines reduces to satisfiability of counting CTL with diagonal constraints

For every two-counter machine one can effectively construct a formula of counting CTL with diagonal constraints that is satisfiable exactly when the machine halts.

A *two-counter machine* $M$ has counters $C$ and $D$ over $\mathbb N$ and instructions $I_1, \ldots, I_n$; each $I_i$ is an increment $\langle X{+}{+}, j \rangle$, a decrement $\langle \mathtt{if}\ X = 0\ \mathtt{then}\ j\ \mathtt{else}\ X{-}{-}, k \rangle$, or $\langle \mathtt{halt} \rangle$, where $X$ stands for $C$ or $D$. Started at $I_1$ with both counters $0$, $M$ *halts* if its computation reaches the halting instruction.

**Lemma (Laroussinie, Meyer and Petonnet).** For every two-counter machine $M$ one can effectively construct a [CCTL$_{\pm 1}$](counting-ctl.md) formula $\Phi_M$ that is satisfiable in a finite total Kripke structure if and only if $M$ halts.

## Depends on

- [Counting CTL](counting-ctl.md)

## Proof depends on

None.

## Proof sketch

Use instruction labels $q_1,\ldots,q_n$ and operation labels $C^+,C^-,C_0,D^+,D^-,D_0,\mathit{halt}$. Require $q_1$ at the evaluation state; the published list of conjuncts leaves this initial condition implicit. At every reachable state require a unique instruction label and a unique operation label. Ordinary universal next-time formulas require every immediate successor to follow the indicated instruction and chosen operation.

At a position on a path, the counter $X$ is the difference between the occurrences of $X^+$ and $X^-$ in the prefix strictly before that position. The guarded always-formula with condition $\sharp X^+-\sharp X^->0$ forbids the zero branch there, and the one with condition $\sharp X^+-\sharp X^-=0$ forbids a decrement there. Since the counters start at zero, induction shows that neither counter becomes negative and that every path up to its halt label is a valid computation. The formula $\mathsf{AF}\,\mathit{halt}$ requires an eventual halt on every path.

The formula constrains paths, not the number of successors of a state. A halting computation has a finite path model with a self-loop at its final state, making the transition relation total. Conversely a path from any satisfying state gives a halting computation. Each counting condition is a single comparison with coefficients $+1,-1$; ordinary Boolean connectives outside the constraints are allowed.

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, "Counting CTL", *Logical Methods in Computer Science* 9(1), 2013, paper 3, <https://doi.org/10.2168/LMCS-9(1:3)2013>; numbers from arXiv:1211.4651v4, <https://arxiv.org/abs/1211.4651v4>: the two-counter machines of the proof of Theorem 4.12, Definition 2.1 for finite total structures, Definition 2.3 for the counting prefix, and Theorem 5.1 with its proof and the initial-state convention made explicit above.
