# Coverability is undecidable for branch-well-structured transition systems

Coverability from the distinguished initial state is undecidable, even for globally well-quasi-ordered, strongly monotone systems with computable successors.

**Branch-WSTS.** An *ordered labeled transition system* $\mathcal S=(X,\Sigma,\to,\le,x_0)$ has a set $X$ of states, labeled transitions, a quasi-order $\le$ on $X$ and an initial state $x_0$. It is *branch-wqo* if, along every run from $x_0$, the set of visited states, with its restricted order, is well-quasi-ordered by $\le$, and *branch-monotone* if for all states $x, x'$ and all label words $\sigma\in\Sigma^*$, whenever $x\xrightarrow{\sigma}x'$ (a run reading $\sigma$) with $x\le x'$, there is $y$ with $x'\xrightarrow{\sigma}y$ and $x'\le y$ (Definition 3.5). A *branch-WSTS* is a finitely branching, branch-monotone, branch-wqo system; every finitely branching, globally well-quasi-ordered system with strong monotony that preserves transition labels is one (Definition 3.8). It is *branch-effective* if $\le$ and $\to$ are decidable and the finite set of successors of each state is computable. For a system with initial state $x_0$, the *coverability problem* ($x_0$-coverability) asks, given a state $y$, whether some state $x$ reachable from $x_0$ satisfies $y\le x$ (Definition 2.5).

**Theorem (Bollig, Finkel and Suresh).** Coverability is undecidable for branch-effective branch-WSTS, even if the system is strongly monotone and $\le$ is a well-quasi-order (Theorem 5.2 of the source). Instances are effective descriptions of the system: the order and labelled transition relation are decidable, the finite successor set can be computed, and the initial and target states are supplied. Undecidability holds with the initial and target states fixed as $(0,0)$ and $(1,1)$ in the construction.

## Depends on

- [Well-structured transition systems](well-structured-transition-systems.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [A family of strongly monotone systems on pairs of naturals whose coverability encodes halting](strongly-monotone-systems-encoding-halting.md)

## Proof depends on

- [Halting is undecidable](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Proof sketch

Given a machine, construct its two-successor system on $\mathbb N^2$. An input to the ordinary halting problem can be written into a machine that begins on a blank tape. A coverability solver would decide whether $(1,1)$ is coverable from $(0,0)$ in this system and therefore whether the machine halts. Computable successors alone are not an effective predecessor basis; the stronger hypothesis in the [positive coverability result](coverability-is-decidable-for-well-structured.md) is not assumed here.

## Sources

- B. Bollig, A. Finkel and A. Suresh, "Branch-well-structured transition systems and extensions", *Logical Methods in Computer Science* 20(2), paper 12, 2024, doi:[10.46298/lmcs-20(2:12)2024](https://doi.org/10.46298/lmcs-20(2:12)2024); read in arXiv:2211.15913v4 ([arXiv](https://arxiv.org/abs/2211.15913v4)): Definitions 3.1, 3.5, 3.8 and 3.12 (branch-wqo, branch-monotony, branch-WSTS and branch-effectiveness), Definition 2.5 and Theorem 5.2 with its proof.
