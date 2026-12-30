# Undecidability of coverability from a given state for cover-WSTS

Let $(X,\Sigma,\to,\le,x_0)$ be a finitely branching ordered labelled transition system with a well-quasi-order on $X$. Write $\to$ for a step with any label and $\to^*$ for zero or more steps. The cover of $x_0$ is

$$
\mathrm{Cover}(x_0)=\{y\in X:\text{ there exists }z\in X\text{ with }x_0\to^*z\text{ and }y\le z\}.
$$

The system is a *cover-WSTS* if it is *cover-monotone*: for each $y_1\in\mathrm{Cover}(x_0)$ and each step $x_1\to x_2$ with $x_1\le y_1$, there exists $y_2$ such that $y_1\to^*y_2$ and $x_2\le y_2$.

Given a cover-WSTS and states $s,t\in X$, it is undecidable whether $s\to^*u$ for some $u\ge t$. Here $s$ is part of the query and need not equal the distinguished state $x_0$ that determines the cover-monotony condition.

## Depends on

- [Ordered labelled transition systems with an initial state](branch-wsts.md)
- [Transition systems and well-quasi-orders](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/wsts.md)
- [Finite branching](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/finitely-branching.md)
- [Covering](../../../../ComputerScience/concurrent-systems-and-protocols/well-structured-transition-systems/can-cover.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of two-counter machines and undecidability of their halting problem](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Dickson's lemma for finite products](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/dickson-s-lemma.md)

## Expansion

- The cover-WSTS simulation of counter machines with a distinguished sink and a separate starting state for the coverability query.

## Sources

- B. Bollig, A. Finkel and A. Suresh, "Branch-well-structured transition systems and extensions", *Logical Methods in Computer Science* 20(2), paper 12, 2024; [arXiv:2211.15913v4](https://arxiv.org/abs/2211.15913v4), Definitions 5.3, 5.6 and 5.8 and Theorem 5.10.
