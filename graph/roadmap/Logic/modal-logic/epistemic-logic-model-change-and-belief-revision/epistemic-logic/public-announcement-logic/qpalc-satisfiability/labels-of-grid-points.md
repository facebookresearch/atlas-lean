# Grid points and their coordinate labels

Let $M=(S,\sim,V)$ be a model for the agents $h,v,s$ with equivalence relations $\sim_h,\sim_v,\sim_s$. Fix a state $w$ satisfying the grid formula for a finite set of Wang tiles with a designated tile. Use the version of the formula specified in the application, with the same position atoms in both versions of the colour clause. The letters $\mathsf{north},\mathsf{south},\mathsf{east},\mathsf{west}$ are the position atoms of that formula. A **grid point** is an equivalence class for $\sim_s$.

For grid points $X,Y$, a north step from $X$ to $Y$ means that some state in $X$ satisfying $\mathsf{north}$ is related by $\sim_v$ to a state in $Y$ satisfying $\mathsf{south}$. A right step uses $\mathsf{east}$ in $X$, $\sim_h$ and $\mathsf{west}$ in $Y$ instead.

Assign labels in $\mathbb N^2$, starting at zero, by the following inductive rules:

- Give the class of $w$ the label $(0,0)$.
- From a label $(i,j)$ of $X$, pass $(i,j+1)$ to $Y$ along a north step.
- From a label $(i,j)$ of $X$, pass $(i+1,j)$ to $Y$ along a right step.

The labels form a relation, not a requirement that a grid point have a unique coordinate. These are the initial rules, before the extra rule in the proof of Theorem 1.

## Depends on

- [Quantified public announcement logics with common knowledge](../quantified-announcement-logics-with-common.md), for the pointed model and truth at a state.
- [The grid formula of a set of tiles with a designated tile](grid-formula.md), for the position atoms and the starting hypothesis. The labelling rules use neither reading of the colour constraint to choose a step.
- [Equivalence relation](../../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md), for the classes of the square agent.

## Proof depends on

None; this is a definition.

## Sources

- R. Galimullin and L. B. Kuijer, [*Satisfiability of Arbitrary Public Announcement Logic with Common Knowledge is Σ¹₁-hard*](https://arxiv.org/pdf/2307.05060v1), TARK 2023, *Electronic Proceedings in Theoretical Computer Science* **379** (2023), 260–271, arXiv:2307.05060v1, §2, Definitions 2.1–2.3; §3.1, proof of Lemma 2, the three labelling rules and the observation immediately after them; §3.2, start of the proof of Theorem 1 for the distinction between the two labellings.
