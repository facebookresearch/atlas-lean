# First-heavy refinement with residual attempts

Fix $n\ge0$, a measure $P$ on $\mathbb R^n$ and a [cell](../cell.md) $Q$ of the [uniform-cube model](../models/dyadic-cell-localization-model.md). Write $\ell(C)$ for the level of a cell $C$, and identify $C$ with its [carrier](../carrier.md). For a measure $\mu$ and a set $E$, $\mu(\,\cdot\mid E)=\mu(E)^{-1}\mu(\,\cdot\cap E)$ is the conditional measure; it is the zero measure when $\mu(E)$ is $0$ or $\infty$.

**First-heavy cells and residuals.** A cell $R$ is a descendant of a cell $C$ if $\ell(R)\ge\ell(C)$ and $R\subseteq C$. For a measure $\mu$ and a cell $C$, a cell $R$ is heavy for $\mu$ from $C$ (see [Heavy](../heavy.md)) if it is a descendant of $C$ with $\ell(R)>\ell(C)$, that is, a [strict descendant](../strict-descendant.md), and

$$
\mu(R)>2^{-n(\ell(R)-\ell(C))/2},
$$

the [heavy threshold](../heavy-threshold.md) at the level increment, with the mass $\mu(R)$ read as a real number (an infinite mass reads as $0$). It is first-heavy for $\mu$ from $C$ (see [First Heavy](../first-heavy.md)) if it is heavy and every heavy cell of which $R$ is a descendant is $R$ itself. The residual of $C$ for $\mu$ is $C$ minus the union of all cells that are first-heavy for $\mu$ from $C$.

**Letters, branches and attempt letters.** A letter is either a cell or the residual symbol $\bot$, and a log is a finite sequence of letters. The logs form a countable set, which carries the discrete σ-algebra. For $\mu$ and $C$, the branch of $\bot$ is the residual of $C$ for $\mu$, and the branch of a cell $R$ is $R$ if $R$ is first-heavy for $\mu$ from $C$ and $\varnothing$ otherwise. The attempt letter of a point $z$ for $\mu$ and $C$ is a cell that is first-heavy for $\mu$ from $C$ and contains $z$, if there is one (one such cell, fixed by a choice), and $\bot$ otherwise.

**States.** A state consists of a current cell, an event and a flag saying whether it has stopped. A letter leaves a stopped state unchanged. To an unstopped state with current cell $C$ and event $E$, a letter $a$ applies as follows. Let $\mu=P(\,\cdot\mid E)$ and let $B$ be the branch of $a$ for $\mu$ and $C$. The new current cell is $a$ if $a$ is a cell and $C$ if $a=\bot$, the new event is $E\cap B$, and the new state is stopped exactly when $a=\bot$ and $\mu(B)\ge1/2$. The state of a log $h$ comes from applying its letters in order to the unstopped state with current cell $Q$ and event $Q$; write $Q_h$ for its current cell and $E_h$ for its event.

**Runs, attempts and terminal logs.** At a point $z$, the log after $N$ attempts is defined by recursion: $h_0(z)$ is the empty log; $h_{N+1}(z)=h_N(z)$ if the state of $h_N(z)$ has stopped; otherwise, $h_{N+1}(z)$ is $h_N(z)$ followed by the attempt letter of $z$ for $P(\,\cdot\mid E_{h_N(z)})$ and $Q_{h_N(z)}$. The procedure terminates at $z$ if the state of $h_N(z)$ has stopped for some $N$. The number of attempts $A(z)$ is then the least such $N$; where the procedure does not terminate, $A(z)=0$. The terminal log is $T(z)=h_{A(z)}(z)$, which is the empty log where the procedure does not terminate. For a log $h$, the terminal law is $P_h=P(\,\cdot\mid\{z:T(z)=h\})$, and the depth gain at $z$ is

$$
D(z)=\ell\bigl(Q_{T(z)}\bigr)-\ell(Q),
$$

truncated at $0$.

## Depends on

- [Cell](../cell.md)
- [Carrier](../carrier.md)
- [Strict Descendant](../strict-descendant.md)
- [Heavy Threshold](../heavy-threshold.md)
- [Heavy](../heavy.md)
- [First Heavy](../first-heavy.md)
- [Dyadic cell disclosures and Gaussian block localization](../models/dyadic-cell-localization-model.md)
- [σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)

## Sources

- [Pinned source definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianFiniteEntropy.lean#L105-L178)
- OpenAI, [*Localization costs and information growth for exact Gaussian observations*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Localization-costs-and-information-growth-for-exact-Gaussian-observations-September-27-2026/paper.pdf#page=24), proof of Lemma 5.2, first two paragraphs, p. 24 (preprint, 27 Sep 2026).
