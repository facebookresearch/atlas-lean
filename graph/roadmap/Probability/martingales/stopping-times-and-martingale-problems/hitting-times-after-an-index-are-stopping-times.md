# Hitting times after an index are stopping times

Let $I$ be a countable well-ordered set, that is, a countable linearly ordered set in which every nonempty subset has a least element, with a new greatest element $\infty$ adjoined, and let $(\mathcal F_i)_{i\in I}$ be a [filtration](filtrations-and-stopping-times.md) on a measurable space $\Omega$, an increasing family of sub-$\sigma$-algebras. Let $(u_i)_{i\in I}$ be a process with values in a measurable space $E$ that is adapted, so that every $u_i$ is $\mathcal F_i$-measurable, and let $s\subseteq E$ be a measurable set. Let $n\in I$. Then the [hitting time](../../../Biology/population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/transition-densities-of-wright-fisher-diffusions/time-dependent-wright-fisher-diffusions/hitting-time-from-a-starting-time.md) of $s$ after $n$,

$$
\tau(\omega)=\text{the least } i\in I \text{ with } i\ge n \text{ and } u_i(\omega)\in s, \qquad \tau(\omega)=\infty \text{ if there is none,}
$$

is a stopping time: $\{\tau\le i\}\in\mathcal F_i$ for every $i\in I$.
