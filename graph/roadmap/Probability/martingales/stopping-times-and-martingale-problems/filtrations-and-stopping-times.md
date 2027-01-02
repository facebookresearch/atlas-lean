# Filtrations and stopping times

Let $(\Omega,\mathcal A,P)$ be a probability space and $\iota$ a preordered index set. A filtration is a family $(\mathcal F_i)_{i\in\iota}$ of sub-$\sigma$-algebras of $\mathcal A$ with $\mathcal F_i\subseteq\mathcal F_j$ whenever $i\le j$. For processes $X=(X_i)_{i\in\iota}$ with values in a measurable space:

- $X$ is adapted if each $X_i$ is $\mathcal F_i$-measurable; for values in a normed space, strongly adapted means each $X_i$ is $\mathcal F_i$-strongly measurable.
- When $\iota$ carries a topology and Borel $\sigma$-algebra, $X$ is progressive if for every $i$ the map $(j,\omega)\mapsto X_j(\omega)$ on $\{j\in\iota:j\le i\}\times\Omega$ is measurable for the product of the Borel $\sigma$-algebra and $\mathcal F_i$.
- A stopping time is a map $\tau:\Omega\to\iota\cup\{\infty\}$ with $\{\tau\le i\}\in\mathcal F_i$ for every $i\in\iota$.
- For a stopping time $\tau$ with values in $\iota$, the stopped value is $X_\tau(\omega)=X_{\tau(\omega)}(\omega)$; for a linearly ordered index set, the stopped process is $X^\tau_i=X_{\min(i,\tau)}$.
- For a linearly ordered index set, the right-continuous version of the filtration is $\mathcal F_{i+}=\bigcap_{j>i}\mathcal F_j$ at every index $i$ that is a limit from the right, that is, some index is larger than $i$ and no index is the smallest one larger than $i$, and $\mathcal F_{i+}=\mathcal F_i$ at the other indices; the filtration is right-continuous if $\mathcal F_{i+}=\mathcal F_i$ for all $i$. On $[0,\infty)$ every index is a limit from the right; on $\mathbb N$ none is, and every filtration indexed by $\mathbb N$ is right-continuous.

For $\iota=\mathbb N$ (or any countable well-ordered index set), a process $u$ and a measurable set $s$, the hitting time after $n$ is $\inf\{i\ge n:u_i\in s\}$, with value $\infty$ if there is no such $i$, and the hitting time between $n$ and $m$ is $\inf\{i\in[n,m]:u_i\in s\}$, with value $m$ if there is no such $i$. If $u$ is adapted, both are stopping times: see the pages on [hitting times after an index](hitting-times-after-an-index-are-stopping-times.md) and [hitting times between two indices](hitting-times-between-two-indices-are-stopping-times.md). For uncountable index sets the measurability of hitting times needs extra regularity of paths or of the filtration.

## Expansion

The elementary facts have pages of their own: [constant times](constant-times-are-stopping-times.md), the [maximum](maximum-of-two-stopping-times.md) and the [minimum](minimum-of-two-stopping-times.md) of two stopping times, and the hitting times above. The page on [stopped values at stopping times with countably many values](stopped-values-at-countably-valued-stopping-times.md) has their measurability for $\mathcal F_\tau=\{A\in\mathcal A:A\cap\{\tau\le i\}\in\mathcal F_i\text{ for all }i\}$, and the absorption time of a process on $\{0,\dots,M\}$. A good expansion first compares the definitions on this page with the cited chapter.

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer, 1991, <https://link.springer.com/book/10.1007/978-1-4612-0949-2>, Ch. 1, filtrations and stopping times.
- Mathlib, `MeasureTheory.Filtration.rightCont` and `MeasureTheory.Filtration.rightCont_eq_self`, [Mathlib/Probability/Process/Filtration.lean, lines 271 and 303](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Filtration.lean#L271) (not read; unverified), for the right-continuous version, with $\mathcal F_i$ kept at the indices that are not limits from the right, and for the filtrations indexed by $\mathbb N$.
