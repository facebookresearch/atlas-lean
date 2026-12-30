# Hitting times between two indices are stopping times

Let $I$ be a countable well-ordered set, that is, a countable linearly ordered set in which every nonempty subset has a least element, with a new greatest element $\infty$ adjoined, and let $(\mathcal F_i)_{i\in I}$ be a [filtration](filtrations-and-stopping-times.md) on a measurable space $\Omega$, an increasing family of sub-$\sigma$-algebras. Let $(u_i)_{i\in I}$ be a process with values in a measurable space $E$ that is adapted, so that every $u_i$ is $\mathcal F_i$-measurable, and let $s\subseteq E$ be a measurable set. Let $n,m\in I$. Then the hitting time of $s$ between $n$ and $m$,

$$
\tau(\omega)=\text{the least } i\in I \text{ with } n\le i\le m \text{ and } u_i(\omega)\in s, \qquad \tau(\omega)=m \text{ if there is none,}
$$

is a stopping time: $\{\tau\le i\}\in\mathcal F_i$ for every $i\in I$. If $n\not\le m$, then $\tau=m$ everywhere.
