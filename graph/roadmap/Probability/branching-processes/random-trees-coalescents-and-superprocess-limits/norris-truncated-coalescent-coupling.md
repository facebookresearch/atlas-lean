# Monotone coupling of Norris's truncated coalescents

**Lemma (Norris, Section 4, (4.4)–(4.5)).** Let $E=(0,\infty)$ and let $K:E\times E\to[0,\infty)$ be symmetric and measurable. Suppose $K(x,y)\le\varphi(x)\varphi(y)$, where $\varphi:E\to(0,\infty)$ is continuous and satisfies $\varphi(cx)\le c\varphi(x)$ for $c\ge1$. For a measure $X$, write $\langle\varphi,X\rangle=\int_E\varphi(x)\,X(dx)$.

Given a finite particle counting measure $X_0$ on $E$, one can couple processes $(X_t^B,\Lambda_t^B)$ indexed by Borel sets $B\subseteq E$. Here $X_t^B$ counts particles with masses in $B$, and $\Lambda_t^B$ is a nonnegative scalar. Start $X^B$ from the restriction of $X_0$ to $B$ and set $\Lambda_0^B=\int_{E\setminus B}\varphi(x)\,X_0(dx)$. In the process for $B$, each unordered pair of distinct particles of masses $x,y$ is removed at rate $K(x,y)$. If $x+y\in B$, insert a particle of mass $x+y$; otherwise increase $\Lambda^B$ by $\varphi(x+y)$. In addition, a particle of mass $x$ is removed at rate $\varphi(x)\Lambda^B$, increasing $\Lambda^B$ by $\varphi(x)$.

For $B\subseteq B'$ and all $t\ge0$, the coupling satisfies

$$
X_t^B\le X_t^{B'},\qquad
\langle\varphi,X_t^B\rangle+\Lambda_t^B\ge
\langle\varphi,X_t^{B'}\rangle+\Lambda_t^{B'}.
$$

The first inequality is in the order of measures. At $B=E$, the scalar stays zero and $X^E$ is the full stochastic coalescent, with pair rate $K(x,y)$.

## Sources

- J. R. Norris, *Smoluchowski's coagulation equation: uniqueness, nonuniqueness and a hydrodynamic limit for the stochastic coalescent*, Annals of Applied Probability 9 (1999), 78–109, §4, (4.4)–(4.5) and the initialization and transition rules immediately following (4.5) (arXiv:math/9801145v1, pp. 22–24), <https://doi.org/10.1214/aoap/1029962598>.
