# Tracial defect as squared disagreement in a constraint–variable game

**Lemma (Culf, Mastel, Paddock and Spirig, Lemma 26).** Let $S$ be a constraint system on a variable set $X$ with alphabet $\mathbb Z_k$, where $k$ is the alphabet size. Index its constraints by $i\in[m]=\{1,\dots,m\}$, with nonempty scopes $V_i\subseteq X$ and nonempty sets $C_i\subseteq(\mathbb Z_k)^{V_i}$ of allowed assignments. Let $\pi$ be a probability distribution on $[m]$. Form the unital free product $*$-algebra $\mathcal A$ of one function algebra $\mathbb C^{C_i}$ per constraint and one copy of $\mathbb C^{\mathbb Z_k}$ per variable, identifying all units. Let $\tau$ be a tracial state on $\mathcal A$.

Write $E_i^s$ for the indicator of assignment $s\in C_i$ in the constraint factor and $Q_x^a$ for the indicator of answer $a\in\mathbb Z_k$ in the factor for $x$. For $x\in V_i$ set $P_{i,x}^a=\sum_{s\in C_i:\,s(x)=a}E_i^s$. These are the coordinate marginals of the allowed-assignment measurement and the $Q_x^a$ are the variable measurement. Each family consists of pairwise orthogonal self-adjoint projections (each projection $R$ satisfies $R=R^*=R^2$), with $\sum_{a\in\mathbb Z_k}P_{i,x}^a=1=\sum_{a\in\mathbb Z_k}Q_x^a$. Write $\|T\|_\tau^2=\tau(T^*T)$ for $T\in\mathcal A$. The tracial defect, obtained by averaging the disagreement terms over constraints and then uniformly over variables in each scope, satisfies

$$
\operatorname{def}(\tau)
=\sum_{i\in[m]}\frac{\pi(i)}{|V_i|}\sum_{x\in V_i}\sum_{a\in\mathbb Z_k}\tau\bigl(P_{i,x}^a(1-Q_x^a)\bigr)
=\sum_{i\in[m]}\frac{\pi(i)}{2|V_i|}\sum_{x\in V_i}\sum_{a\in\mathbb Z_k}\|P_{i,x}^a-Q_x^a\|_\tau^2.
$$

## Depends on

- [Constraint system games and entangled constraint satisfaction problems](constraint-system-games-and-entangled-csps.md)
- [Tracial von Neumann algebras](tracial-von-neumann-algebras.md)

## Sources

- E. Culf, K. Mastel, C. Paddock and T. Spirig, “The quantum smooth label cover problem is undecidable,” *ICALP 2026*, LIPIcs 374, article 71, <https://doi.org/10.4230/LIPIcs.ICALP.2026.71>: Section 4, Lemma 26 and its proof, p. 71:19.
