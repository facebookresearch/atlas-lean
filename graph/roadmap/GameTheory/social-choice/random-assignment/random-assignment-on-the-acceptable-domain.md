# Random assignment on the acceptable domain

Let $N = \{1, \dots, n\}$ be a set of agents and $O$ a finite set of objects with $|N| = |O| \ge 3$. Each agent $i$ has a strict preference $R_i$, a linear order on $O \cup \{i\}$, where $i$ stands for being unassigned; $P_i$ is its strict part. On the *acceptable domain* every object is acceptable: $o \mathrel{R_i} i$ for all $o \in O$. Let $\mathcal R_i$ be the set of such preferences and $\mathcal R^N$ the set of profiles $R = (R_i)_{i \in N}$.

An *assignment* is a map $\mu : N \to O \cup N$ with $\mu_i \in O \cup \{i\}$ for every $i$ and $\mu_i \ne \mu_j$ for $i \ne j$. It is *efficient* under $R$ if no assignment $\mu'$ has $\mu'_i \mathrel{R_i} \mu_i$ for all $i$ and $\mu'_j \mathrel{P_j} \mu_j$ for some $j$. A *random assignment* is a probability distribution $p$ over assignments; $p_{ia}$ is the probability that $i$ receives $a$, and $p_i = (p_{ia})_{a \in O \cup \{i\}}$. It is *ex post efficient* under $R$ if every assignment in its support is efficient under $R$.

For $x \in O \cup \{i\}$ let $B(x, R_i) = \{y \in O \cup \{i\} : y \mathrel{R_i} x\}$. Then $p_i$ *stochastically $R_i$-dominates* $q_i$ if $\sum_{y \in B(x, R_i)} p_{iy} \ge \sum_{y \in B(x, R_i)} q_{iy}$ for all $x \in O \cup \{i\}$, and $p$ stochastically $R$-dominates $q$ if $p_i$ stochastically $R_i$-dominates $q_i$ for every $i$.

A *mechanism* $f$ maps each profile $R \in \mathcal R^N$ to a random assignment $f(R)$, with $f_{ia}(R)$ the probability that $i$ receives $a$ and $f_a(R) = (f_{ia}(R))_{i \in N}$. A mechanism $f$

- is ex post efficient if $f(R)$ is ex post efficient under $R$ for every $R$;
- is *strategy-proof* if $f_i(R)$ stochastically $R_i$-dominates $f_i(R'_i, R_{-i})$ for all $R$, all $i$ and all $R'_i \in \mathcal R_i$;
- *sd-dominates* a mechanism $g$ if $f(R)$ stochastically $R$-dominates $g(R)$ for every $R$, and $f_i(\bar R) \ne g_i(\bar R)$ for some profile $\bar R$ and some $i$;
- satisfies *bounded invariance* if, for all $R$, $i$, $R'_i \in \mathcal R_i$ and $x \in O$, whenever the restriction of $R'_i$ to $B(x, R'_i)$ equals the restriction of $R_i$ to $B(x, R_i)$, then $f_x(R) = f_x(R'_i, R_{-i})$: how $x$ is shared does not change when $i$ only reorders the objects it ranks below $x$.

## Depends on

None: the model uses only finite sets, linear orders and probability distributions on a finite set.

## Proof depends on

None: a definition has no proof.

## Sources

- Christian Basteck and Lars Ehlers, "On (constrained) efficiency of strategy-proof random assignment", Econometrica 93 (2025), 569–595, Section 2 (the model, ex post efficiency, stochastic dominance, sd-dominance of mechanisms, strategy-proofness) and Section 4, Definition 1 (bounded invariance); read in the published article. <https://doi.org/10.3982/ECTA22762>
