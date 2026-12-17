# Brandl–Brandt–Seedig: consistent probabilistic social choice

On fractional preference profiles over an infinite universe of alternatives, maximal lotteries form the only probabilistic social choice function satisfying population-consistency and composition-consistency, while no set-valued social choice function satisfies both.

**Theorem (Brandl, Brandt and Seedig, 2016).** Let $U$ be an infinite set of alternatives and $F(U)$ the set of its finite nonempty subsets (agendas). For $A \in F(U)$ let $L(A)$ be the set of linear orders of $A$ and, for a finite set $X$, $\Delta(X)$ the set of probability distributions on $X$ with rational values. A *preference profile* on $A$ is an $R \in \Delta(L(A))$, $R(\succeq)$ being the fraction of voters with order $\succeq$; let $\mathcal R_A = \Delta(L(A))$. For $B \subseteq A$ the restriction $R|_B$ gives each order of $B$ the total weight of the orders of $A$ extending it, and $R(x, y)$ is the fraction preferring $x$ to $y$. A *probabilistic social choice function* (PSCF) $f$ maps each $R \in \mathcal R_A$, for every $A \in F(U)$, to a nonempty convex subset of $\Delta(A)$, is upper hemicontinuous, and satisfies

- *unanimity*: $f(R) = \{x\}$ whenever $A = \{x, y\}$ and $R(x, y) = 1$;
- *decisiveness*: for every $A$, the profiles $R \in \mathcal R_A$ with $|f(R)| = 1$ are dense in $\mathcal R_A$.

$f$ is *population-consistent* if $f(R') \cap f(R'') \subseteq f(\lambda R' + (1 - \lambda) R'')$ for all $R', R'' \in \mathcal R_A$ and all rational $\lambda \in [0, 1]$. Profiles and lotteries have rational values, so only rational coefficients keep $\lambda R' + (1 - \lambda) R''$ inside $\mathcal R_A$, and convexity of $f(R)$ means closure under rational convex combinations, as in the source's framework. A set $B \subseteq A$ is a *component* of $R$ if for every order $\succeq$ with $R(\succeq) > 0$, every $a \in A \setminus B$ and all $b, b' \in B$, $a \succeq b$ holds if and only if $a \succeq b'$. Given such $B$ and $b \in B$, let $A' = (A \setminus B) \cup \{b\}$, and for $p \in \Delta(A')$, $q \in \Delta(B)$ let $(p \times_b q)_x = p_x$ for $x \in A \setminus B$ and $(p \times_b q)_x = p_b q_x$ for $x \in B$. $f$ is *composition-consistent* if $f(R) = \{p \times_b q : p \in f(R|_{A'}),\ q \in f(R|_B)\}$ for every such $R$, $B$ and $b$. With the majority margin $M_R(x, y) = R(x, y) - R(y, x)$, the *maximal lotteries* are $\mathrm{ML}(R) = \{p \in \Delta(A) : p^{\mathsf T} M_R \, q \ge 0 \text{ for all } q \in \Delta(A)\}$.

1. ML is a PSCF, and a PSCF $f$ satisfies population-consistency and composition-consistency if and only if $f = \mathrm{ML}$.
2. No set-valued social choice function, that is, no PSCF mapping every profile to $\Delta(X)$ for some $X \subseteq A$, satisfies population-consistency and composition-consistency.

The two axioms are independent: random dictatorship and Borda's rule are population-consistent but not composition-consistent, and maximal lotteries defined from the cubed margins are composition-consistent but not population-consistent. The characterization needs the universe to contain at least four alternatives.

## Expansion

ML is nonempty by the minimax theorem, single-valued on an open dense set of profiles, and population-consistent and composition-consistent by linear algebra. For the converse, both axioms force $f = \mathrm{ML}$ on two-element agendas: majority rule, with $f(R) = \Delta(\{x, y\})$ exactly when $R(x, y) = \tfrac12$. For larger agendas the source proves $f \subseteq \mathrm{ML}$ by contradiction: from a profile where $f$ returns a non-maximal lottery it builds a full-dimensional set of profiles, containing the uniform profile in its interior, on which $f$ returns the uniform lottery over a fixed set of at least two alternatives; it shows that $f$ is Condorcet-consistent near the uniform profile, so near some strict Condorcet profile $f$ returns both that lottery and the Condorcet winner, contradicting decisiveness. For $\mathrm{ML} \subseteq f$, every vertex of $\mathrm{ML}(R)$ is approached by unique maximal lotteries of nearby profiles, and continuity and (rational) convexity of $f$ give the inclusion. The source's appendix carries this out in Lemmas 1–15. Maximal lotteries are distinct from Condorcet-winner selection: ML selects a Condorcet winner when one exists, but the characterization concerns all profiles.

Key unstated prerequisites needed before this node is ready for formalization:

- Fractional profiles, restriction to sub-agendas, and PSCFs as convex-valued, upper hemicontinuous, unanimous and decisive correspondences.
- Components, the composition operator $\times_b$, and the two consistency axioms.
- Maximal lotteries via the minimax theorem, and their generic uniqueness.
- The source's dimension and approximation lemmas for the inclusions $f \subseteq \mathrm{ML}$ and $\mathrm{ML} \subseteq f$.

## Depends on

- [Maximal lotteries](../proportional-representation-and-distortion/metric-distortion-of-voting-rules/maximal-lotteries.md)

## Proof depends on

- [Maximal lotteries](../proportional-representation-and-distortion/metric-distortion-of-voting-rules/maximal-lotteries.md)
- [Von Neumann's minimax theorem](../../noncooperative-games/von-neumann-s-minimax-theorem/matrix-game-minimax.md)

## Sources

- Florian Brandl, Felix Brandt and Hans Georg Seedig, "Consistent probabilistic social choice", Econometrica 84(5) (2016), 1839–1880, [https://doi.org/10.3982/ECTA13337](https://doi.org/10.3982/ECTA13337) (main results; numbered locators on the next bullet).
- Florian Brandl, Felix Brandt and Hans Georg Seedig, "Consistent probabilistic social choice", arXiv version, [https://arxiv.org/abs/1503.00694v5](https://arxiv.org/abs/1503.00694v5) (Section 2 for the framework; Section 3 for the axioms; Theorem 1 in Section 4; maximal lotteries and Theorem 2 in Section 5; Remarks 1–2 in Section 6; Lemmas 1–15 in the appendix).
