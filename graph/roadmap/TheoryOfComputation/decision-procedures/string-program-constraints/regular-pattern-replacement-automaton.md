# Replacement automaton for a regular pattern

From an automaton $A_1$ and a set $T$ of pairs of its states, the automaton $\mathcal{B}_{A_1,e_0,T}$ reads a subject word, parses it with the leftmost-longest parsing automaton of a pattern $e_0$ that does not match the empty word, and lets each match jump from a state $q$ to a state $q'$ with $(q, q') \in T$.

Let $e_0$ be a regular expression with $\varepsilon \notin L(e_0)$ and $A_0 = (Q_0, \delta_0, q_{0,0}, F_0)$ an NFA for $e_0$ without transitions into $q_{0,0}$, and let $\mathcal{A}_{e_0}$ be its [leftmost-longest parsing automaton](leftmost-longest-parsing-automaton.md), with states $Q_{\mathrm{left}}$ of the form $(-, \mathrm{left}, -)$ and $Q_{\mathrm{long}}$ of the form $(-, \mathrm{long}, -)$. Let $A_1 = (Q_1, \delta_1, q_{0,1}, F_1)$ be an NFA over the same alphabet and $T \subseteq Q_1 \times Q_1$. The NFA $\mathcal{B}_{A_1,e_0,T}$ is obtained in three steps.

1. Form the product $A_1 \times \mathcal{A}_{e_0}$, with final states $F_1 \times F_{e_0}$.
2. Remove all transitions associated with states of $Q_1 \times Q_{\mathrm{long}}$, and all transitions $\big((q, (\rho\{q_{0,0}\}, \mathrm{left}, S)),\, a,\, (q', (\{q_{0,0}\}, \mathrm{left}, S'))\big)$ with $\delta_0(q_{0,0}, a) \cap F_0 \neq \emptyset$.
3. For each pair $(q, q') \in T$ add, for $a \in \Sigma$ and each transition of $\mathcal{A}_{e_0}$ listed below, the transition on its right, where $U = \bigcup_{j \in [n]} \delta_0(S_j, a)$ for $\rho = S_1 \cdots S_n$:
    - for $\big((\rho\{q_{0,0}\}, \mathrm{left}, S),\, a,\, (\delta_0(\{q_{0,0}\}, a), \mathrm{long}, \delta_0(S, a) \cup U)\big)$: the transition $\big((q, (\rho\{q_{0,0}\}, \mathrm{left}, S)),\, a,\, (q, (\delta_0(\{q_{0,0}\}, a), \mathrm{long}, \delta_0(S, a) \cup U))\big)$;
    - for $\big((S_1, \mathrm{long}, S),\, a,\, (\delta_0(S_1, a), \mathrm{long}, \delta_0(S, a))\big)$: the transition $\big((q, (S_1, \mathrm{long}, S)),\, a,\, (q, (\delta_0(S_1, a), \mathrm{long}, \delta_0(S, a)))\big)$;
    - for $\big((S_1, \mathrm{long}, S),\, a,\, (\{q_{0,0}\}, \mathrm{left}, \delta_0(S, a) \cup \delta_0(S_1, a))\big)$: the transition $\big((q, (S_1, \mathrm{long}, S)),\, a,\, (q', (\{q_{0,0}\}, \mathrm{left}, \delta_0(S, a) \cup \delta_0(S_1, a)))\big)$;
    - for $\big((\rho\{q_{0,0}\}, \mathrm{left}, S),\, a,\, (\{q_{0,0}\}, \mathrm{left}, \delta_0(S, a) \cup U \cup \delta_0(\{q_{0,0}\}, a))\big)$: the transition $\big((q, (\rho\{q_{0,0}\}, \mathrm{left}, S)),\, a,\, (q', (\{q_{0,0}\}, \mathrm{left}, \delta_0(S, a) \cup U \cup \delta_0(\{q_{0,0}\}, a)))\big)$.

## Depends on

- [Leftmost-longest parsing automaton](leftmost-longest-parsing-automaton.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "Since $|\mathcal{A}_{e_0}|$ is $2^{O(p(|\mathcal{A}_0|))}$, it follows that $|\mathcal{B}_{\mathcal{A}_1,e_0,T_z}|$ is $|\mathcal{A}_1| \cdot 2^{O(p(|\mathcal{A}_0|))}$. In addition, since $|\mathcal{A}_0| = O(|e_0|)$, we deduce that $|\mathcal{B}_{\mathcal{A}_1,e_0,T_z}|$ is $|\mathcal{A}_1| \cdot 2^{O(p(|e_0|))}$." (Section 8, p. 3:24). The source states this without proof. For a pattern with $\varepsilon \notin L(e_0)$ the source gives the construction above and states no criterion that a replaceAll constraint is satisfiable exactly when some $T$ makes the two intersections of the [single-letter criterion](satisfiability-of-single-letter-replaceall-by-guessed-state-pairs.md) nonempty, with $\mathcal{B}_{A_1,e_0,T}$ in the place of $B_{A_1,a,T}$; for a constant-string pattern it states such a criterion in Section 7 (p. 3:16) without proof.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 2 (products of NFAs), Section 8, the three-step construction of $\mathcal{B}_{A_1,e_0,T_z}$ (pp. 3:23–3:24).
