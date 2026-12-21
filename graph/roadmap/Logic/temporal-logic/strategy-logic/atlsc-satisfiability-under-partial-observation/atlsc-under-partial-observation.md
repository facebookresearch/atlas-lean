# ATLsc and its memoryless and star variants under partial observation

Fix a countably infinite set $\mathrm{AP}$ of atomic propositions and a set of agent names. The *state formulas* $\varphi_s, \psi_s$ and *path formulas* $\varphi_p, \psi_p$ of $\mathrm{ATL}^*_{sc}$ (with complement coalitions) are defined by the grammar

$$
\varphi_s, \psi_s ::= P \mid \neg \varphi_s \mid \varphi_s \vee \psi_s \mid \langle{\cdot} A {\cdot}\rangle \varphi_p \mid \langle{\cdot} \overline{A} {\cdot}\rangle \varphi_p \mid {\cdot}\rangle A \langle{\cdot}\,\varphi_s \mid {\cdot}\rangle \overline{A} \langle{\cdot}\,\varphi_s,
$$

$$
\varphi_p, \psi_p ::= \varphi_s \mid \neg \varphi_p \mid \varphi_p \vee \psi_p \mid \mathbf{X}\varphi_p \mid \varphi_p \,\mathbf{U}\, \psi_p,
$$

where $P$ ranges over $\mathrm{AP}$ and $A$ ranges over finite sets of agent names. The fragment $\mathrm{ATL}_{sc}$ restricts path formulas to

$$
\varphi_p, \psi_p ::= \neg \varphi_p \mid \mathbf{X}\varphi_s \mid \varphi_s \,\mathbf{U}\, \psi_s.
$$

Conjunction $\wedge$ and $\bot$ are defined from $\neg$ and $\vee$ as usual, and $\langle{\cdot} A {\cdot}\rangle \varphi_s$ abbreviates $\langle{\cdot} A {\cdot}\rangle (\bot \,\mathbf{U}\, \varphi_s)$ (similarly for $\langle{\cdot} \overline{A} {\cdot}\rangle \varphi_s$). The memoryless variants $\mathrm{ATL}^*_{sc,0}$ and $\mathrm{ATL}_{sc,0}$ are obtained from $\mathrm{ATL}^*_{sc}$ and $\mathrm{ATL}_{sc}$ by replacing each strategy quantifier $\langle{\cdot} A {\cdot}\rangle$ and $\langle{\cdot} \overline{A} {\cdot}\rangle$ with $\langle{\cdot} A {\cdot}\rangle_0$ and $\langle{\cdot} \overline{A} {\cdot}\rangle_0$.

Let $\mathcal{C}$ be a [concurrent game structure with partial observation](concurrent-game-structure-with-partial-observation.md) (CGSO) whose finite agent set $\mathrm{Agt}$ contains every agent name occurring in a formula $\varphi$, let $\rho$ be an infinite path of $\mathcal{C}$, let $n \in \mathbb{N}$, and let $f_B \in \mathrm{Strat}^\sim(B)$ be a compatible strategy context for a coalition $B \subseteq \mathrm{Agt}$. Satisfaction $\mathcal{C}, \rho, n \models_{f_B} \varphi$ for $\mathrm{ATL}^*_{sc}$ (and $\mathrm{ATL}_{sc}$) is defined by structural recursion:

- $\mathcal{C}, \rho, n \models_{f_B} P$ iff $P \in \ell(\rho(n))$;
- negation and disjunction are interpreted classically;
- $\mathcal{C}, \rho, n \models_{f_B} {\cdot}\rangle A \langle{\cdot}\,\varphi_s$ iff $\mathcal{C}, \rho, n \models_{(f_B)_{\setminus A}} \varphi_s$, and $\mathcal{C}, \rho, n \models_{f_B} {\cdot}\rangle \overline{A} \langle{\cdot}\,\varphi_s$ iff $\mathcal{C}, \rho, n \models_{(f_B)|_A} \varphi_s$;
- $\mathcal{C}, \rho, n \models_{f_B} \langle{\cdot} A {\cdot}\rangle \varphi_p$ iff there exists $g_A \in \mathrm{Strat}^\sim(A)$ such that $\mathcal{C}, \rho', n \models_{g_A \circ f_B} \varphi_p$ for every $\rho' \in \mathrm{Out}(\rho_{\le n}, g_A \circ f_B)$;
- $\mathcal{C}, \rho, n \models_{f_B} \langle{\cdot} \overline{A} {\cdot}\rangle \varphi_p$ iff $\mathcal{C}, \rho, n \models_{f_B} \langle{\cdot} \mathrm{Agt} \setminus A {\cdot}\rangle \varphi_p$;
- $\mathcal{C}, \rho, n \models_{f_B} \mathbf{X}\varphi_p$ iff $\mathcal{C}, \rho, n + 1 \models_{f_B} \varphi_p$;
- $\mathcal{C}, \rho, n \models_{f_B} \varphi_p \,\mathbf{U}\, \psi_p$ iff there exists $l \ge 0$ such that $\mathcal{C}, \rho, n + l \models_{f_B} \psi_p$ and $\mathcal{C}, \rho, n + m \models_{f_B} \varphi_p$ for all $0 \le m < l$.

For $\mathrm{ATL}^*_{sc,0}$ and $\mathrm{ATL}_{sc,0}$, strategy contexts $f_B$ and quantified strategies $g_A$ range over $\mathrm{Strat}^\sim_0(B)$ and $\mathrm{Strat}^\sim_0(A)$ (compatible memoryless strategies), with $\langle{\cdot} A {\cdot}\rangle_0 \varphi_p$ and $\langle{\cdot} \overline{A} {\cdot}\rangle_0 \varphi_p$ evaluated by the same clauses using $\mathrm{Strat}^\sim_0(A)$ and $\mathrm{Strat}^\sim_0(\mathrm{Agt} \setminus A)$. For a state $q_0$ of $\mathcal{C}$ and a state formula $\varphi_s$, write $\mathcal{C}, q_0 \models \varphi_s$ when $\mathcal{C}, \rho, 0 \models_{f_\varnothing} \varphi_s$ for every infinite path $\rho$ with $\rho(0) = q_0$, where $f_\varnothing$ is the empty context (this does not depend on the choice of $\rho$).

For each $\mathcal{L} \in \{\mathrm{ATL}^*_{sc}, \mathrm{ATL}_{sc}, \mathrm{ATL}^*_{sc,0}, \mathrm{ATL}_{sc,0}\}$, the *partial-observation satisfiability problem* for $\mathcal{L}$ asks, given a state formula $\Phi \in \mathcal{L}$, whether there exist a CGSO $\mathcal{C}$ (with $\mathrm{Mov}(q, a) = \mathcal{M}$ for all $q, a$ and $\mathrm{Agt}$ containing all agents occurring in $\Phi$) and a state $q_0$ of $\mathcal{C}$ such that $\mathcal{C}, q_0 \models \Phi$. The *turn-based partial-observation satisfiability problem* for $\mathcal{L}$ is the same question with $\mathcal{C}$ restricted to TBGSOs. The source's problem (Section 5, p. 55) asks for one equivalence $\sim$ over states, shared by all agents, that is, a uniform observation family; the problem here allows a separate relation $\sim_a$ for each agent. Fix a computable Gödel numbering of state formulas of $\mathcal{L}$ (over effectively indexed $\mathrm{AP} = \{p_0, p_1, \dots\}$ and agent names $\{a_1, a_2, \dots\}$) under which all syntactic constructors are computable and the set of codes is decidable; a satisfiability problem is *decidable* if the set of codes of its satisfiable formulas is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source's claims beyond the statement above. In Laroussinie, Markey and Sangnier, Definition 2 (p. 46) introduces $\mathrm{ATL}^*_{sc}$ and $\mathrm{ATL}_{sc}$ with complement coalitions, using double-bar delimiters for the revocation operators ${\cdot}\rangle A \langle{\cdot}$ and ${\cdot}\rangle \overline{A} \langle{\cdot}$ (the grammar display on p. 46 prints $\varphi_p$ after the revocation operators, whereas the semantic clauses directly below on the same page take a state formula $\varphi_s$, matching [ATL with strategy contexts](../atl-with-strategy-contexts.md)). Remark 3 (p. 46) notes that complement coalitions are useful when $\mathrm{Agt}$ is not fixed in advance, as in satisfiability. Remark 4 (p. 47) emphasizes that the implicit universal quantification over $\mathrm{Out}(\rho_{\le n}, g_A \circ f_B)$ ranges over all outcomes respecting $g_A \circ f_B$, not only those produced by compatible strategies of unassigned agents. Section 4 (p. 52) defines the memoryless variants $\mathrm{ATL}^*_{sc,0}$ and $\mathrm{ATL}_{sc,0}$, and Section 5 (p. 55) defines the partial-observation satisfiability problem. The source fixes no coding of formulas; the page adds the coding for decidability by multi-stack machines.

## Depends on

- [Concurrent game structures with partial observation](concurrent-game-structure-with-partial-observation.md)
- [ATL with strategy contexts](../atl-with-strategy-contexts.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- F. Laroussinie, N. Markey and A. Sangnier, "ATLsc with partial observation", in *Proceedings of the Sixth International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2015)*, Electronic Proceedings in Theoretical Computer Science 193, 2015, pp. 43–57, <https://doi.org/10.4204/EPTCS.193.4>; read as arXiv:1509.07208v1, <https://arxiv.org/abs/1509.07208v1>, which carries the published EPTCS pagination: Section 2.2 (Definition 2, Remarks 3–4, pp. 46–47), Section 4 (p. 52) and Section 5 (p. 55).
