# Game tree automata

Consider an [alternating parity tree automaton](alternating-and-weak-parity-tree-automata.md) $\mathcal{A} = \langle A, Q, F, \delta, \Omega \rangle$ in the Boolean-formula presentation over a finite nonempty alphabet $A$, with finite state set $Q$, finite exit set $F$ disjoint from $Q$, and directions $\{\mathrm{L}, \mathrm{R}\}$. A transition formula $\delta(q, a)$ is *ambiguous* if some direction $d \in \{\mathrm{L}, \mathrm{R}\}$ occurs at least twice in $\delta(q, a)$.

A *game automaton* (or *game tree automaton*) is an alternating parity tree automaton with no ambiguous transitions; equivalently, every transition $\delta(q, a)$ has one of the six forms

$$
\top, \quad \bot, \quad (q_{\mathrm{L}}, \mathrm{L}), \quad (q_{\mathrm{R}}, \mathrm{R}), \quad (q_{\mathrm{L}}, \mathrm{L}) \vee (q_{\mathrm{R}}, \mathrm{R}), \quad (q_{\mathrm{L}}, \mathrm{L}) \wedge (q_{\mathrm{R}}, \mathrm{R})
$$

for $q_{\mathrm{L}}, q_{\mathrm{R}} \in Q \cup F$. A game automaton is *total* when $F = \emptyset$.

In the nondeterministic presentation (for total automata without $\bot$-transitions), a *game automaton* is a trimmed nondeterministic parity tree automaton $\mathcal{A} = \langle \Sigma, Q, q_I, \Delta, \Omega \rangle$ with a non-initial all-accepting state $\top \in Q$ of even priority having the unique transition $(\top, a, \top, \top)$ for every $a \in \Sigma$, such that every pair $(q, a) \in (Q \setminus \{\top\}) \times \Sigma$ is either:

- *conjunctive*: there is a unique transition from $q$ over $a$, of the form $(q, a, q_{\mathrm{L}}, q_{\mathrm{R}})$ with $q_{\mathrm{L}}, q_{\mathrm{R}} \ne \top$; or
- *disjunctive*: there are exactly two transitions from $q$ over $a$, of the forms $(q, a, q_{\mathrm{L}}, \top)$ and $(q, a, \top, q_{\mathrm{R}})$ with $q_{\mathrm{L}}, q_{\mathrm{R}} \ne \top$.

## Depends on

- [Alternating and weak parity tree automata](alternating-and-weak-parity-tree-automata.md)
- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)

## Proof depends on

None.

## Sources

- A. Facchini, F. Murlak, and M. Skrzypczak, "Index Problems for Game Automata", *ACM Transactions on Computational Logic* 17(4), Article 24 (2016), pp. 24:1–24:38, doi:10.1145/2946800 (not read; unverified); read as the authors' copy arXiv:1506.02153v2, dated 31 May 2016 (<https://arxiv.org/abs/1506.02153v2>), whose page numbers are used: Section 3, p. 0:6 (ambiguous transitions) and Definition 3.2, p. 0:7 (game automata).
- D. Niwiński and M. Skrzypczak, "On Guidable Index of Tree Automata", *46th International Symposium on Mathematical Foundations of Computer Science (MFCS 2021)*, LIPIcs 202, Schloss Dagstuhl, 2021, pp. 81:1–81:14, doi:10.4230/LIPIcs.MFCS.2021.81: Section 4, p. 81:7 (nondeterministic presentation of game automata with conjunctive and disjunctive modes and state $\top$).
