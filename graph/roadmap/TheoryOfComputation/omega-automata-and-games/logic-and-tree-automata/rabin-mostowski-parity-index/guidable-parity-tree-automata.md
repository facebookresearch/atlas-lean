# Guidable parity tree automata

Let $\mathcal{A} = (Q_{\mathcal{A}}, \Sigma, q^{\mathrm{i}}_{\mathcal{A}}, \Delta_{\mathcal{A}}, c_{\mathcal{A}})$ and $\mathcal{B} = (Q_{\mathcal{B}}, \Sigma, q^{\mathrm{i}}_{\mathcal{B}}, \Delta_{\mathcal{B}}, c_{\mathcal{B}})$ be two complete (in the terminology of Niwiński and Skrzypczak, *trimmed*) nondeterministic parity tree automata over the same finite nonempty alphabet $\Sigma$ in the state-labeled or edge-labeled max-parity model of [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md), meaning that for every state $q$ and every letter $a \in \Sigma$ there is at least one outgoing transition from $q$ over $a$.

A *guiding function* from $\mathcal{B}$ to $\mathcal{A}$ is a mapping $g : Q_{\mathcal{A}} \times \Delta_{\mathcal{B}} \to \Delta_{\mathcal{A}}$ that is compatible with states and input letters: for every $p \in Q_{\mathcal{A}}$ and every transition $(q, a, q_0, q_1) \in \Delta_{\mathcal{B}}$,

$$
g(p, (q, a, q_0, q_1)) = (p, a, p_0, p_1)
$$

for some $p_0, p_1 \in Q_{\mathcal{A}}$. Given a run $\rho$ of $\mathcal{B}$ on an infinite binary tree $t \in \mathrm{Tr}_\Sigma$, a guiding function $g$ determines a unique run $g(\rho)$ of $\mathcal{A}$ on $t$ by top-down recursion: in the state-labeled model, $g(\rho)(\varepsilon) = q^{\mathrm{i}}_{\mathcal{A}}$ and, for every $u \in \{0, 1\}^*$,

$$
(g(\rho)(u), t(u), g(\rho)(u0), g(\rho)(u1)) = g(g(\rho)(u), (\rho(u), t(u), \rho(u0), \rho(u1))),
$$

and in the edge-labeled model, with $q(\varepsilon) = q^{\mathrm{i}}_{\mathcal{A}}$ and $(q(u), t(u), q(u0), q(u1)) = g(q(u), \rho(u))$, the transition run is $g(\rho)(u) = g(q(u), \rho(u))$.

The guiding function $g$ *preserves acceptance* if $g(\rho)$ is an accepting run of $\mathcal{A}$ on $t$ whenever $\rho$ is an accepting run of $\mathcal{B}$ on $t$. In that case, $(\mathcal{B}, g)$ *guides* $\mathcal{A}$, and $\mathcal{B}$ is said to *guide* $\mathcal{A}$ (written $\mathcal{B} \hookrightarrow \mathcal{A}$). A complete automaton $\mathcal{A}$ is *guidable* if every complete nondeterministic parity tree automaton $\mathcal{B}$ over $\Sigma$ with $L(\mathcal{B}) \subseteq L(\mathcal{A})$ guides $\mathcal{A}$.

## Depends on

- [Mostowski parity index and $J$-feasibility](mostowski-parity-index-and-feasibility.md)

## Proof depends on

None.

## Sources

- C. Löding, *Logic and Automata over Infinite Trees*, Habilitation thesis, RWTH Aachen University, 2009: Section 4.3, p. 72 (guiding function $g$, induced run $g(\rho)$, and guidable parity tree automata).
- D. Niwiński and M. Skrzypczak, "On Guidable Index of Tree Automata", *46th International Symposium on Mathematical Foundations of Computer Science (MFCS 2021)*, LIPIcs 202, Schloss Dagstuhl, 2021, pp. 81:1–81:14, doi:10.4230/LIPIcs.MFCS.2021.81: Section 2, p. 81:4 (guiding functions, acceptance preservation, the notation $\mathcal{B} \hookrightarrow \mathcal{A}$, and guidability).
- O. Idir and K. Lehtinen, "Using Games and Universal Trees to Characterise the Nondeterministic Index of Tree Languages", *52nd International Colloquium on Automata, Languages, and Programming (ICALP 2025)*, LIPIcs 334, Schloss Dagstuhl, 2025, pp. 160:1–160:19, doi:10.4230/LIPIcs.ICALP.2025.160: Section 2.4, pp. 160:7–160:8 (edge-labeled transition-run formulation of $g(\rho)$ and guidability).
