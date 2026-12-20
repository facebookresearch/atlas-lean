# MITL encoding formulas for deterministic channel machines

For a deterministic channel machine $\mathcal{S}$, Brihaye, Estiévenart, Geeraerts, Ho, Monmege and Sznajder define two MITL formulas $\Omega(\mathcal{S})$ and $\Omega'(\mathcal{S})$ over a partitioned alphabet and a trivial plant so that plays of the timed synthesis game encode prefixes of the computation of $\mathcal{S}$, using one-time-unit separation between matching writes and reads enforced via environment check actions.

**Alphabet and plant.** Given a [deterministic channel machine](deterministic-channel-machines.md) $\mathcal{S} = \langle S, s_0, s_{\mathrm{halt}}, M, \Delta \rangle$, define the partitioned finite alphabet $\Sigma = \Sigma_E \uplus \Sigma_C$ by

$$
\Sigma_E = S \cup \{\mathit{Check}^\leftarrow, \mathit{Check}^\rightarrow, \mathit{Lose}, \mathit{Nil}_E\}, \qquad
\Sigma_C = \{m!, m? \mid m \in M\} \cup \{\mathit{Win}, \mathit{Nil}_C\},
$$

with all added symbols fresh and distinct from $S$ and from each other. Let $\mathcal{P}_{\mathrm{triv}}$ be the trivial [plant](reactive-synthesis-problems-for-timed-logics.md) over $\Sigma$ with zero clocks, one accepting location, and a $\top$-guarded self-loop for every letter in $\Sigma$, so $\mathcal{L}(\mathcal{P}_{\mathrm{triv}}) = T\Sigma^\star$.

Write the propositional shorthands

$$
\varphi_E = \bigvee_{e \in \Sigma_E} e, \quad
\varphi_C = \bigvee_{c \in \Sigma_C} c, \quad
\varphi_S = \bigvee_{s \in S} s, \quad
\varphi_W = \bigvee_{m \in M} m!, \quad
\varphi_R = \bigvee_{m \in M} m?, \quad
\varphi_{WR} = \varphi_W \vee \varphi_R.
$$

**Component formulas.** In the syntax of [MITL over finite timed words](metric-interval-temporal-logic-and-fragments.md), define the environment formulas $\varphi_1, \dots, \varphi_7$ and controller formulas $\psi_1, \dots, \psi_7$ as follows:

$$
\begin{aligned}
\varphi_1 &= \neg\bigl(\mathit{Nil}_C \mathbin{\overline{\mathsf{U}}} (\varphi_E \wedge \neg s_0)\bigr), &
\psi_1 &= \neg\bigl(\mathit{Nil}_C \mathbin{\overline{\mathsf{U}}} (\varphi_C \wedge \neg \mathit{Nil}_C)\bigr), \\
\varphi_2 &= \neg\overline{\lozenge}\bigl(\varphi_E \wedge \bigcirc_{\le 1} \varphi_E\bigr), &
\psi_2 &= \neg\overline{\lozenge}\bigl(\varphi_C \wedge \bigcirc_{\le 1} \varphi_C\bigr), \\
\varphi_3 &= \neg\overline{\lozenge}\bigl(\varphi_{WR} \wedge \bigcirc \mathit{Win}\bigr), &
\psi_3 &= \neg\overline{\lozenge}\bigl(\varphi_S \wedge \neg s_{\mathrm{halt}} \wedge \bigcirc \mathit{Lose}\bigr),
\end{aligned}
$$

$$
\varphi_4 = \bigwedge_{\substack{(s, a, s') \in \Delta \\ b \in \Sigma_E \setminus \{s', \mathit{Check}^\leftarrow, \mathit{Check}^\rightarrow\}}} \neg\overline{\lozenge}(s \wedge \bigcirc a \wedge \bigcirc\bigcirc b), \qquad
\psi_4 = \bigwedge_{\substack{s \in S \setminus \{s_{\mathrm{halt}}\},\; a \in \Sigma_C \\ \forall s'\, (s, a, s') \notin \Delta}} \neg\overline{\lozenge}(s \wedge \bigcirc a),
$$

$$
\begin{aligned}
\varphi_5 &= \neg\overline{\lozenge}\bigl((s_{\mathrm{halt}} \vee \mathit{Check}^\leftarrow \vee \mathit{Check}^\rightarrow \vee \mathit{Lose} \vee \mathit{Win}) \wedge \lozenge(\varphi_E \wedge \neg \mathit{Nil}_E)\bigr), \\
\psi_5 &= \neg\overline{\lozenge}\bigl((s_{\mathrm{halt}} \vee \mathit{Check}^\leftarrow \vee \mathit{Check}^\rightarrow \vee \mathit{Lose} \vee \mathit{Win}) \wedge \lozenge(\varphi_C \wedge \neg \mathit{Nil}_C)\bigr),
\end{aligned}
$$

$$
\varphi_6 = \neg\overline{\lozenge}\bigl(\varphi_{WR} \wedge \bigcirc_{> 0} \varphi_E\bigr), \qquad
\psi_6 = \overline{\square}\bigl((\varphi_S \wedge \neg s_{\mathrm{halt}} \wedge \bigcirc \varphi_{WR}) \implies \bigcirc_{> 0} \varphi_{WR}\bigr).
$$

Further let

$$
\psi^\leftarrow = \bigvee_{m \in M} \overline{\lozenge}\bigl(m! \wedge \overline{\lozenge}_{\le 1}(m? \wedge \bigcirc \mathit{Check}^\leftarrow) \wedge \overline{\lozenge}_{\ge 1}(m? \wedge \bigcirc \mathit{Check}^\leftarrow)\bigr),
$$

let $\theta_0^\rightarrow = \varphi_{WR} \wedge \bigcirc \mathit{Check}^\rightarrow$ and $\theta_1^\rightarrow = \varphi_{WR} \wedge \bigcirc \varphi_S \wedge \bigcirc\bigcirc \theta_0^\rightarrow$, and set

$$
\begin{aligned}
\psi^\rightarrow_{\mathrm{fst}} &= \overline{\lozenge}\bigl(\varphi_W \wedge \overline{\lozenge}_{< 1} \theta_1^\rightarrow \wedge \overline{\lozenge}_{\ge 1} \theta_0^\rightarrow\bigr), \\
\psi^\rightarrow &= \neg\overline{\lozenge}\bigl(\varphi_W \wedge \overline{\lozenge}_{< 1} \theta_1^\rightarrow \wedge \overline{\lozenge}_{> 1} \theta_0^\rightarrow\bigr) \wedge \psi^\leftarrow[\mathit{Check}^\rightarrow / \mathit{Check}^\leftarrow],
\end{aligned}
$$

where $\psi^\leftarrow[\mathit{Check}^\rightarrow / \mathit{Check}^\leftarrow]$ is obtained from $\psi^\leftarrow$ by replacing every occurrence of $\mathit{Check}^\leftarrow$ by $\mathit{Check}^\rightarrow$. Finally, define

$$
\varphi_7 = \bigwedge_{m \in M} \neg\overline{\lozenge}(m! \wedge \bigcirc \mathit{Check}^\leftarrow), \qquad
\psi_7 = \bigl(\overline{\lozenge}\mathit{Check}^\leftarrow \implies \psi^\leftarrow\bigr) \wedge \bigl((\overline{\lozenge}\mathit{Check}^\rightarrow \wedge \psi^\rightarrow_{\mathrm{fst}}) \implies \psi^\rightarrow\bigr).
$$

**Encoding formulas.** Setting $\Phi = \bigwedge_{1 \le i \le 7} \varphi_i$ and $\Psi = \bigwedge_{1 \le i \le 7} \psi_i$, the two $\mathrm{MITL}$ encoding formulas associated with $\mathcal{S}$ are

$$
\Omega(\mathcal{S}) := (\Phi \implies \Psi), \qquad
\Omega'(\mathcal{S}) := \bigl(\Phi \implies (\Psi \wedge \square(\neg s_{\mathrm{halt}}))\bigr).
$$

## Depends on

- [Deterministic channel machines](deterministic-channel-machines.md)
- [Metric interval temporal logic and its fragments](metric-interval-temporal-logic-and-fragments.md)
- [Reactive synthesis problems for timed logics](reactive-synthesis-problems-for-timed-logics.md)

## Proof depends on

None.

## Sources

- T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, "Real-Time Synthesis is Hard!", in *Formal Modeling and Analysis of Timed Systems (FORMATS 2016)*, Lecture Notes in Computer Science 9884, pp. 105-120, Springer, 2016, doi:10.1007/978-3-319-44878-7_7 (not read; unverified); read as the authors' copy [hal-01344684v1](https://hal.sorbonne-universite.fr/hal-01344684v1), dated 19 July 2016, and the authors' full version [arXiv:1606.07124v1](https://arxiv.org/abs/1606.07124v1), dated 22 June 2016, whose page numbers are used: Section 3 (Finite-word reactive synthesis for MITL), pp. 9-11 and footnote 9. Convention note: the source writes $\Omega$ and $\Omega'$ without the explicit argument $(\mathcal{S})$, and leaves the ambient sets $b \in \Sigma_E$ in $\varphi_4$ and $a \in \Sigma_C$ in $\psi_4$ implicit on p. 10.
