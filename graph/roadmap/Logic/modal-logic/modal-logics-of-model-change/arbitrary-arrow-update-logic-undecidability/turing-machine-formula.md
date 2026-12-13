# The arbitrary arrow update formula with common knowledge of a Turing machine

Let $A$ be a finite set of agents containing five distinct agents $a$, $\mathit{right}$, $\mathit{left}$, $\mathit{up}$ and $\mathit{down}$, and let $D = \{\mathit{left}, \mathit{right}, \mathit{up}, \mathit{down}\}$. Let $T = (\Lambda, S, \Delta)$ be a [Turing machine with a start state and an end state](turing-machines-with-an-end-state.md), with distinguished symbol $\alpha_0$ and start state $s_0$, let $s_{\mathit{void}}$ be a further state not in $S$, and write $\mathit{states} = S \cup \{s_{\mathit{void}}\}$ and $\mathit{symbols} = \Lambda$. Take pairwise distinct propositional variables, written like the objects they stand for: $s$ for each $s \in \mathit{states}$, $\alpha$ for each $\alpha \in \Lambda$, and $\mathit{pos}$, $\mathit{lpos}$ and $\mathit{rpos}$. The formulas below are formulas of [arbitrary arrow update logic with common knowledge](../arrow-update-logic-and-arbitrary-arrow-update.md) AAULC over these agents, with $\Diamond_x\varphi = \neg\Box_x\neg\varphi$, the usual Boolean abbreviations, $\top$ a fixed propositional tautology, $\bot = \neg\top$, and an empty conjunction read as $\top$. Here $C\varphi$ holds at a world $w$ of a model when $\varphi$ holds at every world reached from $w$ by a finite path, of length zero or more, of arrows of agents of $A$, as for common knowledge in [satisfaction in an epistemic model](../../epistemic-logic/sat.md). The formula of $T$ is

$$
\varphi_T = C\psi_{\mathit{grid}} \wedge C\psi_{\mathit{sane}} \wedge C\psi_T \wedge s_0 \wedge \mathit{pos},
$$

where

- the grid formula is $\psi_{\mathit{grid}} = \mathit{ref}_a \wedge \mathit{no\_other} \wedge \mathit{direction} \wedge \mathit{inverse} \wedge \mathit{commute}$, with $\mathit{INV} = \{(\mathit{left}, \mathit{right}), (\mathit{right}, \mathit{left}), (\mathit{up}, \mathit{down}), (\mathit{down}, \mathit{up})\}$, $\mathit{COMM} = (\{\mathit{up}, \mathit{down}\} \times \{\mathit{left}, \mathit{right}\}) \cup (\{\mathit{left}, \mathit{right}\} \times \{\mathit{up}, \mathit{down}\})$ and

    $$
    \begin{aligned}
    \mathit{ref}_a &= \Diamond_a\top \wedge [\Uparrow]\Box_a\Diamond_a\top,\\
    \mathit{no\_other} &= \bigwedge_{x \in A \setminus (D \cup \{a\})}\Box_x\bot,\\
    \mathit{direction} &= \bigwedge_{x \in D}\bigl(\Diamond_x\top \wedge [\Uparrow](\Diamond_x\Diamond_a\top \to \Box_x\Diamond_a\top)\bigr),\\
    \mathit{inverse} &= [\Uparrow]\Bigl(\Diamond_a\top \to \bigwedge_{(x,y) \in \mathit{INV}}\Box_x\Box_y\Diamond_a\top\Bigr),\\
    \mathit{commute} &= [\Uparrow]\bigwedge_{(x,y) \in \mathit{COMM}}(\Diamond_x\Diamond_y\Diamond_a\top \to \Box_y\Box_x\Diamond_a\top);
    \end{aligned}
    $$

- the sanity formula is $\psi_{\mathit{sane}} = \mathit{position}_1 \wedge \mathit{position}_2 \wedge \mathit{one\_state} \wedge \mathit{same\_state} \wedge \mathit{one\_symbol} \wedge \mathit{void\_state} \wedge \mathit{initial\_symbol} \wedge \mathit{unchanged}$, with

    $$
    \begin{aligned}
    \mathit{position}_1 &= \neg(\mathit{pos} \wedge \mathit{lpos}) \wedge \neg(\mathit{pos} \wedge \mathit{rpos}) \wedge \neg(\mathit{rpos} \wedge \mathit{lpos}),\\
    \mathit{position}_2 &= \bigl((\mathit{pos} \vee \mathit{rpos}) \to \Box_{\mathit{right}}\mathit{rpos}\bigr) \wedge \bigl((\mathit{pos} \vee \mathit{lpos}) \to \Box_{\mathit{left}}\mathit{lpos}\bigr),\\
    \mathit{one\_state} &= \bigvee_{s \in \mathit{states}}\Bigl(s \wedge \bigwedge_{s' \in \mathit{states} \setminus \{s\}}\neg s'\Bigr),\\
    \mathit{same\_state} &= \bigwedge_{s \in \mathit{states}}\bigl(s \to (\Box_{\mathit{left}}s \wedge \Box_{\mathit{right}}s)\bigr),\\
    \mathit{one\_symbol} &= \bigvee_{\alpha \in \mathit{symbols}}\Bigl(\alpha \wedge \bigwedge_{\beta \in \mathit{symbols} \setminus \{\alpha\}}\neg\beta\Bigr),\\
    \mathit{void\_state} &= (s_0 \vee s_{\mathit{void}}) \to \Box_{\mathit{down}}s_{\mathit{void}},\\
    \mathit{initial\_symbol} &= s_0 \to \alpha_0,\\
    \mathit{unchanged} &= \bigwedge_{\alpha \in \mathit{symbols}}\bigl((\neg\mathit{pos} \wedge \alpha) \to \Box_{\mathit{up}}\alpha\bigr);
    \end{aligned}
    $$

- and the transition formula is $\psi_T = \mathit{position\_change}_T \wedge \mathit{state\_change}_T \wedge \mathit{symbol\_change}_T$, with $(\alpha, s)$ ranging over $\Lambda \times S$ and

    $$
    \begin{aligned}
    \mathit{position\_change}_T &= \bigwedge_{\Delta_3(\alpha, s) = \mathit{left}}\bigl((\mathit{pos} \wedge s \wedge \alpha) \to \Box_{\mathit{up}}\Box_{\mathit{left}}\mathit{pos}\bigr) \wedge \bigwedge_{\Delta_3(\alpha, s) = \mathit{right}}\bigl((\mathit{pos} \wedge s \wedge \alpha) \to \Box_{\mathit{up}}\Box_{\mathit{right}}\mathit{pos}\bigr) \wedge \bigwedge_{\Delta_3(\alpha, s) = \mathit{remain}}\bigl((\mathit{pos} \wedge s \wedge \alpha) \to \Box_{\mathit{up}}\mathit{pos}\bigr),\\
    \mathit{state\_change}_T &= \bigwedge_{s' \in \mathit{states}}\ \bigwedge_{\Delta_2(\alpha, s) = s'}\bigl((\mathit{pos} \wedge s \wedge \alpha) \to \Box_{\mathit{up}}s'\bigr),\\
    \mathit{symbol\_change}_T &= \bigwedge_{\beta \in \mathit{symbols}}\ \bigwedge_{\Delta_1(\alpha, s) = \beta}\bigl((\mathit{pos} \wedge s \wedge \alpha) \to \Box_{\mathit{up}}\beta\bigr).
    \end{aligned}
    $$

The page assumes that the propositional variables named above are pairwise distinct, that $s_{\mathit{void}} \notin S$, the readings of $\top$, $\bot$, the empty conjunction and $C$ given above, and that $\mathit{states}$ and $\mathit{symbols}$ are $S \cup \{s_{\mathit{void}}\}$ and $\Lambda$. It departs from the printed definition in two places, as the Remarks say: its $\psi_{\mathit{grid}}$ has the conjunct $\mathit{no\_other}$, and its $\mathit{one\_state}$ negates $s'$ where the print negates $s$.

## Remarks

The source defines: "**Definition 7.** Let $T = (\Lambda, S, \Delta)$ be a Turing machine. The formula $\varphi_T$ is given by $\varphi_T := C\psi_{\mathit{grid}} \wedge C\psi_{\mathit{sane}} \wedge C\psi_T \wedge s_0 \wedge \mathit{pos}$, where $\psi\mathit{grid}$, $\psi_{\mathit{sane}}$ and $\psi_T$ are as shown in Tables 1–3." (Section 4, p. 377), after "For every state $s \in S \cup \{s_{\mathit{void}}\}$ and every element $\alpha \in \Lambda$ of the alphabet, we assume that $s, \alpha \in \mathcal P$. We are free to do this, since $\mathcal P$ is countably infinite, while $S$ and $\Lambda$ are finite." and "Additionally, we assume that $\mathit{pos}, \mathit{lpos}, \mathit{rpos} \in \mathcal P$." and "We also assume that there are five agents named $a$, $\mathit{right}$, $\mathit{left}$, $\mathit{up}$ and $\mathit{down}$ in $\mathcal A$." (p. 377). The dummy state $s_{\mathit{void}}$ enters with the run: "where $\mathit{run}^T(n, m) = (\alpha_0, s_{\mathit{void}}, 0)$ for all $m < 0$" (Section 3, p. 376). Of common knowledge the source says only "The semantics for most operators are as usual, so we omit their definitions." (Section 2, p. 374); its proof of Lemma 2 opens "Suppose $\mathcal M, w_0 \models \varphi_T$. Then, by definition, $\mathcal M, w_0 \models \psi_{\mathit{grid}} \wedge C\psi_{\mathit{sane}} \wedge C\psi_T \wedge \mathit{pos} \wedge s_0$." (p. 379), which takes $C\psi_{\mathit{grid}}$ to give $\psi_{\mathit{grid}}$ at $w_0$, as paths of length zero do.

Table 1 (p. 377) prints $\psi_{\mathit{grid}} := \mathit{ref}_a \wedge \mathit{direction} \wedge \mathit{inverse} \wedge \mathit{commute}$ and defines $\mathit{no\_other}$ on a line of its own, used in no printed formula, while the proofs treat it as a conjunct of $\psi_{\mathit{grid}}$: "We have defined $R_x = \emptyset$ for all $x \notin D \cup \{a\}$, so we also have $\mathcal M, w \models \mathit{no\ other}$." (proof of Lemma 1, showing $\psi_{\mathit{grid}}$, p. 379) and "Furthermore, the formula $\mathit{no\ other}$ implies that we cannot escape this grid, every reachable world represents some grid point $(n, m)$." (proof of Lemma 2, p. 379). Table 2 (p. 377) prints $\mathit{one\_state} := \bigvee_{s \in \mathit{states}}(s \wedge \bigwedge_{s' \in \mathit{states} \setminus \{s\}}\neg s)$, while the proofs read "$\mathit{one\_state}$ holds if at every $(n, m)$, the system is in exactly one state." (p. 378) and "The formula $\mathit{one\_state}$ says that every world is in exactly one state." (p. 380). Table 3 (p. 378) indexes its conjunctions by "$\{(s, \alpha) \mid \Delta_3(s, \alpha) = \mathit{left}\}$" and similarly, while $\Delta$ is defined on $\Lambda \times S$ (Definition 5, p. 376); the page writes $\Delta_k(\alpha, s)$. The source writes $\mathit{no\ other}$, $\mathit{one\ state}$ and the other names with spaces. The page adds the distinctness of the variables, $s_{\mathit{void}} \notin S$, the readings of $\top$, $\bot$, the empty conjunction, $C$, $\mathit{states}$ and $\mathit{symbols}$, and the two corrections.

## Depends on

- [Arrow update logic and arbitrary arrow update logic](../arrow-update-logic-and-arbitrary-arrow-update.md)
- [Satisfaction in an epistemic model](../../epistemic-logic/sat.md)
- [Turing machines with a start state and an end state](turing-machines-with-an-end-state.md)

## Proof depends on

None.

## Sources

- L. B. Kuijer, "Arbitrary arrow update logic with common knowledge is neither RE nor co-RE", in J. Lang (ed.), *Proceedings of the Sixteenth Conference on Theoretical Aspects of Rationality and Knowledge (TARK 2017)*, Electronic Proceedings in Theoretical Computer Science 251, 2017, pp. 373–381, <https://doi.org/10.4204/EPTCS.251.27>; read in the published version as distributed on arXiv (arXiv:1707.08754v1, <https://arxiv.org/abs/1707.08754v1>), whose page numbers are used: Section 2, p. 374; Section 3, p. 376; Section 4, Definition 7 and Tables 1–3, pp. 377–378, and the proofs of Lemmas 1 and 2, pp. 378–380.
