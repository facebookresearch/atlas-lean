# Public announcements add expressive power to two-agent epistemic logic with common knowledge on S5 models

Let there be two distinct agents $A$ and $B$ and two distinct atoms $p$ and $q$. The [epistemic formula](../../formula.md) $\neg[p!]C_{\{A,B\}}\neg q$, where $\neg$ is [negation](../../not.md), is not expressible by any set of [announcement-free formulas](announcement-free-epistemic-formulas.md), even on [S5](../../is-s5.md) models: there is no set $T$ of announcement-free formulas such that, for every [epistemic model](../../model.md) $M$ over these atoms and agents whose accessibility relations $R_A$ and $R_B$ are equivalence relations, and every world $w$ of $M$, $M, w \models \psi$ for every $\psi \in T$ if and only if $M, w \models \neg[p!]C_{\{A,B\}}\neg q$, under [satisfaction](../../sat.md) of epistemic formulas. By [common knowledge after an announcement](../../../modal-logics-of-model-change/public-announcements/sat-announce-common.md), with $\varphi = p$ and $\psi = \neg q$, and the clauses of satisfaction for $[p!]\neg q$, the formula $\neg[p!]C_{\{A,B\}}\neg q$ holds at $w$ exactly when $p$ holds at $w$ and $q$ holds at some world reached from $w$ by a finite chain of $R_A$- and $R_B$-steps, the chain with no steps included, each step to a world where $p$ holds.

The page assumes that the agents are exactly $A$ and $B$ and the atoms exactly $p$ and $q$, and that the source's public announcement $[\mathit{Pub}\ p]$ is the announcement $[p!]$ of epistemic formulas and $\Box^*_{A,B}$ is $C_{\{A,B\}}$.

## Remarks

The source states: "**Theorem 6.5.** The $\mathcal L_1(\Sigma_{\mathrm{pub}})$ sentence $\langle \mathit{Pub}\ p\rangle\Diamond^*_{A,B}q$ is not expressible by any set of sentences of $\mathcal L_1$, even on the class of models in which $\xrightarrow{A}$ and $\xrightarrow{B}$ are equivalence relations." (p. 141), where "(Without abbreviations, this sentence would be $\neg[\mathit{Pub}\ p]\Box^*_{A,B}\neg q$.)" (p. 112). It explains expressibility by a set of sentences for another sentence $\chi$: "there is no set $T$ of sentences of $\mathcal L_1(\Sigma_{\mathrm{pub}})$ such that for every state, $(\mathbf S, s)$, $(\mathbf S, s) \models \psi$ for each $\psi \in T$ iff $(\mathbf S, s) \models \langle \mathit{Pri}^A\ p\ \mathsf{true}\rangle\Diamond^*_A\Diamond_B\neg p$." (p. 113). The proof uses the models of its examples, "Let $C_n$ be as defined in Section 3.2 above." (p. 141), for which the source writes "In our following examples, we will more specifically fix our set $\mathsf{AtSen}$ of atomic sentences to be a two-element set $\{p, q\}$, and fix the set $\mathcal A$ of agents to be the two-element set $\{A, B\}$." (p. 111). It ends "We use the same idea as in Theorem 6.4 to show that $\langle \mathit{Pub}\ p\rangle\Diamond^*q$ is not expressible by any set of sentences of $\mathcal L_1$. In fact, virtually the same proof goes through." (p. 141).

The source's claims beyond the statement above. "However, we must use two agents: with one agent and an equivalence relation $\Box^*\varphi$ is equivalent to $\Box\varphi$. Thus, every sentence in $\mathcal L_1(\Sigma_{\mathrm{pub}})$ on one-agent equivalence relations is equivalent to a purely modal sentence." (p. 141).

The source does not restrict the atoms and agents in the statement of the theorem; the page adds that they are exactly those of the source's examples, and the reading of $[\mathit{Pub}\ p]$ as $[p!]$.

## Depends on

- [Epistemic formulas](../../formula.md)
- [Negation of epistemic formulas](../../not.md)
- [Announcement-free epistemic formulas](announcement-free-epistemic-formulas.md)
- [Epistemic models](../../model.md)
- [Is S5](../../is-s5.md)
- [Satisfaction in an epistemic model](../../sat.md)
- [Common knowledge after an announcement](../../../modal-logics-of-model-change/public-announcements/sat-announce-common.md)

## Proof depends on

- [Rank of announcement-free formulas](rank-of-announcement-free-formulas.md)
- [The n-round game between two pointed epistemic models](n-round-game-on-pointed-epistemic-models.md)
- [A winning strategy for II in the n-round game preserves announcement-free formulas of rank at most n](winning-strategy-preserves-formulas-of-bounded-rank.md)
- [The cycle models with alternating agents](cycle-models-with-alternating-agents.md)
- [Where q stays reachable after announcing p in the cycle models](announcing-p-in-the-cycle-models.md)

## Sources

- A. Baltag, L. S. Moss and S. Solecki, "Logics for Epistemic Actions: Completeness, Decidability, Expressivity", *Logics* 1(2):97–147, 2023, [doi:10.3390/logics1020006](https://doi.org/10.3390/logics1020006), which its authors intended as the journal version of their TARK 1998 paper; read in the publisher's open-access PDF as revised on 27 June 2023, whose result and page numbers are used: Section 3.2, pp. 111–113, the models $C_n$, the evaluation of the sentence in them and expressibility by a set of sentences; Section 6.2.2, p. 141, Theorem 6.5, its proof and the remark on one agent.
