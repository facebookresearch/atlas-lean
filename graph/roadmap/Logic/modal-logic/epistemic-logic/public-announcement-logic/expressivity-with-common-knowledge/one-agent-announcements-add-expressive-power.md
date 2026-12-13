# Public announcements add expressive power to one-agent epistemic logic with common knowledge

Let there be a single agent $A$ and two distinct atoms $p$ and $q$. The [epistemic formula](../../formula.md) $\neg[p!]C_{\{A\}}\neg q$, where $\neg$ is [negation](../../not.md), is not expressible by any set of [announcement-free formulas](announcement-free-epistemic-formulas.md): there is no set $T$ of announcement-free formulas such that, for every [epistemic model](../../model.md) $M$ over these atoms and this agent, with an arbitrary accessibility relation $R_A$, and every world $w$ of $M$, $M, w \models \psi$ for every $\psi \in T$ if and only if $M, w \models \neg[p!]C_{\{A\}}\neg q$, under [satisfaction](../../sat.md) of epistemic formulas. By [common knowledge after an announcement](../../../modal-logics-of-model-change/public-announcements/sat-announce-common.md), with $\varphi = p$ and $\psi = \neg q$, and the clauses of satisfaction for $[p!]\neg q$, the formula $\neg[p!]C_{\{A\}}\neg q$ holds at $w$ exactly when $p$ holds at $w$ and $q$ holds at some world reached from $w$ by a finite chain of $R_A$-steps, the chain with no steps included, each step to a world where $p$ holds.

The page assumes that the agents are exactly $A$ and the atoms exactly $p$ and $q$, and that the source's public announcement $[\mathit{Pub}\ p]$ is the announcement $[p!]$ of epistemic formulas and $\Box^*$ is $C_{\{A\}}$.

## Remarks

The source states: "In the first result, let $\mathcal A$ be a singleton $\{A\}$. We drop the $A$ from the notation. **Theorem 6.4.** The $\mathcal L_1(\Sigma_{\mathrm{pub}})$ sentence $\langle \mathit{Pub}\ p\rangle\Diamond^*q$ is not expressible in $\mathcal L_1$, even by a set of sentences." (p. 140), with the abbreviations "$\Diamond^*_{\mathcal B} = \neg\Box^*_{\mathcal B}\neg\varphi$, and $\langle\pi\rangle\varphi = \neg[\pi]\neg\varphi$" (p. 110). It explains expressibility by a set of sentences for another sentence $\chi$: "there is no set $T$ of sentences of $\mathcal L_1(\Sigma_{\mathrm{pub}})$ such that for every state, $(\mathbf S, s)$, $(\mathbf S, s) \models \psi$ for each $\psi \in T$ iff $(\mathbf S, s) \models \langle \mathit{Pri}^A\ p\ \mathsf{true}\rangle\Diamond^*_A\Diamond_B\neg p$." (p. 113). Its proof opens "We first show that $\langle \mathit{Pub}\ p\rangle\Diamond^*q$ is not expressible by any single sentence of $\mathcal L_1$ of rank $n$." and sets, in the models it builds, "$p$ to true everywhere except $a_{n+2}$ and $q$ true only at $a_0$" (p. 140).

The source fixes "a set $\mathsf{AtSen}$ of atomic sentences and also a set $\mathcal A$ of agents" (p. 100) and does not restrict $\mathsf{AtSen}$ for this theorem; the page adds that the atoms are exactly $p$ and $q$, and the reading of $[\mathit{Pub}\ p]$ as $[p!]$.

## Depends on

- [Epistemic formulas](../../formula.md)
- [Negation of epistemic formulas](../../not.md)
- [Announcement-free epistemic formulas](announcement-free-epistemic-formulas.md)
- [Epistemic models](../../model.md)
- [Satisfaction in an epistemic model](../../sat.md)
- [Common knowledge after an announcement](../../../modal-logics-of-model-change/public-announcements/sat-announce-common.md)

## Proof depends on

- [Rank of announcement-free formulas](rank-of-announcement-free-formulas.md)
- [The n-round game between two pointed epistemic models](n-round-game-on-pointed-epistemic-models.md)
- [A winning strategy for II in the n-round game preserves announcement-free formulas of rank at most n](winning-strategy-preserves-formulas-of-bounded-rank.md)

## Sources

- A. Baltag, L. S. Moss and S. Solecki, "Logics for Epistemic Actions: Completeness, Decidability, Expressivity", *Logics* 1(2):97–147, 2023, [doi:10.3390/logics1020006](https://doi.org/10.3390/logics1020006), which its authors intended as the journal version of their TARK 1998 paper; read in the publisher's open-access PDF as revised on 27 June 2023, whose result and page numbers are used: Section 2.1, p. 100, the sets of atoms and agents; Section 3.1, p. 110, the abbreviations; Section 3.2, p. 113, expressibility by a set of sentences; Section 6.2.1, p. 140, Theorem 6.4, and pp. 140–141, its proof.
