# Announcement-free epistemic formulas

An [epistemic formula](../../formula.md) is *announcement-free* when no public announcement $[\varphi!]\psi$ occurs in it. By recursion on formulas: every atom is announcement-free, and so is $\bot$; an implication $\varphi \to \psi$ is announcement-free when $\varphi$ and $\psi$ are; for an agent $i$ and a set $G$ of agents, $K_i\varphi$ and $C_G\varphi$ are announcement-free when $\varphi$ is; and no announcement $[\varphi!]\psi$ is announcement-free.

The page assumes that the source's language $\mathcal L_1$ of multi-agent modal logic with common knowledge, whose sentences are built from $\mathsf{true}$ and the atoms by $\neg$, $\wedge$, the boxes $\Box_A$ for agents $A$ and the common-knowledge operators $\Box^*_{\mathcal B}$ for sets $\mathcal B$ of agents, is read as the announcement-free formulas: $\neg\varphi$ as the [negation](../../not.md) $\varphi \to \bot$, $\varphi \wedge \psi$ as $\neg(\varphi \to \neg\psi)$, $\mathsf{true}$ as $\neg\bot$, $\Box_A$ as $K_A$ and $\Box^*_{\mathcal B}$ as $C_{\mathcal B}$, and conversely $\bot$ as $\neg\mathsf{true}$ and $\varphi \to \psi$ as $\neg(\varphi \wedge \neg\psi)$.

## Remarks

The source states: "Recall that $\mathcal L_1$ in this paper is multi-agent modal logic together with the common-knowledge operators $\Box^*_{\mathcal B}$ for sets of agents." (p. 139). Its Figure 1 lists the sentences "$\mathsf{true}$", "$p_i$", "$\neg\varphi$", "$\varphi \wedge \psi$", "$\Box_A\varphi$", "$\Box^*_{\mathcal B}\varphi$" and "$[\pi]\varphi$" of the language $\mathcal L(\Sigma)$, with the note "For $\mathcal L_1(\Sigma)$, we drop the $\pi^*$ construct." (p. 110), and the text gives the abbreviations "$\mathsf{false} = \neg\mathsf{true}$" and "$\varphi \to \psi = \neg(\varphi \wedge \neg\psi)$" (p. 110).

The source writes $\mathcal L_1$ in the connectives $\mathsf{true}$, $\neg$, $\wedge$, $\Box_A$ and $\Box^*_{\mathcal B}$; the page adds the reading of $\mathcal L_1$ as the announcement-free epistemic formulas.

## Depends on

- [Epistemic formulas](../../formula.md)
- [Negation of epistemic formulas](../../not.md)

## Proof depends on

None.

## Sources

- A. Baltag, L. S. Moss and S. Solecki, "Logics for Epistemic Actions: Completeness, Decidability, Expressivity", *Logics* 1(2):97–147, 2023, [doi:10.3390/logics1020006](https://doi.org/10.3390/logics1020006), which its authors intended as the journal version of their TARK 1998 paper; read in the publisher's open-access PDF as revised on 27 June 2023, whose result and page numbers are used: Section 3.1, p. 110, Figure 1 and the abbreviations; Section 6.2, p. 139, the language $\mathcal L_1$.
