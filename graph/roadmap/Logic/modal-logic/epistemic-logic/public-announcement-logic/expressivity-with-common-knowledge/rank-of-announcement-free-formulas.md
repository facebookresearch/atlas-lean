# Rank of announcement-free formulas

The *rank* $|\varphi|$ of an [announcement-free formula](announcement-free-epistemic-formulas.md) $\varphi$ is the natural number defined by recursion on $\varphi$:

- $|p| = 0$ for every atom $p$, and $|\bot| = 0$;
- $|\varphi \to \psi| = \max(|\varphi|, |\psi|)$;
- $|K_i\varphi| = 1 + |\varphi|$ for every agent $i$, and $|C_G\varphi| = 1 + |\varphi|$ for every set $G$ of agents.

The page assumes these clauses as the source's rank read in the connectives of epistemic formulas, with $\Box_A$ as $K_A$, $\Box^*_{\mathcal B}$ as $C_{\mathcal B}$ and the diamonds $\Diamond_A\varphi = \neg\Box_A\neg\varphi$ and $\Diamond^*_{\mathcal B}\varphi = \neg\Box^*_{\mathcal B}\neg\varphi$.

## Remarks

The source states: "We define a *rank* $|\varphi|$ on sentences from $\mathcal L_1(\Sigma_{\mathrm{pri}})$. Let $|p| = 0$ for $p$ atomic, $|\neg\varphi| = |\varphi|$, $|\varphi \wedge \psi| = \max(|\varphi|, |\psi|)$, $|\Diamond_A\varphi| = 1 + |\varphi|$, for all $A \in \mathcal A$, and $|\Diamond^*_{\mathcal B}\varphi| = 1 + |\varphi|$ for all $\mathcal B \subseteq \mathcal A$." (p. 139), with the abbreviations "$\Diamond_A\varphi = \neg\Box_A\neg\varphi$" and "$\Diamond^*_{\mathcal B} = \neg\Box^*_{\mathcal B}\neg\varphi$" (p. 110).

The source gives its clauses for $\neg$, $\wedge$, $\Diamond_A$ and $\Diamond^*_{\mathcal B}$ and none for $\mathsf{true}$ or the boxes; the page adds the clauses for $\bot$, $\to$, $K_i$ and $C_G$.

## Depends on

- [Announcement-free epistemic formulas](announcement-free-epistemic-formulas.md)

## Proof depends on

None.

## Sources

- A. Baltag, L. S. Moss and S. Solecki, "Logics for Epistemic Actions: Completeness, Decidability, Expressivity", *Logics* 1(2):97–147, 2023, [doi:10.3390/logics1020006](https://doi.org/10.3390/logics1020006), which its authors intended as the journal version of their TARK 1998 paper; read in the publisher's open-access PDF as revised on 27 June 2023, whose result and page numbers are used: Section 3.1, p. 110, the abbreviations for the diamonds; Section 6.2, p. 139, the rank.
