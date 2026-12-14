# The squaring translation of formulas without existential quantifiers

For a first-order formula $\varphi$ of the language of [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md) in which the quantifier $\exists$ does not occur, the formula $\varphi^*$ is defined by induction on $\varphi$, where $\theta^2$ denotes $\theta \,\&\, \theta$:

- if $\varphi$ is atomic, then $\varphi^* = \varphi^2$;
- $\bot^* = \bot$;
- $(\psi \wedge \chi)^* = \psi^* \wedge \chi^*$ and $(\psi \,\&\, \chi)^* = \psi^* \,\&\, \chi^*$;
- $(\psi \to \chi)^* = (\psi^* \to \chi^*)^2$;
- $((\forall x)\chi)^* = ((\forall x)\chi^*)^2$.

The connectives $\neg$, $\vee$, $\leftrightarrow$ and $\top$ are abbreviations, $\neg\varphi = \varphi \to \bot$, $\varphi \vee \psi = ((\varphi \to \psi) \to \psi) \wedge ((\psi \to \varphi) \to \varphi)$, $\varphi \leftrightarrow \psi = (\varphi \to \psi) \wedge (\psi \to \varphi)$ and $\top = \neg\bot$, so $\varphi^*$ is computed after unfolding them.

## Remarks

The source's Definition 2 reads: "Let $\varphi$ be a formula. We define $\varphi^*$, inductively, as follows:" (p. 18), followed by the clauses above for atomic formulas, $\bot$, $\wedge$, $\&$, $\to$ and $\forall$ and no clause for $\exists$, while its first-order language has both quantifiers: "we have the “classical” quantifiers $\forall, \exists$" (Section 2.3, p. 7). The page therefore defines $\varphi^*$ only for formulas without $\exists$. The source writes $\varphi^2$ without defining it; the page reads $\theta^2$ as $\theta \,\&\, \theta$.

## Depends on

- [First-order nilpotent minimum logic over NM-chains](first-order-nilpotent-minimum-logic.md)

## Proof depends on

None.

## Sources

- M. Bianchi, "First-order nilpotent minimum logics: first steps", *Archive for Mathematical Logic* 52(3–4):295–316, 2013, doi:10.1007/s00153-012-0317-4; read as arXiv:1103.6025v2, <https://arxiv.org/abs/1103.6025v2>, whose page numbers are cited: Section 2.1, p. 3 (the derived connectives), Section 2.3, p. 7 (the first-order language), and Definition 2, p. 18.
