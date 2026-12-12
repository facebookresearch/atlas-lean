# The domino problem of a minimal blueprint reduces to the domino problem of a quasi-isometric model

If a minimal, finitely presented, strongly connected blueprint has a model graph quasi-isometric to the model graph of a model of another finitely presented, strongly connected blueprint, then its domino problem many-one reduces to the domino problem of that model.

**Theorem (Barbieri and Bitar).** Let $\Gamma_1$ and $\Gamma_2$ be finitely presented, strongly connected [blueprints](blueprints-and-their-models.md) and let $\varphi_2 \in \mathcal{M}(\Gamma_2)$. Suppose that $\Gamma_1$ is minimal and that some model $\varphi_1 \in \mathcal{M}(\Gamma_1)$ has a model graph $G(\Gamma_1, \varphi_1)$ [quasi-isometric](quasi-isometric-blueprints.md) to $G(\Gamma_2, \varphi_2)$. Then the $\Gamma_1$-domino problem many-one reduces to the $\varphi_2$-domino problem ([domino problems of a blueprint](subshifts-and-the-domino-problem-on-a-blueprint.md)): there is a total computable map from the inputs of the first problem to those of the second that preserves the answer (Theorem 5.6 of the source).

Unlike [the invariance theorem for quasi-isometric blueprints](domino-problem-is-a-quasi-isometry-invariant.md), only one pair of model graphs is assumed quasi-isometric; minimality of $\Gamma_1$ replaces the comparison of all models.

## Depends on

- [Blueprints, their models and model graphs](blueprints-and-their-models.md)
- [Subshifts of finite type on a blueprint and its domino problem](subshifts-and-the-domino-problem-on-a-blueprint.md)
- [Strongly connected and quasi-isometric blueprints](quasi-isometric-blueprints.md)

## Proof depends on

None.

## Expansion

The source's proof applies its encoding theorem for quasi-isometries (Theorem 4.7) with the roles of the two blueprints exchanged: from a finite set $\mathcal{F}$ of forbidden patterns for $\Gamma_1$ and an integer $\widehat{N}$ chosen once from the quasi-isometry between $G(\Gamma_1, \varphi_1)$ and $G(\Gamma_2, \varphi_2)$, it computes the finite set of forbidden patterns of the $\Gamma_2$-subshift $\mathtt{QI}(\mathcal{F}, \widehat{N})$. If $X[\Gamma_1, \mathcal{F}] \ne \varnothing$, minimality gives $X[\Gamma_1, \varphi_1, \mathcal{F}] \ne \varnothing$ (Lemma 5.4 and Corollary 5.5: a nonempty $\varphi$-subshift stays nonempty for every model in the closure of the orbit of $\varphi$), and the theorem gives a configuration of $\mathtt{QI}(\mathcal{F}, \widehat{N})$ on $\varphi_2$. Conversely, a configuration on $\varphi_2$ yields, by the last part of Theorem 4.7, a model $\varphi^*$ of $\Gamma_1$ with $X[\Gamma_1, \varphi^*, \mathcal{F}] \ne \varnothing$. As for the invariance theorem, the forbidden patterns produced need not be nearest-neighbor. A complete expansion states Lemma 5.4 and Theorem 4.7 as pages and links them.

## Sources

- S. Barbieri and N. Bitar, "A general framework for quasi-isometries in symbolic dynamics beyond groups", *Journal of Modern Dynamics* 22:417–467, 2026, doi:10.3934/jmd.2026011; read in arXiv:2504.05194v2, with the numbering of that version: Theorem 5.6 of Section 5.1 with its proof, Lemma 5.4 and Corollary 5.5, and Theorem 4.7.
