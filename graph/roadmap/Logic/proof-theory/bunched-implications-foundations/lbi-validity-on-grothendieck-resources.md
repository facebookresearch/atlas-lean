# Soundness and completeness of LBI for Grothendieck resources

Let $\Gamma$ be any bunch and $A$ any BI formula over the same countable set of propositional letters. Both may contain $\bot$. Let $\Phi_\Gamma$ be the formula of the bunch, with additive and multiplicative combinations read as $\wedge$ and $\ast$ and their units as $\top$ and $\mathrm{I}$, respectively.

LBI derives $\Gamma\vdash A$ if and only if, for every Grothendieck resource model $\mathcal G$ over this language and every world $m$ of $\mathcal G$,

$$
m\models_{\mathcal G}\Phi_\Gamma\quad\Longrightarrow\quad m\models_{\mathcal G} A,
$$

where $\models_{\mathcal G}$ denotes forcing in $\mathcal G$.

## Depends on

- [Formulas and bunches of BI](formulas-and-bunches-of-bi.md)
- [The sequent calculus LBI](sequent-calculus-lbi.md)
- [Grothendieck resource models](grothendieck-resource-models.md)

## Proof depends on

- [Persistence and the sheaf condition for BI forcing](locality-of-bi-forcing.md)
- [Replacing a bunch by its formula in LBI](lbi-bunch-as-formula.md): the conversion for a denumerably infinite alphabet.
- [Soundness and completeness of BI for BI-algebras](soundness-and-completeness-for-bi-algebras.md): for finite alphabets, including the empty alphabet, use its bunch clause for $\Gamma\vdash A$ and its single-formula clause for $\Phi_\Gamma\vdash A$.
- [Forcing on equivalence classes of BI formulas](grothendieck-bi-term-forcing.md)

## Sources

- D. Galmiche, D. Méry and D. Pym, [*The semantics of BI and resource tableaux*](https://www.cantab.net/users/david.pym/sem-res-tab.pdf), Mathematical Structures in Computer Science 15 (2005), 1033–1088, author copy received 31 March 2005, §2, Definitions 2.1–2.2 and Figure 1, pp. 5–6; §2.2, validity after Definition 2.10 and Theorem 2.5, p. 10 (sequent form).
- D. J. Pym, P. W. O'Hearn and H. Yang, [*Possible worlds and resources: the semantics of BI*](https://www.cantab.net/users/david.pym/POY-resource-tcs.pdf), Theoretical Computer Science 315 (2004), 257–305, author copy of 29 November 2002, §5.3, Propositions 19 and 20, pp. 33–36 (single-formula judgements in HBI).
