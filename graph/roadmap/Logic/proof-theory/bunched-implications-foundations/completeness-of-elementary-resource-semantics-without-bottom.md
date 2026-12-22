# Completeness of the elementary resource semantics without bottom

For the fragment of BI without $\bot$, LBI is complete for elementary Kripke resource models: a $\bot$-free sequent $\Gamma \vdash \varphi$ that is valid in every elementary Kripke resource model is provable in LBI without $\bot$.

If the [bunch](formulas-and-bunches-of-bi.md) $\Gamma$ and the proposition $\varphi$ contain no occurrence of $\bot$, and for every [elementary Kripke resource model](elementary-kripke-resource-models.md) and every world $m$, $m \models \Phi_\Gamma$ gives $m \models \varphi$, then $\Gamma \vdash \varphi$ is provable in [LBI](sequent-calculus-lbi.md) without the rule ($\bot_L$).

## Depends on

- [Formulas and bunches of BI](formulas-and-bunches-of-bi.md)
- [Elementary Kripke resource models](elementary-kripke-resource-models.md)
- [The sequent calculus LBI](sequent-calculus-lbi.md)

## Proof depends on

None.

## Expansion

The converse is [soundness](soundness-of-elementary-resource-semantics.md). The restriction to $\bot$-free sequents is necessary; see [incompleteness with bottom](elementary-resource-semantics-is-incomplete-with-bottom.md).

For the smaller fragment without either $\bot$ or $\vee$, the Yoneda-style argument uses the [formula-world resource monoid](bi-disjunction-free-term-monoid.md) and its [forcing lemma](bi-disjunction-free-term-forcing.md) to prove [elementary completeness for single-formula antecedents](bi-disjunction-free-completeness.md). The formula-world induction fails at $\vee$ because a disjunction can entail itself without entailing either disjunct. It fails at $\bot$ because $\bot$ entails itself, whereas no world in an elementary resource model forces $\bot$.

The full $\bot$-free result still needs the prime-bunch term-model construction attributed to Pym’s monograph: the construction of an elementary resource model and a proof that its forcing relation handles disjunction and yields a countermodel for each underivable $\bot$-free sequent. The formula-world construction for the smaller fragment does not supply that step.

## Sources

- D. Galmiche, D. Méry and D. Pym, "The semantics of BI and resource tableaux", *Mathematical Structures in Computer Science* 15(6) (2005), 1033–1088, <https://doi.org/10.1017/S0960129505004858>; numbering from the author copy read (received 31 March 2005), <https://www.cantab.net/users/david.pym/sem-res-tab.pdf>: Theorem 2.4 (completeness of BI without $\bot$).
- D. J. Pym, P. W. O'Hearn and H. Yang, "Possible worlds and resources: the semantics of BI", *Theoretical Computer Science* 315(1) (2004), 257–305, <https://doi.org/10.1016/j.tcs.2003.11.020>; numbering from the author copy read (dated 29 November 2002), <https://www.cantab.net/users/david.pym/POY-resource-tcs.pdf>: Proposition 7 (completeness for the $(\bot, \vee)$-free fragment) and the paragraph after it, Section 3.5.
- A. V. Gheorghiu and D. J. Pym, "Semantical analysis of the logic of bunched implications", *Studia Logica* (2023), <https://doi.org/10.1007/s11225-022-10028-z>; read as arXiv:2210.05348v1, <https://arxiv.org/abs/2210.05348v1>: Section 6.2, Theorem 6.3 and the sentence after it.
