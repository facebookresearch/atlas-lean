# A single global concept for an ALC TBox

For a finite [TBox](../../alc-description-logic/tbox.md) $T=\{C_i\sqsubseteq D_i\mid 1\le i\le m\}$ let $\widehat C_T=\bigsqcap_{i=1}^m(\neg C_i\sqcup D_i)$, with empty conjunction $\top$. An ALC interpretation $\mathcal I$ [models](../../alc-description-logic/models-tbox.md) $T$ if and only if $\widehat C_T^{\mathcal I}=\Delta^{\mathcal I}$. Thus the single terminological axiom $\widehat C_T\doteq\top$ has the same models as $T$.

**Proof idea.** Inclusion is tested at every domain element: at each element the inclusion $C_i\sqsubseteq D_i$ requires the condition $\neg C_i\sqcup D_i$. A terminological equality $C\doteq D$ is the pair of inclusions $C\sqsubseteq D$ and $D\sqsubseteq C$; the two conjuncts for that pair are exactly the ones used in the survey's equality presentation.

## Depends on

- [Concept](../../alc-description-logic/concept.md)
- [TBox](../../alc-description-logic/tbox.md)
- [Models TBox](../../alc-description-logic/models-tbox.md)

## Proof depends on

None.

## Sources

- F. Baader and U. Sattler, “An overview of tableau algorithms for description logics”, *Studia Logica* 69(1):5–40, 2001, <https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf>, §5, Definition 4 (p. 15), and §5.2, reduction to one axiom (pp. 17–18 in the linked copy).
- M. Krötzsch, F. Simančík and I. Horrocks, “A Description Logic Primer”, arXiv:1201.4089v1, <https://arxiv.org/pdf/1201.4089v1>, §4, Table 2 (p. 11) (the set-theoretic meanings of inclusion and equality axioms).
