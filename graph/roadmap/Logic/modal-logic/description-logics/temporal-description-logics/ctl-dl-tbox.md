# TBox semantics for branching-time description logics

A general TBox $\mathcal T$ is a finite set of inclusions $C\sqsubseteq D$ between [concepts](ctl-dl-concept.md) of the chosen fragment. In the temporal setting, the [ALC TBox condition](../../alc-description-logic/models-tbox.md) is global: a temporal interpretation is a model of $\mathcal T$ exactly when $C^{\mathcal I,w}\subseteq D^{\mathcal I,w}$ for every inclusion in $\mathcal T$ and every time node $w$. The empty TBox imposes no constraint.

Acyclic TBoxes are finite sets of definitions $A\equiv C$ with a concept name $A$ on the left. Each left-hand side occurs at most once, and the relation from $A$ to the names occurring in its defining concept has no cycle. A model satisfies $A^{\mathcal I,w}=C^{\mathcal I,w}$ at every time node for every definition.

A concept $C$ is satisfiable with respect to $\mathcal T$ when there is a model of $\mathcal T$ with $C^{\mathcal I,\varepsilon}\ne\varnothing$ at the root $\varepsilon$. Subsumption $\mathcal T\models C\sqsubseteq D$ asks instead whether the inclusion holds at **every** time node in every model of $\mathcal T$.

## Depends on

- [Concept extensions in a branching-time interpretation](ctl-dl-concept-extension.md)
- [ALC TBoxes](../../alc-description-logic/tbox.md)
- [Models of an ALC TBox](../../alc-description-logic/models-tbox.md)
- [Concept satisfiability in ALC](../../alc-description-logic/concept-satisfiable.md)
- [Concept subsumption in ALC](../../alc-description-logic/is-subsumed-by.md)

## Sources

- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Description Logics and Branching Time: a Troublesome Marriage,” *KR 2014*, AAAI Press, [author copy](https://www.informatik.uni-bremen.de/tdki/research/papers/2014/GJS-KR14.pdf), PDF p. 3 (§2, general TBoxes and root satisfiability) and p. 4 (§4, subsumption).
- V. Gutiérrez-Basulto, J. C. Jung and T. Schneider, “Lightweight Temporal Description Logics with Rigid Roles and Restricted TBoxes,” *IJCAI 2015*, pp. 3015–3021, [proceedings PDF](https://ijcai.org/proceedings/2015/0426.pdf), p. 3016 (§2, acyclic TBoxes, their models and reasoning problems).
