# Pointed truth equivalence and countermodels for ALC reasoning

Fix sets $N_C$ of concept names and $N_R$ of role names. Use the
[raw translation](raw-multimodal-trees-and-alc-concepts-as-inverse-translations.md) $t$ with
indices $I=N_R$ and exactly one distinct atom $p_A$ for each $A\in N_C$, with no other atoms.
There are no individual names and no TBox.

On any nonempty set $\Delta$, an interpretation $\mathcal I$ assigns a subset
$A^{\mathcal I}\subseteq\Delta$ to each concept name and a relation
$r^{\mathcal I}\subseteq\Delta\times\Delta$ to each role. The subsets and relations are
arbitrary and may be empty. These interpretations correspond bijectively to Kripke models
$M=(\Delta,(R_r)_{r\in N_R},V)$ on the same set by

$$
R_r=r^{\mathcal I},\qquad V(p_A)=A^{\mathcal I}.
$$

For a concept $C$, write $C^{\mathcal I}$ for its extension. The constants $\top,\bot$ denote
$\Delta,\varnothing$, respectively. Negation takes the complement in $\Delta$, and
$\sqcap,\sqcup$ denote intersection and union. A point belongs to $(\exists r.C)^{\mathcal I}$
exactly when some $r^{\mathcal I}$-successor belongs to $C^{\mathcal I}$. It belongs to
$(\forall r.C)^{\mathcal I}$ exactly when every such successor belongs to $C^{\mathcal I}$.

For every corresponding pair $\mathcal I,M$, concept $C$ and point $d\in\Delta$,

$$
d\in C^{\mathcal I}\iff M,d\models t(C).
$$

Thus $C$ has nonempty extension in some interpretation if and only if $t(C)$ is satisfiable.
For any concepts $C,D$, subsumption $C\sqsubseteq D$, meaning $C^{\mathcal I}\subseteq D^{\mathcal I}$
in every interpretation, holds if and only if $t(C)\to t(D)$ is valid in multimodal $K_m$,
where $m=|N_R|$. Here $\varphi\to\psi$ abbreviates $\neg\varphi\vee\psi$, and validity means
truth at every world of every model on every nonempty set.

In both directions, the correspondence preserves the domain and the chosen point of each
satisfiability witness or countermodel to subsumption. In particular it preserves the size of
each such model, finite or infinite.

## Depends on

- [Raw multimodal trees and ALC concepts as inverse translations](raw-multimodal-trees-and-alc-concepts-as-inverse-translations.md)
- [Relational models with indexed accessibility relations](epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/rel-model.md)
- [Truth of a multimodal term at a world](truth-of-a-multimodal-term.md)
- [Satisfiable multimodal terms](satisfiable-multimodal-terms.md)
- [Multimodal $K_m$ as the set of valid terms](valid-multimodal-terms.md)

## Proof depends on

None beyond the recursive definitions.

## Expansion

Separate the correspondence on a fixed domain from the equivalences over all models. Include
points with no successors, where universal restrictions hold and existential restrictions fail.

## Related topics

- [ALC interpretation](alc-description-logic/interpretation.md), with the set of individual names empty
- [Concept satisfiability](alc-description-logic/concept-satisfiable.md) and [subsumption](alc-description-logic/is-subsumed-by.md), with the empty TBox

## Sources

The model bijection, pointwise equivalence and transport of witnesses and countermodels are
derived here. The following credits are background on the conventions only.

- ATLAS, [ALC concepts and interpretations](https://github.com/facebookresearch/atlas-lean/blob/ef71538492ad303b6c7319de238b025a49db8e66/library/CSLibExt/Logics/Modal/ALC.lean#L32-L45) (not read; unverified)
  and [satisfiability and subsumption](https://github.com/facebookresearch/atlas-lean/blob/ef71538492ad303b6c7319de238b025a49db8e66/library/CSLibExt/Logics/Modal/ALC.lean#L85-L94) (not read; unverified),
  for the indexed formulas with the empty TBox.
- M. Krötzsch, F. Simančík and I. Horrocks,
  [*A description logic primer*](https://arxiv.org/abs/1201.4089v1),
  arXiv:1201.4089v1 (2012), §§4–5, Tables 1–2 (not read; unverified).
