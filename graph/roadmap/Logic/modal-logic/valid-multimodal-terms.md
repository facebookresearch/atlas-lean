# Multimodal $K_m$ as the set of valid terms

Fix a set $P$ of proposition letters and a set $I$ of modality indices, with $m=|I|$. A [raw multimodal term](multimodal-terms.md) $\varphi$ over $P$ and $I$ is *valid* if it is [true](truth-of-a-multimodal-term.md) at every world of every model: for every nonempty set $W$, every [indexed relational model](epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/rel-model.md) $M$ with the set of worlds $W$ and every $w\in W$, $M,w\models\varphi$. Here $W$ ranges over **all** nonempty sets, and the relations $R_i$ of $M$ are arbitrary.

*Multimodal $K_m$* over $P$ and $I$ is the set of valid terms.

## Depends on

- [Raw terms of multimodal logic](multimodal-terms.md)
- [Truth of a multimodal term at a world](truth-of-a-multimodal-term.md)
- [Relational models with indexed accessibility relations](epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/rel-model.md)

## Proof depends on

This page gives a definition; there is no proof.

## Expansion

Compare the quantifier over all nonempty sets of worlds, and the name $K_m$ for the resulting set of terms, with the published definitions of validity and of the logic in the textbook cited below.

## Related topics

- [Satisfiable multimodal terms](satisfiable-multimodal-terms.md): a term is valid exactly when its negation is not satisfiable
- [Global validity in a Kripke model](kripke-semantics/valid.md): truth at every world of one fixed model with one relation

## Sources

- F. Montesi and M. Girlando, CSLib, *Semantics of Modal Logic*,
  [validity over a class of models](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Semantics.lean#L348-L361)
  for validity over a class of models with a fixed set of worlds. That the nonempty set of worlds varies as well, and that the definition is for raw terms, are conventions of this page.
- P. Blackburn, M. de Rijke, Y. Venema, *Modal Logic*, Cambridge University Press, 2001, §1.3, for validity (not read; unverified).
