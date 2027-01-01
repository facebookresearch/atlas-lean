# Expansion of raw multimodal terms preserves truth

Let $P$ be a set of proposition letters and $I$ a set of modality indices. Define a map $e$ from the [raw multimodal terms](multimodal-terms.md) to the [indexed unary modal formulas](undecidable-modal-logics/formula-3.md) over the same atoms and indices by recursion:

$$
\begin{aligned}
e(p)&=p, & e(\bot)&=\bot, & e(\top)&=\neg\bot,\\
e(\neg\varphi)&=\neg e(\varphi), & e(\varphi\vee\psi)&=e(\varphi)\vee e(\psi), & e(\varphi\wedge\psi)&=\neg(\neg e(\varphi)\vee\neg e(\psi)),\\
e(\langle i\rangle\varphi)&=\langle i\rangle e(\varphi), & e([i]\varphi)&=\neg\langle i\rangle\neg e(\varphi).
\end{aligned}
$$

For indexed unary modal formulas let truth at a world of an [indexed relational model](epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/rel-model.md) be given by the usual conditions for their constructors: at a world $w$,

- an atom $p$ is true if and only if $w\in V(p)$, and $\bot$ is not true;
- $\neg\chi$ is true if and only if $\chi$ is not true at $w$;
- $\chi\vee\chi'$ is true if and only if at least one of $\chi$ and $\chi'$ is true at $w$;
- $\langle i\rangle\chi$ is true if and only if $\chi$ is true at some $v$ with $(w,v)\in R_i$.

Then for every model $M$, every world $w$ of $M$ and every raw term $\varphi$,

$$
M,w\models\varphi\iff M,w\models e(\varphi),
$$

with [truth of raw terms](truth-of-a-multimodal-term.md) on the left. The map $e$ is not injective: $e(\top)=e(\neg\bot)$.

## Depends on

- [Raw terms of multimodal logic](multimodal-terms.md)
- [Truth of a multimodal term at a world](truth-of-a-multimodal-term.md)
- [Indexed unary modal formulas](undecidable-modal-logics/formula-3.md)
- [Relational models with indexed accessibility relations](epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/rel-model.md)

## Proof depends on

This node has no further prerequisites; the proof is an induction on the term.

## Expansion

- State the truth conditions of the indexed unary formulas in the form of the linked satisfaction relation of CSLib, for the frame whose relations are the $R_i$, and prove that they agree with the conditions listed above.
- Compare the abbreviations for truth, conjunction and the box, and the statement, with a published account of multimodal languages.

## Sources

- F. Montesi, CSLib, *Modal Logic*,
  [Boolean operations](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Basic.lean#L86-L106)
  and [dual modality](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Basic.lean#L167-L170), and F. Montesi and M. Girlando, CSLib, *Semantics of Modal Logic*,
  [model and satisfaction](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Semantics.lean#L18-L30), for the abbreviations and the truth conditions of the indexed formulas. The statement for raw terms is derived here.
