# Truth of a multimodal term at a world

Let $P$ be a set of proposition letters, $I$ a set of modality indices, and
$M=(W,(R_i)_{i\in I},V)$ an [indexed relational model](epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/rel-model.md): $W$ is a nonempty set of worlds, each $R_i$ is an arbitrary subset of $W\times W$, and $V(p)\subseteq W$ for $p\in P$. There are no conditions relating the different $R_i$. For a [raw term](multimodal-terms.md) $\varphi$ over $P$ and $I$ and a world $w\in W$, the relation $M,w\models\varphi$ ($\varphi$ is *true* at $w$ in $M$) is defined by recursion on $\varphi$, for all worlds at once:

- $M,w\models p$ if and only if $w\in V(p)$, for $p\in P$;
- $M,w\models\top$ always, and $M,w\models\bot$ never;
- $M,w\models\neg\varphi$ if and only if $M,w\models\varphi$ fails;
- $M,w\models\varphi\wedge\psi$ if and only if $M,w\models\varphi$ and $M,w\models\psi$;
- $M,w\models\varphi\vee\psi$ if and only if $M,w\models\varphi$ or $M,w\models\psi$;
- for $i\in I$,

    $$
    \begin{aligned}
    M,w\models\langle i\rangle\varphi
     &\iff \exists v\in W\; ((w,v)\in R_i \land M,v\models\varphi),\\
    M,w\models[i]\varphi
     &\iff \forall v\in W\; ((w,v)\in R_i \implies M,v\models\varphi).
    \end{aligned}
    $$

If $w$ has no $R_i$-successor, then $\langle i\rangle\varphi$ is false and $[i]\varphi$ is true at $w$.

## Depends on

- [Raw terms of multimodal logic](multimodal-terms.md)
- [Relational models with indexed accessibility relations](epistemic-logic-model-change-and-belief-revision/modal-logics-of-model-change/rel-model.md)

## Proof depends on

This page gives a definition; there is no proof.

## Sources

- F. Montesi and M. Girlando, CSLib, *Semantics of Modal Logic*,
  [model and satisfaction](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Semantics.lean#L18-L30)
  and [Boolean truth conditions](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Semantics.lean#L57-L102).
- F. Montesi, CSLib, *Unary Modal Logic*,
  [`Satisfies.dynDiamond_iff_exists` and `Satisfies.dynBox_iff_forall`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Logics/Modal/Unary/Basic.lean#L36-L43),
  with [`Frame.ofRelations_diagonal_iff`](https://github.com/leanprover/cslib/blob/22b39634cb3dc80d829683ad1f65c5680b722309/Cslib/Foundations/Semantics/Frame/Basic.lean#L99-L112).
  These links cover the truth conditions listed above for the formulas of CSLib, where truth, conjunction and the box are defined operations. Taking the conditions as clauses of a recursion on raw terms is a convention of this page.
- P. Blackburn, M. de Rijke, Y. Venema, *Modal Logic*, Cambridge University Press, 2001, §1.3, for models and truth at a world (not read; unverified).
