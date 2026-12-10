# Strong soundness and completeness of S5

For any set $\Gamma$ of [modal formulas](../kripke-semantics/formula.md) over an atom set $A$ (with no finiteness condition on $\Gamma$), and any such formula $\varphi$, derivability from $\Gamma$ in S5 agrees with [local semantic consequence](locally-entails.md) over nonempty frames whose relation is an equivalence relation.

Write $\Gamma\vdash_{\mathrm{S5}}\varphi$ for [derivability from hypotheses](../normal-modal-logics/deduces.md). The calculus [S5](../normal-modal-logics/s5.md) adds all instances of $\Box\psi\to\psi$ and $\Diamond\psi\to\Box\Diamond\psi$ over normal modal logic K, where $\Diamond\psi$ abbreviates $\neg\Box\neg\psi$. A derivation from $\Gamma$ uses hypotheses, theorems proved without hypotheses, and modus ponens. Necessitation applies to theorems, not to an undischarged hypothesis.

The exact equivalence is

$$
\Gamma\vdash_{\mathrm{S5}}\varphi
\quad\Longleftrightarrow\quad
\forall (W,R),\, V,\, w\in W,\quad
\bigl(\forall\gamma\in\Gamma,\ (W,R,V),w\models\gamma\bigr)
\;\Longrightarrow\; (W,R,V),w\models\varphi .
$$

Here $(W,R)$ ranges over nonempty frames whose relation is an equivalence relation with $W$ in the same universe as $A$, and $V$ over all valuations on that frame. Every premise and the conclusion are evaluated at the **same** world. The left-to-right direction is soundness; the reverse is strong completeness. When $\Gamma$ is empty the semantic premise is vacuous. For theoremhood, see the separate [theoremhood and validity result](derivable-s5-iff.md).

## Sources

- [`Cslib.Modal.deduces_S5_iff`](https://github.com/facebookresearch/atlas-lean/blob/3886b6855080b5e7cd6e20919fa0cb32de8f501e/CSLibExt/Logics/Modal/Canonical.lean#L504-L509) and the defining clauses of [`Cslib.Modal.Deduces`](https://github.com/facebookresearch/atlas-lean/blob/3886b6855080b5e7cd6e20919fa0cb32de8f501e/CSLibExt/Logics/Modal/Hilbert.lean#L86-L96) and [`Cslib.Modal.LocallyEntails`](https://github.com/facebookresearch/atlas-lean/blob/3886b6855080b5e7cd6e20919fa0cb32de8f501e/CSLibExt/Logics/Modal/Canonical.lean#L329-L332).
