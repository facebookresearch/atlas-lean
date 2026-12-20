/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.DoubleCosetOperator

/-!
# The double coset operator `[Γ α Γ]_k` on modular forms

For an arithmetic subgroup `Γ` of `GL₂(ℝ)`, `k : ℤ` and `α ∈ GL₂(ℚ)`:

* `ModularForm.doubleCosetMap Γ α`: `f ↦ f ∣ [Γ α Γ]_k`, Mathlib's trace of the translate
  `f ∣[k] α`, for modular forms;
* `ModularForm.coe_doubleCosetMap_eq_sum`: it is `∑_{a ∈ t} f ∣[k] a` for any finite set `t` with
  `Γ α Γ` the disjoint union of the right cosets `Γ a`.

These are the modular-form counterparts of `CuspForm.doubleCosetMap` and
`CuspForm.coe_doubleCosetMap_eq_sum`; both sums come from
`ModularForm.sum_quotientFunc_translate_eq_sum`.
-/

@[expose] public section

open Matrix ConjAct Pointwise

namespace ModularForm

variable {k : ℤ}

/-- **The double coset operator $[\Gamma \alpha \Gamma]_k$ on modular forms.** Let $\Gamma$ be an
arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$, $k \in \mathbb{Z}$ and
$\alpha \in \mathrm{GL}_2(\mathbb{Q})$. For a modular form $f$ of weight $k$ for $\Gamma$,
$f \mid [\Gamma \alpha \Gamma]_k$ is the modular form of weight $k$ for $\Gamma$
$$f \mid [\Gamma \alpha \Gamma]_k = \sum_{\beta} f \mid_k \alpha \beta,$$
the sum over a set of representatives $\beta$ of the right cosets of
$\Gamma \cap \alpha^{-1} \Gamma \alpha$ in $\Gamma$, where $\mid_k$ is Mathlib's weight-$k$ slash
action, $(f \mid_k g)(\tau) = \det(g)^{k-1} (c\tau + d)^{-k} f(g\tau)$ for
$g = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ with $\det g > 0$; for $\det g < 0$ Mathlib's
slash also involves complex conjugation. It is defined as Mathlib's trace (`ModularForm.trace`)
from $\alpha^{-1} \Gamma \alpha$ to $\Gamma$ of the translate $f \mid_k \alpha$
(`ModularForm.translate`); `ModularForm.coe_doubleCosetMap_eq_sum` expresses it as the sum over
any decomposition of $\Gamma \alpha \Gamma$ into right cosets. It is the modular-form counterpart
of `CuspForm.doubleCosetMap`.

Source: generalizes J. S. Milne, *Modular Functions and Modular Forms*, course notes, version
1.31 (2017), <https://www.jmilne.org/math/CourseNotes/MF.pdf>, Chapter I, §5, p. 83, the action
(9) of a double coset on modular forms, with the outer factor $\det(\alpha)^{r-1}$ in weight
$2r$, stated there for $\Gamma(1)$ and $\Gamma(N)$ and $\alpha$ of positive determinant (the Hecke
algebra of p. 81). In that setting every representative has determinant $\det \alpha$, so his
outer factor and the power $\det^{r}$ of his slash combine into the power $\det^{2r-1}$ of
Mathlib's, and the sum here needs no extra factor. -/
noncomputable def doubleCosetMap (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (α : GL (Fin 2) ℚ) (f : ModularForm Γ k) : ModularForm Γ k :=
  haveI : (toConjAct (GeneralLinearGroup.map (Rat.castHom ℝ) α)⁻¹ • Γ).IsFiniteRelIndex Γ :=
    ⟨by
      rw [← Subgroup.inf_relIndex_right, inf_comm]
      exact Subgroup.IsArithmetic.relIndex_inf_conj_ne_zero Γ α⟩
  ModularForm.trace Γ (ModularForm.translate f (GeneralLinearGroup.map (Rat.castHom ℝ) α))

/-- **The double coset operator on modular forms as a sum over right cosets.** Let $\Gamma$ be an
arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$, $\alpha \in \mathrm{GL}_2(\mathbb{Q})$, and
$t$ a finite set with $\Gamma \alpha \Gamma = \bigcup_{a \in t} \Gamma a$, the right cosets
$\Gamma a$, $a \in t$, being pairwise disjoint. Then for every modular form $f$ of weight $k$ for
$\Gamma$, the modular form `doubleCosetMap Γ α f` (the trace from $\alpha^{-1} \Gamma \alpha$ to
$\Gamma$ of $f \mid_k \alpha$) is
$$f \mid [\Gamma \alpha \Gamma]_k = \sum_{a \in t} f \mid_k a,$$
with $\mid_k$ Mathlib's weight-$k$ slash action. In particular it does not depend on the
representatives.

Source: generalizes J. S. Milne, *Modular Functions and Modular Forms*, course notes, version
1.31 (2017), <https://www.jmilne.org/math/CourseNotes/MF.pdf>, Chapter I, §5, Lemma 5.30 and its
proof, p. 80, and p. 83, the action (9) on modular forms, stated there for a subgroup of finite
index of $\Gamma(1)$, $\alpha$ of positive determinant and weight $2r$. In Milne's setting every
$a \in t$ has determinant $\det \alpha$, so his outer factor $\det(\alpha)^{r-1}$ is absorbed by
Mathlib's slash. The proof is the one of `CuspForm.coe_doubleCosetMap_eq_sum`, through
`ModularForm.sum_quotientFunc_translate_eq_sum`. -/
theorem coe_doubleCosetMap_eq_sum (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (α : GL (Fin 2) ℚ) (f : ModularForm Γ k) {t : Finset (GL (Fin 2) ℝ)}
    (ht : (Γ : Set (GL (Fin 2) ℝ)) * {GeneralLinearGroup.map (Rat.castHom ℝ) α} *
        (Γ : Set (GL (Fin 2) ℝ)) = ⋃ a ∈ t, (Γ : Set (GL (Fin 2) ℝ)) * {a})
    (hdisj : ∀ a ∈ t, ∀ a' ∈ t,
      (((Γ : Set (GL (Fin 2) ℝ)) * {a}) ∩ ((Γ : Set (GL (Fin 2) ℝ)) * {a'})).Nonempty → a = a') :
    ⇑(doubleCosetMap Γ α f) = ∑ a ∈ t, ⇑f ∣[k] a := by
  have : (toConjAct (GeneralLinearGroup.map (Rat.castHom ℝ) α)⁻¹ • Γ).IsFiniteRelIndex Γ :=
    ⟨by
      rw [← Subgroup.inf_relIndex_right, inf_comm]
      exact Subgroup.IsArithmetic.relIndex_inf_conj_ne_zero Γ α⟩
  rw [doubleCosetMap, ModularForm.coe_trace]
  exact sum_quotientFunc_translate_eq_sum Γ α _ (ModularForm.coe_translate f _)
    (fun δ hδ => SlashInvariantFormClass.slash_action_eq f δ hδ) ht hdisj

end ModularForm
