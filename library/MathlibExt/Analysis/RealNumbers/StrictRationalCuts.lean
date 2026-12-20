/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.CompleteField
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Real numbers as strict rational lower cuts

Here a rational endpoint is excluded from its lower cut. The real supremum of the
embedded cut recovers the endpoint, whether or not the endpoint is rational.
-/

public section

open Set

namespace Rat

/-- **Strict rational lower cut.**
A set $S$ of rational numbers is a strict lower cut if it is nonempty, bounded above
in $\mathbb Q$, closed under passing to smaller rational numbers, and the supremum
of its image in $\mathbb R$ does not belong to that image.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §1.2, Exercise 1.2.15(b), p. 35,
https://www.jirka.org/ra/, specifies this excluded-endpoint convention. -/
@[expose] def IsStrictLowerCut (s : Set ℚ) : Prop :=
  s.Nonempty ∧ BddAbove s ∧ IsLowerSet s ∧
    sSup ((Rat.cast : ℚ → ℝ) '' s) ∉ (Rat.cast : ℚ → ℝ) '' s

/-- **Recovering a strict cut from its real supremum.**
Let $S$ be a strict rational lower cut and let $y$ be the supremum of its image in
$\mathbb R$. Then $S$ consists of exactly the rational numbers strictly below $y$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.2, Exercise 1.2.15(a,b), p. 35, https://www.jirka.org/ra/. Part (b) asks for a real endpoint.
Identifying it as this supremum using part (a) is derived here. -/
theorem IsStrictLowerCut.eq_lt_sSup {s : Set ℚ} (h : IsStrictLowerCut s) :
    s = {q : ℚ | (q : ℝ) < sSup ((Rat.cast : ℚ → ℝ) '' s)} := by
  obtain ⟨hne, hb, hl, hout⟩ := h
  ext q
  constructor
  · intro hq
    have hq' : (q : ℝ) ∈ (Rat.cast : ℚ → ℝ) '' s := mem_image_of_mem _ hq
    exact lt_of_le_of_ne (le_csSup (Rat.cast_mono.map_bddAbove hb) hq') (fun e ↦ hout (e ▸ hq'))
  · intro hq
    change (q : ℝ) < sSup ((Rat.cast : ℚ → ℝ) '' s) at hq
    obtain ⟨_, ⟨t, ht, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup (hne.image (Rat.cast : ℚ → ℝ)) hq
    exact hl (Rat.cast_lt.mp hgt).le ht

/-- **Real endpoints characterize strict rational lower cuts.**
A subset $S$ of $\mathbb Q$ is a strict lower cut if and only if there is a real $y$
such that $S$ consists of the rational numbers strictly below $y$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.2, Exercise 1.2.15(a–c), p. 35, https://www.jirka.org/ra/. The forward implication is posed
in part (b); the converse characterization is derived here. -/
theorem isStrictLowerCut_iff_exists_real_endpoint (s : Set ℚ) :
    IsStrictLowerCut s ↔ ∃ y : ℝ, s = {q : ℚ | (q : ℝ) < y} := by
  constructor
  · intro h
    exact ⟨_, h.eq_lt_sSup⟩
  · rintro ⟨x, rfl⟩
    have hsup : sSup ((Rat.cast : ℚ → ℝ) '' {q : ℚ | (q : ℝ) < x}) = x :=
      ConditionallyCompleteLinearOrderedField.inducedMap_self x
    refine ⟨exists_rat_lt x, ?_, ?_, ?_⟩
    · obtain ⟨r, hr⟩ := exists_rat_gt x
      exact ⟨r, fun q hq ↦ Rat.cast_le.mp (le_of_lt (lt_trans hq hr))⟩
    · intro r q hqr hr
      change (r : ℝ) < x at hr
      change (q : ℝ) < x
      exact (Rat.cast_le.mpr hqr).trans_lt hr
    · rw [hsup]
      rintro ⟨q, hq, rfl⟩
      exact lt_irrefl (q : ℝ) (show (q : ℝ) < (q : ℝ) from hq)

/-- **Order isomorphism between the reals and strict rational lower cuts.**
The map taking a real $x$ to the set of rationals below $x$ is a bijection onto the
strict rational lower cuts. It preserves and reflects order when the cuts are ordered
by inclusion; its inverse takes the supremum in $\mathbb R$ of the embedded cut.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§1.2, Exercise 1.2.15(c), p. 35, https://www.jirka.org/ra/. Part (c) asks for a bijection. The
order-isomorphism formulation is derived here, with the inverse given by parts (a,b). -/
@[expose] noncomputable def realStrictLowerCutOrderIso :
    ℝ ≃o {s : Set ℚ // IsStrictLowerCut s} where
  toFun x := ⟨{q : ℚ | (q : ℝ) < x}, (isStrictLowerCut_iff_exists_real_endpoint _).mpr ⟨x, rfl⟩⟩
  invFun s := sSup ((Rat.cast : ℚ → ℝ) '' s.val)
  left_inv x := ConditionallyCompleteLinearOrderedField.inducedMap_self x
  right_inv s := Subtype.ext s.property.eq_lt_sSup.symm
  map_rel_iff' := by
    intro x y
    change ({q : ℚ | (q : ℝ) < x} ⊆ {q : ℚ | (q : ℝ) < y}) ↔ x ≤ y
    constructor
    · intro hs
      by_contra! hy
      obtain ⟨q, hyq, hqx⟩ := exists_rat_btwn hy
      exact hyq.not_gt (hs hqx)
    · intro h q hq
      exact lt_of_lt_of_le (show (q : ℝ) < x from hq) h

end Rat
