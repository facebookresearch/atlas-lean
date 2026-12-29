/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Regular
public import MathlibExt.SetTheory.Cardinal.LargeCardinal.WeaklyCompact
public import MathlibExt.SetTheory.InfinitaryCombinatorics.PartitionRelation
import MathlibExt.SetTheory.NoHomogeneousSetOfSuccessor

/-!
# Weak compactness, inaccessibility and linear orders

Weakly compact cardinals are inaccessible and have the linear order property.
For uncountable cardinals the partition relations for all smaller nontrivial colour sets
imply weak compactness.

## References

* J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder, July 22, 2024,
  Chapter 26, definition of the linear order property and Theorem 26.7 (not read; unverified).
-/

@[expose] public section

open Cardinal Order Set
open scoped Ordinal
open MathlibExt.Combinatorics.AlephOmegaPartitionSumErdosProblem1219Wanted (ArrowsPairs)

namespace MetaMathlibExt

/-- **Linear order property.** Every linear order of cardinality $\kappa$ contains a copy of
its initial ordinal $\kappa$ or its reverse $\kappa^*$. The two alternatives are expressed by
a strictly increasing or strictly decreasing sequence indexed by that ordinal.

Source: J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder, July 22, 2024,
Chapter 26, definition of the linear order property (not read; unverified). -/
def HasLinearOrderProperty.{u} (κ : Cardinal.{u}) : Prop :=
  ∀ (α : Type u) [LinearOrder α], #α = κ →
    ∃ f : κ.ord.ToType → α, StrictMono f ∨ StrictAnti f

variable {κ : Cardinal.{0}}

private theorem IsWeaklyCompact.arrowsPairs (h : IsWeaklyCompact κ) : ArrowsPairs κ κ := by
  classical
  intro α hα c hsymm
  let F (s : Finset α) := decide (∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ c x y = true)
  obtain ⟨H, hH, b, hb⟩ := h.2 α hα F
  refine ⟨H, hH, b, fun x hx y hy hxy ↦ ?_⟩
  have hc := hb {x, y} (by simp [hxy]) (by simp [Set.insert_subset_iff, hx, hy])
  simpa [F, hxy, Ne.symm hxy, hsymm y x] using hc

/-- **Weak compactness in partition notation.** For an uncountable cardinal $\kappa$ in
universe zero, weak compactness is equivalent to $\kappa\to(\kappa)^2_2$. -/
theorem isWeaklyCompact_iff_partitionRelation (hκ : ℵ₀ < κ) :
    IsWeaklyCompact κ ↔ PartitionRelation κ 2 2 (fun _ ↦ κ) := by
  classical
  rw [partitionRelation_two_two_iff_arrowsPairs (ofNat_lt_aleph0.trans hκ).le le_rfl]
  refine ⟨IsWeaklyCompact.arrowsPairs, fun h ↦ ⟨hκ, fun α hα F ↦ ?_⟩⟩
  obtain ⟨H, hH, b, hb⟩ := h α hα (fun x y ↦ F {x, y})
    (fun x y ↦ congrArg F (Finset.pair_comm x y))
  refine ⟨H, hH, b, fun s hs hsub ↦ ?_⟩
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  exact hb x (hsub (by simp)) y (hsub (by simp)) hxy

/-- **Weak compactness from partition relations.** An uncountable cardinal $\kappa$ in
universe zero is weakly compact if $\kappa\to(\kappa)^2_\lambda$ holds for all cardinals
$1<\lambda<\kappa$.

Source: J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder, July 22, 2024,
Chapter 26, Theorem 26.7, (iv) to (i) (not read; unverified). -/
theorem isWeaklyCompact_of_forall_partitionRelation (hκ : ℵ₀ < κ)
    (h : ∀ ρ : Cardinal.{0}, 1 < ρ → ρ < κ → PartitionRelation κ 2 ρ (fun _ ↦ κ)) :
    IsWeaklyCompact κ :=
  (isWeaklyCompact_iff_partitionRelation hκ).mpr (h 2 one_lt_two (ofNat_lt_aleph0.trans hκ))

private theorem regular_of_weaklyCompact (h : IsWeaklyCompact κ) : κ.IsRegular := by
  classical
  let := Cardinal.noMaxOrder h.1.le
  obtain ⟨S, hS, hcard⟩ := Order.exists_cof_eq κ.ord.ToType
  have upper (x : κ.ord.ToType) : ∃ y : S, x < y.val := by
    obtain ⟨z, hxz⟩ := exists_gt x
    obtain ⟨y, hy, hzy⟩ := hS z
    exact ⟨⟨y, hy⟩, hxz.trans_le hzy⟩
  choose f hf using upper
  obtain ⟨H, hH, b, hb⟩ := h.arrowsPairs κ.ord.ToType (mk_ord_toType κ)
    (fun x y ↦ decide (f x = f y)) (fun x y ↦ by simp [eq_comm])
  refine ⟨h.1.le, ?_⟩
  rw [Ordinal.cof_toType] at hcard
  cases b
  · have hinj : Function.Injective (fun x : H ↦ f x.val) := by
      intro x y he
      apply Subtype.ext
      by_contra hne
      simpa [show f x.val = f y.val from he] using hb x x.property y y.property hne
    exact hH.ge.trans ((mk_le_of_injective hinj).trans_eq hcard)
  · obtain ⟨x, hx⟩ := mk_set_ne_zero_iff.mp (hH.trans_ne (aleph0_pos.trans h.1).ne')
    have hsub : H ⊆ Iio (f x).val := by
      intro y hy
      by_cases he : y = x
      · subst y; exact hf x
      have heq : f y = f x := of_decide_eq_true (hb y hy x hx he)
      exact heq ▸ hf y
    have hlt := mk_Iio_lt (f x).val (by simp)
    rw [mk_ord_toType] at hlt
    exact (hlt.not_ge (hH.ge.trans (mk_le_mk_of_subset hsub))).elim

open MathlibExt.SetTheory.InfinitaryCombinatoricsWanted in
private theorem strongLimit_of_weaklyCompact (h : IsWeaklyCompact κ) : κ.IsStrongLimit := by
  refine ⟨(aleph0_pos.trans h.1).ne', fun μ hμ ↦ ?_⟩
  rcases lt_or_ge μ ℵ₀ with hfin | hinf
  · exact (power_lt_aleph0 ofNat_lt_aleph0 hfin).trans h.1
  by_contra! hle
  have hsucc := succ_le_of_lt hμ
  apply (not_partitionRelation_two_power_of_aleph0_le μ hinf).1
  apply (partitionRelation_two_two_iff_arrowsPairs
    (ofNat_lt_aleph0.le.trans (hinf.trans (le_succ μ))) (hsucc.trans hle)).mpr
  intro α hα c hsymm
  obtain ⟨S, hS⟩ := le_mk_iff_exists_set.mp (hle.trans_eq hα.symm)
  obtain ⟨H, hH, b, hb⟩ := h.arrowsPairs S hS (fun x y ↦ c x y) (fun x y ↦ hsymm x y)
  have hsize : #(Subtype.val '' H) = κ := (mk_image_eq Subtype.val_injective).trans hH
  obtain ⟨T, hT, hcard⟩ := le_mk_iff_exists_subset.mp (hsucc.trans_eq hsize.symm)
  refine ⟨T, hcard, b, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := hT hx
  obtain ⟨d, hd, rfl⟩ := hT hy
  exact hb a ha d hd (fun he ↦ hxy (congrArg Subtype.val he))

/-- **Weakly compact cardinals are inaccessible.** Every weakly compact cardinal in universe
zero is an uncountable regular strong limit.

Source: J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder, July 22, 2024,
Chapter 26, Theorem 26.7, (i) to (ii) (not read; unverified). -/
theorem IsWeaklyCompact.isInaccessible (h : IsWeaklyCompact κ) : κ.IsInaccessible :=
  isInaccessible_def.mpr ⟨h.1, regular_of_weaklyCompact h, strongLimit_of_weaklyCompact h⟩

/-- **Linear orders at a weakly compact cardinal.** If $\kappa$ is weakly compact in universe
zero, every linear order of size $\kappa$ contains a copy of $\kappa$ or $\kappa^*$.

Source: J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder, July 22, 2024,
Chapter 26, Theorem 26.7, (i) to (ii) (not read; unverified). -/
theorem IsWeaklyCompact.hasLinearOrderProperty (h : IsWeaklyCompact κ) :
    HasLinearOrderProperty κ := by
  intro α inst hα
  obtain ⟨e⟩ : Nonempty (κ.ord.ToType ≃ α) := Cardinal.eq.mp ((mk_ord_toType κ).trans hα.symm)
  obtain ⟨H, hH, b, hb⟩ := h.arrowsPairs κ.ord.ToType (mk_ord_toType κ)
    (fun x y ↦ decide (e (min x y) < e (max x y))) (fun x y ↦ by rw [min_comm, max_comm])
  have ht : typeLT κ.ord.ToType ≤ typeLT H := by
    rw [Ordinal.type_toType]
    exact (ord_le_ord.mpr hH.ge).trans (ord_le_type _)
  obtain ⟨g⟩ := Ordinal.type_le_iff'.mp ht
  refine ⟨fun i ↦ e (g i).val, ?_⟩
  have hcol {i j} (hij : i < j) : decide (e (g i).val < e (g j).val) = b := by
    have hlt : (g i).val < (g j).val := g.map_rel_iff.mpr hij
    simpa only [min_eq_left hlt.le, max_eq_right hlt.le] using
      hb _ (g i).property _ (g j).property hlt.ne
  cases b
  · right
    intro i j hij
    exact lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false (hcol hij)))
      (fun he ↦ hij.ne' (g.injective (Subtype.ext (e.injective he))))
  · exact Or.inl fun _ _ hij ↦ of_decide_eq_true (hcol hij)

end MetaMathlibExt
