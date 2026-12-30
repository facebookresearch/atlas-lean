/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008.TraceDifference
import Mathlib.Tactic

/-!
# Separating branches by finite approximations
-/

@[expose] public section

namespace MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [TopologicalSpace.SeparableSpace X]

open Finset Filter Topology

private def value (t : Traces X) {a b : Branch} (T : t.Y a →L[ℝ] t.Y b) (n : ℕ) :=
  ∑ i, t.f n (a n) i (T (t.z a n i))

omit [TopologicalSpace.SeparableSpace X] in
private lemma at_split (t : Traces X) {a b : Branch} (T : t.Y a →L[ℝ] t.Y b)
    {n k : ℕ} (hn : n ≤ k) (hk : a k ≠ b k) (he : ∀ j < k, a j = b j)
    {M : ℝ} (hM : ‖T‖ ≤ M) : |value t T n| ≤ (∑' j, t.η (j + n)) * M := by
  have hm := T.opNorm_nonneg.trans hM
  have hz : value t T k = 0 := sum_eq_zero fun i _ => t.split a b k hk i _ (T _).property
  have h₁ : ∑ i ∈ range (k - n), (value t T (i + n + 1) - value t T (i + n)) = -value t T n := by
    simpa [Nat.add_right_comm, Nat.sub_add_cancel hn, hz] using
      sum_range_sub (fun i => value t T (i + n)) (k - n)
  have hs := (summable_nat_add_iff n).mpr t.summable
  rw [← abs_neg, ← h₁]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ range (k - n), t.η (i + n) * M := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact (t.step a b _ (he (i + n) (by omega)) T).trans
        (mul_le_mul_of_nonneg_left hM (t.pos _))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ (fun _ _ => t.pos _)) hm

private noncomputable def strength (t : Traces X) (n : ℕ) : ℝ :=
  ∑ i, max ‖t.f n true i‖ ‖t.f n false i‖

omit [TopologicalSpace.SeparableSpace X] in
private lemma compare (t : Traces X) {a b c : Branch} (S : t.Y a ≃L[ℝ] t.Y c)
    (R : t.Y b ≃L[ℝ] t.Y c) (n : ℕ) (he : a n = b n) (M δ : ℝ)
    (hM : ‖R.symm.toContinuousLinearMap‖ ≤ M)
    (hclose : ∀ i, ‖S (t.z a n i) - R (t.z b n i)‖ ≤ 2 * δ) :
    |value t (R.symm.toContinuousLinearMap.comp S.toContinuousLinearMap) n - 1| ≤
      strength t n * (M * (2 * δ)) := by
  let T := R.symm.toContinuousLinearMap.comp S.toContinuousLinearMap
  have hm := R.symm.toContinuousLinearMap.opNorm_nonneg.trans hM
  unfold value
  rw [he, ← t.identity b n, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  unfold strength
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have h₁ : ‖(T (t.z a n i) : X) - (t.z b n i : X)‖ ≤ M * (2 * δ) := by
    have h₁ := (R.symm.toContinuousLinearMap.le_opNorm
      (S (t.z a n i) - R (t.z b n i))).trans
        (mul_le_mul hM (hclose i) (norm_nonneg _) hm)
    change ‖R.symm (S (t.z a n i) - R (t.z b n i))‖ ≤ _ at h₁
    rw [map_sub, R.symm_apply_apply] at h₁
    exact h₁
  have h₂ : ‖t.f n (b n) i‖ ≤ max ‖t.f n true i‖ ‖t.f n false i‖ := by
    cases b n <;> simp
  rw [← map_sub, ← Real.norm_eq_abs]
  exact ((t.f n (b n) i).le_opNorm _).trans
    (mul_le_mul h₂ h₁ (norm_nonneg _) ((norm_nonneg _).trans h₂))

private def stratum (t : Traces X) (c : Branch) (M : ℕ) :=
  {a : Branch | ∃ S : t.Y a ≃L[ℝ] t.Y c,
    ‖S.toContinuousLinearMap‖ ≤ M ∧ ‖S.symm.toContinuousLinearMap‖ ≤ M}

private lemma countable_stratum (t : Traces X) (c : Branch) (M : ℕ) :
    (stratum t c M).Countable := by
  classical
  have hlim := (tendsto_sum_nat_add t.η).mul_const ((M : ℝ) ^ 2)
  rw [zero_mul] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).exists
  let D := strength t n
  have hD : 0 ≤ D := sum_nonneg fun i _ => le_max_of_le_left (norm_nonneg _)
  let δ := 1 / (8 * (D * M + 1))
  have hδ : 0 < δ := by unfold δ; positivity
  have hD' : strength t n * (M * (2 * δ)) < 1 / 2 := by
    change D * (_ * (2 * (1 / (8 * (D * M + 1))))) < 1 / 2
    field_simp
    nlinarith [mul_nonneg hD (Nat.cast_nonneg (α := ℝ) M)]
  let A := stratum t c M
  choose S hs hr using fun a : A => a.property
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq X
  choose tag htag using fun (a : A) (i : Word (n + 1)) =>
    Metric.denseRange_iff.mp hd ((S a (t.z a.val n i)) : X) δ hδ
  let code (a : A) : Word (n + 1) × (Word (n + 1) → ℕ) :=
    (fun i => a.val i.val, tag a)
  rw [← Set.countable_coe_iff]
  apply Function.Injective.countable (f := code)
  intro a b hcode
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hcode
  have hbits (i) (hi : i ≤ n) : a.val i = b.val i := congrFun h₁ ⟨i, Nat.lt_succ_of_le hi⟩
  apply Subtype.ext
  by_contra hne
  have hc (i) : ‖S a (t.z a.val n i) - S b (t.z b.val n i)‖ ≤ 2 * δ := by
    have ha := htag a i
    rw [h₂] at ha
    have hh := (dist_triangle_right _ _ (d (tag b i))).trans (add_le_add ha.le (htag b i).le)
    rw [dist_eq_norm, ← two_mul] at hh
    exact hh
  let T := (S b).symm.toContinuousLinearMap.comp (S a).toContinuousLinearMap
  have hnorm : ‖T‖ ≤ (M : ℝ) ^ 2 := by
    rw [sq]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hr b) (hs a) (S a).toContinuousLinearMap.opNorm_nonneg (Nat.cast_nonneg _))
  have hnear : |value t T n - 1| < 1 / 2 :=
    (compare t (S a) (S b) n (hbits n le_rfl) M δ (hr b) hc).trans_lt hD'
  have hdiff : ∃ i, a.val i ≠ b.val i := Function.ne_iff.mp hne
  let k := Nat.find hdiff
  have hk : a.val k ≠ b.val k := Nat.find_spec hdiff
  have hnk : n ≤ k := le_of_not_gt fun hk' => hk (hbits _ hk'.le)
  have hfar : |value t T n| < 1 / 2 :=
    (at_split t T hnk hk (fun i hi => not_not.mp (Nat.find_min hdiff hi)) hnorm).trans_lt hn
  rw [abs_lt] at hnear hfar
  linarith

private theorem countable_class (t : Traces X) (a : Branch) :
    Set.Countable {b : Branch | Nonempty (t.Y b ≃L[ℝ] t.Y a)} := by
  refine (Set.countable_iUnion (countable_stratum t a)).mono ?_
  rintro b ⟨S⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (max ‖S.toContinuousLinearMap‖ ‖S.symm.toContinuousLinearMap‖)
  exact Set.mem_iUnion.mpr ⟨M, S, max_le_iff.mp hM.le⟩

/-- Summably varying branch traces in a separable real normed space yield continuum many
pairwise non-isomorphic closed subspaces. -/
theorem separated (t : Traces X) :
    ∃ (ι : Type) (Y : ι → Submodule ℝ X), Cardinal.mk ι = Cardinal.continuum ∧
      (∀ i, IsClosed (Y i : Set X)) ∧ ∀ i j, i ≠ j → IsEmpty (Y i ≃L[ℝ] Y j) := by
  classical
  let r : Setoid Branch :=
    { r := fun a b => Nonempty (t.Y a ≃L[ℝ] t.Y b)
      iseqv := ⟨fun a => ⟨ContinuousLinearEquiv.refl ℝ (t.Y a)⟩,
        fun {_ _} h => ⟨h.some.symm⟩, fun {_ _ _} h h' => ⟨h.some.trans h'.some⟩⟩ }
  let g : Branch → Quotient r := Quotient.mk r
  have hf (u : Quotient r) : Countable {a : Branch // g a = u} := by
    apply (Set.countable_coe_iff (s := {a : Branch | g a = u})).mpr
    refine (countable_class t u.out).mono ?_
    intro a ha
    exact Quotient.exact (s := r) ((show g a = u from ha).trans u.out_eq.symm)
  choose tag htag using fun u : Quotient r =>
    @Countable.exists_injective_nat {a : Branch // g a = u} (hf u)
  let code (a : Branch) := (g a, tag (g a) ⟨a, rfl⟩)
  have hc : Function.Injective code := by
    intro a b h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have ht : tag (g b) ⟨a, h₁⟩ = tag (g b) ⟨b, rfl⟩ := by
      exact (show tag (g b) ⟨a, h₁⟩ = tag (g a) ⟨a, rfl⟩ by
        generalize g b = u at h₁ ⊢; subst u; rfl).trans h₂
    exact congrArg Subtype.val (htag _ ht)
  have hb : Cardinal.mk Branch = Cardinal.continuum := by
    simp only [Branch, Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id]
    exact Cardinal.two_power_aleph0
  refine ⟨Quotient r, fun u => t.Y u.out, ?_, fun _ => t.closed _, ?_⟩
  · have h₁ := Cardinal.mk_le_of_injective hc
    rw [hb, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat] at h₁
    have h₂ := Cardinal.mk_quotient_le (s := r)
    rw [hb] at h₂
    apply le_antisymm h₂
    have h₃ := h₁.trans (Cardinal.mul_le_max _ _)
    rw [max_assoc, max_self] at h₃
    exact (le_max_iff.mp h₃).resolve_right (not_le.mpr Cardinal.aleph0_lt_continuum)
  · intro i j h
    refine ⟨fun e => h ?_⟩
    have he : g i.out = g j.out := Quotient.sound (s := r) (show r.r i.out j.out from ⟨e⟩)
    exact i.out_eq.symm.trans (he.trans j.out_eq)

end MathlibExt.Analysis.TypeCotypeContinuumSubspacesAMR138Problem0008Wanted.SignBlocks
