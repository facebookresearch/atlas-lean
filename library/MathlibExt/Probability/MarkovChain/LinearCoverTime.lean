/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear cover times for simple random walk

We work directly with finite weighted paths. Deleting vertices from a reversible chain raises
its diagonal entries. A bound on this increase gives a large trace with small off-diagonal
entries in most columns. To test coverage in such a trace we approximate accumulated transition
probabilities by a sparse sample of rows and run a separate product test for each approximation.
-/

open Finset Real

noncomputable section

namespace MathlibExt.Probability.LinearCoverTimeExponentiallyUnlikelyAMR99Problem0083Wanted

variable {V : Type} [DecidableEq V] {S T U : Finset V} {P Q R : V → V → ℝ} {d : V → ℝ}

/-! ## Eliminating states -/

private structure Chain (S : Finset V) (d : V → ℝ) (P : V → V → ℝ) : Prop where
  pos : ∀ x ∈ S, 0 < d x
  nn : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ P x y
  row : ∀ x ∈ S, ∑ y ∈ S, P x y = 1
  bal : ∀ x ∈ S, ∀ y ∈ S, d x * P x y = d y * P y x

/-- A one-step test on the trace extends harmonically to the eliminated states. -/
private def Lifts (S : Finset V) (P : V → V → ℝ) (T : Finset V) (Q : V → V → ℝ) : Prop :=
  ∀ (f : V → ℝ) (a b : ℝ), a ≤ b → (∀ x ∈ T, a ≤ f x ∧ f x ≤ b) →
    ∃ g : V → ℝ, (∀ x ∈ S, a ≤ g x ∧ g x ≤ b) ∧ (∀ x ∈ T, g x = f x) ∧
      ∀ x ∈ S, ∑ y ∈ S, P x y * g y = if x ∈ T then ∑ y ∈ T, Q x y * f y else g x

private lemma lifts_self : Lifts S P S P := by
  intro f a b _ hf
  exact ⟨f, hf, fun _ _ ↦ rfl, fun x hx ↦ by rw [ite_eq_left hx]⟩

private lemma Lifts.trans (h : Lifts S P T Q) (k : Lifts T Q U R) (hu : U ⊆ T) :
    Lifts S P U R := by
  intro f a b hab hf
  obtain ⟨g, hg, eg, rg⟩ := k f a b hab hf
  obtain ⟨j, hj, ej, rj⟩ := h g a b hab hg
  refine ⟨j, hj, fun x hx ↦ (ej x (hu hx)).trans (eg x hx), fun x hx ↦ ?_⟩
  rw [rj x hx]
  by_cases ht : x ∈ T
  · rw [ite_eq_left ht, rg x ht, ej x ht]
  · rw [ite_eq_right ht, ite_eq_right (mt (@hu x) ht)]

private lemma Chain.le_one (h : Chain S d P) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    P x y ≤ 1 := by
  rw [← h.row x hx]
  exact single_le_sum (h.nn x hx) hy

private def skip (P : V → V → ℝ) (z x y : V) : ℝ :=
  P x y + P x z * P z y / (1 - P z z)

private lemma Chain.delete (h : Chain S d P) {z : V} (hz : z ∈ S) :
    Chain (S.erase z) d (skip P z) ∧ Lifts S P (S.erase z) (skip P z) := by
  let T := S.erase z
  have ht : T ⊆ S := erase_subset _ _
  have row (x : V) (hx : x ∈ S) : ∑ y ∈ T, P x y = 1 - P x z := by
    exact eq_sub_of_add_eq ((sum_erase_add _ _ hz).trans (h.row x hx))
  have hd := sub_nonneg.mpr (h.le_one hz hz)
  have zero (e : 1 - P z z = 0) (x : V) (hx : x ∈ T) : P x z = 0 := by
    have u : P z x ≤ ∑ y ∈ T, P z y := single_le_sum (fun y hy ↦ h.nn z hz y (ht hy)) hx
    rw [row z hz, e] at u
    have b := h.bal x (ht hx) z hz
    rw [le_antisymm u (h.nn z hz x (ht hx)), mul_zero] at b
    exact (mul_eq_zero.mp b).resolve_left (h.pos x (ht hx)).ne'
  constructor
  · refine ⟨fun x hx ↦ h.pos x (ht hx), fun x hx y hy ↦ ?_, fun x hx ↦ ?_,
      fun x hx y hy ↦ ?_⟩
    · exact add_nonneg (h.nn x (ht hx) y (ht hy)) (div_nonneg
        (mul_nonneg (h.nn x (ht hx) z hz) (h.nn z hz y (ht hy))) hd)
    · change (∑ y ∈ T, (P x y + P x z * P z y / (1 - P z z))) = 1
      simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum]
      rw [row x (ht hx), row z hz, ← div_eq_mul_inv]
      by_cases e : 1 - P z z = 0
      · simp [zero e x hx]
      · rw [mul_div_cancel_right₀ _ e, sub_add_cancel]
    · unfold skip
      rw [mul_add, mul_add, h.bal x (ht hx) y (ht hy), ← mul_div_assoc, ← mul_div_assoc,
        ← mul_assoc, ← mul_assoc, h.bal x (ht hx) z hz, h.bal y (ht hy) z hz]
      ring
  · intro f a b hab hf
    let t := if 1 - P z z = 0 then a else (∑ y ∈ T, P z y * f y) / (1 - P z z)
    have lo : (1 - P z z) * a ≤ ∑ y ∈ T, P z y * f y := by
      rw [← row z hz, sum_mul]
      exact sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hf y hy).1 (h.nn z hz y (ht hy))
    have hi : ∑ y ∈ T, P z y * f y ≤ (1 - P z z) * b := by
      rw [← row z hz, sum_mul]
      exact sum_le_sum fun y hy ↦ mul_le_mul_of_nonneg_left (hf y hy).2 (h.nn z hz y (ht hy))
    have bt : a ≤ t ∧ t ≤ b := by
      dsimp [t]
      split
      · exact ⟨le_rfl, hab⟩
      · rename_i e
        exact ⟨(le_div_iff₀ (hd.lt_of_ne (Ne.symm e))).2 (by rwa [mul_comm]),
          (div_le_iff₀ (hd.lt_of_ne (Ne.symm e))).2 (by rwa [mul_comm])⟩
    let g := fun x ↦ if x = z then t else f x
    have eg (x : V) (hx : x ∈ T) : g x = f x := ite_eq_right (mem_erase.mp hx).1
    have ez : g z = t := ite_eq_left rfl
    refine ⟨g, fun x hx ↦ ?_, eg, fun x hx ↦ ?_⟩
    · by_cases e : x = z
      · rwa [e, ez]
      · rw [eg x (mem_erase.mpr ⟨e, hx⟩)]
        exact hf x (mem_erase.mpr ⟨e, hx⟩)
    · have decomp : ∑ y ∈ S, P x y * g y = (∑ y ∈ T, P x y * f y) + P x z * t := by
        rw [← sum_erase_add _ _ hz, ez]
        exact congrArg (· + P x z * t) (sum_congr rfl fun y hy ↦ by rw [eg y hy])
      rw [decomp]
      by_cases e : x = z
      · subst x
        rw [ite_eq_right (notMem_erase _ _), ez]
        by_cases u : 1 - P z z = 0
        · rw [u, zero_mul] at lo hi
          rw [le_antisymm hi lo, (sub_eq_zero.mp u).symm, one_mul, zero_add]
        · have eq : t * (1 - P z z) = ∑ y ∈ T, P z y * f y := by
            dsimp [t]; rw [ite_eq_right u, div_mul_cancel₀ _ u]
          linarith
      · rw [ite_eq_left (mem_erase.mpr ⟨e, hx⟩)]
        simp only [skip, add_mul, sum_add_distrib, div_mul_eq_mul_div, mul_assoc]
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
        rw [← div_eq_mul_inv]
        dsimp [t, T]
        split
        · rename_i u
          rw [zero u x (mem_erase.mpr ⟨e, hx⟩), zero_mul, zero_mul, zero_div]
        · rw [mul_div_assoc]

private lemma Chain.restrict (h : Chain S d P) (ht : T ⊆ S) :
    ∃ Q, Chain T d Q ∧ Lifts S P T Q := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    by_cases he : S ⊆ T
    · have := Subset.antisymm he ht
      subst S
      exact ⟨P, h, lifts_self⟩
    obtain ⟨z, hz, hn⟩ := not_subset.mp he
    have hs : T ⊆ S.erase z := fun x hx ↦
      mem_erase.mpr ⟨fun e ↦ hn (e ▸ hx), ht hx⟩
    obtain ⟨k, hk⟩ := h.delete hz
    obtain ⟨Q, hQ, hL⟩ := ih _ (erase_ssubset hz) k hs
    exact ⟨Q, hQ, hk.trans hL hs⟩

private def gain (S : Finset V) (P : V → V → ℝ) (z : V) : ℝ :=
  ∑ x ∈ S.erase z, P x z * P z x

private def diag (S : Finset V) (P : V → V → ℝ) : ℝ :=
  (∑ x ∈ S, P x x) / S.card

private lemma Chain.increase (h : Chain S d P) {z : V} (hz : z ∈ S) :
    (∑ x ∈ S, P x x) - P z z + gain S P z ≤ ∑ x ∈ S.erase z, skip P z x x := by
  rw [← sum_erase_add _ _ hz, add_sub_cancel_right, gain, ← sum_add_distrib]
  refine sum_le_sum fun x hx ↦ add_le_add le_rfl ?_
  have hx' := mem_of_mem_erase hx
  have nn := mul_nonneg (h.nn x hx' z hz) (h.nn z hz x hx')
  rcases (h.le_one hz hz).eq_or_lt with e | e
  · have m : P z x ≤ ∑ y ∈ S.erase z, P z y :=
      single_le_sum (fun y hy ↦ h.nn z hz y (mem_of_mem_erase hy)) hx
    have a : (∑ y ∈ S.erase z, P z y) + P z z = 1 :=
      (sum_erase_add _ _ hz).trans (h.row z hz)
    have : P z x = 0 := by linarith [h.nn z hz x hx']
    simp [this]
  · exact (le_div_iff₀ (sub_pos.mpr e)).2 (mul_le_of_le_one_right nn
      (sub_le_self _ (h.nn z hz z hz)))

/-- If the sum of the two-step returns is large, delete a state to increase the
mean diagonal. The potential compensates for the loss of one state. -/
private lemma Chain.thin (h : Chain S d P) {ε : ℝ} (he : 0 < ε) :
    ∃ T ⊆ S, ∃ Q, Chain T d Q ∧ Lifts S P T Q ∧
      (S.card : ℝ) * exp (diag S P / ε) ≤ T.card * exp (diag T Q / ε) ∧
      ∑ z ∈ T, gain T Q z ≤ ε * T.card := by
  induction S using Finset.strongInductionOn generalizing P with
  | _ S ih =>
    by_cases done : ∑ z ∈ S, gain S P z ≤ ε * S.card
    · exact ⟨S, Subset.rfl, P, h, lifts_self, le_rfl, done⟩
    have hn : S.Nonempty := nonempty_iff_ne_empty.mpr (by
      rintro rfl; simp at done)
    have hc : 0 < (S.card : ℝ) := by exact_mod_cast hn.card_pos
    have dm : diag S P * S.card = ∑ x ∈ S, P x x := div_mul_cancel₀ _ hc.ne'
    obtain ⟨z, hz, hl⟩ : ∃ z ∈ S, P z z + ε < diag S P + gain S P z := by
      by_contra! bad
      have u := sum_le_sum bad
      rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul] at u
      exact done (by linarith)
    let T := S.erase z
    have ct : (S.card : ℝ) = T.card + (1 : ℝ) := by
      exact_mod_cast (card_erase_add_one hz).symm
    have hp : 0 < (T.card : ℝ) := by
      by_contra! bad
      have h0 : T = ∅ := card_eq_zero.mp (by exact_mod_cast
        (le_antisymm bad (Nat.cast_nonneg T.card)))
      change P z z + ε < diag S P + ∑ x ∈ T, P x z * P z x at hl
      rw [h0, sum_empty] at hl
      rw [ct, h0, card_empty, Nat.cast_zero, zero_add, mul_one] at dm
      have eq := sum_erase_add S (fun x ↦ P x x) hz
      rw [show S.erase z = ∅ from h0, sum_empty] at eq
      linarith
    obtain ⟨k, hk⟩ := h.delete hz
    obtain ⟨U, hu, R, hr, hR, pot, good⟩ := ih _ (erase_ssubset hz) k
    refine ⟨U, hu.trans (erase_subset _ _), R, hr, hk.trans hR hu, le_trans ?_ pot, good⟩
    have score : ε ≤ (diag T (skip P z) - diag S P) * T.card := by
      have dt : diag T (skip P z) * T.card = ∑ x ∈ T, skip P z x x := div_mul_cancel₀ _ hp.ne'
      rw [ct] at dm
      linarith only [hl, dm, dt, h.increase hz]
    have ratio : 1 ≤ (diag T (skip P z) / ε - diag S P / ε) * T.card := by
      rw [← sub_div, div_mul_eq_mul_div, one_le_div he]
      exact score
    have big := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (diag T (skip P z) / ε - diag S P / ε)) hp.le
    rw [Real.exp_sub, div_mul_eq_mul_div] at big
    rw [mul_comm (T.card : ℝ)]
    exact (le_div_iff₀ (Real.exp_pos _)).mp (by linarith only [ct, ratio, big])

end MathlibExt.Probability.LinearCoverTimeExponentiallyUnlikelyAMR99Problem0083Wanted
