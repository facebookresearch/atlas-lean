/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidRoots.Internal.Induction
public import MathlibExt.GroupTheory.BraidRoots.Internal.PeriodicLayers
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Roots of full twists

If two braids have equal `k`-th powers for `k > 0` and that power is an integer power of the full
twist, then for each colouring of the strands preserved by both braids there is a conjugating braid
preserving it (`periodicCase`). The classification of periodic braids goes back to B. de Kerékjártó
and S. Eilenberg.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidRoots.Internal.Periodic

open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open CoxeterMatrix.ArtinGroup CoxeterMatrix.ArtinGroup.Internal

noncomputable section

local notation "Br" n:arg =>
  PresentedGroup (CoxeterMatrix.artinRelationsSet (CoxeterMatrix.A (n - 1)))
local notation "W" n:arg => List (Fin (n - 1))

local infix:50 " ≪ᵦ " => Below

section PeriodicOrders

private def gate {n : ℕ} (b : Bool) (i : Fin (n - 1)) :=
  if b then transposition i else strands (foldWord i (mirror i))

private def OpenStep {n : ℕ} (b : Bool) (x : Equiv.Perm (Fin n)) (i : Fin (n - 1)) :=
  if b then ¬Falls x i ∨ ¬Falls x⁻¹ i else i ≤ mirror i ∧ (Falls x i ∨ Falls x⁻¹ i)

private def Balanced {n : ℕ} (b : Bool) (a : Fin n → ℝ) :=
  b = false → ∀ i, a (rho n i) = -a i

private def Ranks {n : ℕ} (b : Bool) (a : Fin n → ℝ) (p : Equiv.Perm (Fin n)) :=
  (b = false → Commute p (rho n)) ∧ ∀ i j, p i ≤ p j → a i ≤ a j

private theorem rho_le {n : ℕ} (i j : Fin n) : rho n i ≤ rho n j ↔ j ≤ i := by
  change n - (i.val + 1) ≤ n - (j.val + 1) ↔ j.val ≤ i.val
  omega

private theorem ranks_exist {n : ℕ} {b : Bool} {a : Fin n → ℝ} (ha : Balanced b a) :
    ∃ p, Ranks b a p := by
  let t := Tuple.sort a
  refine ⟨t⁻¹, ?_, ?_⟩
  · intro hb
    have hanti := ha hb
    have he : rho n * t * rho n = t := by
      apply Tuple.eq_sort_iff.mpr
      constructor
      · intro i j hij
        change a (rho n (t (rho n i))) ≤ a (rho n (t (rho n j)))
        rw [hanti, hanti, neg_le_neg_iff]
        exact Tuple.monotone_sort a ((rho_le _ _).mpr hij)
      · intro i j hij hsame
        change a (rho n (t (rho n i))) = a (rho n (t (rho n j))) at hsame
        rw [hanti, hanti, neg_inj] at hsame
        change rho n (t (rho n i)) ≤ rho n (t (rho n j))
        rw [rho_le]
        exact Tuple.isStable_sort a ((rho_le _ _).mpr hij) hsame.symm
    apply Commute.inv_left_iff.mpr
    have hh := congrArg (· * rho n) he
    simp only [mul_assoc, rho_mul, mul_one] at hh
    exact hh.symm
  · intro i j hij
    have ht := Tuple.monotone_sort a hij
    change a (t (t⁻¹ i)) ≤ a (t (t⁻¹ j)) at ht
    simpa using ht

private theorem ranks_strict {n : ℕ} {b : Bool} {a : Fin n → ℝ} {p : Equiv.Perm (Fin n)}
    (hp : Ranks b a p) {i j : Fin n} (h : a i < a j) : p i < p j :=
  lt_of_not_ge fun he => h.not_ge (hp.2 _ _ he)

private def Safe {n : ℕ} (x : Equiv.Perm (Fin n)) (a : Fin n → ℝ) : Prop :=
  ∀ i j, i ≠ j → a i = a j →
    (a (x i) < a (x j) ∧ a (x⁻¹ j) < a (x⁻¹ i)) ∨
    (a (x j) < a (x i) ∧ a (x⁻¹ i) < a (x⁻¹ j))

private theorem gate_inv {n : ℕ} (b : Bool) (i : Fin (n - 1)) (hi : b = false → i ≤ mirror i) :
    (gate b i)⁻¹ = gate b i := by
  cases b with
  | false =>
    change (strands (foldWord i (mirror i)))⁻¹ = _
    rw [← strands_rev]
    exact strands_congr (fold_rev _ _ (hi rfl))
  | true =>
    change (transposition i)⁻¹ = transposition i
    exact Equiv.symm_swap _ _

private theorem rank_gate {n : ℕ} {b : Bool} {a : Fin n → ℝ} {p : Equiv.Perm (Fin n)}
    (hp : Ranks b a p) (ha : Balanced b a) (i : Fin (n - 1))
    (hi : b = false → i ≤ mirror i) (he : a (p⁻¹ (lo i)) = a (p⁻¹ (up i))) :
    Ranks b a (gate b i * p) := by
  have inv (j : Fin (n - 1)) (hj : a (p⁻¹ (lo j)) = a (p⁻¹ (up j))) (k : Fin n) :
      a (p⁻¹ (transposition j k)) = a (p⁻¹ k) := by
    change a (p⁻¹ (Equiv.swap (lo j) (up j) k)) = _
    rw [Equiv.swap_apply_def]
    split_ifs <;> grind
  have preserve (k : Fin n) : a (p⁻¹ (gate b i k)) = a (p⁻¹ k) := by
    cases b with
    | true => exact inv _ he k
    | false =>
      have hlo : lo (mirror i) = rho n (up i) := by
        apply Fin.ext; change n - 1 - (i.val + 1) = n - (i.val + 1 + 1); omega
      have hup : up (mirror i) = rho n (lo i) := by
        apply Fin.ext; change n - 1 - (i.val + 1) + 1 = n - (i.val + 1); omega
      have he' : a (p⁻¹ (lo (mirror i))) = a (p⁻¹ (up (mirror i))) := by
        rw [hlo, hup, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply,
          (Commute.inv_left_iff.mpr (hp.1 rfl)).eq, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          ha rfl, ha rfl, he]
      change a (p⁻¹ (strands (foldWord i (mirror i)) k)) = _
      unfold foldWord
      split_ifs <;> simp only [strands, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        Equiv.Perm.mul_apply, Equiv.Perm.one_apply, inv _ he, inv _ he']
  constructor
  · intro hb
    apply Commute.mul_left _ (hp.1 hb)
    subst b
    obtain ⟨z, hz⟩ := positive_halfTwist n (n - 1)
    change wordValue z = delta n at hz
    have hh := fold_comm i (mirror i) (hi rfl) rfl
    rw [← hz] at hh
    have hperm := strands_congr ((wordValue_append _ _).trans (hh.eq.trans
      (wordValue_append _ _).symm))
    rw [strands_mul, strands_mul, strands_delta _ hz] at hperm
    exact hperm
  · intro j k hjk
    have hh := hp.2 (p⁻¹ (gate b i (p j))) (p⁻¹ (gate b i (p k))) (by simpa using hjk)
    rw [preserve, preserve] at hh
    simpa using hh

private def ClosedMoves {n : ℕ} (b : Bool) (P : Equiv.Perm (Fin n) → Prop)
    (x : Equiv.Perm (Fin n)) :=
  ∀ p i, P p → OpenStep b (p * x * p⁻¹) i → P (gate b i * p)

private theorem rank_transfer {n : ℕ} {b : Bool} {P : Equiv.Perm (Fin n) → Prop}
    (x : Equiv.Perm (Fin n)) (stepP : ClosedMoves b P x) (a : Fin n → ℝ)
    (ha : Balanced b a) (hs : Safe x a) (p r : Equiv.Perm (Fin n)) (hp : Ranks b a p)
    (hr : Ranks b a r) (hP : P p) : P r := by
  induction he : energy (r * p⁻¹) using Nat.strong_induction_on generalizing p with
  | ind l ih =>
    by_cases h₀ : r * p⁻¹ = 1
    · rw [mul_inv_eq_one.mp h₀]; exact hP
    obtain ⟨i, hi⟩ := falls_exists _ h₀
    have pick : ∃ j, Falls (r * p⁻¹) j ∧ (b = false → j ≤ mirror j) := by
      cases b with
      | true => exact ⟨i, hi, by simp⟩
      | false =>
        rcases le_total i (mirror i) with h | h
        · exact ⟨i, hi, fun _ => h⟩
        have hcomm := (hr.1 rfl).mul_left (Commute.inv_left_iff.mpr (hp.1 rfl))
        refine ⟨mirror i, falls_mirror hcomm i hi, ?_⟩
        have hm : mirror (mirror i) = i := by simp [mirror]
        rw [hm]; exact fun _ => h
    obtain ⟨j, hj, hj'⟩ := pick
    have hjlt : r (p⁻¹ (up j)) < r (p⁻¹ (lo j)) := hj
    have ht : a (p⁻¹ (lo j)) = a (p⁻¹ (up j)) := by
      refine le_antisymm (hp.2 _ _ ?_) (hr.2 _ _ hjlt.le)
      simp
    have hopen : OpenStep b (p * x * p⁻¹) j := by
      have hne : p⁻¹ (lo j) ≠ p⁻¹ (up j) := fun h => (not_lt.mpr (le_of_eq (congrArg r h))) hjlt
      have h := hs _ _ hne ht
      have heq : (p * x * p⁻¹)⁻¹ = p * x⁻¹ * p⁻¹ :=
        by rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
      unfold OpenStep
      rw [heq]
      simp only [Falls, Equiv.Perm.mul_apply]
      rcases h with ⟨f, g⟩ | ⟨f, g⟩
      · have h₁ := ranks_strict hp f
        have h₂ := ranks_strict hp g
        split <;> grind
      · have h₁ := ranks_strict hp f
        have h₂ := ranks_strict hp g
        split <;> grind
    have hnew := stepP p j hP hopen
    have hlt : energy (r * (gate b j * p)⁻¹) < l := by
      rw [mul_inv_rev, gate_inv b j hj', ← mul_assoc, ← he]
      cases b with
      | true => exact energy_step _ j hj
      | false =>
        have hcomm := (hr.1 rfl).mul_left (Commute.inv_left_iff.mpr (hp.1 rfl))
        exact energy_fold _ _ _ (hj' rfl) hj (falls_mirror hcomm j hj)
    exact ih _ hlt _ (rank_gate hp ha j hj' ht) hnew rfl

private def region {n : ℕ} (b : Bool) (P : Equiv.Perm (Fin n) → Prop) : Set (Fin n → ℝ) :=
  {a | ∃ p, Ranks b a p ∧ P p}

private theorem region_closed {n : ℕ} (b : Bool) (P : Equiv.Perm (Fin n) → Prop) :
    IsClosed (region b P) := by
  have h : region b P = ⋃ p : Equiv.Perm (Fin n),
      {a | (b = false → Commute p (rho n)) ∧ (∀ i j, p i ≤ p j → a i ≤ a j) ∧ P p} := by
    ext a
    simp only [region, Ranks, Set.mem_ofPred_eq, Set.mem_iUnion, and_assoc]
  rw [h]
  apply isClosed_iUnion_of_finite
  intro p
  simp only [Set.ofPred_and]
  apply IsClosed.inter isClosed_const
  apply IsClosed.inter _ isClosed_const
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i) (continuous_apply j)

private theorem connected_transfer {n : ℕ} {b : Bool} {P : Equiv.Perm (Fin n) → Prop}
    (x : Equiv.Perm (Fin n)) (stepP : ClosedMoves b P x) (s : Set (Fin n → ℝ))
    (hc : IsPreconnected s) (hreg : ∀ a ∈ s, Balanced b a ∧ Safe x a)
    {a a' : Fin n → ℝ} (ha : a ∈ s) (ha' : a' ∈ s)
    {p r : Equiv.Perm (Fin n)} (hp : Ranks b a p) (hr : Ranks b a' r)
    (hP : P p) : P r := by
  by_contra hnot
  have cover : s ⊆ region b P ∪ region b (fun z => ¬ P z) := by
    intro u hu
    obtain ⟨t, ht⟩ := ranks_exist (hreg u hu).1
    by_cases h : P t
    · exact Or.inl ⟨_, ht, h⟩
    · exact Or.inr ⟨_, ht, h⟩
  obtain ⟨u, hu, ⟨c, hc, hc'⟩, d, hd, hd'⟩ := isPreconnected_closed_iff.mp hc _ _
    (region_closed _ _) (region_closed _ _) cover ⟨a, ha, p, hp, hP⟩ ⟨a', ha', r, hr, hnot⟩
  exact hd' (rank_transfer x stepP u (hreg _ hu).1 (hreg _ hu).2 c d hc hd hc')

open Real in
private def sineSum (q : ℕ) (θ t : ℝ) (u : ℕ → ℝ) :=
  ∑ i ∈ Finset.range q, sin (((i:ℝ) + 1) * θ) * t ^ i * u i

open Real in
private def cosineSum (q : ℕ) (θ t : ℝ) (u : ℕ → ℝ) :=
  ∑ i ∈ Finset.range q, cos (((i:ℝ) + 1) * θ) * t ^ i * u i

section Waves
open Real

private theorem shift_sine {q : ℕ} {θ : ℝ} (hθ : q * θ = π) (t : ℝ) (u : ℕ → ℝ) :
    t * sineSum q θ t (fun r => u (r + 1)) =
    cos θ * sineSum q θ t u - sin θ * cosineSum q θ t u := by
  let f (r : ℕ) := sin (r * θ) * t ^ r * u r
  have hf : ∑ r ∈ Finset.range q, f (r + 1) = ∑ r ∈ Finset.range q, f r := by
    have h := (Finset.sum_range_succ' f q).symm.trans (Finset.sum_range_succ f q)
    simpa only [show f 0 = 0 by simp [f], show f q = 0 by simp [f, hθ], add_zero] using h
  calc
    _ = ∑ r ∈ Finset.range q, f (r + 1) := by
      rw [sineSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      simp only [f, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    _ = _ := by
      rw [hf, sineSum, cosineSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      have h := Real.sin_sub (((r:ℝ) + 1) * θ) θ
      rw [show ((r:ℝ) + 1) * θ - θ = r * θ by ring] at h
      unfold f
      rw [h]
      ring

private theorem unshift_sine {q : ℕ} {θ : ℝ} (hθ : q * θ = π) (t : ℝ) (w u : ℕ → ℝ)
    (hw : ∀ i, w (i + 1) = u i) (hperiod : w q = -w 0) :
    sineSum q θ t w = t * (cos θ * sineSum q θ t u + sin θ * cosineSum q θ t u) +
      (1 - t ^ q) * sin θ * w 0 := by
  let f (r : ℕ) := sin (((r:ℝ) + 1) * θ) * t ^ r * w r
  have ac : (∑ r ∈ Finset.range q, f (r + 1)) =
      t * (cos θ * sineSum q θ t u + sin θ * cosineSum q θ t u) := by
    rw [sineSum, cosineSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    unfold f
    rw [hw, pow_succ, Nat.cast_add, Nat.cast_one, show ((r:ℝ) + 1 + 1) * θ =
      (r + 1) * θ + θ by ring,
      Real.sin_add]
    ring
  have h := (Finset.sum_range_succ' f q).symm.trans (Finset.sum_range_succ f q)
  have hz : f q = sin θ * t ^ q * w 0 := by
    unfold f
    rw [add_mul, hθ, one_mul, sin_add, sin_pi, cos_pi, hperiod]; ring
  rw [ac, hz, show f 0 = sin θ * w 0 by simp [f]] at h
  change (∑ r ∈ Finset.range q, f r) = _
  linarith

private theorem strict_band {q : ℕ} {θ : ℝ} (hθ : q * θ = π) (hpos : 0 < θ)
    {i j : ℕ} (hij : i < j) (hj : j < q) : 0 < sin (((j:ℝ) + 1) * θ - (i + 1) * θ) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have he : (i:ℝ) < j := by exact_mod_cast hij
    nlinarith
  · have he : (j:ℝ) < q := by exact_mod_cast hj
    have hi : 0 ≤ (i:ℝ) := Nat.cast_nonneg _
    nlinarith

private theorem cosine_pos_at_zero {q : ℕ} {θ t : ℝ} (hθ : q * θ = π) (hpos : 0 < θ)
    (ht : 0 < t) (u : ℕ → ℝ) (r : ℕ) (hr : r + 1 < q)
    (hu : ∀ i < q, if i ≤ r then 0 < u i else u i < 0)
    (hs : sineSum q θ t u = 0) : 0 < cosineSum q θ t u := by
  let A (i : ℕ) := ((i:ℝ) + 1) * θ
  have hp : 0 < sin (A r) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · unfold A; positivity
    · unfold A
      rw [← hθ]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hr) hpos
  have hh : 0 < ∑ i ∈ Finset.range q, sin (A r - A i) * t ^ i * u i := by
    apply Finset.sum_pos'
    · intro i hi
      rw [Finset.mem_range] at hi
      have hi' := hu i hi
      rcases lt_trichotomy i r with h | rfl | h
      · rw [ite_eq_left h.le] at hi'
        exact le_of_lt (mul_pos (mul_pos (strict_band hθ hpos h (by omega)) (pow_pos ht _)) hi')
      · simp
      · rw [ite_eq_right h.not_ge] at hi'
        have hneg : sin (A r - A i) < 0 := by
          rw [← neg_sub, sin_neg, neg_lt_zero]
          exact strict_band hθ hpos h hi
        exact le_of_lt (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hneg (pow_pos ht _)) hi')
    · refine ⟨r + 1, Finset.mem_range.mpr hr, ?_⟩
      have hneg : sin (A r - A (r + 1)) < 0 := by
        rw [← neg_sub, sin_neg, neg_lt_zero]
        exact strict_band hθ hpos (Nat.lt_succ_self _) hr
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hneg (pow_pos ht _))
        (by simpa using hu (r + 1) hr)
  have he : sin (A r) * cosineSum q θ t u - cos (A r) * sineSum q θ t u =
      ∑ i ∈ Finset.range q, sin (A r - A i) * t ^ i * u i := by
    rw [sineSum, cosineSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sin_sub]
    unfold A
    ring
  rw [← he, hs, mul_zero, sub_zero] at hh
  exact pos_of_mul_pos_right hh hp.le

private theorem sign_band {q : ℕ} (hq : 2 ≤ q) {θ t : ℝ} (hθ : q * θ = π) (hpos : 0 < θ)
    (ht : 0 ≤ t) (u : ℕ → ℝ) (hu : 0 < u 0) (hne : ∀ i, u i ≠ 0)
    (hone : ∀ r s, r < q → s < q → u r * u (r + 1) < 0 → u s * u (s + 1) < 0 → r = s)
    (hs : sineSum q θ t u = 0) : 0 < t ∧ u (q - 1) < 0 ∧ 0 < cosineSum q θ t u := by
  have hp : 0 < sin θ := sin_pos_of_pos_of_lt_pi hpos (by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith)
  have ht' : 0 < t := by
    by_contra! h
    have he : t = 0 := le_antisymm h ht
    have hh : sineSum q θ t u = sin θ * u 0 := by
      rw [sineSum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
      · simp
      · intro i _ hi
        simp [he, zero_pow hi]
    exact (mul_pos hp hu).ne' (hh.symm.trans hs)
  have hex : ∃ i, u i < 0 ∧ i < q - 1 := by
    by_contra! h
    apply (show 0 < sineSum q θ t u from ?_).ne' hs
    apply Finset.sum_pos'
    · intro i hi
      rw [Finset.mem_range] at hi
      by_cases he : i + 1 = q
      · have hh : (i:ℝ) + 1 = q := by exact_mod_cast he
        rw [hh, hθ, sin_pi, zero_mul, zero_mul]
      have hh : 0 < sin (((i:ℝ) + 1) * θ) := by
        apply sin_pos_of_pos_of_lt_pi (by positivity)
        rw [← hθ]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast (show i + 1 < q by omega)) hpos
      have hi' : 0 ≤ u i := le_of_not_gt (fun he => (show i < q - 1 by omega).not_ge (h i he))
      positivity
    · exact ⟨0, Finset.mem_range.mpr (by omega), by simpa using mul_pos hp hu⟩
  classical
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 by
    intro h
    have hh := (Nat.find_spec hex).1
    rw [h] at hh
    exact hu.not_gt hh)
  have hspec := Nat.find_spec hex
  rw [hr] at hspec
  have hr' : ∀ i ≤ r, 0 < u i := by
    intro i hi
    refine lt_of_le_of_ne (le_of_not_gt ?_) (hne i).symm
    intro h
    have hh := Nat.find_min' hex (show u i < 0 ∧ i < q - 1 from ⟨h, by omega⟩)
    omega
  have htneg : ∀ i, r < i → i < q → u i < 0 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro h₁ h₂
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h₁) with h | h
      · subst i; exact hspec.1
      have hi := ih h (by omega)
      by_contra! hu'
      have he := hone r i (by omega) (by omega)
        (mul_neg_of_pos_of_neg (hr' r le_rfl) hspec.1)
        (mul_neg_of_neg_of_pos hi (lt_of_le_of_ne hu' (hne _).symm))
      omega
  refine ⟨ht', htneg _ (by omega) (by omega), cosine_pos_at_zero hθ hpos ht' u r (by omega) ?_ hs⟩
  intro i hi
  split_ifs with e
  · exact hr' i e
  · exact htneg i (by omega) hi

private def signB (b : Bool) : ℝ := if b then -1 else 1
private theorem signB_square (b : Bool) : signB b * signB b = 1 := by cases b <;> norm_num [signB]
private def level {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℝ :=
  2 * ((p i).val : ℝ) - ((n:ℝ) - 1)
private def seriesAt {n : ℕ} (b : Bool) (x p : Equiv.Perm (Fin n)) (i : Fin n) (m : ℕ) :=
  signB b ^ m * level p ((x ^ m) i)
private def wave {n : ℕ} (q : ℕ) (b : Bool) (x p : Equiv.Perm (Fin n)) (θ t : ℝ) (i : Fin n) :=
  sineSum q θ t (seriesAt b x p i)

private theorem level_lt {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    level p i < level p j ↔ p i < p j := by
  unfold level
  rw [sub_lt_sub_iff_right, mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2), Nat.cast_lt]
  rfl

private theorem level_balanced {n : ℕ} (p : Equiv.Perm (Fin n)) (hc : Commute p (rho n))
    (i : Fin n) : level p (rho n i) = -level p i := by
  unfold level
  rw [← Equiv.Perm.mul_apply, hc.eq, Equiv.Perm.mul_apply]
  have h : (((rho n (p i)).val : ℝ) + (p i).val + 1) = n := by
    exact_mod_cast (show (rho n (p i)).val + (p i).val + 1 = n by
      change n - ((p i).val + 1) + _ + 1 = n
      omega)
  linarith

private theorem series_diff {n : ℕ} (q : ℕ) (b : Bool) (x p : Equiv.Perm (Fin n))
    (θ t : ℝ) (i j : Fin n) :
    sineSum q θ t (fun m => seriesAt b x p j m - seriesAt b x p i m) =
    wave q b x p θ t j - wave q b x p θ t i := by
  simp only [wave, sineSum, mul_sub, Finset.sum_sub_distrib]

private theorem series_step {n : ℕ} (b : Bool) (x p : Equiv.Perm (Fin n)) (i : Fin n) (m : ℕ) :
    seriesAt b x p i (m + 1) = signB b * seriesAt b x p (x i) m := by
  unfold seriesAt
  rw [pow_succ' (signB b), pow_succ x, Equiv.Perm.mul_apply, mul_assoc]

private theorem series_period {n q : ℕ} (b : Bool) (x p : Equiv.Perm (Fin n))
    (ho : b = true → Odd q) (hx : x ^ q = if b then 1 else rho n)
    (hp : b = false → Commute p (rho n)) (i : Fin n) :
    seriesAt b x p i q = -seriesAt b x p i 0 := by
  cases b with
  | false => simpa [seriesAt, hx, signB] using level_balanced p (hp rfl) i
  | true => simp [seriesAt, hx, signB, (ho rfl).neg_one_pow]

private theorem series_turn {n : ℕ} (b : Bool) (x p : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : i ≠ j) (m : ℕ)
    (h : (seriesAt b x p j m - seriesAt b x p i m) *
         (seriesAt b x p j (m + 1) - seriesAt b x p i (m + 1)) < 0) :
    Turn b (p * x * p⁻¹) (((p * x * p⁻¹) ^ m) (p i)) (((p * x * p⁻¹) ^ m) (p j)) := by
  let u := (x ^ m) i
  let v := (x ^ m) j
  have huv : u ≠ v := (x ^ m).injective.ne hij
  have he : 0 < (signB b ^ m) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero _
    (by cases b <;> norm_num [signB]))
  have h' : (level p v - level p u) * (signB b * (level p (x v) - level p (x u))) < 0 := by
    apply neg_of_mul_neg_right _ he.le
    simp only [seriesAt, pow_succ' x, pow_succ' (signB b), Equiv.Perm.mul_apply] at h
    unfold u v
    convert h using 1
    ring
  have hpi (k : Fin n) : p⁻¹ (p k) = k := by simp
  simp only [Turn, conj_pow, Equiv.Perm.mul_apply, hpi]
  change ((p (x u) < p (x v) ↔ p u < p v) ↔ b = true)
  rw [← level_lt, ← level_lt]
  rcases mul_neg_iff.mp h' with ⟨a, c⟩ | ⟨a, c⟩ <;> cases b <;>
    norm_num [signB] at c ⊢ <;> first | exact ⟨fun _ => by linarith, fun _ => by linarith⟩ |
      (intro hh; rcases hh with ⟨f, g⟩; first | have := f (by linarith); linarith |
        have := g (by linarith); linarith)

private theorem wave_tie {n q : ℕ} (hq : 2 ≤ q) (b : Bool) (x p : Equiv.Perm (Fin n))
    (ho : b = true → Odd q) (hx : x ^ q = if b then 1 else rho n)
    (hp : b = false → Commute p (rho n))
    (hturn : ∀ i j : Fin n, i ≠ j → turns b (p * x * p⁻¹) i j q ≤ 1)
    {θ t : ℝ} (hθ : q * θ = π) (hpos : 0 < θ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i j : Fin n) (hij : p i < p j)
    (hs : wave q b x p θ t i = wave q b x p θ t j) :
    signB b * (wave q b x p θ t (x j) - wave q b x p θ t (x i)) < 0 ∧
    0 < signB b * (wave q b x p θ t (x⁻¹ j) - wave q b x p θ t (x⁻¹ i)) := by
  classical
  let u (m : ℕ) := seriesAt b x p j m - seriesAt b x p i m
  have h₀ : 0 < u 0 := by simpa [u, seriesAt] using sub_pos.mpr ((level_lt p i j).mpr hij)
  have hn : i ≠ j := fun e => hij.ne (congrArg p e)
  have hne (m : ℕ) : u m ≠ 0 := by
    have hzn : signB b ^ m ≠ 0 := pow_ne_zero m (by cases b <;> norm_num [signB])
    unfold u seriesAt
    rw [← mul_sub]
    apply mul_ne_zero hzn
    have hdiff := p.injective.ne ((x ^ m).injective.ne hn)
    rcases lt_or_gt_of_ne hdiff with hh | hh
    · exact (sub_pos.mpr ((level_lt _ _ _).mpr hh)).ne'
    · exact (sub_neg.mpr ((level_lt _ _ _).mpr hh)).ne
  have hsingle (r s : ℕ) (hr : r < q) (hs' : s < q) (fr : u r * u (r + 1) < 0)
      (fs : u s * u (s + 1) < 0) : r = s := by
    have hh := hturn _ _ hij.ne
    unfold turns at hh
    rw [Finset.sum_boole, Nat.cast_id] at hh
    exact Finset.card_le_one.mp hh r
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, series_turn b x p i j hn r fr⟩) s
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs', series_turn b x p i j hn s fs⟩)
  have hsum : sineSum q θ t u = 0 := by unfold u; rw [series_diff, hs, sub_self]
  obtain ⟨ht', hneg, hcos⟩ := sign_band hq hθ hpos ht.1 u h₀ hne hsingle hsum
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hpos (by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith)
  let w (m : ℕ) := signB b * (seriesAt b x p (x⁻¹ j) m - seriesAt b x p (x⁻¹ i) m)
  have ws (m : ℕ) : w (m + 1) = u m := by
    unfold w u
    have hi' (l : Fin n) : x (x⁻¹ l) = l := by simp
    rw [series_step, series_step, hi', hi',
      ← mul_sub, ← mul_assoc, signB_square, one_mul]
  have wp : w q = -w 0 := by
    unfold w
    rw [series_period b x p ho hx hp, series_period b x p ho hx hp]
    ring
  have wm : 0 < w 0 := by
    rw [← ws, Nat.sub_add_cancel (by omega : 1 ≤ q), wp] at hneg
    linarith
  have scale (a : ℕ → ℝ) : sineSum q θ t (fun r => signB b * a r) =
      signB b * sineSum q θ t a := by
    rw [sineSum, sineSum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  constructor
  · have he := shift_sine hθ t u
    have hshift : (fun r => u (r + 1)) = fun r => signB b *
        (seriesAt b x p (x j) r - seriesAt b x p (x i) r) := by
      funext r; unfold u; rw [series_step, series_step, mul_sub]
    rw [hshift, scale, series_diff, hsum, mul_zero, zero_sub] at he
    exact neg_of_mul_neg_right (he.trans_lt (neg_neg_of_pos (mul_pos hsin hcos))) ht'.le
  · have he := unshift_sine hθ t w u ws wp
    rw [hsum, mul_zero, zero_add] at he
    unfold w at he
    rw [scale, series_diff] at he
    rw [he]
    have htq := pow_le_one₀ ht.1 ht.2 (n := q)
    exact add_pos_of_pos_of_nonneg (mul_pos ht' (mul_pos hsin hcos))
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr htq) hsin.le) wm.le)

private def Plane {n : ℕ} (x : Equiv.Perm (Fin n)) (L : ℝ) (a : Fin n → ℝ) :=
  ∀ i, a (x i) + a (x⁻¹ i) = L * a i

private theorem wave_plane {n q : ℕ} (b : Bool) (x p : Equiv.Perm (Fin n))
    (ho : b = true → Odd q) (hx : x ^ q = if b then 1 else rho n)
    (hp : b = false → Commute p (rho n)) {θ : ℝ} (hθ : q * θ = π) :
    Plane x (signB b * (2 * cos θ)) (wave q b x p θ 1) := by
  intro i
  let u := seriesAt b x p i
  let w (m : ℕ) := signB b * seriesAt b x p (x⁻¹ i) m
  have scale (a : ℕ → ℝ) : sineSum q θ 1 (fun r => signB b * a r) =
      signB b * sineSum q θ 1 a := by
    rw [sineSum, sineSum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have ha := shift_sine hθ 1 u
  have hu : (fun r => u (r + 1)) = fun r => signB b * seriesAt b x p (x i) r :=
    funext (series_step b x p i)
  rw [hu, scale, one_mul] at ha
  have ws (m : ℕ) : w (m + 1) = u m := by
    unfold w u
    rw [series_step, show x (x⁻¹ i) = i by simp, ← mul_assoc, signB_square, one_mul]
  have wp : w q = -w 0 := by
    unfold w
    rw [series_period b x p ho hx hp]; ring
  have hb := unshift_sine hθ 1 w u ws wp
  unfold w at hb
  rw [scale, one_pow, sub_self, zero_mul, zero_mul, add_zero, one_mul] at hb
  unfold wave
  apply mul_left_cancel₀ (show signB b ≠ 0 by cases b <;> norm_num [signB])
  rw [mul_add, ha, hb, ← mul_assoc (signB b) (_ * _), ← mul_assoc, signB_square]
  unfold u
  ring

private theorem wave_bal {n q : ℕ} (b : Bool) (x p : Equiv.Perm (Fin n))
    (hx : x ^ q = if b then 1 else rho n) (hp : b = false → Commute p (rho n))
    (θ t : ℝ) : Balanced b (wave q b x p θ t) := by
  intro hb i
  subst b
  have hx' : x ^ q = rho n := hx
  have hc (m : ℕ) : Commute (x ^ m) (rho n) := by rw [← hx']; exact Commute.pow_pow_self _ _ _
  rw [wave, wave, sineSum, sineSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro r _
  rw [seriesAt, seriesAt, ← Equiv.Perm.mul_apply, (hc r).eq, Equiv.Perm.mul_apply,
    level_balanced p (hp rfl)]
  ring

private theorem wave_safe {n q : ℕ} (hq : 2 ≤ q) (b : Bool) (x p : Equiv.Perm (Fin n))
    (ho : b = true → Odd q) (hx : x ^ q = if b then 1 else rho n)
    (hp : b = false → Commute p (rho n))
    (hturn : ∀ i j : Fin n, i ≠ j → turns b (p * x * p⁻¹) i j q ≤ 1)
    {θ t : ℝ} (hθ : q * θ = π) (hpos : 0 < θ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Safe x (wave q b x p θ t) := by
  intro i j hne hij
  have h := wave_tie hq b x p ho hx hp hturn hθ hpos ht
  rcases lt_or_gt_of_ne (p.injective.ne hne) with hi | hi
  · obtain ⟨h₁, h₂⟩ := h i j hi hij
    cases b <;> norm_num [signB] at h₁ h₂ ⊢ <;>
      first | exact Or.inl ⟨h₁, h₂⟩ | exact Or.inr ⟨h₁, h₂⟩
  · obtain ⟨h₁, h₂⟩ := h j i hi hij.symm
    cases b <;> norm_num [signB] at h₁ h₂ ⊢ <;>
      first | exact Or.inl ⟨h₁, h₂⟩ | exact Or.inr ⟨h₁, h₂⟩

private theorem wave_zero {n q : ℕ} (hq : 2 ≤ q) (b : Bool) (x p : Equiv.Perm (Fin n))
    (hp : b = false → Commute p (rho n)) {θ : ℝ} (hθ : q * θ = π) (hpos : 0 < θ) :
    Ranks b (wave q b x p θ 0) p := by
  refine ⟨hp, ?_⟩
  intro i j hij
  have hz (i : Fin n) : wave q b x p θ 0 i = sin θ * level p i := by
    unfold wave sineSum
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp [seriesAt]
    · intro r _ hr; simp [zero_pow hr]
  rw [hz, hz]
  have hsin : 0 < sin θ := sin_pos_of_pos_of_lt_pi hpos (by
    have h : (2 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith)
  exact mul_le_mul_of_nonneg_left (le_of_not_gt (fun h => hij.not_gt ((level_lt _ _ _).mp h)))
    hsin.le

private theorem wave_cont {n : ℕ} (q : ℕ) (b : Bool) (x p : Equiv.Perm (Fin n)) (θ : ℝ) :
    Continuous (wave q b x p θ) := by
  apply continuous_pi
  intro i
  unfold wave sineSum
  fun_prop

private def wedge {n : ℕ} (x : Equiv.Perm (Fin n)) (a c : Fin n → ℝ) (i j : Fin n) :=
  (a i - a j) * (c (x i) - c (x j)) - (a (x i) - a (x j)) * (c i - c j)

private def Transverse {n : ℕ} (x : Equiv.Perm (Fin n)) (a c : Fin n → ℝ) :=
  ∀ i j, i ≠ j → wedge x a c i j ≠ 0

private theorem safe_nonzero {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n → ℝ}
    (ha : Safe x a) (i j : Fin n) (hi : i ≠ j) (he : a i - a j = 0) :
    a (x i) - a (x j) ≠ 0 := by
  rcases ha i j hi (sub_eq_zero.mp he) with h | h
  · exact sub_ne_zero.mpr h.1.ne
  · exact sub_ne_zero.mpr h.1.ne'

private theorem plane_transverse {n : ℕ} {x : Equiv.Perm (Fin n)} {a : Fin n → ℝ} {L : ℝ}
    (hL : L ^ 2 < 4) (ha : Plane x L a) (hs : Safe x a) : Transverse x a (a ∘ x) := by
  intro i j hij
  let y := a i - a j
  let z := a (x i) - a (x j)
  have he : a (x (x i)) - a (x (x j)) = L * z - y := by
    have hi := ha (x i)
    have hj := ha (x j)
    rw [show x⁻¹ (x i) = i by simp] at hi
    rw [show x⁻¹ (x j) = j by simp] at hj
    unfold y z; linarith
  change y * (a (x (x i)) - a (x (x j))) - z * z ≠ 0
  rw [he]
  by_cases h : y = 0
  · have hz : z ≠ 0 := safe_nonzero hs _ _ hij h
    rw [h, zero_mul, zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero hz hz)
  have hh := mul_pos (sub_pos.mpr hL) (sq_pos_of_ne_zero h)
  exact ne_of_lt (by nlinarith [sq_nonneg (L * y - 2 * z)])

private theorem skew_nonzero {n : ℕ} {x : Equiv.Perm (Fin n)} {a u v : Fin n → ℝ}
    (ha : Safe x a) (ht : Transverse x u v) (i j : Fin n) (hij : i ≠ j)
    (hu : wedge x a u i j = 0) (hv : wedge x a v i j = 0) : False := by
  have hh := ht i j hij
  have h₀ : (a i - a j) * wedge x u v i j = 0 := by
    calc
      _ = (u i - u j) * wedge x a v i j - (v i - v j) * wedge x a u i j := by unfold wedge; ring
      _ = 0 := by rw [hu, hv]; ring
  have h₁ : (a (x i) - a (x j)) * wedge x u v i j = 0 := by
    calc
      _ = (u (x i) - u (x j)) * wedge x a v i j -
          (v (x i) - v (x j)) * wedge x a u i j := by unfold wedge; ring
      _ = 0 := by rw [hu, hv]; ring
  exact safe_nonzero ha i j hij ((mul_eq_zero.mp h₀).resolve_right hh)
    ((mul_eq_zero.mp h₁).resolve_right hh)

private theorem exists_bridge {n : ℕ} {x : Equiv.Perm (Fin n)} {a u : Fin n → ℝ} {L : ℝ}
    {b : Bool} (hL : L ^ 2 < 4) (hx : b = false → Commute x (rho n))
    (ha : Safe x a) (hu : Safe x u) (hub : Balanced b u) (hup : Plane x L u) :
    ∃ c, Balanced b c ∧ Plane x L c ∧ Transverse x a c ∧ Transverse x u c := by
  classical
  let v := u ∘ x
  have huv : Transverse x u v := plane_transverse hL hup hu
  let bad (w : Fin n → ℝ) := (Finset.univ : Finset (Fin n × Fin n)).image
    (fun ij => -(wedge x w u ij.1 ij.2) / wedge x w v ij.1 ij.2)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (bad a ∪ bad u)
  rw [Finset.mem_union, not_or] at ht
  let c (i : Fin n) := u i + t * v i
  have htr (w : Fin n → ℝ) (hs : Safe x w) (h : t ∉ bad w) : Transverse x w c := by
    intro i j hij he
    have hh : t * wedge x w v i j = -wedge x w u i j := by
      have e : wedge x w c i j = wedge x w u i j + t * wedge x w v i j := by
        unfold wedge c; ring
      rw [he] at e; linarith
    have hne : wedge x w v i j ≠ 0 := by
      intro he'
      rw [he', mul_zero] at hh
      exact skew_nonzero hs huv _ _ hij (by linarith) he'
    apply h
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, (eq_div_iff hne |>.mpr hh).symm⟩
  refine ⟨c, ?_, ?_, htr a ha ht.1, htr u hu ht.2⟩
  · intro hb i
    unfold c v
    simp only [Function.comp_apply, ← Equiv.Perm.mul_apply, (hx hb).eq]
    change u (rho n i) + t * u (rho n (x i)) = _
    rw [hub hb, hub hb]
    ring
  · intro i
    have hh := hup (x i)
    have hi := hup i
    rw [show x⁻¹ (x i) = i by simp] at hh
    simp only [c, v, Function.comp_apply, show x (x⁻¹ i) = i by simp]
    nlinarith [congrArg (fun y => t * y) hh]

private theorem segment_safe {n : ℕ} {x : Equiv.Perm (Fin n)} {a c : Fin n → ℝ} {L : ℝ}
    (ha : Safe x a) (hap : Plane x L a) (hcp : Plane x L c)
    (ht : Transverse x a c) (t : ℝ) : Safe x (fun i => (1 - t) * a i + t * c i) := by
  intro i j hij he
  let u (k : Fin n) := (1 - t) * a k + t * c k
  have hplane (k : Fin n) : u (x k) + u (x⁻¹ k) = L * u k := by
    unfold u
    nlinarith [congrArg (fun y => t * y) (hcp k), congrArg (fun y => (1 - t) * y) (hap k)]
  have hne : u (x i) ≠ u (x j) := by
    intro hh
    have e : t * wedge x a c i j = 0 := by
      calc
        _ = (a i - a j) * (u (x i) - u (x j)) - (a (x i) - a (x j)) * (u i - u j) := by
          unfold wedge u; ring
        _ = 0 := by rw [hh, show u i = u j from he]; ring
    have h₀ := (mul_eq_zero.mp e).resolve_right (ht i j hij)
    subst t
    have hi : a i = a j := by simpa using he
    have hxi : a (x i) = a (x j) := by simpa [u] using hh
    exact safe_nonzero ha _ _ hij (sub_eq_zero.mpr hi) (sub_eq_zero.mpr hxi)
  have eq := hplane i
  rw [show u i = u j from he, ← hplane j] at eq
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact Or.inl ⟨hl, show u (x⁻¹ j) < u (x⁻¹ i) by linarith⟩
  · exact Or.inr ⟨hl, show u (x⁻¹ i) < u (x⁻¹ j) by linarith⟩

private theorem path_transfer {n : ℕ} {b : Bool} {P : Equiv.Perm (Fin n) → Prop}
    (x : Equiv.Perm (Fin n)) (stepP : ClosedMoves b P x) (f : ℝ → Fin n → ℝ)
    (hc : Continuous f) (hreg : ∀ t ∈ Set.Icc (0 : ℝ) 1, Balanced b (f t) ∧ Safe x (f t))
    (p r : Equiv.Perm (Fin n)) (hp : Ranks b (f 0) p) (hr : Ranks b (f 1) r) :
    P p ↔ P r := by
  let s := f '' Set.Icc (0:ℝ) 1
  have hcon : IsPreconnected s := isPreconnected_Icc.image _ hc.continuousOn
  have hs : ∀ a ∈ s, Balanced b a ∧ Safe x a := by
    rintro a ⟨t, ht, rfl⟩; exact hreg _ ht
  have h₀ : f 0 ∈ s := ⟨0, by simp, rfl⟩
  have h₁ : f 1 ∈ s := ⟨1, by simp, rfl⟩
  exact ⟨connected_transfer x stepP _ hcon hs h₀ h₁ hp hr,
    connected_transfer x stepP _ hcon hs h₁ h₀ hr hp⟩

private theorem segment_transfer {n : ℕ} {b : Bool} {P : Equiv.Perm (Fin n) → Prop}
    (x : Equiv.Perm (Fin n)) (stepP : ClosedMoves b P x) (a c : Fin n → ℝ) {L : ℝ}
    (ha : Safe x a) (hab : Balanced b a) (hcb : Balanced b c)
    (hap : Plane x L a) (hcp : Plane x L c) (ht : Transverse x a c)
    (p r : Equiv.Perm (Fin n)) (hp : Ranks b a p) (hr : Ranks b c r) :
    P p ↔ P r := by
  let f (t : ℝ) (i : Fin n) := (1 - t) * a i + t * c i
  have hf₀ : f 0 = a := by ext; simp [f]
  have hf₁ : f 1 = c := by ext; simp [f]
  refine path_transfer x stepP f (by unfold f; fun_prop) ?_ p r (hf₀.symm ▸ hp) (hf₁.symm ▸ hr)
  intro t _
  refine ⟨?_, segment_safe ha hap hcp ht t⟩
  intro he i
  unfold f
  rw [hab he, hcb he]; ring

private theorem plane_transfer {n : ℕ} {b : Bool} {P : Equiv.Perm (Fin n) → Prop}
    (x : Equiv.Perm (Fin n)) (stepP : ClosedMoves b P x) (a u : Fin n → ℝ) {L : ℝ}
    (hL : L ^ 2 < 4) (hx : b = false → Commute x (rho n))
    (ha : Safe x a) (hu : Safe x u) (hab : Balanced b a) (hub : Balanced b u)
    (hap : Plane x L a) (hup : Plane x L u) (p r : Equiv.Perm (Fin n))
    (hp : Ranks b a p) (hr : Ranks b u r) : P p ↔ P r := by
  obtain ⟨c, hcb, hcp, hac, huc⟩ := exists_bridge hL hx ha hu hub hup
  obtain ⟨s, hs⟩ := ranks_exist hcb
  exact (segment_transfer x stepP a c ha hab hcb hap hcp hac p s hp hs).trans
    (segment_transfer x stepP u c hu hub hcb hup hcp huc r s hr hs).symm

private theorem project_order {n q : ℕ} (hq : 2 ≤ q) {b : Bool} (x : Equiv.Perm (Fin n))
    (ho : b = true → Odd q) (hx : x ^ q = if b then 1 else rho n)
    {P : Equiv.Perm (Fin n) → Prop} (stepP : ClosedMoves b P x) {θ : ℝ}
    (hθ : q * θ = π) (hpos : 0 < θ) (p : Equiv.Perm (Fin n))
    (hp : b = false → Commute p (rho n))
    (hturn : ∀ i j : Fin n, i ≠ j → turns b (p * x * p⁻¹) i j q ≤ 1) :
    ∃ a r, Safe x a ∧ Balanced b a ∧ Plane x (signB b * (2 * cos θ)) a ∧
      Ranks b a r ∧ (P p ↔ P r) := by
  let f := wave q b x p θ
  have hb : Balanced b (f 1) := wave_bal b x p hx hp _ _
  obtain ⟨r, hr⟩ := ranks_exist hb
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : Safe x (f t) :=
    wave_safe hq b x p ho hx hp hturn hθ hpos ht
  refine ⟨f 1, r, hs _ (by simp), hb, wave_plane b x p ho hx hp hθ, hr, ?_⟩
  exact path_transfer x stepP f (wave_cont _ _ _ _ _) (fun t ht => ⟨wave_bal b x p hx hp _ _,
    hs _ ht⟩) p r (wave_zero hq b x p hp hθ hpos) hr

end Waves

open Real in
private theorem walk_connection {n q : ℕ} (hq : 2 ≤ q) (b : Bool)
    (ho : b = true → Odd q)
    (x y p : Equiv.Perm (Fin n)) (hp : p * x * p⁻¹ = y)
    (hx : x ^ q = if b then 1 else rho n) (hy : y ^ q = if b then 1 else rho n)
    (tx : ∀ i j : Fin n, i ≠ j → turns b x i j q ≤ 1)
    (ty : ∀ i j : Fin n, i ≠ j → turns b y i j q ≤ 1)
    (P : Equiv.Perm (Fin n) → Prop) (hP : P 1) (stepP : ClosedMoves b P x) : P p := by
  let θ := π / (q:ℝ)
  have hqp : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hpos : 0 < θ := div_pos pi_pos hqp
  have hθ : q * θ = π := by unfold θ; field_simp
  have hsi : 0 < sin θ := sin_pos_of_pos_of_lt_pi hpos (by
    have hh : (2:ℝ) ≤ q := by exact_mod_cast hq
    nlinarith)
  have hL : (signB b * (2 * cos θ)) ^ 2 < 4 := by
    rw [mul_pow, pow_two (signB b), signB_square, one_mul]
    nlinarith [sin_sq_add_cos_sq θ, sq_pos_of_pos hsi]
  have hxc : b = false → Commute x (rho n) := by
    intro h; subst b
    change x ^ q = rho n at hx
    rw [← hx]; exact Commute.self_pow _ _
  have hpc : b = false → Commute p (rho n) := by
    intro h; subst b
    have he := congrArg (fun z => z ^ q) hp
    change (p * x * p⁻¹) ^ q = y ^ q at he
    rw [conj_pow, hx, hy] at he
    exact mul_inv_eq_iff_eq_mul.mp he
  obtain ⟨a, r, ha, hab, hap, hr, he⟩ := project_order hq x ho hx (P := P) stepP hθ hpos 1
    (fun _ => Commute.one_left _) (by simpa using tx)
  obtain ⟨u, s, hu, hub, hup, hs, hf⟩ := project_order hq x ho hx (P := P) stepP hθ hpos p hpc
    (by rw [hp]; exact ty)
  have hh := plane_transfer (P := P) x stepP a u hL hxc ha hu hab hub hap hup r s hr hs
  exact hf.mpr (hh.mp (he.mp hP))

private theorem order_connection {n q : ℕ} (_hn : 4 ≤ n) (hq : 2 ≤ q) (b : Bool)
    (hb : if b then Odd q ∧ 2 * q ≤ n else 4 * q ≤ n)
    (x y : Equiv.Perm (Fin n)) (hc : IsConj x y) (_hne : x ≠ y)
    (hx : x ^ q = if b then 1 else rho n) (hy : y ^ q = if b then 1 else rho n)
    (tx : ∀ i j : Fin n, i ≠ j → turns b x i j q ≤ 1)
    (ty : ∀ i j : Fin n, i ≠ j → turns b y i j q ≤ 1)
    (P : Equiv.Perm (Fin n) → Prop) (hP : P x)
    (stepP : ∀ z i, P z → OpenStep b z i → ∀ t, gate b i * t = z * gate b i → P t) : P y := by
  obtain ⟨p, hp⟩ := isConj_iff.mp hc
  have ho : b = true → Odd q := by intro h; subst b; exact hb.1
  rw [← hp]
  refine walk_connection hq b ho x y p hp hx hy tx ty (fun r => P (r * x * r⁻¹)) (by simpa) ?_
  intro r j hr hj
  have hj' : b = false → j ≤ mirror j := by intro h; subst b; exact hj.1
  apply stepP _ j hr hj
  have hh : gate b j * gate b j = 1 := by
    simpa only [gate_inv b j hj'] using inv_mul_cancel (gate b j)
  rw [mul_inv_rev, gate_inv b j hj']
  simp only [← mul_assoc, hh, one_mul]

private def Rich {n : ℕ} (a : Br n) :=
  ∀ p : Equiv.Perm (Fin n), Commute p (strandMap n a) → Lifts p a a

private theorem rich_ordinary {n q : ℕ} (hq : 2 ≤ q) (v : W n) (hv : Layer 1 q v) :
    Rich (wordValue v) := by
  let x := strands v
  let P (p : Equiv.Perm (Fin n)) := ∃ w : W n, wordValue w ^ q = delta n ∧
    Lifts p (wordValue v) (wordValue w)
  have hvq : wordValue v ^ q = delta n := by simpa using hv.2
  have hx := (layer_properties (by omega) v hvq).2.2
  have heq (p : Equiv.Perm (Fin n)) (w : W n) (h : Lifts p (wordValue v) (wordValue w)) :
      p * x * p⁻¹ = strands w := by simpa only [strand_word, x] using h.equiv
  have hP : P 1 := ⟨v, hvq, Lifts.refl _⟩
  have stepP : ClosedMoves false P x := by
    rintro p i ⟨w, hw, he⟩ hi
    rw [heq p w he] at hi
    change i ≤ mirror i ∧ (Falls (strands w) i ∨ Falls (strands w)⁻¹ i) at hi
    obtain ⟨u, hu, hm, _⟩ := folded_flip (by omega) w hw i (mirror i) hi.1 rfl hi.2
    exact ⟨u, hu, he.trans hm⟩
  intro p hp
  rw [strand_word] at hp
  have hc : p * x * p⁻¹ = x := by rw [show p * x = x * p from hp.eq, mul_inv_cancel_right]
  obtain ⟨w, hw, he⟩ := walk_connection hq false (by simp) x x p hc hx hx
    (layer_turns _ hv) (layer_turns _ hv) P hP stepP
  have hσ : strands v = strands w := hc.symm.trans (heq _ _ he)
  rw [simple_unique _ _ hv.1 (layer_properties (by omega) w hw).1 (route_of_strands hσ)] at he
  have ht := simple_unique _ _ hv.1 (layer_properties (by omega) w hw).1 (route_of_strands hσ)
  rw [ht]; exact he

private theorem rich_twisted {n q : ℕ} (hq : 2 ≤ q) (ho : Odd q) (v : W n)
    (hv : Layer (delta n) q v) : Rich (wordValue v * delta n) := by
  let x := strands v * rho n
  let P (p : Equiv.Perm (Fin n)) := ∃ w : W n, Layer (delta n) q w ∧
    Lifts p (wordValue v * delta n) (wordValue w * delta n)
  have heq (p : Equiv.Perm (Fin n)) (w : W n)
      (h : Lifts p (wordValue v * delta n) (wordValue w * delta n)) :
      p * x * p⁻¹ = strands w * rho n := by
    simpa only [map_mul, strand_word, strand_delta, x] using h.equiv
  have hP : P 1 := ⟨v, hv, Lifts.refl _⟩
  have stepP : ClosedMoves true P x := by
    rintro p i ⟨w, hw, he⟩ hi
    rw [heq p w he] at hi
    obtain ⟨u, hu, hm, _⟩ := twist_flip (by omega) ho w hw i hi
    exact ⟨u, hu, he.trans hm⟩
  intro p hp
  rw [map_mul, strand_word, strand_delta] at hp
  have hc : p * x * p⁻¹ = x := by rw [show p * x = x * p from hp.eq, mul_inv_cancel_right]
  have hx := (odd_strands ho v hv).1
  obtain ⟨w, hw, he⟩ := walk_connection hq true (fun _ => ho) x x p hc hx hx
    (twisted_turns _ hv) (twisted_turns _ hv) P hP stepP
  have hσ : strands v = strands w := mul_right_cancel (hc.symm.trans (heq _ _ he))
  rw [← simple_unique _ _ hv.1 hw.1 (route_of_strands hσ)] at he
  exact he

private theorem rich_delta (n : ℕ) : Rich (delta n) := by
  intro p hp
  rw [strand_delta] at hp
  induction he : energy p using Nat.strong_induction_on generalizing p with
  | ind e ih =>
    by_cases h₀ : p = 1
    · rw [h₀]; exact Lifts.refl _
    obtain ⟨i, hi⟩ := falls_exists p h₀
    have aux (j k : Fin (n - 1)) (hle : j ≤ k) (hk : k = mirror j)
        (hj : Falls p j) (h₁ : Falls p k) : Lifts p (delta n) (delta n) := by
      let t := foldWord j k
      have ht : Lifts (strands t) (delta n) (delta n) := by
        refine ⟨wordValue t, strand_word t, ?_⟩
        rw [(fold_comm j k hle hk).eq, mul_inv_cancel_right]
      have hρ := ht.equiv
      rw [strand_delta, mul_inv_eq_iff_eq_mul] at hρ
      have hcomm : Commute (strands t) (rho n) := hρ
      have hlt := (energy_fold p j k hle hj h₁).trans_eq he
      have lift := ht.trans (ih _ hlt _ (hp.mul_left hcomm) rfl)
      have hinv : (strands t)⁻¹ = strands t := by
        rw [← strands_rev]; exact strands_congr (fold_rev j k hle)
      have hs : strands t * strands t = 1 := by simpa only [hinv] using inv_mul_cancel (strands t)
      change Lifts (p * strands t * strands t) (delta n) (delta n) at lift
      rwa [mul_assoc, hs, mul_one] at lift
    have hm := falls_mirror hp i hi
    rcases le_total i (mirror i) with h | h
    · exact aux i _ h rfl hi hm
    · exact aux (mirror i) i h (by simp [mirror]) hm hi

private theorem ordinary_lift {n q : ℕ} (hn : 4 ≤ n) (hq : 2 ≤ q) (hle : 4 * q ≤ n)
    (v w : W n) (hv : Layer 1 q v) (hw : Layer 1 q w) (hdiff : route v ≠ route w) :
    IsConj (wordValue v * 1) (wordValue w * 1) := by
  let P (z : Equiv.Perm (Fin n)) := ∃ u : W n, strands u = z ∧
    wordValue u ^ q = delta n ∧ IsConj (wordValue v) (wordValue u)
  have hp : 0 < q := by omega
  have hvq : wordValue v ^ q = delta n := by simpa using hv.2
  have hwq : wordValue w ^ q = delta n := by simpa using hw.2
  have hP : P (strands v) := ⟨v, rfl, hvq, IsConj.refl _⟩
  have hh : P (strands w) := by
    refine order_connection hn hq false hle _ _ (even_perm_conj hq v w hv hw)
      (fun he => hdiff (route_of_strands he)) (layer_properties hp v hvq).2.2
      (layer_properties hp w hwq).2.2 (layer_turns v hv) (layer_turns w hw) P hP ?_
    rintro z i ⟨u, rfl, hu, hvu⟩ hi t ht
    change i ≤ mirror i ∧ (Falls (strands u) i ∨ Falls (strands u)⁻¹ i) at hi
    obtain ⟨a, ha, hua, he⟩ := folded_flip hp u hu i (mirror i) hi.1 rfl hi.2
    exact ⟨a, mul_left_cancel (he.trans ht.symm), ha, hvu.trans hua.isConj⟩
  obtain ⟨u, hu, huq, hvu⟩ := hh
  rw [mul_one, mul_one, ← simple_unique _ _ (layer_properties hp u huq).1 hw.1
    (route_of_strands hu)]
  exact hvu

private theorem twisted_lift {n q : ℕ} (hn : 4 ≤ n) (hq : 2 ≤ q) (ho : Odd q) (hle : 2 * q ≤ n)
    (v w : W n) (hv : Layer (delta n) q v) (hw : Layer (delta n) q w)
    (hdiff : route v ≠ route w) : IsConj (wordValue v * delta n) (wordValue w * delta n) := by
  let P (z : Equiv.Perm (Fin n)) := ∃ u : W n, strands u * rho n = z ∧
    Layer (delta n) q u ∧ IsConj (wordValue v * delta n) (wordValue u * delta n)
  have hP : P (strands v * rho n) := ⟨v, rfl, hv, IsConj.refl _⟩
  have hh : P (strands w * rho n) := by
    refine order_connection hn hq true (show Odd q ∧ 2 * q ≤ n from ⟨ho, hle⟩) _ _
      (odd_perm_conj hq ho v w hv hw) (fun he => hdiff (route_of_strands (mul_right_cancel he)))
      (odd_strands ho v hv).1 (odd_strands ho w hw).1 (twisted_turns v hv) (twisted_turns w hw)
      P hP ?_
    rintro z i ⟨u, rfl, hu, hvu⟩ hi t ht
    obtain ⟨a, ha, hua, he⟩ := twist_flip (by omega) ho u hu i hi
    exact ⟨a, mul_left_cancel (he.trans ht.symm), ha, hvu.trans hua.isConj⟩
  obtain ⟨u, hu, huq, hvu⟩ := hh
  rw [← simple_unique _ _ huq.1 hw.1 (route_of_strands (mul_right_cancel hu))]
  exact hvu

end PeriodicOrders

private theorem layer_conjugacy {n q : ℕ} (hn : 4 ≤ n) (hq : 2 ≤ q) (d : Br n)
    (hd : (d = 1 ∧ 4 * q ≤ n) ∨ (d = delta n ∧ Odd q ∧ 2 * q ≤ n))
    (v w : W n) (hv : Layer d q v) (hw : Layer d q w) (hdiff : route v ≠ route w) :
    IsConj (wordValue v * d) (wordValue w * d) := by
  rcases hd with ⟨rfl, hle⟩ | ⟨rfl, ho, hle⟩
  · exact ordinary_lift hn hq hle v w hv hw hdiff
  · exact twisted_lift hn hq ho hle v w hv hw hdiff

private theorem layer_cases {n q : ℕ} (hn : 4 ≤ n) (hq : 2 ≤ q) (d : Br n)
    (hd : (d = 1 ∧ 4 * q ≤ n) ∨ (d = delta n ∧ Odd q ∧ 2 * q ≤ n))
    (v w : W n) (hv : Layer d q v) (hw : Layer d q w) :
    IsConj (wordValue v * d) (wordValue w * d) := by
  by_cases he : route v = route w
  · rw [simple_unique v w hv.1 hw.1 he]
  by_cases h₂ : q = 2
  · subst q
    rcases hd with ⟨rfl, _⟩ | ⟨_, ho, _⟩
    · rw [mul_one, mul_one]
      exact square_lift v w (by simpa using hv.2) (by simpa using hw.2)
    · obtain ⟨m, hm⟩ := ho
      omega
  exact layer_conjugacy hn (by omega) d hd v w hv hw he

private theorem even_layer {n q : ℕ} (hq : 0 < q) (x : Br n)
    (h : x ^ (2 * q) = centralTwist n) :
    ∃ v : W n, IsConj x (wordValue v * 1) ∧ Layer 1 q v := by
  have he : (delta n) ^ 2 = (x ^ q) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, h]; rfl
  have hz (y : Br n) : Commute ((delta n) ^ 2) y := centralTwist_commutes n y
  obtain ⟨g, hg⟩ := isConj_iff.mp (normalizedRoot _ _ (by decide) he (delta_normalizes n) hz).symm
  let a := g * x * g⁻¹
  have ha : a ^ q = delta n := by unfold a; rw [conj_pow, hg]
  have hd : NormalizesPositive (1 : Br n) := by intro u hu; simpa using hu
  obtain ⟨v, hv, hl⟩ := normalize_packet hq a 1 hd (fun y => by simp [Commute])
    (Commute.one_right _) (by rw [ha]; exact delta_normalizes n) (fun y => by rw [ha]; exact hz y)
    (by rw [ha, one_pow, mul_one])
  exact ⟨v, (isConj_iff.mpr ⟨g, rfl⟩).trans hv, divides_delta hq _ hd v hl, hl⟩

private theorem odd_layer {n q : ℕ} (hq : 0 < q) (ho : Odd q) (x : Br n)
    (h : x ^ q = centralTwist n) :
    ∃ v : W n, IsConj (x ^ (q / 2 + 1)) (wordValue v * delta n) ∧ Layer (delta n) q v := by
  let a := x ^ (q / 2 + 1)
  have ha : a ^ q = delta n * delta n ^ q := by
    have h₂ : 2 * (q / 2 + 1) = q + 1 := by obtain ⟨m, rfl⟩ := ho; omega
    unfold a
    rw [← pow_mul, Nat.mul_comm, pow_mul, h]
    change ((delta n) ^ 2) ^ _ = _
    rw [← pow_mul, h₂, pow_succ']
  have hz (y : Br n) : Commute ((delta n) ^ 2) y := centralTwist_commutes n y
  have hd := delta_normalizes n
  have hz' (y : Br n) : Commute ((a ^ q) ^ 2) y := by
    rw [ha, ← pow_succ', ← pow_mul, Nat.mul_comm, pow_mul]
    exact (hz y).pow_left _
  obtain ⟨v, hv, hl⟩ := normalize_packet hq a _ hd hz (Commute.refl _)
    (by rw [ha, ← pow_succ']; exact normalPower hd _) hz' ha
  exact ⟨v, hv, divides_delta hq _ hd v hl, hl⟩

private theorem fullTwist {n p : ℕ} (hn : 4 ≤ n) (hp : 3 ≤ p) (hle : 2 * p ≤ n)
    (v w : W n) (ha : wordValue v ^ p = centralTwist n)
    (hb : wordValue w ^ p = centralTwist n) : IsConj (wordValue v) (wordValue w) := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨q, hq⟩ := he
    rw [← two_mul] at hq
    subst p
    obtain ⟨r, hr, h₁⟩ := even_layer (by omega : 0 < q) _ ha
    obtain ⟨s, hs, h₂⟩ := even_layer (by omega : 0 < q) _ hb
    have h := layer_cases hn (by omega : 2 ≤ q) _ (Or.inl ⟨rfl, by omega⟩) r s h₁ h₂
    exact (hr.trans h).trans hs.symm
  · obtain ⟨r, hr, h₁⟩ := odd_layer (by omega : 0 < p) ho _ ha
    obtain ⟨s, hs, h₂⟩ := odd_layer (by omega : 0 < p) ho _ hb
    have h := layer_cases hn (by omega : 2 ≤ p) _ (Or.inr ⟨rfl, ho, hle⟩) r s h₁ h₂
    obtain ⟨g, hg⟩ := isConj_iff.mp (((hr.trans h).trans hs.symm).pow 2)
    have he : (p / 2 + 1) * 2 = p + 1 := by obtain ⟨m, rfl⟩ := ho; omega
    rw [← pow_mul, ← pow_mul, he, pow_succ, pow_succ, ha, hb, ← mul_assoc,
      (centralTwist_commutes n g).symm.eq, mul_assoc, mul_assoc] at hg
    exact isConj_iff.mpr ⟨g, by rw [mul_assoc]; exact mul_left_cancel hg⟩

private theorem reduce_twist {n k : ℕ} (hn : 2 ≤ n) (hk : 1 < k)
    (v w : W n) (ha : wordValue v ^ k = centralTwist n)
    (hb : wordValue w ^ k = centralTwist n) : IsConj (wordValue v) (wordValue w) := by
  have hv := periodic_full v ha
  have hw := periodic_full w hb
  have hd := periodic_order hn hk v ha
  have hl := twist_length hn v ha
  by_cases h₂ : k = 2
  · subst k
    exact centralRootTwo (m := 1) _ _ (by rw [pow_one]; exact ha) (by rw [pow_one]; exact hb)
  by_cases h₀ : k = n
  · subst k
    have hx := Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) hl
    exact short_pair v w hv hw (by omega : 0 < n) (ha.trans hb.symm) (by omega)
  by_cases h₁ : k = n - 1
  · exact (regular_next (by omega) h₁ v hv ha).trans (regular_next (by omega) h₁ w hw hb).symm
  have hle : 2 * k ≤ n := by
    rcases hd with h | h
    · have := Nat.le_of_dvd (by omega : 0 < n - 1) h
      have := Nat.le_of_dvd (by omega : 0 < n - 1 - k) (Nat.dvd_sub h (dvd_refl k))
      omega
    · have := Nat.le_of_dvd (by omega : 0 < n) h
      have := Nat.le_of_dvd (by omega : 0 < n - k) (Nat.dvd_sub h (dvd_refl k))
      omega
  exact fullTwist (by omega) (by omega) hle v w ha hb

private theorem periodic_roots {n k m : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (a b : Br n)
    (ha : a ^ k = centralTwist n ^ m) (hb : b ^ k = centralTwist n ^ m) : IsConj a b := by
  let g := Nat.gcd k m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m hk
  have h₀ : k / g * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k m)
  have h₁ : m / g * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right k m)
  have hx (x : Br n) (he : x ^ k = centralTwist n ^ m) :
      x ^ (k / g) = centralTwist n ^ (m / g) := by
    apply commuting_unique _ _ hg _ ((centralTwist_commutes n _).pow_left _).symm
    rw [← pow_mul, ← pow_mul, h₀, h₁, he]
  have hk' : 0 < k / g := Nat.pos_of_mul_pos_right (by rwa [h₀] : 0 < k / g * g)
  by_cases h : k / g = 1
  · have hh := (hx a ha).trans (hx b hb).symm
    rw [h, pow_one, pow_one] at hh
    rw [hh]
  exact centralCoprime (by omega : 1 < k / g) (Nat.coprime_div_gcd_div_gcd hg)
    (reduce_twist hn (by omega : 1 < k / g)) _ _ (hx a ha) (hx b hb)

section ColoredRoots

private theorem rich_conj {n : ℕ} {x y : Br n} (h : IsConj x y) (hy : Rich y) : Rich x := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  intro p hp
  let r := strandMap n g
  have he : Commute (r * p * r⁻¹) (strandMap n (g * x * g⁻¹)) := by
    rw [map_mul, map_mul, map_inv]
    change r * p * r⁻¹ * (r * strandMap n x * r⁻¹) = r * strandMap n x * r⁻¹ * (r * p * r⁻¹)
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc p, hp.eq, mul_assoc]
  obtain ⟨c, hc, hc'⟩ := hy _ he
  have ha : Lifts r x (g * x * g⁻¹) := ⟨g, rfl, rfl⟩
  have hb : Lifts (r * p * r⁻¹) (g * x * g⁻¹) (g * x * g⁻¹) := ⟨c, hc, hc'⟩
  have hd : Lifts r⁻¹ (g * x * g⁻¹) x := by
    exact ⟨g⁻¹, map_inv _ _, by rw [inv_inv, mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left]⟩
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using (ha.trans hb).trans hd

private theorem rich_primitive {n k : ℕ} (hk : 1 < k) (x : Br n)
    (h : x ^ k = centralTwist n) : Rich x := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨q, hq⟩ := he
    rw [← two_mul] at hq
    subst k
    obtain ⟨v, hv, hl⟩ := even_layer (by omega : 0 < q) x h
    rw [mul_one] at hv
    apply rich_conj hv
    by_cases hh : q = 1
    · have ht := hl.2
      rw [hh, mul_one, pow_one, one_pow, mul_one] at ht
      rw [ht]
      exact rich_delta n
    exact rich_ordinary (by omega : 2 ≤ q) v hl
  · obtain ⟨v, hv, hl⟩ := odd_layer (by omega : 0 < k) ho x h
    have hr := rich_conj hv (rich_twisted hk ho _ hl)
    intro p hp
    obtain ⟨g, hg, he⟩ := hr p (by rw [map_pow]; exact hp.pow_right _)
    have he' := congrArg (· ^ 2) he
    have h₂ : (k / 2 + 1) * 2 = k + 1 := by obtain ⟨r, rfl⟩ := ho; omega
    change (g * x ^ (k / 2 + 1) * g⁻¹) ^ 2 = (x ^ (k / 2 + 1)) ^ 2 at he'
    rw [conj_pow, ← pow_mul, h₂, pow_succ, h, ← mul_assoc, (centralTwist_commutes n g).symm.eq,
      mul_assoc, mul_assoc] at he'
    exact ⟨g, hg, by rw [mul_assoc]; exact mul_left_cancel he'⟩

private theorem map_pair_order {n k : ℕ} (hk : 1 < k) (x : Br n)
    (h : x ^ k = centralTwist n) : PairOrder k (strandMap n x) := by
  obtain ⟨v, hv⟩ :=
    positiveConjugate x (by omega : 0 < k) (by rw [h]; exact centralTwist_positive n)
  obtain ⟨g, hg⟩ := isConj_iff.mp hv
  have hx : wordValue v ^ k = centralTwist n := by
    rw [← hg, conj_pow, h, (centralTwist_commutes n g).symm.eq, mul_inv_cancel_right]
  have he := strands_pair v hx
  rw [← strand_word, ← hg, map_mul, map_mul, map_inv] at he
  constructor
  · rw [← map_pow, h, strand_full]
  · intro i j hne m hi hj
    apply he.2 _ _ ((strandMap n g).injective.ne hne) m
    · rw [conj_pow]; simp [hi]
    · rw [conj_pow]; simp [hj]

private theorem rich_lift {n : ℕ} {x y : Br n} (hx : Rich x) (h : IsConj x y)
    (p : Equiv.Perm (Fin n)) (hp : p * strandMap n x = strandMap n y * p) : Lifts p x y := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  have he : Lifts (strandMap n g) x y := ⟨g, rfl, hg⟩
  have hc : Commute ((strandMap n g)⁻¹ * p) (strandMap n x) := by
    change _ * _ * strandMap n x = strandMap n x * _
    rw [mul_assoc, hp, ← he.equiv]
    simp only [mul_assoc, inv_mul_cancel_left]
  simpa only [mul_inv_cancel_left] using (hx _ hc).trans he

private theorem colored_primitive {n k : ℕ} (hk : 1 < k) (x y : Br n)
    (ha : x ^ k = centralTwist n) (hb : y ^ k = centralTwist n) (c : Fin n → ℕ)
    (cx : Preserves c (strandMap n x)) (cy : Preserves c (strandMap n y)) :
    ∃ g : Br n, Preserves c (strandMap n g) ∧ g * x * g⁻¹ = y := by
  obtain ⟨p, hp, he⟩ := colored_perm hk _ _ (map_pair_order hk _ ha) (map_pair_order hk _ hb)
    c cx cy
  have hc : IsConj x y := by
    by_cases hn : n ≤ 1
    · have : IsEmpty (Fin (n - 1)) := ⟨fun i => by have := i.isLt; omega⟩
      have ht (g : Br n) : g = 1 := by
        induction g using PresentedGroup.induction_on with
        | H w => rw [Subsingleton.elim w 1, map_one]
      rw [ht x, ht y]
    exact periodic_roots (m := 1) (by omega : 2 ≤ n) (by omega : 0 < k) x y
      (by rw [pow_one]; exact ha) (by rw [pow_one]; exact hb)
  obtain ⟨g, hg, hg'⟩ := rich_lift (rich_primitive hk x ha) hc p he
  exact ⟨g, by rw [hg]; exact hp, hg'⟩

private theorem preserves_pow {n : ℕ} {c : Fin n → ℕ} {x : Equiv.Perm (Fin n)}
    (h : Preserves c x) (k : ℕ) : Preserves c (x ^ k) := by
  intro i
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]

private theorem colored_coprime {n k m : ℕ} (hk : 1 < k) (hc : k.Coprime m)
    (x y : Br n) (ha : x ^ k = centralTwist n ^ m) (hb : y ^ k = centralTwist n ^ m)
    (c : Fin n → ℕ) (cx : Preserves c (strandMap n x)) (cy : Preserves c (strandMap n y)) :
    ∃ g : Br n, Preserves c (strandMap n g) ∧ g * x * g⁻¹ = y := by
  obtain ⟨r, _, hr⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc.symm hk
  let s := m * r / k
  have hrs : m * r = 1 + k * s := by
    have he := Nat.mod_add_div (m * r) k
    rw [hr] at he
    exact he.symm
  let f (z : Br n) := z ^ r * (centralTwist n ^ s)⁻¹
  have hf (z : Br n) (hz : z ^ k = centralTwist n ^ m) : (f z) ^ k = centralTwist n := by
    have ho := ((centralTwist_commutes n (z ^ r)).pow_left s).symm
    unfold f
    rw [(Commute.inv_right_iff.mpr ho).mul_pow, inv_pow, ← pow_mul, Nat.mul_comm r,
      pow_mul, hz, ← pow_mul, hrs, pow_add, pow_one, Nat.mul_comm k, pow_mul, mul_inv_cancel_right]
  have lift (z : Br n) (hz : z ^ k = centralTwist n ^ m) : (f z) ^ m = z := by
    have ho := ((centralTwist_commutes n (z ^ r)).pow_left s).symm
    unfold f
    rw [(Commute.inv_right_iff.mpr ho).mul_pow, inv_pow, ← pow_mul, Nat.mul_comm r,
      hrs, pow_add, pow_one, pow_mul, hz, ← pow_mul, ← pow_mul (centralTwist n),
      Nat.mul_comm m s, mul_inv_cancel_right]
  have pres (z : Br n) (hz : Preserves c (strandMap n z)) : Preserves c (strandMap n (f z)) := by
    simp only [f, map_mul, map_inv, map_pow, strand_full, one_pow, inv_one, mul_one]
    exact preserves_pow hz r
  obtain ⟨g, hg, he⟩ := colored_primitive hk _ _ (hf _ ha) (hf _ hb) c (pres _ cx) (pres _ cy)
  refine ⟨g, hg, ?_⟩
  have hh := congrArg (· ^ m) he
  change (g * f x * g⁻¹) ^ m = f y ^ m at hh
  rwa [conj_pow, lift _ ha, lift _ hb] at hh

private theorem colored_roots {n k m : ℕ} (hk : 0 < k)
    (x y : Br n) (ha : x ^ k = centralTwist n ^ m) (hb : y ^ k = centralTwist n ^ m)
    (c : Fin n → ℕ) (cx : Preserves c (strandMap n x)) (cy : Preserves c (strandMap n y)) :
    ∃ g : Br n, Preserves c (strandMap n g) ∧ g * x * g⁻¹ = y := by
  let g := Nat.gcd k m
  have hg : 0 < g := Nat.gcd_pos_of_pos_left m hk
  have h₀ : k / g * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k m)
  have h₁ : m / g * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right k m)
  have hx (z : Br n) (he : z ^ k = centralTwist n ^ m) :
      z ^ (k / g) = centralTwist n ^ (m / g) := by
    apply commuting_unique _ _ hg _ ((centralTwist_commutes n _).pow_left _).symm
    rw [← pow_mul, ← pow_mul, h₀, h₁, he]
  have hk' : 0 < k / g := Nat.pos_of_mul_pos_right (by rwa [h₀] : 0 < k / g * g)
  by_cases h : k / g = 1
  · have hh := (hx x ha).trans (hx y hb).symm
    rw [h, pow_one, pow_one] at hh
    exact ⟨1, by rw [map_one]; exact fun _ => rfl, by simp [hh]⟩
  exact colored_coprime (by omega : 1 < k / g) (Nat.coprime_div_gcd_div_gcd hg)
    x y (hx x ha) (hx y hb) c cx cy

private theorem colored_signed {n k : ℕ} (hk : 0 < k) (x y : Br n) (he : x ^ k = y ^ k)
    (hz : ∃ m : ℕ, x ^ k = centralTwist n ^ m ∨ x ^ k = (centralTwist n ^ m)⁻¹)
    (c : Fin n → ℕ) (cx : Preserves c (strandMap n x)) (cy : Preserves c (strandMap n y)) :
    ∃ g : Br n, Preserves c (strandMap n g) ∧ g * x * g⁻¹ = y := by
  obtain ⟨m, hm | hm⟩ := hz
  · exact colored_roots hk x y hm (he.symm.trans hm) c cx cy
  · have pres (a : Br n) (ha : Preserves c (strandMap n a)) : Preserves c (strandMap n a⁻¹) := by
      rw [map_inv]
      intro i
      simpa using (ha ((strandMap n a)⁻¹ i)).symm
    obtain ⟨g, hg, hg'⟩ := colored_roots (m := m) hk x⁻¹ y⁻¹
      (by rw [inv_pow, hm, inv_inv]) (by rw [inv_pow, ← he, hm, inv_inv]) c (pres x cx) (pres y cy)
    exact ⟨g, hg, by simpa [mul_assoc] using congrArg Inv.inv hg'⟩

end ColoredRoots

end

/-- For `k > 0`, two `k`-th roots of the same integer power of the full twist are conjugate by a
braid preserving a given colouring if both roots preserve that colouring. -/
public theorem periodicCase : PeriodicCase := by
  intro m k x y z hk hxy hx c hc₁ hc₂
  have hz : ∃ l : ℕ, x ^ k = centralTwist m ^ l ∨ x ^ k = (centralTwist m ^ l)⁻¹ := by
    cases z with
    | ofNat l => exact ⟨l, Or.inl (hx.trans (zpow_natCast (ftw m) l))⟩
    | negSucc l => exact ⟨l + 1, Or.inr (hx.trans (zpow_negSucc (ftw m) l))⟩
  exact colored_signed hk x y hxy hz c hc₁ hc₂

end MathlibExt.GroupTheory.BraidRoots.Internal.Periodic
