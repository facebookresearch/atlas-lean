/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/Wikipedia/BoundedBurnsideProblem.lean` (google-deepmind/formal-conjectures,
commit 599cfdfc8758de33186b134b3da34563305b7e9c):
Copyright 2025 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/

module

public import MathlibExt.GroupTheory.BoundedBurnside.Next
public import Mathlib.GroupTheory.Finiteness
import MathlibExt.GroupTheory.FreeGroupHyperbolic
import MathlibExt.GroupTheory.FreeGroup.CyclicEnds
public import Mathlib.Geometry.Group.WordMetric
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic

/-!
# An infinite finitely generated group of bounded exponent

For some positive integer `n` there is an infinite quotient of the free group of rank two
in which every `n`-th power is trivial.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BoundedBurnsideProblemWanted

/-! Source record `FC-BoundedBurnsideProblem`, ported from FormalConjectures
`Wikipedia/BoundedBurnsideProblem.lean`. A finitely generated group of
bounded exponent need not be finite (Novikov–Adian). Status: resolved
(false as stated). -/

/-- The bounded Burnside statement: every finitely generated group in which
`g ^ n = 1` for all `g` is finite. False as stated. -/
@[nolint defsWithUnderscore] -- Registered target name (metadata.json, README).
def bounded_burnside_problem : Prop :=
  ∀ (G : Type) [Group G] (_fin_gen : Group.FG G)
    (n : ℕ) (_hn : n > 0) (_bounded : ∀ g : G, g ^ n = 1), Finite G

end MathlibExt.GroupTheory.BoundedBurnsideProblemWanted

namespace MathlibExt.GroupTheory.BoundedBurnsideProblem

open Subgroup

abbrev F := FreeGroup (Fin 2)

open MathlibExt.GroupTheory.BoundedBurnside

-- Finite generation and increasing unions.
theorem index_eq_zero_of_tower {G : Type*} [Group G] [Group.FG G] (P : Subgroup G)
    (N : ℕ → Subgroup G) (hmono : Monotone N) (hle : ∀ i, N i ≤ P)
    (hex : ∀ g ∈ P, ∃ i, g ∈ N i) (hinf : ∀ i, (N i).index = 0) : P.index = 0 := by
  by_contra hP
  have : P.FiniteIndex := ⟨hP⟩
  obtain ⟨S, hS, hSf⟩ := (Subgroup.fg_iff P).1 ((Group.fg_iff_subgroup_fg P).1 inferInstance)
  have hSP : ∀ s ∈ S, s ∈ P := fun s hs => hS ▸ subset_closure hs
  choose! f hf using hex
  obtain ⟨j, hj⟩ := (hSf.image f).bddAbove
  have hPN : P ≤ N j := by
    rw [← hS, closure_le]
    intro s hs
    exact hmono (hj ⟨s, hs, rfl⟩) (hf s (hSP s hs))
  exact hP (le_antisymm (hle _) hPN ▸ hinf j)

theorem exists_seq {α : Type*} (S : α → Prop) (R : α → α → Prop) (a₀ : α) (h₀ : S a₀)
    (h : ∀ a, S a → ∃ b, S b ∧ R a b) :
    ∃ f : ℕ → α, f 0 = a₀ ∧ ∀ i, S (f i) ∧ R (f i) (f (i + 1)) := by
  let g : ℕ → {a // S a} := fun i => Nat.rec ⟨a₀, h₀⟩
    (fun _ p => ⟨Classical.choose (h p.1 p.2), (Classical.choose_spec (h p.1 p.2)).1⟩) i
  exact ⟨fun i => (g i).1, rfl, fun i => ⟨(g i).2, (Classical.choose_spec (h (g i).1 (g i).2)).2⟩⟩

/-! ### The starting stage -/

section Rank

variable {r : ℕ}
local notation "Fᵣ" => FreeGroup (Fin r)
local notation "Pᵣ" =>
  (Group.Generators.mk FreeGroup.of (FreeGroup.closure_range_of (Fin r)))

private theorem le_wordLength_pow_rank {c : Fᵣ} (hc : c ≠ 1) (m : ℕ) :
    m ≤ (Pᵣ).wordLength (c ^ m) := by
  obtain ⟨w, hw, he⟩ := (Pᵣ).exists_isGeodesic (c ^ m)
  have ew : (Pᵣ).wordProd w = FreeGroup.mk w := FreeGroup.lift_of_apply _
  have h : m ≤ FreeGroup.norm (c ^ m) := by exact_mod_cast FreeGroup.le_norm_pow hc m
  rw [← he, ew] at h
  rw [← he, hw.eq]
  exact h.trans FreeGroup.norm_mk_le

section Tree
variable {X : Type*} {d : X → X → ℝ}

theorem tree_segment (h0 : ∀ a b, 0 ≤ d a b) (hs : ∀ a b, d a b = d b a)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (h4 : ∀ a b c e, d a c + d b e ≤ d a b + d c e ∨ d a c + d b e ≤ d b c + d a e)
    {A : ℝ} {x y x' y' v' : X} (hx : d x x' ≤ A) (hy : d y y' ≤ A) (hD : d x' y' = d x y)
    (hv : d x' v' + d v' y' = d x y) (h1 : A ≤ d x' v') (h2 : A ≤ d v' y') :
    d x v' + d v' y = d x y := by
  apply le_antisymm _ (ht x v' y)
  have e1 := hs x' x
  have e2 := hs y' v'
  have e3 := hs y v'
  have e4 := h0 x v'
  have e5 := h0 v' y
  have t1 := ht v' x y
  have t2 := ht x y v'
  have e6 := hs v' x
  rcases h4 x' x y' v' with a | a
  · linarith
  · rcases h4 x y y' v' with b | b <;> linarith

theorem tree_shift (h0 : ∀ a b, 0 ≤ d a b) (hs : ∀ a b, d a b = d b a)
    (ht : ∀ a b c, d a c ≤ d a b + d b c)
    (h4 : ∀ a b c e, d a c + d b e ≤ d a b + d c e ∨ d a c + d b e ≤ d b c + d a e)
    {A : ℝ} {x y x' v w v' w' : X} (hx : d x x' ≤ A)
    (hv : d x v + d v y = d x y) (hw : d x w + d w y = d x y) (hv' : d x' v' = d x v)
    (hw' : d x' w' = d x w) (hvw : d v' w' = d v w) (h1 : A ≤ d x v) (h2 : A ≤ d x w) :
    d x v' - d x v = d x w' - d x w := by
  wlog h : d x v ≤ d x w generalizing v w v' w'
  · exact (this hw hv hw' hv' (by rw [hs, hvw, hs]) h2 h1 (by linarith)).symm
  have h3 : d v w ≤ d x w - d x v := by
    have e1 := hs y w
    rcases h4 x v y w with a | a <;> linarith
  have t1 := ht x v' w'
  have t2 := ht v' x w'
  have e1 := hs v' x
  have e2 := hs x' x
  have e3 := hs w' v'
  have e4 := h0 x v'
  rcases h4 x' x w' v' with a | a <;> linarith [ht x v w]

theorem tree_eq (hs : ∀ a b, d a b = d b a)
    (h4 : ∀ a b c e, d a c + d b e ≤ d a b + d c e ∨ d a c + d b e ≤ d b c + d a e)
    {x y a b : X} (ha : d x a + d a y = d x y) (hb : d x b + d b y = d x y)
    (h : d x a = d x b) : d a b ≤ 0 := by
  have e1 := hs y b
  rcases h4 x a y b with c | c <;> linarith

end Tree

private theorem word_four_point_rank (a b c e : Fᵣ) :
    ((Pᵣ).wordLength (a⁻¹ * c) : ℝ) + (Pᵣ).wordLength (b⁻¹ * e) ≤
        (Pᵣ).wordLength (a⁻¹ * b) + (Pᵣ).wordLength (c⁻¹ * e) ∨
      ((Pᵣ).wordLength (a⁻¹ * c) : ℝ) + (Pᵣ).wordLength (b⁻¹ * e) ≤
        (Pᵣ).wordLength (b⁻¹ * c) + (Pᵣ).wordLength (a⁻¹ * e) := by
  let _ := (Pᵣ).normedGroup
  have h0 := MathlibExt.GroupTheory.HyperbolicGroupWanted.freeGroup_isDeltaHyperbolic_zero (Fin r)
  have hdist : ∀ a b : Fᵣ, ((Pᵣ).wordLength (a⁻¹ * b) : ℝ) = dist a b := fun a b => by
    rw [dist_eq_norm_inv_mul]
    rfl
  have h4 := h0.four_point e a b c
  simp only [Metric.gromovProduct_eq] at h4
  simp only [hdist]
  rw [dist_comm e a, dist_comm e b, dist_comm e c] at h4
  rcases min_choice ((dist a e + dist b e - dist a b) / 2) ((dist b e + dist c e - dist b c) / 2)
    with h | h <;> rw [h] at h4
  · left; linarith
  · right; linarith

theorem exists_prefix {G ι : Type*} [Group G] (P : Group.Generators G ι) (u : G) (j : ℕ)
    (hj : j ≤ P.wordLength u) :
    ∃ a : G, P.wordLength a = j ∧ P.wordLength (a⁻¹ * u) = P.wordLength u - j := by
  obtain ⟨w, hw, rfl⟩ := P.exists_isGeodesic u
  have hab : P.wordProd (w.take j) * P.wordProd (w.drop j) = P.wordProd w := by
    rw [← P.wordProd_append, List.take_append_drop]
  have ha : P.wordLength (P.wordProd (w.take j)) ≤ j :=
    (P.wordLength_wordProd_le _).trans (by simp)
  have hb : P.wordLength (P.wordProd (w.drop j)) ≤ w.length - j := by
    simpa using P.wordLength_wordProd_le (w.drop j)
  have hsum := P.wordLength_mul_le (P.wordProd (w.take j)) (P.wordProd (w.drop j))
  rw [hab, hw.eq] at hsum
  rw [hw.eq] at hj ⊢
  refine ⟨P.wordProd (w.take j), by omega, ?_⟩
  rw [show (P.wordProd (w.take j))⁻¹ * P.wordProd w = P.wordProd (w.drop j) by
    rw [inv_mul_eq_iff_eq_mul, hab]]
  omega

-- Commutation from overlap in the free group.
private theorem commute_of_overlap_rank {A : ℝ} (g h x y : Fᵣ)
    (hgx : ((Pᵣ).wordLength (x⁻¹ * g * x) : ℝ) ≤ A) (hgy : ((Pᵣ).wordLength (y⁻¹ * g * y) : ℝ) ≤ A)
    (hhx : ((Pᵣ).wordLength (x⁻¹ * h * x) : ℝ) ≤ A) (hhy : ((Pᵣ).wordLength (y⁻¹ * h * y) : ℝ) ≤ A)
    (hxy : 4 * A + 2 ≤ (Pᵣ).wordLength (x⁻¹ * y)) : Commute g h := by
  have hA : 0 ≤ A := le_trans (Nat.cast_nonneg _) hgx
  obtain ⟨d, hd⟩ : ∃ d : Fᵣ → Fᵣ → ℝ, ∀ a b, d a b = (Pᵣ).wordLength (a⁻¹ * b) :=
    ⟨_, fun _ _ => rfl⟩
  have h0 : ∀ a b, 0 ≤ d a b := fun a b => by rw [hd]; positivity
  have hs : ∀ a b, d a b = d b a := fun a b => by
    rw [hd, hd, ← (Pᵣ).wordLength_inv, mul_inv_rev, inv_inv]
  have ht : ∀ a b c, d a c ≤ d a b + d b c := fun a b c => by
    rw [hd, hd, hd, show a⁻¹ * c = a⁻¹ * b * (b⁻¹ * c) by group]
    exact_mod_cast (Pᵣ).wordLength_mul_le _ _
  have h4 : ∀ a b c e, d a c + d b e ≤ d a b + d c e ∨ d a c + d b e ≤ d b c + d a e :=
    fun a b c e => by simp only [hd]; exact word_four_point_rank a b c e
  have hi : ∀ g a b, d (g * a) (g * b) = d a b := fun g a b => by
    rw [hd, hd]; congr 2; group
  have hmove : ∀ g a, ((Pᵣ).wordLength (a⁻¹ * g * a) : ℝ) = d a (g * a) := fun g a => by
    rw [hd, mul_assoc]
  rw [hmove] at hgx hgy hhx hhy
  rw [← hd] at hxy
  -- a vertex `v` of the segment from `x` to `y`, far from both ends
  obtain ⟨v, hv, hv1, hv2⟩ : ∃ v, d x v + d v y = d x y ∧ 2 * A ≤ d x v ∧ 2 * A ≤ d v y := by
    set u := x⁻¹ * y with hu
    set j := ⌈2 * A⌉₊ with hj
    have hj1 : 2 * A ≤ j := Nat.le_ceil _
    have hj2 : (j : ℝ) < 2 * A + 1 := Nat.ceil_lt_add_one (by linarith)
    have hju : (j : ℝ) ≤ (Pᵣ).wordLength u := by rw [hu, ← hd x y]; linarith
    obtain ⟨a, ha, hb⟩ := exists_prefix Pᵣ u j (by exact_mod_cast hju)
    have h1 : d x (x * a) = j := by rw [hd, inv_mul_cancel_left, ha]
    have h2 : d (x * a) y = d x y - j := by
      rw [hd, hd, mul_inv_rev, mul_assoc, ← hu, hb, Nat.cast_sub (by exact_mod_cast hju)]
    exact ⟨x * a, by linarith, by linarith, by linarith⟩
  -- both `g` and `h` shift the points in the middle of the segment
  have key : ∀ k w, d x (k * x) ≤ A → d y (k * y) ≤ A → d x w + d w y = d x y → A ≤ d x w →
      A ≤ d w y → d x (k * w) + d (k * w) y = d x y := fun k w kx ky hw h1 h2 =>
    tree_segment h0 hs ht h4 kx ky (hi k x y) (by rw [hi, hi, hw]) (by rwa [hi]) (by rwa [hi])
  have hfar : ∀ k, d x (k * x) ≤ A → d y (k * y) ≤ A → A ≤ d x (k * v) ∧ A ≤ d (k * v) y := by
    intro k kx ky
    have t1 := ht (k * x) x (k * v)
    have t2 := ht (k * v) y (k * y)
    rw [hi, hs (k * x) x] at t1
    rw [hi] at t2
    constructor <;> linarith
  have hgv := key g v hgx hgy hv (by linarith) (by linarith)
  have hhv := key h v hhx hhy hv (by linarith) (by linarith)
  have hgv' := hfar g hgx hgy
  have hhv' := hfar h hhx hhy
  have hhgv := key h _ hhx hhy hgv hgv'.1 hgv'.2
  have hghv := key g _ hgx hgy hhv hhv'.1 hhv'.2
  have s1 := tree_shift (v' := h * v) (w' := h * (g * v)) h0 hs ht h4 hhx hv hgv (hi _ _ _)
    (hi _ _ _) (hi _ _ _) (by linarith) hgv'.1
  have s2 := tree_shift (v' := g * v) (w' := g * (h * v)) h0 hs ht h4 hgx hv hhv (hi _ _ _)
    (hi _ _ _) (hi _ _ _) (by linarith) hhv'.1
  have h5 := tree_eq hs h4 hhgv hghv (by linarith)
  rw [hd] at h5
  have h6 : (Pᵣ).wordLength ((h * (g * v))⁻¹ * (g * (h * v))) = 0 := by
    have : ((Pᵣ).wordLength ((h * (g * v))⁻¹ * (g * (h * v))) : ℝ) = 0 :=
      le_antisymm h5 (Nat.cast_nonneg _)
    exact_mod_cast this
  rw [Group.Generators.wordLength_eq_zero_iff, inv_mul_eq_one, ← mul_assoc, ← mul_assoc] at h6
  exact (mul_right_cancel h6).symm

/-- The word distance on the free group of rank `r` for the free basis. -/
noncomputable def wordDist (x y : Fᵣ) : ℝ := (Pᵣ).wordLength (x⁻¹ * y)

/-- For a finite rank `r` with at least two letters, the free-basis word metric satisfies
`Stage n L Δ τ` whenever the parameters satisfy `Const n L Δ τ` and `τ ≤ 1`. -/
theorem stage_zero_rank [Nontrivial (Fin r)] {n : ℕ} {L Δ τ : ℝ} (hC : Const n L Δ τ)
    (hτ : τ ≤ 1) : Stage n L Δ τ (wordDist (r := r)) where
  lhyp := by
    refine ⟨⟨fun x => by simp [wordDist], fun x y => ?_, fun x y z => ?_, fun x y z w => ?_⟩,
      fun g x y => ?_⟩
    · rw [wordDist, wordDist, ← (Pᵣ).wordLength_inv, mul_inv_rev, inv_inv]
    · unfold wordDist
      rw [show x⁻¹ * z = x⁻¹ * y * (y⁻¹ * z) by group]
      exact_mod_cast (Pᵣ).wordLength_mul_le _ _
    · unfold wordDist
      rcases word_four_point_rank x y z w with h | h
      · left; linarith
      · right; linarith
    · rw [wordDist, wordDist, show (g * x)⁻¹ * (g * y) = x⁻¹ * y by group]
  geo x y t ht ht' := by
    have hj : ⌊t⌋₊ ≤ (Pᵣ).wordLength (x⁻¹ * y) := Nat.floor_le_of_le ht'
    obtain ⟨a, ha, hb⟩ := exists_prefix Pᵣ _ _ hj
    refine ⟨x * a, ?_, ?_⟩
    · rw [wordDist, inv_mul_cancel_left, ha, abs_le]
      constructor <;> linarith [Nat.floor_le ht, Nat.lt_floor_add_one t]
    · unfold wordDist
      rw [inv_mul_cancel_left, ha, mul_inv_rev, mul_assoc, hb, Nat.cast_sub hj]
      linarith
  unbounded R := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin r))
    refine ⟨FreeGroup.of i ^ (⌈R⌉₊ + 1), ?_⟩
    rw [wordDist, inv_one, one_mul]
    have h := Nat.cast_le (α := ℝ) |>.mpr (le_wordLength_pow_rank
      (FreeGroup.of_ne_one i) (⌈R⌉₊ + 1))
    push_cast at h
    linarith [Nat.le_ceil R]
  nonab := by
    have hgen : ∀ i : Fin r, wordDist 1 (FreeGroup.of i) ≤ 1 := by
      intro i
      rw [wordDist, inv_one, one_mul]
      have h : (Pᵣ).wordLength (FreeGroup.of i) ≤ 1 :=
        ((Pᵣ).wordLength_le_iff _).2 ⟨[(i, true)], le_rfl, by simp [Group.Generators.wordProd]⟩
      exact_mod_cast h
    obtain ⟨i, j, hij⟩ := exists_pair_ne (Fin r)
    exact ⟨FreeGroup.of i, FreeGroup.of j, hgen _, hgen _, fun h =>
      hij (FreeGroup.eq_of_commute_of_of h)⟩
  lox h := by
    by_cases h1 : h = 1
    · left; simp [h1]
    · right
      intro q m
      have hc : q⁻¹ * h * q ≠ 1 := by
        intro h2
        apply h1
        have := congrArg (fun z => q * z * q⁻¹) h2
        simpa [mul_assoc] using this
      have h3 : q⁻¹ * h ^ m * q = (q⁻¹ * h * q) ^ m := by
        simpa using (conj_pow (a := q⁻¹) (b := h) (i := m)).symm
      rw [wordDist, ← mul_assoc, h3]
      have h4 : (m : ℝ) ≤ (Pᵣ).wordLength ((q⁻¹ * h * q) ^ m) := by
        exact_mod_cast le_wordLength_pow_rank hc m
      exact (mul_le_of_le_one_left (Nat.cast_nonneg m) hτ).trans h4
  overlap g h x y hgx hgy hhx hhy hxy := by
    unfold wordDist at *
    simp only [← mul_assoc] at hgx hgy hhx hhy
    exact commute_of_overlap_rank g h x y hgx hgy hhx hhy
      (by linarith [hC.Δ_ge, hC.L_ge])
  torsion u _ _ hu _ _ _ := by
    have hn := hC.odd.pos
    exact HasUniqueRoots.pow_left_injective hn.ne' (by simpa using hu)

end Rank

local notation "P₂" =>
  (Group.Generators.mk FreeGroup.of (FreeGroup.closure_range_of (Fin 2)))

theorem le_wordLength_pow {c : F} (hc : c ≠ 1) (m : ℕ) : m ≤ (P₂).wordLength (c ^ m) :=
  le_wordLength_pow_rank hc m

/-- Corollary of `MathlibExt.GroupTheory.HyperbolicGroupWanted.freeGroup_isDeltaHyperbolic_zero`:
the four-point inequality for the free-basis word metric on the free group of rank two. -/
theorem word_four_point (a b c e : F) :
    ((P₂).wordLength (a⁻¹ * c) : ℝ) + (P₂).wordLength (b⁻¹ * e) ≤
        (P₂).wordLength (a⁻¹ * b) + (P₂).wordLength (c⁻¹ * e) ∨
      ((P₂).wordLength (a⁻¹ * c) : ℝ) + (P₂).wordLength (b⁻¹ * e) ≤
        (P₂).wordLength (b⁻¹ * c) + (P₂).wordLength (a⁻¹ * e) :=
  word_four_point_rank a b c e

theorem freeGroup_commute_of_overlap {A : ℝ} (g h x y : F)
    (hgx : ((P₂).wordLength (x⁻¹ * g * x) : ℝ) ≤ A) (hgy : ((P₂).wordLength (y⁻¹ * g * y) : ℝ) ≤ A)
    (hhx : ((P₂).wordLength (x⁻¹ * h * x) : ℝ) ≤ A) (hhy : ((P₂).wordLength (y⁻¹ * h * y) : ℝ) ≤ A)
    (hxy : 4 * A + 2 ≤ (P₂).wordLength (x⁻¹ * y)) : Commute g h :=
  commute_of_overlap_rank g h x y hgx hgy hhx hhy hxy

noncomputable def wd (x y : F) : ℝ := (P₂).wordLength (x⁻¹ * y)

theorem stage_zero {n : ℕ} {L Δ τ : ℝ} (hC : Const n L Δ τ) (hτ : τ ≤ 1) :
    Stage n L Δ τ wd := stage_zero_rank hC hτ

-- Quotient data specified by their kernel and pullback length.
def Realized (n : ℕ) (L Δ τ : ℝ) (ℓ : F → ℝ) (N : Subgroup F) : Prop :=
  ∃ (G : Type) (_ : Group G) (d : G → G → ℝ) (f : F →* G),
    Stage n L Δ τ d ∧ Function.Surjective f ∧ (∀ g, ℓ g = d 1 (f g)) ∧ N = f.ker

variable {n : ℕ} {L Δ τ ρ : ℝ} {ℓ : F → ℝ} {N : Subgroup F}

theorem Realized.normal (h : Realized n L Δ τ ℓ N) : N.Normal := by
  obtain ⟨G, _, d, f, _, _, _, rfl⟩ := h
  infer_instance

theorem Realized.index_eq_zero (h : Realized n L Δ τ ℓ N) : N.index = 0 := by
  obtain ⟨G, _, d, f, hS, hf, _, rfl⟩ := h
  rw [Subgroup.index_eq_zero_iff_infinite]
  rw [← not_finite_iff_infinite]
  intro hfin
  have : Finite G := Finite.of_surjective _
    (QuotientGroup.quotientKerEquivOfSurjective f hf).surjective
  obtain ⟨R, hR⟩ := (Set.finite_range (d 1)).bddAbove
  obtain ⟨g, hg⟩ := hS.unbounded R
  exact hg.not_ge (hR ⟨g, rfl⟩)

theorem Realized.step (h : Realized n L Δ τ ℓ N) (hC : Scale n L Δ τ ρ) :
    ∃ (ℓ' : F → ℝ) (N' : Subgroup F), Realized n L Δ τ ℓ' N' ∧ N ≤ N' ∧
      (∀ g, ℓ g ≤ L → g ^ n ∈ N') ∧ ∀ g, ℓ' g ≤ ℓ g / 2 := by
  obtain ⟨G, _, d, f, hS, hf, he, rfl⟩ := h
  let : (rel d n L).Normal := rel_normal hS.lhyp
  obtain ⟨δ, hδ, hle⟩ := hS.next_stage hC
  let q := QuotientGroup.mk' (rel d n L)
  have hq : Function.Surjective q := QuotientGroup.mk_surjective
  refine ⟨fun g => δ 1 (q (f g)), (q.comp f).ker,
    ⟨_, _, δ, q.comp f, hδ, hq.comp hf, fun g => rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro g hg
    change q (f g) = 1
    rw [show f g = 1 from hg, map_one]
  · intro g hg
    change q (f (g ^ n)) = 1
    rw [map_pow]
    exact (QuotientGroup.eq_one_iff _).2 (subset_closure
      ⟨f g, ⟨1, by rw [mul_one, ← he]; exact hg⟩, rfl⟩)
  · intro g
    rw [he, ← map_one q]
    exact hle 1 (f g)

theorem exists_scale : ∃ (n : ℕ) (L Δ τ ρ : ℝ), Scale n L Δ τ ρ ∧ τ ≤ 1 := by
  refine ⟨10 ^ 70 + 1, 10 ^ 6, 10 ^ 16, 1 / 10 ^ 20, 10 ^ 21,
    ⟨⟨⟨?_, ?_, ?_, ?_, ⟨256, ?_, ?_⟩⟩, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact ⟨5 * 10 ^ 69, by norm_num⟩
  all_goals norm_num

theorem exists_quotient : ∃ (n : ℕ) (U : Subgroup F), 0 < n ∧ U.Normal ∧ U.index = 0 ∧
    ∀ g : F, g ^ n ∈ U := by
  obtain ⟨n, L, Δ, τ, ρ, hC, hτ⟩ := exists_scale
  have hL : 0 < L := by linarith [hC.L_ge]
  have init : Realized n L Δ τ (wd 1) ⊥ :=
    ⟨F, _, wd, MonoidHom.id F, stage_zero hC.toConst hτ, Function.surjective_id, fun _ => rfl,
      by simp⟩
  obtain ⟨f, hf0, hf⟩ := exists_seq
    (fun p : (F → ℝ) × Subgroup F => Realized n L Δ τ p.1 p.2)
    (fun p q => p.2 ≤ q.2 ∧ (∀ g, p.1 g ≤ L → g ^ n ∈ q.2) ∧ ∀ g, q.1 g ≤ p.1 g / 2)
    (wd 1, ⊥) init (by
      rintro ⟨ℓ, N⟩ h
      obtain ⟨ℓ', N', h', hr⟩ := h.step hC
      exact ⟨(ℓ', N'), h', hr⟩)
  have : Group.FG F := Group.fg_iff.2
    ⟨Set.range FreeGroup.of, FreeGroup.closure_range_of _, Set.finite_range _⟩
  have hmono : Monotone fun i => (f i).2 := monotone_nat_of_le_succ fun i => (hf i).2.1
  -- the lengths decay geometrically
  have hdecay : ∀ (g : F) (i : ℕ), (f i).1 g ≤ wd 1 g / 2 ^ i := by
    intro g i
    induction i with
    | zero => rw [hf0]; simp
    | succ i ih =>
      calc (f (i + 1)).1 g ≤ (f i).1 g / 2 := (hf i).2.2.2 g
        _ ≤ wd 1 g / 2 ^ i / 2 := by linarith
        _ = wd 1 g / 2 ^ (i + 1) := by rw [pow_succ]; ring
  -- every `n`-th power lies in some stage's kernel
  have hpow : ∀ g : F, ∃ i, g ^ n ∈ (f i).2 := by
    intro g
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (wd 1 g / L) (show (1 : ℝ) < 2 by norm_num)
    refine ⟨i + 1, (hf i).2.2.1 g ((hdecay g i).trans ?_)⟩
    rw [div_lt_iff₀ hL] at hi
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ i)]
    linarith
  -- the union of the kernels is a normal subgroup containing every `n`-th power
  have hdir : Directed (· ≤ ·) fun i => (f i).2 := hmono.directed_le
  let U : Subgroup F := ⨆ i, (f i).2
  have hU : U.Normal := ⟨fun g hg c => by
    obtain ⟨i, hi⟩ := (mem_iSup_of_directed hdir).1 hg
    exact (mem_iSup_of_directed hdir).2 ⟨i, (hf i).1.normal.conj_mem g hi c⟩⟩
  refine ⟨n, U, hC.odd.pos, hU, index_eq_zero_of_tower U (fun i => (f i).2) hmono
    (fun i => le_iSup (fun j => (f j).2) i) (fun g hg => (mem_iSup_of_directed hdir).1 hg)
    (fun i => (hf i).1.index_eq_zero), fun g => (mem_iSup_of_directed hdir).2 (hpow g)⟩

end MathlibExt.GroupTheory.BoundedBurnsideProblem

namespace MathlibExt.GroupTheory.BoundedBurnsideProblemWanted

open MathlibExt.GroupTheory.BoundedBurnsideProblem in
/--
**Negative answer to the bounded Burnside problem for some exponents.** Novikov and Adian showed
that for odd n>=665 (Novikov-Adian, Adian) the free Burnside group B(2,n)
is finitely generated, satisfies g^n=1, and is infinite, so the universal finiteness statement
is false. The proof below gives such a group for some odd n>0, through `exists_quotient`.
Source: Burnside problem, Wikipedia, https://en.wikipedia.org/wiki/Burnside_problem; S. I.
Adian, The Burnside Problem and Identities in Groups (1979),
https://doi.org/10.1007/978-3-642-66932-3.
-/
public theorem bounded_burnside_problem_refuted : ¬ bounded_burnside_problem := by
  intro h
  obtain ⟨n, U, hn, hU, hidx, hpow⟩ := exists_quotient
  have : Group.FG F := Group.fg_iff.2
    ⟨Set.range FreeGroup.of, FreeGroup.closure_range_of _, Set.finite_range _⟩
  have hfin := h (F ⧸ U) inferInstance n hn (fun g => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hpow w)
  exact (Subgroup.index_eq_zero_iff_infinite.1 hidx).not_finite hfin

end MathlibExt.GroupTheory.BoundedBurnsideProblemWanted
