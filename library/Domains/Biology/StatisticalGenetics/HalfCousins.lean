/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.Kinship
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Half cousins with an inbred founder

The founder coefficients here are boundary data for Malécot's recursion, not the result of
breeding within the finite pedigree. Each edge of an otherwise unrelated pair of descent
lines halves the common founder's self-kinship. The resulting ranges meet at consecutive
powers of one half.

## References

* [M. D. Vigeland, *Relatedness coefficients in pedigrees with inbred founders*
  (Definition 1, Eq. (7), Theorem 2 and Proposition 5)
  (not read; unverified)][vigeland2020relatedness].
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Biology.StatisticalGenetics.Kinship

/-- Kinship for separation `m` and founder inbreeding `f`. `none` means infinite separation
(unrelated individuals), while `some 0` denotes comparison with oneself. -/
def halfCousinKinship (m : Option ℕ) (f : ℝ) : ℝ :=
  match m with
  | none => 0
  | some k => (1 + f) / 2 ^ (k + 1)

/-- For every admissible founder coefficient, kinship vanishes exactly at infinite
separation. In particular, the choice of coefficient there is arbitrary. -/
theorem halfCousinKinship_eq_zero_iff (m : Option ℕ) (f : unitInterval) :
    halfCousinKinship m f = 0 ↔ m = none := by
  cases m with
  | none => simp [halfCousinKinship]
  | some m =>
    have hp : 0 < 1 + (f : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one f.2.1
    simp [halfCousinKinship, hp.ne']

/-- A fully inbred founder has self-kinship one. -/
theorem halfCousinKinship_zero_one : halfCousinKinship (some 0) 1 = 1 := by
  norm_num [halfCousinKinship]

/-- Every positive coefficient up to one has a representation at the separation obtained
by rounding `log₂ (1 / φ)` down. This choice always gives strictly positive inbreeding.

Source: [M. D. Vigeland, *Relatedness coefficients in pedigrees with inbred founders*
(Theorem 2) (not read; unverified)][vigeland2020relatedness]. -/
theorem halfCousinKinship_floor {φ : ℝ} (hφ : φ ∈ Set.Ioc (0 : ℝ) 1) :
    let m := ⌊Real.logb 2 (1 / φ)⌋₊
    let f := 2 ^ (m + 1) * φ - 1
    f ∈ Set.Ioc (0 : ℝ) 1 ∧ halfCousinKinship (some m) f = φ := by
  intro m f
  have hp := hφ.1
  have h₂ : (1 : ℝ) < 2 := by norm_num
  have hlog := Real.logb_nonneg h₂ ((le_div_iff₀ hp).2 (by simpa using hφ.2))
  have hlo : (2 : ℝ) ^ m ≤ 1 / φ := by
    rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le h₂ (by positivity)]
    exact Nat.floor_le hlog
  have hhi : 1 / φ < (2 : ℝ) ^ (m + 1) := by
    rw [← Real.rpow_natCast, ← Real.logb_lt_iff_lt_rpow h₂ (by positivity), Nat.cast_add_one]
    exact Nat.lt_floor_add_one _
  refine ⟨⟨sub_pos.mpr ((div_lt_iff₀ hp).mp hhi), ?_⟩, ?_⟩
  · dsimp [f]
    rw [pow_succ]
    linarith [(le_div_iff₀ hp).mp hlo]
  · rw [halfCousinKinship, div_eq_iff (by positivity)]
    dsimp [f]
    ring

/-- For a finite separation, the founder coefficient is determined by kinship. -/
theorem halfCousinKinship_injective (m : ℕ) : Function.Injective (halfCousinKinship (some m)) := by
  intro f g h
  simp only [halfCousinKinship, div_left_inj₀ (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0),
    add_right_inj] at h
  exact h

/-- Two distinct finite separations in increasing order give the same coefficient exactly
at a shared dyadic endpoint: the shorter one uses `0` and the next one uses `1`. -/
theorem halfCousinKinship_eq_iff_of_lt {m n : ℕ} (hmn : m < n) {f g : ℝ}
    (hf : f ∈ unitInterval) (hg : g ∈ unitInterval) :
    halfCousinKinship (some m) f = halfCousinKinship (some n) g ↔
      n = m + 1 ∧ f = 0 ∧ g = 1 := by
  simp only [halfCousinKinship, div_eq_div_iff (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0)
    (by positivity : (2 : ℝ) ^ (n + 1) ≠ 0)]
  constructor
  · intro h
    have hle : (2 : ℝ) ^ (n + 1) ≤ 2 ^ (m + 1 + 1) := by
      rw [pow_succ _ (m + 1)]
      nlinarith [mul_nonneg hf.1 (by positivity : 0 ≤ (2 : ℝ) ^ (n + 1)),
        mul_nonneg (sub_nonneg.mpr hg.2) (by positivity : 0 ≤ (2 : ℝ) ^ (m + 1))]
    have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hle
    have hn : n = m + 1 := by omega
    subst n
    rw [pow_succ _ (m + 1), ← mul_assoc, mul_right_comm] at h
    have he := mul_right_cancel₀ (by positivity : (2 : ℝ) ^ (m + 1) ≠ 0) h
    exact ⟨rfl, by linarith [hf.1, hg.2], by linarith [hf.1, hg.2]⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rw [pow_succ _ (m + 1)]
    ring

/-- Both representations of `2^(-(m+1))`, including the endpoint between self-kinship
and parent-child kinship. -/
theorem halfCousinKinship_dyadic (m : ℕ) :
    halfCousinKinship (some m) 0 = 1 / 2 ^ (m + 1) ∧
    halfCousinKinship (some (m + 1)) 1 = 1 / 2 ^ (m + 1) := by
  rw [← (halfCousinKinship_eq_iff_of_lt m.lt_succ_self unitInterval.zero_mem
    unitInterval.one_mem).mpr ⟨rfl, rfl, rfl⟩]
  simp [halfCousinKinship]

/-- At each finite separation the stationary coefficient lies in `(0,1]`, and it is the
only real fixed point of the kinship map.

Source: [M. D. Vigeland, *Relatedness coefficients in pedigrees with inbred founders*
(Proposition 5) (not read; unverified)][vigeland2020relatedness]. -/
theorem halfCousinKinship_fixedPoint (m : ℕ) :
    1 / ((2 : ℝ) ^ (m + 1) - 1) ∈ Set.Ioc (0 : ℝ) 1 ∧
      ∀ f : ℝ, halfCousinKinship (some m) f = f ↔ f = 1 / (2 ^ (m + 1) - 1) := by
  have h : (2 : ℝ) ≤ 2 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
  have hp : 0 < (2 : ℝ) ^ (m + 1) - 1 := by linarith
  refine ⟨⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩, fun f => ?_⟩
  rw [halfCousinKinship, div_eq_iff (by positivity), eq_div_iff hp.ne']
  constructor <;> intro he <;> linarith

/-- At separation two the stationary coefficient is one seventh. -/
theorem halfCousinKinship_two_fixed : halfCousinKinship (some 2) (1 / 7) = 1 / 7 := by
  norm_num [halfCousinKinship]

namespace Pedigree

variable {n : ℕ} (P : Pedigree n) (F : Fin n → unitInterval)

/-- Malécot's recursion with mutually unrelated founders whose inbreeding coefficients are
assigned by `F`. Only the values at founders are used. -/
def kinshipWithFounders (i j : Fin n) : ℝ :=
  match h : P.parents (max i j) with
  | none => if i = j then (1 + (F i : ℝ)) / 2 else 0
  | some g =>
    if i = j then (1 + kinshipWithFounders (g 0) (g 1)) / 2
    else (kinshipWithFounders (min i j) (g 0) + kinshipWithFounders (min i j) (g 1)) / 2
termination_by i.val + j.val
decreasing_by
  all_goals
    have h0 := P.parents_lt _ _ h 0
    have h1 := P.parents_lt _ _ h 1
    simp only [Fin.lt_def, Fin.val_max, Fin.val_min] at *
    omega

/-- Inbreeding is assigned at a founder and inherited as parental kinship elsewhere. -/
def inbreedingWithFounders (i : Fin n) : ℝ :=
  match P.parents i with
  | none => F i
  | some g => P.kinshipWithFounders F (g 0) (g 1)

/-- Self-kinship is half of one plus inbreeding, also at an inbred founder. -/
theorem kinshipWithFounders_self (i : Fin n) :
    P.kinshipWithFounders F i i = (1 + P.inbreedingWithFounders F i) / 2 := by
  rw [kinshipWithFounders, max_self, inbreedingWithFounders]
  split <;> simp_all

/-- Assigning founder coefficients preserves symmetry of kinship. -/
theorem kinshipWithFounders_comm (i j : Fin n) :
    P.kinshipWithFounders F i j = P.kinshipWithFounders F j i := by
  by_cases h : i = j
  · rw [h]
  conv_lhs => rw [kinshipWithFounders]
  conv_rhs => rw [kinshipWithFounders, max_comm j, min_comm j]
  simp only [h, Ne.symm h, ite_false]

private theorem kinshipWithFounders_step {i j : Fin n} (hij : i < j) :
    P.kinshipWithFounders F i j = match P.parents j with
      | none => 0
      | some g => (P.kinshipWithFounders F i (g 0) + P.kinshipWithFounders F i (g 1)) / 2 := by
  rw [kinshipWithFounders, max_eq_right hij.le, min_eq_left hij.le]
  split <;> simp_all [hij.ne]

/-- Assigning founder coefficients between zero and `c ≥ 0` multiplies tabular kinship
by a factor between one and `1 + c`. In particular it cannot relate unrelated individuals. -/
theorem kinshipWithFounders_bounds {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ i, P.parents i = none → (F i : ℝ) ≤ c)
    (i j : Fin n) : P.kinship i j ≤ P.kinshipWithFounders F i j ∧
      P.kinshipWithFounders F i j ≤ (1 + c) * P.kinship i j := by
  induction hs : i.val + j.val using Nat.strong_induction_on generalizing i j with
  | _ s ih =>
  wlog hij : i ≤ j generalizing i j with H
  · rw [P.kinship_comm, P.kinshipWithFounders_comm]
    exact H j i (by omega) (le_of_not_ge hij)
  rcases hij.lt_or_eq with hij | rfl
  · rw [P.kinshipWithFounders_step F hij]
    cases hp : P.parents j with
    | none => simp [P.kinship_of_lt_of_parents_eq_none hij hp]
    | some g =>
      have hlt (k) : (g k).val < j.val := P.parents_lt j g hp k
      have h0 := ih _ (by have := hlt 0; omega) i (g 0) rfl
      have h1 := ih _ (by have := hlt 1; omega) i (g 1) rfl
      rw [P.kinship_of_lt_of_parents_eq_some hij hp]
      dsimp only
      constructor
      · exact div_le_div_of_nonneg_right (add_le_add h0.1 h1.1) (by norm_num)
      · rw [← mul_div_assoc, mul_add]
        exact div_le_div_of_nonneg_right (add_le_add h0.2 h1.2) (by norm_num)
  · rw [P.kinshipWithFounders_self, inbreedingWithFounders]
    cases hp : P.parents i with
    | none =>
      rw [P.kinship_self_of_parents_eq_none hp]
      dsimp only
      constructor <;> linarith [(F i).2.1, hF i hp]
    | some g =>
      have hlt (k) : (g k).val < i.val := P.parents_lt i g hp k
      have h := ih _ (by have := hlt 0; have := hlt 1; omega) (g 0) (g 1) rfl
      rw [P.kinship_self_of_parents_eq_some hp]
      dsimp only
      constructor <;> linarith

/-- With outbred founders the recursion agrees with ordinary pedigree kinship. -/
theorem kinshipWithFounders_zero (i j : Fin n) :
    P.kinshipWithFounders (fun _ => 0) i j = P.kinship i j := by
  have h := P.kinshipWithFounders_bounds (fun _ => 0) (le_refl 0) (by simp) i j
  exact le_antisymm (by simpa using h.2) h.1

private theorem kinshipWithFounders_unrelated {i j : Fin n} (h : P.kinship i j = 0) :
    P.kinshipWithFounders F i j = 0 := by
  have hb := P.kinshipWithFounders_bounds F zero_le_one (fun a _ => (F a).2.2) i j
  rw [h, mul_zero] at hb
  exact le_antisymm hb.2 hb.1

/-- Half cousins with top inbreeding `f`, indexed by the two members and their separation.
A finite path starts with the top member alone. Peel off the later endpoint: one parent
continues the path and the other is unrelated to both that parent and the opposite endpoint.
This rules out both additional paths and inbreeding below the top. Either end can be peeled
by symmetry. Unrelatedness is tested in the original outbred-founder pedigree; `none` denotes
infinite separation and places no constraint on `f`.

Source: [M. D. Vigeland, *Relatedness coefficients in pedigrees with inbred founders*
(Definition 1) (not read; unverified)][vigeland2020relatedness]. -/
inductive HalfCousins (f : unitInterval) : Fin n → Fin n → Option ℕ → Prop where
  | top {a} (ha : P.inbreedingWithFounders F a = f) : HalfCousins f a a (some 0)
  | swap {a b m} (h : HalfCousins f a b m) : HalfCousins f b a m
  | child {a b g m} (hab : a < b) (hb : P.parents b = some g) (k : Fin 2)
      (h : HalfCousins f a (g k) (some m)) (hout : P.kinship a (g (1 - k)) = 0)
      (hfree : P.kinship (g 0) (g 1) = 0) : HalfCousins f a b (some (m + 1))
  | unrelated {a b} (h : P.kinship a b = 0) : HalfCousins f a b none

variable {P F} {a b : Fin n} {f : unitInterval} {m : Option ℕ}

/-- A single path of `k` edges gives kinship `(1 + f) / 2^(k+1)`; unrelated members
have coefficient zero for every `f`.

Source: [M. D. Vigeland, *Relatedness coefficients in pedigrees with inbred founders*
(Eq. (7)) (not read; unverified)][vigeland2020relatedness]. -/
theorem HalfCousins.kinship (h : P.HalfCousins F f a b m) :
    P.kinshipWithFounders F a b = halfCousinKinship m f := by
  induction h with
  | top ha => simp [kinshipWithFounders_self, ha, halfCousinKinship]
  | swap _ ih => rw [kinshipWithFounders_comm, ih]
  | unrelated h => exact P.kinshipWithFounders_unrelated F h
  | @child a b g m hab hb k _ hout _ ih =>
    have hz := P.kinshipWithFounders_unrelated F hout
    rw [P.kinshipWithFounders_step F hab, hb]
    fin_cases k <;> norm_num [halfCousinKinship] at hz ih ⊢ <;>
      rw [hz, ih, pow_succ _ (m + 1)] <;> ring

/-- If the top has the stationary coefficient at separation `k`, the child of the pair
inherits exactly that inbreeding coefficient. -/
theorem HalfCousins.stationary_child {k : ℕ} {i : Fin n} {g : Fin 2 → Fin n}
    (h : P.HalfCousins F f (g 0) (g 1) (some k)) (hp : P.parents i = some g)
    (hf : (f : ℝ) = 1 / (2 ^ (k + 1) - 1)) : P.inbreedingWithFounders F i = f := by
  rw [inbreedingWithFounders, hp]
  exact h.kinship.trans (((halfCousinKinship_fixedPoint k).2 f).mpr hf)

-- Even indices form a line of descent from 0. Each odd index supplies a fresh founder.
private def descentLine (r : ℕ) : Pedigree (2 * r + 1) where
  parents i := if h : 2 ≤ i.val ∧ i.val % 2 = 0 then
      some (fun k => ⟨i.val - 2 + k.val, by omega⟩)
    else none
  parents_lt := by
    intro i g hp k
    split at hp
    · cases hp
      simp only [Fin.lt_def]
      omega
    · contradiction

private theorem descentLine_path (r : ℕ) (f : unitInterval) (k : ℕ) (j : Fin (2 * r + 1))
    (hj : j.val = 2 * k) :
    (descentLine r).HalfCousins (fun i => if i = 0 then f else 0) f 0 j (some k) := by
  induction k generalizing j with
  | zero =>
    have h : j = 0 := Fin.ext (by simpa using hj)
    subst j
    exact .top (by simp [inbreedingWithFounders, descentLine])
  | succ k ih =>
    let g : Fin 2 → Fin (2 * r + 1) := fun l => ⟨2 * k + l.val, by omega⟩
    have hp : (descentLine r).parents j = some g := by
      have h : 2 ≤ j.val ∧ j.val % 2 = 0 := by omega
      simp only [descentLine, dite_eq_left h]
      congr 1
      funext l
      apply Fin.ext
      simp only [g]
      omega
    have hodd : (descentLine r).parents (g 1) = none := by
      simp only [descentLine, g, Fin.val_one]
      rw [dite_eq_right (by omega)]
    refine .child (by simp only [Fin.lt_def, Fin.val_zero]; omega) hp 0
      (ih _ (by simp [g])) ?_ ?_
    · rw [sub_zero]
      exact (descentLine r).kinship_of_lt_of_parents_eq_none (by simp [g, Fin.lt_def]) hodd
    · exact (descentLine r).kinship_of_lt_of_parents_eq_none (by simp [g, Fin.lt_def]) hodd

/-- Every separation and assigned founder coefficient occur in a finite pedigree. For a
finite separation one may take the founder and its descendant along a single line. -/
theorem exists_halfCousins (m : Option ℕ) (f : unitInterval) :
    ∃ (n : ℕ) (P : Pedigree n) (F : Fin n → unitInterval) (a b : Fin n),
      P.parents a = none ∧ F a = f ∧ P.HalfCousins F f a b m := by
  cases m with
  | none =>
    let Q : Pedigree 2 := ⟨fun _ => none, by simp⟩
    exact ⟨2, Q, fun _ => f, 0, 1, rfl, rfl, .unrelated (Q.kinship_of_lt_of_parents_eq_none
      (by decide) rfl)⟩
  | some k =>
    refine ⟨_, descentLine k, fun i => if i = 0 then f else 0, 0, ⟨2 * k, by omega⟩,
      by simp [descentLine], by simp, descentLine_path k f k _ rfl⟩

/-- Every `φ ∈ [0,1]` occurs as kinship in a finite pedigree with assigned founder
inbreeding. The first endpoint is a founder with coefficient `f`. Separation is infinite
for zero and `⌊log₂ (1 / φ)⌋` otherwise, including separation zero at one.

Source: [M. D. Vigeland, *Relatedness coefficients in pedigrees with inbred founders*
(Theorem 2) (not read; unverified)][vigeland2020relatedness]. -/
theorem exists_halfCousins_of_kinship {φ : ℝ} (hφ : φ ∈ unitInterval) :
    let m := if φ = 0 then none else some ⌊Real.logb 2 (1 / φ)⌋₊
    ∃ (n : ℕ) (P : Pedigree n) (F : Fin n → unitInterval) (a b : Fin n) (f : unitInterval),
      P.parents a = none ∧ F a = f ∧ P.HalfCousins F f a b m ∧ P.kinshipWithFounders F a b = φ := by
  intro m
  suffices ∃ f : unitInterval, halfCousinKinship m f = φ by
    obtain ⟨f, he⟩ := this
    obtain ⟨n, P, F, a, b, ha, hf, h⟩ := exists_halfCousins m f
    exact ⟨n, P, F, a, b, f, ha, hf, h, h.kinship.trans he⟩
  rcases hφ.1.eq_or_lt with h | h
  · exact ⟨0, by simp [m, ← h, halfCousinKinship]⟩
  · obtain ⟨hf, he⟩ := halfCousinKinship_floor (φ := φ) ⟨h, hφ.2⟩
    rw [show m = some ⌊Real.logb 2 (1 / φ)⌋₊ from ite_eq_right h.ne']
    exact ⟨⟨_, hf.1.le, hf.2⟩, he⟩

end Pedigree

end MathlibExt.Biology.StatisticalGenetics.Kinship
