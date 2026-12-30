/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.End
public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Bicycle
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting prescribed matches and variable junctions
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Occupancy Rates
open scoped BigOperators

section
variable {P T I : Type} [Fintype P] [Fintype T] [Fintype I]

open Classical in
private theorem hit_bound (x : I → P) (y : I → T) :
    Fintype.card {π : P ≃ T // Function.Injective x ∧ ∀ i, π (x i) = y i} ≤
      (Fintype.card P - Fintype.card I).factorial := by
  classical
  let X := {π : P ≃ T // Function.Injective x ∧ ∀ i, π (x i) = y i}
  change Fintype.card X ≤ _
  by_cases h : Nonempty X
  swap
  · have he : Fintype.card X = 0 := Nat.eq_zero_of_not_pos (fun hpos =>
      h (Fintype.card_pos_iff.mp hpos))
    exact he.le.trans (Nat.zero_le _)
  let π₀ : X := Classical.choice h
  let e (π : X) : Equiv.Perm P := π.val.trans π₀.val.symm
  have fixed (π : X) (i : I) : e π (x i) = x i := by
    change π₀.val.symm (π.val (x i)) = x i
    rw [π.property.2 i, ← π₀.property.2 i, Equiv.symm_apply_apply]
  let R := fun p : P => p ∈ Set.range x
  have hR (π : X) (p : P) : ¬R p ↔ ¬R (e π p) := by
    apply not_congr
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨i,(fixed π i).symm⟩
    · rintro ⟨i,hi⟩; exact ⟨i,(e π).injective ((fixed π i).trans hi)⟩
  let enc : X → Equiv.Perm {p : P // ¬R p} := fun π => (e π).subtypeEquiv (hR π)
  have inj : Function.Injective enc := by
    intro π σ h
    apply Subtype.ext
    apply Equiv.ext
    intro p
    apply π₀.val.symm.injective
    change e π p = e σ p
    by_cases hp : R p
    · obtain ⟨i,rfl⟩ := hp
      rw [fixed, fixed]
    · exact congrArg Subtype.val (Equiv.ext_iff.mp h ⟨p,hp⟩)
  have hcard : Fintype.card {p : P // R p} = Fintype.card I :=
    (Fintype.card_congr (Equiv.ofInjective x π₀.property.1)).symm
  have he := Fintype.card_le_of_injective enc inj
  rwa [Fintype.card_perm, Fintype.card_subtype_compl, hcard] at he

open Classical in
-- For finite equally sized sets, bound the chance of matching a list of distinct positions to
-- prescribed tokens when the list fits in the position set.
theorem hit_prob (balanced : Fintype.card P = Fintype.card T)
    (hk : Fintype.card I ≤ Fintype.card P) (x : I → P) (y : I → T) :
    (𝔼 π : P ≃ T, if Function.Injective x ∧ ∀ i, π (x i) = y i then (1 : ℝ) else 0) ≤
      1 / ((Fintype.card P).descFactorial (Fintype.card I) : ℝ) := by
  classical
  rw [expect_eq_sum_div_card, sum_boole, ← Fintype.card_subtype, card_univ,
    Fintype.card_equiv (Fintype.equivOfCardEq balanced)]
  have hd : 0 < (Fintype.card P).descFactorial (Fintype.card I) := Nat.descFactorial_pos.mpr hk
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  norm_cast
  have he : (Fintype.card P - Fintype.card I).factorial *
      (Fintype.card P).descFactorial (Fintype.card I) = (Fintype.card P).factorial :=
    Nat.factorial_mul_descFactorial hk
  exact (Nat.mul_le_mul_right _ (hit_bound x y)).trans he.le

end

namespace Frame

variable {n : ℕ} (F : Frame n)

/-- Tokens whose underlying variable is `v`. -/
def fiber (v : Fin n) := {t : F.T // (F.label t).1 = v}

/-- Finite enumeration of the tokens of one variable. -/
instance fiberFinite (v : Fin n) : Fintype (F.fiber v) := by unfold fiber; infer_instance

/-- Total multiplicity of a variable across both signs. -/
def degree (v : Fin n) : ℕ := Fintype.card (F.fiber v)

/-- Both signs occur at a variable. -/
def both (v : Fin n) : Prop :=
  1 ≤ count F.label (v,true) ∧ 1 ≤ count F.label (v,false)

/-- Occurrence of both signs can be decided by finite counting. -/
instance bothDecidable : DecidablePred F.both := fun _ => by unfold both; infer_instance

-- The two signed counts add up to the total degree.
theorem degree_eq (v : Fin n) : F.degree v = count F.label (v,true) + count F.label (v,false) := by
  have h : F.degree v = ∑ t, if (F.label t).1 = v then (1 : ℕ) else 0 := by
    unfold degree fiber
    rw [Fintype.card_subtype, sum_boole, Nat.cast_id]
  rw [h, Occupancy.count, Occupancy.count, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rcases hx : F.label t with ⟨i,b⟩
  cases b <;> simp

/-- An ordered pair of distinct tokens of a mixed variable. -/
abbrev Joint := Σ v : {v : Fin n // F.both v}, Fin 2 ↪ F.fiber v.val

open Classical in
private theorem card_joint : (Fintype.card F.Joint : ℝ) = F.pairs := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin, Nat.cast_sum]
  unfold pairs stat mixedPairs
  rw [← Finset.sum_filter]
  have h : ∀ v, v ∈ (univ.filter fun v => 1 ≤ count F.label (v,true) ∧
      1 ≤ count F.label (v,false)) ↔ F.both v := fun v => by simp [both]
  rw [Finset.sum_subtype _ h]
  refine sum_congr rfl fun v _ => ?_
  change ((F.degree v.val).descFactorial 2 : ℝ) = _
  rw [F.degree_eq, Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero]
  simp only [Nat.sub_zero, mul_one, Nat.cast_mul, falling]
  ring

/-- A sequence of junctions along a trail. -/
abbrev PairWord (k : ℕ) := Fin k → F.Joint

variable {F} {k : ℕ}

open Classical in
/-- Permitted endpoint tokens for a complete trail or a prefix. -/
def allowed (z : F.PairWord k) (short : Bool) : Finset F.T :=
  if short then univ.biUnion (fun i => univ.filter fun t => (F.label t).1 = (z i).1.val)
  else univ

open Classical in
private theorem allowed_card (z : F.PairWord k) (short : Bool) {D : ℕ} (hd : ∀ v, F.degree v ≤ D) :
    (allowed z short).card ≤ if short then k * D else Fintype.card F.T := by
  classical
  cases short with
  | false => simp [allowed]
  | true =>
    simp only [allowed, ↓reduceIte]
    refine card_biUnion_le.trans ?_
    have he (i : Fin k) : (univ.filter fun t => (F.label t).1 = (z i).1.val).card ≤ D := by
      rw [← Fintype.card_subtype]
      exact hd _
    exact (sum_le_sum (fun i _ => he i)).trans (by simp)

open Classical in
/-- A junction sequence together with two endpoint tokens. -/
abbrev Pattern (F : Frame n) (k : ℕ) (short : Bool) :=
  Σ z : F.PairWord k, ↥(allowed z short) × ↥(allowed z short)

open Classical in
-- Count token patterns of a given length under a uniform variable degree bound `D`.
theorem pattern_card (F : Frame n) (k : ℕ) (short : Bool) {D : ℕ} (hd : ∀ v, F.degree v ≤ D) :
    (Fintype.card (Pattern F k short) : ℝ) ≤
      F.pairs^k * (if short then k * (D : ℝ) else Fintype.card F.T)^2 := by
  classical
  let E := if short then k * D else Fintype.card F.T
  have he : Fintype.card (Pattern F k short) ≤ Fintype.card (F.PairWord k) * E^2 := by
    rw [Fintype.card_sigma]
    refine (sum_le_sum (g := fun _ => E^2) ?_).trans (by simp)
    intro z _
    rw [Fintype.card_prod, Fintype.card_coe, sq]
    exact Nat.mul_le_mul (allowed_card z short hd) (allowed_card z short hd)
  rw [Fintype.card_fun, Fintype.card_fin] at he
  have hr := Nat.cast_le (α := ℝ) |>.mpr he
  simpa only [E, Nat.cast_mul, Nat.cast_pow, Nat.cast_ite, card_joint] using hr

end Frame

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
