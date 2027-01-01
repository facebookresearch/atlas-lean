/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.TopologicalChordDiagrams
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresGenusZero
import Domains.Biology.ComputationalBiology.TopologicalRNAStructuresSingularExpansion.Internal.ComplexSeries
import MathlibExt.Combinatorics.Enumerative.PartitionGenusPairingGF
import MathlibExt.Combinatorics.Enumerative.TranspositionCycleCount
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Logic.Equiv.Bool
import Mathlib.Topology.Algebra.Polynomial

/-!
# The numerator of the series of chord diagrams of genus `g`

The closed form of the series is `MetaMathlibExt.pairing_genus_generatingFunction`. Its numerator is
positive at the singularity `1/4`: placing a diagram of genus one inside a new chord and a diagram
of genus `g - 1` after it is injective and adds the genera, which bounds the numerator of genus `g`
from below near `1/4`, and the claim follows by induction on `g`.
-/

public section

open Finset MetaMathlibExt MetaMathlibExt.HarerZagier Filter Topology
open Domains.Biology.ComputationalBiology.TopologicalRNAStructures
open scoped Polynomial PowerSeries

namespace Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal

/-! ### The closed form -/

/-- The series `(1 - 4X)^{1/2}` over `ℚ`. -/
private noncomputable def sqrtSeries : ℚ⟦X⟧ :=
  PowerSeries.rescale (-4 : ℚ) (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ))

private theorem sqrtSeries_sq : sqrtSeries ^ 2 = 1 - PowerSeries.C 4 * PowerSeries.X := by
  have h := PowerSeries.binomialSeries_nat (R := ℚ) (A := ℚ) 1
  rw [Nat.cast_one, pow_one] at h
  rw [sqrtSeries, sq, ← map_mul, ← PowerSeries.binomialSeries_add, add_halves, h, map_add, map_one,
    PowerSeries.rescale_X, map_neg, neg_mul, sub_eq_add_neg]

private theorem constantCoeff_sqrtSeries : PowerSeries.constantCoeff sqrtSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, sqrtSeries, PowerSeries.coeff_rescale]
  simp

private theorem exists_chord_polynomial {g : ℕ} (hg : 1 ≤ g) :
    ∃ Q : ℚ[X], Q.natDegree = g - 1 ∧
      Q.eval 0 = ((4 * g).factorial : ℚ) / (2 ^ (2 * g) * ((2 * g + 1).factorial : ℚ)) ∧
      chordSeries g * sqrtSeries ^ (6 * g - 1) = PowerSeries.X ^ (2 * g) * (Q : ℚ⟦X⟧) := by
  obtain ⟨Q, h1, h2, h3⟩ := pairing_genus_generatingFunction g hg
  refine ⟨Q, h1, h2, ?_⟩
  have h4 : chordSeries g = PowerSeries.mk fun k =>
      (partitionGenusCount (2 * k) (Multiset.replicate k 2) g : ℚ) := by
    rw [chordSeries]
    simp only [chordCount_eq_partitionGenusCount]
  rw [h4, h3, sqrtSeries, ← map_pow, binomialSeries_pow, mul_assoc, ← map_mul,
    ← PowerSeries.binomialSeries_add, Nat.cast_sub (by omega)]
  push_cast
  rw [show -((6 * (g : ℚ) - 1) / 2) + (6 * (g : ℚ) - 1) * (1 / 2) = 0 by ring,
    PowerSeries.binomialSeries_zero, map_one, mul_one]

/-! ### Joining two linear chord diagrams -/

section Join

variable {a b m : ℕ}

/-- The slots of a joined diagram: the two ends of the enclosing chord, the vertices of the first
diagram inside it and those of the second diagram after it. -/
private def slot (h : a + b = m) : Bool ⊕ Fin (2 * a) ⊕ Fin (2 * b) → Fin (2 * (m + 1))
  | .inl false => ⟨0, by omega⟩
  | .inl true => ⟨2 * a + 1, by omega⟩
  | .inr (.inl u) => ⟨u + 1, by omega⟩
  | .inr (.inr v) => ⟨v + (2 * a + 2), by omega⟩

private theorem slot_injective (h : a + b = m) : Function.Injective (slot h) := by
  rintro ((_ | _) | u | v) ((_ | _) | u' | v') he <;>
    simp only [slot, Fin.mk.injEq] at he <;>
    first
    | rfl
    | omega
    | exact congrArg (fun x => Sum.inr (Sum.inl x)) (Fin.ext (by omega))
    | exact congrArg (fun x => Sum.inr (Sum.inr x)) (Fin.ext (by omega))

/-- The slots enumerate the vertices. -/
private noncomputable def slotEquiv (h : a + b = m) :
    Bool ⊕ Fin (2 * a) ⊕ Fin (2 * b) ≃ Fin (2 * (m + 1)) :=
  Equiv.ofBijective (slot h) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨slot_injective h, by simp; omega⟩)

/-- The pairing of the slots. -/
private def slotPerm (σ : Equiv.Perm (Fin (2 * a))) (τ : Equiv.Perm (Fin (2 * b))) :
    Equiv.Perm (Bool ⊕ Fin (2 * a) ⊕ Fin (2 * b)) :=
  Equiv.sumCongr (Equiv.boolNot) (Equiv.sumCongr σ τ)

/-- The joined pairing: the first diagram inside a chord, followed by the second diagram. -/
private noncomputable def joinPerm (h : a + b = m) (σ : Equiv.Perm (Fin (2 * a)))
    (τ : Equiv.Perm (Fin (2 * b))) : Equiv.Perm (Fin (2 * (m + 1))) :=
  (slotEquiv h).permCongr (slotPerm σ τ)

private theorem joinPerm_slot (h : a + b = m) (σ : Equiv.Perm (Fin (2 * a)))
    (τ : Equiv.Perm (Fin (2 * b))) (x) :
    joinPerm h σ τ (slot h x) = slot h (slotPerm σ τ x) := by
  have : slot h x = slotEquiv h x := rfl
  rw [this, joinPerm, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

private theorem exists_slot (h : a + b = m) (i : Fin (2 * (m + 1))) : ∃ x, slot h x = i :=
  (slotEquiv h).surjective i

private theorem joinPerm_linear (h : a + b = m) {σ : Equiv.Perm (Fin (2 * a))}
    {τ : Equiv.Perm (Fin (2 * b))} (hσ : IsLinearChordDiagram a σ) (hτ : IsLinearChordDiagram b τ) :
    IsLinearChordDiagram (m + 1) (joinPerm h σ τ) := by
  intro i
  obtain ⟨x, rfl⟩ := exists_slot h i
  rw [joinPerm_slot, joinPerm_slot]
  refine ⟨fun he => ?_, congrArg _ ?_⟩
  · have := slot_injective h he
    rcases x with (_ | _) | u | v
    · simp [slotPerm] at this
    · simp [slotPerm] at this
    · exact (hσ u).1 (by simpa [slotPerm] using this)
    · exact (hτ v).1 (by simpa [slotPerm] using this)
  · rcases x with (_ | _) | u | v
    · simp [slotPerm]
    · simp [slotPerm]
    · simp [slotPerm, (hσ u).2]
    · simp [slotPerm, (hτ v).2]

private theorem mul_self_of_linear {n : ℕ} {σ : Equiv.Perm (Fin (2 * n))}
    (hσ : IsLinearChordDiagram n σ) : σ * σ = 1 := Equiv.ext fun i => (hσ i).2

private theorem val_finRotate_eq {n : ℕ} (hn : 0 < n) (v : Fin n) :
    ((finRotate n v : Fin n) : ℕ) = if (v : ℕ) + 1 = n then 0 else (v : ℕ) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [coe_finRotate]
  simp only [Fin.ext_iff, Fin.val_last]
  split_ifs <;> first | rfl | omega

private theorem mk_setoid_apply {α : Type*} (π : Equiv.Perm α) (x : α) :
    Quotient.mk (Equiv.Perm.SameCycle.setoid π) (π x) = Quotient.mk _ x :=
  Quotient.sound (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl π x))

/-- A function constant along `π` on the cycles of `π`. -/
private def liftCycles {α β : Type*} (π : Equiv.Perm α) (f : α → β) (hf : ∀ x, f (π x) = f x) :
    Quotient (Equiv.Perm.SameCycle.setoid π) → β :=
  Quotient.lift f fun _ _ h =>
    (sameCycle_setoid_le_iff (s := Setoid.ker f)).mpr (fun z => (hf z).symm) h

private theorem boundary_open (h : a + b = m) (hb : 0 < b) (σ : Equiv.Perm (Fin (2 * a)))
    (τ : Equiv.Perm (Fin (2 * b))) :
    (finRotate (2 * (m + 1)) * joinPerm h σ τ) (slot h (.inl false)) =
      slot h (.inr (.inr ⟨0, by omega⟩)) := by
  rw [Equiv.Perm.mul_apply, joinPerm_slot]
  apply Fin.ext
  rw [val_finRotate_eq (by omega)]
  simp only [slotPerm, slot, Equiv.sumCongr_apply, Sum.map_inl, Equiv.boolNot_apply, Bool.not_false]
  split_ifs <;> omega

private theorem boundary_close (h : a + b = m) (ha : 0 < a) (σ : Equiv.Perm (Fin (2 * a)))
    (τ : Equiv.Perm (Fin (2 * b))) :
    (finRotate (2 * (m + 1)) * joinPerm h σ τ) (slot h (.inl true)) =
      slot h (.inr (.inl ⟨0, by omega⟩)) := by
  rw [Equiv.Perm.mul_apply, joinPerm_slot]
  apply Fin.ext
  rw [val_finRotate_eq (by omega)]
  simp only [slotPerm, slot, Equiv.sumCongr_apply, Sum.map_inl, Equiv.boolNot_apply, Bool.not_true]
  split_ifs <;> omega

private theorem boundary_left (h : a + b = m) (σ : Equiv.Perm (Fin (2 * a)))
    (τ : Equiv.Perm (Fin (2 * b))) (u : Fin (2 * a)) :
    (finRotate (2 * (m + 1)) * joinPerm h σ τ) (slot h (.inr (.inl u))) =
      if (σ u : ℕ) + 1 = 2 * a then slot h (.inl true)
      else slot h (.inr (.inl ((finRotate (2 * a) * σ) u))) := by
  have hu := u.isLt
  have hσ := (σ u).isLt
  rw [Equiv.Perm.mul_apply, joinPerm_slot, Equiv.Perm.mul_apply]
  have hrot := val_finRotate_eq (by omega) (σ u)
  apply Fin.ext
  rw [val_finRotate_eq (by omega), apply_ite Fin.val]
  simp only [slotPerm, slot, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, hrot]
  split_ifs <;> omega

private theorem boundary_right (h : a + b = m) (σ : Equiv.Perm (Fin (2 * a)))
    (τ : Equiv.Perm (Fin (2 * b))) (v : Fin (2 * b)) :
    (finRotate (2 * (m + 1)) * joinPerm h σ τ) (slot h (.inr (.inr v))) =
      if (τ v : ℕ) + 1 = 2 * b then slot h (.inl false)
      else slot h (.inr (.inr ((finRotate (2 * b) * τ) v))) := by
  have hv := v.isLt
  have hτ := (τ v).isLt
  rw [Equiv.Perm.mul_apply, joinPerm_slot, Equiv.Perm.mul_apply]
  have hrot := val_finRotate_eq (by omega) (τ v)
  apply Fin.ext
  rw [val_finRotate_eq (by omega), apply_ite Fin.val]
  simp only [slotPerm, slot, Equiv.sumCongr_apply, Sum.map_inr, hrot]
  split_ifs <;> omega

/-- The boundary cycles of the join are those of the two diagrams. -/
private theorem cycleQuotientCount_joinPerm (h : a + b = m) (ha : 0 < a) (hb : 0 < b)
    (σ : Equiv.Perm (Fin (2 * a))) (τ : Equiv.Perm (Fin (2 * b))) :
    cycleQuotientCount (finRotate (2 * (m + 1)) * joinPerm h σ τ) =
      cycleQuotientCount (finRotate (2 * a) * σ) + cycleQuotientCount (finRotate (2 * b) * τ) := by
  set π := finRotate (2 * (m + 1)) * joinPerm h σ τ with hπ
  set π₁ := finRotate (2 * a) * σ with hπ₁
  set π₂ := finRotate (2 * b) * τ with hπ₂
  let z₁ : Fin (2 * a) := ⟨0, by omega⟩
  let z₂ : Fin (2 * b) := ⟨0, by omega⟩
  have hz₁ : ∀ u, (σ u : ℕ) + 1 = 2 * a → π₁ u = z₁ := fun u hu => by
    apply Fin.ext
    rw [hπ₁, Equiv.Perm.mul_apply, val_finRotate_eq (by omega), ite_eq_left hu]
  have hz₂ : ∀ v, (τ v : ℕ) + 1 = 2 * b → π₂ v = z₂ := fun v hv => by
    apply Fin.ext
    rw [hπ₂, Equiv.Perm.mul_apply, val_finRotate_eq (by omega), ite_eq_left hv]
  -- from the vertices of the join to the cycles of the two diagrams
  let H : Bool ⊕ Fin (2 * a) ⊕ Fin (2 * b) →
      Quotient (Equiv.Perm.SameCycle.setoid π₁) ⊕ Quotient (Equiv.Perm.SameCycle.setoid π₂)
    | .inl false => .inr (Quotient.mk _ z₂)
    | .inl true => .inl (Quotient.mk _ z₁)
    | .inr (.inl u) => .inl (Quotient.mk _ u)
    | .inr (.inr v) => .inr (Quotient.mk _ v)
  let f := fun i => H ((slotEquiv h).symm i)
  have hf : ∀ x, f (slot h x) = H x := fun x => by
    change H ((slotEquiv h).symm (slotEquiv h x)) = H x
    rw [Equiv.symm_apply_apply]
  have hfπ : ∀ i, f (π i) = f i := by
    intro i
    obtain ⟨x, rfl⟩ := exists_slot h i
    rcases x with (_ | _) | u | v
    · rw [hπ, boundary_open h hb, hf, hf]
    · rw [hπ, boundary_close h ha, hf, hf]
    · rw [hπ, boundary_left, hf]
      split_ifs with hu
      · rw [hf]
        change Sum.inl _ = Sum.inl _
        rw [← hz₁ u hu, mk_setoid_apply]
      · rw [hf]
        change Sum.inl _ = Sum.inl _
        rw [← hπ₁, mk_setoid_apply]
    · rw [hπ, boundary_right, hf]
      split_ifs with hv
      · rw [hf]
        change Sum.inr _ = Sum.inr _
        rw [← hz₂ v hv, mk_setoid_apply]
      · rw [hf]
        change Sum.inr _ = Sum.inr _
        rw [← hπ₂, mk_setoid_apply]
  -- and back
  let k₁ : Quotient (Equiv.Perm.SameCycle.setoid π₁) → Quotient (Equiv.Perm.SameCycle.setoid π) :=
    liftCycles π₁ (fun u => Quotient.mk _ (slot h (.inr (.inl u)))) fun u => by
      by_cases hu : (σ u : ℕ) + 1 = 2 * a
      · have h1 := boundary_left h σ τ u
        rw [ite_eq_left hu, ← hπ] at h1
        rw [hz₁ u hu, ← boundary_close h ha σ τ, ← hπ, mk_setoid_apply, ← h1, mk_setoid_apply]
      · have h1 := boundary_left h σ τ u
        rw [ite_eq_right hu, ← hπ, ← hπ₁] at h1
        rw [← h1, mk_setoid_apply]
  let k₂ : Quotient (Equiv.Perm.SameCycle.setoid π₂) → Quotient (Equiv.Perm.SameCycle.setoid π) :=
    liftCycles π₂ (fun v => Quotient.mk _ (slot h (.inr (.inr v)))) fun v => by
      by_cases hv : (τ v : ℕ) + 1 = 2 * b
      · have h1 := boundary_right h σ τ v
        rw [ite_eq_left hv, ← hπ] at h1
        rw [hz₂ v hv, ← boundary_open h hb σ τ, ← hπ, mk_setoid_apply, ← h1, mk_setoid_apply]
      · have h1 := boundary_right h σ τ v
        rw [ite_eq_right hv, ← hπ, ← hπ₂] at h1
        rw [← h1, mk_setoid_apply]
  have e : Quotient (Equiv.Perm.SameCycle.setoid π) ≃
      Quotient (Equiv.Perm.SameCycle.setoid π₁) ⊕ Quotient (Equiv.Perm.SameCycle.setoid π₂) :=
    { toFun := liftCycles π f hfπ
      invFun := Sum.elim k₁ k₂
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with
        | h i =>
          obtain ⟨x, rfl⟩ := exists_slot h i
          change Sum.elim k₁ k₂ (f (slot h x)) = _
          rw [hf]
          rcases x with (_ | _) | u | v
          · change Quotient.mk _ (slot h (.inr (.inr z₂))) = _
            rw [← boundary_open h hb σ τ, ← hπ, mk_setoid_apply]
          · change Quotient.mk _ (slot h (.inr (.inl z₁))) = _
            rw [← boundary_close h ha σ τ, ← hπ, mk_setoid_apply]
          · rfl
          · rfl
      right_inv := by
        rintro (q | q)
        · induction q using Quotient.inductionOn with
          | h u =>
            change f (slot h (.inr (.inl u))) = _
            rw [hf]
        · induction q using Quotient.inductionOn with
          | h v =>
            change f (slot h (.inr (.inr v))) = _
            rw [hf] }
  rw [cycleQuotientCount, cycleQuotientCount, cycleQuotientCount, Nat.card_congr e, Nat.card_sum]

end Join

private theorem linear_parity {n : ℕ} (hn : 0 < n) {σ : Equiv.Perm (Fin (2 * n))}
    (hσ : IsLinearChordDiagram n σ) :
    (cycleQuotientCount (finRotate (2 * n) * σ) + n) % 2 = 1 := by
  classical
  have h1 := sign_eq_neg_one_pow_card_add_cycleQuotientCount (finRotate (2 * n) * σ)
  have h2 : Fintype.card (Function.fixedPoints σ) = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun x => (hσ x.1).1 x.2⟩
  rw [Equiv.Perm.sign_mul, sign_finRotate,
    Equiv.Perm.sign_of_pow_two_eq_one (by rw [sq]; exact mul_self_of_linear hσ), h2,
    Fintype.card_fin, ← pow_add] at h1
  have h3 : (-1 : ℤˣ) ^ ((2 * n - 1 + (2 * n - 0) / 2) +
      (2 * n + cycleQuotientCount (finRotate (2 * n) * σ))) = 1 := by
    rw [pow_add, h1, ← pow_add, ← two_mul, pow_mul]
    simp
  have h4 := Nat.even_iff.mp ((neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp h3)
  omega

private theorem arcCount_linear {n : ℕ} (σ : PartialChordDiagram (2 * n))
    (hσ : IsLinearChordDiagram n σ.1) : σ.arcCount = n := by
  have h := GenusZero.two_mul_arcCount σ
  rw [filter_true_of_mem fun x _ => (hσ x).1, card_univ, Fintype.card_fin] at h
  omega

private theorem genus_linear_iff {n g : ℕ} (hn : 0 < n) (hg : 0 < g)
    (σ : PartialChordDiagram (2 * n)) (hσ : IsLinearChordDiagram n σ.1) :
    σ.genus = g ↔ cycleQuotientCount (finRotate (2 * n) * σ.1) + 2 * g = n + 1 := by
  have h1 := linear_parity hn hσ
  rw [PartialChordDiagram.genus, PartialChordDiagram.boundaryCount_eq_cycleQuotientCount,
    arcCount_linear σ hσ, PartialChordDiagram.boundaryPerm]
  omega

/-- The linear chord diagrams of genus `g` with `n` chords. -/
private def linearDiagrams (g n : ℕ) : Finset (PartialChordDiagram (2 * n)) :=
  univ.filter fun σ => IsLinearChordDiagram n σ.1 ∧ σ.genus = g

private theorem mem_linearDiagrams {g n : ℕ} {σ : PartialChordDiagram (2 * n)} :
    σ ∈ linearDiagrams g n ↔ IsLinearChordDiagram n σ.1 ∧ σ.genus = g := by
  rw [linearDiagrams, mem_filter]; exact and_iff_right (mem_univ _)

private theorem card_linearDiagrams (g n : ℕ) : #(linearDiagrams g n) = chordCount g n := rfl

private theorem pos_of_mem_linearDiagrams {g n : ℕ} (hg : 0 < g) {σ : PartialChordDiagram (2 * n)}
    (h : σ ∈ linearDiagrams g n) : 0 < n := by
  rw [mem_linearDiagrams] at h
  by_contra hn
  have h1 := arcCount_linear σ h.1
  have h2 := h.2
  rw [PartialChordDiagram.genus, h1] at h2
  omega

/-- The join of two linear chord diagrams. -/
private noncomputable def joinDiagram {a b m : ℕ} (h : a + b = m) (σ : PartialChordDiagram (2 * a))
    (τ : PartialChordDiagram (2 * b)) (hσ : IsLinearChordDiagram a σ.1)
    (hτ : IsLinearChordDiagram b τ.1) : PartialChordDiagram (2 * (m + 1)) :=
  ⟨joinPerm h σ.1 τ.1, mul_self_of_linear (joinPerm_linear h hσ hτ)⟩

private theorem joinDiagram_mem {a b m g g' : ℕ} (hg : 0 < g) (hg' : 0 < g') (h : a + b = m)
    {σ : PartialChordDiagram (2 * a)} {τ : PartialChordDiagram (2 * b)}
    (hσ : σ ∈ linearDiagrams g a) (hτ : τ ∈ linearDiagrams g' b) :
    joinDiagram h σ τ (mem_linearDiagrams.mp hσ).1 (mem_linearDiagrams.mp hτ).1 ∈
      linearDiagrams (g + g') (m + 1) := by
  have ha := pos_of_mem_linearDiagrams hg hσ
  have hb := pos_of_mem_linearDiagrams hg' hτ
  rw [mem_linearDiagrams] at hσ hτ
  have hJ := joinPerm_linear h hσ.1 hτ.1
  refine mem_linearDiagrams.mpr ⟨hJ, (genus_linear_iff (by omega) (by omega) _ hJ).mpr ?_⟩
  have h1 := (genus_linear_iff ha hg σ hσ.1).mp hσ.2
  have h2 := (genus_linear_iff hb hg' τ hτ.1).mp hτ.2
  have h3 := cycleQuotientCount_joinPerm h ha hb σ.1 τ.1
  change cycleQuotientCount (finRotate (2 * (m + 1)) * joinPerm h σ.1 τ.1) + _ = _
  omega

/-- Joining is injective and adds the genera, which bounds a sum of products of two counts. -/
private theorem sum_chordCount_le {g g' : ℕ} (hg : 0 < g) (hg' : 0 < g') (m : ℕ) :
    ∑ p ∈ HasAntidiagonal.antidiagonal m, chordCount g p.1 * chordCount g' p.2 ≤
      chordCount (g + g') (m + 1) := by
  classical
  have h1 : ∑ p ∈ HasAntidiagonal.antidiagonal m, chordCount g p.1 * chordCount g' p.2 =
      #((HasAntidiagonal.antidiagonal m).sigma fun p =>
        linearDiagrams g p.1 ×ˢ linearDiagrams g' p.2) := by
    rw [card_sigma]
    exact sum_congr rfl fun p _ => by rw [card_product, card_linearDiagrams, card_linearDiagrams]
  rw [h1, ← card_linearDiagrams]
  let F : (Σ p : ℕ × ℕ, PartialChordDiagram (2 * p.1) × PartialChordDiagram (2 * p.2)) →
      PartialChordDiagram (2 * (m + 1)) := fun x =>
    if h : x.1.1 + x.1.2 = m ∧ x.2.1 ∈ linearDiagrams g x.1.1 ∧ x.2.2 ∈ linearDiagrams g' x.1.2 then
      joinDiagram h.1 x.2.1 x.2.2 (mem_linearDiagrams.mp h.2.1).1 (mem_linearDiagrams.mp h.2.2).1
    else ⟨1, by simp⟩
  have hF : ∀ x ∈ (HasAntidiagonal.antidiagonal m).sigma fun p =>
        linearDiagrams g p.1 ×ˢ linearDiagrams g' p.2,
      x.1.1 + x.1.2 = m ∧ x.2.1 ∈ linearDiagrams g x.1.1 ∧ x.2.2 ∈ linearDiagrams g' x.1.2 := by
    intro x hx
    rw [mem_sigma, HasAntidiagonal.mem_antidiagonal, mem_product] at hx
    exact hx
  refine card_le_card_of_injOn F (fun x hx => ?_) fun x hx y hy hxy => ?_
  · have h2 := hF x hx
    simp only [F, dite_eq_left h2]
    exact joinDiagram_mem hg hg' h2.1 h2.2.1 h2.2.2
  · have h2 := hF x hx
    have h3 := hF y hy
    simp only [F, dite_eq_left h2, dite_eq_left h3] at hxy
    have h4 : joinPerm h2.1 x.2.1.1 x.2.2.1 = joinPerm h3.1 y.2.1.1 y.2.2.1 :=
      congrArg Subtype.val hxy
    obtain ⟨⟨a, b⟩, σ, τ⟩ := x
    obtain ⟨⟨a', b'⟩, σ', τ'⟩ := y
    dsimp only at h2 h3 h4
    -- the partner of the first vertex gives the size of the first diagram
    have h5 : a = a' := by
      have h6 := joinPerm_slot h2.1 σ.1 τ.1 (.inl false)
      have h7 := joinPerm_slot h3.1 σ'.1 τ'.1 (.inl false)
      have h8 : slot h2.1 (.inl false) = slot h3.1 (.inl false) := rfl
      rw [h4, h8, h7] at h6
      have h9 := congrArg Fin.val h6
      simp only [slotPerm, slot, Equiv.sumCongr_apply, Sum.map_inl, Equiv.boolNot_apply,
        Bool.not_false] at h9
      omega
    subst h5
    obtain rfl : b = b' := by have := h2.1; have := h3.1; omega
    have h10 : ∀ x, slotPerm σ.1 τ.1 x = slotPerm σ'.1 τ'.1 x := fun x => by
      apply slot_injective h2.1
      rw [← joinPerm_slot, ← joinPerm_slot, h4]
    have h11 : σ = σ' := Subtype.ext (Equiv.ext fun u => by
      simpa [slotPerm] using h10 (.inr (.inl u)))
    have h12 : τ = τ' := Subtype.ext (Equiv.ext fun v => by
      simpa [slotPerm] using h10 (.inr (.inr v)))
    rw [h11, h12]

/-! ### The numerator at the singularity `1/4` -/

/-- The chord series over `ℂ`. -/
private noncomputable def chordSeriesC (g : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.map (algebraMap ℚ ℂ) (chordSeries g)

private theorem coeff_chordSeriesC (g n : ℕ) :
    PowerSeries.coeff n (chordSeriesC g) = (((chordCount g n : ℕ) : ℝ) : ℂ) := by
  rw [chordSeriesC, PowerSeries.coeff_map, chordSeries, PowerSeries.coeff_mk]; simp

private theorem chordSeriesC_eq {g : ℕ} {Q : ℚ[X]}
    (hQ : chordSeries g * sqrtSeries ^ (6 * g - 1) = PowerSeries.X ^ (2 * g) * (Q : ℚ⟦X⟧)) :
    chordSeriesC g = ((Polynomial.X ^ (2 * g) * Q.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) *
      PowerSeries.rescale (-4) (PowerSeries.binomialSeries ℂ (-(1 / 2) : ℝ)) ^ (6 * g - 1) := by
  set β := PowerSeries.rescale (-4 : ℂ) (PowerSeries.binomialSeries ℂ (-(1 / 2) : ℝ)) with hβ
  set s : ℂ⟦X⟧ := PowerSeries.map (algebraMap ℚ ℂ) sqrtSeries with hs
  have h1 : β ^ 2 * (1 - PowerSeries.C 4 * PowerSeries.X) = 1 := by
    have h := rescale_binomialSeries_neg_half_sq 4
    rw [← hβ] at h
    simpa using h
  have h2 : s ^ 2 = 1 - PowerSeries.C 4 * PowerSeries.X := by
    rw [hs, ← map_pow, sqrtSeries_sq, map_sub, map_one, map_mul, PowerSeries.map_X,
      PowerSeries.map_C]
    simp
  have h3 : s * β = 1 := by
    refine eq_one_of_sq_eq_one (by rw [mul_pow, h2, mul_comm, h1]) ?_
    rw [map_mul, hβ, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.rescale _ _),
      PowerSeries.coeff_rescale, hs, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_sqrtSeries]
    simp
  have h4 := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hQ
  rw [map_mul, map_mul, map_pow, map_pow, PowerSeries.map_X, ← hs] at h4
  have h5 : PowerSeries.map (algebraMap ℚ ℂ) (Q : ℚ⟦X⟧) =
      ((Q.map (algebraMap ℚ ℂ) : ℂ[X]) : ℂ⟦X⟧) := by
    ext n; simp
  have h6 : s ^ (6 * g - 1) * β ^ (6 * g - 1) = 1 := by rw [← mul_pow, h3, one_pow]
  rw [h5] at h4
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, ← h4, mul_assoc, h6, mul_one,
    chordSeriesC]

/-- The chord series at a real number. -/
private noncomputable def chordValue (g : ℕ) (x : ℝ) : ℝ := ∑' n, (chordCount g n : ℝ) * x ^ n

private theorem chordValue_eq {g : ℕ} {Q : ℚ[X]}
    (hQ : chordSeries g * sqrtSeries ^ (6 * g - 1) = PowerSeries.X ^ (2 * g) * (Q : ℚ⟦X⟧)) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : x < 1 / 4) :
    (Summable fun n => (chordCount g n : ℝ) * x ^ n) ∧
      chordValue g x =
        x ^ (2 * g) * (Q.map (algebraMap ℚ ℝ)).eval x * (√(1 - 4 * x))⁻¹ ^ (6 * g - 1) := by
  have hw : ‖(-4 : ℂ) * x‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx0, Complex.norm_ofNat]
    linarith
  have hβ := absConv_rescale_binomialSeries (-(1 / 2)) hw
  have hac : AbsConv (chordSeriesC g) (x : ℂ) := by
    rw [chordSeriesC_eq hQ]
    exact (absConv_polynomial _ _).mul (hβ.pow _)
  constructor
  · refine hac.congr fun n => ?_
    rw [coeff_chordSeriesC, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  · have h1 : valueAt (chordSeriesC g) (x : ℂ) = ((chordValue g x : ℝ) : ℂ) := by
      rw [valueAt, chordValue, Complex.ofReal_tsum]
      exact tsum_congr fun n => by rw [coeff_chordSeriesC]; push_cast; ring
    have h2 : valueAt (PowerSeries.rescale (-4) (PowerSeries.binomialSeries ℂ (-(1 / 2) : ℝ)))
        (x : ℂ) = (((√(1 - 4 * x))⁻¹ : ℝ) : ℂ) := by
      rw [valueAt_rescale_binomialSeries _ hw, Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith),
        Complex.ofReal_cpow (by linarith)]
      push_cast
      rw [neg_mul, ← sub_eq_add_neg]
    have h3 : (Q.map (algebraMap ℚ ℂ)).eval (x : ℂ) =
        (((Q.map (algebraMap ℚ ℝ)).eval x : ℝ) : ℂ) := by
      rw [← RingHom.ext_rat (Complex.ofRealHom.comp (algebraMap ℚ ℝ)) (algebraMap ℚ ℂ),
        ← Polynomial.map_map]
      exact Polynomial.eval_map_apply Complex.ofRealHom x
    rw [chordSeriesC_eq hQ, valueAt_mul (absConv_polynomial _ _) (hβ.pow _), valueAt_pow hβ, h2,
      valueAt_polynomial, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, h3] at h1
    exact_mod_cast h1.symm

private theorem mul_chordValue_mul_le {g g' : ℕ} (hg : 0 < g) (hg' : 0 < g') {x : ℝ} (hx : 0 ≤ x)
    (h : Summable fun n => (chordCount g n : ℝ) * x ^ n)
    (h' : Summable fun n => (chordCount g' n : ℝ) * x ^ n)
    (h'' : Summable fun n => (chordCount (g + g') n : ℝ) * x ^ n) :
    x * (chordValue g x * chordValue g' x) ≤ chordValue (g + g') x := by
  have hn : Summable fun n => ‖(chordCount g n : ℝ) * x ^ n‖ := h.norm
  have hn' : Summable fun n => ‖(chordCount g' n : ℝ) * x ^ n‖ := h'.norm
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm hn hn'
  rw [chordValue, chordValue, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hn hn',
    ← tsum_mul_left, chordValue, h''.tsum_eq_zero_add]
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  refine (hs.of_norm.mul_left x).tsum_le_tsum (fun m => ?_) ((summable_nat_add_iff 1).mpr h'')
  have h1 : ∑ p ∈ HasAntidiagonal.antidiagonal m,
      (chordCount g p.1 : ℝ) * x ^ p.1 * ((chordCount g' p.2 : ℝ) * x ^ p.2) =
      ((∑ p ∈ HasAntidiagonal.antidiagonal m, chordCount g p.1 * chordCount g' p.2 : ℕ) : ℝ) *
        x ^ m := by
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring
  rw [h1, pow_succ]
  have h2 : ((∑ p ∈ HasAntidiagonal.antidiagonal m, chordCount g p.1 * chordCount g' p.2 : ℕ) : ℝ) ≤
      (chordCount (g + g') (m + 1) : ℝ) := by exact_mod_cast sum_chordCount_le hg hg' m
  calc _ = ((∑ p ∈ HasAntidiagonal.antidiagonal m,
        chordCount g p.1 * chordCount g' p.2 : ℕ) : ℝ) * (x ^ m * x) := by ring
    _ ≤ _ := by gcongr

/-- **The numerator of the chord series is positive at `1/4`.** -/
private theorem chord_numerator_pos : ∀ {g : ℕ}, 1 ≤ g → ∀ {Q : ℚ[X]},
    chordSeries g * sqrtSeries ^ (6 * g - 1) = PowerSeries.X ^ (2 * g) * (Q : ℚ⟦X⟧) →
      0 < (Q.map (algebraMap ℚ ℝ)).eval (1 / 4) := by
  -- the numerator is determined by the series
  have huniq : ∀ {g : ℕ} {Q Q' : ℚ[X]},
      chordSeries g * sqrtSeries ^ (6 * g - 1) = PowerSeries.X ^ (2 * g) * (Q : ℚ⟦X⟧) →
      chordSeries g * sqrtSeries ^ (6 * g - 1) = PowerSeries.X ^ (2 * g) * (Q' : ℚ⟦X⟧) →
        Q = Q' := by
    intro g Q Q' h h'
    have h1 := mul_left_cancel₀ (pow_ne_zero _ PowerSeries.X_ne_zero) (h.symm.trans h')
    exact Polynomial.coe_injective ℚ h1
  have hone : ∀ {Q : ℚ[X]},
      chordSeries 1 * sqrtSeries ^ (6 * 1 - 1) = PowerSeries.X ^ (2 * 1) * (Q : ℚ⟦X⟧) →
        0 < (Q.map (algebraMap ℚ ℝ)).eval (1 / 4) := by
    intro Q hQ
    obtain ⟨Q', h1, h2, h3⟩ := exists_chord_polynomial (g := 1) le_rfl
    rw [huniq hQ h3, Polynomial.eq_C_of_natDegree_eq_zero (h1.trans (Nat.sub_self 1)),
      Polynomial.map_C, Polynomial.eval_C]
    rw [Polynomial.eq_C_of_natDegree_eq_zero (h1.trans (Nat.sub_self 1)), Polynomial.eval_C] at h2
    rw [h2]
    norm_num [Nat.factorial]
  intro g hg
  induction g, hg using Nat.le_induction with
  | base => exact hone
  | succ g hg ih =>
    intro Q hQ
    obtain ⟨Q₁, -, -, h3⟩ := exists_chord_polynomial (g := 1) le_rfl
    obtain ⟨Q₂, -, -, h4⟩ := exists_chord_polynomial hg
    have hp₁ := hone h3
    have hp₂ := ih h4
    set P := Q.map (algebraMap ℚ ℝ)
    set P₁ := Q₁.map (algebraMap ℚ ℝ)
    set P₂ := Q₂.map (algebraMap ℚ ℝ)
    -- the inequality between the numerators inside the disc of convergence
    have key : ∀ x : ℝ, 0 < x → x < 1 / 4 →
        x * (P₁.eval x * P₂.eval x) * √(1 - 4 * x) ≤ P.eval x := by
      intro x hx0 hx
      obtain ⟨a1, a2⟩ := chordValue_eq h3 hx0.le hx
      obtain ⟨b1, b2⟩ := chordValue_eq h4 hx0.le hx
      obtain ⟨c1, c2⟩ := chordValue_eq hQ hx0.le hx
      rw [add_comm g 1] at c1
      have h5 := mul_chordValue_mul_le one_pos (by omega : 0 < g) hx0.le a1 b1 c1
      rw [add_comm 1 g, a2, b2, c2] at h5
      have hs : 0 < √(1 - 4 * x) := Real.sqrt_pos.mpr (by linarith)
      set t := (√(1 - 4 * x))⁻¹ with ht
      have ht0 : 0 < t := inv_pos.mpr hs
      have h6 : x ^ (2 * g + 2) * t ^ (6 * g + 4) * (x * (P₁.eval x * P₂.eval x)) ≤
          x ^ (2 * g + 2) * t ^ (6 * g + 4) * (P.eval x * t) := by
        have e1 : 6 * (g + 1) - 1 = 6 * g + 4 + 1 := by omega
        have e2 : 6 * g + 4 = (6 * 1 - 1) + (6 * g - 1) := by omega
        rw [e1, pow_succ t (6 * g + 4)] at h5
        calc x ^ (2 * g + 2) * t ^ (6 * g + 4) * (x * (P₁.eval x * P₂.eval x)) =
            x * (x ^ (2 * 1) * P₁.eval x * t ^ (6 * 1 - 1) *
              (x ^ (2 * g) * P₂.eval x * t ^ (6 * g - 1))) := by
              rw [e2, pow_add t, pow_add x]; ring
          _ ≤ _ := h5
          _ = _ := by ring
      have h7 := le_of_mul_le_mul_left h6 (by positivity)
      calc x * (P₁.eval x * P₂.eval x) * √(1 - 4 * x) ≤ P.eval x * t * √(1 - 4 * x) := by gcongr
        _ = P.eval x := by rw [mul_assoc, ht, inv_mul_cancel₀ hs.ne', mul_one]
    by_contra hneg
    rw [not_lt] at hneg
    obtain ⟨R, hR⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := P) (a := 1 / 4)
    have hle : ∀ᶠ x in 𝓝[<] (1 / 4 : ℝ),
        x * (P₁.eval x * P₂.eval x) ≤ -(√(1 - 4 * x) / 4 * R.eval x) := by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx
      have h5 := key x hx.1 hx.2
      have h6 := congrArg (Polynomial.eval x) hR
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_X] at h6
      have hs : 0 < √(1 - 4 * x) := Real.sqrt_pos.mpr (by linarith [hx.2])
      have h7 : √(1 - 4 * x) ^ 2 = 1 - 4 * x := Real.sq_sqrt (by linarith [hx.2])
      have h9 : -(√(1 - 4 * x) / 4 * R.eval x) * √(1 - 4 * x) = (x - 1 / 4) * R.eval x := by
        linear_combination (-(R.eval x) / 4) * h7
      refine le_of_mul_le_mul_right ?_ hs
      rw [h9]
      linarith
    have hl : Tendsto (fun x : ℝ => x * (P₁.eval x * P₂.eval x)) (𝓝[<] (1 / 4))
        (𝓝 (1 / 4 * (P₁.eval (1 / 4) * P₂.eval (1 / 4)))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (continuous_id.mul (P₁.continuous.mul P₂.continuous)).tendsto _
    have hr : Tendsto (fun x : ℝ => -(√(1 - 4 * x) / 4 * R.eval x)) (𝓝[<] (1 / 4))
        (𝓝 (-(√(1 - 4 * (1 / 4)) / 4 * R.eval (1 / 4)))) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have hc : Continuous fun x : ℝ => -(√(1 - 4 * x) / 4 * R.eval x) := by
        have := R.continuous
        fun_prop
      exact hc.tendsto _
    have h8 := le_of_tendsto_of_tendsto hl hr hle
    norm_num at h8
    have := mul_pos hp₁ hp₂
    linarith

/-- For `g ≥ 1`, `𝐂_g = X^{2g} Q (1 - 4X)^{-(6g-1)/2}` with `deg Q = g - 1` and `Q(1/4) > 0`; here
`s = (1 - 4X)^{1/2}`. -/
theorem exists_chord_numerator {g : ℕ} (hg : 1 ≤ g) :
    ∃ (Q : ℚ[X]) (s : ℚ⟦X⟧), Q.natDegree = g - 1 ∧ 0 < Q.eval (1 / 4) ∧
      s ^ 2 = 1 - PowerSeries.C 4 * PowerSeries.X ∧ PowerSeries.constantCoeff s = 1 ∧
      chordSeries g * s ^ (6 * g - 1) = PowerSeries.X ^ (2 * g) * (Q : ℚ⟦X⟧) := by
  obtain ⟨Q, h1, -, h2⟩ := exists_chord_polynomial hg
  refine ⟨Q, sqrtSeries, h1, ?_, sqrtSeries_sq, constantCoeff_sqrtSeries, h2⟩
  have h3 := chord_numerator_pos hg h2
  rw [show (1 / 4 : ℝ) = algebraMap ℚ ℝ (1 / 4) by norm_num, Polynomial.eval_map_apply] at h3
  simpa using h3

end Domains.Biology.ComputationalBiology.TopologicalRNAStructures.SingularExpansion.Internal
