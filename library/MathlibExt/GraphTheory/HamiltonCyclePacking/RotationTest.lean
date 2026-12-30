/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.BoosterFamily
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance

import Mathlib.Tactic

/-!
# Closing pairs for a family of sparse rotation graphs
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n : ℕ}

/-- Data for a closing step on one permutation, with the pairs previously used in this step. -/
structure RotationTest (n : ℕ) where
  σ : Equiv.Perm (Fin n)
  X : Finset (Fin n)
  U : Finset (Fin n)
  Ds : Finset (Fin n)
  Z : Finset (Sym2 (Fin n))
  l : ℕ

open Classical in
/-- All pairs which close the current path or increase its score. -/
noncomputable def RotationTest.help (w : RotationTest n) (Q : Finset (Sym2 (Fin n))) :
    Finset (Sym2 (Fin n)) :=
  let B := fun x y => s(x, y) ∈ Q
  let A := {v | v ∉ w.X}
  (completeBoard n).filter fun e =>
    ClosedBy w.σ B A w.U w.Ds (insert e w.Z) ∨
      ∃ P, CyclePath w.σ B (fun x y => s(x, y) ∈ insert e w.Z) A w.U w.Ds P ∧
        w.l < #{x ∈ w.Ds | x ∈ P}

/-- The permutation and the closing pairs already used lie in `G`. -/
def RotationTest.On (w : RotationTest n) (G : Finset (Sym2 (Fin n))) : Prop :=
  (∀ x, s(x, w.σ x) ∈ G) ∧ w.Z ⊆ G ∧ #w.Z ≤ n ∧ w.l ≤ n

/-- All large sets of helpful pairs for sparse rotation graphs meet `E` often. -/
def HitsTests (G Ea E : Finset (Sym2 (Fin n))) (t b z : ℝ) : Prop :=
  ∀ w : RotationTest n, w.On G → ∀ Q ⊆ Ea, (#Q : ℝ) ≤ t →
    b ≤ #(w.help Q) → z ≤ #(w.help Q ∩ E)

/-- Growth and expansion conditions for a rotation graph on a set of pivots. -/
structure Rotator (X U : Finset (Fin n)) (Q : Finset (Sym2 (Fin n))) (b : ℝ) : Prop where
  numbers : ∃ (β τ : ℝ) (M μ m h : ℕ), 0 ≤ β ∧ 0 ≤ τ ∧
    UpperPairs (fun x y => s(x, y) ∈ Q) β τ ∧
    (∀ v ∉ X, m + 2 ≤ #{p ∈ U | s(v, p) ∈ Q}) ∧ 5 * β * M + 6 * τ < m ∧
    (∀ H : Finset (Fin n), M < #H → (∀ v ∈ H, v ∉ X) →
      #U ≤ #{p ∈ U | ∃ a ∈ H, s(a, p) ∈ Q} + μ) ∧ β * μ + 2 * τ < m ∧
    3 * h + 2 * μ + 2 ≤ #U ∧ 2 * b ≤ (h : ℝ) * h

open Classical in
/-- Under the test, loss, permutation and rotator assumptions, at most `#Ds` unused pairs from `E`
suffice to close the permutation. -/
theorem HitsTests.close {G Ea E T Q : Finset (Sym2 (Fin n))} {t b z : ℝ}
    (h : HitsTests G Ea E t b z) (hn : 0 < n) (hE : E ⊆ G) (hT : (#(E ∩ T) : ℝ) < z)
    {σ : Equiv.Perm (Fin n)} {X U Ds : Finset (Fin n)} (hG : ∀ x, s(x, σ x) ∈ G)
    (hσ : ∀ x, σ x ≠ x) (hUA : ∀ p ∈ U, p ∉ X ∧ σ p ∉ X ∧ σ⁻¹ p ∉ X)
    (hDs : ∀ v, ∃ x ∈ Ds, σ.SameCycle v x) (hDA : ∀ x ∈ Ds, x ∉ X ∧ σ x ∉ X)
    (hQ : Q ⊆ Ea) (ht : (#Q : ℝ) ≤ t) (hrot : Rotator X U Q b) :
    ∃ Z ⊆ E \ T, #Z ≤ #Ds ∧ ClosedBy σ (fun x y => s(x, y) ∈ Q) {v | v ∉ X} U Ds Z := by
  obtain ⟨β, τ, M, μ, m, k, hβ, hτ, hup, hdeg, hm, hbig, hmc, hh, hb⟩ := hrot.numbers
  let B := fun x y => s(x, y) ∈ Q
  let A := {v | v ∉ X}
  let Path := fun (Z : Finset (Sym2 (Fin n))) =>
    CyclePath σ B (fun x y => s(x, y) ∈ Z) A U Ds
  let scores := {l : ℕ | ∃ Z ⊆ E \ T, #Z < l ∧ ∃ P, Path Z P ∧ #{x ∈ Ds | x ∈ P} = l}
  have upper : ∀ l ∈ scores, l ≤ #Ds := by
    rintro l ⟨Z, -, -, P, -, rfl⟩
    exact card_filter_le _ _
  have ne : scores.Nonempty := by
    obtain ⟨x, hx, -⟩ := hDs ⟨0, hn⟩
    obtain ⟨P, hp⟩ := exists_cyclePath (Q := B) (Qc := fun x y => s(x, y) ∈ (∅ : Finset _))
      (A := A) (U := U) hσ (hDA x hx).1 (hDA x hx).2 hx
    refine ⟨_, ∅, empty_subset _, ?_, P, hp, rfl⟩
    have := hp.count
    rw [card_empty]; omega
  have bd : BddAbove scores := ⟨#Ds, fun l hl => upper l hl⟩
  set l := sSup scores with hl
  have hlmem := Nat.sSup_mem ne bd
  have hlD : l ≤ #Ds := upper _ hlmem
  obtain ⟨Z, hz, hz', P, hp, hlp⟩ := hlmem
  have hnD : #Ds ≤ n := by simpa using card_le_univ Ds
  have hmax : ∀ P', Path Z P' → #{x ∈ Ds | x ∈ P'} ≤ l := by
    intro P' hp'
    by_contra! hb'
    exact hb'.not_ge (le_csSup bd ⟨Z, hz, by omega, P', hp', rfl⟩)
  obtain ⟨F, hF, hF'⟩ := exists_boosters (Q := B) (A := A) (U := U) (Ds := Ds)
    (M := M) (μ := μ) (m := m) (j := M) (h := k) (Z := Z) (l := l)
    hup hβ hτ hσ (fun p hx => hUA p hx) hDs (fun x hx => hDA x hx)
    (fun v hv => by convert hdeg v hv) Nat.lt_two_pow_self hm
      (fun H h1 h2 => by convert hbig H h1 h2)
    hmc hh hp hlp hmax
  let w : RotationTest n := ⟨σ, X, U, Ds, Z, l⟩
  have hw : w.On G := ⟨hG, hz.trans (sdiff_subset.trans hE), by change #Z ≤ n; omega,
    hlD.trans hnD⟩
  have hsub : F ⊆ w.help Q := by
    intro e he
    refine mem_filter.mpr ⟨?_, (hF' e he).2.2⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
    exact mem_completeBoard.mpr (by simpa using (hF' _ he).1)
  have hwc : b ≤ #(w.help Q) := by
    have hk : (k : ℝ) * k ≤ 2 * #(w.help Q) := by
      exact_mod_cast hF.trans (Nat.mul_le_mul_left 2 (card_le_card hsub))
    linarith
  have hlt : #(E ∩ T) < #(w.help Q ∩ E) := Nat.cast_lt.mp (hT.trans_le (h w hw Q hQ ht hwc))
  obtain ⟨e, he, he'⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hhelp, heE⟩ := mem_inter.mp he
  have hin : insert e Z ⊆ E \ T := insert_subset
    (mem_sdiff.mpr ⟨heE, fun h' => he' (mem_inter.mpr ⟨heE, h'⟩)⟩) hz
  have hzc : #(insert e Z) ≤ l := (card_insert_le _ _).trans (by omega)
  rcases (mem_filter.mp hhelp).2 with hcl | ⟨P', hp', hgt⟩
  · exact ⟨_, hin, hzc.trans hlD, hcl⟩
  · exact False.elim (hgt.not_ge (le_csSup bd ⟨_, hin, hzc.trans_lt hgt, P', hp', rfl⟩))

end MathlibExt.GraphTheory.HamiltonCyclePacking
