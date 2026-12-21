/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.ParkingRepresentatives
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FinCases

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph SimpleGraph.EdgeIndexedMultigraph.Sandpile
open Finset Matrix

-- Two edges 0–1, one edge 1–2, three edges 2–0. The sink is 0.
private def pairedEnds (i : Fin 6) : Sym2 (Fin 3) :=
  if i < 2 then s(0, 1) else if i = 2 then s(1, 2) else s(2, 0)
private def G : EdgeIndexedMultigraph (Fin 3) (Fin 6) := ⟨pairedEnds, by decide +kernel⟩
private lemma conn : G.underlying.Connected := by
  have eq : G.underlying = ⊤ := by
    ext i j; rw [underlying_adj]; change (∃ e, pairedEnds e = s(i, j)) ↔ i ≠ j
    decide +revert +kernel
  rw [eq]; exact connected_top
private abbrev U := NonSink (0 : Fin 3)
private def pair (x y : ℤ) (i : U) := if i.val = 1 then x else y
private def B : Matrix U U ℤ := of fun i j =>
  if i = j then (if i.val = 1 then 3 else 4) else -1
private lemma matrix_eq : G.firingMatrix 0 = B := by
  ext i j; simp only [firingMatrix, Matrix.sub_apply, of_apply, B,
    G.degree_eq_sink_add_degreeWithin 0 i, diagonal_apply]
  decide +revert +kernel

-- Exactly the positive 3-by-4 box except its top corner is parking. In particular
-- stability bounds alone fail; at (3, 4) the whole non-sink set can fire together.
private lemma parking_pair (x y : ℤ) : G.IsParking 0 (pair x y) ↔
    (0 < x ∧ x ≤ 3) ∧ (0 < y ∧ y ≤ 4) ∧ (x ≤ 2 ∨ y ≤ 3) := by
  let a : U := ⟨1, by decide⟩; let b : U := ⟨2, by decide⟩
  have sets : ∀ S : Finset U, S.Nonempty → S = {a} ∨ S = {b} ∨ S = univ := by decide +kernel
  have every : ∀ i : U, i = a ∨ i = b := by decide
  have aa : G.degreeOutside 0 univ {a} a = 3 := by decide
  have bb : G.degreeOutside 0 univ {b} b = 4 := by decide
  have ua : G.degreeOutside 0 univ univ a = 2 := by decide
  have ub : G.degreeOutside 0 univ univ b = 3 := by decide
  have pa : pair x y a = x := rfl; have pb : pair x y b = y := rfl
  constructor
  · intro p
    obtain ⟨i, hi, hx⟩ := p.2 {a} (singleton_nonempty _) (subset_univ _)
    obtain rfl := mem_singleton.mp hi
    obtain ⟨j, hj, hy⟩ := p.2 {b} (singleton_nonempty _) (subset_univ _)
    obtain rfl := mem_singleton.mp hj
    obtain ⟨k, _, h⟩ := p.2 univ ⟨a, mem_univ _⟩ (subset_refl _)
    rw [pa, aa] at hx; rw [pb, bb] at hy
    refine ⟨⟨pa ▸ p.1 a (mem_univ _), hx⟩, ⟨pb ▸ p.1 b (mem_univ _), hy⟩, ?_⟩
    rcases every k with rfl | rfl
    · exact .inl (by rw [pa, ua] at h; omega)
    · exact .inr (by rw [pb, ub] at h; omega)
  · rintro ⟨⟨px, hx⟩, ⟨py, hy⟩, either⟩; constructor
    · intro i _; rcases every i with rfl | rfl <;> assumption
    · intro S non _; rcases sets S non with rfl | rfl | rfl
      · exact ⟨a, mem_singleton_self _, by simpa [pa, aa] using hx⟩
      · exact ⟨b, mem_singleton_self _, by simpa [pb, bb] using hy⟩
      · exact either.elim (fun le => ⟨a, mem_univ _, by simpa [pa, ua] using le⟩)
          (fun le => ⟨b, mem_univ _, by simpa [pb, ub] using le⟩)

example : Nat.card {p : U → ℤ // G.IsParking 0 p} = 11 ∧
    Nat.card {c : NonSink (2 : Fin 3) → ℤ // IsRecurrent G 2 c} = 11 := by
  have det : (G.firingMatrix 0).det = 11 := by
    rw [matrix_eq, ← det_submatrix_equiv_self (finSuccAboveEquiv (0 : Fin 3)), det_fin_two]; decide
  obtain ⟨pa, re⟩ := G.parking_recurrent_card 0 conn
  rw [det] at pa re; exact ⟨pa, (G.parking_card_change_sink 0 conn 2).2.symm.trans re⟩

-- Arbitrary inputs are allowed: this one needs a negative script component.
-- The unique parking representative of (-4, 10) is (1, 1), using (-1, 2).
example : ∀ z : U → ℤ, G.IsParking 0 (pair (-4) 10 - G.firingMatrix 0 *ᵥ z) ↔ z = pair (-1) 2 := by
  have calc_eq : pair (-4) 10 - G.firingMatrix 0 *ᵥ pair (-1) 2 = pair 1 1 := by
    rw [matrix_eq]; decide +kernel
  have valid : G.IsParking 0 (pair (-4) 10 - G.firingMatrix 0 *ᵥ pair (-1) 2) := by
    rw [calc_eq, parking_pair]; decide
  obtain ⟨_, _, only⟩ := G.existsUnique_parking_script 0 conn (pair (-4) 10)
  intro z; exact ⟨fun h => (only z h).trans (only _ valid).symm, fun e => e ▸ valid⟩

-- The configuration (3, 4) cannot legally fire either single vertex, but it can
-- legally fire both together. The residual (1, 1) is the unique parking endpoint.
example : ¬G.IsParking 0 (pair 3 4) ∧ G.ParkingStep 0 (pair 3 4) (pair 1 1) ∧
    ∀ q, Relation.ReflTransGen (G.ParkingStep 0) (pair 3 4) q → G.IsParking 0 q → q = pair 1 1 := by
  have step : G.ParkingStep 0 (pair 3 4) (pair 1 1) := by
    refine ⟨by decide, by decide, univ, ⟨⟨1, by decide⟩, mem_univ _⟩, ?_⟩
    rw [matrix_eq]; decide +kernel
  have one := (parking_pair 1 1).mpr (by decide)
  obtain ⟨_, _, only⟩ := G.parking_normal_form 0 conn (pair 3 4) (by decide)
  exact ⟨fun h => (by decide : ¬((0 < (3 : ℤ) ∧ (3 : ℤ) ≤ 3) ∧
    (0 < (4 : ℤ) ∧ (4 : ℤ) ≤ 4) ∧ ((3 : ℤ) ≤ 2 ∨ (4 : ℤ) ≤ 3))) ((parking_pair 3 4).mp h),
    step, fun q r hq => (only q ⟨r, hq⟩).trans (only _ ⟨.single step, one⟩).symm⟩

-- Two choices of a *single* fire are legal here. Taking them in either order
-- joins at the same positive parking representative. The integral energy drops
-- from 16²+15² to 5²+4²; the shift by one affects both numbers.
private lemma stepOne (x y a b : ℤ) (v : U) (hp : ∀ i, 0 < pair x y i)
    (hq : ∀ i, 0 < pair a b i) (eq : pair a b = pair x y - B *ᵥ (Pi.single v 1)) :
    G.ParkingStep 0 (pair x y) (pair a b) := by
  refine ⟨hp, hq,{v}, singleton_nonempty _, ?_⟩; rw [matrix_eq, eq]
  congr 2; funext i; simp [Pi.single_apply, eq_comm]

example : let p := pair 4 5; let q := pair 2 2
    (G.ParkingStep 0 p (pair 1 6) ∧ G.ParkingStep 0 (pair 1 6) q) ∧
    (G.ParkingStep 0 p (pair 5 1) ∧ G.ParkingStep 0 (pair 5 1) q) ∧
    G.IsParking 0 q ∧ G.parkingEnergy 0 p = 481 ∧ G.parkingEnergy 0 q = 41 := by
  let a : U := ⟨1, by decide⟩; let b : U := ⟨2, by decide⟩
  refine ⟨⟨stepOne _ _ _ _ a (by decide) (by decide) (by decide),
    stepOne _ _ _ _ b (by decide) (by decide) (by decide)⟩,
    ⟨stepOne _ _ _ _ b (by decide) (by decide) (by decide),
    stepOne _ _ _ _ a (by decide) (by decide) (by decide)⟩, (parking_pair ..).mpr (by decide), ?_⟩
  let adj : Matrix U U ℤ := of fun i j => if i = j then (if i.val = 1 then 4 else 3) else 1
  have adjEq : B.adjugate = adj := by
    ext i j
    rw [adjugate_apply, ← det_submatrix_equiv_self (finSuccAboveEquiv (0 : Fin 3)), det_fin_two]
    fin_cases i <;> fin_cases j <;> decide +kernel
  simp only [parkingEnergy, matrix_eq, adjEq]; decide +kernel

-- Connectedness cannot be dropped: an isolated non-sink has no possible
-- positive parking label, and firing it is a legal self-step for positive inputs.
private def emptyGraph : EdgeIndexedMultigraph (Fin 2) (Fin 0) :=
  ⟨Fin.elim0, fun e => Fin.elim0 e⟩

example : (¬ ∃ p, emptyGraph.IsParking 0 p) ∧
    emptyGraph.ParkingStep 0 (fun _ => 1) (fun _ => 1) := by
  let a : NonSink (0 : Fin 2) := ⟨1, by decide⟩
  have none : ∀ i : NonSink (0 : Fin 2), emptyGraph.degree i.val = 0 := by
    intro i; rw [emptyGraph.degree_eq_sink_add_degreeWithin 0 i]; decide +revert +kernel
  refine ⟨?_, ⟨by decide, by decide,{a}, singleton_nonempty _, ?_⟩⟩
  · rintro ⟨p, hp⟩; have pos := hp.1 a (mem_univ _)
    have le := hp.le_degree a; rw [none] at le; omega
  · funext i; simp only [firingMatrix, sub_mulVec, Pi.sub_apply, mulVec_diagonal, none,
      Nat.cast_zero, zero_mul]
    decide +revert +kernel
