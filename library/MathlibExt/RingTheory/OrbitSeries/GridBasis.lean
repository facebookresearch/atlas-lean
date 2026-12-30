/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OrbitSeries.HyperplaneAction
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring

/-!
# A box of monomials

Use one power relation per variable to close a bounded span under multiplication.
For a square family of substitution columns, spanning already implies nonsingularity:
a full-rank matrix of columns factors through the proposed family.
-/

@[expose] public noncomputable section

namespace MathlibExt.OrbitSeries

section Box

variable {ι A R : Type*} [Fintype ι] [CommRing A] [CommRing R] [Algebra R A]

/-- The product with exponent `e i` in coordinate `i`, bounded by `m i` exclusively. -/
def boxProduct (m : ι → ℕ) (x : ι → A) (e : ∀ i, Fin (m i)) := ∏ i, x i ^ (e i).val

/-- Linear span over `R` of products with all exponents strictly below the indicated bounds. -/
def boxSpan (R : Type*) [CommRing R] [Algebra R A] (m : ι → ℕ) (x : ι → A) :=
  Submodule.span R (Set.range (boxProduct m x))

variable {m : ι → ℕ} {x : ι → A}

/-- Positive bounds include the constant monomial. -/
theorem one_mem_box (R : Type*) [CommRing R] [Algebra R A] (hm : ∀ i, 0 < m i) (x : ι → A) :
    (1 : A) ∈ boxSpan R m x := by
  exact Submodule.subset_span ⟨fun i => ⟨0, hm i⟩, by simp [boxProduct]⟩

private theorem replace_mem (R : Type*) [CommRing R] [Algebra R A] [DecidableEq ι]
    (m : ι → ℕ) (x : ι → A) (e : ∀ i, Fin (m i)) (i : ι) (j : ℕ) (hj : j < m i) :
    (∏ l ∈ Finset.univ.erase i, x l ^ (e l).val) * x i ^ j ∈ boxSpan R m x := by
  refine Submodule.subset_span ⟨Function.update e i ⟨j, hj⟩, ?_⟩
  unfold boxProduct
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.mem_erase.mp hl).1]

/-- Suppose each coordinate at its positive exponent bound is a scalar plus a scalar multiple
of the coordinate, with the latter coefficient zero at bound one. The bounded span is then
closed under multiplication by any coordinate. -/
theorem box_mul (hm : ∀ i, 0 < m i)
    (h : ∀ i, ∃ a b : R, (m i = 1 → b = 0) ∧ x i ^ m i = a • (1 : A) + b • x i)
    {v : A} (hv : v ∈ boxSpan R m x) (i : ι) : v * x i ∈ boxSpan R m x := by
  classical
  unfold boxSpan at hv
  induction hv using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hb
  | mem v hv =>
    obtain ⟨e, rfl⟩ := hv
    unfold boxProduct
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc, ← pow_succ]
    by_cases he : (e i).val + 1 < m i
    · exact replace_mem R m x e i _ he
    obtain ⟨a, b, hb, hr⟩ := h i
    have eq : (e i).val + 1 = m i := by omega
    rw [eq, hr, mul_add, mul_smul_comm, mul_smul_comm]
    apply Submodule.add_mem
    · apply Submodule.smul_mem
      simpa only [pow_zero] using replace_mem R m x e i 0 (hm i)
    · by_cases ho : m i = 1
      · rw [hb ho, zero_smul]; exact Submodule.zero_mem _
      apply Submodule.smul_mem
      simpa only [pow_one] using replace_mem R m x e i 1 (by have := hm i; omega)

/-- The total degree assigned to a product of linear forms with exponents `e`. -/
def boxDegree (m : ι → ℕ) (e : ∀ i, Fin (m i)) : ℕ := ∑ i, (e i).val

/-- The degree sum is half the box cardinality times the sum of `m i - 1` with natural
subtraction. If any width is zero, the box is empty and both sides vanish. -/
theorem box_degree_sum [DecidableEq ι] (m : ι → ℕ) :
    (∑ e, (boxDegree m e : ℚ)) = Fintype.card (∀ i, Fin (m i)) *
      (∑ i, ((m i - 1 : ℕ) : ℚ)) / 2 := by
  let flip : Equiv.Perm (∀ i, Fin (m i)) := Equiv.piCongrRight fun _ => Fin.revPerm
  have pair (e : ∀ i, Fin (m i)) :
      (boxDegree m (flip e) : ℚ) + boxDegree m e = ∑ i, ((m i - 1 : ℕ) : ℚ) := by
    rw [← Nat.cast_add, boxDegree, boxDegree, ← Finset.sum_add_distrib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((↑(e i).rev + (e i).val : ℕ) : ℚ) = _
    rw [Fin.val_rev]
    congr 1; omega
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => pair e)
  rw [Finset.sum_add_distrib, Equiv.sum_comp flip (fun e => (boxDegree m e : ℚ)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at he
  rw [← he]; ring

end Box

open MvPolynomial

variable {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin n) (ZMod p))}
local notation "S" => MvPolynomial (Fin n) (ZMod p)

private theorem full_det [Fintype G] [DecidableEq G] {b : G → S}
    (span : columnSpan G ≤ Submodule.span S (Set.range fun j => column G (b j))) :
    (orbitMatrix b).det ≠ 0 := by
  obtain ⟨c, _, _, hc⟩ := exists_orbit_basis G
  have h (i : G) := (Submodule.mem_span_range_iff_exists_fun S).mp
    (span (column_mem G (c i)))
  choose u hu using h
  let B := Matrix.of fun j i => u i j
  have eq : orbitMatrix b * B = orbitMatrix c := by
    apply Matrix.ext
    intro g i
    have e := congrFun (hu i) g
    rw [Finset.sum_apply] at e
    rw [Matrix.mul_apply]
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans e
  intro hz
  exact hc (by rw [← eq, Matrix.det_mul, hz, zero_mul])

/-- Suppose a family indexed by `ι` of homogeneous inputs of degrees `d` has substitution
columns spanning all columns over the prime-field polynomial ring. If `ι` has as many
elements as `G`, there exists a frame `c` with `c.rows = columnSpan G` and the same sum
of degrees as the given family. -/
theorem frame_of_span [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]
    (u : ι → S) (d : ι → ℕ) (hd : ∀ i, (u i).IsHomogeneous (d i))
    (hc : Fintype.card G = Fintype.card ι)
    (span : columnSpan G ≤ Submodule.span S (Set.range fun i => column G (u i))) :
    ∃ c : Frame G, c.rows = columnSpan G ∧ ∑ j, (c.d j : ℚ) = ∑ i, (d i : ℚ) := by
  let e := Fintype.equivOfCardEq hc
  let b := u ∘ e
  have eq : Set.range (fun j => column G (b j)) = Set.range (fun i => column G (u i)) := by
    ext v
    exact ⟨by rintro ⟨j, rfl⟩; exact ⟨e j, rfl⟩,
      by rintro ⟨i, rfl⟩; exact ⟨e.symm i, by simp [b]⟩⟩
  rw [← eq] at span
  let c : Frame G := ⟨b, d ∘ e, fun j => hd (e j), full_det span⟩
  refine ⟨c, le_antisymm ?_ span, Equiv.sum_comp e (fun i => (d i : ℚ))⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact column_mem _ _

end MathlibExt.OrbitSeries
