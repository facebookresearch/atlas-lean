/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.TorusCollapse.ShortShifts
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Linarith

/-!
# Short representatives of residue classes

For `0 < ε ≤ r / 800` and `0 < r ≤ 1 / 100`, every nonzero linear
form modulo three detects a shift of displacement at most `6 * r`
at any given height in the interval.
Thus short shifts span modulo three. Use a basis among their
residues and lift its coefficients to zero, one, or two.
-/

namespace MathlibExt.Geometry.TorusCollapse.Axis

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "D(" n ")" => Fin n → ℤ

variable {n : ℕ} {l ε : ℝ} (A : Axis n l ε)

local notation "F(" n ")" => Fin n → ZMod 3

/-- Coordinatewise reduction modulo three of an integer vector. -/
@[expose] public def reduce : (D(n)) →+ (F(n)) where
  toFun k := fun i => k i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

private theorem onto : Function.Surjective (reduce (n := n)) := by
  intro v
  refine ⟨fun i => (v i).val, ?_⟩
  ext i
  simp [reduce]

/-- Displacement under repeated addition is bounded by the number
of copies times the displacement of one copy. -/
public theorem nsmul_le (t : ℝ) (k : D(n)) (m : ℕ) :
    A.displacement t (m • k) ≤ m * A.displacement t k := by
  induction m with
  | zero => simp [displacement, A.G.distance_self]
  | succ m ih =>
    rw [succ_nsmul, Nat.cast_succ]
    exact (A.add_le _ _ _).trans (by linarith)

private theorem sum_le {ι : Type*} (t : ℝ) (u : ι → D(n)) (s : Finset ι) :
    A.displacement t (∑ i ∈ s, u i) ≤ ∑ i ∈ s, A.displacement t (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [displacement, A.G.distance_self]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (A.add_le _ _ _).trans (add_le_add le_rfl ih)

private theorem lift_basis {ι : Type*} [Finite ι] (b : Module.Basis ι (ZMod 3) (F(n)))
    {r t : ℝ} (hb : ∀ i, ∃ k, A.displacement t k ≤ 6 * r ∧ reduce k = b i) (v : F(n)) :
    ∃ k, reduce k = v ∧ A.displacement t k ≤ n * (12 * r) := by
  let := Fintype.ofFinite ι
  choose u hu hv using hb
  let f := fun i => (b.repr v i).val • u i
  refine ⟨∑ i, f i, ?_, (A.sum_le t f _).trans ?_⟩
  · rw [map_sum, ← b.sum_repr v]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, map_nsmul, hv, ← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_zmod_val]
  have hc := Module.finrank_eq_card_basis b
  rw [Module.finrank_pi, Fintype.card_fin] at hc
  conv_rhs => rw [hc, ← nsmul_eq_mul, ← Finset.card_univ]
  apply Finset.sum_le_card_nsmul
  intro i _
  have hval : ((b.repr v i).val : ℝ) ≤ 2 := by
    exact_mod_cast Nat.le_of_lt_succ (ZMod.val_lt _)
  exact (A.nsmul_le t (u i) _).trans (by
    nlinarith only [hu i, mul_le_mul_of_nonneg_right hval
      (show 0 ≤ A.displacement t (u i) from A.G.distance_nonneg _ _)])

/-- At every height in the interval, each residue class has a lift
moving the section point by at most `n * (12 * r)` if `0 < ε ≤ r / 800`
and `0 < r ≤ 1 / 100`. -/
public theorem representative {r t : ℝ} (he : 0 < ε) (he' : ε ≤ r / 800)
    (hr : 0 < r) (hr' : r ≤ 1 / 100) (ht : t ∈ Set.Icc 0 l) (v : F(n)) :
    ∃ k, reduce k = v ∧ A.displacement t k ≤ n * (12 * r) := by
  classical
  let S := reduce '' {k | A.displacement t k ≤ 6 * r}
  have hs : ⊤ ≤ Submodule.span (ZMod 3) S := by
    by_contra h
    obtain ⟨φ, hφ, hker⟩ :=
      Submodule.exists_le_ker_of_lt_top _ (lt_of_le_not_ge le_top h)
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.mp hφ
    obtain ⟨j, hj⟩ := onto w
    let χ := φ.toAddMonoidHom.comp reduce
    have hj' : χ j ≠ 0 := by
      change φ (reduce j) ≠ 0
      rwa [hj]
    obtain ⟨k, hk, hd⟩ := A.short χ ⟨j, hj'⟩ he he' hr hr' ht
    exact hk (hker (Submodule.subset_span (show reduce k ∈ S from ⟨k, hd, rfl⟩)))
  exact A.lift_basis (Module.Basis.ofSpan hs)
    (fun i => Module.Basis.ofSpan_subset hs (Set.mem_range_self i)) v

end MathlibExt.Geometry.TorusCollapse.Axis
