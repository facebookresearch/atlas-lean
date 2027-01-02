/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.StarkHeegner.GridZero
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Full row rank on a noncolliding exponential grid

The row indexed by $(\ell,k)$ is the monomial $X^kY^\ell$. Discarding the zero coefficient
polynomials in $X$ permits application of the horizontal-translate zero estimate.
-/

namespace MetaMathlibExt.StarkHeegner

open Polynomial
open scoped Polynomial

private lemma grid_nonzero {K L : ℕ} {ι : Type*} [Fintype ι] (p : Fin L → ℝ[X])
    (hp : ∃ j, p j ≠ 0) (hd : ∀ j, (p j).natDegree ≤ K - 1) (u : ℝ) (hu : 1 < u)
    (x y : ι → ℝ) (hx : Function.Injective x) (hy : ∀ a, y a ≠ 0)
    (s : Fin L → ℝ) (hcard : L * (K - 1) < Fintype.card ι) :
    ∃ (a : ι) (i : Fin L), (∑ j : Fin L,
      (p j).eval (x a + s i) * (u ^ i.val * y a) ^ j.val) ≠ 0 := by
  classical
  let S := {j : Fin L // p j ≠ 0}
  let n := Fintype.card S
  have hn : 0 < n := Fintype.card_pos_iff.mpr (hp.elim (fun j hj ↦ ⟨⟨j, hj⟩⟩))
  have hle : n ≤ L := by simp [n, S]
  let e := (Fintype.equivFin S).symm
  let idx (i : Fin n) : Fin L := (e i).val
  let col (i : Fin n) : Fin L := i.castLE hle
  have hdeg : (∑ i : Fin n, (p (idx i)).natDegree) < Fintype.card ι := by
    apply lt_of_le_of_lt _ hcard
    calc
      _ ≤ ∑ _i : Fin n, (K - 1) := Finset.sum_le_sum (fun i _ ↦ hd (idx i))
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (K - 1) hle
  have hinj : Function.Injective (fun i : Fin n ↦ u ^ (idx i).val) :=
    (pow_right_strictMono₀ hu).injective.comp (Fin.val_injective.comp (Subtype.val_injective.comp
      e.injective))
  obtain ⟨a, i, h⟩ := translated_grid_nonzero hn (fun j ↦ p (idx j)) (fun j ↦ (e j).prop)
    (fun j ↦ u ^ (idx j).val) hinj (fun j ↦ pow_ne_zero _ (zero_lt_one.trans hu).ne')
    (fun i ↦ s (col i)) x hx (fun a j ↦ y a ^ (idx j).val) (fun a j ↦ pow_ne_zero _ (hy a)) hdeg
  refine ⟨a, col i, ?_⟩
  let f (j : Fin L) := (p j).eval (x a + s (col i)) * (u ^ (col i).val * y a) ^ j.val
  have hsum : (∑ j : Fin n, f (idx j)) = ∑ j : Fin L, f j := by
    rw [show (∑ j : Fin n, f (idx j)) = _ from e.sum_comp (fun j : S ↦ f j.val),
      ← Fintype.sum_subtype_add_sum_subtype (fun j ↦ p j ≠ 0) f]
    have hz : (∑ j : {j : Fin L // ¬p j ≠ 0}, f j.val) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      simp [f, not_ne_iff.mp j.prop]
    rw [hz, add_zero]
  change (∑ j, f j) ≠ 0
  rw [← hsum]
  convert h using 2 with j
  simp only [f, col, Fin.val_castLE, mul_pow, ← pow_mul]
  rw [Nat.mul_comm i.val (idx j).val]
  ring

/-- **Full rank of the translated logarithm grid.** Let $u>1$ and let $(x_a,y_a)$ have pairwise
distinct $x_a$ and nonzero $y_a$, with more than $L(K-1)$ points. For shifts $s_i$ indexed by
$0\le i<L$, evaluation of the $KL$ monomials $X^kY^\ell$ on $(x_a+s_i,u^iy_a)$ gives
linearly independent rows. No approximation hypothesis on the logarithms is used.

Source: [OpenMaths, *Two logarithms I: interpolation determinants*
(§§3, 6, (6.5) and (6.13))][openmaths2026twologsi]. -/
public theorem interpolation_grid_rank {K L : ℕ} {ι : Type*} [Fintype ι] (u : ℝ) (hu : 1 < u)
    (x y : ι → ℝ) (hx : Function.Injective x) (hy : ∀ a, y a ≠ 0) (s : Fin L → ℝ)
    (hcard : L * (K - 1) < Fintype.card ι) :
    LinearIndependent ℝ (fun e : Fin L × Fin K ↦ fun z : ι × Fin L ↦
      (x z.1 + s z.2) ^ e.2.val * (u ^ z.2.val * y z.1) ^ e.1.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg e
  let p (j : Fin L) : ℝ[X] := ∑ t : Fin K, monomial t.val (g (j, t))
  have heval (j : Fin L) (v : ℝ) : (p j).eval v = ∑ t : Fin K, g (j, t) * v ^ t.val := by
    simp [p, eval_finsetSum, eval_monomial]
  have hd (j : Fin L) : (p j).natDegree ≤ K - 1 := natDegree_sum_le_of_forall_le _ _ fun t _ ↦
    (natDegree_monomial_le _).trans (by omega)
  by_contra he
  have hp : ∃ j, p j ≠ 0 := by
    refine ⟨e.1, fun h ↦ he ?_⟩
    have hz := congrArg (fun f : ℝ[X] ↦ f.coeff e.2.val) h
    simpa [p, finsetSum_coeff, Finsupp.single_apply, Fin.val_inj] using hz
  obtain ⟨a, i, h⟩ := grid_nonzero p hp hd u hu x y hx hy s hcard
  apply h
  have hsum := congrFun hg (a, i)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Fintype.sum_prod_type] at hsum
  simp_rw [heval, Finset.sum_mul]
  simpa only [mul_assoc] using hsum

end MetaMathlibExt.StarkHeegner
