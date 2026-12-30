/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.AlgebraicGeometry.SecantConjecture.DisjointArcs
import MathlibExt.AlgebraicGeometry.SecantConjecture.JointEigenvector
import MathlibExt.AlgebraicGeometry.SecantConjecture.RealSpan
import MathlibExt.AlgebraicGeometry.SecantConjecture.VanishingBlock

/-!
# Subspaces meeting separated secant subspaces are real

Let `m, p > 0`, and let `x j`, for `j < m * p`, be families of `p` distinct real numbers contained
in pairwise disjoint subsets of `ℝ`, each of which is order-connected or has an order-connected
complement. Every complex subspace of dimension `m` of `ℂ^(m + p)` which contains, for each `j`, a
nonzero combination of the vectors `(1, x, x², …)` with `x = x j k`, is stable under
coordinatewise complex conjugation (`conj_mem_of_meets_secants`).
-/

noncomputable section

open Polynomial Matrix

namespace SecantConjecture

local notation "Wr" => MetaMathlibExt.polynomialWronskian

/-- A subspace of codimension `p` of `ℂ^(m + p)` is defined by the coefficients of `p` linearly
independent polynomials. -/
lemma exists_annihilator_polynomials {m p : ℕ} (Y : Submodule ℂ (Fin (m + p) → ℂ))
    (hY : Module.finrank ℂ Y = m) :
    ∃ f : Fin p → ℂ[X], LinearIndependent ℂ f ∧ (∀ a, (f a).natDegree < m + p) ∧
      ∀ v, v ∈ Y ↔ ∀ a, ∑ i : Fin (m + p), (f a).coeff i * v i = 0 := by
  classical
  have hq : Module.finrank ℂ ((Fin (m + p) → ℂ) ⧸ Y) = Module.finrank ℂ (Fin p → ℂ) := by
    have := Submodule.finrank_quotient_add_finrank Y
    rw [hY, Module.finrank_fin_fun] at this
    rw [Module.finrank_fin_fun]; omega
  set e := LinearEquiv.ofFinrankEq _ _ hq with he
  set π : (Fin (m + p) → ℂ) →ₗ[ℂ] (Fin p → ℂ) := e.toLinearMap ∘ₗ Y.mkQ with hπ
  have hsurj : Function.Surjective π := e.surjective.comp Y.mkQ_surjective
  have hker : ∀ v, v ∈ Y ↔ π v = 0 := by
    intro v
    rw [hπ, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  set f : Fin p → ℂ[X] := fun a =>
    ∑ i : Fin (m + p), C (π (fun j => if i = j then 1 else 0) a) * X ^ (i : ℕ) with hf
  have hco : ∀ a (i : Fin (m + p)), (f a).coeff i = π (fun j => if i = j then 1 else 0) a := by
    intro a i
    simp only [hf, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; rw [ite_eq_right (fun h => hb (Fin.ext h.symm))]
    · simp
  have hval : ∀ a v, ∑ i : Fin (m + p), (f a).coeff i * v i = π v a := by
    intro a v
    rw [LinearMap.pi_apply_eq_sum_univ π v, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hco, Pi.smul_apply, smul_eq_mul, mul_comm]
  refine ⟨f, ?_, fun a => ?_, fun v => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc a
    obtain ⟨v, hv⟩ := hsurj (Pi.single a 1)
    have h1 : ∑ b, c b * π v b = 0 := by
      have h2 : ∀ i : Fin (m + p), ∑ b, c b * (f b).coeff i = 0 := by
        intro i
        have := congrArg (fun P : ℂ[X] => P.coeff i) hc
        simpa [finsetSum_coeff] using this
      simp only [← hval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← zero_mul (v i), ← h2 i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hv] at h1
    simpa [Pi.single_apply] using h1
  · have h1 : 0 < m + p := by have := a.isLt; omega
    have h2 : (f a).natDegree ≤ m + p - 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (natDegree_C_mul_X_pow_le _ _).trans (by have := i.isLt; omega)
    omega
  · rw [hker]
    simp only [hval]
    exact funext_iff

/-- **All the roots of the Wronskian are real** if it is nonzero, `p` and `m * p` are positive, the
`f a` have degree less than `m + p`, and the evaluation determinant vanishes at each of `m * p`
blocks of `p` distinct real points, contained in pairwise disjoint subsets of `ℝ`, each of which is
order-connected or has an order-connected complement. -/
theorem wronskian_roots_real {m p : ℕ} (hp : 0 < p) (hmp : 0 < m * p) (f : Fin p → ℂ[X])
    (hf : ∀ a, (f a).natDegree < m + p) (hW : Wr f ≠ 0) (x : Fin (m * p) → Fin p → ℝ)
    (hx : ∀ j, Function.Injective (x j)) (I : Fin (m * p) → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected ∨ (I j)ᶜ.OrdConnected)
    (hd : Pairwise (Function.onFun Disjoint I)) (hxI : ∀ j k, x j k ∈ I j)
    (h0 : ∀ j, (Matrix.of fun a b => (f a).eval (x j b : ℂ)).det = 0) :
    ∀ r : ℂ, (Wr f).eval r = 0 → r.im = 0 := by
  obtain ⟨n, z, hz⟩ : ∃ n, ∃ z : Fin n → ℂ, Wr f = C (Wr f).leadingCoeff * ∏ j, (X + C (z j)) :=
    ⟨_, exists_eq_prod_X_add_C (Wr f) rfl⟩
  set ζ : Fin n → ℂ := fun j => -z j with hζ
  have hWζ : Wr f = C (Wr f).leadingCoeff * ∏ j, (X - C (ζ j)) := by
    simpa [hζ, sub_neg_eq_add] using hz
  have hlc : (Wr f).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hW
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  obtain ⟨l, r, l', r', ε, h1, h2, h3, h4⟩ := exists_disjoint_arcs x I hI hd hxI
    (Set.range fun j => (ζ j).re) (Set.finite_range _)
  have hl : ∀ i j, ζ j ≠ l i := fun i j h => (h2 i).1 ⟨j, by simp [h]⟩
  have hr : ∀ i j, ζ j ≠ r i := fun i j h => (h2 i).2 ⟨j, by simp [h]⟩
  have hblock := fun i => pi_le_sum_abs_arg hp f hf ζ _ hlc hWζ (l i) (r i) (ε i)
    (by rcases (h1 i).2.2 with h | h
        · exact Or.inl h.1
        · exact Or.inr h.1)
    (by obtain ⟨ha, hb, h | h⟩ := h1 i <;> rw [h.1] <;> nlinarith [h.2]) (hl i) (hr i) (x i) (hx i)
    (h3 i) (h0 i)
  -- angles at one root
  have hang : ∀ i j, |((ε i : ℂ) * (l i - ζ j) / (r i - ζ j)).arg| =
      arcAngle (ζ j) (r i) - arcAngle (ζ j) (l i) + if ε i = -1 then Real.pi else 0 := by
    intro i j
    refine abs_arg_eq_arcAngle_sub (l i) (r i) (ε i) ?_ (ζ j) (hl i j) (hr i j)
    obtain ⟨ha, hb, h | h⟩ := h1 i
    · exact Or.inl h
    · exact Or.inr ⟨h.1, by linarith [h.2]⟩
  have hsum : ∀ j, ∑ i, |((ε i : ℂ) * (l i - ζ j) / (r i - ζ j)).arg| ≤ Real.pi := by
    intro j
    refine le_trans (Finset.sum_le_sum fun i _ => ?_)
        (h4 (arcAngle (ζ j)) (arcAngle_mono _) (arcAngle_bound _))
    rw [hang]
    have e1 := arcAngle_mono (ζ j) (h1 i).1.le
    have e2 := arcAngle_mono (ζ j) (h1 i).2.1.le
    linarith
  have hsum' : ∀ j, (ζ j).im ≠ 0 →
      ∑ i, |((ε i : ℂ) * (l i - ζ j) / (r i - ζ j)).arg| < Real.pi := by
    intro j hj
    refine lt_of_lt_of_le
      (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hmp⟩, Finset.mem_univ _⟩ fun i _ => ?_)
      (h4 (arcAngle (ζ j)) (arcAngle_mono _) (arcAngle_bound _))
    rw [hang]
    have e1 := arcAngle_strictMono hj (h1 i).1
    have e2 := arcAngle_strictMono hj (h1 i).2.1
    linarith
  have hsumε : ∑ i, |((ε i : ℝ) : ℂ).arg| ≤ Real.pi := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (h4 (fun _ => 0) (fun _ _ _ => le_rfl)
      (fun _ => ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩))
    rcases (h1 i).2.2 with h | h
    · rw [h.1]; simp; split_ifs <;> linarith [Real.pi_pos]
    · rw [h.1]; simp [abs_of_pos Real.pi_pos]
  have hnm : n ≤ m * p := (hblock ⟨0, hmp⟩).1
  -- count
  have htotal : (m * p : ℕ) * Real.pi ≤
      ∑ j, ∑ i, |((ε i : ℂ) * (l i - ζ j) / (r i - ζ j)).arg| + (m * p - n : ℕ) * Real.pi := by
    calc ((m * p : ℕ) : ℝ) * Real.pi = ∑ _i : Fin (m * p), Real.pi := by simp
      _ ≤ ∑ i, (∑ j, |((ε i : ℂ) * (l i - ζ j) / (r i - ζ j)).arg| +
            (m * p - n : ℕ) * |((ε i : ℝ) : ℂ).arg|) := Finset.sum_le_sum fun i _ => (hblock i).2
      _ = ∑ j, ∑ i, |((ε i : ℂ) * (l i - ζ j) / (r i - ζ j)).arg| +
            (m * p - n : ℕ) * ∑ i, |((ε i : ℝ) : ℂ).arg| := by
          rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hreal : ∀ j, (ζ j).im = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨j₀, hj₀⟩ := hcon
    have h5 : ∑ j, ∑ i, |((ε i : ℂ) * (l i - ζ j) / (r i - ζ j)).arg| < ∑ _j : Fin n, Real.pi :=
      Finset.sum_lt_sum (fun j _ => hsum j) ⟨j₀, Finset.mem_univ _, hsum' j₀ hj₀⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
    have h6 : ((m * p : ℕ) : ℝ) = (n : ℝ) + ((m * p - n : ℕ) : ℝ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hnm]
    rw [h6] at htotal
    linarith
  intro t ht
  rw [hWζ, eval_mul, eval_C, eval_prod] at ht
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left hlc)
  have : t = ζ j := by simpa [sub_eq_zero] using hj
  rw [this]; exact hreal j

/-- A subspace `Y` as in the module docstring is stable under coordinatewise conjugation. -/
public theorem conj_mem_of_meets_secants {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (x : Fin (m * p) → Fin p → ℝ) (hx : ∀ j, Function.Injective (x j)) (I : Fin (m * p) → Set ℝ)
    (hI : ∀ j, (I j).OrdConnected ∨ (I j)ᶜ.OrdConnected)
    (hd : Pairwise (Function.onFun Disjoint I)) (hxI : ∀ j k, x j k ∈ I j)
    (Y : Submodule ℂ (Fin (m + p) → ℂ)) (hY : Module.finrank ℂ Y = m)
    (hmeet : ∀ j, Y ⊓ Submodule.span ℂ (Set.range fun k => fun i : Fin (m + p) =>
      (x j k : ℂ) ^ (i : ℕ)) ≠ ⊥) :
    ∀ v ∈ Y, (fun i => star (v i)) ∈ Y := by
  obtain ⟨f, hli, hdeg, hYf⟩ := exists_annihilator_polynomials Y hY
  have hW := wronskian_ne_zero f hli
  have h0 : ∀ j, (Matrix.of fun a b => (f a).eval (x j b : ℂ)).det = 0 := by
    intro j
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (hmeet j)
    obtain ⟨hvY, hvs⟩ := Submodule.mem_inf.mp hv
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hvs
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨t, fun h => hv0 (by rw [← ht, h]; simp), ?_⟩
    ext1 a
    have h1 := (hYf v).mp hvY a
    rw [← ht] at h1
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply]
    rw [← h1]
    simp only [eval_eq_sum_range' (hdeg a), Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm,
      ← Fin.sum_univ_eq_sum_range (fun i => ∑ b, (f a).coeff i * (x j b : ℂ) ^ i * t b)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
  have hreal := wronskian_roots_real hp (Nat.mul_pos hm hp) f hdeg hW x hx I hI hd hxI h0
  intro v hv
  have hv' := (hYf v).mp hv
  rw [hYf]
  intro a
  have h1 := conj_mem_span_of_wronskian_roots_real hp f hW hreal a
  have h2 : ∀ P ∈ Submodule.span ℂ (Set.range f), ∑ i : Fin (m + p), P.coeff i * v i = 0 := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem P hP => obtain ⟨b, rfl⟩ := hP; exact hv' b
    | zero => simp
    | add P Q _ _ hP hQ => simp only [coeff_add, add_mul, Finset.sum_add_distrib, hP, hQ, add_zero]
    | smul c P _ hP =>
      simp only [smul_eq_C_mul, coeff_C_mul, mul_assoc, ← Finset.mul_sum, hP, mul_zero]
  have h3 := congrArg star (h2 _ h1)
  rw [star_sum, star_zero] at h3
  rw [← h3]
  exact Finset.sum_congr rfl fun i _ => by simp [coeff_map]

end SecantConjecture
