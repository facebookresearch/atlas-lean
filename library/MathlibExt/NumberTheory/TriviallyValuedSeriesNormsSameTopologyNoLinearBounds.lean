/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Seminorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! # Order norms on series over a trivially valued field -/

namespace MetaMathlibExt
open PowerSeries
open Classical in
private noncomputable def w {K : Type*} [Field K] (e : ℝ) (f : PowerSeries K) : ℝ :=
  if f=0 then 0 else e^f.order.toNat

open Classical in
private lemma val {K : Type*} [Field K] {e : ℝ} (E : 0 < e) (F : e < 1) :
    ∃ N : AddGroupNorm (PowerSeries K), (∀ f, N f=w e f) ∧
      ∀ (a : K) (f : PowerSeries K), N (a • f)=(if a=0 then 0 else 1)*N f := by
  classical
  have zero : w e (0:PowerSeries K)=0 := by simp [w]
  have nonneg (x : PowerSeries K) : 0≤w e x := by unfold w; split_ifs <;> positivity
  have triangle (a b : PowerSeries K) : w e (a+b)≤w e a+w e b := by
    by_cases ha : a=0; · simp [ha,zero]
    by_cases hb : b=0; · simp [hb,zero]
    by_cases hs : a+b=0; · rw [hs,zero]; exact add_nonneg (nonneg _) (nonneg _)
    have ht := (order_eq_top.not.mpr hs)
    have M := min_order_le_order_add a b
    rw [w,ite_eq_right hs,w,ite_eq_right ha,w,ite_eq_right hb]
    rcases le_total a.order b.order with h|h
    · rw [min_eq_left h] at M
      exact (pow_le_pow_of_le_one E.le F.le (ENat.toNat_le_toNat M ht)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [min_eq_right h] at M
      exact (pow_le_pow_of_le_one E.le F.le (ENat.toNat_le_toNat M ht)).trans
        (le_add_of_nonneg_left (by positivity))
  let N : AddGroupNorm (PowerSeries K) := {
    toFun := w e
    map_zero' := zero
    add_le' := triangle
    neg' := fun x ↦ by simp [w,order_neg]
    eq_zero_of_map_eq_zero' := fun x h ↦ by
      by_contra ne; rw [w,ite_eq_right ne] at h; exact (pow_pos E _).ne' h }
  refine ⟨N,fun _ ↦ rfl,?_⟩; intro a f; change w e (a • f)=_ * w e f
  by_cases A : a=0; · simp [A,zero]
  have O : (a • f).order=f.order := by
    apply le_antisymm _ le_order_smul
    have H := le_order_smul (a:=a⁻¹) (φ:=a • f); rwa [inv_smul_smul₀ A] at H
  simp [w,O,A]

private lemma small {K : Type*} [Field K] {e d : ℝ} (E : 0 < e) (F : e < 1)
    (D : 0 < d) (L : d < 1) {r : ℝ} (R : 0 < r) :
    ∃ s>0, ∀ f : PowerSeries K, w d f<s → w e f<r := by
  obtain ⟨n,H⟩ := exists_pow_lt_of_lt_one R F
  refine ⟨d^n,pow_pos D _,?_⟩; intro f h; by_cases z : f=0
  · simpa [w,z] using R
  rw [w,ite_eq_right z] at h ⊢
  have lt : n<f.order.toNat := by
    by_contra! A; exact h.not_ge (pow_le_pow_of_le_one D.le L.le A)
  exact (pow_le_pow_of_le_one E.le F.le lt.le).trans_lt H

private lemma top {K : Type*} [Field K] (N : AddGroupNorm (PowerSeries K))
    (U : Set (PowerSeries K)) :
    (letI := N.toNormedAddCommGroup; IsOpen U) ↔
      ∀ x∈U, ∃ r>0, ∀ y, N (y-x)<r → y∈U := by
  let _ := N.toNormedAddCommGroup
  have eqn (x : PowerSeries K) : ‖x‖ = N x := rfl
  simpa only [Metric.mem_ball,dist_eq_norm,eqn,Set.subset_def] using (Metric.isOpen_iff (s:=U))

open Classical in
/-- **Distinct order norms on power series induce the same topology without linear bounds.**
For a trivially valued field, assign a nonzero formal series of order $n$ the norm $e^n$
for $0 < e < 1$. All these norms give the same open sets. At two different parameters no
positive pair of constants compares the two norms on every series, as the powers of $X$ show.

Source: K. Conrad, [*Equivalence of norms*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/equivnorms.pdf),
Example 2.3 and footnote 3, p. 3. Verification of the norm axioms is derived here. -/
public theorem trivially_valued_series_norms_same_topology_no_linear_bounds {K : Type*} [Field K]
    {e d : ℝ} (E : 0 < e) (F : e < 1) (D : 0 < d) (L : d < 1) (ne : e ≠ d) :
    ∃ N M : AddGroupNorm (PowerSeries K),
      (∀ f, N f = if f = 0 then 0 else e ^ f.order.toNat) ∧
      (∀ f, M f = if f = 0 then 0 else d ^ f.order.toNat) ∧
      (∀ (a : K) f, N (a • f) = (if a = 0 then 0 else 1) * N f ∧
        M (a • f) = (if a = 0 then 0 else 1) * M f) ∧
      (∀ U : Set (PowerSeries K), (letI := N.toNormedAddCommGroup; IsOpen U) ↔
        (letI := M.toNormedAddCommGroup; IsOpen U)) ∧
      ¬∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ f, A * N f ≤ M f ∧ M f ≤ B * N f := by
  obtain ⟨N,n,sN⟩ := val (K:=K) E F; obtain ⟨M,m,sM⟩ := val (K:=K) D L
  refine ⟨N,M,n,m,fun a f ↦ ⟨sN a f,sM a f⟩,?_,?_⟩
  · intro U; rw [top,top]
    have mono (P Q : AddGroupNorm (PowerSeries K)) (h : ∀ r>0, ∃ t>0, ∀ f, Q f<t → P f<r)
        (u : ∀ x∈U, ∃ r>0, ∀ y, P (y-x)<r → y∈U) : ∀ x∈U, ∃ r>0, ∀ y, Q (y-x)<r → y∈U := by
      intro x hx; obtain ⟨r,R,V⟩ := u x hx; obtain ⟨s,S,H⟩ := h r R
      exact ⟨s,S,fun y Y ↦ V y (H _ Y)⟩
    constructor
    · apply mono N M; simpa only [n,m] using fun _ R ↦ small (K:=K) E F D L R
    · apply mono M N; simpa only [n,m] using fun _ R ↦ small (K:=K) D L E F R
  · rintro ⟨A,B,a,_,H⟩
    have P (k : ℕ) := H ((X:PowerSeries K)^k)
    have nz (k : ℕ) : (X:PowerSeries K)^k≠0 :=
      order_eq_top.not.mp (by rw [order_X_pow]; exact ENat.natCast_ne_top _)
    simp only [n,m,w,nz,ite_false,order_X_pow,ENat.toNat_natCast] at P
    rcases lt_or_gt_of_ne ne with V|V
    · obtain ⟨k,h⟩ := pow_unbounded_of_one_lt B ((one_lt_div E).mpr V)
      rw [div_pow,lt_div_iff₀ (pow_pos E k)] at h; exact (P k).2.not_gt h
    · obtain ⟨k,h⟩ := pow_unbounded_of_one_lt (1/A) ((one_lt_div D).mpr V)
      rw [div_pow,lt_div_iff₀ (pow_pos D k),div_mul_eq_mul_div,one_mul,div_lt_iff₀ a] at h
      exact (P k).1.not_gt (by linarith)

end MetaMathlibExt
