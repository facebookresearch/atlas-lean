/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# The full range of Frobenius distances from projections to a nontrivial idempotent

Projections of different ranks cannot in general be joined by a path of projections.
Nevertheless their distances to a fixed nontrivial idempotent leave no gaps. In a spectral
basis, rotating one line between two coordinates fills intervals; varying the other
coordinates gives overlapping translates of those intervals.
-/

open Finset Complex
open scoped Matrix.Norms.Frobenius ComplexOrder MatrixOrder

namespace Matrix.ProjectionDistance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Sq (ι : Type*) := Matrix ι ι ℂ

private def proj (P : Sq ι) := Pᴴ = P ∧ P * P = P

private def H (Q : Sq ι) := Q + Qᴴ - 1
omit [Fintype ι] in
private lemma herm (Q : Sq ι) : (H Q).IsHermitian := by
  change (Q + Qᴴ - 1)ᴴ = _; simp [H, add_comm]

private lemma fro (A : Sq ι) : ‖A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
    Real.rpow_two, Complex.sq_norm]
  exact sum_comm

private lemma dist_sq {P : Sq ι} (h : proj P) (Q : Sq ι) :
    ‖P - Q‖ ^ 2 = ‖Q‖ ^ 2 - (P * H Q).trace.re := by
  have he : ((Qᴴ * P).trace).re = ((P * Qᴴ).trace).re := congrArg re (trace_mul_comm ..)
  have hh : ((P * Q).trace).re = ((P * Qᴴ).trace).re := by
    have e := congrArg re (trace_conjTranspose (P * Q))
    simpa [h.1, he] using e.symm
  rw [fro, fro]
  simp only [H, conjTranspose_sub, h.1, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add,
    Matrix.mul_one, h.2, trace_sub, trace_add, sub_re, add_re, he]; ring
omit [DecidableEq ι] in
private lemma proj_psd {P : Sq ι} (hp : proj P) : P.PosSemidef := by
  simpa only [hp.1, hp.2] using posSemidef_conjTranspose_mul_self P

private lemma proj_compl {P : Sq ι} (hp : proj P) : proj (1 - P) := by
  refine ⟨by simp [hp.1], ?_⟩
  simp only [Matrix.sub_mul, Matrix.mul_sub, hp.2, one_mul, mul_one]; abel

-- Compress H by Q: QᴴHQ = QᴴQ, so nonzero Q rules out a negative semidefinite H.
private lemma indef_half {Q : Sq ι} (hq : Q * Q = Q) (hn : Q ≠ 0) : ¬(-H Q).PosSemidef := by
  have hcalc : Qᴴ * H Q * Q = Qᴴ * Q := by
    calc _ = Qᴴ * (Q * Q) + (Q * Q)ᴴ * Q - Qᴴ * Q := by
           simp only [H, conjTranspose_mul]; noncomm_ring
         _ = _ := by rw [hq]; abel
  intro h
  have hh := h.conjTranspose_mul_mul_same Q
  rw [Matrix.mul_neg, Matrix.neg_mul, hcalc] at hh
  exact hn (conjTranspose_mul_self_eq_zero.mp (le_antisymm (neg_nonneg.mp hh.nonneg)
    (posSemidef_conjTranspose_mul_self Q).nonneg))

private lemma signs {Q : Sq ι} (hq : Q * Q = Q) (h0 : Q ≠ 0) (h1 : Q ≠ 1) :
    let f := (herm Q).eigenvalues
    (∃ i, f i < 0) ∧ ∃ i, 0 < f i := by
  intro f
  have hq' : (1 - Q) * (1 - Q) = 1 - Q := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, hq, one_mul, mul_one]; abel
  have hh := indef_half hq' (sub_ne_zero.mpr h1.symm)
  have he : -H (1 - Q) = H Q := by simp [H]; abel
  rw [he] at hh
  constructor
  · by_contra! hn; exact hh ((herm Q).posSemidef_iff_eigenvalues_nonneg.mpr hn)
  · by_contra! hn
    apply indef_half hq h0
    let U := (herm Q).eigenvectorUnitary
    let F := Unitary.conjStarAlgAut ℂ (Sq ι) U
    let D := diagonal fun i ↦ ((f i : ℝ) : ℂ)
    have hs : F D = H Q := (herm Q).spectral_theorem.symm
    rw [←hs, ← map_neg]
    have hu : IsUnit (U : Sq ι) := Unitary.isUnit_coe
    apply (Matrix.IsUnit.posSemidef_star_right_conjugate_iff hu).mpr
    rw [show -D = diagonal (fun i ↦ (-(f i):ℂ)) by ext i j; by_cases e : i = j <;> simp [D, e]]
    apply PosSemidef.diagonal; intro i; change (0 : ℂ) ≤ -((f i : ℝ):ℂ)
    exact neg_nonneg.mpr (by exact_mod_cast hn i)

private def weight (f : ι → ℝ) (P : Sq ι) := ∑ i, f i * (P i i).re

private lemma trace_weight (f : ι → ℝ) (P : Sq ι) :
    (P * diagonal (fun i ↦ (f i : ℂ))).trace.re = weight f P := by
  simp [Matrix.trace, Matrix.mul_diagonal, Complex.re_sum, weight, mul_comm]

omit [DecidableEq ι] in
private lemma weight_bounds (f : ι → ℝ) {P : Sq ι} (hp : proj P) :
    (∑ i, min (f i) 0) ≤ weight f P ∧ weight f P ≤ ∑ i, max (f i) 0 := by
  classical
  have bounds (i : ι) : 0 ≤ (P i i).re ∧ (P i i).re ≤ 1 := by
    have h := Complex.le_def.mp ((proj_psd hp).diag_nonneg (i := i))
    have g := (Complex.le_def.mp ((proj_psd (proj_compl hp)).diag_nonneg (i := i))).1
    simp at g; exact ⟨h.1, by linarith⟩
  have lower (i : ι) : min (f i) 0 ≤ f i * (P i i).re := by
    rcases le_total (f i) 0 with h | h
    · simpa [h] using mul_le_mul_of_nonpos_left (bounds i).2 h
    · simpa [h] using mul_nonneg h (bounds i).1
  have upper (i : ι) : f i * (P i i).re ≤ max (f i) 0 := by
    rcases le_total (f i) 0 with h | h
    · simpa [h] using mul_nonpos_of_nonpos_of_nonneg h (bounds i).1
    · simpa [h] using mul_le_mul_of_nonneg_left (bounds i).2 h
  exact ⟨sum_le_sum fun i _ ↦ lower i, sum_le_sum fun i _ ↦ upper i⟩
omit [Fintype ι] [DecidableEq ι] in
private lemma shifted_cover (f : ι → ℝ) (l h : ℝ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (s : Finset ι) (m : ∀ i ∈ s, l ≤ f i ∧ f i ≤ h) (x : ℝ)
    (hx : l + ∑ i ∈ s, min (f i) 0 ≤ x) (hx' : x ≤ h + ∑ i ∈ s, max (f i) 0) :
    ∃ J ⊆ s, ∃ u ∈ Set.Icc l h, x = ∑ i ∈ J, f i + u := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨∅, by simp, x, by simpa using And.intro hx hx', by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at hx hx'
    have m' : ∀ j ∈ s, l ≤ f j ∧ f j ≤ h := fun j hj ↦ m _ (mem_insert_of_mem hj)
    obtain ⟨fi, fi'⟩ := m _ (mem_insert_self ..)
    let L := ∑ j ∈ s, min (f j) 0
    let U := ∑ j ∈ s, max (f j) 0
    have hu : L ≤ U := sum_le_sum fun j _ ↦ (min_le_right _ _).trans (le_max_right (f j) 0)
    change l + (min (f i) 0 + L) ≤ x at hx
    change x ≤ h + (max (f i) 0 + U) at hx'
    have options : (l + L ≤ x ∧ x ≤ h + U) ∨ (l + L ≤ x - f i ∧ x - f i ≤ h + U) := by
      rcases le_total (f i) 0 with sgn | sgn <;>
        simp only [min_eq_left sgn, max_eq_right sgn, min_eq_right sgn, max_eq_left sgn] at hx hx'
      · by_cases ok : l + L ≤ x
        · exact Or.inl ⟨ok, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      · by_cases ok : x ≤ h + U
        · exact Or.inl ⟨by linarith, ok⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
    rcases options with ho | ho
    · obtain ⟨J, sub, u, hu, eq⟩ := ih m' x ho.1 ho.2
      exact ⟨J, fun _ hj ↦ mem_insert_of_mem (sub hj), u, hu, eq⟩
    · obtain ⟨J, sub, u, hu, eq⟩ := ih m' (x - f i) ho.1 ho.2
      exact ⟨insert i J, insert_subset_insert i sub, u, hu, by
        rw [sum_insert (fun h ↦ hi (sub h))]; linarith⟩

-- Add a real two-coordinate line projection to the diagonal projection on J.
omit [DecidableEq ι] in
private lemma diagonal_rotation (f : ι → ℝ) {a b : ι} (hab : a ≠ b) (J : Finset ι)
    (ha : a ∉ J) (hb : b ∉ J) (u : ℝ) (hl : f b ≤ u) (hu : u ≤ f a) (hlt : f b < f a) :
    ∃ P : Sq ι, proj P ∧ weight f P = ∑ i ∈ J, f i + u := by
  classical
  let t := (u - f b)/(f a - f b)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hlt.le)
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
  let v := fun i : ι ↦ (if i = a then (Real.sqrt t : ℂ) else 0) +
    (if i = b then (Real.sqrt (1 - t) : ℂ) else 0)
  let D : Sq ι := diagonal fun i ↦ if i ∈ J then 1 else 0
  let T := vecMulVec v v
  have hv (i : ι) : v i * v i =
      (if i = a then (t : ℂ) else 0) + (if i = b then ((1 - t : ℝ) : ℂ) else 0) := by
    rcases eq_or_ne i a with rfl | hi
    · simp [v, hab, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]
    · by_cases hj : i = b
      · subst i; simp [v, hi, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr ht')]
      · simp [v, hi, hj]
  have vdot : v ⬝ᵥ v = 1 := by simp only [dotProduct, hv, sum_add_distrib]; simp
  have vs : star v = v := by
    funext i; by_cases h : i = a <;> by_cases hh : i = b <;> simp [v, h, hh, hab, hab.symm]
  have hT : Tᴴ = T := by simpa only [vs] using (posSemidef_vecMulVec_self_star v).isHermitian.eq
  have hD : Dᴴ = D := by
    apply PosSemidef.isHermitian
    apply PosSemidef.diagonal; intro i; by_cases hi : i ∈ J <;> simp [hi]
  have zero1 : D *ᵥ v = 0 := by
    funext i; rw [show (D *ᵥ v) i = _ from Matrix.mulVec_diagonal _ _ i]; by_cases h : i ∈ J
    · simp [v, h, show i ≠ a from fun e ↦ ha (e ▸ h), show i ≠ b from fun e ↦ hb (e ▸ h)]
    · simp [h]
  have hdt : D * T = 0 := by
    rw [show D * T = vecMulVec (D *ᵥ v) v from Matrix.mul_vecMulVec .., zero1]
    ext; simp [vecMulVec]
  have htd : T * D = 0 := by
    simpa only [conjTranspose_mul, hT, hD, conjTranspose_zero] using
      congrArg Matrix.conjTranspose hdt
  have hdd : D * D = D := by ext i j; by_cases he : i = j <;> simp [D, Matrix.mul_diagonal, he]
  have htt : T * T = T := by
    rw [show T * T = _ from Matrix.vecMulVec_mul_vecMulVec v v v v, vdot, one_smul]
  refine ⟨D + T, ⟨by rw [conjTranspose_add, hD, hT], by
    simp only [Matrix.add_mul, Matrix.mul_add, hdd, htt, htd, hdt, add_zero, zero_add]⟩, ?_⟩
  have hw (i : ι) : (D i i).re = if i ∈ J then 1 else 0 := by by_cases hi : i∈J <;> simp [D, hi]
  have hw' (i : ι) : (T i i).re = (if i = a then t else 0) + (if i = b then 1 - t else 0) := by
    change (v i * v i).re = _; rw [hv]; split_ifs <;> simp
  simp only [weight, Matrix.add_apply, add_re, hw, hw', mul_add, sum_add_distrib]
  simp [mul_ite]; dsimp only [t]; field_simp; ring

omit [DecidableEq ι] in
private theorem diagonal_range (f : ι → ℝ) (hn : ∃ i, f i < 0) (hp : ∃ i, 0 < f i) :
    {x : ℝ | ∃ P : Sq ι, proj P ∧ weight f P = x} =
      Set.Icc (∑ i, min (f i) 0) (∑ i, max (f i) 0) := by
  classical
  ext x; constructor
  · rintro ⟨P, h, rfl⟩; exact weight_bounds f h
  · intro he
    obtain ⟨p, pp⟩ := hp; obtain ⟨n, nn⟩ := hn
    obtain ⟨a, _, maxi⟩ := Finset.exists_max_image univ f ⟨p, mem_univ _⟩
    obtain ⟨b, _, mini⟩ := Finset.exists_min_image univ f ⟨n, mem_univ _⟩
    have hb : f b < 0 := lt_of_le_of_lt (mini n (mem_univ _)) nn
    have ha : 0 < f a := lt_of_lt_of_le pp (maxi p (mem_univ _))
    have hab : a ≠ b := fun eq ↦ by rw [eq] at ha; linarith
    let s := (univ.erase a).erase b
    have decomp (g : ι → ℝ) : ∑ i, g i = g a + g b + ∑ i ∈ s, g i := by
      rw [← add_sum_erase _ _ (mem_univ a),
        ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩)]; ring
    obtain ⟨J, sub, u, hu, hx⟩ := shifted_cover f (f b) (f a) hb.le ha.le s
      (fun i _ ↦ ⟨mini i (mem_univ _), maxi i (mem_univ _)⟩) x
      (by simpa [decomp (fun i ↦ min (f i) 0), min_eq_right ha.le, min_eq_left hb.le] using he.1)
      (by simpa [decomp (fun i ↦ max (f i) 0), max_eq_left ha.le, max_eq_right hb.le] using he.2)
    have ea : a ∉ J := fun h ↦ (mem_erase.mp (mem_erase.mp (sub h)).2).1 rfl
    have eb : b ∉ J := fun h ↦ (mem_erase.mp (sub h)).1 rfl
    obtain ⟨P, hP, w⟩ := diagonal_rotation f hab J ea eb u hu.1 hu.2 (hb.trans ha)
    exact ⟨P, hP, w.trans hx.symm⟩

private def traces (Q : Sq ι) := {x : ℝ | ∃ P : Sq ι, proj P ∧ (P * H Q).trace.re = x}

private lemma trace_range (Q : Sq ι) (hq : Q * Q = Q) (h0 : Q ≠ 0) (h1 : Q ≠ 1) :
    ∃ l h : ℝ, l ≤ h ∧ traces Q = Set.Icc l h := by
  let f := (herm Q).eigenvalues
  let U := (herm Q).eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ (Sq ι) U
  let D : Sq ι := diagonal fun i ↦ (f i : ℂ)
  have hs : F D = H Q := (herm Q).spectral_theorem.symm
  have pf (T : Sq ι) : proj (F T) ↔ proj T := by
    unfold proj; simp only [← Matrix.star_eq_conjTranspose, ← map_star, ← map_mul]
    exact and_congr F.injective.eq_iff F.injective.eq_iff
  have trF (T : Sq ι) : (F T).trace = T.trace := by
    change ((U : Sq ι) * T * star (U : Sq ι)).trace = T.trace
    rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
  have wf (T : Sq ι) : ((F T) * H Q).trace.re = weight f T := by
    rw [←hs, ← map_mul, trF]; exact trace_weight f T
  obtain ⟨hn, hp⟩ := signs hq h0 h1
  have bounds := sum_le_sum (fun i (_ : i ∈ univ) ↦
    (min_le_right (f i) 0).trans (le_max_right (f i) 0))
  refine ⟨_, _, bounds, ?_⟩
  rw [← diagonal_range f hn hp]
  ext x; constructor
  · rintro ⟨P, hP, rfl⟩; obtain ⟨T, rfl⟩ := F.surjective P
    exact ⟨T, (pf T).mp hP, (wf T).symm⟩
  · rintro ⟨T, hT, rfl⟩; exact ⟨F T, (pf T).mpr hT, wf T⟩

/-- **Frobenius distances from orthogonal projections to a nontrivial idempotent fill an interval.**

Let $Q$ be a complex idempotent with $Q\ne0$ and $Q\ne I$. Let $R$ consist of $\|P-Q\|_F$ for
all self-adjoint idempotents $P$ of the same size, without restricting the rank of $P$. Then
$R=[\inf R,\sup R]$: both endpoints and every intermediate distance are attained. No
self-adjointness assumption is imposed on $Q$.

Source: X. Tian, Q. Xu and C. Fu, Linear Algebra and its Applications 688 (2024), 21–43,
[DOI](https://doi.org/10.1016/j.laa.2024.02.010), read in *The Frobenious distances from
projections to an idempotent matrix*,
[arXiv:2312.01233v2](https://arxiv.org/pdf/2312.01233v2#page=15),
(1.1)–(1.2), p. 2, and Theorem 4.5, pp. 15–16. -/
public theorem distance_range_eq_Icc (Q : Matrix ι ι ℂ) (hq : Q * Q = Q) (h0 : Q ≠ 0) (h1 : Q ≠ 1) :
    let R := {t : ℝ | ∃ P : Matrix ι ι ℂ, Pᴴ = P ∧ P * P = P ∧ ‖P - Q‖ = t}
    R = Set.Icc (sInf R) (sSup R) := by
  intro R
  obtain ⟨l, h, lh, ran⟩ := trace_range Q hq h0 h1
  let c := ‖Q‖ ^ 2
  have pos : 0 ≤ c - h := by
    obtain ⟨P, hp, ht⟩ := (ran ▸ (Set.right_mem_Icc.mpr lh) : h ∈ traces Q)
    have eq := dist_sq hp Q; rw [ht] at eq; exact eq ▸ sq_nonneg _
  let a := Real.sqrt (c - h)
  let b := Real.sqrt (c - l)
  have ab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have eqR : R = Set.Icc a b := by
    ext x; constructor
    · rintro ⟨P, hP, eP, rfl⟩
      have inR : (P * H Q).trace.re ∈ traces Q := ⟨P, ⟨hP, eP⟩, rfl⟩
      rw [ran] at inR
      have eq := dist_sq ⟨hP, eP⟩ Q
      rw [← Real.sqrt_sq (norm_nonneg (P - Q)), eq]
      exact ⟨Real.sqrt_le_sqrt (sub_le_sub_left inR.2 c),
        Real.sqrt_le_sqrt (sub_le_sub_left inR.1 c)⟩
    · rintro ⟨ha, hb⟩
      have hx : 0 ≤ x := (Real.sqrt_nonneg _).trans ha
      have hlo := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha 2
      have hhi := pow_le_pow_left₀ hx hb 2
      rw [show a ^ 2 = c - h from Real.sq_sqrt pos] at hlo
      rw [show b ^ 2 = c - l from Real.sq_sqrt (by linarith)] at hhi
      have ht : c - x ^ 2 ∈ traces Q := by rw [ran]; exact ⟨by linarith, by linarith⟩
      obtain ⟨P, hP, eq⟩ := ht
      refine ⟨P, hP.1, hP.2, ?_⟩
      have hsq := dist_sq hP Q; rw [eq] at hsq; change ‖P - Q‖ ^ 2 = c - (c - x ^ 2) at hsq
      nlinarith [norm_nonneg (P - Q)]
  rw [eqR, csInf_Icc ab, csSup_Icc ab]

end Matrix.ProjectionDistance
