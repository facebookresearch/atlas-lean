/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectra of differences of two orthogonal projections

For the difference of two projections, the nonzero eigenvalues strictly between $-1$ and $1$
occur in opposite pairs with equal multiplicity. Conversely, pairing orthonormal eigenvectors
on these eigenspaces constructs two projections with the prescribed difference. Eigenvalues at
zero and either endpoint do not need partners.

## Main results

* `Matrix.IsHermitian.exists_sub_starProjections_iff`: the spectral criterion for a Hermitian
  matrix to be a difference of orthogonal projections.
-/

public section

namespace Matrix

open scoped ComplexOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

-- A=P-Q and B=P+Q-I anticommute, and A²+B²=I. Conversely these identities reconstruct P,Q.
private theorem diff_iff_companion {A : Matrix n n ℂ} (ha : A.IsHermitian) :
    (∃ P Q, IsStarProjection P ∧ IsStarProjection Q ∧ A = P - Q) ↔
    ∃ B : Matrix n n ℂ, B.IsHermitian ∧ A * B + B * A = 0 ∧ A * A + B * B = 1 := by
  constructor
  · rintro ⟨P, Q, hp, hq, rfl⟩
    refine ⟨P + Q - 1, (hp.isSelfAdjoint.add hq.isSelfAdjoint).sub (.one _), ?_, ?_⟩ <;>
      noncomm_ring [hp.isIdempotentElem.eq, hq.isIdempotentElem.eq]
  · rintro ⟨B, hb, hab, hsq⟩
    have hab' : B * A = -(A * B) := by rw [← add_eq_zero_iff_eq_neg']; exact hab
    have hsq' : B * B = 1 - A * A := by rw [eq_sub_iff_add_eq']; exact hsq
    let p := (1/2 : ℂ) • (1 + B + A)
    let q := (1/2 : ℂ) • (1 + B - A)
    have double (M : Matrix n n ℂ) : (1/2 : ℂ) • ((2 : ℂ) • M) = M := by
      rw [smul_smul]; norm_num
    have id (M : Matrix n n ℂ) (hm : M * M = M + M) : IsIdempotentElem ((1/2 : ℂ) • M) := by
      change _ * _ = _
      rw [smul_mul_assoc, mul_smul_comm, hm, ← two_smul ℂ M, double]
    have hhalf : IsSelfAdjoint (1/2 : ℂ) := by simp [IsSelfAdjoint]
    refine ⟨p, q, ⟨id _ ?_, hhalf.smul (((IsSelfAdjoint.one _).add hb.isSelfAdjoint).add ha)⟩,
      ⟨id _ ?_, hhalf.smul (((IsSelfAdjoint.one _).add hb.isSelfAdjoint).sub ha)⟩, ?_⟩
    · noncomm_ring [hab', hsq']
    · noncomm_ring [hab', hsq']
    · dsimp only [p, q]; module

private theorem diagonal_conditions (d : n → ℝ) (B : Matrix n n ℂ) (hb : B.IsHermitian)
    (ha : let D := diagonal (fun i ↦ (d i : ℂ)); D * B + B * D = 0)
    (hs : let D := diagonal (fun i ↦ (d i : ℂ)); D * D + B * B = 1) :
    (∀ i, |d i| ≤ 1) ∧ ∀ r : ℝ, 0 < r → r < 1 →
      (Finset.univ.filter (fun i ↦ d i = r)).card =
        (Finset.univ.filter (fun i ↦ d i = -r)).card := by
  classical
  have hz (i j) (hn : d j ≠ -d i) : B i j = 0 := by
    let D := diagonal fun i ↦ (d i : ℂ)
    have he : (D * B) i j + (B * D) i j = 0 := congrFun (congrFun ha i) j
    simp only [D, diagonal_mul, mul_diagonal] at he
    have he' : ((d i : ℂ) + d j) * B i j = 0 := by linear_combination he
    refine (mul_eq_zero.mp he').resolve_left fun h ↦ hn ?_
    have hh := congrArg Complex.re h; simp at hh; linarith
  have row (i) : ∑ j, Complex.normSq (B i j) = 1 - d i ^ 2 := by
    let D := diagonal fun i ↦ (d i : ℂ)
    have he : (D * D) i i + (B * B) i i = (1 : Matrix n n ℂ) i i := congrFun (congrFun hs i) i
    rw [show (D * D) i i = (d i : ℂ) * d i by simp [D], Matrix.mul_apply,
      one_apply_eq] at he
    have h (j) : B i j * B j i = (Complex.normSq (B i j) : ℂ) := by
      calc _ = B i j * star (B i j) := congrArg (B i j * ·) (hb.apply j i).symm
           _ = _ := Complex.mul_conj _
    simp_rw [h] at he
    rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_one, Complex.ofReal_inj] at he
    linarith
  have symm (i j) : Complex.normSq (B i j) = Complex.normSq (B j i) := by
    rw [← hb.apply i j]; simp
  constructor
  · intro i
    have h := Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ Complex.normSq_nonneg (B i j)
    rw [row] at h
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · intro r hr hr1
    let I (r : ℝ) := Finset.univ.filter (fun i ↦ d i = r)
    have block (r : ℝ) (i) (hi : i ∈ I r) :
        ∑ j ∈ I (-r), Complex.normSq (B i j) = 1 - r ^ 2 := by
      have hd : d i = r := (Finset.mem_filter.mp hi).2
      rw [← hd, ← row]; symm
      apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
      intro j _ hj
      have h : d j ≠ -d i := by
        simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using hj
      simp [hz i j h]
    have h : (I r).card • (1 - r ^ 2) = (I (-r)).card • (1 - (-r) ^ 2) := by
      calc
        _ = ∑ i ∈ I r, ∑ j ∈ I (-r), Complex.normSq (B i j) := by
          rw [← Finset.sum_const]; exact Finset.sum_congr rfl fun i hi ↦ (block r i hi).symm
        _ = ∑ j ∈ I (-r), ∑ i ∈ I r, Complex.normSq (B j i) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun i _ ↦ symm i j
        _ = _ := by rw [← Finset.sum_const]; apply Finset.sum_congr rfl; intro j hj
                    simpa only [neg_neg] using block (-r) j hj
    simp only [nsmul_eq_mul, neg_sq] at h
    exact_mod_cast (mul_right_cancel₀ (show 1 - r ^ 2 ≠ 0 by nlinarith) h)

-- Pair each strict positive fibre with its negative. Keep zero and the endpoints fixed.
omit [DecidableEq n] in
private theorem pair_indices (d : n → ℝ)
    (hc : ∀ r : ℝ, 0 < r → r < 1 →
      (Finset.univ.filter (fun i ↦ d i = r)).card = (Finset.univ.filter (fun i ↦ d i = -r)).card) :
    ∃ s : n → n, Function.Involutive s ∧ ∀ i,
      (d (s i) = -d i ∨ (s i = i ∧ ¬ |d i| < 1)) := by
  classical
  let R := Set.Ioo (0 : ℝ) 1
  let plus := {i : n // d i ∈ R}
  let minus := {i : n // -d i ∈ R}
  let f : plus ≃ (Σ r : R, {i : n // d i = r.val}) :=
    { toFun := fun i ↦ ⟨⟨d i, i.property⟩, ⟨i, rfl⟩⟩
      invFun := fun ⟨r,i⟩ ↦ ⟨i, i.property.symm ▸ r.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
        change d i = r at hi
        subst r; rfl }
  let g : minus ≃ (Σ r : R, {i : n // d i = -r.val}) :=
    { toFun := fun i ↦ ⟨⟨-d i, i.property⟩, ⟨i, (neg_neg _).symm⟩⟩
      invFun := fun ⟨r,i⟩ ↦ ⟨i, by simp [i.property]⟩
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨⟨r, hr⟩, ⟨i, hi⟩⟩
        change d i = -r at hi
        have h : r = -d i := by linarith
        subst r; rfl }
  let e (r : R) : {i : n // d i = r.val} ≃ {i : n // d i = -r.val} :=
    Fintype.equivOfCardEq (by
      simpa only [Fintype.card_subtype] using hc r r.property.1 r.property.2)
  let p := (f.trans (Equiv.sigmaCongrRight e)).trans g.symm
  have hp (i : plus) : d (p i) = -d i := (e ⟨d i, i.property⟩ ⟨i, rfl⟩).property
  have hq (j : minus) : d (p.symm j) = -d j := by
    have h := hp (p.symm j); rw [p.apply_symm_apply] at h; linarith
  let s (i : n) := if h : d i ∈ R then (p ⟨i,h⟩).val else
    if h : -d i ∈ R then (p.symm ⟨i,h⟩).val else i
  have sp (i : plus) : s i = p i := dite_eq_left i.property
  have sm (i : minus) : s i = p.symm i := by
    have h : d i ∉ R := fun h ↦ (not_lt_of_ge (le_of_lt h.1)) (neg_pos.mp i.property.1)
    simp only [s, dite_eq_right h, dite_eq_left i.property]; rfl
  have other (i : n) (hn : d i ∉ R) (hm : -d i ∉ R) : s i = i := by simp [s, hn, hm]
  refine ⟨s, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : d i ∈ R
    · rw [sp ⟨i,hi⟩, sm, p.symm_apply_apply]
    · by_cases hj : -d i ∈ R
      · rw [sm ⟨i,hj⟩, sp, p.apply_symm_apply]
      · rw [other i hi hj, other i hi hj]
  · by_cases hi : d i ∈ R
    · exact Or.inl ((congrArg d (sp ⟨i,hi⟩)).trans (hp _))
    · by_cases hj : -d i ∈ R
      · exact Or.inl ((congrArg d (sm ⟨i,hj⟩)).trans (hq _))
      · rw [other i hi hj]
        by_cases h0 : d i = 0
        · simp [h0]
        · right; refine ⟨rfl, fun habs ↦ ?_⟩
          rcases lt_or_gt_of_ne h0 with h | h
          · exact hj ⟨neg_pos.mpr h, by simpa [abs_of_neg h] using habs⟩
          · exact hi ⟨h, by simpa [abs_of_pos h] using habs⟩

-- On a paired eigenbasis take the weighted interchange with coefficient √(1−dᵢ²).
-- This coefficient vanishes at both endpoints, while an unpaired zero gets coefficient one.
private theorem diagonal_companion (d : n → ℝ) (hd : ∀ i, |d i| ≤ 1)
    (s : n → n) (hs : Function.Involutive s)
    (hpair : ∀ i, d (s i) = -d i ∨ (s i = i ∧ ¬ |d i| < 1)) :
    let D := diagonal fun i ↦ (d i : ℂ)
    ∃ B : Matrix n n ℂ, B.IsHermitian ∧ D * B + B * D = 0 ∧ D * D + B * B = 1 := by
  classical
  let c (i : n) : ℝ := Real.sqrt (1 - d i ^ 2)
  have hc (i) : c (s i) = c i := by
    rcases hpair i with h | ⟨h, _⟩
    · simp [c, h]
    · rw [h]
  have hc2 (i) : c i ^ 2 = 1 - d i ^ 2 := by
    apply Real.sq_sqrt
    obtain ⟨hl, hu⟩ := abs_le.mp (hd i)
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 1 + d i by linarith)]
  have hz (i) : (d i + d (s i)) * c i = 0 := by
    rcases hpair i with h | ⟨_, h⟩
    · simp [h]
    · have habs := le_antisymm (hd i) (le_of_not_gt h)
      have he : d i ^ 2 = 1 := by rw [← sq_abs, habs]; norm_num
      simp [c, he]
  let B : Matrix n n ℂ := .of fun i j ↦ if s i = j then (c i : ℂ) else 0
  have b (i j) : B i j = if s i = j then (c i : ℂ) else 0 := rfl
  have bb (i j) : (B * B) i j = (c i : ℂ) * B (s i) j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (s i)]
    · rw [b i (s i), ite_eq_left rfl]
    · intro k _ hk; rw [b i k, ite_eq_right hk.symm, zero_mul]
    · simp
  let D := diagonal fun i ↦ (d i : ℂ)
  refine ⟨B, IsHermitian.ext fun i j ↦ ?_, ?_, ?_⟩
  · by_cases h : s i = j
    · subst j; simp [b, hs i, hc i]
    · have hj : s j ≠ i := fun h' ↦ h ((hs j) ▸ congrArg s h'.symm)
      simp [b, h, hj]
  · ext i j
    change (D * B) i j + (B * D) i j = 0
    simp only [D, diagonal_mul, mul_diagonal]
    by_cases h : s i = j
    · subst j
      rw [b, ite_eq_left rfl]
      have he : ((d i : ℂ) + d (s i)) * c i = 0 := by exact_mod_cast hz i
      linear_combination he
    · simp [b, h]
  · ext i j
    change (D * D) i j + (B * B) i j = (1 : Matrix n n ℂ) i j
    simp only [D, diagonal_mul, bb, b, hs i, hc i]
    by_cases h : i = j
    · subst j
      simp only [diagonal_apply_eq, ite_true, one_apply_eq]
      exact_mod_cast (show d i * d i + c i * c i = 1 by nlinarith [hc2 i])
    · simp [h]

/-- **Differences of two orthogonal projections.** A complex Hermitian matrix is such a difference
exactly when its eigenvalues lie in $[-1,1]$ and every $0<r<1$ has the same multiplicity as $-r$.
There is no matching condition on the multiplicities at $0$, $1$ or $-1$.

Source: E. Andruchow and G. Corach, *Schmidt decomposable products of projections*, Integral
Equations Operator Theory 89 (2017), 557–580, [DOI](https://doi.org/10.1007/s00020-017-2402-x);
read in [arXiv:1706.05022v1](https://arxiv.org/pdf/1706.05022v1), Theorem 2.2, p. 4, and
Remark 2.3 and the account of Davis's characterization immediately following it, p. 5. The finite
multiplicity criterion is derived from the paired generic part and the unconstrained endpoints. -/
theorem IsHermitian.exists_sub_starProjections_iff {A : Matrix n n ℂ} (ha : A.IsHermitian) :
    (∃ P Q : Matrix n n ℂ, IsStarProjection P ∧ IsStarProjection Q ∧ A = P - Q) ↔
      (∀ i, |ha.eigenvalues i| ≤ 1) ∧ ∀ r : ℝ, 0 < r → r < 1 →
        (Finset.univ.filter (fun i ↦ ha.eigenvalues i = r)).card =
          (Finset.univ.filter (fun i ↦ ha.eigenvalues i = -r)).card := by
  classical
  let d := ha.eigenvalues
  let D := diagonal fun i ↦ (d i : ℂ)
  let e := Unitary.conjStarAlgAut ℂ _ (star ha.eigenvectorUnitary)
  have he : e A = D := ha.conjStarAlgAut_star_eigenvectorUnitary
  have hD : D.IsHermitian := by rw [← he]; exact ha.isSelfAdjoint.map e
  constructor
  · rintro ⟨P, Q, hp, hq, h⟩
    have h' : D = e P - e Q := by rw [← he, h, map_sub]
    obtain ⟨B, hb, hanti, hsq⟩ := (diff_iff_companion hD).mp ⟨_, _, hp.map e, hq.map e, h'⟩
    exact diagonal_conditions d B hb hanti hsq
  · rintro ⟨hd, hcount⟩
    obtain ⟨s, hs, hp⟩ := pair_indices d hcount
    obtain ⟨P, Q, hP, hQ, h⟩ := (diff_iff_companion hD).mpr (diagonal_companion d hd s hs hp)
    refine ⟨e.symm P, e.symm Q, hP.map e.symm, hQ.map e.symm, e.injective ?_⟩
    change e A = e (e.symm P - e.symm Q)
    rw [map_sub, e.apply_symm_apply, e.apply_symm_apply, he, h]

end Matrix
