/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Scalar compressions of Hermitian matrices

A rank-$k$ orthogonal projection compresses a Hermitian matrix to a scalar precisely when the
scalar is between the $k$th smallest and $k$th largest eigenvalues. The bounds follow by
making $k-1$ coordinates vanish on the range of the projection. Conversely, disjoint groups
of eigenvectors give orthonormal columns of a scalar compression, even with repeated eigenvalues.
-/

open Matrix
open scoped ComplexOrder

namespace ScalarCompression

private abbrev Diag {n : ℕ} (d : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i ↦ (d i : ℂ)

private def Has {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (k : ℕ) (t : ℝ) : Prop :=
  ∃ P : Matrix ι ι ℂ, P.IsHermitian ∧ P * P = P ∧ P.rank = k ∧ P * A * P = (t : ℂ) • P

/- A rank-preserving star-algebra equivalence transports the projection and its compression. -/
private theorem has_map_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix κ κ ℂ) (hr : ∀ P, (e P).rank = P.rank)
    (A : Matrix ι ι ℂ) (k : ℕ) (t : ℝ) : Has A k t ↔ Has (e A) k t := by
  unfold Has
  apply e.toEquiv.exists_congr
  intro P
  change (star P = P ∧ _ ∧ _ ∧ _) ↔
    (star (e P) = e P ∧ e P * e P = e P ∧ (e P).rank = k ∧ e P * e A * e P = (t : ℂ) • e P)
  have he (X Y : Matrix ι ι ℂ) : e X = e Y ↔ X = Y := e.injective.eq_iff
  simp only [← map_star, ← map_mul, ← map_smul, he, hr]

/- A Hermitian matrix has a scalar rank-`k` compression exactly when the diagonal matrix
of its eigenvalues in descending order does. -/
private theorem has_diagonal_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (k : ℕ) (t : ℝ) : Has A k t ↔ Has (Diag hA.eigenvalues₀) k t := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hd : reindexStarAlgEquiv ℂ ℂ e (Diag hA.eigenvalues₀) =
      diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    change (Diag hA.eigenvalues₀).submatrix e.symm e.symm = _
    rw [Diag, submatrix_diagonal_equiv]
    rfl
  conv_lhs => rw [hA.spectral_theorem]
  refine (has_map_iff (Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary) ?_ _ k t).symm.trans ?_
  · intro P
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    simp [-isUnit_iff_ne_zero, -Unitary.coe_star]
  · rw [← hd]
    exact (has_map_iff (reindexStarAlgEquiv ℂ ℂ e) (rank_reindex e e) _ k t).symm

/- Fewer than `P.rank` coordinate conditions leave a nonzero vector in the range. -/
private lemma exists_range_vanishing {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin m → Fin n) (hm : m < P.rank) :
    ∃ x ∈ LinearMap.range P.mulVecLin, x ≠ 0 ∧ ∀ j, x (e j) = 0 := by
  let V := LinearMap.range P.mulVecLin
  let f : V →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun x j ↦ x.val (e j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hdim : Module.finrank ℂ (Fin m → ℂ) < Module.finrank ℂ V := by
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, V,
      Matrix.finrank_range_mulVecLin] using hm
  obtain ⟨x, hx, hne⟩ := (LinearMap.ker f).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt hdim)
  exact ⟨x.val, x.property, fun h ↦ hne (Subtype.ext h), fun j ↦ congrFun (f.mem_ker.mp hx) j⟩

/- On the range of the projection, the diagonal form agrees with `t` times the norm squared. -/
private lemma range_weighted_sum {n : ℕ} (d : Fin n → ℝ) (t : ℝ)
    {P : Matrix (Fin n) (Fin n) ℂ} (hP : P.IsHermitian) (hPP : P * P = P)
    (hD : P * Diag d * P = (t : ℂ) • P) {x : Fin n → ℂ} (hx : x ∈ LinearMap.range P.mulVecLin) :
    ∑ i, d i * Complex.normSq (x i) = ∑ i, t * Complex.normSq (x i) := by
  have hfix : P *ᵥ x = x := by
    obtain ⟨y, rfl⟩ := hx
    change P *ᵥ (P *ᵥ y) = P *ᵥ y
    rw [mulVec_mulVec, hPP]
  have hrow : star x ᵥ* P = star x := by
    calc
      star x ᵥ* P = star x ᵥ* Pᴴ := by rw [hP.eq]
      _ = star (P *ᵥ x) := (star_mulVec P x).symm
      _ = star x := congrArg star hfix
  have hv := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ ↦ B *ᵥ x) hD
  change (P * Diag d * P) *ᵥ x = ((t : ℂ) • P) *ᵥ x at hv
  rw [← mulVec_mulVec, ← mulVec_mulVec, hfix, smul_mulVec, hfix] at hv
  have hq := congrArg (fun v : Fin n → ℂ ↦ star x ⬝ᵥ v) hv
  change star x ⬝ᵥ (P *ᵥ (Diag d *ᵥ x)) = star x ⬝ᵥ ((t : ℂ) • x) at hq
  rw [dotProduct_mulVec, hrow] at hq
  have term (s : ℝ) (z : ℂ) : star z * ((s : ℂ) * z) = (↑(s * Complex.normSq z) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_left_comm]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, dotProduct, Diag, mulVec_diagonal, Pi.star_apply, Pi.smul_apply,
    smul_eq_mul, term] using hq

/- An inequality between weighted sums holds at some index of nonzero weight. -/
private lemma exists_le_on_support {n : ℕ} {x : Fin n → ℂ} (hx : x ≠ 0) (a b : Fin n → ℝ)
    (h : ∑ i, a i * Complex.normSq (x i) ≤ ∑ i, b i * Complex.normSq (x i)) :
    ∃ i, x i ≠ 0 ∧ a i ≤ b i := by
  by_contra! hlt
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! hall
    exact hx (funext hall)
  apply h.not_gt
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : x i = 0
    · simp [hi]
    · exact mul_le_mul_of_nonneg_right (hlt i hi).le (Complex.normSq_nonneg _)
  · exact ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right (hlt j hj) (Complex.normSq_pos.mpr hj)⟩

/- A rank-`k` scalar compression of a descending real diagonal lies between its
`k`th smallest and `k`th largest entries. -/
private theorem diag_bounds {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : Fin n → ℝ) (hd : Antitone d)
    (t : ℝ) (h : Has (Diag d) k t) : d ⟨n - k, by omega⟩ ≤ t ∧ t ≤ d ⟨k - 1, by omega⟩ := by
  obtain ⟨P, hP, hPP, hr, hD⟩ := h
  have hm : k - 1 < P.rank := by omega
  constructor
  · let e (j : Fin (k - 1)) : Fin n := ⟨n - 1 - j.val, by omega⟩
    obtain ⟨x, hx, hne, hz⟩ := exists_range_vanishing P e hm
    obtain ⟨i, hi, hit⟩ := exists_le_on_support hne d (fun _ ↦ t)
      (range_weighted_sum d t hP hPP hD hx).le
    apply le_trans (hd (show i ≤ ⟨n - k, by omega⟩ from ?_)) hit
    change i.val ≤ n - k
    by_contra! hlt
    let j : Fin (k - 1) := ⟨n - 1 - i.val, by omega⟩
    have he : e j = i := Fin.ext (by dsimp [e, j]; omega)
    exact hi (he ▸ hz j)
  · let e (j : Fin (k - 1)) : Fin n := ⟨j.val, by omega⟩
    obtain ⟨x, hx, hne, hz⟩ := exists_range_vanishing P e hm
    obtain ⟨i, hi, hti⟩ := exists_le_on_support hne (fun _ ↦ t) d
      (range_weighted_sum d t hP hPP hD hx).ge
    apply le_trans hti (hd (show ⟨k - 1, by omega⟩ ≤ i from ?_))
    change k - 1 ≤ i.val
    by_contra! hlt
    exact hi (hz ⟨i.val, hlt⟩)

/- Pair indices bracketing `t`, with no endpoint shared by distinct pairs.
In the overlap `n - k ≤ j < k`, both endpoints are `j` and `d j = t`. -/
private theorem separated_pairs {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (d : Fin n → ℝ)
    (hd : Antitone d) (t : ℝ) (hlo : d ⟨n - k, by omega⟩ ≤ t)
    (hhi : t ≤ d ⟨k - 1, by omega⟩) :
    ∃ hi lo : Fin k → Fin n, (∀ j, d (lo j) ≤ t ∧ t ≤ d (hi j)) ∧
      ∀ i j : Fin k, i ≠ j →
        hi i ≠ hi j ∧ hi i ≠ lo j ∧ lo i ≠ hi j ∧ lo i ≠ lo j := by
  let hi (j : Fin k) : Fin n := ⟨j.val, by omega⟩
  let lo (j : Fin k) : Fin n :=
    ⟨if j.val < n - k then n - 1 - j.val else j.val, by split <;> omega⟩
  refine ⟨hi, lo, ?_, ?_⟩
  · intro j
    refine ⟨(hd ?_).trans hlo, hhi.trans (hd ?_)⟩
    · change n - k ≤ (if j.val < n - k then n - 1 - j.val else j.val)
      split <;> omega
    · change j.val ≤ k - 1
      omega
  · -- A reflected endpoint is at least `k`; an unreflected endpoint keeps its column index.
    have cross (a b : Fin k) (hab : a ≠ b) : hi a ≠ lo b := by
      have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      intro h
      have he := congrArg Fin.val h
      change a.val = (if b.val < n - k then n - 1 - b.val else b.val) at he
      split at he <;> omega
    intro i j hij
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    refine ⟨fun h ↦ hne (congrArg (Fin.val (n := n)) h), cross i j hij,
      (cross j i hij.symm).symm, ?_⟩
    intro h
    have he := congrArg Fin.val h
    change (if i.val < n - k then n - 1 - i.val else i.val) =
      (if j.val < n - k then n - 1 - j.val else j.val) at he
    split at he <;> split at he <;> omega

/- A unit column supported on two coordinates whose diagonal average is `t`. -/
private theorem exists_pair_column {n : ℕ} (d : Fin n → ℝ) (t : ℝ) (h l : Fin n)
    (hlo : d l ≤ t) (hhi : t ≤ d h) :
    ∃ v : Fin n → ℝ, (∀ x, x ≠ h → x ≠ l → v x = 0) ∧
      (∑ x, v x ^ 2) = 1 ∧ (∑ x, d x * v x ^ 2) = t := by
  by_cases he : d h = d l
  · have ht : t = d h := le_antisymm hhi (he ▸ hlo)
    let v (x : Fin n) : ℝ := if x = h then 1 else 0
    have havg (w : Fin n → ℝ) : (∑ x, w x * v x ^ 2) = w h := by
      calc
        _ = ∑ x, if x = h then w x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x = h <;> simp [v, hx]
        _ = w h := by simp
    exact ⟨v, fun x hx _ ↦ by simp [v, hx], by simpa using havg (fun _ ↦ 1),
      (havg d).trans ht.symm⟩
  · have hlt : d l < d h := lt_of_le_of_ne (hlo.trans hhi) (Ne.symm he)
    have hden : 0 < d h - d l := sub_pos.mpr hlt
    have hne : h ≠ l := fun e ↦ he (congrArg d e)
    let a := Real.sqrt ((t - d l) / (d h - d l))
    let b := Real.sqrt ((d h - t) / (d h - d l))
    have ha : a ^ 2 = (t - d l) / (d h - d l) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hlo) hden.le)
    have hb : b ^ 2 = (d h - t) / (d h - d l) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hhi) hden.le)
    let v (x : Fin n) := if x = h then a else if x = l then b else 0
    have havg (w : Fin n → ℝ) : (∑ x, w x * v x ^ 2) = w h * a ^ 2 + w l * b ^ 2 := by
      calc
        _ = ∑ x, ((if x = h then w x * a ^ 2 else 0) +
            (if x = l then w x * b ^ 2 else 0)) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x = h
          · subst x
            simp [v, hne]
          · by_cases hl : x = l
            · subst x
              simp [v, hne.symm]
            · simp [v, hx, hl]
        _ = _ := by simp [Finset.sum_add_distrib]
    refine ⟨v, fun x hx hl ↦ by simp [v, hx, hl], ?_, ?_⟩
    · have havg₁ := havg (fun _ ↦ 1)
      simp only [one_mul] at havg₁
      rw [havg₁, ha, hb, ← add_div]
      exact (div_eq_one_iff_eq hden.ne').mpr (by ring)
    · rw [havg, ha, hb]
      field_simp [hden.ne']
      ring

/- Disjoint bracketing coordinate pairs give orthonormal columns compressing `Diag d` to `t`. -/
private theorem paired_columns {n k : ℕ} (d : Fin n → ℝ) (t : ℝ) (hi lo : Fin k → Fin n)
    (hbr : ∀ j, d (lo j) ≤ t ∧ t ≤ d (hi j))
    (hsep : ∀ i j : Fin k, i ≠ j → hi i ≠ hi j ∧ hi i ≠ lo j ∧ lo i ≠ hi j ∧ lo i ≠ lo j) :
    ∃ V : Matrix (Fin n) (Fin k) ℂ, Vᴴ * V = 1 ∧
      Vᴴ * Diag d * V = (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  classical
  choose v hsupp hnorm hdiag using fun j ↦
    exists_pair_column d t (hi j) (lo j) (hbr j).1 (hbr j).2
  have hcross (i j : Fin k) (hij : i ≠ j) (x : Fin n) : v i x * v j x = 0 := by
    obtain ⟨hhh, hhl, hlh, hll⟩ := hsep i j hij
    by_cases hx : x = hi i
    · subst x
      rw [hsupp j _ hhh hhl, mul_zero]
    by_cases hl : x = lo i
    · subst x
      rw [hsupp j _ hlh hll, mul_zero]
    rw [hsupp i x hx hl, zero_mul]
  have hgram (w : Fin n → ℝ) (i j : Fin k) :
      (∑ x, v i x * w x * v j x) = if i = j then ∑ x, w x * v i x ^ 2 else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte]
      apply Finset.sum_congr rfl
      intro x _
      ring
    · simp only [hij, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro x _
      rw [mul_comm (v i x) (w x), mul_assoc, hcross i j hij x, mul_zero]
  let V : Matrix (Fin n) (Fin k) ℂ := Matrix.of fun x j ↦ (v j x : ℂ)
  refine ⟨V, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [V, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      Complex.conj_ofReal]
    have h := hgram (fun _ ↦ 1) i j
    simp only [mul_one, one_mul, hnorm] at h
    split_ifs at h ⊢ <;> exact_mod_cast h
  · ext i j
    rw [Matrix.mul_apply]
    simp only [Diag, Matrix.mul_diagonal, V, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    have h := hgram d i j
    rw [hdiag] at h
    split_ifs at h ⊢ <;> simp only [mul_one, mul_zero] <;> exact_mod_cast h

private lemma has_of_columns {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ)
    (V : Matrix (Fin n) (Fin k) ℂ) (hV : Vᴴ * V = 1)
    (hC : Vᴴ * A * V = (t : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)) : Has A k t := by
  refine ⟨V * Vᴴ, ?_, ?_, ?_, ?_⟩
  · change (V * Vᴴ)ᴴ = V * Vᴴ
    simp
  · calc
      V * Vᴴ * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by rw [hV, Matrix.mul_one]
  · rw [Matrix.rank_self_mul_conjTranspose, ← Matrix.rank_conjTranspose_mul_self V, hV]
    simp
  · calc
      V * Vᴴ * A * (V * Vᴴ) = V * (Vᴴ * A * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = (t : ℂ) • (V * Vᴴ) := by rw [hC, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

end ScalarCompression

open ScalarCompression in
/-- **Rank-$k$ numerical range of a Hermitian matrix.** Let $A$ be a complex Hermitian matrix
of order $n$, with eigenvalues $a_1\le\cdots\le a_n$ counted with multiplicity. For
$1\le k\le n$ and real $t$, there exists a rank-$k$ orthogonal projection $P$ with $PAP=tP$
if and only if $a_k\le t\le a_{n-k+1}$. Thus the set of such real $t$ is empty if the
endpoints cross and is a single point if they coincide. In Lean the eigenvalues are Mathlib's
`eigenvalues₀`, listed in decreasing order from index $0$, so $a_k$ and $a_{n-k+1}$ are the
entries at indices $n-k$ and $k-1$.

Source: M.-D. Choi, D. W. Kribs and K. Życzkowski, *Higher-rank numerical ranges and
compression problems*, Linear Algebra Appl. 418 (2006), nos. 2–3, 828–839
(https://doi.org/10.1016/j.laa.2006.03.019), read in
[arXiv:math/0511278v1](https://arxiv.org/pdf/math/0511278v1), Eq. (1), p. 1 and §2,
Theorem 2.4(a)–(b), p. 4, and its proof, Eqs. (10)–(13) and the construction after them,
pp. 4–6. Their theorem assumes the range is nonempty, but the proof does not use this: it
shows that every such scalar lies in $[a_k,a_{n-k+1}]$, so that the range is empty when
$a_k>a_{n-k+1}$ (remark after Eq. (13)), and it builds the projections when
$a_k\le t\le a_{n-k+1}$. For $2k>n$ the source only says that the construction is
analogous; the explicit construction in that case is derived here. -/
public theorem Matrix.IsHermitian.exists_rank_projection_compression_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ Fintype.card ι) (t : ℝ) :
    (∃ P : Matrix ι ι ℂ, P.IsHermitian ∧ P * P = P ∧ P.rank = k ∧
      P * A * P = (t : ℂ) • P) ↔
    hA.eigenvalues₀ ⟨Fintype.card ι - k, by omega⟩ ≤ t ∧
      t ≤ hA.eigenvalues₀ ⟨k - 1, by omega⟩ := by
  change Has A k t ↔ _
  rw [has_diagonal_iff hA]
  constructor
  · exact diag_bounds hk hkn _ hA.eigenvalues₀_antitone t
  · rintro ⟨hl, hu⟩
    obtain ⟨hi, lo, hb, hs⟩ := separated_pairs hk hkn _ hA.eigenvalues₀_antitone t hl hu
    obtain ⟨V, hV, hC⟩ := paired_columns _ t hi lo hb hs
    exact has_of_columns _ t V hV hC
