/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.WignerSemicircle.MomentProduct
public import MathlibExt.Probability.WignerSemicircle.WalkBounds

/-!
# Variance of the moments of a Wigner matrix with bounded entries

For an array `X i j` (`i, j ∈ ℕ`) of measurable random variables bounded by a constant, whose
entries `X i j`, `i ≤ j`, are independent and centred, the variance of the `k`-th moment
`n⁻¹ tr (W_n / √n)^k` of the empirical spectral measure is `O(n⁻²)` (Anderson, Guionnet and
Zeitouni, *An Introduction to Random Matrices*, Lemma 2.1.7).

The variance of `traceMoment X n k = c_n ∑_w ∏_t X (e_t)` is `c_n²` times the sum of the
covariances of the walk products of all pairs of closed walks `(w₁, w₂)`. By the independence of
the entries, such a covariance vanishes unless the two walks share an edge and together traverse
each of their edges at least twice; such a pair visits at most `k` vertices, and there are at most
`(n + 1)^k k^(2k)` such pairs.
-/

@[expose] public section

namespace MathlibExt.Probability.WignerSemicircle

open MeasureTheory ProbabilityTheory Finset

namespace MomentVariance

variable {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}

/-- The product `∏_t X (e_t)` of the entries of `X` along the closed walk `w`, where `e_t` is the
edge of step `t`. -/
private noncomputable def walkProd (X : ℕ → ℕ → Ω → ℝ) (w : Fin k → ℕ) (ω : Ω) : ℝ :=
  ∏ t, X (walkEdge w t).1 (walkEdge w t).2 ω

/-- A walk product of measurable entries is measurable. -/
private theorem measurable_walkProd {X : ℕ → ℕ → Ω → ℝ} (hmeas : ∀ i j, Measurable (X i j))
    (w : Fin k → ℕ) : Measurable (walkProd X w) :=
  Finset.measurable_prod _ fun _ _ => hmeas _ _

omit [MeasurableSpace Ω] in
/-- A walk product of length `k` of entries bounded by `B` is bounded by `|B| ^ k`. -/
private theorem abs_walkProd_le {X : ℕ → ℕ → Ω → ℝ} {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B)
    (w : Fin k → ℕ) (ω : Ω) : |walkProd X w ω| ≤ |B| ^ k := by
  rw [walkProd, Finset.abs_prod]
  calc ∏ t, |X (walkEdge w t).1 (walkEdge w t).2 ω| ≤ ∏ _t : Fin k, |B| :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          (fun _ _ => (hbdd _ _ ω).trans (le_abs_self B))
    _ = |B| ^ k := by simp

/-- A walk product of measurable bounded entries is square integrable. -/
private theorem memLp_walkProd (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (hmeas : ∀ i j, Measurable (X i j)) {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B)
    (w : Fin k → ℕ) : MemLp (walkProd X w) 2 μ :=
  MemLp.of_bound (measurable_walkProd hmeas w).aestronglyMeasurable (|B| ^ k)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_walkProd_le hbdd w ω)

/-- The integral of a function bounded by `C` against a probability measure is bounded by `C`. -/
private theorem abs_integral_le_of_abs_le (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    {C : ℝ} (h : ∀ ω, |f ω| ≤ C) : |∫ ω, f ω ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h ω)
  simpa [Real.norm_eq_abs] using this

/-- An edge is not traversed by a closed walk iff its multiplicity is `0`. -/
private theorem edgeMult_eq_zero_iff (w : Fin k → ℕ) (p : ℕ × ℕ) :
    edgeMult w p = 0 ↔ p ∉ walkEdges w := by
  simp [edgeMult, walkEdges, Finset.filter_eq_empty_iff]

/-- An edge of a closed walk is written with its smaller end first. -/
private theorem fst_le_snd_of_mem_walkEdges {w : Fin k → ℕ} {p : ℕ × ℕ} (hp : p ∈ walkEdges w) :
    p.1 ≤ p.2 := by
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
  exact walkEdge_fst_le_snd w t

variable (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
  (hmeas : ∀ i j, Measurable (X i j))
  (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
  {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B)

include hmeas hindep hbdd

omit hbdd in
/-- The expectation of a walk product, as a product over the edges of a set `E` containing the
edges of the walk. -/
private theorem integral_walkProd_eq (w : Fin k → ℕ) {E : Finset (ℕ × ℕ)} (hE : walkEdges w ⊆ E) :
    ∫ ω, walkProd X w ω ∂μ = ∏ p ∈ E, ∫ ω, X p.1 p.2 ω ^ edgeMult w p ∂μ := by
  have h : ∫ ω, walkProd X w ω ∂μ =
      ∏ p ∈ walkEdges w, ∫ ω, X p.1 p.2 ω ^ edgeMult w p ∂μ :=
    integral_prod_eq_prod_integral_pow μ X hmeas hindep (walkEdge w)
      (walkEdge_fst_le_snd w)
  rw [h]
  refine Finset.prod_subset hE fun p _ hp => ?_
  rw [(edgeMult_eq_zero_iff w p).mpr hp]
  simp

omit hbdd [IsProbabilityMeasure μ] in
/-- The expectation of the product of two walk products, as a product over the union of their
edges. -/
private theorem integral_walkProd_mul_eq (w₁ w₂ : Fin k → ℕ) :
    ∫ ω, (walkProd X w₁ * walkProd X w₂) ω ∂μ =
      ∏ p ∈ walkEdges w₁ ∪ walkEdges w₂,
        ∫ ω, X p.1 p.2 ω ^ (edgeMult w₁ p + edgeMult w₂ p) ∂μ := by
  let e : Fin k ⊕ Fin k → ℕ × ℕ := Sum.elim (walkEdge w₁) (walkEdge w₂)
  have he : ∀ t, (e t).1 ≤ (e t).2 := by
    rintro (t | t)
    · exact walkEdge_fst_le_snd w₁ t
    · exact walkEdge_fst_le_snd w₂ t
  have h := integral_prod_eq_prod_integral_pow μ X hmeas hindep e he
  have hprod : ∀ ω, ∏ t, X (e t).1 (e t).2 ω = (walkProd X w₁ * walkProd X w₂) ω := by
    intro ω
    rw [Fintype.prod_sum_type]
    rfl
  have himage : univ.image e = walkEdges w₁ ∪ walkEdges w₂ := by
    ext p
    simp only [e, walkEdges, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
      Sum.exists, Sum.elim_inl, Sum.elim_inr]
  have hcard : ∀ p, (univ.filter fun t => e t = p).card = edgeMult w₁ p + edgeMult w₂ p := by
    intro p
    simp only [edgeMult, Finset.card_filter, Fintype.sum_sum_type, e, Sum.elim_inl,
      Sum.elim_inr]
    rfl
  simp_rw [hprod, himage, hcard] at h
  exact h

/-- The covariance of two walk products vanishes unless the two walks share an edge and together
traverse each of their edges at least twice. -/
private theorem covariance_walkProd_eq_zero
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0) (w₁ w₂ : Fin k → ℕ)
    (h : ¬ ((walkEdges w₁ ∩ walkEdges w₂).Nonempty ∧
      ∀ p ∈ walkEdges w₁ ∪ walkEdges w₂, 2 ≤ edgeMult w₁ p + edgeMult w₂ p)) :
    cov[walkProd X w₁, walkProd X w₂; μ] = 0 := by
  rw [covariance_eq_sub (memLp_walkProd μ hmeas hbdd w₁) (memLp_walkProd μ hmeas hbdd w₂),
    integral_walkProd_mul_eq μ hmeas hindep,
    integral_walkProd_eq μ hmeas hindep w₁ (E := walkEdges w₁ ∪ walkEdges w₂)
      Finset.subset_union_left,
    integral_walkProd_eq μ hmeas hindep w₂ (E := walkEdges w₁ ∪ walkEdges w₂)
      Finset.subset_union_right]
  set E := walkEdges w₁ ∪ walkEdges w₂ with hE
  have hzero : ∀ p : ℕ × ℕ, ∫ ω, X p.1 p.2 ω ^ 0 ∂μ = 1 := fun p => by simp
  by_cases hmult : ∀ p ∈ E, 2 ≤ edgeMult w₁ p + edgeMult w₂ p
  · have hdisj : walkEdges w₁ ∩ walkEdges w₂ = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp fun hne => h ⟨hne, hmult⟩
    rw [sub_eq_zero, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases h₁ : p ∈ walkEdges w₁
    · have h₂ : p ∉ walkEdges w₂ := fun h₂ => by
        have : p ∈ walkEdges w₁ ∩ walkEdges w₂ := Finset.mem_inter.mpr ⟨h₁, h₂⟩
        rw [hdisj] at this
        exact Finset.notMem_empty p this
      rw [(edgeMult_eq_zero_iff w₂ p).mpr h₂, add_zero, hzero, mul_one]
    · rw [(edgeMult_eq_zero_iff w₁ p).mpr h₁, zero_add, hzero, one_mul]
  · push Not at hmult
    obtain ⟨p, hp, hlt⟩ := hmult
    have hle : p.1 ≤ p.2 := by
      rcases Finset.mem_union.mp hp with hp' | hp'
      · exact fst_le_snd_of_mem_walkEdges hp'
      · exact fst_le_snd_of_mem_walkEdges hp'
    have hpos : edgeMult w₁ p + edgeMult w₂ p ≠ 0 := by
      intro h0
      rcases Finset.mem_union.mp hp with hp' | hp'
      · exact (edgeMult_eq_zero_iff w₁ p).mp (by omega) hp'
      · exact (edgeMult_eq_zero_iff w₂ p).mp (by omega) hp'
    have hone : ∫ ω, X p.1 p.2 ω ^ 1 ∂μ = 0 := by
      simp only [pow_one]
      exact hmean _ _ hle
    have hp0 : ∫ ω, X p.1 p.2 ω ^ (edgeMult w₁ p + edgeMult w₂ p) ∂μ = 0 := by
      rw [show edgeMult w₁ p + edgeMult w₂ p = 1 by omega]
      exact hone
    have hjoint : ∏ q ∈ E, ∫ ω, X q.1 q.2 ω ^ (edgeMult w₁ q + edgeMult w₂ q) ∂μ = 0 :=
      Finset.prod_eq_zero hp hp0
    rw [hjoint]
    rcases (show edgeMult w₁ p = 1 ∨ edgeMult w₂ p = 1 by omega) with h1 | h1
    · have hp1 : ∫ ω, X p.1 p.2 ω ^ edgeMult w₁ p ∂μ = 0 := by rw [h1]; exact hone
      have hP1 : ∏ q ∈ E, ∫ ω, X q.1 q.2 ω ^ edgeMult w₁ q ∂μ = 0 :=
        Finset.prod_eq_zero hp hp1
      rw [hP1, zero_mul, sub_zero]
    · have hp1 : ∫ ω, X p.1 p.2 ω ^ edgeMult w₂ p ∂μ = 0 := by rw [h1]; exact hone
      have hP1 : ∏ q ∈ E, ∫ ω, X q.1 q.2 ω ^ edgeMult w₂ q ∂μ = 0 :=
        Finset.prod_eq_zero hp hp1
      rw [hP1, mul_zero, sub_zero]

/-- The covariance of two walk products of length `k` is at most `2 |B|^(2k)` if the two walks
together visit at most `k` vertices, and at most `0` otherwise. -/
private theorem covariance_walkProd_le
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0) (w₁ w₂ : Fin k → ℕ) :
    cov[walkProd X w₁, walkProd X w₂; μ] ≤
      if (walkVertices w₁ ∪ walkVertices w₂).card ≤ k then 2 * (|B| ^ k * |B| ^ k) else 0 := by
  split_ifs with hc
  · rw [covariance_eq_sub (memLp_walkProd μ hmeas hbdd w₁) (memLp_walkProd μ hmeas hbdd w₂)]
    have h₁ : |∫ ω, (walkProd X w₁ * walkProd X w₂) ω ∂μ| ≤ |B| ^ k * |B| ^ k :=
      abs_integral_le_of_abs_le μ fun ω => by
        rw [Pi.mul_apply, abs_mul]
        exact mul_le_mul (abs_walkProd_le hbdd w₁ ω) (abs_walkProd_le hbdd w₂ ω)
          (abs_nonneg _) (pow_nonneg (abs_nonneg B) k)
    have h₂ : |(∫ ω, walkProd X w₁ ω ∂μ) * ∫ ω, walkProd X w₂ ω ∂μ| ≤ |B| ^ k * |B| ^ k := by
      rw [abs_mul]
      exact mul_le_mul (abs_integral_le_of_abs_le μ (abs_walkProd_le hbdd w₁))
        (abs_integral_le_of_abs_le μ (abs_walkProd_le hbdd w₂)) (abs_nonneg _)
        (pow_nonneg (abs_nonneg B) k)
    linarith [le_abs_self (∫ ω, (walkProd X w₁ * walkProd X w₂) ω ∂μ),
      neg_abs_le ((∫ ω, walkProd X w₁ ω ∂μ) * ∫ ω, walkProd X w₂ ω ∂μ)]
  · refine le_of_eq (covariance_walkProd_eq_zero μ hmeas hindep hbdd hmean w₁ w₂ ?_)
    rintro ⟨hshare, hmult⟩
    exact hc (card_walkVertices_union_le w₁ w₂ hshare hmult)

omit hmeas hindep hbdd

/-- The vertices visited by two walks in `Fin n` are the values of the appended map. -/
private theorem image_val_image_append {n : ℕ} (w₁ w₂ : Fin k → Fin n) :
    (univ.image (Fin.append w₁ w₂)).image Fin.val =
      walkVertices (fun s => (w₁ s : ℕ)) ∪ walkVertices (fun s => (w₂ s : ℕ)) := by
  ext x
  simp only [walkVertices, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    induction i using Fin.addCases with
    | left j => exact Or.inl ⟨j, by rw [Fin.append_left]⟩
    | right j => exact Or.inr ⟨j, by rw [Fin.append_right]⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, ⟨Fin.castAdd k j, rfl⟩, by rw [Fin.append_left]⟩
    · exact ⟨_, ⟨Fin.natAdd k j, rfl⟩, by rw [Fin.append_right]⟩

/-- There are at most `(n + 1)^k k^(2k)` pairs of walks of length `k` in `Fin n` that together
visit at most `k` vertices. -/
private theorem sum_sum_ite_le {n : ℕ} {a : ℝ} (ha : 0 ≤ a) :
    ∑ w₁ : Fin k → Fin n, ∑ w₂ : Fin k → Fin n,
      (if (walkVertices (fun s => (w₁ s : ℕ)) ∪ walkVertices (fun s => (w₂ s : ℕ))).card ≤ k
        then a else 0) ≤ a * (((n : ℝ) + 1) ^ k * (k : ℝ) ^ (k + k)) := by
  let g : (Fin (k + k) → Fin n) → ℝ := fun v => if (univ.image v).card ≤ k then a else 0
  have hcard : ∀ w₁ w₂ : Fin k → Fin n,
      (walkVertices (fun s => (w₁ s : ℕ)) ∪ walkVertices (fun s => (w₂ s : ℕ))).card =
        (univ.image (Fin.append w₁ w₂)).card := by
    intro w₁ w₂
    rw [← image_val_image_append w₁ w₂, Finset.card_image_of_injective _ Fin.val_injective]
  have key : ∑ v, g v = ∑ w₁ : Fin k → Fin n, ∑ w₂ : Fin k → Fin n, g (Fin.append w₁ w₂) := by
    rw [← Equiv.sum_comp (Fin.appendEquiv k k) g, Fintype.sum_prod_type]
    rfl
  have hsum : ∑ v, g v =
      ((univ.filter fun v : Fin (k + k) → Fin n => (univ.image v).card ≤ k).card : ℝ) * a := by
    simp only [g]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hN : ((univ.filter fun v : Fin (k + k) → Fin n => (univ.image v).card ≤ k).card : ℝ) ≤
      ((n : ℝ) + 1) ^ k * (k : ℝ) ^ (k + k) := by
    exact_mod_cast card_filter_card_image_le (k + k) n k
  simp_rw [hcard]
  change ∑ w₁ : Fin k → Fin n, ∑ w₂ : Fin k → Fin n, g (Fin.append w₁ w₂) ≤ _
  rw [← key, hsum]
  exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hN ha)

end MomentVariance

open MomentVariance in
/-- **The moments of a Wigner matrix have variance `O(n⁻²)`.** Let `X i j` (`i, j ∈ ℕ`) be
measurable random variables bounded by `B`, with the entries `X i j`, `i ≤ j`, independent and of
mean `0`. Then for every `k` there is `C` with `Var (traceMoment X n k) ≤ C / n²` for every
`n ≥ 1`. -/
theorem exists_variance_traceMoment_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → ℕ → Ω → ℝ) (hmeas : ∀ i j, Measurable (X i j))
    (hindep : iIndepFun (fun ij : {p : ℕ × ℕ // p.1 ≤ p.2} => X ij.val.1 ij.val.2) μ)
    {B : ℝ} (hbdd : ∀ i j ω, |X i j ω| ≤ B)
    (hmean : ∀ i j, i ≤ j → ∫ ω, X i j ω ∂μ = 0) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → variance (traceMoment X n k) μ ≤ C / (n : ℝ) ^ 2 := by
  -- Mutual independence forces `μ` to be a probability measure.
  have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
  set a : ℝ := 2 * (|B| ^ k * |B| ^ k) with ha_def
  have ha : 0 ≤ a := by positivity
  refine ⟨a * 2 ^ k * (k : ℝ) ^ (k + k), fun n hn0 => ?_⟩
  set c : ℝ := ((n : ℝ) * Real.sqrt n ^ k)⁻¹ with hc_def
  have hT : traceMoment X n k =
      fun ω => c * ∑ w : Fin k → Fin n, walkProd X (fun s => (w s : ℕ)) ω := rfl
  have hY : Measurable fun ω => ∑ w : Fin k → Fin n, walkProd X (fun s => (w s : ℕ)) ω :=
    Finset.measurable_sum _ fun w _ => measurable_walkProd hmeas _
  have hL : ∀ w : Fin k → Fin n, MemLp (walkProd X (fun s => (w s : ℕ))) 2 μ :=
    fun w => memLp_walkProd μ hmeas hbdd _
  have hcov := covariance_fun_sum_fun_sum (μ := μ)
    (X := fun w : Fin k → Fin n => walkProd X (fun s => (w s : ℕ)))
    (Y := fun w : Fin k → Fin n => walkProd X (fun s => (w s : ℕ))) hL hL
  simp only at hcov
  rw [hT, variance_const_mul, ← covariance_self hY.aemeasurable, hcov]
  have hS : ∑ w₁ : Fin k → Fin n, ∑ w₂ : Fin k → Fin n,
      cov[walkProd X (fun s => (w₁ s : ℕ)), walkProd X (fun s => (w₂ s : ℕ)); μ] ≤
        a * (((n : ℝ) + 1) ^ k * (k : ℝ) ^ (k + k)) :=
    (Finset.sum_le_sum fun w₁ _ => Finset.sum_le_sum fun w₂ _ =>
      covariance_walkProd_le μ hmeas hindep hbdd hmean _ _).trans (sum_sum_ite_le ha)
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn0
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have hc : c ^ 2 = ((n : ℝ) ^ 2 * (n : ℝ) ^ k)⁻¹ := by
    rw [hc_def, inv_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
      Real.sq_sqrt (Nat.cast_nonneg n)]
  have h2 : ((n : ℝ) + 1) ^ k ≤ 2 ^ k * (n : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  calc c ^ 2 * ∑ w₁ : Fin k → Fin n, ∑ w₂ : Fin k → Fin n,
        cov[walkProd X (fun s => (w₁ s : ℕ)), walkProd X (fun s => (w₂ s : ℕ)); μ]
      ≤ c ^ 2 * (a * (((n : ℝ) + 1) ^ k * (k : ℝ) ^ (k + k))) :=
        mul_le_mul_of_nonneg_left hS (sq_nonneg c)
    _ ≤ c ^ 2 * (a * (2 ^ k * (n : ℝ) ^ k * (k : ℝ) ^ (k + k))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2 (by positivity)) ha) (sq_nonneg c)
    _ = a * 2 ^ k * (k : ℝ) ^ (k + k) / (n : ℝ) ^ 2 := by
        rw [hc]
        field_simp

end MathlibExt.Probability.WignerSemicircle
