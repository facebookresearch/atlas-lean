/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.SimultaneousVisits
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.EntropySemicontinuity
public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.Rigidity

/-!
# Exceptions to Littlewood's conjecture: trivial root subgroups

A root subgroup `U_{ij}` is *trivial* for a measure `μ` on the space of lattices when, for some
conull set `X'`, no `u_{ij}(r)` with `r ≠ 0` carries a point of `X'` into `X'`. This says more than
that `X'` meets each orbit of `U_{ij}` in at most one point: no point of `X'` is fixed by a
nontrivial element of `U_{ij}` either.

For a diagonal-invariant probability measure and a trivial `U_{ij}` there is a conull set such that,
whenever `x` and `f • x` both belong to it and `f = a u_{ij}(r)` with `a` diagonal, `r = 0`
(`IsTrivialRoot.exists_conull_diag`). For each fixed diagonal `b` there is also such a conull set
for the condition that `bⁿ f b⁻ⁿ` converges to `a u_{ij}(r)` with `a` diagonal
(`IsTrivialRoot.exists_conull_limit`).

If a regular diagonal element maps a compact set of full measure into itself and all the root
subgroups it contracts are trivial, its entropy is zero (`ksEntropy_eq_zero_of_isTrivialRoot`).

## References

* [M. Einsiedler, A. Katok and E. Lindenstrauss, *Invariant measures and the set of exceptions to
  Littlewood's conjecture* (Proposition 3.1)][einsiedler2006invariant], credited there to Katok and
  Spatzier, for the relation between the entropy and the conditional measures on the orbits of the
  root subgroups; only the case of entropy zero is formalized here
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix
open SimultaneousVisits
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal

/-- The root subgroup `U_{ij}` is trivial for `μ`: for some conull set `X'`, no `u_{ij}(r)` with `r
≠ 0` carries a point of `X'` into `X'`. So `X'` meets each orbit of `U_{ij}` in at most one point,
and contains no point fixed by a nontrivial element of `U_{ij}`. -/
def IsTrivialRoot (μ : Measure X) {i j : Fin 3} (hij : i ≠ j) : Prop :=
  ∃ X' : Set X, μ X'ᶜ = 0 ∧ ∀ x ∈ X', ∀ r : ℝ, rootG hij r • x ∈ X' → r = 0

/-- Conjugating a root element of `U_{ij}` by a diagonal element multiplies its parameter by the
exponential of the difference of the exponents at `i` and at `j`. -/
theorem aG_mul_rootG {i j : Fin 3} (hij : i ≠ j) (s t r : ℝ) :
    aG s t * rootG hij r = rootG hij (Real.exp (ex s t i - ex s t j) * r) * aG s t := by
  have hd : ((aG s t : G) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal fun k ↦ Real.exp (ex s t k) := by
    simpa using coe_aG_pow s t 1
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hd]
  change Matrix.diagonal _ * Matrix.transvection i j r =
    Matrix.transvection i j (Real.exp (ex s t i - ex s t j) * r) * Matrix.diagonal _
  ext k l
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transvection, Matrix.transvection,
    Matrix.add_apply, Matrix.add_apply, Matrix.single_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hkl : k = l
  · subst hkl
    have : ¬ (i = k ∧ j = k) := fun h ↦ hij (h.1.trans h.2.symm)
    simp [this]
  · by_cases h : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h
      simp only [hkl, ↓reduceIte, and_self, zero_add]
      rw [mul_right_comm, ← Real.exp_add, sub_add_cancel]
    · simp [h, hkl]

/-- For `a = aG s t`, `aⁿ u_{ij}(r) x = u_{ij}(lamⁿ r) aⁿ x`, where `lam` is the exponential of the
difference of the exponents of `a` at `i` and at `j`. -/
theorem aG_pow_smul_rootG {i j : Fin 3} (hij : i ≠ j) (s t : ℝ) (n : ℕ) (r : ℝ) (x : X) :
    aG s t ^ n • rootG hij r • x =
      rootG hij (Real.exp (ex s t i - ex s t j) ^ n * r) • aG s t ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_smul, ih, smul_smul, aG_mul_rootG, mul_smul, mul_smul, pow_succ', mul_assoc]

/-- For a diagonal-invariant probability measure, a trivial root subgroup stays trivial after
composing with the diagonal group: some conull set contains no two points `x` and `a u_{ij}(r) x`
with `a` diagonal and `r ≠ 0`. -/
private theorem IsTrivialRoot.exists_conull_diag {μ : Measure X} [IsProbabilityMeasure μ]
    (hinv : AInv μ) {i j : Fin 3} {hij : i ≠ j} (h : IsTrivialRoot μ hij) :
    ∃ F : Set X, MeasurableSet F ∧ μ Fᶜ = 0 ∧
      ∀ x ∈ F, ∀ s t r : ℝ, aG s t • rootG hij r • x ∈ F → r = 0 := by
  obtain ⟨X', hX', htriv⟩ := h
  set B : Set X := toMeasurable μ X'ᶜ with hB
  have hBm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB0 : μ B = 0 := by rw [hB, measure_toMeasurable, hX']
  have hBX : ∀ x, x ∉ B → x ∈ X' := fun x hx ↦ by
    by_contra hc
    exact hx (subset_toMeasurable μ _ hc)
  have hcont : Continuous fun q : X × (ℝ × ℝ) ↦ aG q.2.1 q.2.2 • q.1 :=
    (continuous_aG.comp continuous_snd).smul continuous_fst
  set N : Set (X × (ℝ × ℝ)) := (fun q ↦ aG q.2.1 q.2.2 • q.1) ⁻¹' B with hN
  have hNm : MeasurableSet N := hBm.preimage hcont.measurable
  have hN0 : (μ.prod (volume : Measure (ℝ × ℝ))) N = 0 := by
    rw [Measure.prod_apply_symm hNm]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun p ↦ ?_)
    change μ ((fun x : X ↦ aG p.1 p.2 • x) ⁻¹' B) = 0
    rw [(hinv p.1 p.2).measure_preimage hBm.nullMeasurableSet, hB0]
  have hae : ∀ᵐ x ∂μ, volume (Prod.mk x ⁻¹' N) = 0 := Measure.measure_ae_null_of_prod_null hN0
  refine ⟨{x | volume (Prod.mk x ⁻¹' N) = 0},
    measurable_measure_prodMk_left hNm (measurableSet_singleton 0), ae_iff.1 hae, ?_⟩
  intro x hx s t r hy
  -- pairs `p` with `a_p x ∈ B`, and with `a_{p - (s, t)} (a u x) ∈ B`, are null
  have hy' : volume ((fun p : ℝ × ℝ ↦ p + (-s, -t)) ⁻¹'
      (Prod.mk (aG s t • rootG hij r • x) ⁻¹' N)) = 0 := by
    rw [measure_preimage_add_right]
    exact hy
  have hunion := measure_union_null hx hy'
  obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ, p ∉ Prod.mk x ⁻¹' N ∪ (fun p : ℝ × ℝ ↦ p + (-s, -t)) ⁻¹'
      (Prod.mk (aG s t • rootG hij r • x) ⁻¹' N) := by
    by_contra! hc
    have : (volume : Measure (ℝ × ℝ)) Set.univ = 0 :=
      measure_mono_null (fun p _ ↦ hc p) hunion
    exact absurd this (by simp)
  have h1 : aG p.1 p.2 • x ∈ X' := hBX _ fun h ↦ hp (Or.inl h)
  have h2 : aG (p.1 + -s) (p.2 + -t) • aG s t • rootG hij r • x ∈ X' :=
    hBX _ fun h ↦ hp (Or.inr h)
  have hmul : aG (p.1 + -s) (p.2 + -t) * aG s t = aG p.1 p.2 := by
    rw [aG_mul_aG, neg_add_cancel_right, neg_add_cancel_right]
  rw [smul_smul, hmul, smul_smul, aG_mul_rootG, mul_smul] at h2
  have h3 := htriv _ h1 _ h2
  exact (mul_eq_zero.1 h3).resolve_left (Real.exp_pos _).ne'

/-- Let `U_{ij}` be trivial for a diagonal-invariant probability measure, and let `b` be a diagonal
element. There is a conull set with the following property: if `x` and `f • x` lie in it and the
conjugates `bⁿ f b⁻ⁿ` converge to `a u_{ij}(r)` with `a` diagonal, then `r = 0`. -/
theorem IsTrivialRoot.exists_conull_limit {μ : Measure X} [IsProbabilityMeasure μ]
    (hinv : AInv μ) {i j : Fin 3} {hij : i ≠ j} (h : IsTrivialRoot μ hij) (s₀ t₀ : ℝ) :
    ∃ Z' : Set X, μ Z'ᶜ = 0 ∧ ∀ x ∈ Z', ∀ f : G, f • x ∈ Z' → ∀ s t r : ℝ,
      Tendsto (fun n : ℕ ↦ aG s₀ t₀ ^ n * f * (aG s₀ t₀ ^ n)⁻¹) atTop
        (𝓝 (aG s t * rootG hij r)) → r = 0 := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨F, hFm, hF0, hF⟩ := h.exists_conull_diag hinv
  have hKex : ∀ m : ℕ, ∃ K ⊆ F, IsCompact K ∧ μ (F \ K) < (1 / 2 : ℝ≥0∞) ^ m := fun m ↦
    hFm.exists_isCompact_sdiff_lt (measure_ne_top _ _) (by simp)
  choose K hKF hKc hKμ using hKex
  have hsum : ∑' m, μ (K m)ᶜ ≠ ⊤ := by
    have hle : ∀ m, μ (K m)ᶜ ≤ (1 / 2 : ℝ≥0∞) ^ m := by
      intro m
      have hsub : (K m)ᶜ ⊆ Fᶜ ∪ F \ K m := by
        intro x hx
        by_cases hxF : x ∈ F
        · exact Or.inr ⟨hxF, hx⟩
        · exact Or.inl hxF
      calc μ (K m)ᶜ ≤ μ Fᶜ + μ (F \ K m) := (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ (1 / 2 : ℝ≥0∞) ^ m := by rw [hF0, zero_add]; exact (hKμ m).le
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
    rw [ENNReal.tsum_geometric]
    simp
  obtain ⟨Z', hZ', hvis⟩ := exists_conull_frequently_mem_and_mem μ (hinv s₀ t₀)
    (fun m ↦ (hKc m).isClosed.measurableSet) hsum
  refine ⟨Z', hZ', fun x hx f hy s t r hlim ↦ ?_⟩
  obtain ⟨m, hm⟩ := (hvis x hx _ hy).exists
  obtain ⟨φ, hφ, hφK⟩ := extraction_of_frequently_atTop hm
  obtain ⟨z, hz, ψ, hψ, hψz⟩ := (hKc m).tendsto_subseq fun n ↦ (hφK n).1
  have hθ : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hlim2 : Tendsto (fun n ↦ (aG s₀ t₀ ^ (φ (ψ n)) * f * (aG s₀ t₀ ^ (φ (ψ n)))⁻¹) •
      (fun x : X ↦ aG s₀ t₀ • x)^[φ (ψ n)] x) atTop (𝓝 ((aG s t * rootG hij r) • z)) :=
    (hlim.comp hθ).smul hψz
  have hmem : (aG s t * rootG hij r) • z ∈ K m := by
    refine (hKc m).isClosed.mem_of_tendsto hlim2 (Eventually.of_forall fun n ↦ ?_)
    have h2 := (hφK (ψ n)).2
    rw [smul_iterate_apply] at h2 ⊢
    rwa [mul_smul, inv_smul_smul, mul_smul]
  exact hF z (hKF m hz) s t r (by rw [← mul_smul]; exact hKF m hmem)

/-- Conjugating `f` by the `n`-th power of a diagonal element multiplies its entry at `(k, l)` by
the exponential of `n` times the difference of the exponents at `k` and at `l`. -/
theorem conj_aG_pow_apply (s t : ℝ) (n : ℕ) (f : G) (k l : Fin 3) :
    ((aG s t ^ n * f * (aG s t ^ n)⁻¹ : G) : Matrix (Fin 3) (Fin 3) ℝ) k l =
      Real.exp (n * (ex s t k - ex s t l)) * (f : Matrix (Fin 3) (Fin 3) ℝ) k l := by
  set M := aG s t ^ n * f * (aG s t ^ n)⁻¹ with hM
  have hmul : M * aG s t ^ n = aG s t ^ n * f := by rw [hM, inv_mul_cancel_right]
  have he := congrFun (congrFun (congrArg
    (fun g : G ↦ (g : Matrix (Fin 3) (Fin 3) ℝ)) hmul) k) l
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_aG_pow, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at he
  rw [mul_sub, Real.exp_sub, div_mul_eq_mul_div, eq_div_iff (Real.exp_pos _).ne', he]

/-- If the entries of `f` that `aG s t` expands are zero, the conjugates of `f` by its powers
converge to the element `g` that has the entries of `f` at the pairs of indices with equal
exponents, and zero elsewhere. -/
theorem tendsto_conj_aG_pow {s t : ℝ} {f g : G}
    (hf : ∀ k l, ex s t l < ex s t k → (f : Matrix (Fin 3) (Fin 3) ℝ) k l = 0)
    (hg : ∀ k l, (g : Matrix (Fin 3) (Fin 3) ℝ) k l =
      if ex s t k = ex s t l then (f : Matrix (Fin 3) (Fin 3) ℝ) k l else 0) :
    Tendsto (fun n : ℕ ↦ aG s t ^ n * f * (aG s t ^ n)⁻¹) atTop (𝓝 g) := by
  refine (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 3)
    (R := ℝ)).isInducing.tendsto_nhds_iff.2 ?_
  refine tendsto_pi_nhds.2 fun k ↦ tendsto_pi_nhds.2 fun l ↦ ?_
  have hfun : (fun n : ℕ ↦ (Subtype.val ∘ fun n : ℕ ↦ aG s t ^ n * f * (aG s t ^ n)⁻¹) n k l) =
      fun n : ℕ ↦ Real.exp (n * (ex s t k - ex s t l)) *
        (f : Matrix (Fin 3) (Fin 3) ℝ) k l := by
    funext n
    exact conj_aG_pow_apply s t n f k l
  rw [hfun]
  change Tendsto _ atTop (𝓝 ((g : Matrix (Fin 3) (Fin 3) ℝ) k l))
  rw [hg k l]
  rcases lt_trichotomy (ex s t k) (ex s t l) with h | h | h
  · simp only [h.ne, ↓reduceIte]
    have h1 : Tendsto (fun n : ℕ ↦ Real.exp (n * (ex s t k - ex s t l))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.2 h))
    simpa using h1.mul_const ((f : Matrix (Fin 3) (Fin 3) ℝ) k l)
  · simp [h]
  · simp [hf k l h]

/-- Three real numbers of sum zero are the exponents of a diagonal element. -/
private theorem ex_of_sum_zero {w : Fin 3 → ℝ} (hw : w 0 + w 1 + w 2 = 0) (k : Fin 3) :
    ex (w 1) (w 2) k = w k := by
  fin_cases k <;> simp [ex]
  linarith

private theorem exists_order {v : Fin 3 → ℝ} (hv : Function.Injective v) :
    ∃ p q r : Fin 3, p ≠ q ∧ q ≠ r ∧ p ≠ r ∧ v p < v q ∧ v q < v r := by
  have h01 : v 0 ≠ v 1 := fun h ↦ by simpa using hv h
  have h02 : v 0 ≠ v 2 := fun h ↦ by simpa using hv h
  have h12 : v 1 ≠ v 2 := fun h ↦ by simpa using hv h
  rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h02 with b | b <;>
    rcases lt_or_gt_of_ne h12 with c | c
  · exact ⟨0, 1, 2, by decide, by decide, by decide, a, c⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, b, c⟩
  · linarith
  · exact ⟨2, 0, 1, by decide, by decide, by decide, b, a⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, a, b⟩
  · linarith
  · exact ⟨1, 2, 0, by decide, by decide, by decide, c, b⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, c, a⟩

/-- Three distinct indices are all the indices. -/
theorem fin3_cases {p q r : Fin 3} (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) (k : Fin 3) :
    k = p ∨ k = q ∨ k = r := by
  revert p q r k
  decide

/-- The determinant of a matrix that is triangular for some order of the indices is the product of
its diagonal entries. -/
theorem det_of_triangular {M : Matrix (Fin 3) (Fin 3) ℝ} {p q r : Fin 3} (hpq : p ≠ q)
    (hqr : q ≠ r) (hpr : p ≠ r) (h1 : M q p = 0) (h2 : M r q = 0) (h3 : M r p = 0) :
    M.det = M 0 0 * M 1 1 * M 2 2 := by
  rw [Matrix.det_fin_three]
  fin_cases p <;> fin_cases q <;> fin_cases r <;>
    first
    | exact absurd rfl hpq
    | exact absurd rfl hqr
    | exact absurd rfl hpr
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 h2 h3; simp [h1, h2, h3])

/-- For a diagonal-invariant probability measure, let the root subgroups contracted by a regular
diagonal element be trivial. Two points of a suitable conull set that differ by an element `f` with
positive diagonal, whose entries expanded by the diagonal element are zero, differ by a diagonal
element. -/
private theorem exists_conull_diagonal {μ : Measure X} [IsProbabilityMeasure μ] (hinv : AInv μ)
    {s t : ℝ} (hreg : Function.Injective (ex s t))
    (htriv : ∀ (i j : Fin 3) (hij : i ≠ j), ex s t i < ex s t j → IsTrivialRoot μ hij) :
    ∃ Z' : Set X, μ Z'ᶜ = 0 ∧ ∀ x ∈ Z', ∀ f : G, f • x ∈ Z' →
      (∀ k l, ex s t l < ex s t k → (f : Matrix (Fin 3) (Fin 3) ℝ) k l = 0) →
      (∀ k, 0 < (f : Matrix (Fin 3) (Fin 3) ℝ) k k) → ∃ s' t' : ℝ, f = aG s' t' := by
  obtain ⟨p, q, r, hpq, hqr, hpr, h1, h2⟩ := exists_order hreg
  -- diagonal elements that centralize `U_{qr}` and `U_{pq}` respectively
  set w₁ : Fin 3 → ℝ := fun k ↦ if k = p then -2 else 1 with hw₁
  set w₂ : Fin 3 → ℝ := fun k ↦ if k = r then 2 else -1 with hw₂
  have hs₁ : w₁ 0 + w₁ 1 + w₁ 2 = 0 := by fin_cases p <;> norm_num [hw₁]
  have hs₂ : w₂ 0 + w₂ 1 + w₂ 2 = 0 := by fin_cases r <;> norm_num [hw₂]
  obtain ⟨Z₁, hZ₁, hL₁⟩ := (htriv q r hqr h2).exists_conull_limit hinv (w₁ 1) (w₁ 2)
  obtain ⟨Z₂, hZ₂, hL₂⟩ := (htriv p q hpq h1).exists_conull_limit hinv (w₂ 1) (w₂ 2)
  obtain ⟨Z₃, -, hZ₃, hL₃⟩ := (htriv p r hpr (h1.trans h2)).exists_conull_diag hinv
  refine ⟨Z₁ ∩ Z₂ ∩ Z₃, ?_, ?_⟩
  · rw [Set.compl_inter, Set.compl_inter]
    exact measure_union_null (measure_union_null hZ₁ hZ₂) hZ₃
  intro x hx f hy hf hpos
  set M : Matrix (Fin 3) (Fin 3) ℝ := (f : Matrix (Fin 3) (Fin 3) ℝ) with hM
  have hqp : M q p = 0 := hf q p h1
  have hrq : M r q = 0 := hf r q h2
  have hrp : M r p = 0 := hf r p (h1.trans h2)
  have hdet : M 0 0 * M 1 1 * M 2 2 = 1 := by
    rw [← det_of_triangular hpq hqr hpr hqp hrq hrp]
    exact f.2
  set s' := Real.log (M 1 1) with hs'
  set t' := Real.log (M 2 2) with ht'
  have hD : ((aG s' t' : G) : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal fun k ↦ M k k := by
    change aMat s' t' = _
    rw [aMat]
    congr 1
    ext k
    fin_cases k
    · have h00 : M 0 0 = (M 1 1 * M 2 2)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hdet)
      simp [hs', ht', Real.exp_neg, Real.exp_add, Real.exp_log (hpos 1), Real.exp_log (hpos 2), h00]
    · simp [hs', Real.exp_log (hpos 1)]
    · simp [ht', Real.exp_log (hpos 2)]
  have hent : ∀ {i j : Fin 3} (hij : i ≠ j) (c : ℝ) (k l : Fin 3),
      ((aG s' t' * rootG hij c : G) : Matrix (Fin 3) (Fin 3) ℝ) k l =
        M k k * ((if k = l then 1 else 0) + if i = k ∧ j = l then c else 0) := by
    intro i j hij c k l
    rw [Matrix.SpecialLinearGroup.coe_mul, hD]
    change (Matrix.diagonal (fun k ↦ M k k) * Matrix.transvection i j c :
      Matrix (Fin 3) (Fin 3) ℝ) k l = _
    rw [Matrix.diagonal_mul, Matrix.transvection, Matrix.add_apply, Matrix.single_apply,
      Matrix.one_apply]
  have hcase : ∀ k, k = p ∨ k = q ∨ k = r := fun k ↦ fin3_cases hpq hqr hpr k
  have hcancel : ∀ k, ∀ c : ℝ, M k k * (c / M k k) = c := fun k c ↦ by
    rw [mul_comm, div_mul_cancel₀ _ (hpos k).ne']
  -- the `(q, r)` entry vanishes
  have hqr0 : M q r = 0 := by
    have hlim := hL₁ x hx.1.1 f hy.1.1 s' t' (M q r / M q q) (tendsto_conj_aG_pow ?_ ?_)
    · exact (div_eq_zero_iff.1 hlim).resolve_right (hpos q).ne'
    · intro k l hkl
      rw [ex_of_sum_zero hs₁, ex_of_sum_zero hs₁] at hkl
      rcases hcase k with rfl | rfl | rfl <;> rcases hcase l with rfl | rfl | rfl <;>
        first | assumption | (exfalso; norm_num [hw₁, hpq.symm, hpr.symm] at hkl)
    · intro k l
      rw [hent, ex_of_sum_zero hs₁, ex_of_sum_zero hs₁]
      rcases hcase k with rfl | rfl | rfl <;> rcases hcase l with rfl | rfl | rfl <;>
        norm_num [hw₁, hpq, hpq.symm, hpr, hpr.symm, hqr, hqr.symm, hrq, hcancel, ← hM]
  -- the `(p, q)` entry vanishes
  have hpq0 : M p q = 0 := by
    have hlim := hL₂ x hx.1.2 f hy.1.2 s' t' (M p q / M p p) (tendsto_conj_aG_pow ?_ ?_)
    · exact (div_eq_zero_iff.1 hlim).resolve_right (hpos p).ne'
    · intro k l hkl
      rw [ex_of_sum_zero hs₂, ex_of_sum_zero hs₂] at hkl
      rcases hcase k with rfl | rfl | rfl <;> rcases hcase l with rfl | rfl | rfl <;>
        first | assumption | (exfalso; norm_num [hw₂, hpr, hqr] at hkl)
    · intro k l
      rw [hent, ex_of_sum_zero hs₂, ex_of_sum_zero hs₂]
      rcases hcase k with rfl | rfl | rfl <;> rcases hcase l with rfl | rfl | rfl <;>
        norm_num [hw₂, hpq, hpq.symm, hpr, hpr.symm, hqr, hqr.symm, hqp, hcancel, ← hM]
  -- hence `f = a u_{pr}`, and the `(p, r)` entry vanishes too
  have hfeq : f = aG s' t' * rootG hpr (M p r / M p p) := by
    apply Subtype.ext
    ext k l
    rw [hent]
    change M k l = _
    rcases hcase k with rfl | rfl | rfl <;> rcases hcase l with rfl | rfl | rfl <;>
      simp [hpq, hpq.symm, hpr, hpr.symm, hqr, hqr.symm, hqp, hrq, hrp, hqr0, hpq0, hcancel]
  have hpr0 : M p r / M p p = 0 := hL₃ x hx.2 s' t' _ (by
    rw [← mul_smul, ← hfeq]
    exact hy.2)
  refine ⟨s', t', ?_⟩
  rw [hfeq, hpr0]
  rw [Matrix.SpecialLinearGroup.transvection_coeff_zero, mul_one]

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy in
private theorem entropyRel_univ (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) :
    entropyRel μ T (fun _ : Fin 1 ↦ (Set.univ : Set X)) = 0 := by
  have h : ∀ n, partitionEntropy μ (iterateJoin T (fun _ : Fin 1 ↦ (Set.univ : Set X)) n) = 0 := by
    intro n
    unfold partitionEntropy
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    have : iterateJoin T (fun _ : Fin 1 ↦ (Set.univ : Set X)) n w = Set.univ := by
      simp [iterateJoin]
    rw [this, measure_univ, ENNReal.toReal_one, Real.negMulLog_one]
  unfold entropyRel
  simp [h]

/-- Entries that a diagonal element expands vanish when all forward conjugates stay in a compact
set. -/
private theorem entry_eq_zero_of_conj_mem {s t : ℝ} {W : Set G} (hW : IsCompact W) {f : G}
    (hf : ∀ n : ℕ, aG s t ^ n * f * (aG s t ^ n)⁻¹ ∈ W) {k l : Fin 3}
    (hkl : ex s t l < ex s t k) : (f : Matrix (Fin 3) (Fin 3) ℝ) k l = 0 := by
  obtain ⟨C, hC⟩ := hW.exists_bound_of_continuousOn (continuous_entry k l).continuousOn
  by_contra hne
  have hlim : Tendsto (fun n : ℕ ↦ Real.exp (n * (ex s t k - ex s t l))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hkl))
  have hpos := abs_pos.2 hne
  obtain ⟨n, hn⟩ := (hlim.eventually_gt_atTop
    (C / |(f : Matrix (Fin 3) (Fin 3) ℝ) k l|)).exists
  have h := hC _ (hf n)
  rw [Real.norm_eq_abs, conj_aG_pow_apply, abs_mul, abs_of_pos (Real.exp_pos _)] at h
  rw [div_lt_iff₀ hpos] at hn
  linarith

/-- The identity has a compact neighbourhood of matrices with positive diagonal entries. -/
private theorem exists_isCompact_diag_pos : ∃ W : Set G, IsCompact W ∧ W ∈ 𝓝 (1 : G) ∧
    ∀ g ∈ W, ∀ k, 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) k k := by
  have hUo : IsOpen {g : G | ∀ k, 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) k k} := by
    have : {g : G | ∀ k, 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) k k} =
        ⋂ k, {g : G | 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) k k} := by
      ext g
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_lt continuous_const (continuous_entry k k)
  obtain ⟨W, hWc, hW1, hWU⟩ := exists_compact_subset hUo (x := 1) (fun k ↦ by simp)
  exact ⟨W, hWc, mem_interior_iff_mem_nhds.1 hW1, fun g hg ↦ hWU hg⟩

/-- Let `K₀` be compact of full measure for a diagonal-invariant probability measure, let `Z'` be
conull and let `Q` be a finite cover of the space by sets with null frontiers. For every `σ > 0`
there is a compact set, whose complement has measure less than `σ`, of points of `K₀ ∩ Z'` that are
recurrent under `aG s t` and interior to a piece of `Q`. -/
private theorem exists_isCompact_recurrent {μ : Measure X} [IsProbabilityMeasure μ] (hinv : AInv μ)
    {K₀ Z' : Set X} (hK₀ : IsCompact K₀) (hμK : μ K₀ = 1) (hZ' : μ Z'ᶜ = 0) {q : ℕ}
    {Q : Fin q → Set X} (hQu : (⋃ j, Q j) = Set.univ) (hQfr : ∀ j, μ (frontier (Q j)) = 0)
    (s t : ℝ) {σ : ℝ≥0∞} (hσ : σ ≠ 0) :
    ∃ C : Set X, IsCompact C ∧ μ Cᶜ < σ ∧ ∀ x ∈ C, x ∈ K₀ ∧ x ∈ Z' ∧
      (∀ O ∈ 𝓝 x, ∃ᶠ n : ℕ in atTop, aG s t ^ n • x ∈ O) ∧ ∃ j, x ∈ interior (Q j) := by
  set Rec : Set X := {x | ∀ O ∈ 𝓝 x, ∃ᶠ n : ℕ in atTop, aG s t ^ n • x ∈ O} with hRec
  have hRec0 : μ Recᶜ = 0 := by
    refine ae_iff.1 ((hinv s t).conservative.ae_frequently_mem_of_mem_nhds.mono fun x hx O hO ↦ ?_)
    simpa only [smul_iterate] using hx O hO
  have hint0 : μ (⋃ j, interior (Q j))ᶜ = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hQfr)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hQu ▸ Set.mem_univ x)
    exact Set.mem_iUnion.2 ⟨j, subset_closure hj, fun h ↦ hx (Set.mem_iUnion.2 ⟨j, h⟩)⟩
  have hK0 : μ K₀ᶜ = 0 := (prob_compl_eq_zero_iff hK₀.isClosed.measurableSet).2 hμK
  set B : Set X := toMeasurable μ (K₀ᶜ ∪ Z'ᶜ ∪ Recᶜ ∪ (⋃ j, interior (Q j))ᶜ) with hB
  have hB0 : μ B = 0 := by
    rw [hB, measure_toMeasurable]
    exact measure_union_null (measure_union_null (measure_union_null hK0 hZ') hRec0) hint0
  obtain ⟨C, hCB, hCc, hCμ⟩ := (measurableSet_toMeasurable μ
    (K₀ᶜ ∪ Z'ᶜ ∪ Recᶜ ∪ (⋃ j, interior (Q j))ᶜ)).compl.exists_isCompact_sdiff_lt
      (measure_ne_top μ _) hσ
  refine ⟨C, hCc, ?_, fun x hx ↦ ?_⟩
  · refine lt_of_le_of_lt ((measure_mono fun x hx ↦ ?_).trans (measure_union_le B (Bᶜ \ C))) ?_
    · by_cases h : x ∈ B
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
    · rw [hB0, zero_add]
      exact hCμ
  · have hx' : x ∉ K₀ᶜ ∪ Z'ᶜ ∪ Recᶜ ∪ (⋃ j, interior (Q j))ᶜ :=
      fun h ↦ hCB hx (subset_toMeasurable μ _ h)
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_iUnion] at hx'
    exact ⟨hx'.1.1.1, hx'.1.1.2, hx'.1.2, hx'.2⟩

section Itinerary

variable {s t : ℝ} {K₀ Z' C : Set X} {W : Set G} {q : ℕ} {Q : Fin q → Set X}

/-- Let `a = aG s t` map `K₀` into itself, and let `W` be a compact set of matrices with positive
diagonal entries. Assume the finite-itinerary lifting condition `hsmall`, and that any matrix with
positive diagonal and zero expanded entries relating two points of `Z'` is diagonal (`hdiag`). For
sequences of pairs in a compact `C ⊆ K₀ ∩ Z'`, the pair of index `m` agreeing through `Q` at the
times `1, …, m + 1`, a common subsequence has limits related by a diagonal element. -/
private theorem exists_limit_pair (hmaps : ∀ x ∈ K₀, aG s t • x ∈ K₀) (hWc : IsCompact W)
    (hWU : ∀ g ∈ W, ∀ k, 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) k k)
    (hsmall : ∀ x ∈ K₀, ∀ y ∈ K₀, ∀ N : ℕ,
      (∀ l ≤ N, ∃ j, aG s t ^ l • x ∈ Q j ∧ aG s t ^ l • y ∈ Q j) →
        ∃ f : G, y = f • x ∧ ∀ l ≤ N, aG s t ^ l * f * (aG s t ^ l)⁻¹ ∈ W)
    (hdiag : ∀ x ∈ Z', ∀ f : G, f • x ∈ Z' →
      (∀ k l, ex s t l < ex s t k → (f : Matrix (Fin 3) (Fin 3) ℝ) k l = 0) →
      (∀ k, 0 < (f : Matrix (Fin 3) (Fin 3) ℝ) k k) → ∃ s' t' : ℝ, f = aG s' t')
    (hCc : IsCompact C) (hCK : C ⊆ K₀) (hCZ : C ⊆ Z') {z w : ℕ → X} (hz : ∀ m, z m ∈ C)
    (hw : ∀ m, w m ∈ C) (hit : ∀ m n, 1 ≤ n → n ≤ m + 1 →
      ∃ j, aG s t ^ n • z m ∈ Q j ∧ aG s t ^ n • w m ∈ Q j) :
    ∃ z₀ ∈ C, ∃ (s' t' : ℝ) (φ : ℕ → ℕ), aG s' t' • z₀ ∈ C ∧ StrictMono φ ∧
      Tendsto (z ∘ φ) atTop (𝓝 z₀) ∧ Tendsto (w ∘ φ) atTop (𝓝 (aG s' t' • z₀)) := by
  have hf : ∀ m : ℕ, ∃ f : G, aG s t • w m = f • aG s t • z m ∧
      ∀ l ≤ m, aG s t ^ l * f * (aG s t ^ l)⁻¹ ∈ W := by
    intro m
    refine hsmall _ (hmaps _ (hCK (hz m))) _ (hmaps _ (hCK (hw m))) m fun l hl ↦ ?_
    simpa only [smul_smul, ← pow_succ] using hit m (l + 1) (by omega) (by omega)
  choose f hfw hfW using hf
  have hfW0 : ∀ m, f m ∈ W := fun m ↦ by simpa using hfW m 0 (Nat.zero_le m)
  obtain ⟨⟨z₀, w₀, f₀⟩, ⟨hz₀, hw₀, hf₀⟩, φ, hφ, hlim⟩ :=
    (hCc.prod (hCc.prod hWc)).tendsto_subseq (x := fun m ↦ (z m, w m, f m))
      fun m ↦ ⟨hz m, hw m, hfW0 m⟩
  have hzl : Tendsto (z ∘ φ) atTop (𝓝 z₀) := (continuous_fst.tendsto _).comp hlim
  have hwl : Tendsto (w ∘ φ) atTop (𝓝 w₀) := (continuous_snd.fst.tendsto (z₀, w₀, f₀)).comp hlim
  have hfl : Tendsto (f ∘ φ) atTop (𝓝 f₀) := (continuous_snd.snd.tendsto (z₀, w₀, f₀)).comp hlim
  have hT1 : Continuous fun x : X ↦ aG s t • x := continuous_const_smul _
  have hlimeq : aG s t • w₀ = f₀ • aG s t • z₀ := tendsto_nhds_unique ((hT1.tendsto _).comp hwl)
    ((hfl.smul ((hT1.tendsto _).comp hzl)).congr fun m ↦ (hfw (φ m)).symm)
  have hconj : ∀ l : ℕ, aG s t ^ l * f₀ * (aG s t ^ l)⁻¹ ∈ W := by
    intro l
    refine hWc.isClosed.mem_of_tendsto ((hfl.const_mul (aG s t ^ l)).mul_const _) ?_
    filter_upwards [eventually_ge_atTop l] with m hm
    exact hfW (φ m) l (hm.trans (hφ.id_le m))
  -- the limits differ by a diagonal element
  set f₁ : G := (aG s t)⁻¹ * f₀ * aG s t with hf₁
  have hw₁ : w₀ = f₁ • z₀ := by
    rw [hf₁, mul_smul, mul_smul, ← hlimeq, inv_smul_smul]
  have hent : ∀ a b, (f₀ : Matrix (Fin 3) (Fin 3) ℝ) a b =
      Real.exp ((1 : ℕ) * (ex s t a - ex s t b)) * (f₁ : Matrix (Fin 3) (Fin 3) ℝ) a b := by
    intro a b
    have h1 : aG s t ^ 1 * f₁ * (aG s t ^ 1)⁻¹ = f₀ := by
      rw [hf₁, pow_one]
      group
    rw [← conj_aG_pow_apply, h1]
  obtain ⟨s', t', hc⟩ := hdiag z₀ (hCZ hz₀) f₁ (hw₁ ▸ hCZ hw₀)
    (fun a b hab ↦ by
      have h0 := entry_eq_zero_of_conj_mem hWc hconj hab
      rw [hent] at h0
      exact (mul_eq_zero.1 h0).resolve_left (Real.exp_pos _).ne')
    (fun a ↦ by
      have h0 := hWU _ hf₀ a
      rw [hent] at h0
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 h0)
  rw [hc] at hw₁
  exact ⟨z₀, hz₀, s', t', φ, hw₁ ▸ hw₀, hφ, hzl, hw₁ ▸ hwl⟩

/-- Under the hypotheses of `exists_limit_pair`, if the pieces of `Q` are pairwise disjoint and the
points of `C` are also recurrent and interior to their piece, then a long future itinerary
determines the present piece on `C`: a return time of the limit point fixes the pieces of both
points. -/
private theorem exists_itinerary_determines (hmaps : ∀ x ∈ K₀, aG s t • x ∈ K₀) (hWc : IsCompact W)
    (hWU : ∀ g ∈ W, ∀ k, 0 < (g : Matrix (Fin 3) (Fin 3) ℝ) k k)
    (hsmall : ∀ x ∈ K₀, ∀ y ∈ K₀, ∀ N : ℕ,
      (∀ l ≤ N, ∃ j, aG s t ^ l • x ∈ Q j ∧ aG s t ^ l • y ∈ Q j) →
        ∃ f : G, y = f • x ∧ ∀ l ≤ N, aG s t ^ l * f * (aG s t ^ l)⁻¹ ∈ W)
    (hdiag : ∀ x ∈ Z', ∀ f : G, f • x ∈ Z' →
      (∀ k l, ex s t l < ex s t k → (f : Matrix (Fin 3) (Fin 3) ℝ) k l = 0) →
      (∀ k, 0 < (f : Matrix (Fin 3) (Fin 3) ℝ) k k) → ∃ s' t' : ℝ, f = aG s' t')
    (hQd : Pairwise (Function.onFun Disjoint Q)) (hCc : IsCompact C)
    (hC : ∀ x ∈ C, x ∈ K₀ ∧ x ∈ Z' ∧ (∀ O ∈ 𝓝 x, ∃ᶠ n : ℕ in atTop, aG s t ^ n • x ∈ O) ∧
      ∃ j, x ∈ interior (Q j)) :
    ∃ m : ℕ, ∀ z ∈ C, ∀ w ∈ C,
      (∀ n, 1 ≤ n → n ≤ m → ∃ j, aG s t ^ n • z ∈ Q j ∧ aG s t ^ n • w ∈ Q j) →
      ∀ i k, z ∈ Q i → w ∈ Q k → i = k := by
  by_contra! hno
  choose z hz w hw hit i k hzi hwk hik using fun m : ℕ ↦ hno (m + 1)
  obtain ⟨z₀, hz₀, s', t', φ, hw₀, hφ, hzl, hwl⟩ := exists_limit_pair hmaps hWc hWU hsmall hdiag hCc
    (fun x hx ↦ (hC x hx).1) (fun x hx ↦ (hC x hx).2.1) hz hw hit
  obtain ⟨i₀, hi₀⟩ := (hC _ hz₀).2.2.2
  obtain ⟨k₀, hk₀⟩ := (hC _ hw₀).2.2.2
  have hTc : ∀ g : G, Continuous fun x : X ↦ g • x := fun g ↦ continuous_const_smul g
  have hO : interior (Q i₀) ∩ (fun x : X ↦ aG s' t' • x) ⁻¹' interior (Q k₀) ∈ 𝓝 z₀ :=
    Filter.inter_mem (isOpen_interior.mem_nhds hi₀)
      ((hTc _).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hk₀))
  obtain ⟨n, ⟨hn1, hn2⟩, hn⟩ :=
    (((hC _ hz₀).2.2.1 _ hO).and_eventually (eventually_ge_atTop 1)).exists
  have hcomm : aG s t ^ n • aG s' t' • z₀ = aG s' t' • aG s t ^ n • z₀ := by
    have : Commute (aG s t) (aG s' t') := by
      rw [Commute, SemiconjBy, aG_mul_aG, aG_mul_aG, add_comm s, add_comm t]
    rw [smul_smul, smul_smul, (this.pow_left n).eq]
  have hev : ∀ᶠ m in atTop, z (φ m) ∈ Q i₀ ∧ w (φ m) ∈ Q k₀ ∧ aG s t ^ n • z (φ m) ∈ Q i₀ ∧
      aG s t ^ n • w (φ m) ∈ Q k₀ := by
    have e1 := hzl.eventually (isOpen_interior.mem_nhds hi₀)
    have e2 := hwl.eventually (isOpen_interior.mem_nhds hk₀)
    have e3 := (((hTc (aG s t ^ n)).tendsto _).comp hzl).eventually
      (isOpen_interior.mem_nhds hn1)
    have e4 := (((hTc (aG s t ^ n)).tendsto _).comp hwl).eventually
      (isOpen_interior.mem_nhds (s := interior (Q k₀)) (by rw [hcomm]; exact hn2))
    filter_upwards [e1, e2, e3, e4] with m h1 h2 h3 h4
    exact ⟨interior_subset h1, interior_subset h2, interior_subset h3, interior_subset h4⟩
  obtain ⟨m, ⟨h1, h2, h3, h4⟩, hm⟩ := (hev.and (eventually_ge_atTop n)).exists
  have huniq : ∀ {x : X} {a b : Fin q}, x ∈ Q a → x ∈ Q b → a = b := by
    intro x a b ha hb
    by_contra hne
    exact Set.disjoint_left.1 (hQd hne) ha hb
  obtain ⟨j, hj1, hj2⟩ := hit (φ m) n hn (by have := hφ.id_le m; simp only [id] at this; omega)
  apply hik (φ m)
  rw [huniq (hzi (φ m)) h1, huniq (hwk (φ m)) h2, huniq h3 hj1, huniq h4 hj2]

end Itinerary

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
  MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal
  MathlibExt.Dynamics.Ergodic.VariationalPrinciple.Internal in
/-- Let a regular diagonal element, one with three distinct exponents, map into itself a compact set
that carries a diagonal-invariant probability measure. If all the root subgroups that it contracts
are trivial, its entropy is zero: the future itinerary of a typical point through a partition into
small pieces determines its present piece. -/
theorem ksEntropy_eq_zero_of_isTrivialRoot (μ : Measure X) [IsProbabilityMeasure μ] (hinv : AInv μ)
    {K₀ : Set X} (hK₀ : IsCompact K₀) (hμK : μ K₀ = 1) {s t : ℝ}
    (hmaps : ∀ x ∈ K₀, aG s t • x ∈ K₀) (hreg : Function.Injective (ex s t))
    (htriv : ∀ (i j : Fin 3) (hij : i ≠ j), ex s t i < ex s t j → IsTrivialRoot μ hij) :
    ksEntropy μ (fun x ↦ aG s t • x) = 0 := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  set T : X → X := fun x ↦ aG s t • x with hT
  have hν : MeasurePreserving T μ μ := hinv s t
  have hTi : ∀ (n : ℕ) (x : X), T^[n] x = aG s t ^ n • x := smul_iterate_apply (aG s t)
  have hpow : ∀ x ∈ K₀, ∀ l : ℕ, aG s t ^ l • x ∈ K₀ := fun x hx l ↦ by
    rw [← hTi]
    exact Set.MapsTo.iterate (fun _ h ↦ hmaps _ h) l hx
  -- a partition into small pieces
  obtain ⟨Z', hZ', hdiag⟩ := exists_conull_diagonal hinv hreg htriv
  obtain ⟨W, hWc, hWn, hWU⟩ := exists_isCompact_diag_pos
  obtain ⟨ε₀, hε₀, horbit⟩ := exists_dist_lt_iterate_imp hK₀ (aG s t) hmaps hWn
  obtain ⟨ε₁, hε₁, hgen⟩ := exists_entropy_le_entropyRel hK₀ hmaps
  obtain ⟨q, Q, hQm, hQd, hQu, hQdiam, hQfr⟩ :=
    exists_partition_null_frontier_of_isCompact μ hK₀ (lt_min hε₀ hε₁)
  have hle : ksEntropy μ T ≤ entropyRel μ T Q := hgen q Q hQm hQd hQu
    (fun j x hx y hy ↦ (hQdiam j x hx y hy).trans_le (min_le_right _ _)) μ hν hμK
  refine le_antisymm (hle.trans ?_) zero_le
  refine ENNReal.le_of_forall_pos_le_add fun γ hγ _ ↦ ?_
  have hQp : IsMeasurablePartition μ Q :=
    isMeasurablePartition_of_exact μ hQm hQd hQu
  obtain ⟨σ, hσ, hfano⟩ := exists_forall_partitionEntropy_join_sub_lt μ q (γ := (γ : ℝ))
    (by exact_mod_cast hγ)
  obtain ⟨C, hCc, hCσ, hC⟩ := exists_isCompact_recurrent hinv hK₀ hμK hZ' hQu hQfr s t hσ
  obtain ⟨m, hm⟩ := exists_itinerary_determines hmaps hWc hWU (fun x hx y hy N h ↦
    horbit x hx y N fun l hl ↦ by
      obtain ⟨j, h1, h2⟩ := h l hl
      exact (hQdiam j _ ⟨h1, hpow x hx l⟩ _ ⟨h2, hpow y hy l⟩).trans_le (min_le_left _ _))
    hdiag hQd hCc hC
  -- conclude with the chain rule for the trivial partition
  have hPd : Pairwise (Function.onFun Disjoint fun _ : Fin 1 ↦ (Set.univ : Set X)) :=
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij
  have hPu : (⋃ _ : Fin 1, (Set.univ : Set X)) = Set.univ := Set.iUnion_const _
  have hwin := entropyRel_le_entropyRel_add_window hν (P := fun _ : Fin 1 ↦ (Set.univ : Set X))
    (fun _ ↦ MeasurableSet.univ) hPd hPu hQm hQd hQu m
  rw [entropyRel_univ, zero_add] at hwin
  rw [zero_add]
  refine hwin.trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_of_lt ?_)
  refine hfano (fun j ↦ T^[m] ⁻¹' Q j) (hQp.preimage (hν.iterate m)) _
    (measurableSet_windowPart hν.measurable (fun _ ↦ MeasurableSet.univ) hQm m)
    (pairwise_disjoint_windowPart hPd hQd m) (iUnion_windowPart hPu hQu m) (T^[m] ⁻¹' C)
    (fun i ↦ ?_) ?_
  · refine lt_of_le_of_lt (measure_mono (t := T^[m] ⁻¹' Cᶜ) fun x hx ↦ hx.2) ?_
    rw [ (hν.iterate m).measure_preimage hCc.isClosed.measurableSet.compl.nullMeasurableSet]
    exact hCσ
  · rintro ⟨u, v⟩ i k ⟨x, ⟨hxW, hxC⟩, hxi⟩ ⟨y, ⟨hyW, hyC⟩, hyk⟩
    refine hm _ hxC _ hyC (fun n hn1 hnm ↦ ⟨v ⟨n - 1, by omega⟩, ?_, ?_⟩) i k hxi hyk
    · have h := mem_iterateJoin_iff.1 hxW.2 ⟨n - 1, by omega⟩
      rw [← hTi, ← Function.iterate_add_apply]
      rw [← Function.iterate_add_apply] at h
      rwa [show n + m = n - 1 + (m + 1) by omega]
    · have h := mem_iterateJoin_iff.1 hyW.2 ⟨n - 1, by omega⟩
      rw [← hTi, ← Function.iterate_add_apply]
      rw [← Function.iterate_add_apply] at h
      rwa [show n + m = n - 1 + (m + 1) by omega]

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
