/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
public import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal.Refinements

/-!
# Affinity of the Kolmogorov–Sinai entropy

For a map `T` preserving two probability measures `ν₁` and `ν₂`, and positive weights `a`, `b` with
`a + b = 1`, the Kolmogorov–Sinai entropy of `a ν₁ + b ν₂` is `a h(ν₁) + b h(ν₂)`
(`ksEntropy_convex_le`, `ksEntropy_concave_ge`).

The module also contains other basic facts. On a probability space, a measure-preserving map and a
measurable left inverse of it have the same entropy (`ksEntropy_eq_of_leftInverse`). For the
refinements `ξⁿ` of a finite measurable partition over `n` steps of the map, the quotients
`H(ξⁿ) / n` converge (`exists_tendsto_partitionEntropy`) and, for `n ≥ 1`, are upper bounds for the
entropy relative to `ξ` (`entropyRel_le_ofReal_div`). For finite measurable partitions `R` and `Q`,
the entropy relative to `R` exceeds that relative to `Q` by at most the conditional entropy
`H(R ∨ Q) - H(Q)` of `R` given `Q` (`entropyRel_le_entropyRel_add`).
-/

@[expose] public section

namespace MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine.Internal

section InverseEntropy

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

variable {α : Type*} [MeasurableSpace α]

omit [MeasurableSpace α] in
private theorem iterate_inv_apply {T S : α → α} (hST : ∀ x, S (T x) = x) (n : ℕ) (j : Fin (n + 1))
    (x : α) : S^[(j : ℕ)] (T^[n] x) = T^[(Fin.rev j : ℕ)] x := by
  rw [show T^[n] x = T^[(j : ℕ)] (T^[(Fin.rev j : ℕ)] x) by
    rw [← Function.iterate_add_apply, Fin.add_rev_cast]]
  exact (Function.LeftInverse.iterate hST j) _

omit [MeasurableSpace α] in
private theorem preimage_iterateJoin_inv {T S : α → α} (hST : ∀ x, S (T x) = x) {ι : Type*}
    (ξ : ι → Set α) (n : ℕ) (w : Fin (n + 1) → ι) :
    T^[n] ⁻¹' iterateJoin S ξ (n + 1) w = iterateJoin T ξ (n + 1) (w ∘ Fin.rev) := by
  ext x
  simp only [iterateJoin, Set.mem_preimage, Set.mem_iInter, Function.comp_apply]
  constructor
  · intro h k
    have := h (Fin.rev k)
    rwa [iterate_inv_apply hST, Fin.rev_rev] at this
  · intro h k
    rw [iterate_inv_apply hST]
    have := h (Fin.rev k)
    rwa [Fin.rev_rev] at this

private theorem partitionEntropy_iterateJoin_inv {μ : Measure α} [IsProbabilityMeasure μ]
    {T S : α → α}
    (hT : MeasurePreserving T μ μ) (hS : Measurable S) (hST : ∀ x, S (T x) = x) {r : ℕ}
    {ξ : Fin r → Set α} (hξ : ∀ i, MeasurableSet (ξ i)) (n : ℕ) :
    partitionEntropy μ (iterateJoin S ξ n) = partitionEntropy μ (iterateJoin T ξ n) := by
  cases n with
  | zero =>
    have : iterateJoin S ξ 0 = iterateJoin T ξ 0 := by
      ext w x
      simp [iterateJoin]
    rw [this]
  | succ n =>
    unfold partitionEntropy
    have hmeas : ∀ w : Fin (n + 1) → Fin r,
        μ (iterateJoin S ξ (n + 1) w) = μ (iterateJoin T ξ (n + 1) (w ∘ Fin.rev)) := by
      intro w
      rw [← preimage_iterateJoin_inv hST ξ n w,
        (hT.iterate n).measure_preimage (measurableSet_iterateJoin hS hξ _ _).nullMeasurableSet]
    simp_rw [hmeas]
    let e : (Fin (n + 1) → Fin r) ≃ (Fin (n + 1) → Fin r) :=
      ⟨fun w ↦ w ∘ Fin.rev, fun w ↦ w ∘ Fin.rev, fun w ↦ by ext; simp, fun w ↦ by ext; simp⟩
    exact e.sum_comp (fun w ↦ Real.negMulLog (μ (iterateJoin T ξ (n + 1) w)).toReal)

/-- A measure-preserving map of a probability space and a measurable left inverse of it have the
same Kolmogorov–Sinai entropy. -/
theorem ksEntropy_eq_of_leftInverse {μ : Measure α} [IsProbabilityMeasure μ] {T S : α → α}
    (hT : MeasurePreserving T μ μ) (hS : Measurable S) (hST : ∀ x, S (T x) = x) :
    ksEntropy μ S = ksEntropy μ T := by
  unfold ksEntropy
  refine iSup_congr fun r ↦ iSup_congr fun ξ ↦ iSup_congr fun hξ ↦ ?_
  unfold entropyRel
  simp_rw [partitionEntropy_iterateJoin_inv hT hS hST hξ.measurableSet]

end InverseEntropy

section EntropyLimit

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.KolmogorovSinaiWanted (partitionEntropy_congr partitionEntropy_submod
  partitionEntropy_preimage isMeasurablePartition_iterateJoin)

variable {α : Type*} [MeasurableSpace α]

/-- For a map preserving a probability measure, the refinement entropies of a finite measurable
partition form a subadditive sequence. -/
private theorem partitionEntropy_iterateJoin_add_le {μ : Measure α} [IsProbabilityMeasure μ]
    {T : α → α} (hT : MeasurePreserving T μ μ) {r : ℕ} {ξ : Fin r → Set α}
    (hξ : IsMeasurablePartition μ ξ) (m n : ℕ) :
    partitionEntropy μ (iterateJoin T ξ (m + n)) ≤
      partitionEntropy μ (iterateJoin T ξ m) + partitionEntropy μ (iterateJoin T ξ n) := by
  have hsplit : partitionEntropy μ (iterateJoin T ξ (m + n)) =
      partitionEntropy μ (fun p : (Fin m → Fin r) × (Fin n → Fin r) ↦
        iterateJoin T ξ m p.1 ∩ T^[m] ⁻¹' iterateJoin T ξ n p.2) :=
    (partitionEntropy_congr (Fin.appendEquiv m n)
      fun p ↦ congrArg μ (iterateJoin_append T ξ p.1 p.2).symm).symm
  have hA := isMeasurablePartition_iterateJoin hT hξ m
  have hC : IsMeasurablePartition μ (fun w ↦ T^[m] ⁻¹' iterateJoin T ξ n w) :=
    (isMeasurablePartition_iterateJoin hT hξ n).preimage (hT.iterate m)
  rw [hsplit]
  calc _ ≤ partitionEntropy μ (iterateJoin T ξ m) +
        partitionEntropy μ (fun w ↦ T^[m] ⁻¹' iterateJoin T ξ n w) :=
        partitionEntropy_join_le hA hC
    _ = _ := by
        rw [partitionEntropy_preimage (hT.iterate m)
          (measurableSet_iterateJoin hT.measurable hξ.measurableSet n)]

/-- For an invariant probability measure and a finite measurable partition `ξ`, with refinements
`ξⁿ` over `n` steps of the map, the quotients `H(ξⁿ) / n` converge to a nonnegative real number that
is at most each of them for `n ≥ 1`: Fekete's lemma. -/
private theorem exists_tendsto_and_forall_le {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}
    (hT : MeasurePreserving T μ μ) {r : ℕ} {ξ : Fin r → Set α}
    (hξ : IsMeasurablePartition μ ξ) : ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n : ℕ ↦ partitionEntropy μ (iterateJoin T ξ n) / n) atTop (𝓝 L) ∧
      ∀ n : ℕ, n ≠ 0 → L ≤ partitionEntropy μ (iterateJoin T ξ n) / n := by
  set u : ℕ → ℝ := fun n ↦ partitionEntropy μ (iterateJoin T ξ n) with hu
  have hsub : Subadditive u := fun m n ↦ partitionEntropy_iterateJoin_add_le hT hξ m n
  have h0 : ∀ n : ℕ, 0 ≤ u n / n := fun n ↦
    div_nonneg (partitionEntropy_nonneg μ _) n.cast_nonneg
  have hbdd : BddBelow (Set.range fun n ↦ u n / n) := ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n⟩
  exact ⟨hsub.lim, ge_of_tendsto' (hsub.tendsto_lim hbdd) h0, hsub.tendsto_lim hbdd,
    fun n hn ↦ hsub.lim_le_div hbdd hn⟩

/-- For an invariant probability measure and a finite measurable partition `ξ`, with refinements
`ξⁿ` over `n` steps of the map, the quotients `H(ξⁿ) / n` converge to a nonnegative real number. -/
theorem exists_tendsto_partitionEntropy {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}
    (hT : MeasurePreserving T μ μ) {r : ℕ} {ξ : Fin r → Set α}
    (hξ : IsMeasurablePartition μ ξ) : ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun n : ℕ ↦ partitionEntropy μ (iterateJoin T ξ n) / n) atTop (𝓝 L) :=
  let ⟨L, h0, hL, _⟩ := exists_tendsto_and_forall_le hT hξ
  ⟨L, h0, hL⟩

/-- For an invariant probability measure, the entropy relative to a finite measurable partition `ξ`
is at most `H(ξⁿ) / n` for every `n ≥ 1`, where `ξⁿ` is the refinement of `ξ` over `n` steps of the
map. -/
theorem entropyRel_le_ofReal_div {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}
    (hT : MeasurePreserving T μ μ) {r : ℕ} {ξ : Fin r → Set α}
    (hξ : IsMeasurablePartition μ ξ) {n : ℕ} (hn : n ≠ 0) :
    entropyRel μ T ξ ≤ ENNReal.ofReal (partitionEntropy μ (iterateJoin T ξ n) / n) := by
  obtain ⟨L, -, hL, hle⟩ := exists_tendsto_and_forall_le hT hξ
  rw [entropyRel_eq_ofReal_of_tendsto hL]
  exact ENNReal.ofReal_le_ofReal (hle n hn)

open MathlibExt.Dynamics.KolmogorovSinaiWanted (partitionEntropy_le_join
  partitionEntropy_iterateJoin_le) in
/-- Let `T` preserve the probability measure `μ`, and let `R` and `Q` be finite measurable
partitions. The entropy of `T` relative to `R` is at most that relative to `Q` plus the conditional
entropy `H(R ∨ Q) - H(Q)`. The bound for the refinements over `n` steps, of which this is the limit,
is `MathlibExt.Dynamics.KolmogorovSinaiWanted.partitionEntropy_iterateJoin_le`. -/
theorem entropyRel_le_entropyRel_add {μ : Measure α} [IsProbabilityMeasure μ] {T : α → α}
    (hT : MeasurePreserving T μ μ) {r s : ℕ} {R : Fin r → Set α} {Q : Fin s → Set α}
    (hR : IsMeasurablePartition μ R) (hQ : IsMeasurablePartition μ Q) :
    entropyRel μ T R ≤ entropyRel μ T Q + ENNReal.ofReal
      (partitionEntropy μ (fun p : Fin r × Fin s ↦ R p.1 ∩ Q p.2) - partitionEntropy μ Q) := by
  set δ : ℝ := partitionEntropy μ (fun p : Fin r × Fin s ↦ R p.1 ∩ Q p.2) - partitionEntropy μ Q
    with hδ
  have hδ0 : 0 ≤ δ := sub_nonneg.2 (by
    have := partitionEntropy_le_join (μ := μ) hQ.measurableSet hR
    refine this.trans_eq (partitionEntropy_congr (Equiv.prodComm _ _) fun p ↦ ?_)
    simp [Set.inter_comm])
  obtain ⟨L, hL0, hL⟩ := exists_tendsto_partitionEntropy hT hQ
  rw [entropyRel_eq_ofReal_of_tendsto hL, ← ENNReal.ofReal_add hL0 hδ0,
    ← (ENNReal.tendsto_ofReal (hL.add_const δ)).limsup_eq]
  unfold entropyRel
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal ?_)
  have h := partitionEntropy_iterateJoin_le hT hR hQ n
  rw [← hδ] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [hδ0]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
    linarith

end EntropyLimit

section ConvexEntropy

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.KolmogorovSinaiWanted (sum_measure_inter isMeasurablePartition_iterateJoin
  negMulLog_sum_le)

private theorem negMulLog_add_le' {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.negMulLog (u + v) ≤ Real.negMulLog u + Real.negMulLog v := by
  simpa using negMulLog_sum_le Finset.univ ![u, v] (by simp [Fin.forall_fin_two, hu, hv])

private theorem negMulLog_convex_le {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hy : 0 ≤ y) : Real.negMulLog (a * x + b * y) ≤ a * Real.negMulLog x + b * Real.negMulLog y +
      (x * Real.negMulLog a + y * Real.negMulLog b) := by
  have h := negMulLog_add_le' (mul_nonneg ha hx) (mul_nonneg hb hy)
  rw [Real.negMulLog_mul, Real.negMulLog_mul] at h
  linarith

variable {α : Type*} [MeasurableSpace α]

private theorem partitionEntropy_convex_le {μ ν₁ ν₂ : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] {a b : ℝ≥0∞} (hab : a + b = 1)
    (hμ : μ = a • ν₁ + b • ν₂) {ι : Type*} [Fintype ι] {η : ι → Set α}
    (hη₁ : IsMeasurablePartition ν₁ η) (hη₂ : IsMeasurablePartition ν₂ η) :
    partitionEntropy μ η ≤ a.toReal * partitionEntropy ν₁ η + b.toReal * partitionEntropy ν₂ η +
      (Real.negMulLog a.toReal + Real.negMulLog b.toReal) := by
  have ha1 : a ≤ 1 := hab ▸ le_self_add
  have hb1 : b ≤ 1 := hab ▸ le_add_self
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
  have hbt : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hb1
  have hsum1 : ∑ i, (ν₁ (η i)).toReal = 1 := by
    simpa using sum_measure_inter hη₁ MeasurableSet.univ
  have hsum2 : ∑ i, (ν₂ (η i)).toReal = 1 := by
    simpa using sum_measure_inter hη₂ MeasurableSet.univ
  have hmeas : ∀ i, (μ (η i)).toReal =
      a.toReal * (ν₁ (η i)).toReal + b.toReal * (ν₂ (η i)).toReal := by
    intro i
    rw [hμ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top hat (measure_ne_top _ _))
        (ENNReal.mul_ne_top hbt (measure_ne_top _ _)), ENNReal.toReal_mul, ENNReal.toReal_mul]
  unfold partitionEntropy
  simp_rw [hmeas]
  calc ∑ i, Real.negMulLog (a.toReal * (ν₁ (η i)).toReal + b.toReal * (ν₂ (η i)).toReal)
      ≤ ∑ i, (a.toReal * Real.negMulLog (ν₁ (η i)).toReal +
          b.toReal * Real.negMulLog (ν₂ (η i)).toReal +
          ((ν₁ (η i)).toReal * Real.negMulLog a.toReal +
            (ν₂ (η i)).toReal * Real.negMulLog b.toReal)) :=
        Finset.sum_le_sum fun i _ ↦ negMulLog_convex_le ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    _ = a.toReal * ∑ i, Real.negMulLog (ν₁ (η i)).toReal +
          b.toReal * ∑ i, Real.negMulLog (ν₂ (η i)).toReal +
          ((∑ i, (ν₁ (η i)).toReal) * Real.negMulLog a.toReal +
            (∑ i, (ν₂ (η i)).toReal) * Real.negMulLog b.toReal) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul]
    _ = _ := by rw [hsum1, hsum2, one_mul, one_mul]

/-- Conversion of a linear combination of two nonnegative real numbers with finite `ℝ≥0∞`
coefficients. -/
private theorem mul_ofReal_add_mul_ofReal {a b : ℝ≥0∞} (hat : a ≠ ⊤) (hbt : b ≠ ⊤) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : a * ENNReal.ofReal x + b * ENNReal.ofReal y =
      ENNReal.ofReal (a.toReal * x + b.toReal * y) := by
  rw [ENNReal.ofReal_add (mul_nonneg ENNReal.toReal_nonneg hx)
    (mul_nonneg ENNReal.toReal_nonneg hy), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hat, ENNReal.ofReal_toReal hbt]

private theorem entropyRel_convex_le {T : α → α} {μ ν₁ ν₂ : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (h1 : MeasurePreserving T ν₁ ν₁)
    (h2 : MeasurePreserving T ν₂ ν₂) {a b : ℝ≥0∞} (hab : a + b = 1) (hμ : μ = a • ν₁ + b • ν₂)
    {r : ℕ} {ξ : Fin r → Set α} (hξ₁ : IsMeasurablePartition ν₁ ξ)
    (hξ₂ : IsMeasurablePartition ν₂ ξ) :
    entropyRel μ T ξ ≤ a * entropyRel ν₁ T ξ + b * entropyRel ν₂ T ξ := by
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hbt : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  obtain ⟨L₁, hL₁0, hL₁⟩ := exists_tendsto_partitionEntropy h1 hξ₁
  obtain ⟨L₂, hL₂0, hL₂⟩ := exists_tendsto_partitionEntropy h2 hξ₂
  set C : ℝ := Real.negMulLog a.toReal + Real.negMulLog b.toReal
  have hlim : Tendsto (fun n : ℕ ↦ a.toReal * (partitionEntropy ν₁ (iterateJoin T ξ n) / n) +
      b.toReal * (partitionEntropy ν₂ (iterateJoin T ξ n) / n) + C / n) atTop
      (𝓝 (a.toReal * L₁ + b.toReal * L₂)) := by
    simpa using ((hL₁.const_mul a.toReal).add (hL₂.const_mul b.toReal)).add
      (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [entropyRel_eq_ofReal_of_tendsto hL₁, entropyRel_eq_ofReal_of_tendsto hL₂,
    mul_ofReal_add_mul_ofReal hat hbt hL₁0 hL₂0, ← (ENNReal.tendsto_ofReal hlim).limsup_eq]
  unfold entropyRel
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal ?_)
  have h := partitionEntropy_convex_le (ι := Fin n → Fin r) hab hμ
    (isMeasurablePartition_iterateJoin h1 hξ₁ n) (isMeasurablePartition_iterateJoin h2 hξ₂ n)
  rw [mul_div_assoc', mul_div_assoc', ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h n.cast_nonneg

/-- The entropy of a convex combination, with positive weights, of two invariant probability
measures is at most the convex combination of their entropies. -/
theorem ksEntropy_convex_le {T : α → α} {μ ν₁ ν₂ : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (h1 : MeasurePreserving T ν₁ ν₁)
    (h2 : MeasurePreserving T ν₂ ν₂) {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hμ : μ = a • ν₁ + b • ν₂) :
    ksEntropy μ T ≤ a * ksEntropy ν₁ T + b * ksEntropy ν₂ T := by
  have hnull : ∀ s, μ s = 0 → ν₁ s = 0 ∧ ν₂ s = 0 := by
    intro s hs
    rw [hμ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, add_eq_zero] at hs
    exact ⟨(mul_eq_zero.1 hs.1).resolve_left ha.ne', (mul_eq_zero.1 hs.2).resolve_left hb.ne'⟩
  have hpart : ∀ {r : ℕ} {ξ : Fin r → Set α}, IsMeasurablePartition μ ξ →
      IsMeasurablePartition ν₁ ξ ∧ IsMeasurablePartition ν₂ ξ := by
    intro r ξ hξ
    exact ⟨⟨hξ.measurableSet, fun i j hij ↦ (hnull _ (hξ.aedisjoint hij)).1,
      (hnull _ hξ.measure_compl_iUnion).1⟩,
      ⟨hξ.measurableSet, fun i j hij ↦ (hnull _ (hξ.aedisjoint hij)).2,
      (hnull _ hξ.measure_compl_iUnion).2⟩⟩
  conv_lhs => rw [ksEntropy]
  refine iSup_le fun r ↦ iSup_le fun ξ ↦ iSup_le fun hξ ↦ ?_
  obtain ⟨hξ₁, hξ₂⟩ := hpart hξ
  calc entropyRel μ T ξ ≤ a * entropyRel ν₁ T ξ + b * entropyRel ν₂ T ξ :=
        entropyRel_convex_le h1 h2 hab hμ hξ₁ hξ₂
    _ ≤ a * ksEntropy ν₁ T + b * ksEntropy ν₂ T := by
        gcongr
        · exact entropyRel_le_ksEntropy T hξ₁
        · exact entropyRel_le_ksEntropy T hξ₂

end ConvexEntropy

section EntropyConcave

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy

variable {α : Type*} [MeasurableSpace α]

private theorem measure_toReal_convex {μ ν₁ ν₂ : Measure α} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] {a b : ℝ≥0∞} (hab : a + b = 1) (hμ : μ = a • ν₁ + b • ν₂)
    (s : Set α) : (μ s).toReal = a.toReal * (ν₁ s).toReal + b.toReal * (ν₂ s).toReal := by
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hbt : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  rw [hμ, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top hat (measure_ne_top _ _)) (ENNReal.mul_ne_top hbt (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]

/-- Concavity of partition entropy in the measure. -/
private theorem partitionEntropy_concave_ge {μ ν₁ ν₂ : Measure α} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] {a b : ℝ≥0∞} (hab : a + b = 1) (hμ : μ = a • ν₁ + b • ν₂)
    {ι : Type*} [Fintype ι] (η : ι → Set α) :
    a.toReal * partitionEntropy ν₁ η + b.toReal * partitionEntropy ν₂ η ≤
      ∑ i, Real.negMulLog (μ (η i)).toReal := by
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hbt : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  have hab' : a.toReal + b.toReal = 1 := by
    rw [← ENNReal.toReal_add hat hbt, hab, ENNReal.toReal_one]
  unfold partitionEntropy
  simp_rw [measure_toReal_convex hab hμ]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := Real.concaveOn_negMulLog.2 (Set.mem_Ici.2 (ENNReal.toReal_nonneg (a := ν₁ (η i))))
    (Set.mem_Ici.2 (ENNReal.toReal_nonneg (a := ν₂ (η i)))) ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg hab'
  simpa [smul_eq_mul] using this

/-- Concavity of the entropy relative to a partition, for invariant measures. -/
private theorem entropyRel_concave_ge {T : α → α} {μ ν₁ ν₂ : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (h1 : MeasurePreserving T ν₁ ν₁)
    (h2 : MeasurePreserving T ν₂ ν₂) {a b : ℝ≥0∞} (hab : a + b = 1) (hμ : μ = a • ν₁ + b • ν₂)
    {r : ℕ} {ξ : Fin r → Set α} (hξ₁ : IsMeasurablePartition ν₁ ξ)
    (hξ₂ : IsMeasurablePartition ν₂ ξ) :
    a * entropyRel ν₁ T ξ + b * entropyRel ν₂ T ξ ≤ entropyRel μ T ξ := by
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_self_add)
  have hbt : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hab ▸ le_add_self)
  obtain ⟨L₁, hL₁0, hL₁⟩ := exists_tendsto_partitionEntropy h1 hξ₁
  obtain ⟨L₂, hL₂0, hL₂⟩ := exists_tendsto_partitionEntropy h2 hξ₂
  rw [entropyRel_eq_ofReal_of_tendsto hL₁, entropyRel_eq_ofReal_of_tendsto hL₂]
  have hlim : Tendsto (fun n : ℕ ↦ a.toReal * (partitionEntropy ν₁ (iterateJoin T ξ n) / n) +
      b.toReal * (partitionEntropy ν₂ (iterateJoin T ξ n) / n)) atTop
      (𝓝 (a.toReal * L₁ + b.toReal * L₂)) :=
    (hL₁.const_mul _).add (hL₂.const_mul _)
  rw [mul_ofReal_add_mul_ofReal hat hbt hL₁0 hL₂0, ← (ENNReal.tendsto_ofReal hlim).limsup_eq]
  unfold entropyRel
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal ?_)
  have := partitionEntropy_concave_ge hab hμ (iterateJoin T ξ n)
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right this n.cast_nonneg

end EntropyConcave

section EntropyConcaveSup

open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.KolmogorovSinaiWanted (partitionEntropy_congr partitionEntropy_le_join
  isMeasurablePartition_iterateJoin iterateJoin_join)

variable {α : Type*} [MeasurableSpace α]

/-- A partition modulo null sets agrees almost everywhere with an exact partition. -/
private theorem exists_exact_partition {ν : Measure α} [IsProbabilityMeasure ν] {r : ℕ}
    {ξ : Fin r → Set α} (hξ : IsMeasurablePartition ν ξ) :
    ∃ ξ' : Fin r → Set α, (∀ i, MeasurableSet (ξ' i)) ∧ Pairwise (Function.onFun Disjoint ξ') ∧
      (⋃ i, ξ' i) = Set.univ ∧ ∀ i, ξ' i =ᵐ[ν] ξ i := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exfalso
    have h := hξ.measure_compl_iUnion
    simp at h
  set i₀ : Fin r := ⟨0, hr⟩
  set C : Set α := (⋃ i, ξ i)ᶜ with hC
  set D : Fin r → Set α := fun i ↦ if i = i₀ then C else ∅ with hD
  have hDC : ∀ i, D i ⊆ C := fun i ↦ by
    simp only [hD]
    split_ifs
    · exact le_rfl
    · exact Set.empty_subset _
  have hAC : ∀ k, Disjoint (disjointed ξ k) C := fun k ↦
    Set.disjoint_compl_right_iff_subset.2 ((disjointed_subset ξ k).trans (Set.subset_iUnion ξ k))
  have hCm : MeasurableSet C := (MeasurableSet.iUnion hξ.measurableSet).compl
  have hCnull : ν C = 0 := hξ.measure_compl_iUnion
  refine ⟨fun i ↦ disjointed ξ i ∪ D i, fun i ↦ ?_, fun i j hij ↦ ?_, ?_, fun i ↦ ?_⟩
  · refine MeasurableSet.union ?_ ?_
    · rw [disjointed_eq_inter_compl]
      exact (hξ.measurableSet i).inter
        (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ (hξ.measurableSet j).compl)
    · simp only [hD]
      split_ifs
      · exact hCm
      · exact MeasurableSet.empty
  · simp only [Function.onFun]
    rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    refine ⟨⟨disjoint_disjointed ξ hij, (hAC i).mono_right (hDC j)⟩,
      ((hAC j).mono_right (hDC i)).symm, ?_⟩
    by_cases hi : i = i₀
    · have hj : j ≠ i₀ := fun hj ↦ hij (hi.trans hj.symm)
      simp [hD, hj]
    · simp [hD, hi]
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ ⋃ i, ξ i
    · rw [← iUnion_disjointed] at hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      exact Set.mem_iUnion.2 ⟨i, Or.inl hi⟩
    · refine Set.mem_iUnion.2 ⟨i₀, Or.inr ?_⟩
      have hDi₀ : D i₀ = C := by simp [hD]
      rw [hDi₀, hC]
      exact hx
  · refine ae_eq_set.2 ⟨?_, ?_⟩
    · refine measure_mono_null (fun x hx ↦ ?_) hCnull
      rcases hx.1 with h | h
      · exact absurd (disjointed_subset ξ i h) hx.2
      · exact hDC i h
    · have hsub : ξ i \ (disjointed ξ i ∪ D i) ⊆ ⋃ j ∈ {j | j ≠ i}, ξ i ∩ ξ j := by
        intro x hx
        have hx2 : x ∉ disjointed ξ i := fun h ↦ hx.2 (Or.inl h)
        rw [disjointed_eq_inter_compl] at hx2
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, not_and, not_forall,
          not_not] at hx2
        obtain ⟨j, hj, hxj⟩ := hx2 hx.1
        exact Set.mem_biUnion (x := j) (ne_of_lt hj) ⟨hx.1, hxj⟩
      refine measure_mono_null hsub ((measure_biUnion_null_iff (Set.to_countable _)).2
        fun j hj ↦ hξ.aedisjoint (Ne.symm hj))

/-- For a map preserving a probability measure, the entropy relative to a finite partition depends
only on the partition modulo null sets. -/
private theorem entropyRel_congr_ae {ν : Measure α} [IsProbabilityMeasure ν] {T : α → α}
    (hT : MeasurePreserving T ν ν) {r : ℕ} {ξ ξ' : Fin r → Set α} (h : ∀ i, ξ' i =ᵐ[ν] ξ i) :
    entropyRel ν T ξ' = entropyRel ν T ξ := by
  have hmeas : ∀ n w, ν (iterateJoin T ξ' n w) = ν (iterateJoin T ξ n w) := by
    intro n w
    apply measure_congr
    exact EventuallyEqSet.countable_iInter fun k ↦
      (hT.iterate k).quasiMeasurePreserving.preimage_ae_eq (h (w k))
  unfold entropyRel partitionEntropy
  simp_rw [hmeas]

/-- The join of two partitions, indexed by `Fin (r * s)`. -/
private def joinFin {r s : ℕ} (ξ : Fin r → Set α) (η : Fin s → Set α) : Fin (r * s) → Set α :=
  fun k ↦ ξ (finProdFinEquiv.symm k).1 ∩ η (finProdFinEquiv.symm k).2

private theorem partitionEntropy_iterateJoin_joinFin {ν : Measure α} [IsProbabilityMeasure ν]
    {T : α → α} {r s : ℕ}
    (ξ : Fin r → Set α) (η : Fin s → Set α) (n : ℕ) :
    partitionEntropy ν (iterateJoin T (joinFin ξ η) n) =
      partitionEntropy ν (fun p : (Fin n → Fin r) × (Fin n → Fin s) ↦
        iterateJoin T ξ n p.1 ∩ iterateJoin T η n p.2) := by
  refine partitionEntropy_congr ((Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv.symm).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)) fun w ↦ ?_
  have : iterateJoin T (joinFin ξ η) n w =
      iterateJoin T (fun p : Fin r × Fin s ↦ ξ p.1 ∩ η p.2) n
        (fun k ↦ finProdFinEquiv.symm (w k)) :=
    rfl
  rw [this, iterateJoin_join]
  rfl

/-- For a map preserving a probability measure and finite measurable partitions `ξ` and `η`, the
entropies relative to `ξ` and to `η` are at most that relative to their join. -/
private theorem entropyRel_le_joinFin {ν : Measure α} [IsProbabilityMeasure ν] {T : α → α}
    (hT : MeasurePreserving T ν ν) {r s : ℕ} {ξ : Fin r → Set α} {η : Fin s → Set α}
    (hξ : IsMeasurablePartition ν ξ) (hη : IsMeasurablePartition ν η) :
    entropyRel ν T ξ ≤ entropyRel ν T (joinFin ξ η) ∧
      entropyRel ν T η ≤ entropyRel ν T (joinFin ξ η) := by
  have h1 : ∀ n, partitionEntropy ν (iterateJoin T ξ n) ≤
      partitionEntropy ν (iterateJoin T (joinFin ξ η) n) := by
    intro n
    rw [partitionEntropy_iterateJoin_joinFin]
    exact partitionEntropy_le_join (measurableSet_iterateJoin hT.measurable hξ.measurableSet n)
      (isMeasurablePartition_iterateJoin hT hη n)
  have h2 : ∀ n, partitionEntropy ν (iterateJoin T η n) ≤
      partitionEntropy ν (iterateJoin T (joinFin ξ η) n) := by
    intro n
    rw [partitionEntropy_iterateJoin_joinFin]
    have h := partitionEntropy_le_join (measurableSet_iterateJoin hT.measurable hη.measurableSet n)
      (isMeasurablePartition_iterateJoin hT hξ n)
    refine h.trans_eq (partitionEntropy_congr (Equiv.prodComm _ _) fun p ↦ ?_)
    simp [Set.inter_comm]
  constructor
  · exact limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (h1 n) n.cast_nonneg))
  · exact limsup_le_limsup (Eventually.of_forall fun n ↦ ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (h2 n) n.cast_nonneg))

/-- The entropy of a convex combination of two invariant probability measures is at least the convex
combination of their entropies: the Kolmogorov–Sinai entropy is concave in the invariant measure. -/
theorem ksEntropy_concave_ge {T : α → α} {μ ν₁ ν₂ : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (h1 : MeasurePreserving T ν₁ ν₁)
    (h2 : MeasurePreserving T ν₂ ν₂) {a b : ℝ≥0∞} (hab : a + b = 1) (hμ : μ = a • ν₁ + b • ν₂) :
    a * ksEntropy ν₁ T + b * ksEntropy ν₂ T ≤ ksEntropy μ T := by
  have key : ∀ {r₁ r₂ : ℕ} {ξ₁ : Fin r₁ → Set α} {ξ₂ : Fin r₂ → Set α},
      IsMeasurablePartition ν₁ ξ₁ → IsMeasurablePartition ν₂ ξ₂ →
      a * entropyRel ν₁ T ξ₁ + b * entropyRel ν₂ T ξ₂ ≤ ksEntropy μ T := by
    intro r₁ r₂ ξ₁ ξ₂ hξ₁ hξ₂
    obtain ⟨ξ₁', hm₁, hd₁, hu₁, hae₁⟩ := exists_exact_partition hξ₁
    obtain ⟨ξ₂', hm₂, hd₂, hu₂, hae₂⟩ := exists_exact_partition hξ₂
    have hζm : ∀ k, MeasurableSet (joinFin ξ₁' ξ₂' k) := fun k ↦ (hm₁ _).inter (hm₂ _)
    have hζd : Pairwise (Function.onFun Disjoint (joinFin ξ₁' ξ₂')) := by
      intro k l hkl
      have hne : finProdFinEquiv.symm k ≠ finProdFinEquiv.symm l :=
        fun h ↦ hkl (finProdFinEquiv.symm.injective h)
      by_cases h₁ : (finProdFinEquiv.symm k).1 = (finProdFinEquiv.symm l).1
      · have h₂ : (finProdFinEquiv.symm k).2 ≠ (finProdFinEquiv.symm l).2 :=
          fun h₂ ↦ hne (Prod.ext h₁ h₂)
        exact ((hd₂ h₂).mono Set.inter_subset_right Set.inter_subset_right)
      · exact ((hd₁ h₁).mono Set.inter_subset_left Set.inter_subset_left)
    have hζu : (⋃ k, joinFin ξ₁' ξ₂' k) = Set.univ := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hu₁ ▸ Set.mem_univ x)
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hu₂ ▸ Set.mem_univ x)
      refine Set.mem_iUnion.2 ⟨finProdFinEquiv (i, j), ?_⟩
      simp only [joinFin, Equiv.symm_apply_apply]
      exact ⟨hi, hj⟩
    have hζ : ∀ ρ : Measure α, IsMeasurablePartition ρ (joinFin ξ₁' ξ₂') :=
      fun ρ ↦ isMeasurablePartition_of_exact ρ hζm hζd hζu
    calc a * entropyRel ν₁ T ξ₁ + b * entropyRel ν₂ T ξ₂
        = a * entropyRel ν₁ T ξ₁' + b * entropyRel ν₂ T ξ₂' := by
          rw [entropyRel_congr_ae h1 hae₁, entropyRel_congr_ae h2 hae₂]
      _ ≤ a * entropyRel ν₁ T (joinFin ξ₁' ξ₂') + b * entropyRel ν₂ T (joinFin ξ₁' ξ₂') := by
          gcongr
          · exact (entropyRel_le_joinFin h1 (isMeasurablePartition_of_exact ν₁ hm₁ hd₁ hu₁)
              (isMeasurablePartition_of_exact ν₁ hm₂ hd₂ hu₂)).1
          · exact (entropyRel_le_joinFin h2 (isMeasurablePartition_of_exact ν₂ hm₁ hd₁ hu₁)
              (isMeasurablePartition_of_exact ν₂ hm₂ hd₂ hu₂)).2
      _ ≤ entropyRel μ T (joinFin ξ₁' ξ₂') :=
          entropyRel_concave_ge h1 h2 hab hμ (hζ ν₁) (hζ ν₂)
      _ ≤ ksEntropy μ T := entropyRel_le_ksEntropy T (hζ μ)
  have triv : ∀ ρ : Measure α, IsMeasurablePartition ρ (fun _ : Fin 1 ↦ (Set.univ : Set α)) :=
    fun ρ ↦ isMeasurablePartition_of_exact ρ (fun _ ↦ MeasurableSet.univ)
      (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
      (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨0, Set.mem_univ x⟩)
  conv_lhs => rw [ksEntropy, ksEntropy]
  rw [ENNReal.mul_iSup, ENNReal.mul_iSup]
  refine ENNReal.iSup_add_iSup_le fun r₁ r₂ ↦ ?_
  rw [ENNReal.mul_iSup, ENNReal.mul_iSup]
  refine ENNReal.iSup_add_iSup_le fun ξ₁ ξ₂ ↦ ?_
  rw [ENNReal.mul_iSup, ENNReal.mul_iSup]
  by_cases hξ₁ : IsMeasurablePartition ν₁ ξ₁ <;> by_cases hξ₂ : IsMeasurablePartition ν₂ ξ₂
  · simp only [iSup_pos hξ₁, iSup_pos hξ₂]
    exact key hξ₁ hξ₂
  · simp only [iSup_pos hξ₁, iSup_neg hξ₂, ENNReal.bot_eq_zero, add_zero]
    exact le_self_add.trans (key hξ₁ (triv ν₂))
  · simp only [iSup_neg hξ₁, iSup_pos hξ₂, ENNReal.bot_eq_zero, zero_add]
    exact le_add_self.trans (key (triv ν₁) hξ₂)
  · simp only [iSup_neg hξ₁, iSup_neg hξ₂, ENNReal.bot_eq_zero, add_zero]
    exact zero_le

end EntropyConcaveSup

end MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropyAffine
