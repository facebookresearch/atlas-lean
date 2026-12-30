/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal.Parallelograms

/-!
# Exceptions to Littlewood's conjecture: the high entropy case

Let `i, j, k` be distinct, and let an ergodic diagonal-invariant probability measure be carried by a
compact diagonal-invariant `K₀ ⊆ K δ`, `δ > 0`. If `U_{ij}` and `U_{jk}` are nontrivial, every
conull set contains a typical parallelogram (`exists_typical_parallelogram`). On a suitable conull
subset of `K₀`, points related by either subgroup have the same `U_{ik}`-return times to `K₀`. The
commutator then gives a nonzero period of these returns, contradicting `false_of_periodic_returns`
(`false_of_chain`).

## References

* [M. Einsiedler, A. Katok and E. Lindenstrauss, *Invariant measures and the set of exceptions to
  Littlewood's conjecture* (Theorem 2.2 and §3)][einsiedler2006invariant], for the high entropy
  case in general; the compact-carrier obstruction above is formalized here for
  `SL₃(ℝ)/SL₃(ℤ)`
-/

@[expose] public section

namespace MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal

open MeasureTheory Filter Topology Set
open scoped ENNReal Matrix
open MathlibExt.Dynamics.Ergodic.HopfArgument

/-- **Hopf argument along a root subgroup.** Let a diagonal-invariant probability measure be carried
by a compact set mapped into itself by a diagonal element contracting `U_{pq}`. A measurable
integrable real function invariant under that element agrees at any two points of a suitable conull
set on the same `U_{pq}`-orbit. -/
private theorem exists_conull_eq_along_root (μ : Measure X) [IsProbabilityMeasure μ] (hinv : AInv μ)
    {K₀ : Set X} (hK₀ : IsCompact K₀) (hμK : μ K₀ = 1) {s t : ℝ}
    (hmaps : ∀ x ∈ K₀, aG s t • x ∈ K₀) {p q : Fin 3} (hpq : p ≠ q) (hlt : ex s t p < ex s t q)
    {f : X → ℝ} (hfm : Measurable f) (hf : Integrable f μ) (hfinv : ∀ x, f (aG s t • x) = f x) :
    ∃ Z : Set X, μ Zᶜ = 0 ∧ ∀ x ∈ Z, ∀ r : ℝ, rootG hpq r • x ∈ Z → f (rootG hpq r • x) = f x := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  set T : X → X := fun x ↦ aG s t • x with hT
  set lam : ℝ := Real.exp (ex s t p - ex s t q) with hlam
  have hl0 : 0 < lam := Real.exp_pos _
  have hl1 : lam < 1 := (Real.exp_lt_exp.2 (sub_neg.2 hlt)).trans_eq Real.exp_zero
  have hTn : ∀ (n : ℕ) (r : ℝ) (x : X), T^[n] (rootG hpq r • x) =
      rootG hpq (lam ^ n * r) • T^[n] x := fun n r x ↦ by
    simp only [hT, smul_iterate_apply, aG_pow_smul_rootG, hlam]
  have hpow : ∀ x ∈ K₀, ∀ l : ℕ, T^[l] x ∈ K₀ := fun x hx l ↦
    Set.MapsTo.iterate (fun _ h ↦ hmaps _ h) l hx
  have hroot0 : rootG hpq 0 = 1 := Matrix.SpecialLinearGroup.transvection_coeff_zero hpq
  set S : ℕ → Set (X × X) := fun R ↦
    {z | z.1 ∈ K₀ ∧ ∃ r : ℝ, |r| ≤ R ∧ z.2 = rootG hpq r • z.1} with hS
  have hmono : Monotone S := by
    rintro R R' h ⟨x, y⟩ ⟨hx, r, hr, hy⟩
    exact ⟨hx, r, hr.trans (by exact_mod_cast h), hy⟩
  have hcontr : ∀ R, ∀ δ > 0, ∃ n, ∀ z ∈ S R, dist (T^[n] z.1) (T^[n] z.2) < δ := by
    intro R δ hδ
    obtain ⟨V, hV, V', hV', hVV'⟩ :=
      exists_nhds_dist_smul_lt hK₀ (isCompact_singleton (x := (1 : G))) hδ
    have hev : ∀ᶠ r in 𝓝 (0 : ℝ), rootG hpq r ∈ V :=
      (continuous_rootG hpq).continuousAt.preimage_mem_nhds (by rw [hroot0]; exact hV)
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    have hlim : Tendsto (fun n : ℕ ↦ lam ^ n * (R : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hl0.le hl1).mul_const (R : ℝ)
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hη)).exists
    refine ⟨n, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, r, hr, hy⟩
    simp only at hx hy ⊢
    subst hy
    have hmem : rootG hpq (lam ^ n * r) ∈ V := hball (by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (pow_pos hl0 n)]
      exact (mul_le_mul_of_nonneg_left hr (pow_pos hl0 n).le).trans_lt hn)
    have h := hVV' _ hmem 1 (mem_of_mem_nhds hV') 1 rfl _ (hpow x hx n)
    rw [mul_one, mul_one, one_smul, ← hTn] at h
    rw [dist_comm]
    exact h
  obtain ⟨Z', hZ', heq⟩ := exists_conull_eq_of_contracted (hinv s t) hfm hf
    (Eventually.of_forall hfinv) hmono hcontr
  have hK0 : μ K₀ᶜ = 0 := (prob_compl_eq_zero_iff hK₀.isClosed.measurableSet).2 hμK
  refine ⟨K₀ ∩ Z', ?_, fun x hx r hy ↦ ?_⟩
  · rw [Set.compl_inter]
    exact measure_union_null hK0 hZ'
  · obtain ⟨R, hR⟩ := exists_nat_ge |r|
    exact (heq R (x, rootG hpq r • x) ⟨hx.1, r, hR, rfl⟩ hx.2 hy.2).symm

/-- **The high entropy case.** Let `i, j, k` be distinct. The root subgroups `U_{ij}` and `U_{jk}`
are not both nontrivial for an ergodic diagonal-invariant probability measure carried by a compact
diagonal-invariant set of lattices without nonzero vectors shorter than some `δ > 0`. -/
theorem false_of_chain {δ : ℝ} (hδ : 0 < δ) (μ : Measure X) [IsProbabilityMeasure μ]
    (hinv : AInv μ) (herg : AErg μ) {K₀ : Set X} (hK₀ : IsCompact K₀) (hKδ : K₀ ⊆ K δ)
    (hμK : μ K₀ = 1) (hmaps : ∀ s t, ∀ x ∈ K₀, aG s t • x ∈ K₀) {i j k : Fin 3} (hij : i ≠ j)
    (hjk : j ≠ k) (hik : i ≠ k) (h1 : ¬ IsTrivialRoot μ hij) (h2 : ¬ IsTrivialRoot μ hjk) :
    False := by
  classical
  -- diagonal elements centralizing `U_{ik}` and contracting `U_{ij}`, respectively `U_{jk}`
  have hexp : ∀ c : ℝ, ∃ s t : ℝ, ex s t i = c ∧ ex s t k = c ∧ ex s t j = -(2 * c) := by
    intro c
    obtain ⟨s, t, h1, h2, h3⟩ := exists_ex_eq hij hjk hik (show c + -(2 * c) + c = 0 by ring)
    exact ⟨s, t, h1, h3, h2⟩
  obtain ⟨s₁, t₁, hi₁, hk₁, hj₁⟩ := hexp (-1)
  obtain ⟨s₂, t₂, hi₂, hk₂, hj₂⟩ := hexp 1
  -- return sets are invariant under diagonal elements centralizing `U_{ik}`
  have hcent : ∀ s t : ℝ, ex s t i = ex s t k → ∀ a b : ℝ, ∀ x : X,
      aG s t • x ∈ returnSet hik K₀ a b ↔ x ∈ returnSet hik K₀ a b := by
    intro s t hst a b x
    have hc : ∀ r : ℝ, rootG hik r • aG s t • x = aG s t • rootG hik r • x := by
      intro r
      rw [smul_smul, smul_smul, aG_mul_rootG, hst, sub_self, Real.exp_zero, one_mul]
    constructor
    · rintro ⟨r, hr, hx⟩
      refine ⟨r, hr, ?_⟩
      have h := hmaps (-s) (-t) _ hx
      rwa [hc, smul_smul, aG_neg_mul, one_smul] at h
    · rintro ⟨r, hr, hx⟩
      exact ⟨r, hr, by rw [hc]; exact hmaps _ _ _ hx⟩
  set f : ℚ × ℚ → X → ℝ := fun q ↦ (returnSet hik K₀ q.1 q.2).indicator fun _ ↦ 1 with hf
  have hfm : ∀ q, Measurable (f q) := fun q ↦
    measurable_const.indicator (isClosed_returnSet hik hK₀ _ _).measurableSet
  have hfi : ∀ q, Integrable (f q) μ := fun q ↦
    (integrable_const (1 : ℝ)).indicator (isClosed_returnSet hik hK₀ _ _).measurableSet
  have hfinv : ∀ s t : ℝ, ex s t i = ex s t k → ∀ q x, f q (aG s t • x) = f q x := by
    intro s t hst q x
    simp only [hf, Set.indicator_apply, hcent s t hst]
  choose Z₁ hZ₁ hZ₁' using fun q ↦ exists_conull_eq_along_root μ hinv hK₀ hμK (hmaps s₁ t₁) hij
    (by rw [hi₁, hj₁]; norm_num) (hfm q) (hfi q) (hfinv s₁ t₁ (hi₁.trans hk₁.symm) q)
  choose Z₂ hZ₂ hZ₂' using fun q ↦ exists_conull_eq_along_root μ hinv hK₀ hμK (hmaps s₂ t₂) hjk
    (by rw [hj₂, hk₂]; norm_num) (hfm q) (hfi q) (hfinv s₂ t₂ (hi₂.trans hk₂.symm) q)
  set Z : Set X := K₀ ∩ ⋂ q, (Z₁ q ∩ Z₂ q) with hZ
  have hZ0 : μ Zᶜ = 0 := by
    rw [hZ, Set.compl_inter, Set.compl_iInter]
    refine measure_union_null
      ((prob_compl_eq_zero_iff hK₀.isClosed.measurableSet).2 hμK) (measure_iUnion_null fun q ↦ ?_)
    rw [Set.compl_inter]
    exact measure_union_null (hZ₁ q) (hZ₂ q)
  have hret : ∀ x y : X, (∀ q, f q x = f q y) → ∀ r : ℝ, rootG hik r • x ∈ K₀ →
      rootG hik r • y ∈ K₀ := by
    intro x y hxy r hr
    refine mem_of_forall_returnSet hik hK₀ fun q hq1 hq2 ↦ ?_
    have hx : x ∈ returnSet hik K₀ q.1 q.2 := ⟨r, ⟨hq1.le, hq2.le⟩, hr⟩
    have h := hxy q
    simp only [hf, Set.indicator_apply, hx, ↓reduceIte] at h
    by_contra hy
    simp [hy] at h
  obtain ⟨x, hx, s, t, hs, ht, hy, hz, hw', hw⟩ :=
    exists_typical_parallelogram μ hinv herg hK₀ hμK hmaps hij hjk hik h1 h2 hZ0
  have m1 : ∀ {y : X}, y ∈ Z → ∀ q, y ∈ Z₁ q := fun h q ↦ (Set.mem_iInter.1 h.2 q).1
  have m2 : ∀ {y : X}, y ∈ Z → ∀ q, y ∈ Z₂ q := fun h q ↦ (Set.mem_iInter.1 h.2 q).2
  -- the return sets of `v u x` and `u v x` are that of `x`
  have e1 : ∀ q, f q (rootG hjk t • rootG hij s • x) = f q x := fun q ↦
    (hZ₂' q _ (m2 hy q) t (m2 hw' q)).trans (hZ₁' q _ (m1 hx q) s (m1 hy q))
  have e2 : ∀ q, f q (rootG hij s • rootG hjk t • x) = f q x := fun q ↦
    (hZ₁' q _ (m1 hz q) s (m1 hw q)).trans (hZ₂' q _ (m2 hx q) t (m2 hz q))
  have hcom : rootG hij s • rootG hjk t • x =
      rootG hik (s * t) • rootG hjk t • rootG hij s • x := by
    rw [smul_smul, rootG_comm hij hjk hik, mul_smul, mul_smul]
  -- so it is periodic with period `s t`
  have hfwd : ∀ r : ℝ, rootG hik r • x ∈ K₀ → rootG hik (r + s * t) • x ∈ K₀ := by
    intro r hr
    have h := hret x _ (fun q ↦ (e2 q).symm) r hr
    rw [hcom, smul_smul, ← Matrix.SpecialLinearGroup.transvection_add] at h
    exact hret _ x e1 _ h
  have hbwd : ∀ r : ℝ, rootG hik r • x ∈ K₀ → rootG hik (r - s * t) • x ∈ K₀ := by
    intro r hr
    have h := hret x _ (fun q ↦ (e1 q).symm) r hr
    have h' : rootG hik (r - s * t) • rootG hij s • rootG hjk t • x ∈ K₀ := by
      rw [hcom, smul_smul, ← Matrix.SpecialLinearGroup.transvection_add, sub_add_cancel]
      exact h
    exact hret _ x e2 _ h'
  refine false_of_periodic_returns hδ hK₀ hKδ hmaps hik (mul_ne_zero hs ht) (x := x) fun n ↦ ?_
  have h0 : rootG hik (((0 : ℤ) : ℝ) * (s * t)) • x ∈ K₀ := by
    have : rootG hik 0 = 1 := Matrix.SpecialLinearGroup.transvection_coeff_zero hik
    simpa [this] using hx.1
  induction n using Int.induction_on with
  | zero => exact h0
  | succ n ih =>
    have := hfwd _ ih
    push_cast at this ⊢
    rwa [add_mul, one_mul]
  | pred n ih =>
    have := hbwd _ ih
    push_cast at this ⊢
    rwa [sub_mul, one_mul]

end MathlibExt.Dynamics.EinsiedlerKatokLindenstrauss.Internal
