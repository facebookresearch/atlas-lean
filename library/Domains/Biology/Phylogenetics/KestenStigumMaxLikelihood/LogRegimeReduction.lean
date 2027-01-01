/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.PolynomialBranch

/-!
# The logarithmic regime from a neighbourhood count and a distance-dependent test

Let `dist` assign a natural number to each pair of regular phylogenies on `n` taxa. Suppose
that

* (count) at most `(C n^p)^D` distinct leaf laws come from regular phylogenies within `dist`
  `D` of a regular phylogeny `T₀`;
* (positivity) regular phylogenies with different split sets are at `dist ≥ 1`;
* (test) for regular `T₀`, `T` with different split sets and every `k`, some event `A` has
  `P_{T₀}[A] + P_T[Aᶜ] ≤ C₁ e^{-C₂ k dist(T₀, T)}`.

Then `⌈κ log n⌉₊` sites suffice for maximum likelihood on `𝕐_{f,g}[Δ]` at every `n ≥ 2`, for
some `κ`. The count is over leaf laws rather than over `UTree` terms: each phylogeny has many
`UTree` representations (choice of root edge and of child order), and the event that
maximum likelihood prefers `T` over `T₀` depends on `T` only through its leaf law.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MeasureTheory MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution
open MathlibExt.Probability.Statistics.LikelihoodRatioErrorSum

theorem sum_Icc_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (N : ℕ) :
    ∑ D ∈ Finset.Icc 1 N, x ^ D ≤ 2 * x := by
  have key : ∀ N : ℕ, ∑ D ∈ Finset.Icc 1 N, x ^ D ≤ 2 * x - 2 * x ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : 0 ≤ x ^ (N + 1) := pow_nonneg hx0 _
      have h2 : x ^ (N + 1 + 1) = x * x ^ (N + 1) := by ring
      rw [h2]
      nlinarith
  have := key N
  have h1 : 0 ≤ x ^ (N + 1) := pow_nonneg hx0 _
  linarith

/- The dataset law depends on the tree only through its leaf law. -/
theorem datasetLaw_congr {n : ℕ} {T T' : UTree (Fin n)} (h : leafLaw T = leafLaw T') (k : ℕ) :
    datasetLaw T k = datasetLaw T' k := by
  simp only [datasetLaw, h]

/- **Union bound over leaf laws.** Under the count, positivity and test hypotheses, with
`x = C n^p e^{-C₂ k}` at most `1/2`, maximum likelihood fails on a regular `T₀` with
probability at most `2 C₁ x`. -/
theorem fail_le_of_count_test {f g Δ : ℝ} (hf : 0 < f) (hΔ : 0 < Δ) {ΨML : ReconMethod}
    (hML : IsMaxLikelihood ΨML f g Δ) {n : ℕ} (hn : 2 ≤ n)
    (dist : UTree (Fin n) → UTree (Fin n) → ℕ) (C p : ℕ) {T₀ : UTree (Fin n)}
    (h₀ : T₀ ∈ regPhylo f g Δ n)
    (hcount : ∀ D : ℕ, {ℓ : PMF (Fin n → Bool) | ∃ T ∈ regPhylo f g Δ n, leafLaw T = ℓ ∧
      dist T₀ T ≤ D}.encard ≤ ((C * n ^ p) ^ D : ℕ))
    (hpos : ∀ T ∈ regPhylo f g Δ n, utreeSplitSet T ≠ utreeSplitSet T₀ → 1 ≤ dist T₀ T)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) {k : ℕ}
    (htest : ∀ T ∈ regPhylo f g Δ n, utreeSplitSet T ≠ utreeSplitSet T₀ →
      ∃ A : Set (Fin k → (Fin n → Bool)), (datasetLaw T₀ k).real A + (datasetLaw T k).real Aᶜ ≤
        C₁ * Real.exp (-C₂ * k * dist T₀ T))
    (hx : (C * n ^ p : ℝ) * Real.exp (-C₂ * k) ≤ 1 / 2) :
    1 - 2 * C₁ * ((C * n ^ p : ℝ) * Real.exp (-C₂ * k)) ≤ successProb ΨML T₀ k := by
  classical
  obtain ⟨S, hS, -⟩ := exists_finset_regPhylo (f := f) (g := g) hΔ (by omega : 1 ≤ n)
  set μ := datasetLaw T₀ k
  set x : ℝ := (C * n ^ p : ℝ) * Real.exp (-C₂ * k)
  have hx0 : 0 ≤ x := by positivity
  set R := S.filter fun T => T ∈ regPhylo f g Δ n ∧ utreeSplitSet T ≠ utreeSplitSet T₀
  set L := R.image leafLaw
  -- a representative of each leaf law
  set rep : PMF (Fin n → Bool) → UTree (Fin n) := fun ℓ =>
    if h : ∃ T ∈ R, leafLaw T = ℓ then h.choose else T₀
  have hrep : ∀ ℓ ∈ L, rep ℓ ∈ R ∧ leafLaw (rep ℓ) = ℓ := by
    intro ℓ hℓ
    have h : ∃ T ∈ R, leafLaw T = ℓ := Finset.mem_image.mp hℓ
    simp only [rep, dite_eq_left h]
    exact h.choose_spec
  set d : PMF (Fin n → Bool) → ℕ := fun ℓ => dist T₀ (rep ℓ)
  set M : PMF (Fin n → Bool) → Set (Fin k → (Fin n → Bool)) :=
    fun ℓ => {ω | μ {ω} ≤ datasetLaw (rep ℓ) k {ω}}
  have hμ : IsProbabilityMeasure μ := by simp only [μ, datasetLaw]; infer_instance
  have hfin : ∀ T : UTree (Fin n), IsProbabilityMeasure (datasetLaw T k) := fun T => by
    simp only [datasetLaw]; infer_instance
  -- failure is covered by the events `M ℓ`
  set F := {data : Fin k → (Fin n → Bool) | ΨML n k data ≠ utreeSplitSet T₀}
  have hsub : F ⊆ ⋃ ℓ ∈ L, M ℓ := by
    intro data hdata
    obtain ⟨T, hT, hne, hle⟩ := exists_pref_of_fail hf hML hn h₀ hdata
    have hTR : T ∈ R := Finset.mem_filter.mpr ⟨hS hT, hT, hne⟩
    have hℓ : leafLaw T ∈ L := Finset.mem_image_of_mem _ hTR
    simp only [Set.mem_iUnion]
    refine ⟨leafLaw T, hℓ, ?_⟩
    change μ {data} ≤ datasetLaw (rep (leafLaw T)) k {data}
    rw [datasetLaw_congr (hrep _ hℓ).2]
    exact hle
  -- each event is bounded by the test
  have hM : ∀ ℓ ∈ L, μ.real (M ℓ) ≤ C₁ * Real.exp (-C₂ * k * d ℓ) := by
    intro ℓ hℓ
    obtain ⟨hR, -⟩ := hrep ℓ hℓ
    obtain ⟨-, hT, hne⟩ := Finset.mem_filter.mp hR
    obtain ⟨A, hA⟩ := htest _ hT hne
    exact (measureReal_le_of_errorSum μ (datasetLaw (rep ℓ) k) A).trans hA
  have hd1 : ∀ ℓ ∈ L, 1 ≤ d ℓ := by
    intro ℓ hℓ
    obtain ⟨hR, -⟩ := hrep ℓ hℓ
    obtain ⟨-, hT, hne⟩ := Finset.mem_filter.mp hR
    exact hpos _ hT hne
  -- the number of leaf laws whose representative is within `D`
  have hfiber : ∀ D : ℕ, ((L.filter fun ℓ => d ℓ ≤ D).card : ℝ) ≤ ((C * n ^ p : ℕ) : ℝ) ^ D := by
    intro D
    have hsubset : ((L.filter fun ℓ => d ℓ ≤ D : Finset _) : Set (PMF (Fin n → Bool))) ⊆
        {ℓ | ∃ T ∈ regPhylo f g Δ n, leafLaw T = ℓ ∧ dist T₀ T ≤ D} := by
      intro ℓ hℓ
      obtain ⟨hℓL, hdℓ⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨hR, hlaw⟩ := hrep ℓ hℓL
      exact ⟨rep ℓ, (Finset.mem_filter.mp hR).2.1, hlaw, hdℓ⟩
    have h1 := (Set.encard_le_encard hsubset).trans (hcount D)
    rw [Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : (L.filter fun ℓ => d ℓ ≤ D).card ≤ (C * n ^ p) ^ D := by exact_mod_cast h1
    exact_mod_cast h2
  -- the union bound, grouped by distance
  set N := L.sup d
  have hsum : ∑ ℓ ∈ L, C₁ * Real.exp (-C₂ * k * d ℓ) ≤ C₁ * (2 * x) := by
    have hmaps : ∀ ℓ ∈ L, d ℓ ∈ Finset.Icc 1 N := fun ℓ hℓ =>
      Finset.mem_Icc.mpr ⟨hd1 ℓ hℓ, Finset.le_sup hℓ⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hstep : ∀ D ∈ Finset.Icc 1 N,
        ∑ ℓ ∈ L with d ℓ = D, C₁ * Real.exp (-C₂ * k * d ℓ) ≤ C₁ * x ^ D := by
      intro D _
      have heq : ∀ ℓ ∈ L.filter (fun ℓ => d ℓ = D),
          C₁ * Real.exp (-C₂ * k * d ℓ) = C₁ * Real.exp (-C₂ * k) ^ D := by
        intro ℓ hℓ
        rw [(Finset.mem_filter.mp hℓ).2, ← Real.exp_nat_mul]
        ring_nf
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((L.filter fun ℓ => d ℓ = D).card : ℝ) ≤ ((C * n ^ p : ℕ) : ℝ) ^ D := by
        refine le_trans ?_ (hfiber D)
        exact_mod_cast Finset.card_le_card fun ℓ hℓ => by
          simp only [Finset.mem_filter] at hℓ ⊢
          exact ⟨hℓ.1, hℓ.2.le⟩
      calc ((L.filter fun ℓ => d ℓ = D).card : ℝ) * (C₁ * Real.exp (-C₂ * k) ^ D)
          ≤ ((C * n ^ p : ℕ) : ℝ) ^ D * (C₁ * Real.exp (-C₂ * k) ^ D) := by
            gcongr
        _ = C₁ * x ^ D := by
            simp only [x]; push_cast; rw [mul_pow]; ring
    calc ∑ D ∈ Finset.Icc 1 N, ∑ ℓ ∈ L with d ℓ = D, C₁ * Real.exp (-C₂ * k * d ℓ)
        ≤ ∑ D ∈ Finset.Icc 1 N, C₁ * x ^ D := Finset.sum_le_sum hstep
      _ = C₁ * ∑ D ∈ Finset.Icc 1 N, x ^ D := by rw [Finset.mul_sum]
      _ ≤ C₁ * (2 * x) := by gcongr; exact sum_Icc_pow_le hx0 hx N
  have hF : μ.real F ≤ C₁ * (2 * x) := by
    calc μ.real F ≤ μ.real (⋃ ℓ ∈ L, M ℓ) := measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ ℓ ∈ L, μ.real (M ℓ) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ ℓ ∈ L, C₁ * Real.exp (-C₂ * k * d ℓ) := Finset.sum_le_sum hM
      _ ≤ C₁ * (2 * x) := hsum
  have hsucc : successProb ΨML T₀ k = 1 - μ.real F := by
    unfold successProb
    rw [show {data : Fin k → (Fin n → Bool) | ΨML n k data = utreeSplitSet T₀} = Fᶜ by
      ext; simp [F]]
    rw [measureReal_compl (Set.toFinite F).measurableSet, probReal_univ]
  rw [hsucc]
  linarith

/-- **The logarithmic regime from a count and a test.** Let `ΨML` be a maximum-likelihood estimator
over `𝕐_{f,g}[Δ]` with `0 < f`, `0 < Δ` and `0 < δ < 1`, and let `dist n` take pairs of trees on `n`
taxa to `ℕ` such that, for constants `C`, `p`, `0 ≤ C₁`, `0 < C₂`, every `n ≥ 2` and every regular
phylogeny `T₀` on `n` taxa: for every `D` at most `(C n^p)^D` distinct leaf laws come from regular
phylogenies `T` with `dist n T₀ T ≤ D`; `dist n T₀ T ≥ 1` when the split sets of a regular phylogeny
`T` and of `T₀` differ; and for each such `T` and every `k` some event `A` has
`P_{T₀}(A) + P_T(Aᶜ) ≤ C₁ e^{-C₂ k dist n T₀ T}` under `k` i.i.d. sites. Then some `κ` has
`⌈κ log n⌉₊` sites solve the reconstruction problem at every `n ≥ 2`. This is the source's
union-bound argument, here for a general distance.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (proof of Theorem 3)][roch2017phase]. -/
theorem solvesWith_log_of_count_test {f g Δ δ : ℝ} (hf : 0 < f) (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hδ1 : δ < 1) {ΨML : ReconMethod} (hML : IsMaxLikelihood ΨML f g Δ)
    (dist : ∀ n : ℕ, UTree (Fin n) → UTree (Fin n) → ℕ) (C p : ℕ)
    (hcount : ∀ n : ℕ, 2 ≤ n → ∀ T₀ ∈ regPhylo f g Δ n, ∀ D : ℕ,
      {ℓ : PMF (Fin n → Bool) | ∃ T ∈ regPhylo f g Δ n, leafLaw T = ℓ ∧
        dist n T₀ T ≤ D}.encard ≤ ((C * n ^ p) ^ D : ℕ))
    (hpos : ∀ n : ℕ, 2 ≤ n → ∀ T₀ ∈ regPhylo f g Δ n, ∀ T ∈ regPhylo f g Δ n,
      utreeSplitSet T ≠ utreeSplitSet T₀ → 1 ≤ dist n T₀ T)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 < C₂)
    (htest : ∀ n : ℕ, 2 ≤ n → ∀ T₀ ∈ regPhylo f g Δ n, ∀ T ∈ regPhylo f g Δ n,
      utreeSplitSet T ≠ utreeSplitSet T₀ → ∀ k : ℕ,
        ∃ A : Set (Fin k → (Fin n → Bool)),
          (datasetLaw T₀ k).real A + (datasetLaw T k).real Aᶜ ≤
            C₁ * Real.exp (-C₂ * k * dist n T₀ T)) :
    ∃ κ : ℝ, ∀ n : ℕ, 2 ≤ n → SolvesWith ΨML f g Δ δ n ⌈κ * Real.log (n : ℝ)⌉₊ := by
  have hC : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  set ε : ℝ := δ / (2 * ((C : ℝ) + 1) * (C₁ + 1))
  have hε : 0 < ε := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := max 0 (-Real.log ε / Real.log 2)
  have ht0 : 0 ≤ t := le_max_left _ _
  have htε : Real.exp (-(t * Real.log 2)) ≤ ε := by
    have h1 : -Real.log ε / Real.log 2 ≤ t := le_max_right _ _
    have h2 : -Real.log ε ≤ t * Real.log 2 := by
      rwa [div_le_iff₀ hlog2] at h1
    calc Real.exp (-(t * Real.log 2)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε
  refine ⟨(p + t) / C₂, fun n hn T₀ h₀ => ?_⟩
  set k : ℕ := ⌈(p + t) / C₂ * Real.log (n : ℝ)⌉₊
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have hlogn0 : 0 ≤ Real.log n := le_trans hlog2.le hlogn
  have hk : (p + t) / C₂ * Real.log n ≤ k := Nat.le_ceil _
  -- the key estimate `C n^p e^{-C₂ k} ≤ C ε`
  have hx : (C * n ^ p : ℝ) * Real.exp (-C₂ * k) ≤ C * ε := by
    have h1 : Real.exp (-C₂ * k) ≤ Real.exp (-((p + t) * Real.log n)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hk hC₂.le
      rw [show C₂ * ((p + t) / C₂ * Real.log n) = (p + t) * Real.log n by
        field_simp] at this
      linarith
    have h2 : (n : ℝ) ^ p = Real.exp (p * Real.log n) := by
      rw [show (p : ℝ) * Real.log n = Real.log ((n : ℝ) ^ p) by rw [Real.log_pow],
        Real.exp_log (by positivity)]
    have h3 : (n : ℝ) ^ p * Real.exp (-((p + t) * Real.log n)) = Real.exp (-(t * Real.log n)) := by
      rw [h2, ← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-(t * Real.log n)) ≤ Real.exp (-(t * Real.log 2)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc (C * n ^ p : ℝ) * Real.exp (-C₂ * k)
        ≤ C * ((n : ℝ) ^ p * Real.exp (-((p + t) * Real.log n))) := by
          rw [mul_assoc]; gcongr
      _ = C * Real.exp (-(t * Real.log n)) := by rw [h3]
      _ ≤ C * ε := by gcongr; exact h4.trans htε
  have hCε : (C : ℝ) * ε ≤ δ / 2 := by
    have hfrac : (C : ℝ) / ((C + 1) * (C₁ + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have heq : (C : ℝ) * ε = δ / 2 * ((C : ℝ) / ((C + 1) * (C₁ + 1))) := by
      simp only [ε]; field_simp
    rw [heq]
    nlinarith
  have hCε' : 2 * C₁ * (C * ε) ≤ δ := by
    simp only [ε]
    rw [show 2 * C₁ * (C * (δ / (2 * ((C : ℝ) + 1) * (C₁ + 1)))) =
      δ * ((C₁ * C) / ((C + 1) * (C₁ + 1))) by field_simp]
    have : C₁ * C / ((C + 1) * (C₁ + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    nlinarith
  have hsucc := fail_le_of_count_test hf hΔ hML hn (dist n) C p h₀ (hcount n hn T₀ h₀)
    (hpos n hn T₀ h₀) hC₁ (k := k) (C₂ := C₂) (fun T hT hne => htest n hn T₀ h₀ T hT hne k)
    (hx.trans (by linarith))
  have : 2 * C₁ * ((C * n ^ p : ℝ) * Real.exp (-C₂ * k)) ≤ δ :=
    le_trans (by gcongr) hCε'
  change successProb ΨML T₀ k ≥ 1 - δ
  linarith

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
