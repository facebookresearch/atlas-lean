/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.KotaniExtension
public import MathlibExt.Analysis.OperatorTheory.AlmostMathieu.Chambers

/-!
# Uniform upper bounds for transfer matrices

Uniform convergence of Birkhoff sums over irrational rotations, stable under perturbation of the
frequency, and the resulting uniform exponential upper bounds of the transfer matrices by the
Lyapunov exponent slightly above the real axis.
-/

@[expose] public section

open Filter Topology Complex Set MeasureTheory

namespace MathlibExt.Analysis.OperatorTheory.AlmostMathieu

/-- Let `X` and `Y` be topological spaces, let `F : X → Y → ℝ` be jointly continuous, let `K ⊆ Y` be
compact and let `η > 0`. For all `x` in a neighbourhood of `x₀`, `|F x y - F x₀ y| < η` for every
`y ∈ K`. -/
theorem eventually_forall_abs_sub_lt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : X → Y → ℝ} (hF : Continuous fun p : X × Y ↦ F p.1 p.2) {K : Set Y} (hK : IsCompact K)
    (x₀ : X) {η : ℝ} (hη : 0 < η) : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ K, |F x y - F x₀ y| < η := by
  have h1 : ∀ y ∈ K, ∀ᶠ p : X × Y in 𝓝 (x₀, y), |F p.1 p.2 - F x₀ p.2| < η := by
    intro y _
    have hc : Continuous fun p : X × Y ↦ |F p.1 p.2 - F x₀ p.2| := by
      have h2 : Continuous fun p : X × Y ↦ F x₀ p.2 :=
        hF.comp (continuous_const.prodMk continuous_snd)
      exact (hF.sub h2).abs
    have h3 := hc.tendsto (x₀, y)
    simp only [sub_self, abs_zero] at h3
    exact h3.eventually (gt_mem_nhds hη)
  exact hK.eventually_forall_of_forall_eventually h1

/-- For every irrational `α` and every natural number `N` there are an integer `p` and a natural
number `q ≥ N`, `q ≠ 0`, coprime to `p`, with `|α - p / q| < 1 / q ^ 2`. -/
theorem exists_coprime_approx {α : ℝ} (hα : Irrational α) (N : ℕ) :
    ∃ (p : ℤ) (q : ℕ), N ≤ q ∧ q ≠ 0 ∧ IsCoprime p (q : ℤ) ∧ |α - p / q| < 1 / (q : ℝ) ^ 2 := by
  by_contra hcon
  push Not at hcon
  have hinf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hα
  apply hinf
  obtain ⟨M, hM⟩ := exists_nat_ge ((|α| + 1) * N)
  have hfin : (Set.Icc (-(M : ℤ)) M ×ˢ Set.Iio N : Set (ℤ × ℕ)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Iio _)
  refine Set.Finite.of_finite_image (f := fun r : ℚ ↦ (r.num, r.den)) (hfin.subset ?_) ?_
  · rintro _ ⟨r, hr, rfl⟩
    have hden : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
    have hdpos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    have hr' : |α - r.num / r.den| < 1 / (r.den : ℝ) ^ 2 := by
      have h1 : ((r : ℚ) : ℝ) = r.num / r.den := by exact_mod_cast (Rat.num_div_den r).symm
      rw [← h1]
      exact hr
    have hlt : r.den < N := by
      by_contra h
      push Not at h
      exact absurd hr' (not_lt.mpr (hcon r.num r.den h r.den_nz
        (Int.isCoprime_iff_nat_coprime.mpr r.reduced)))
    refine ⟨?_, hlt⟩
    have h2 : |(r.num : ℝ)| ≤ (|α| + 1) * N := by
      have h3 : |(r.num : ℝ) / r.den| ≤ |α| + 1 := by
        have h4 : |(r.num : ℝ) / r.den| ≤ |α| + |α - r.num / r.den| := by
          have := abs_sub_abs_le_abs_sub ((r.num : ℝ) / r.den) α
          rw [abs_sub_comm] at this
          linarith
        have h5 : 1 / (r.den : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact one_le_pow₀ hd1
        linarith
      rw [abs_div, abs_of_pos hdpos, div_le_iff₀ hdpos] at h3
      refine h3.trans ?_
      gcongr
    have h6 : |(r.num : ℝ)| ≤ M := h2.trans hM
    rw [abs_le] at h6
    exact ⟨by exact_mod_cast h6.1, by exact_mod_cast h6.2⟩
  · intro r _ s _ h
    simp only [Prod.mk.injEq] at h
    exact Rat.ext h.1 h.2

/- The orbit of a rational rotation is equally spaced. -/
private theorem sum_orbit_eq {φ : ℝ → ℝ} (hφ : Function.Periodic φ 1) {p : ℤ} {q : ℕ} (hq : q ≠ 0)
    (hcop : IsCoprime p (q : ℤ)) (y : ℝ) :
    ∑ j ∈ Finset.range q, φ (y + j * (p / q)) = ∑ i ∈ Finset.range q, φ (y + i / q) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq
  have hqpos : (0 : ℤ) < q := by omega
  set r : ℕ → ℕ := fun j ↦ (((j : ℤ) * p) % q).toNat with hr
  have hrz : ∀ j, ((r j : ℕ) : ℤ) = ((j : ℤ) * p) % q := fun j ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hqz)
  have hmaps : ∀ j ∈ Finset.range q, r j ∈ Finset.range q := by
    intro j _
    rw [Finset.mem_range]
    have := Int.emod_lt_of_pos ((j : ℤ) * p) hqpos
    have h2 := hrz j
    omega
  have hinj : Set.InjOn r (Finset.range q) := by
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 : ((i : ℤ) * p) % q = ((j : ℤ) * p) % q := by rw [← hrz, ← hrz, hij]
    have h2 : (q : ℤ) ∣ (i : ℤ) * p - (j : ℤ) * p := Int.ModEq.dvd (Int.ModEq.symm h1)
    rw [← sub_mul] at h2
    have h3 : (q : ℤ) ∣ (i : ℤ) - j := hcop.symm.dvd_of_dvd_mul_right h2
    have h4 : |(i : ℤ) - j| < q := by rw [abs_lt]; constructor <;> omega
    have h5 := Int.eq_zero_of_abs_lt_dvd h3 h4
    omega
  have hsurj : Set.SurjOn r (Finset.range q) (Finset.range q) :=
    Finset.surjOn_of_injOn_of_card_le r (fun j hj ↦ hmaps j hj) hinj le_rfl
  refine Finset.sum_nbij r hmaps hinj hsurj fun j _ ↦ ?_
  have h1 : (y + j * (p / q) : ℝ) = y + (r j : ℝ) / q + (((j : ℤ) * p / q : ℤ) : ℝ) := by
    have h2 := Int.emod_add_mul_ediv ((j : ℤ) * p) q
    rw [← hrz] at h2
    have h3 : ((r j : ℕ) : ℝ) + q * (((j : ℤ) * p / q : ℤ) : ℝ) = j * p := by exact_mod_cast h2
    field_simp
    linarith
  rw [h1]
  have h2 := hφ.int_mul ((j : ℤ) * p / q) (y + (r j : ℝ) / q)
  rw [mul_one] at h2
  exact h2

/- Riemann sums over equally spaced points. -/
private theorem sum_equispaced_le {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : Function.Periodic φ 1)
    {q : ℕ} (hq : q ≠ 0) {κ : ℝ} (hκ : ∀ y s : ℝ, |s| ≤ 1 / (q : ℝ) → |φ (y + s) - φ y| ≤ κ)
    (y : ℝ) :
    ∑ i ∈ Finset.range q, φ (y + i / q) ≤ q * (∫ x in (0 : ℝ)..1, φ x) + q * κ := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by positivity
  have h1 : ∫ x in (0 : ℝ)..1, φ x = ∑ i ∈ Finset.range q,
      ∫ x in (y + (i : ℕ) / q)..(y + ((i + 1 : ℕ) : ℝ) / q), φ x := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ ↦ y + (i : ℝ) / q)
      (fun k _ ↦ hφc.intervalIntegrable _ _)]
    have h2 := hφ.intervalIntegral_add_eq 0 y
    rw [zero_add] at h2
    rw [h2]
    congr 1
    · simp
    · field_simp
  have h2 : ∀ i ∈ Finset.range q, φ (y + i / q) ≤
      q * (∫ x in (y + (i : ℕ) / q)..(y + ((i + 1 : ℕ) : ℝ) / q), φ x) + κ := by
    intro i _
    have hle : y + (i : ℝ) / q ≤ y + ((i + 1 : ℕ) : ℝ) / q := by
      gcongr
      exact Nat.le_succ i
    have h3 : ∫ _x in (y + (i : ℕ) / q)..(y + ((i + 1 : ℕ) : ℝ) / q), (φ (y + i / q) - κ) ≤
        ∫ x in (y + (i : ℕ) / q)..(y + ((i + 1 : ℕ) : ℝ) / q), φ x := by
      refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
        (hφc.intervalIntegrable _ _) fun x hx ↦ ?_
      have h4 := hκ (y + i / q) (x - (y + i / q)) (by
        rw [abs_of_nonneg (by linarith [hx.1])]
        have h5 := hx.2
        push_cast at h5
        rw [add_div] at h5
        linarith)
      rw [add_sub_cancel] at h4
      linarith [(abs_le.mp h4).1]
    rw [intervalIntegral.integral_const, smul_eq_mul] at h3
    have h5 : y + ((i + 1 : ℕ) : ℝ) / q - (y + (i : ℕ) / q) = 1 / q := by
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    rw [h5, one_div, inv_mul_le_iff₀ hqpos] at h3
    linarith
  calc ∑ i ∈ Finset.range q, φ (y + i / q)
      ≤ ∑ i ∈ Finset.range q,
        (q * (∫ x in (y + (i : ℕ) / q)..(y + ((i + 1 : ℕ) : ℝ) / q), φ x) + κ) :=
        Finset.sum_le_sum h2
    _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← h1, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]

/-- Let `φ : ℝ → ℝ` be continuous and `1`-periodic with `|φ| ≤ Cφ`, let `q ≠ 0` be a natural number
and `p` an integer coprime to `q`, and let `|φ (y + s) - φ y| ≤ κ` whenever `|s| ≤ 2 / q`. If
`|α' - p / q| ≤ 2 / q ^ 2`, then for every natural number `n` and every `y` the sum of
`φ (y + j α')` over `0 ≤ j < n` is at most `n (∫₀¹ φ + 2 κ) + 2 q Cφ`. -/
theorem birkhoff_sum_le {φ : ℝ → ℝ} (hφc : Continuous φ) (hφ : Function.Periodic φ 1) {p : ℤ}
    {q : ℕ} (hq : q ≠ 0) (hcop : IsCoprime p (q : ℤ)) {κ Cφ : ℝ}
    (hκ : ∀ y s : ℝ, |s| ≤ 2 / (q : ℝ) → |φ (y + s) - φ y| ≤ κ) (hC : ∀ y, |φ y| ≤ Cφ) {α' : ℝ}
    (hα' : |α' - p / q| ≤ 2 / (q : ℝ) ^ 2) (n : ℕ) : ∀ y,
    ∑ j ∈ Finset.range n, φ (y + j * α') ≤
      n * ((∫ x in (0 : ℝ)..1, φ x) + 2 * κ) + 2 * q * Cφ := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by positivity
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ 0 0 (by rw [abs_zero]; positivity))
  have hC0 : 0 ≤ Cφ := (abs_nonneg _).trans (hC 0)
  set M : ℝ := ∫ x in (0 : ℝ)..1, φ x with hM
  have hMle : -Cφ ≤ M := by
    have h1 : ∫ _x in (0 : ℝ)..1, (-Cφ) ≤ M :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hφc.intervalIntegrable _ _) fun x _ ↦ (abs_le.mp (hC x)).1
    simpa using h1
  -- one block
  have hblock : ∀ y, ∑ j ∈ Finset.range q, φ (y + j * α') ≤ q * (M + 2 * κ) := by
    intro y
    have h1 : ∀ j ∈ Finset.range q, φ (y + j * α') ≤ φ (y + j * (p / q)) + κ := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj' : (j : ℝ) ≤ q := by exact_mod_cast hj.le
      have h2 := hκ (y + j * (p / q)) (j * (α' - p / q)) (by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j)]
        calc (j : ℝ) * |α' - p / q| ≤ q * (2 / (q : ℝ) ^ 2) := by gcongr
          _ = 2 / q := by field_simp)
      rw [show y + j * (p / q) + j * (α' - p / q) = y + j * α' by ring] at h2
      linarith [(abs_le.mp h2).2]
    have h2 := sum_equispaced_le hφc hφ hq (κ := κ) (fun y s hs ↦ hκ y s (hs.trans (by
      gcongr; norm_num))) y
    calc ∑ j ∈ Finset.range q, φ (y + j * α')
        ≤ ∑ j ∈ Finset.range q, (φ (y + j * (p / q)) + κ) := Finset.sum_le_sum h1
      _ = ∑ i ∈ Finset.range q, φ (y + i / q) + q * κ := by
          rw [Finset.sum_add_distrib, sum_orbit_eq hφ hq hcop, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
      _ ≤ q * (M + 2 * κ) := by linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y
    rcases lt_or_ge n q with hn | hn
    · have hn' : (n : ℝ) ≤ q := by exact_mod_cast hn.le
      have h1 : ∑ j ∈ Finset.range n, φ (y + j * α') ≤ n * Cφ := by
        calc ∑ j ∈ Finset.range n, φ (y + j * α') ≤ ∑ _j ∈ Finset.range n, Cφ :=
              Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hC _)
          _ = n * Cφ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h2 : (n : ℝ) * (-Cφ) ≤ n * (M + 2 * κ) := by gcongr; linarith
      have h3 : (n : ℝ) * Cφ ≤ q * Cφ := by gcongr
      linarith
    · obtain ⟨m, rfl⟩ : ∃ m, n = q + m := ⟨n - q, by omega⟩
      rw [Finset.sum_range_add]
      have h1 := hblock y
      have h2 := ih m (by omega) (y + q * α')
      have h3 : ∑ j ∈ Finset.range m, φ (y + ((q + j : ℕ) : ℝ) * α') =
          ∑ j ∈ Finset.range m, φ (y + q * α' + j * α') := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        push_cast
        ring
      rw [h3]
      push_cast
      linarith

section

variable {v : ℝ → ℝ} {B : ℝ}

/-- The logarithm `log ‖weylM v α x (E + i ε)‖` of the modulus of the Weyl function. -/
noncomputable def logM (v : ℝ → ℝ) (ε α x E : ℝ) : ℝ := Real.log ‖weylM v α x (E + ε * I)‖

private theorem continuous_logM (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    Continuous fun p : ℝ × (ℝ × ℝ) ↦ logM v ε p.1 p.2.1 p.2.2 := by
  have him : ∀ p : ℝ × (ℝ × ℝ), 0 < ((p.2.2 : ℂ) + ε * I).im := fun p ↦ by simpa using hε
  have h1 : Continuous fun p : ℝ × (ℝ × ℝ) ↦ weylM v p.1 p.2.1 (p.2.2 + ε * I) :=
    (continuousOn_weylM hv hB).comp_continuous
      (f := fun p : ℝ × (ℝ × ℝ) ↦ ((p.1, p.2.1, (p.2.2 : ℂ) + ε * I) : ℝ × ℝ × ℂ)) (by fun_prop) him
  exact h1.norm.log fun p ↦ (norm_pos_iff.mpr (weylM_ne_zero hB p.1 p.2.1 (him p))).ne'

private theorem logM_add_one (hp : Function.Periodic v 1) (ε α x E : ℝ) :
    logM v ε α (x + 1) E = logM v ε α x E := by
  rw [logM, logM, weylM_add_one hp]

private theorem lyap_eq_integral_logM (v : ℝ → ℝ) (ε α E : ℝ) :
    lyap v α (E + ε * I) = -∫ x in (0 : ℝ)..1, logM v ε α x E := rfl

/-- Let `P` be a property of real numbers such that `P (x + 1)` and `P x` are equivalent for every
`x`. If `P` holds on `[0, 1]`, then it holds for every real number. -/
theorem forall_of_periodic {P : ℝ → Prop} (hP : ∀ x, P (x + 1) = P x)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, P x) (x : ℝ) : P x := by
  obtain ⟨y, hy, hxy⟩ := (show Function.Periodic P 1 from hP).exists_mem_Ico₀ one_pos x
  rw [hxy]
  exact h y ⟨hy.1, hy.2.le⟩

private theorem eventually_logM_close (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) {ε : ℝ} (hε : 0 < ε) (a b α : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ α' in 𝓝 α, ∀ x, ∀ E ∈ Icc a b, |logM v ε α' x E - logM v ε α x E| ≤ κ := by
  have h1 := eventually_forall_abs_sub_lt (F := fun α' (y : ℝ × ℝ) ↦ logM v ε α' y.1 y.2)
    (continuous_logM hv hB hε) (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a b)) α hκ
  filter_upwards [h1] with α' h2
  refine forall_of_periodic (fun x ↦ by simp only [logM_add_one hp]) fun x hx E hE ↦ ?_
  exact (h2 (x, E) ⟨hx, hE⟩).le

private theorem exists_logM_modulus (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) {ε : ℝ} (hε : 0 < ε) (a b α : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ x, ∀ s : ℝ, |s| ≤ δ → ∀ E ∈ Icc a b,
      |logM v ε α (x + s) E - logM v ε α x E| ≤ κ := by
  have hc : Continuous fun p : ℝ × (ℝ × ℝ) ↦ logM v ε α (p.2.1 + p.1) p.2.2 :=
    Continuous.comp (g := fun p : ℝ × (ℝ × ℝ) ↦ logM v ε p.1 p.2.1 p.2.2)
      (f := fun p : ℝ × (ℝ × ℝ) ↦ ((α, p.2.1 + p.1, p.2.2) : ℝ × (ℝ × ℝ)))
      (continuous_logM hv hB hε) (by fun_prop)
  have h1 := eventually_forall_abs_sub_lt (F := fun s (y : ℝ × ℝ) ↦ logM v ε α (y.1 + s) y.2)
    hc (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a b)) 0 hκ
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨δ / 2, by positivity, ?_⟩
  refine forall_of_periodic (fun x ↦ ?_) fun x hx s hs E hE ↦ ?_
  · have : ∀ s E, logM v ε α (x + 1 + s) E = logM v ε α (x + s) E := by
      intro s E
      rw [show x + 1 + s = x + s + 1 by ring, logM_add_one hp]
    simp only [this, logM_add_one hp]
  · have h3 := h2 (y := s) (by rw [Real.dist_eq, sub_zero]; linarith) (x, E) ⟨hx, hE⟩
    simpa using h3.le

private theorem exists_logM_bound (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) {ε : ℝ} (hε : 0 < ε) (a b α : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ∀ E ∈ Icc a b, |logM v ε α x E| ≤ C := by
  have hc : Continuous fun y : ℝ × ℝ ↦ logM v ε α y.1 y.2 :=
    Continuous.comp (g := fun p : ℝ × (ℝ × ℝ) ↦ logM v ε p.1 p.2.1 p.2.2)
      (f := fun y : ℝ × ℝ ↦ ((α, y.1, y.2) : ℝ × (ℝ × ℝ))) (continuous_logM hv hB hε) (by fun_prop)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc a b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  refine forall_of_periodic (fun x ↦ by simp only [logM_add_one hp]) fun x hx E hE ↦ ?_
  exact (hC (x, E) ⟨hx, hE⟩).trans (le_max_left _ _)

private theorem continuous_logM_phase (hv : Continuous v) (hB : ∀ x, |v x| ≤ B) {ε : ℝ} (hε : 0 < ε)
    (α E : ℝ) : Continuous fun x ↦ logM v ε α x E :=
  Continuous.comp (g := fun p : ℝ × (ℝ × ℝ) ↦ logM v ε p.1 p.2.1 p.2.2)
    (f := fun x : ℝ ↦ ((α, x, E) : ℝ × (ℝ × ℝ))) (continuous_logM hv hB hε) (by fun_prop)

/-- Let `v` be continuous, bounded and `1`-periodic, let `ε, κ > 0` and let `a, b, α` be real. For
all frequencies `α'` in a neighbourhood of `α` and all `E ∈ [a, b]`, the Lyapunov exponents at
`E + i ε` for the frequencies `α'` and `α` differ by at most `κ`. -/
theorem eventually_lyap_close (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) {ε : ℝ} (hε : 0 < ε) (a b α : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ α' in 𝓝 α, ∀ E ∈ Icc a b, |lyap v α' (E + ε * I) - lyap v α (E + ε * I)| ≤ κ := by
  filter_upwards [eventually_logM_close hv hB hp hε a b α hκ] with α' h1 E hE
  have i1 := (continuous_logM_phase hv hB hε α' E).intervalIntegrable (μ := volume) 0 1
  have i2 := (continuous_logM_phase hv hB hε α E).intervalIntegrable (μ := volume) 0 1
  rw [lyap_eq_integral_logM, lyap_eq_integral_logM, neg_sub_neg,
    ← intervalIntegral.integral_sub i2 i1, ← Real.norm_eq_abs]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun x ↦ logM v ε α x E - logM v ε α' x E) (C := κ) fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact h1 x E hE
  simpa using h2

/- Uniform upper bound for the Birkhoff sums of the logarithm of the left Weyl function. -/
private theorem eventually_sum_logM_le (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) (he : ∀ x, v (-x) = v x) {α : ℝ} (hα : Irrational α) {ε : ℝ}
    (hε : 0 < ε) (a b : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ α' in 𝓝 α, ∀ E ∈ Icc a b, ∀ x, ∀ n : ℕ,
      ∑ j ∈ Finset.range n, -logM v ε (-α') (x + (j + 1) * α') E ≤
        n * (lyap v α (E + ε * I) + κ) + C := by
  obtain ⟨δ, hδ, hmod⟩ := exists_logM_modulus hv hB hp hε a b (-α) (show 0 < κ / 4 by positivity)
  obtain ⟨C, hC0, hC⟩ := exists_logM_bound hv hB hp hε a b (-α)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / δ)
  obtain ⟨p, q, hq, hq0, hcop, hpq⟩ := exists_coprime_approx hα N
  have hqpos : (0 : ℝ) < q := by positivity
  have hqδ : 2 / (q : ℝ) ≤ δ := by
    rw [div_le_iff₀ hqpos]
    have h1 : (N : ℝ) ≤ q := by exact_mod_cast hq
    rw [div_le_iff₀ hδ] at hN
    calc (2 : ℝ) ≤ N * δ := hN
      _ ≤ q * δ := by gcongr
      _ = δ * q := mul_comm _ _
  refine ⟨2 * q * C, by positivity, ?_⟩
  have h1 : ∀ᶠ α' in 𝓝 α, |α' - α| < 1 / (q : ℝ) ^ 2 := by
    have := Metric.ball_mem_nhds α (show 0 < 1 / (q : ℝ) ^ 2 by positivity)
    filter_upwards [this] with α' h2
    rwa [Metric.mem_ball, Real.dist_eq] at h2
  have h2 : ∀ᶠ α' in 𝓝 α, ∀ x, ∀ E ∈ Icc a b, |logM v ε (-α') x E - logM v ε (-α) x E| ≤ κ / 2 :=
    (continuous_neg.tendsto α).eventually
      (eventually_logM_close hv hB hp hε a b (-α) (show 0 < κ / 2 by positivity))
  filter_upwards [h1, h2] with α' h3 h4 E hE x n
  have h5 : |α' - p / q| ≤ 2 / (q : ℝ) ^ 2 := by
    calc |α' - p / q| ≤ |α' - α| + |α - p / q| := abs_sub_le _ _ _
      _ ≤ 1 / (q : ℝ) ^ 2 + 1 / (q : ℝ) ^ 2 := add_le_add h3.le hpq.le
      _ = 2 / (q : ℝ) ^ 2 := by ring
  have hφc := (continuous_logM_phase hv hB hε (-α) E).neg
  have h6 := birkhoff_sum_le (φ := fun x ↦ -logM v ε (-α) x E) hφc
    (fun x ↦ by simp only [logM_add_one hp]) hq0 hcop (κ := κ / 4) (Cφ := C)
    (fun y s hs ↦ by
      have := hmod y s (hs.trans hqδ) E hE
      rwa [neg_sub_neg, abs_sub_comm])
    (fun y ↦ by rw [abs_neg]; exact hC y E hE) h5 n (x + α')
  have h7 : ∫ x in (0 : ℝ)..1, -logM v ε (-α) x E = lyap v α (E + ε * I) := by
    rw [intervalIntegral.integral_neg, ← lyap_eq_integral_logM, lyap_neg hp he]
  rw [h7] at h6
  have h8 : ∑ j ∈ Finset.range n, -logM v ε (-α') (x + (j + 1) * α') E ≤
      ∑ j ∈ Finset.range n, (-logM v ε (-α) (x + α' + j * α') E + κ / 2) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have h9 := (abs_le.mp (h4 (x + (j + 1) * α') E hE)).1
    rw [show x + α' + j * α' = x + (j + 1) * α' by ring]
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h8
  linarith

/-- Let `v` be continuous, bounded, `1`-periodic and even, let `α` be irrational, let `0 < ε ≤ 1`,
let `a, b` be real and let `κ > 0`. There is a constant `C > 0` such that for all frequencies `α'`
in a neighbourhood of `α`, all `E ∈ [a, b]`, all phases `x` and all natural numbers `n`,
`‖dirDet v α' x E n‖ ≤ C exp (n (L (E + i ε) + κ))`, where `L` is the Lyapunov exponent for the
frequency `α`. -/
theorem eventually_norm_dirDet_le (hv : Continuous v) (hB : ∀ x, |v x| ≤ B)
    (hp : Function.Periodic v 1) (he : ∀ x, v (-x) = v x) {α : ℝ} (hα : Irrational α) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (a b : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C, 0 < C ∧ ∀ᶠ α' in 𝓝 α, ∀ E ∈ Icc a b, ∀ x, ∀ n : ℕ,
      ‖dirDet v α' x E n‖ ≤ C * Real.exp (n * (lyap v α (E + ε * I) + κ)) := by
  obtain ⟨C₀, hC₀, h1⟩ := eventually_sum_logM_le hv hB hp he hα hε a b hκ
  set R : ℝ := max |a| |b| + 1 with hR
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hR0 : 0 ≤ R := by positivity
  have hcpos : 0 < imLower ε (R + B) := imLower_pos hε (by positivity)
  set P : ℝ := 1 / (ε * imLower ε (R + B)) + 1 with hP
  have hP0 : 0 < P := by positivity
  -- a bound for the Lyapunov exponent
  set Λ : ℝ := -Real.log (imLower ε (R + B)) + κ with hΛ
  have hzn : ∀ E ∈ Icc a b, ‖(E : ℂ) + ε * I‖ ≤ R := by
    intro E hE
    calc ‖(E : ℂ) + ε * I‖ ≤ ‖(E : ℂ)‖ + ‖(ε : ℂ) * I‖ := norm_add_le _ _
      _ = |E| + ε := by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hε]
      _ ≤ R := by
        rw [hR]
        gcongr
        exact abs_le_max_abs_abs hE.1 hE.2
  refine ⟨1 / ε * (Real.exp (C₀ + max Λ 0) + P), by positivity, ?_⟩
  filter_upwards [h1] with α' h2 E hE x n
  have him : 0 < ((E : ℂ) + ε * I).im := by simpa using hε
  have him' : ((E : ℂ) + ε * I).im = ε := by simp
  set z : ℂ := (E : ℂ) + ε * I with hz
  set L : ℝ := lyap v α z + κ with hL
  have hL0 : 0 ≤ L := add_nonneg (lyap_nonneg hv hp hB α him) hκ.le
  have hLΛ : L ≤ max Λ 0 := by
    refine le_trans ?_ (le_max_left _ _)
    rw [hL, hΛ]
    gcongr
    exact lyap_le hv hB α hε hε1 (by rw [him']) (hzn E hE)
  have hw : ∀ y, 0 < (weylM v (-α') y z).im := fun y ↦ weylM_im_pos hB (-α') y him
  have hφ : ‖∏ j ∈ Finset.range (n + 1), -(weylM v (-α') (x + (j + 1) * α') z)⁻¹‖ ≤
      Real.exp (C₀ + max Λ 0) * Real.exp (n * L) := by
    have h3 := h2 E hE x (n + 1)
    have h4 : ‖∏ j ∈ Finset.range (n + 1), -(weylM v (-α') (x + (j + 1) * α') z)⁻¹‖ =
        Real.exp (∑ j ∈ Finset.range (n + 1), -logM v ε (-α') (x + (j + 1) * α') E) := by
      rw [norm_prod, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [norm_neg, norm_inv, logM, Real.exp_neg, Real.exp_log]
      exact norm_pos_iff.mpr (weylM_ne_zero hB _ _ him)
    rw [h4, ← Real.exp_add]
    refine Real.exp_le_exp.mpr (h3.trans ?_)
    push_cast
    linarith
  have hψ : ‖∏ j ∈ Finset.range (n + 1), -weylM v α' (x + j * α') z‖ ≤ P := by
    have h3 := prod_norm_sq_le (w := fun j ↦ z - v (x + ((j : ℝ) + 1) * α'))
      (m := fun j ↦ weylM v α' (x + j * α') z) hε hcpos (n + 1) (fun j _ ↦ ?_)
      (fun j _ ↦ by simp [hz]) (fun j _ ↦ ?_) (fun j _ ↦ ?_)
    · have h4 : ‖∏ j ∈ Finset.range (n + 1), -weylM v α' (x + j * α') z‖ ^ 2 ≤
          1 / (ε * imLower ε (R + B)) := by
        rw [norm_prod, ← Finset.prod_pow]
        simp only [norm_neg]
        refine h3.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ?_))
        rw [div_le_one (by positivity)]
        nlinarith
      nlinarith [norm_nonneg (∏ j ∈ Finset.range (n + 1), -weylM v α' (x + j * α') z),
        sq_nonneg (‖∏ j ∈ Finset.range (n + 1), -weylM v α' (x + j * α') z‖ - 1)]
    · have h := weylM_mul_eq hB α' (x + j * α') him
      have e : x + j * α' + α' = x + ((j : ℝ) + 1) * α' := by ring
      rw [e] at h
      push_cast
      exact h
    · exact imLower_le_im_weylM hB α' _ hε hε1 (by rw [him']) (hzn E hE)
    · have h := norm_weylM_le hB α' (x + j * α') him
      rwa [him'] at h
  have hβ : ε ≤ ‖weylM v α' x z - weylStar v α' x z‖ := by
    have h3 : ε ≤ (weylM v α' x z - weylStar v α' x z).im := by
      have h4 := weylM_im_pos hB α' x him
      have h5 := hw x
      simp only [weylStar, Complex.sub_im, Complex.ofReal_im, him']
      linarith
    exact h3.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hkey := mul_dirDet_eq hB α' x him n
  have h5 : ε * ‖dirDet v α' x z n‖ ≤ Real.exp (C₀ + max Λ 0) * Real.exp (n * L) + P := by
    calc ε * ‖dirDet v α' x z n‖ ≤ ‖weylM v α' x z - weylStar v α' x z‖ * ‖dirDet v α' x z n‖ := by
          gcongr
      _ = ‖(∏ j ∈ Finset.range (n + 1), -(weylM v (-α') (x + (j + 1) * α') z)⁻¹) -
            ∏ j ∈ Finset.range (n + 1), -weylM v α' (x + j * α') z‖ := by rw [← hkey, norm_mul]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hφ hψ)
  have h6 : 1 ≤ Real.exp (n * L) := Real.one_le_exp (by positivity)
  calc ‖dirDet v α' x E n‖ ≤ ‖dirDet v α' x z n‖ := norm_dirDet_le v α' x n E ε
    _ = 1 / ε * (ε * ‖dirDet v α' x z n‖) := by field_simp
    _ ≤ 1 / ε * (Real.exp (C₀ + max Λ 0) * Real.exp (n * L) + P * Real.exp (n * L)) := by
        gcongr
        exact h5.trans (by gcongr; exact le_mul_of_one_le_right hP0.le h6)
    _ = _ := by ring

end

end MathlibExt.Analysis.OperatorTheory.AlmostMathieu
