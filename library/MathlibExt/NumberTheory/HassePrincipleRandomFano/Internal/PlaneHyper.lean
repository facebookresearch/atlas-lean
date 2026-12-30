/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.PlaneReduce
public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.Count

/-!
# Integer points of a ball on an affine hyperplane
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes

open RealInnerProductSpace

variable {n : ℕ}

/-- `iv` as an additive map. -/
private noncomputable def ivHom : (Fin (n + 1) → ℤ) →+ EuclideanSpace ℝ (Fin (n + 1)) where
  toFun := iv
  map_zero' := iv_zero
  map_add' := iv_add

variable (n) in
/-- The integral points of Euclidean space. -/
private noncomputable def ZI : AddSubgroup (EuclideanSpace ℝ (Fin (n + 1))) :=
  (ivHom (n := n)).range

private lemma mem_ZI {a : EuclideanSpace ℝ (Fin (n + 1))} : a ∈ ZI n ↔ ∃ w, iv w = a := Iff.rfl

private lemma iv_mem_ZI (w : Fin (n + 1) → ℤ) : iv w ∈ ZI n := ⟨w, rfl⟩

private lemma ZI_finite (R : ℝ) : {a | a ∈ ZI n ∧ ‖a‖ ≤ R}.Finite := by
  refine ((ballPts (n := n) R).finite_toSet.image iv).subset ?_
  rintro a ⟨⟨w, rfl⟩, ha⟩
  exact ⟨w, mem_ballPts.mpr ha, rfl⟩

/-- For `R ≥ 1`, the closed ball of radius `R` contains at most `(5R)^(n+1)` integer points. -/
lemma card_ballPts_le {R : ℝ} (hR : 1 ≤ R) :
    ((ballPts (n := n) R).card : ℝ) ≤ (5 * R) ^ (n + 1) := by
  classical
  have hc := Finset.card_le_card (Finset.filter_subset (fun y => ‖iv y‖ ≤ R)
    (Fintype.piFinset fun _ : Fin (n + 1) => Finset.Icc (-⌈R⌉) ⌈R⌉))
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc] at hc
  have hz : 0 ≤ ⌈R⌉ := Int.ceil_nonneg (by linarith)
  have e : (((⌈R⌉ + 1 - -⌈R⌉).toNat : ℕ) : ℝ) = 2 * ⌈R⌉ + 1 := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have hb : (2 * (⌈R⌉ : ℝ) + 1) ≤ 5 * R := by linarith [Int.ceil_lt_add_one R]
  calc ((ballPts (n := n) R).card : ℝ) ≤ (((⌈R⌉ + 1 - -⌈R⌉).toNat ^ (n + 1) : ℕ) : ℝ) := by
        exact_mod_cast hc
    _ = (2 * (⌈R⌉ : ℝ) + 1) ^ (n + 1) := by push_cast; rw [e]
    _ ≤ (5 * R) ^ (n + 1) := by
        have : (0 : ℝ) ≤ ⌈R⌉ := by exact_mod_cast hz
        exact pow_le_pow_left₀ (by linarith) hb _

/-- The inner product with `iv u` as a linear form. -/
private noncomputable def dotL (u : Fin (n + 1) → ℤ) : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ where
  toFun v := ⟪v, iv u⟫
  map_add' a b := inner_add_left _ _ _
  map_smul' r a := by simp [inner_smul_left]

/-- A parametrization of the hyperplane orthogonal to a nonzero integer vector. -/
private lemma hyper_param {u : Fin (n + 1) → ℤ} (hu0 : u ≠ 0) :
    ∃ Φ : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)), Function.Injective Φ ∧
      LinearMap.range Φ = LinearMap.ker (dotL u) ∧
      (∀ m : Fin n → ℤ, Φ (fun i => (m i : ℝ)) ∈ ZI n) ∧
      (∀ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i < 1) → ‖Φ s‖ ≤ n * ‖iv u‖) := by
  classical
  obtain ⟨t, htli, htr⟩ := trivial_relations hu0
  refine ⟨Fintype.linearCombination ℝ (fun j => iv (t j)),
    htli.fintypeLinearCombination_injective, ?_, ?_, ?_⟩
  · rw [Fintype.range_linearCombination]
    have hle : Submodule.span ℝ (Set.range fun j => iv (t j)) ≤ LinearMap.ker (dotL u) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, dotL, LinearMap.coe_mk, AddHom.coe_mk]
      exact (htr j).1
    have hU0 : iv u ≠ 0 := fun h => hu0 (iv_eq_zero.mp h)
    have hsurj : Function.Surjective (dotL u) := by
      intro r
      have hpos : 0 < ⟪iv u, iv u⟫ := real_inner_self_pos.mpr hU0
      refine ⟨(r / ⟪iv u, iv u⟫) • iv u, ?_⟩
      simp only [dotL, LinearMap.coe_mk, AddHom.coe_mk, inner_smul_left, RCLike.conj_to_real]
      field_simp
    have hker : Module.finrank ℝ (LinearMap.ker (dotL u)) = n := by
      have := LinearMap.finrank_range_add_finrank_ker (dotL u)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        finrank_euclideanSpace_fin] at this
      omega
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card htli, Fintype.card_fin, hker]
  · intro m
    rw [Fintype.linearCombination_apply]
    refine AddSubgroup.sum_mem _ fun j _ => ?_
    rw [show ((m j : ℤ) : ℝ) • iv (t j) = iv (m j • t j) by rw [iv_smul]]
    exact iv_mem_ZI _
  · intro s hs
    rw [Fintype.linearCombination_apply]
    calc ‖∑ j, s j • iv (t j)‖ ≤ ∑ j, ‖s j • iv (t j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, ‖iv u‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs j).1]
          calc s j * ‖iv (t j)‖ ≤ 1 * ‖iv (t j)‖ := by gcongr; exact (hs j).2.le
            _ ≤ ‖iv u‖ := by rw [one_mul]; exact (htr j).2
      _ = n * ‖iv u‖ := by simp

private lemma sum_smul_mul {u u' : Fin (n + 1) → ℤ} (hb : ∑ i, u' i * u i = 1) (t : ℤ) :
    ∑ i, (t • u') i * u i = t := by
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hb, mul_one]

open Classical in
/-- If `u' · u = 1` and `range Φ = ker (dotL u)`, the integer points in the ball satisfying
`w · u = t` correspond to the integral points in the ball in `iv (t • u') + range Φ`. -/
private lemma hyper_set_eq {u u' : Fin (n + 1) → ℤ} (hb : ∑ i, u' i * u i = 1)
    (Φ : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    (hΦ : LinearMap.range Φ = LinearMap.ker (dotL u)) (A : ℝ) (t : ℤ) :
    {a | a ∈ ZI n ∧ a - iv (t • u') ∈ LinearMap.range Φ ∧ ‖a‖ ≤ A} =
      iv '' ↑((ballPts (n := n) A).filter fun w => ∑ i, w i * u i = t) := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, mem_ballPts, hΦ,
    LinearMap.mem_ker, dotL, LinearMap.coe_mk, AddHom.coe_mk]
  constructor
  · rintro ⟨⟨w, rfl⟩, hk, hA⟩
    refine ⟨w, ⟨hA, ?_⟩, rfl⟩
    change ⟪iv w - iv (t • u'), iv u⟫ = 0 at hk
    rw [inner_sub_left, inner_iv_int, inner_iv_int, sub_eq_zero, sum_smul_mul hb] at hk
    exact_mod_cast hk
  · rintro ⟨w, ⟨hA, hw⟩, rfl⟩
    refine ⟨iv_mem_ZI w, ?_, hA⟩
    rw [inner_sub_left, inner_iv_int, inner_iv_int, sum_smul_mul hb, hw, sub_self]

open Classical in
/-- For primitive `u`, integer `t`, `A ≥ 1` and `A ≥ 4 n |u|`, an upper bound on the number of
integer points satisfying `w · u = t` in the closed ball of radius `A`. -/
theorem card_hyper_le {u : Fin (n + 1) → ℤ} (hu : Prim u) {A : ℝ} (hA : 1 ≤ A)
    (hAu : 4 * (n * ‖iv u‖) ≤ A) (t : ℤ) :
    (((ballPts (n := n) A).filter fun w => ∑ i, w i * u i = t).card : ℝ) ≤
      2 * 5 ^ (n + 1) * 9 ^ n * A ^ n / ‖iv u‖ := by
  classical
  have hu0 := prim_ne hu
  have hU0 : iv u ≠ 0 := fun h => hu0 (iv_eq_zero.mp h)
  have hUn : 0 < ‖iv u‖ := norm_pos_iff.mpr hU0
  have hUU : 0 < ⟪iv u, iv u⟫ := real_inner_self_pos.mpr hU0
  have hUU' : ⟪iv u, iv u⟫ = ‖iv u‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hA0 : 0 < A := by linarith
  obtain ⟨u', hb⟩ := prim_bezout hu
  obtain ⟨Φ, hinj, hrange, hint, hρ⟩ := hyper_param hu0
  set ρ : ℝ := n * ‖iv u‖
  have hρ0 : 0 ≤ ρ := by positivity
  have hFfin : {s : Fin n → ℝ | Φ s ∈ ZI n ∧ ∀ i, 0 ≤ s i ∧ s i < 1}.Finite := by
    refine Set.Finite.of_finite_image ?_ hinj.injOn
    refine (ZI_finite (n := n) ρ).subset ?_
    rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
    exact ⟨hs, hρ s hs'⟩
  set F := hFfin.toFinset
  have hF : ∀ s, s ∈ F ↔ Φ s ∈ ZI n ∧ ∀ i, 0 ≤ s i ∧ s i < 1 := fun s => by simp [F]
  have hfin := ZI_finite (n := n)
  have hF0 : (0 : Fin n → ℝ) ∈ F := (hF 0).mpr ⟨by rw [map_zero]; exact (ZI n).zero_mem,
    fun i => by simp⟩
  have hω : MeasureTheory.volume {s : Fin n → ℝ | ‖Φ s‖ ≤ 1} ≠ ⊤ := by
    intro htop
    have h0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) - 0 ∈ LinearMap.range Φ := by
      rw [sub_zero]; exact Submodule.zero_mem _
    have h := FanoCount.le_fibre (ZI n) Φ hinj hint F hF hfin hρ (ZI n).zero_mem h0 (ρ + 1)
      (by rw [norm_zero, sub_zero]; linarith)
    rw [show ρ + 1 - ρ - ‖(0 : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 by simp] at h
    simp only [one_pow, ENNReal.ofReal_one, one_mul] at h
    have hcard : F.card ≠ 0 := Finset.card_ne_zero.mpr ⟨0, hF0⟩
    rw [htop, ENNReal.mul_top (by exact_mod_cast hcard)] at h
    exact ENNReal.natCast_ne_top _ (top_le_iff.mp h)
  set κ := (F.card : ℝ) * (MeasureTheory.volume {s : Fin n → ℝ | ‖Φ s‖ ≤ 1}).toReal
  have hκ : 0 ≤ κ := by positivity
  -- the fibre over `t'`, with its nearest point
  have hfib : ∀ t' : ℤ,
      (((ballPts (n := n) A).filter fun w => ∑ i, w i * u i = t').card : ℝ) ≤
        κ * (A + ρ + |(t' : ℝ)| / ‖iv u‖) ^ n ∧
      (0 < A - ρ - |(t' : ℝ)| / ‖iv u‖ → κ * (A - ρ - |(t' : ℝ)| / ‖iv u‖) ^ n ≤
        (((ballPts (n := n) A).filter fun w => ∑ i, w i * u i = t').card : ℝ)) := by
    intro t'
    set g := iv (t' • u')
    set v := ((t' : ℝ) / ⟪iv u, iv u⟫) • iv u
    have hv : v - g ∈ LinearMap.range Φ := by
      rw [hrange, LinearMap.mem_ker]
      simp only [dotL, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, v, g, inner_smul_left,
        RCLike.conj_to_real, inner_iv_int (t' • u') u, sum_smul_mul hb]
      field_simp; ring
    have hvn : ‖v‖ = |(t' : ℝ)| / ‖iv u‖ := by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_div, hUU']
      rw [abs_of_pos (by positivity : (0 : ℝ) < ‖iv u‖ ^ 2)]
      field_simp
    have hset := hyper_set_eq hb Φ hrange A t'
    have hcardeq : (((ballPts (n := n) A).filter fun w => ∑ i, w i * u i = t').card : ℝ) =
        ({a | a ∈ ZI n ∧ a - g ∈ LinearMap.range Φ ∧ ‖a‖ ≤ A}.ncard : ℝ) := by
      rw [hset, Set.ncard_image_of_injective _ iv_injective, Set.ncard_coe_finset]
    rw [hcardeq, ← hvn]
    constructor
    · have h := FanoCount.fibre_le (ZI n) Φ hinj hint F hF hfin hρ (iv_mem_ZI _) hv A
        (by positivity)
      have hne : (F.card : ENNReal) * (ENNReal.ofReal ((A + ρ + ‖v‖) ^ n) *
          MeasureTheory.volume {s : Fin n → ℝ | ‖Φ s‖ ≤ 1}) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hω)
      have := ENNReal.toReal_mono hne h
      rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at this
      simp only [κ]; linarith
    · intro hA'
      have h := FanoCount.le_fibre (ZI n) Φ hinj hint F hF hfin hρ (iv_mem_ZI _) hv A hA'
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
      rw [ENNReal.toReal_natCast, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at this
      simp only [κ]; linarith
  -- the bound on `κ`
  set m := ⌊A * ‖iv u‖ / 2⌋₊
  have hκb : κ * (A / 4) ^ n * (A * ‖iv u‖ / 2) ≤ (5 * A) ^ (n + 1) := by
    have hL : ∀ t' ∈ Finset.Icc (-(m : ℤ)) m, κ * (A / 4) ^ n ≤
        (((ballPts (n := n) A).filter fun w => ∑ i, w i * u i = t').card : ℝ) := by
      intro t' ht'
      have ht'' : |(t' : ℝ)| ≤ m := by
        rw [Finset.mem_Icc] at ht'; rw [abs_le]; constructor <;> exact_mod_cast (by omega)
      have hm : (m : ℝ) ≤ A * ‖iv u‖ / 2 := Nat.floor_le (by positivity)
      have hle : |(t' : ℝ)| / ‖iv u‖ ≤ A / 2 := by
        rw [div_le_iff₀ hUn]; nlinarith
      have h1 := (hfib t').2 (by linarith)
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n) hκ
    have hsum : ∑ t' ∈ Finset.Icc (-(m : ℤ)) m,
        (((ballPts (n := n) A).filter fun w => ∑ i, w i * u i = t').card : ℝ) ≤
          (ballPts (n := n) A).card := by
      have : ∑ t' ∈ Finset.Icc (-(m : ℤ)) m,
          (((ballPts (n := n) A).filter fun w => ∑ i, w i * u i = t').card : ℝ) =
          (((Finset.Icc (-(m : ℤ)) m).biUnion fun t' =>
            (ballPts (n := n) A).filter fun w => ∑ i, w i * u i = t').card : ℝ) := by
        rw [Finset.card_biUnion]
        · push_cast; rfl
        · intro i _ j _ hij
          refine Finset.disjoint_left.mpr fun w hw hw' => hij ?_
          exact (Finset.mem_filter.mp hw).2.symm.trans (Finset.mem_filter.mp hw').2
      rw [this]
      exact_mod_cast Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ =>
        Finset.filter_subset _ _)
    have hcount : ((Finset.Icc (-(m : ℤ)) m).card : ℝ) = 2 * m + 1 := by
      rw [Int.card_Icc]
      have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
      rw [this]; push_cast; ring
    have hz2 : A * ‖iv u‖ / 2 ≤ 2 * m + 1 := by
      have := Nat.lt_floor_add_one (A * ‖iv u‖ / 2); linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hL0 : 0 ≤ κ * (A / 4) ^ n := by positivity
    calc κ * (A / 4) ^ n * (A * ‖iv u‖ / 2) ≤ κ * (A / 4) ^ n * (2 * m + 1) := by gcongr
      _ = ∑ _t' ∈ Finset.Icc (-(m : ℤ)) m, κ * (A / 4) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul, hcount]; ring
      _ ≤ _ := Finset.sum_le_sum hL
      _ ≤ _ := hsum
      _ ≤ _ := card_ballPts_le hA
  -- conclusion
  by_cases hbig : A < |(t : ℝ)| / ‖iv u‖
  · have : ((ballPts (n := n) A).filter fun w => ∑ i, w i * u i = t) = ∅ := by
      refine Finset.filter_false_of_mem fun w hw hwt => ?_
      have hwA := mem_ballPts.mp hw
      have h1 : |(t : ℝ)| ≤ ‖iv w‖ * ‖iv u‖ := by
        rw [← hwt, ← inner_iv_int]; exact abs_real_inner_le_norm _ _
      have := (div_le_iff₀ hUn).mpr h1
      linarith
    rw [this, Finset.card_empty, Nat.cast_zero]; positivity
  · push Not at hbig
    have h1 := (hfib t).1
    have h9 : (A + ρ + |(t : ℝ)| / ‖iv u‖) ^ n ≤ (9 * A / 4) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have hκ' : κ ≤ (5 * A) ^ (n + 1) / ((A / 4) ^ n * (A * ‖iv u‖ / 2)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc (((ballPts (n := n) A).filter fun w => ∑ i, w i * u i = t).card : ℝ)
        ≤ κ * (A + ρ + |(t : ℝ)| / ‖iv u‖) ^ n := h1
      _ ≤ (5 * A) ^ (n + 1) / ((A / 4) ^ n * (A * ‖iv u‖ / 2)) * (9 * A / 4) ^ n := by
          gcongr
      _ = 2 * 5 ^ (n + 1) * 9 ^ n * A ^ n / ‖iv u‖ := by
          rw [div_pow, div_pow, mul_pow, mul_pow]; field_simp; ring

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.Planes
