/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.MixedInhibition

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The steady-state rate law of the restricted mixed-inhibition mechanism
-/

open Filter Set Topology
open MathlibExt.Biology.Dynamics.MichaelisMenten (michaelisConstant mmRate tendsto_mmRate)
open WantedExt.Biology.MixedInhibitionWanted

namespace Biology.MixedInhibition

-- The product coordinate is immaterial to the frozen equations.
private def frozenConcentrations (s i : ℝ) (q : ℝ × ℝ × ℝ × ℝ) : Species → ℝ
  | .S => s
  | .I => i
  | .E => q.1
  | .ES => q.2.1
  | .EI => q.2.2.1
  | .ESI => q.2.2.2
  | .P => 0

-- See the docstring of `steadyState_mixedInhibition` for the frozen steady-state equations.
public def IsFrozenSteady (k₁ kb k₂ k₃ kb₃ k₄ kb₄ s i eT : ℝ)
    (q : ℝ × ℝ × ℝ × ℝ) : Prop :=
  let f := mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄)
    (frozenConcentrations s i q)
  f .ES = 0 ∧ f .EI = 0 ∧ f .ESI = 0 ∧ q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = eT

attribute [nolint docBlame] IsFrozenSteady

private noncomputable def forms (a b d eT : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let e := eT / (1 + a + b + a * d)
  (e, a * e, b * e, d * (a * e))

private theorem balances_iff_forms {a b d eT : ℝ} (hD : 1 + a + b + a * d ≠ 0)
    (q : ℝ × ℝ × ℝ × ℝ) :
    (q.2.1 = a * q.1 ∧ q.2.2.1 = b * q.1 ∧ q.2.2.2 = d * q.2.1 ∧
      q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = eT) ↔ q = forms a b d eT := by
  constructor
  · rcases q with ⟨e, c, y, z⟩
    change (c = a * e ∧ y = b * e ∧ z = d * c ∧ e + c + y + z = eT) → _
    rintro ⟨rfl, rfl, rfl, h⟩
    have he : e = eT / (1 + a + b + a * d) := (eq_div_iff hD).2 (by linear_combination h)
    simp only [forms, he]
  · rintro rfl
    refine ⟨rfl, rfl, rfl, ?_⟩
    dsimp [forms]
    linear_combination div_mul_cancel₀ eT hD

private theorem zero_rate_iff {f b s e c : ℝ} (hf : f ≠ 0) (hb : b ≠ 0) :
    f * e * s - b * c = 0 ↔ c = s / (b / f) * e := by
  rw [show s / (b / f) * e = f * e * s / b by field_simp, eq_div_iff hb]
  constructor <;> intro h <;> linear_combination -h

private theorem es_esi_rates_zero_iff {k₁ kb k₂ k₄ kb₄ s i e c z : ℝ}
    (hk₁ : k₁ ≠ 0) (hkm : kb + k₂ ≠ 0) (hk₄ : k₄ ≠ 0) (hkb₄ : kb₄ ≠ 0) :
    (esComplexRate k₁ kb k₂ k₄ kb₄ s i e c z = 0 ∧ esiComplexRate k₄ kb₄ i c z = 0) ↔
    c = s / michaelisConstant k₁ kb k₂ * e ∧ z = i / dissocESI k₄ kb₄ * c := by
  have hc := zero_rate_iff (s := s) (e := e) (c := c) hk₁ hkm
  have hz := zero_rate_iff (s := i) (e := c) (c := z) hk₄ hkb₄
  unfold michaelisConstant dissocESI
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨hc.mp (by unfold esComplexRate at h₁; unfold esiComplexRate at h₂
                     linear_combination h₁ + h₂), hz.mp h₂⟩
  · rintro ⟨h₁, h₂⟩
    have hz' := hz.mpr h₂
    refine ⟨?_, hz'⟩
    unfold esComplexRate
    linear_combination hc.mpr h₁ - hz'

private theorem component_rates_iff_forms {k₁ kb k₂ k₃ kb₃ k₄ kb₄ s i eT : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hkb₃ : 0 < kb₃)
    (hk₄ : 0 < k₄) (hkb₄ : 0 < kb₄) (hkb : 0 ≤ kb) (hs : 0 ≤ s) (hi : 0 ≤ i)
    (q : ℝ × ℝ × ℝ × ℝ) :
    let Km := michaelisConstant k₁ kb k₂
    let Ke := dissocEI k₃ kb₃
    let Ku := dissocESI k₄ kb₄
    (esComplexRate k₁ kb k₂ k₄ kb₄ s i q.1 q.2.1 q.2.2.2 = 0 ∧
      eiComplexRate k₃ kb₃ i q.1 q.2.2.1 = 0 ∧ esiComplexRate k₄ kb₄ i q.2.1 q.2.2.2 = 0 ∧
      q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = eT) ↔ q = forms (s / Km) (i / Ke) (i / Ku) eT := by
  dsimp only
  have hb := add_pos_of_nonneg_of_pos hkb hk₂
  have hD : 0 < 1 + s / michaelisConstant k₁ kb k₂ + i / dissocEI k₃ kb₃ +
      s / michaelisConstant k₁ kb k₂ * (i / dissocESI k₄ kb₄) := by
    unfold michaelisConstant dissocEI dissocESI
    positivity
  have hc := es_esi_rates_zero_iff (s := s) (i := i) (e := q.1) (c := q.2.1) (z := q.2.2.2)
    hk₁.ne' hb.ne' hk₄.ne' hkb₄.ne'
  have hy := zero_rate_iff (s := i) (e := q.1) (c := q.2.2.1) hk₃.ne' hkb₃.ne'
  rw [← balances_iff_forms hD.ne' q]
  constructor
  · rintro ⟨hc₀, hy₀, hz₀, hT⟩
    exact ⟨(hc.mp ⟨hc₀, hz₀⟩).1, hy.mp hy₀, (hc.mp ⟨hc₀, hz₀⟩).2, hT⟩
  · rintro ⟨hc', hy', hz', hT⟩
    exact ⟨(hc.mpr ⟨hc', hz'⟩).1, hy.mpr hy', (hc.mpr ⟨hc', hz'⟩).2, hT⟩

noncomputable def frozenSteadyForms (k₁ kb k₂ k₃ kb₃ k₄ kb₄ s i eT : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hkb₃ : 0 < kb₃)
    (hk₄ : 0 < k₄) (hkb₄ : 0 < kb₄) (hkb : 0 ≤ kb) (hs : 0 ≤ s) (hi : 0 ≤ i) :
    {q // IsFrozenSteady k₁ kb k₂ k₃ kb₃ k₄ kb₄ s i eT q} :=
  let q := forms (s / michaelisConstant k₁ kb k₂) (i / dissocEI k₃ kb₃) (i / dissocESI k₄ kb₄) eT
  let x := frozenConcentrations s i q
  let h := massActionField_mixedNetwork k₁ kb k₂ k₃ kb₃ k₄ kb₄ hk₁ hk₂ hk₃ hkb₃ hk₄ hkb₄ hkb x
  ⟨q, by
    have hq := (component_rates_iff_forms hk₁ hk₂ hk₃ hkb₃ hk₄ hkb₄ hkb hs hi q).2 rfl
    exact ⟨h.2.2.2.1.trans hq.1, h.2.2.2.2.1.trans hq.2.1, h.2.2.2.2.2.1.trans hq.2.2.1,
      hq.2.2.2⟩⟩

-- See `steadyState_mixedInhibition` for the rate law. The zero extension preserves both limits.
public noncomputable def frozenProductRate (k₁ kb k₂ k₃ kb₃ k₄ kb₄ eT : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hkb₃ : 0 < kb₃)
    (hk₄ : 0 < k₄) (hkb₄ : 0 < kb₄) (hkb : 0 ≤ kb) (s i : ℝ) : ℝ :=
  if h : 0 ≤ s ∧ 0 ≤ i then
    let q := frozenSteadyForms k₁ kb k₂ k₃ kb₃ k₄ kb₄ s i eT hk₁ hk₂ hk₃ hkb₃ hk₄ hkb₄ hkb h.1 h.2
    mixedNetwork.massActionField (mixedRates k₁ kb k₂ k₃ kb₃ k₄ kb₄) (frozenConcentrations s i q) .P
  else 0

attribute [nolint docBlame] frozenProductRate

private theorem productRate_formula {k₂ eT s Km b d : ℝ} (hKm : 0 < Km)
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    k₂ * (s / Km * (eT / (1 + s / Km + b + s / Km * d))) =
      k₂ * eT * s / (Km * (1 + b) + s * (1 + d)) := by
  have h₁ : 0 < 1 + s / Km + b + s / Km * d := by positivity
  have h₂ : 0 < Km * (1 + b) + s * (1 + d) := by positivity
  field_simp
  ring

private theorem tendsto_rate_div_total {v : ℝ → ℝ} {k₂ eT A B : ℝ}
    (heT : 0 < eT) (hA : 0 < A) (hB : 0 < B)
    (hv : ∀ s, 0 ≤ s → v s = k₂ * eT * s / (A + s * B)) :
    Tendsto (fun s ↦ v s / eT) atTop (𝓝 (k₂ / B)) ∧
    Tendsto (fun s ↦ v s / (eT * s)) (𝓝[>] 0) (𝓝 (k₂ / A)) := by
  constructor
  · refine (tendsto_mmRate (k₂ / B) (A / B)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    rw [hv s hs]
    unfold mmRate
    have h₁ : 0 < A / B + s := by positivity
    have h₂ : 0 < A + s * B := by positivity
    field_simp
  · have hc : ContinuousAt (fun s : ℝ ↦ k₂ / (A + s * B)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
        (by simpa using hA.ne')
    have hlim : Tendsto (fun s : ℝ ↦ k₂ / (A + s * B)) (𝓝[>] 0) (𝓝 (k₂ / A)) := by
      simpa only [zero_mul, add_zero] using (hc.continuousWithinAt (s := Ioi 0)).tendsto
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    rw [hv s hs'.le]
    have h₂ : 0 < A + s * B := by positivity
    field_simp

private theorem inv_apparent_iff {k K C : ℝ} (hk : 0 < k) :
    (∀ i : ℝ, 0 ≤ i → ((k / (1 + i / K))⁻¹ = k⁻¹ * (1 + i / C))) ↔ C = K := by
  simp only [inv_div]
  simp only [div_eq_mul_inv, mul_comm (1 + _) k⁻¹]
  constructor
  · intro h
    have hinv : K⁻¹ = C⁻¹ := add_left_cancel <|
      mul_left_cancel₀ (inv_ne_zero hk.ne') (by simpa only [one_mul] using h 1 zero_le_one)
    exact (inv_inj.mp hinv).symm
  · rintro rfl i _
    rfl

private theorem uncompetitive_rate {k₁ kb k₂ k₄ kb₄ s i eT e c z : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₄ : 0 < k₄) (hkb₄ : 0 < kb₄) (hkb : 0 ≤ kb)
    (hs : 0 ≤ s) (hi : 0 ≤ i)
    (hc : esComplexRate k₁ kb k₂ k₄ kb₄ s i e c z = 0)
    (hz : esiComplexRate k₄ kb₄ i c z = 0) (hT : e + c + z = eT) :
    k₂ * c = k₂ * eT * s / (michaelisConstant k₁ kb k₂ + s * (1 + i / dissocESI k₄ kb₄)) := by
  let Km := michaelisConstant k₁ kb k₂
  let d := i / dissocESI k₄ kb₄
  have hsum := add_pos_of_nonneg_of_pos hkb hk₂
  have hKm : 0 < Km := div_pos hsum hk₁
  have hd : 0 ≤ d := div_nonneg hi (div_pos hkb₄ hk₄).le
  have hD : 0 < 1 + s / Km + 0 + s / Km * d := by positivity
  obtain ⟨hc', hz'⟩ := (es_esi_rates_zero_iff hk₁.ne' hsum.ne' hk₄.ne' hkb₄.ne').1 ⟨hc, hz⟩
  have hq := (balances_iff_forms hD.ne' (e, c, 0, z)).1 ⟨hc', by simp, hz', by simpa using hT⟩
  have hcEq : c = (forms (s / Km) 0 d eT).2.1 :=
    congrArg (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) hq
  rw [hcEq]
  simpa [forms] using productRate_formula (k₂ := k₂) (eT := eT) hKm hs (b := 0) le_rfl hd

/-- **Steady-state rate law of mixed inhibition.** All seven rates of the restricted mixed
mechanism are positive except substrate dissociation `kb`, which may be zero. For positive total
enzyme `eT`, and any nonnegative free substrate `s` and inhibitor `i`, the frozen steady state is
unique: `e = eT/(1 + s/Km + i/Ke + (s/Km)*(i/Ku))`, `c = (s/Km)*e`, `y = (i/Ke)*e`, and
`z = (i/Ku)*c`. Here `Km` is the Michaelis constant and `Ke`, `Ku` are the dissociation constants
of `EI` and `ESI`. The free enzyme is positive and the other three forms are nonnegative.
The product rate `v = k₂*c` is `k₂*eT*s/(Km*(1 + i/Ke) + s*(1 + i/Ku))`.
The limits of `v/eT` at infinity and `v/(eT*s)` at zero from the right are
`k₂/(1 + i/Ku)` and `(k₂/Km)/(1 + i/Ke)`, respectively. The two reciprocal-slope laws
for all nonnegative free inhibitor hold exactly when `Kic = Ke` and `Kiu = Ku`. Both are
positive finite constants; their order distinguishes predominantly
competitive, pure noncompetitive, and predominantly uncompetitive mixed inhibition.
For the separate uncompetitive mechanism without `EI`, the stationary `ES` and `ESI` equations
with `e + c + z = eT` give `k₂*c = k₂*eT*s/(Km + s*(1 + i/Ku))`.

Sources: A. Pesaresi, "Mixed and non-competitive enzyme inhibition: underlying mechanisms and
mechanistic irrelevance of the formal two-site model", Journal of Enzyme Inhibition and Medicinal
Chemistry 38(1) (2023) 2245168, Introduction (not read; unverified);
NC-IUB Panel on Enzyme Kinetics, "Symbolism and terminology in enzyme kinetics, Recommendations
1981", European Journal of Biochemistry 128 (1982) 281–291, web Section 6.4, Eqs. (21)–(22)
(not read; unverified); J. Eilertsen, S. Schnell and S. Walcher, Bulletin of Mathematical Biology
85 (2023), article 48, arXiv:2211.10836v2, Section 6.2, Eq. (68) (not read; unverified). -/
public theorem steadyState_mixedInhibition (k₁ kb k₂ k₃ kb₃ k₄ kb₄ eT : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hkb₃ : 0 < kb₃)
    (hk₄ : 0 < k₄) (hkb₄ : 0 < kb₄) (hkb : 0 ≤ kb) (heT : 0 < eT) :
    let Km := michaelisConstant k₁ kb k₂
    let Ke := dissocEI k₃ kb₃
    let Ku := dissocESI k₄ kb₄
    let v := frozenProductRate k₁ kb k₂ k₃ kb₃ k₄ kb₄ eT hk₁ hk₂ hk₃ hkb₃ hk₄ hkb₄ hkb
    (∀ s i, 0 ≤ s → 0 ≤ i →
      let e := eT / (1 + s / Km + i / Ke + s / Km * (i / Ku))
      let c := s / Km * e
      let y := i / Ke * e
      let z := i / Ku * c
      (∀ q, IsFrozenSteady k₁ kb k₂ k₃ kb₃ k₄ kb₄ s i eT q ↔ q = (e, c, y, z)) ∧
      0 < e ∧ 0 ≤ c ∧ 0 ≤ y ∧ 0 ≤ z ∧
      v s i = k₂ * c ∧ v s i = k₂ * eT * s / (Km * (1 + i / Ke) + s * (1 + i / Ku))) ∧
    (∀ i, 0 ≤ i →
      Tendsto (fun s ↦ v s i / eT) atTop (𝓝 (k₂ / (1 + i / Ku))) ∧
      Tendsto (fun s ↦ v s i / (eT * s)) (𝓝[>] 0) (𝓝 ((k₂ / Km) / (1 + i / Ke)))) ∧
    (∀ Kic Kiu : ℝ,
      (∀ i : ℝ, 0 ≤ i →
        ((k₂ / Km) / (1 + i / Ke))⁻¹ = (k₂ / Km)⁻¹ * (1 + i / Kic) ∧
        (k₂ / (1 + i / Ku))⁻¹ = k₂⁻¹ * (1 + i / Kiu)) ↔ Kic = Ke ∧ Kiu = Ku) ∧
    (0 < Ke ∧ 0 < Ku ∧ (Ke < Ku ∨ Ke = Ku ∨ Ku < Ke)) ∧
    (∀ s i e c z, 0 ≤ s → 0 ≤ i →
      esComplexRate k₁ kb k₂ k₄ kb₄ s i e c z = 0 → esiComplexRate k₄ kb₄ i c z = 0 →
      e + c + z = eT → k₂ * c = k₂ * eT * s / (Km + s * (1 + i / Ku))) := by
  dsimp only
  set Km := michaelisConstant k₁ kb k₂
  set Ke := dissocEI k₃ kb₃
  set Ku := dissocESI k₄ kb₄
  set v := frozenProductRate k₁ kb k₂ k₃ kb₃ k₄ kb₄ eT hk₁ hk₂ hk₃ hkb₃ hk₄ hkb₄ hkb
  have hKm : 0 < Km := div_pos (add_pos_of_nonneg_of_pos hkb hk₂) hk₁
  have hKe : 0 < Ke := div_pos hkb₃ hk₃
  have hKu : 0 < Ku := div_pos hkb₄ hk₄
  have hproduct (s i : ℝ) (hs : 0 ≤ s) (hi : 0 ≤ i) :
      v s i = k₂ * (forms (s / Km) (i / Ke) (i / Ku) eT).2.1 := by
    have h := massActionField_mixedNetwork k₁ kb k₂ k₃ kb₃ k₄ kb₄ hk₁ hk₂ hk₃ hkb₃ hk₄ hkb₄ hkb
      (frozenConcentrations s i (forms (s / Km) (i / Ke) (i / Ku) eT))
    have hsi : 0 ≤ s ∧ 0 ≤ i := ⟨hs, hi⟩
    simpa only [v, frozenProductRate, dite_eq_left hsi, frozenSteadyForms, frozenConcentrations]
      using h.2.2.2.2.2.2.1
  have hv (s i : ℝ) (hs : 0 ≤ s) (hi : 0 ≤ i) :
      v s i = k₂ * eT * s / (Km * (1 + i / Ke) + s * (1 + i / Ku)) := by
    rw [hproduct s i hs hi]
    exact productRate_formula hKm hs (div_nonneg hi hKe.le) (div_nonneg hi hKu.le)
  refine ⟨?_, ?_, ?_, ⟨hKe, hKu, lt_trichotomy Ke Ku⟩, ?_⟩
  · intro s i hs hi
    refine ⟨?_, by positivity, by positivity, by positivity, by positivity,
      hproduct s i hs hi, hv s i hs hi⟩
    intro q
    have h := massActionField_mixedNetwork k₁ kb k₂ k₃ kb₃ k₄ kb₄ hk₁ hk₂ hk₃ hkb₃ hk₄ hkb₄ hkb
      (frozenConcentrations s i q)
    simpa only [IsFrozenSteady, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, frozenConcentrations, forms]
      using (component_rates_iff_forms hk₁ hk₂ hk₃ hkb₃ hk₄ hkb₄ hkb hs hi q)
  · intro i hi
    have hA : 0 < Km * (1 + i / Ke) := by positivity
    have hB : 0 < 1 + i / Ku := by positivity
    obtain ⟨hInf, hZero⟩ := tendsto_rate_div_total heT hA hB (fun s hs ↦ hv s i hs hi)
    exact ⟨hInf, by simpa only [div_div] using hZero⟩
  · intro Kic Kiu
    have hc := inv_apparent_iff (K := Ke) (C := Kic) (div_pos hk₂ hKm)
    have hu := inv_apparent_iff (K := Ku) (C := Kiu) hk₂
    constructor
    · exact fun h ↦ ⟨hc.mp fun i hi ↦ (h i hi).1, hu.mp fun i hi ↦ (h i hi).2⟩
    · exact fun h i hi ↦ ⟨hc.mpr h.1 i hi, hu.mpr h.2 i hi⟩
  · intro s i e c z hs hi hc hz hT
    exact uncompetitive_rate hk₁ hk₂ hk₄ hkb₄ hkb hs hi hc hz hT

end Biology.MixedInhibition
