/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.AsymmetricCapacity.Growth
public import MathlibExt.Analysis.AsymmetricCapacity.Strips
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the strip bounds

Use a uniform mesh in the level variable, not in the volume variable. An interval
with a large relative loss of volume can be expensive, but the sum of the volume
losses telescopes. Charge the one possible crossing of the threshold separately.
This accommodates jumps of the distribution function.
-/

open MeasureTheory Set Metric Filter
open scoped Pointwise ENNReal Topology ContDiff

noncomputable section

namespace MathlibExt.Analysis.AsymmetricCapacity

private lemma mesh {A Z : ℝ → ℝ} {a b C : ℝ} (hab : a < b)
    (h : ∀ x y, a ≤ x → x < y → y ≤ b → C * (y - x) * (1 - (Z x - Z y)) ≤ A y - A x) :
    C * (b - a) ≤ A b - A a := by
  have hstep (m : ℕ) (hm : 0 < m) :
      C * (b - a) - C * ((b - a) / m) * (Z a - Z b) ≤ A b - A a := by
    let d := (b - a) / (m : ℝ)
    have hd : 0 < d := div_pos (sub_pos.mpr hab) (by positivity)
    have hmd : m * d = b - a := mul_div_cancel₀ _ (by positivity)
    have hsum (i : ℕ) (hi : i ≤ m) :
        C * (i * d) - C * d * (Z a - Z (a + i * d)) ≤ A (a + i * d) - A a := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hl := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hd.le).trans_eq hmd
        push_cast at hl ⊢
        have h₁ := h (a + i * d) (a + (i + 1) * d) (le_add_of_nonneg_right (by positivity))
          (by linarith) (by linarith)
        linarith only [h₁, ih (Nat.le_of_succ_le hi)]
    have hf := hsum m le_rfl
    rw [hmd, add_sub_cancel] at hf
    exact hf
  have hlim : Tendsto (fun m : ℕ ↦ (b - a) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa using le_of_tendsto (tendsto_const_nhds (x := C * (b - a)) |>.sub
    ((hlim.const_mul C).mul_const (Z a - Z b)))
      (eventually_atTop.mpr ⟨1, fun m hm ↦ hstep m hm⟩)

private lemma power_drop {x y α β : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (he : 2 * α = 1 + β) :
    β * (x - y) / (x ^ α) ^ 2 ≤ y ^ (-β) - x ^ (-β) := by
  have hy' := zero_lt_one.trans_le hy
  have hx := hy'.trans_le hyx
  have hpow : (x ^ α) ^ 2 = x * x ^ β := by
    rw [← Real.rpow_mul_natCast hx.le, Nat.cast_ofNat, mul_comm α, he,
      Real.rpow_add hx, Real.rpow_one]
  rw [hpow]
  have h := rpow_one_add_le_one_add_mul_self (s := y / x - 1)
    (by linarith [div_pos hy' hx]) hb hb'
  rw [add_sub_cancel, Real.div_rpow hy'.le hx.le] at h
  have h₁ : β * (x - y) / x ≤ 1 - y ^ β / x ^ β := by
    rw [show β * (x - y) / x = β * (1 - y / x) by field_simp]
    linarith
  have h₂ := Real.rpow_le_rpow hy'.le hyx hb
  rw [Real.rpow_neg hy'.le, Real.rpow_neg hx.le]
  calc
    _ = β * (x - y) / x / x ^ β := by rw [div_mul_eq_div_div]
    _ ≤ β * (x - y) / x / y ^ β := by gcongr
    _ ≤ (1 - y ^ β / x ^ β) / y ^ β := by gcongr
    _ = _ := by field_simp

private def profile (β θ a x : ℝ) :=
  θ * x ^ (-β) + (1 - θ) * min (x ^ (-β)) (a ^ (-β))

private def charge (a x : ℝ) := x + if x ≤ a then 0 else 1

private lemma profile_mono {x y β θ : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) (hb : 0 ≤ β)
    (hθ' : θ ≤ 1) (a : ℝ) :
    θ * (y ^ (-β) - x ^ (-β)) ≤ profile β θ a y - profile β θ a x := by
  have h := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hy) hyx (neg_nonpos.mpr hb)
  unfold profile
  have hm : min (x ^ (-β)) (a ^ (-β)) ≤ min (y ^ (-β)) (a ^ (-β)) := min_le_min h le_rfl
  linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hθ')]

private lemma strip_aux {N z W r α β θ x y D h C : ℝ}
    (hN : 0 < N) (hz : 0 ≤ z) (hW : 0 < W) (hr : 0 < r) (hh : 0 ≤ h)
    (hb : 0 < β) (hb' : β ≤ 1) (he : 2 * α = 1 + β)
    (hθ : θ = N / (N + z)) (hC : C = N ^ 2 * β * W / r ^ 2)
    (hy : 1 ≤ y) (hyx : y ≤ x)
    (hstrip : ∀ q : ℝ, 0 ≤ q → 2 * q * (((N + z) * y ^ α * (W / r)) * h) ≤
      D + q ^ 2 * (W * (x - y))) :
    2 * C * h * (1 - (x - y)) ≤ D + C * (θ * (y ^ (-β) - x ^ (-β))) := by
  have hy' := zero_lt_one.trans_le hy
  have hx := hy'.trans_le hyx
  have hθ₀ : 0 < θ := hθ.symm ▸ div_pos hN (by positivity)
  have hθ₁ : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  have hC₀ : 0 < C := by rw [hC]; positivity
  have hxα := Real.rpow_pos_of_pos hx α
  let q := θ * N * β / (x ^ α * r)
  have hq : 0 < q := by unfold q; positivity
  have hratio : 1 - (x - y) ≤ y ^ α / x ^ α := by
    rw [← Real.div_rpow hy'.le hx.le]
    calc
      _ ≤ y / x := by rw [le_div_iff₀ hx]; nlinarith
      _ = (y / x) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one hx).mpr hyx)
        (by linarith)
  have hpen : q ^ 2 * (W * (x - y)) ≤ C * (θ * (y ^ (-β) - x ^ (-β))) := by
    calc
      _ = C * (θ ^ 2 * (β * (x - y) / (x ^ α) ^ 2)) := by
        unfold q
        rw [hC]
        field_simp
      _ ≤ C * (θ * (β * (x - y) / (x ^ α) ^ 2)) := by
        have hdiff := sub_nonneg.mpr hyx
        gcongr
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (power_drop hy hyx hb.le hb' he) hθ₀.le) hC₀.le
  calc
    _ ≤ 2 * C * h * (y ^ α / x ^ α) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 2 * q * (((N + z) * y ^ α * (W / r)) * h) := by
      unfold q
      rw [hC, hθ]
      field_simp
    _ ≤ _ := (hstrip q hq.le).trans (add_le_add_right hpen _)

private lemma strip_step {N z W r α β θ x y D h C a : ℝ}
    (hN : 0 < N) (hz : 0 ≤ z) (hW : 0 < W) (hr : 0 < r) (hh : 0 ≤ h)
    (hb : 0 < β) (hb' : β ≤ 1) (he : 2 * α = 1 + β)
    (hθ : θ = N / (N + z)) (hC : C = N ^ 2 * β * W / r ^ 2) (ha : 1 ≤ a)
    (hy : 1 ≤ y) (hyx : y ≤ x)
    (hstrip : ∀ q : ℝ, 0 ≤ q → 2 * q * (((N + if x ≤ a then z else 0) * y ^ α * (W / r)) * h) ≤
      D + q ^ 2 * (W * (x - y))) :
    2 * C * h * (1 - (charge a x - charge a y)) ≤
      D + C * (profile β θ a y - profile β θ a x) := by
  have hθ₀ : 0 < θ := by rw [hθ]; positivity
  have hθ₁ : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  have hC₀ : 0 < C := by rw [hC]; positivity
  have hm := profile_mono hy hyx hb.le hθ₁ a
  by_cases hx : x ≤ a
  · simp only [charge, hx, hyx.trans hx, ite_true, add_zero] at hstrip ⊢
    exact (strip_aux hN hz hW hr hh hb hb' he hθ hC hy hyx hstrip).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hm hC₀.le) _)
  have hx' := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) (le_of_not_ge hx)
    (neg_nonpos.mpr hb.le)
  by_cases hya : y ≤ a
  · simp only [charge, hx, hya, ite_true, ite_false, add_zero]
    have hD : 0 ≤ D := by simpa using hstrip 0 le_rfl
    have hpow := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hy) hyx (neg_nonpos.mpr hb.le)
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) ?_
    exact add_nonneg hD (mul_nonneg hC₀.le
      ((mul_nonneg hθ₀.le (sub_nonneg.mpr hpow)).trans hm))
  · have hy' := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) (le_of_not_ge hya)
      (neg_nonpos.mpr hb.le)
    simp only [charge, hx, hya, ite_false, add_sub_add_right_eq_sub, profile,
      min_eq_left hx', min_eq_left hy'] at hstrip ⊢
    have h₀ := strip_aux hN (z := 0) le_rfl hW hr hh hb hb' he
      (θ := 1) (by rw [add_zero, div_self hN.ne']) hC hy hyx hstrip
    linarith only [h₀]

private lemma profile_end {β θ a N e z : ℝ} (hb : 1 / 3 ≤ β) (hb' : β ≤ 1)
    (hN : 1 ≤ N) (he : 0 ≤ e) (he' : e ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hθ : θ = N / (N + z)) (ha : 1 ≤ a) :
    profile β θ (1 + e) a ≤ 1 - z * e / (24 * N) := by
  have hN' : 0 < N := by linarith
  have hθ₀ : 0 < θ := by rw [hθ]; positivity
  have hθ₁ : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
  have hp : a ^ (-β) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos one_pos ha (show -β ≤ 0 by linarith)
  have hdrop : e / 12 ≤ 1 - (1 + e) ^ (-β) := by
    let α := (1 + β) / 2
    have hα : α ≤ 1 := by unfold α; linarith
    have h₁ := power_drop (α := α) le_rfl (show 1 ≤ 1 + e by linarith) (by linarith : 0 ≤ β)
      hb' (by unfold α; ring)
    rw [Real.one_rpow, add_sub_cancel_left] at h₁
    apply le_trans _ h₁
    have h₂ := Real.rpow_le_self_of_one_le (show 1 ≤ 1 + e by linarith) hα
    have h₃ : ((1 + e) ^ α) ^ 2 ≤ 4 := by
      nlinarith [Real.rpow_nonneg (show 0 ≤ 1 + e by positivity) α]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hd : z / (2 * N) ≤ 1 - θ := by
    rw [hθ, show 1 - N / (N + z) = z / (N + z) by field_simp; ring]
    gcongr
    linarith
  have hprod := mul_le_mul hd hdrop (by positivity) (sub_nonneg.mpr hθ₁)
  unfold profile
  linarith only [hprod, mul_le_mul_of_nonneg_left hp hθ₀.le,
    mul_le_mul_of_nonneg_left (min_le_right (a ^ (-β)) ((1 + e) ^ (-β))) (sub_nonneg.mpr hθ₁),
    show z * e / (24 * N) = z / (2 * N) * (e / 12) by field_simp; ring]

private lemma strip_sum {N z W r e E : ℝ} (hN : 3 ≤ N) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hW : 0 < W) (hr : 0 < r) (he : 0 ≤ e) (he' : e ≤ 1) {v A : ℝ → ℝ}
    (hv : ∀ s ∈ Ioc (0 : ℝ) 1, 1 ≤ v s) (hm : AntitoneOn v (Ioc 0 1))
    (hA : ∀ s ∈ Ioc (0 : ℝ) 1, 0 ≤ A s ∧ A s ≤ E)
    (hstep : ∀ a b, 0 < a → a < b → b ≤ 1 → ∀ q : ℝ, 0 ≤ q →
      2 * q * (((N + if v a ≤ 1 + e then z else 0) * (v b) ^ (1 - N⁻¹) * (W / r)) * (b - a)) ≤
        (A a - A b) + q ^ 2 * (W * (v a - v b))) :
    N * (N - 2) * W / r ^ 2 * (1 + z * e / (24 * N)) ≤ E := by
  let β := 1 - 2 / N
  let C := N * (N - 2) * W / r ^ 2
  let θ := N / (N + z)
  let L := fun t ↦ C * profile β θ (1 + e) (v t) - A t
  let Z := fun t ↦ charge (1 + e) (v t)
  have hN' : 0 < N := by linarith
  have hC : C = N ^ 2 * β * W / r ^ 2 := by unfold C β; field_simp
  have hC' : 0 < C := by
    unfold C
    have : 0 < N - 2 := by linarith
    positivity
  have hb : 1 / 3 ≤ β := by
    unfold β
    rw [le_sub_comm, div_le_iff₀ hN']
    linarith
  have hb' : β ≤ 1 := sub_le_self _ (by positivity)
  have hθ₀ : 0 ≤ θ := by unfold θ; positivity
  have hθ₁ : θ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h₁ : (1 : ℝ) ∈ Ioc 0 1 := ⟨one_pos, le_rfl⟩
  have hupper : L 1 ≤ C * (1 - z * e / (24 * N)) := by
    exact (sub_le_self _ (hA _ h₁).1).trans (mul_le_mul_of_nonneg_left
      (profile_end hb hb' (by linarith) he he' hz hz' rfl (hv _ h₁)) hC'.le)
  have hmesh (s : ℝ) (hs : s ∈ Ioo 0 1) : 2 * C * (1 - s) ≤ L 1 + E := by
    have hvs := zero_lt_one.trans_le (hv s ⟨hs.1, hs.2.le⟩)
    have hl : -E ≤ L s := by
      have hval : 0 ≤ profile β θ (1 + e) (v s) := by
        unfold profile
        have hθ := sub_nonneg.mpr hθ₁
        positivity
      unfold L
      linarith only [(hA s ⟨hs.1, hs.2.le⟩).2, mul_nonneg hC'.le hval]
    refine le_trans (mesh (A := L) (Z := Z) hs.2 ?_) (by linarith)
    intro a b hsa hab hb₁
    have h₀ := hs.1.trans_le hsa
    have hₐ : a ∈ Ioc (0 : ℝ) 1 := ⟨h₀, hab.le.trans hb₁⟩
    have hᵦ : b ∈ Ioc (0 : ℝ) 1 := ⟨h₀.trans hab, hb₁⟩
    have h := strip_step hN' hz hW hr (sub_nonneg.mpr hab.le) (by linarith : 0 < β)
      hb' (show 2 * (1 - N⁻¹) = 1 + β by unfold β; rw [div_eq_mul_inv]; ring)
      (θ := θ) rfl hC (le_add_of_nonneg_right he) (hv b hᵦ) (hm hₐ hᵦ hab.le)
      (hstep a b h₀ hab hb₁)
    unfold L Z
    linarith only [h]
  have hlim : Tendsto (fun s : ℝ ↦ 2 * C * (1 - s)) (𝓝[>] 0) (𝓝 (2 * C)) := by
    have hc : Continuous (fun s : ℝ ↦ 2 * C * (1 - s)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hh := le_of_tendsto hlim (show ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * C * (1 - s) ≤ L 1 + E by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs using hmesh s hs)
  change C * (1 + z * e / (24 * N)) ≤ E
  linarith only [hh, hupper]

/-- For `n ≥ 3` there is a constant `k > 0` depending only on `n`. Let `E` be compact
convex of volume `V > 0` equal to that of a ball of radius `r > 0`. Assume every such
ball has volume at least `δ V` outside `E`, where `0 ≤ δ ≤ 1`. Every smooth compactly
supported real function on `ℝⁿ` that is at least one on `E` has Dirichlet energy at least
`n (n - 2) V (1 + k δ^(n+1)) / r²`. -/
public theorem exists_energy_factor {n : ℕ} (hn : 3 ≤ n) :
    ∃ k : ℝ, 0 < k ∧ ∀ (E : Set (EuclideanSpace ℝ (Fin n))), IsCompact E → Convex ℝ E →
      0 < volume.real E → ∀ r δ : ℝ, 0 < r → 0 ≤ δ → δ ≤ 1 →
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r) = volume.real E →
        (∀ x, δ * volume.real E ≤ volume.real (ball x r \ E)) →
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
          (∀ x ∈ E, 1 ≤ u x) →
          n * ((n : ℝ) - 2) * volume.real E / r ^ 2 * (1 + k * δ ^ (n + 1)) ≤
            ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  obtain ⟨c, hc, hc', hj⟩ := exists_growth hn
  have hN : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (0 : ℝ) < n := by linarith
  refine ⟨c ^ (n + 1) / (24 * n), by positivity, ?_⟩
  intro E hE hconv hV r δ hr hδ hδ1 hrE hmiss u hu hs hobs
  let e := c * δ
  let F := fun t ↦ {z | t ≤ u z}
  let v := fun t ↦ volume.real (F t) / volume.real E
  let g := fun x ↦ ‖fderiv ℝ u x‖ ^ 2
  let A := fun t ↦ ∫ x in F t, g x
  have he : 0 ≤ e := mul_nonneg hc.le hδ
  have he' : e ≤ 1 := (mul_le_of_le_one_right hc.le hδ1).trans hc'
  have hK (t : ℝ) (ht : 0 < t) : IsCompact (F t) :=
    hs.isCompact_preimage hu.continuous isClosed_Ici (not_le.mpr ht)
  have hEF (t) (ht : t ≤ 1) : E ⊆ F t := fun x hx ↦ ht.trans (hobs x hx)
  have hv : ∀ t ∈ Ioc (0 : ℝ) 1, 1 ≤ v t := fun t ht ↦ (one_le_div hV).mpr
    (measureReal_mono (hEF t ht.2) (hK t ht.1).measure_lt_top.ne)
  have hmono : AntitoneOn v (Ioc 0 1) := by
    intro a ha b _ hab
    exact div_le_div_of_nonneg_right (measureReal_mono (fun _ hx ↦ hab.trans hx)
      (hK a ha.1).measure_lt_top.ne) hV.le
  have hg : Integrable g volume := by
    have hgc : Continuous g := (hu.continuous_fderiv (by simp)).norm.pow _
    apply hgc.integrable_of_hasCompactSupport
    have hgs := (hs.fderiv ℝ).norm
    simpa [g, pow_two, Pi.mul_def] using hgs.mul_right (f' := fun x ↦ ‖fderiv ℝ u x‖)
  have hA : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ A t ∧ A t ≤ ∫ x, g x := fun t _ ↦
    ⟨integral_nonneg (fun _ ↦ sq_nonneg _), setIntegral_le_integral hg
      (Eventually.of_forall fun _ ↦ sq_nonneg _)⟩
  rw [show c ^ (n + 1) / (24 * n : ℝ) * δ ^ (n + 1) = e ^ n * e / (24 * n) by
    unfold e; rw [← pow_succ, mul_pow]; ring]
  refine strip_sum hN (pow_nonneg he n) (pow_le_one₀ he he') hV hr he he' hv hmono hA ?_
  intro a b ha hab hb q hq
  let P := ((n : ℝ) + if v a ≤ 1 + e then e ^ n else 0) *
    (v b) ^ (1 - (n : ℝ)⁻¹) * (volume.real E / r)
  have hb' : b ∈ Ioc (0 : ℝ) 1 := ⟨ha.trans hab, hb⟩
  have ha' : a ∈ Ioc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have hvb := zero_lt_one.trans_le (hv b hb')
  have hexp : 0 ≤ 1 - (n : ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
  have hP : 0 ≤ P := by unfold P; split_ifs <;> positivity
  have hvol : volume.real E * (v a - v b) = volume.real (F a) - volume.real (F b) := by
    unfold v
    rw [mul_sub, mul_div_cancel₀ _ hV.ne', mul_div_cancel₀ _ hV.ne']
  rw [hvol]
  refine energy_strip hu hs ha hab hP ?_ hq
  intro s hsb
  have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨ha.trans hsb.1, hsb.2.le.trans hb⟩
  have h₁ := hmono ha' hs' hsb.1.le
  have h₂ := hmono hs' hb' hsb.2.le
  have hcoeff : (if v a ≤ 1 + e then e ^ n else 0) ≤
      (if v s ≤ 1 + e then e ^ n else 0) := by
    split_ifs <;> first | exact le_rfl | positivity | linarith
  have hP' : P ≤ ((n : ℝ) + if v s ≤ 1 + e then e ^ n else 0) *
      (v s) ^ (1 - (n : ℝ)⁻¹) * (volume.real E / r) := by
    unfold P
    have hvs := hvb.trans_le h₂
    have hq₀ : 0 ≤ (if v s ≤ 1 + e then e ^ n else 0) := by split_ifs <;> positivity
    gcongr
  filter_upwards [hj E hE hconv hV r δ hr hδ hδ1 hrE hmiss (F s) (hK s hs'.1)
    (hEF s hs'.2), self_mem_nhdsWithin] with t ht ht'
  exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hP' (le_of_lt ht')) _) ht

end MathlibExt.Analysis.AsymmetricCapacity
