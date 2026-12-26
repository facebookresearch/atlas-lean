/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A discrete gradient estimate for the go-or-grow system

The proliferating and tissue components use the new migrating density and each other's old
values. In one spatial direction write `x` for the derivative of the entropy variable, `a * x`
for that of the migrating density, `y, z` for the new derivatives of the other two components,
and `Y, Z` for their old derivatives. The same mobility `a` occurs in both taxis terms.
-/

open Filter Set Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

variable {n : ℕ} {Ω : Set (E n)} {p₀ε : ℝ → E n → ℝ}

/-- Contribution of one spatial direction to the gradient energy at tissue density `v`, with
proliferating and tissue derivatives `y` and `z`, respectively. -/
@[expose] public noncomputable def gradientEnergy (P : Parameters) (v y z : ℝ) : ℝ :=
  P.c₂ / P.γ * (y ^ 2 / 2) + P.c₁ / P.α * (z ^ 2 / (2 * (1 + v)))

private lemma margin (P : Parameters) {A L d : ℝ} (hA : 0 < A) (hL : 0 ≤ L) (hd : 0 < d)
    (hc : P.c₂ < 4 * P.γ * d / (P.μ * A ^ 2)) :
    let b := P.c₂ * P.μ / P.γ
    ∃ δ > 0, δ < b ∧ δ < P.c₁ / (2 * (1 + L)) ∧
      (b * A) ^ 2 < 4 * (d - δ) * (b - δ) := by
  let b := P.c₂ * P.μ / P.γ
  have hμ := P.μ_pos
  have hγ := P.γ_pos
  have hb : 0 < b := div_pos (mul_pos P.c₂_pos hμ) hγ
  have hv : 0 < P.c₁ / (2 * (1 + L)) := div_pos P.c₁_pos (by positivity)
  have h₀ : b * A ^ 2 < 4 * d := by
    have h := (lt_div_iff₀ (by positivity : 0 < P.μ * A ^ 2)).mp hc
    rw [show b * A ^ 2 = P.c₂ * (P.μ * A ^ 2) / P.γ by unfold b; ring]
    exact (div_lt_iff₀ hγ).mpr (by linarith only [h])
  have hgap : (b * A) ^ 2 < 4 * (d - 0) * (b - 0) := by
    linarith only [mul_lt_mul_of_pos_left h₀ hb]
  have hcont : Continuous (fun t : ℝ => 4 * (d - t) * (b - t)) := by fun_prop
  have hnear := (hcont.tendsto 0).eventually (lt_mem_nhds hgap)
  have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioo 0 (min d (min b (P.c₁ / (2 * (1 + L))))) :=
    Ioo_mem_nhdsGT (lt_min hd (lt_min hb hv))
  obtain ⟨δ, ⟨hδ, hlt⟩, h⟩ := (hsmall.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hδ' := lt_min_iff.mp (lt_min_iff.mp hlt).2
  exact ⟨δ, hδ, hδ'.1, hδ'.2, h⟩

private lemma coupled {A b d D δ a m p : ℝ} (x y : ℝ) (hb : 0 < b) (hδ : δ < b)
    (hgap : (b * A) ^ 2 < 4 * (d - δ) * (b - δ)) (hD : d ≤ D)
    (ha : 0 ≤ a) (ham : a ≤ m) (hp : p ∈ Icc 0 A) :
    δ * (a * x ^ 2 + m * y ^ 2) ≤ D * a * x ^ 2 + b * (p * a * x * y + m * y ^ 2) := by
  have hk : 0 < b - δ := sub_pos.mpr hδ
  have hp' : (b * p) ^ 2 ≤ (b * A) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hb.le hp.1) (mul_le_mul_of_nonneg_left hp.2 hb.le) 2
  have hs : 0 ≤ 4 * (D - δ) * (b - δ) - (b * p) ^ 2 := by
    linarith only [hp', hgap, mul_le_mul_of_nonneg_right hD hk.le]
  have hform : 0 ≤ (D - δ) * x ^ 2 + (b - δ) * y ^ 2 + b * p * x * y := by
    apply nonneg_of_mul_nonneg_left _ (show 0 < 4 * (b - δ) by positivity)
    linarith only [mul_nonneg hs (sq_nonneg x), sq_nonneg (b * p * x + 2 * (b - δ) * y)]
  linarith only [mul_nonneg ha hform, mul_nonneg (mul_nonneg hk.le (sub_nonneg.mpr ham))
    (sq_nonneg y)]

private lemma perspective {v w : ℝ} (z Z : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    z ^ 2 / (2 * (1 + v)) - Z ^ 2 / (2 * (1 + w)) ≤
      z / (1 + v) * (z - Z) - z ^ 2 / (2 * (1 + v) ^ 2) * (v - w) := by
  have hi : 0 < 1 + v := by positivity
  have hj : 0 < 1 + w := by positivity
  field_simp
  linarith only [sq_nonneg ((1 + v) * Z - (1 + w) * z)]

private lemma p_increment (P : Parameters) {h m p u w a x y Y Z : ℝ}
    (hh : 0 ≤ h) (hm : 0 ≤ m) (hp : 0 ≤ p) (hu : u ≤ pBound P Ω p₀ε) (hw : 0 ≤ w)
    (he : p - u = h * (P.μ * p * (1 - (m + p) - P.η₁ * w) - P.lam * p + P.γ * m))
    (hy : y - Y = h * ((P.γ - P.μ * p) * a * x +
      (P.μ * (1 - m - 2 * p - P.η₁ * w) - P.lam) * y - P.μ * P.η₁ * p * Z)) :
    let b := P.c₂ * P.μ / P.γ
    p ≤ pBound P Ω p₀ε ∧
      P.c₂ / P.γ * (y ^ 2 / 2 - Y ^ 2 / 2) ≤ h * (P.c₂ * a * x * y -
        b * (p * a * x * y + m * y ^ 2) + b * (1 + P.η₁ * pBound P Ω p₀ε) * (y ^ 2 + Z ^ 2)) := by
  let A := pBound P Ω p₀ε
  have hμ := P.μ_pos
  have hη := P.η₁_pos
  have hγ := P.γ_pos
  have hlam := P.lam_pos
  have hA : p ≤ A := by
    by_contra! h
    have hbase : 1 - P.lam / P.μ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
    have htop := mul_le_mul_of_nonneg_left hbase hμ.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hμ.ne'] at htop
    have hcoef : P.μ * (1 - m - p - A - P.η₁ * w) - P.lam ≤ 0 := by
      linarith only [htop, mul_nonneg hμ.le hm, mul_nonneg hμ.le hp,
        mul_nonneg (mul_nonneg hμ.le hη.le) hw]
    have hreact := pReaction_nonpos_at_pBound P Ω p₀ε hm hw
    have hnon : P.μ * p * (1 - (m + p) - P.η₁ * w) - P.lam * p + P.γ * m ≤ 0 := by
      change P.μ * A * (1 - (m + A) - P.η₁ * w) - P.lam * A + P.γ * m ≤ 0 at hreact
      linarith only [hreact, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) hcoef]
    exact h.not_ge ((sub_nonpos.mp (he.trans_le (mul_nonpos_of_nonneg_of_nonpos hh hnon))).trans hu)
  refine ⟨hA, ?_⟩
  have hmix : -(p * Z * y) ≤ A * (y ^ 2 + Z ^ 2) := by
    have ht : -(Z * y) ≤ y ^ 2 + Z ^ 2 := by
      linarith only [sq_nonneg (Z + y), sq_nonneg Z, sq_nonneg y]
    linarith only [mul_le_mul_of_nonneg_left ht hp,
      mul_le_mul_of_nonneg_right hA (show 0 ≤ y ^ 2 + Z ^ 2 by positivity)]
  have hi : y ^ 2 / 2 - Y ^ 2 / 2 ≤ y * (y - Y) := by linarith only [sq_nonneg (y - Y)]
  rw [hy] at hi
  apply (mul_le_mul_of_nonneg_left hi (div_pos P.c₂_pos hγ).le).trans
  have hpos : 0 ≤ (P.μ * (2 * p + P.η₁ * w) + P.lam) * y ^ 2 + P.μ * Z ^ 2 := by positivity
  have hbound := add_nonneg hpos (mul_nonneg (mul_nonneg hμ.le hη.le) (sub_nonneg.mpr hmix))
  have hscale := mul_nonneg (mul_nonneg hh P.c₂_pos.le) hbound
  field_simp
  linarith only [hscale]

private lemma v_increment (P : Parameters) {h L δ m v u w a x z Y Z : ℝ}
    (hh : 0 ≤ h) (hm : 0 ≤ m) (hv : v ∈ Icc 0 L) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hδ : δ < P.c₁ / (2 * (1 + L)))
    (he : v - w = h * (-P.α * m * v - P.β * u * v + P.μv * v * (1 - v)))
    (hz : z - Z = h * (-P.α * v * a * x +
      (-P.α * m - P.β * u + P.μv * (1 - 2 * v)) * z - P.β * v * Y)) :
    P.c₁ / P.α * (z ^ 2 / (2 * (1 + v)) - Z ^ 2 / (2 * (1 + w))) ≤
      h * (-(P.c₁ * v / (1 + v)) * a * x * z - δ * m * z ^ 2 +
        P.c₁ / P.α * (P.μv + P.β) * (z ^ 2 + Y ^ 2)) := by
  have hv₀ := hv.1
  have hq : 0 < 1 + v := by positivity
  have hα := P.α_pos
  have hβ := P.β_pos
  have hμ := P.μv_pos
  have hi := perspective z Z hv₀ hw
  rw [hz, he] at hi
  have ht : z / (1 + v) * (-P.α * v * a * x +
        (-P.α * m - P.β * u + P.μv * (1 - 2 * v)) * z - P.β * v * Y) -
      z ^ 2 / (2 * (1 + v) ^ 2) * (-P.α * m * v - P.β * u * v + P.μv * v * (1 - v)) ≤
      -(P.α * v / (1 + v)) * a * x * z - P.α * m * z ^ 2 / (2 * (1 + v)) +
        P.μv * z ^ 2 - P.β * (v / (1 + v)) * Y * z := by
    have hpos : 0 ≤ (P.α * m + P.β * u * (2 + v) + P.μv * (7 * v + 5 * v ^ 2)) * z ^ 2 :=
      by positivity
    field_simp
    linarith only [hpos]
  have hmix : -(v / (1 + v) * Y * z) ≤ z ^ 2 + Y ^ 2 := by
    have hyz : -(Y * z) ≤ z ^ 2 + Y ^ 2 := by
      linarith only [sq_nonneg (Y + z), sq_nonneg Y, sq_nonneg z]
    have hfrac : v / (1 + v) ≤ 1 := (div_le_one hq).mpr (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hyz (div_nonneg hv₀ hq.le),
      mul_le_mul_of_nonneg_right hfrac (show 0 ≤ z ^ 2 + Y ^ 2 by positivity)]
  have htest : z ^ 2 / (2 * (1 + v)) - Z ^ 2 / (2 * (1 + w)) ≤
      h * (-(P.α * v / (1 + v)) * a * x * z - P.α * m * z ^ 2 / (2 * (1 + v)) +
        (P.μv + P.β) * (z ^ 2 + Y ^ 2)) := by
    have hrest := add_nonneg (mul_nonneg hμ.le (sq_nonneg Y))
      (mul_nonneg hβ.le (sub_nonneg.mpr hmix))
    linarith only [hi, mul_le_mul_of_nonneg_left ht hh, mul_nonneg hh hrest]
  have hc : δ ≤ P.c₁ / (2 * (1 + v)) := hδ.le.trans
    (div_le_div_of_nonneg_left P.c₁_pos.le (by positivity) (by linarith [hv.2]))
  apply (mul_le_mul_of_nonneg_left htest (div_pos P.c₁_pos hα).le).trans
  have heq : P.c₁ / P.α * (h * (-(P.α * v / (1 + v)) * a * x * z -
      P.α * m * z ^ 2 / (2 * (1 + v)) + (P.μv + P.β) * (z ^ 2 + Y ^ 2))) =
      h * (-(P.c₁ * v / (1 + v)) * a * x * z - P.c₁ / (2 * (1 + v)) * m * z ^ 2 +
        P.c₁ / P.α * (P.μv + P.β) * (z ^ 2 + Y ^ 2)) := by field_simp
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ h * m * z ^ 2 by positivity)]

/-- Suppose the diffusivity lower bound `d` is positive and `c₂ < 4γd/(μA²)` for
`A = pBound P Ω p₀ε`. There are positive constants `δ, C` independent of the step `h ≥ 0`
and cutoff `K > 0`. For `0 ≤ m ≤ K`, old values `0 ≤ u ≤ A`, `w ≥ 0`, new values `p ≥ 0`,
`0 ≤ v ≤ vBound Ω v₀ε`, and diffusivity `D ≥ d`, the implicit updates and their directional
identities imply the following estimate. The change in gradient energy plus `hδ` times the
weighted derivative squares is at most `h` times the flux paired with `x` plus `hC` times
the old and new proliferating and tissue derivative squares. -/
public theorem discrete_dissipation (P : Parameters) (Ω : Set (E n)) (p₀ε v₀ε : ℝ → E n → ℝ)
    {d : ℝ} (hd : 0 < d) (hc : P.c₂ < 4 * P.γ * d / (P.μ * pBound P Ω p₀ε ^ 2)) :
    ∃ δ > 0, ∃ C > 0, ∀ {h K m p v u w D x y z Y Z : ℝ},
      0 ≤ h → 0 < K → m ∈ Icc 0 K → 0 ≤ p → v ∈ Icc 0 (vBound Ω v₀ε) →
      u ∈ Icc 0 (pBound P Ω p₀ε) → 0 ≤ w → d ≤ D →
      let a := m * (1 - m / K)
      p - u = h * (P.μ * p * (1 - (m + p) - P.η₁ * w) - P.lam * p + P.γ * m) →
      v - w = h * (-P.α * m * v - P.β * u * v + P.μv * v * (1 - v)) →
      y - Y = h * ((P.γ - P.μ * p) * a * x +
        (P.μ * (1 - m - 2 * p - P.η₁ * w) - P.lam) * y - P.μ * P.η₁ * p * Z) →
      z - Z = h * (-P.α * v * a * x +
        (-P.α * m - P.β * u + P.μv * (1 - 2 * v)) * z - P.β * v * Y) →
      gradientEnergy P v y z - gradientEnergy P w Y Z +
        h * δ * (a * x ^ 2 + m * y ^ 2 + m * z ^ 2) ≤
      h * ((D * a * x - P.c₁ * v / (1 + v) * a * z + P.c₂ * a * y) * x +
        C * (y ^ 2 + z ^ 2 + Y ^ 2 + Z ^ 2)) := by
  let b := P.c₂ * P.μ / P.γ
  let B := b * (1 + P.η₁ * pBound P Ω p₀ε)
  let F := P.c₁ / P.α * (P.μv + P.β)
  have hb : 0 < b := div_pos (mul_pos P.c₂_pos P.μ_pos) P.γ_pos
  have hB : 0 < B := mul_pos hb (add_pos one_pos (mul_pos P.η₁_pos (pBound_pos P Ω p₀ε)))
  have hF : 0 < F := mul_pos (div_pos P.c₁_pos P.α_pos) (add_pos P.μv_pos P.β_pos)
  obtain ⟨δ, hδ, hδb, hδv, hgap⟩ := margin P (pBound_pos P Ω p₀ε)
    (zero_le_one.trans (one_le_vBound Ω v₀ε)) hd hc
  refine ⟨δ, hδ, B + F, add_pos hB hF, ?_⟩
  intro h K m p v u w D x y z Y Z hh hK hm hp hv hu hw hD a ep ev ey ez
  have ha : 0 ≤ a := mul_nonneg hm.1 (sub_nonneg.mpr ((div_le_one hK).mpr hm.2))
  have ham : a ≤ m := mul_le_of_le_one_right hm.1 (sub_le_self _ (div_nonneg hm.1 hK.le))
  obtain ⟨hpA, hy⟩ := p_increment P hh hm.1 hp hu.2 hw ep ey
  have hz := v_increment P hh hm.1 hv hu.1 hw hδv ev ez
  have hxy := coupled x y hb hδb hgap hD ha ham ⟨hp, hpA⟩
  have hrest : 0 ≤ h * (B * (z ^ 2 + Y ^ 2) + F * (y ^ 2 + Z ^ 2)) := by positivity
  unfold gradientEnergy
  dsimp only [B, F, b] at *
  linarith only [hy, hz, mul_le_mul_of_nonneg_left hxy hh, hrest]

end Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis
