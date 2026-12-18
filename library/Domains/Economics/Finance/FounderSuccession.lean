/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Founder's choice between family and professional management

The founder chooses management, the retained share and (if hiring) a nonnegative wage at date 0.
The professional owns no shares and accepts at date 1 if paid at least his net outside utility,
including private benefits after monitoring. The founder chooses monitoring at date 2 based on
his retained block alone, not the proceeds of the earlier sale. At date 3 the controlling party
allocates revenues. The model compares the founder's welfare across feasible date-0 offers,
including fair sale proceeds paid by dispersed risk-neutral investors. No date-0 optimum or
tie-breaking rule is imposed.

## References

Mike Burkart, Fausto Panunzi and Andrei Shleifer, *Family Firms*, Journal of Finance 58(5)
(2003), 2167–2201, [doi:10.1111/1540-6261.00601](https://doi.org/10.1111/1540-6261.00601).
See §I (Figure 1 and Assumption 1) and §II.A–B (Lemma 1, the date-1 participation constraint,
the date-2 monitoring rule and Assumption 2) in the authors' accepted manuscript. The wage
restriction is explicit in the Appendix (proof of Lemma 2, p. 49); see also §II.B, p. 17.
-/

@[expose] public section

open Set

namespace Domains.Economics.Finance

/-- **Founder's choice between family and professional management.** On a date-0 offer the
founder retains `α ∈ [0, 1]` and sells `1 - α` at fair value to dispersed risk-neutral investors.
`none` keeps management in the family; `some w` hires a professional with wage `w * vM` and
no shares, with `w ≥ 0`. Professional revenue `vM` and the monitoring cost coefficient `k`
are positive. `vF` is family revenue, `B` is the family's amenity, and `c` is the manager's
outside utility net of his amenity. The family's outside option is normalized to zero. Assume
`vM - c > vF`, `vM / k + c / vM < 1`,
and a legal diversion cap `cap ∈ [0, 1]` (a smaller cap gives stronger protection).

At date 3, `φ ∈ [0, cap]` is the gross fraction diverted. For a family outcome, require `0 < vF`
so that the family's retained dividends plus private benefits increase with `φ` when `α < 1`.
With no date-1 acceptance or date-2 monitoring (`m = 0`), the family diverts at the cap if `α < 1`
and can choose any eligible `φ` if `α = 1`. Its welfare is
`V = α * (1 - φ) * vF + φ * vF + (1 - α) * (1 - φ) * vF + B`:
retained dividends, private benefits, sale proceeds and the family amenity, respectively.
For `some w`, the professional chooses `φ = cap`, monitoring is `m = min cap (α * vM / k)`,
and participation requires `c ≤ (w + φ - m) * vM`, including equality. The founder's
welfare is `V = α * (1 - w - φ + m) * vM + (1 - α) * (1 - w - φ + m) * vM - k * m ^ 2 / 2`:
retained dividends plus sale proceeds, net of monitoring cost, with no family amenity or
private benefits. No date-0 optimum is asserted.

See Burkart, Panunzi and Shleifer, *Family Firms* (2003), §I (Figure 1 and Assumption 1) and
§II.A–B (Lemma 1, participation, monitoring and Assumption 2), accepted manuscript. -/
def FounderSuccessionOutcome (vF vM B c k cap : ℝ) (wageRate : Option ℝ)
    (α φ m V : ℝ) : Prop :=
  0 < vM ∧ 0 < k ∧ vF < vM - c ∧ vM / k + c / vM < 1 ∧
    cap ∈ Icc 0 1 ∧ α ∈ Icc 0 1 ∧ φ ∈ Icc 0 cap ∧
    match wageRate with
    | none =>
      0 < vF ∧ (α < 1 → φ = cap) ∧ m = 0 ∧
        V = α * (1 - φ) * vF + φ * vF + (1 - α) * (1 - φ) * vF + B
    | some w =>
      0 ≤ w ∧ φ = cap ∧ m = min cap (α * vM / k) ∧ c ≤ (w + φ - m) * vM ∧
        V = α * (1 - w - φ + m) * vM + (1 - α) * (1 - w - φ + m) * vM - k * m ^ 2 / 2

variable {vF vM B c k cap α φ m V w : ℝ}

/-- **Feasible family outcomes.** Assume `vM, k > 0`, `vF < vM - c`,
`vM / k + c / vM < 1`, and cap and retained stake in `[0, 1]`. A family outcome requires `0 < vF`
so that diversion raises the family's date-3 payoff whenever `α < 1`. Diversion is then the cap
unless `α = 1`, in which case any `φ ∈ [0, cap]` is allowed. There is no monitoring and the
founder's welfare is `vF + B`, because the price of the sold shares offsets the change in
dividends. -/
theorem founderSuccessionOutcome_none_iff (hvM : 0 < vM) (hk : 0 < k)
    (hrev : vF < vM - c) (hcost : vM / k + c / vM < 1)
    (hcap : cap ∈ Icc 0 1) (hα : α ∈ Icc 0 1) :
    FounderSuccessionOutcome vF vM B c k cap none α φ m V ↔
      φ ∈ Icc 0 cap ∧ 0 < vF ∧ (α = 1 ∨ φ = cap) ∧ m = 0 ∧ V = vF + B := by
  have hpay : α * (1 - φ) * vF + φ * vF + (1 - α) * (1 - φ) * vF + B = vF + B := by
    ring
  have hchoice : (α < 1 → φ = cap) ↔ α = 1 ∨ φ = cap := by
    constructor
    · intro h
      rcases lt_or_eq_of_le hα.2 with hlt | heq
      · exact Or.inr (h hlt)
      · exact Or.inl heq
    · rintro (rfl | h) hlt
      · exact (lt_irrefl _ hlt).elim
      · exact h
  simp [FounderSuccessionOutcome, hvM, hk, hrev, hcost, hcap, hα, hpay, hchoice]

/-- **Feasible professional outcomes.** Assume `vM, k > 0`, `vF < vM - c`,
`vM / k + c / vM < 1`, and cap and retained stake in `[0, 1]`. A professional outcome is
feasible exactly when `0 ≤ w`, `φ = cap`, `m = min cap (α * vM / k)`,
`c ≤ (w + cap - m) * vM`, and `V = (1 - w - cap + m) * vM - k * m ^ 2 / 2`. -/
theorem founderSuccessionOutcome_some_iff (hvM : 0 < vM) (hk : 0 < k)
    (hrev : vF < vM - c) (hcost : vM / k + c / vM < 1)
    (hcap : cap ∈ Icc 0 1) (hα : α ∈ Icc 0 1) :
    FounderSuccessionOutcome vF vM B c k cap (some w) α φ m V ↔
      0 ≤ w ∧ φ = cap ∧ m = min cap (α * vM / k) ∧ c ≤ (w + cap - m) * vM ∧
        V = (1 - w - cap + m) * vM - k * m ^ 2 / 2 := by
  have hpay (x : ℝ) :
      α * (1 - w - x + m) * vM + (1 - α) * (1 - w - x + m) * vM =
        (1 - w - x + m) * vM := by ring
  simp only [FounderSuccessionOutcome, hvM, hk, hrev, hcost, hcap, hα, true_and, hpay]
  constructor
  · rintro ⟨_, hw, rfl, hm, hc, hV⟩
    exact ⟨hw, rfl, hm, hc, hV⟩
  · rintro ⟨hw, rfl, hm, hc, hV⟩
    exact ⟨⟨hcap.1, le_rfl⟩, hw, rfl, hm, hc, hV⟩

/-- **Optimal date-2 monitoring.** In a feasible professional outcome, `m` maximizes
`α * (1 - w - cap + min t cap) * vM - k * t ^ 2 / 2` over `t ∈ [0, 1]`, and `m ∈ [0, cap]`.
The objective counts only the founder's retained dividends net of monitoring cost, not the
proceeds of the earlier share sale. -/
theorem FounderSuccessionOutcome.isMaxOn_monitoring
    (h : FounderSuccessionOutcome vF vM B c k cap (some w) α φ m V) :
    IsMaxOn (fun t : ℝ ↦ α * (1 - w - cap + min t cap) * vM - k * t ^ 2 / 2)
      (Icc 0 1) m ∧ m ∈ Icc 0 cap := by
  have hparams := h
  obtain ⟨hvM, hk, hrev, hcost, hcap, hα, _, _⟩ := hparams
  obtain ⟨_, _, hm, _, _⟩ :=
    (founderSuccessionOutcome_some_iff hvM hk hrev hcost hcap hα).mp h
  let center := α * vM / k
  have hm' : m = min cap center := hm
  have hm_cap : m ≤ cap := hm'.trans_le (min_le_left _ _)
  have hm₀ : 0 ≤ m := hm' ▸ le_min hcap.1 (div_nonneg (mul_nonneg hα.1 hvM.le) hk.le)
  refine ⟨?_, ⟨hm₀, hm_cap⟩⟩
  intro t ht
  change α * (1 - w - cap + min t cap) * vM - k * t ^ 2 / 2 ≤
    α * (1 - w - cap + min m cap) * vM - k * m ^ 2 / 2
  rw [min_eq_left hm_cap]
  let s := min t cap
  have hs₀ : 0 ≤ s := le_min ht.1 hcap.1
  have hst : s ≤ t := min_le_left _ _
  have hs_cap : s ≤ cap := min_le_right _ _
  have hnear : (m - center) ^ 2 ≤ (s - center) ^ 2 := by
    rcases le_total cap center with hle | hle
    · rw [hm', min_eq_left hle, ← neg_sub center cap, ← neg_sub center s, neg_sq, neg_sq]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hle) (sub_le_sub_left hs_cap _) _
    · rw [hm', min_eq_right hle, sub_self, zero_pow (by decide)]
      exact sq_nonneg _
  have hquad (x : ℝ) : α * (1 - w - cap + x) * vM - k * x ^ 2 / 2 =
      α * (1 - w - cap) * vM + k * center ^ 2 / 2 - k * (x - center) ^ 2 / 2 := by
    dsimp [center]
    field_simp [hk.ne']
    ring
  calc
    _ ≤ α * (1 - w - cap + s) * vM - k * s ^ 2 / 2 := by
      have hsq := pow_le_pow_left₀ hs₀ hst 2
      linarith only [mul_le_mul_of_nonneg_left hsq hk.le]
    _ ≤ _ := by
      rw [hquad s, hquad m]
      linarith only [mul_le_mul_of_nonneg_left hnear hk.le]

end Domains.Economics.Finance
