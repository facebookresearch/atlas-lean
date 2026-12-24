/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.MultipleBlockholders
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Managerial and blockholder actions with multiple blockholders

The first stage of Edmans and Manso's model of `I` blockholders: the manager chooses his private
action `a` and each blockholder her public action `bᵢ`, and after every profile of public actions
the trading stage is its linear trading equilibrium for the conjectures `a` and the public actions
(`BlockholderModel.IsFirstStageEquilibrium`). In any first-stage equilibrium in which some
blockholder acts, `a = φ_a α I / (I + 1) - 1` and `∑ᵢ bᵢ = φ_b β / I - 1`; there is exactly one
symmetric equilibrium, with `bᵢ = φ_b β / I² - 1 / I`; and more blockholders raise `a` and lower
`∑ᵢ bᵢ` (`BlockholderModel.actions_of_isFirstStageEquilibrium`).

## Implementation notes

* **The objectives.** At the linear trading equilibrium of `kyle_trading_equilibrium`, the
  manager's objective is `α (μ + I / (I + 1) (v̄ - μ)) - a`, with `μ` the conjectured and `v̄` the
  actual mean firm value, and blockholder `i`'s is a constant trading profit plus `(β / I) v̄ - bᵢ`
  (`managerObjective_eq`, `blockholderObjective_eq`).
* **The first-order conditions.** Both objectives have the form `d log (1 + B + c) - c` in the
  player's own action `c`, up to a constant. A maximizer over `c ≥ 0` satisfies `1 + B + c = d`,
  provided `1 + B ≤ d` or the maximizer is positive (`eq_of_log_sub_le`,
  `eq_of_log_sub_le_of_pos`), by `log x ≤ x - 1`, with equality only at `x = 1`.
* **No equilibrium without intervention.** If no blockholder acts, `φ_b β / I - 1 > 0` is a
  profitable deviation: in a symmetric equilibrium every blockholder acts.

## References

* A. Edmans and G. Manso, "Governance Through Trading and Intervention: A Theory of Multiple
  Blockholders", *Rev. Financ. Stud.* 24(7) (2011) 2395–2428, numbering of the authors'
  manuscript marked as forthcoming in the journal (the version read): Section 2.2
  (Proposition 3, equations (7)–(14), and the discussion after its proof).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace Domains.Economics.Finance.BlockholderModel

-- `d log (1 + B + c) - c` is largest over `c ≥ 0` where `1 + B + c = d`, if `1 + B ≤ d`.
private theorem log_sub_le {d B c : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (hc : 0 ≤ c) {y : ℝ}
    (hy : 1 + B + y = d) :
    d * Real.log (1 + B + c) - c ≤ d * Real.log (1 + B + y) - y := by
  have h1 : 0 < 1 + B + c := by linarith
  have hx : 0 < (1 + B + c) / d := div_pos h1 hd
  have := Real.log_le_sub_one_of_pos hx
  rw [Real.log_div h1.ne' hd.ne'] at this
  rw [hy]
  have h2 : d * (Real.log (1 + B + c) - Real.log d) ≤ d * ((1 + B + c) / d - 1) :=
    mul_le_mul_of_nonneg_left this hd.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hd.ne', mul_one] at h2
  linarith

-- A maximizer of `d log (1 + B + c) - c` over `c ≥ 0` satisfies `1 + B + x = d`, if `1 + B ≤ d`.
private theorem eq_of_log_sub_le {d B x : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (hx : 0 ≤ x)
    (hBd : 1 + B ≤ d)
    (hmax : ∀ c, 0 ≤ c → d * Real.log (1 + B + c) - c ≤ d * Real.log (1 + B + x) - x) :
    1 + B + x = d := by
  have h := hmax (d - 1 - B) (by linarith)
  have e : 1 + B + (d - 1 - B) = d := by ring
  rw [e] at h
  have h1 : 0 < 1 + B + x := by linarith
  by_contra hne
  have hq : (1 + B + x) / d ≠ 1 := by
    intro h'
    exact hne (by rw [div_eq_one_iff_eq hd.ne'] at h'; exact h')
  have := Real.log_lt_sub_one_of_pos (div_pos h1 hd) hq
  rw [Real.log_div h1.ne' hd.ne'] at this
  have h2 : d * (Real.log (1 + B + x) - Real.log d) < d * ((1 + B + x) / d - 1) :=
    mul_lt_mul_of_pos_left this hd
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ hd.ne', mul_one] at h2
  linarith

-- A positive maximizer of `d log (1 + B + c) - c` over `c ≥ 0` satisfies `1 + B + x = d`.
private theorem eq_of_log_sub_le_of_pos {d B x : ℝ} (hd : 0 < d) (hB : 0 ≤ B) (hx : 0 < x)
    (hmax : ∀ c, 0 ≤ c → d * Real.log (1 + B + c) - c ≤ d * Real.log (1 + B + x) - x) :
    1 + B + x = d := by
  refine eq_of_log_sub_le hd hB hx.le ?_ hmax
  by_contra hlt
  rw [not_le] at hlt
  have h := hmax 0 le_rfl
  have h1 : 0 < 1 + B := by linarith
  have hq : (1 + B + x) / (1 + B) ≠ 1 := by
    intro h'
    rw [div_eq_one_iff_eq h1.ne'] at h'
    linarith
  have := Real.log_lt_sub_one_of_pos (div_pos (by linarith) h1) hq
  rw [Real.log_div (by linarith) h1.ne'] at this
  have e : (1 + B + x) / (1 + B) - 1 = x / (1 + B) := by field_simp; ring
  rw [e] at this
  have h2 : d * (Real.log (1 + B + x) - Real.log (1 + B)) < d * (x / (1 + B)) :=
    mul_lt_mul_of_pos_left this hd
  have h3 : d * (x / (1 + B)) < x := by
    rw [mul_div_assoc', div_lt_iff₀ h1]
    nlinarith
  simp only [add_zero, sub_zero] at h
  linarith

variable {m : BlockholderModel}

private theorem integrable_fst : Integrable (fun ω : ℝ × ℝ => ω.1) m.noiseLaw := by
  unfold noiseLaw
  exact IsGaussian.integrable_id.comp_fst _

private theorem integrable_snd : Integrable (fun ω : ℝ × ℝ => ω.2) m.noiseLaw := by
  unfold noiseLaw
  exact IsGaussian.integrable_id.comp_snd _

private theorem integral_fst : ∫ ω, ω.1 ∂m.noiseLaw = 0 := by
  unfold noiseLaw
  rw [integral_fun_fst (fun x : ℝ => x), integral_id_gaussianReal]
  simp

private theorem integral_snd : ∫ ω, ω.2 ∂m.noiseLaw = 0 := by
  unfold noiseLaw
  rw [integral_fun_snd (fun x : ℝ => x), integral_id_gaussianReal]
  simp

-- With the linear trading equilibrium for the conjectures `ah` and `b'` after every public `b'`,
-- the manager's objective at the action `a` is `α (μ + I / (I + 1) (v̄ - μ)) - a`, with `μ` and
-- `v̄` the mean firm value under the conjectures and under the actions.
private theorem managerObjective_eq {x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ}
    {P : (Fin m.I → ℝ≥0) → ℝ → ℝ} {ah : ℝ≥0}
    (htr : ∀ b', m.IsLinearTradingEquilibrium ah b' (x b') (P b')) (a : ℝ≥0)
    (b : Fin m.I → ℝ≥0) :
    m.managerObjective x P a b = m.α * (m.firmValue ah b 0 +
      m.I / (m.I + 1) * (m.firmValue a b 0 - m.firmValue ah b 0)) - a := by
  have hk := (m.kyle_trading_equilibrium ah b).1 (x b) (P b)
  obtain ⟨hx, hP⟩ := hk.1 (htr b)
  set μ := m.φa * Real.log (1 + ah) + m.φb * Real.log (1 + ∑ i, (b i : ℝ)) with hμ
  set lam := √(m.I : ℝ) / (m.I + 1) * (m.ση / m.σε) with hlam
  set γ := 1 / √(m.I : ℝ) * (m.σε / m.ση) with hγ
  have hI : (0 : ℝ) < m.I := by exact_mod_cast m.one_le_I
  have hsI : 0 < √(m.I : ℝ) := Real.sqrt_pos.mpr hI
  have hlg : lam * γ * (m.I + 1) = 1 := by
    simp only [lam, γ]
    field_simp [m.ση_pos.ne', m.σε_pos.ne']
  have hc : lam * m.I * γ = m.I / (m.I + 1) := by
    rw [eq_div_iff (by positivity)]
    linear_combination m.I * hlg
  have hfv0 : m.firmValue ah b 0 = μ := by simp only [firmValue, add_zero, μ]
  have hpt : ∀ ω : ℝ × ℝ, P b (∑ i, x b i (m.firmValue a b ω.1) + ω.2) =
      (μ + lam * m.I * γ * (m.firmValue a b 0 - μ)) + (lam * m.I * γ) * ω.1 + lam * ω.2 := by
    intro ω
    rw [hP]
    simp only [hx]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, firmValue_eq a b ω.1]
    ring
  have hint : ∀ C K L : ℝ, ∫ ω, (C + K * ω.1 + L * ω.2) ∂m.noiseLaw = C := by
    intro C K L
    have h1 : Integrable (fun ω : ℝ × ℝ => C + K * ω.1) m.noiseLaw :=
      (integrable_const C).add (integrable_fst.const_mul K)
    have h2 : Integrable (fun ω : ℝ × ℝ => L * ω.2) m.noiseLaw := integrable_snd.const_mul L
    have h3 : Integrable (fun ω : ℝ × ℝ => K * ω.1) m.noiseLaw := integrable_fst.const_mul K
    rw [integral_add h1 h2, integral_add (integrable_const C) h3, integral_const_mul,
      integral_const_mul, integral_fst, integral_snd]
    simp
  unfold managerObjective
  simp_rw [hpt]
  rw [hint, hfv0, hc]

-- With the linear trading equilibrium for the conjectures `a` and `b'` after every public `b'`,
-- blockholder `i`'s objective is her trading profit plus `(β / I) v̄`, less her cost, with `v̄`
-- the mean firm value.
private theorem blockholderObjective_eq {x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ}
    {P : (Fin m.I → ℝ≥0) → ℝ → ℝ} {a : ℝ≥0}
    (htr : ∀ b', m.IsLinearTradingEquilibrium a b' (x b') (P b')) (b : Fin m.I → ℝ≥0)
    (i : Fin m.I) :
    m.blockholderObjective x P a b i =
      m.ση * m.σε / (√(m.I : ℝ) * (m.I + 1)) + m.β / m.I * m.firmValue a b 0 - b i := by
  have hk := m.kyle_trading_equilibrium a b
  obtain ⟨hx, hP⟩ := (hk.1 (x b) (P b)).1 (htr b)
  have hxe : x b = fun _ v => 1 / √(m.I : ℝ) * (m.σε / m.ση) *
      (v - (m.φa * Real.log (1 + a) + m.φb * Real.log (1 + ∑ i, (b i : ℝ)))) := by
    funext j v; exact hx j v
  have hPe : P b = fun y => m.φa * Real.log (1 + a) + m.φb * Real.log (1 + ∑ i, (b i : ℝ)) +
      √(m.I : ℝ) / (m.I + 1) * (m.ση / m.σε) * y := by
    funext y; exact hP y
  have hpt : ∀ ω : ℝ × ℝ, m.β / m.I * m.firmValue a b ω.1 =
      m.β / m.I * m.firmValue a b 0 + m.β / m.I * ω.1 := fun ω => by
    rw [firmValue_eq a b ω.1]; ring
  have h3 : Integrable (fun ω : ℝ × ℝ => m.β / m.I * ω.1) m.noiseLaw :=
    integrable_fst.const_mul _
  unfold blockholderObjective
  rw [hxe, hPe, hk.2.1 i]
  simp_rw [hpt]
  rw [integral_add (integrable_const _) h3, integral_const, integral_const_mul, integral_fst]
  simp

variable (m) in
-- An equilibrium of the first stage, with the trading equilibrium: after every profile `b'` of
-- public actions, the trading stage `x b'`, `P b'` is the linear trading equilibrium for the
-- conjectures `a` and `b'`; the manager's action `a` maximizes his objective given `b`; and each
-- blockholder's action `b i` maximizes her objective given `a` and the other blockholders'
-- actions.
@[nolint docBlame]
def IsFirstStageEquilibrium (x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ)
    (P : (Fin m.I → ℝ≥0) → ℝ → ℝ) (a : ℝ≥0) (b : Fin m.I → ℝ≥0) : Prop :=
  (∀ b', m.IsLinearTradingEquilibrium a b' (x b') (P b')) ∧
    (∀ a' : ℝ≥0, m.managerObjective x P a' b ≤ m.managerObjective x P a b) ∧
    ∀ (i : Fin m.I) (c : ℝ≥0), m.blockholderObjective x P a (Function.update b i c) i ≤
      m.blockholderObjective x P a b i

-- The manager's gain from the action `a'` instead of `a`.
private theorem managerObjective_sub {x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ}
    {P : (Fin m.I → ℝ≥0) → ℝ → ℝ} {a : ℝ≥0}
    (htr : ∀ b', m.IsLinearTradingEquilibrium a b' (x b') (P b')) (a' : ℝ≥0)
    (b : Fin m.I → ℝ≥0) :
    m.managerObjective x P a' b - m.managerObjective x P a b =
      m.φa * m.α * m.I / (m.I + 1) * (Real.log (1 + a') - Real.log (1 + a)) - (a' - a) := by
  rw [managerObjective_eq htr, managerObjective_eq htr]
  simp only [firmValue]
  ring

-- The blocks of the other blockholders.
private theorem sum_update (b : Fin m.I → ℝ≥0) (i : Fin m.I) (c : ℝ≥0) :
    ∑ j, ((Function.update b i c j : ℝ≥0) : ℝ) = (c : ℝ) + (∑ j, (b j : ℝ) - b i) := by
  have h : (fun j => ((Function.update b i c j : ℝ≥0) : ℝ)) =
      Function.update (fun j => (b j : ℝ)) i (c : ℝ) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [h, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => (b j : ℝ))]
  ring

private theorem sum_sub_nonneg (b : Fin m.I → ℝ≥0) (i : Fin m.I) :
    0 ≤ ∑ j, (b j : ℝ) - b i := by
  rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => (b j : ℝ))]
  simp only [add_sub_cancel_left]
  exact Finset.sum_nonneg fun j _ => (b j).2

-- Blockholder `i`'s gain from the action `c` instead of `b i`.
private theorem blockholderObjective_sub {x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ}
    {P : (Fin m.I → ℝ≥0) → ℝ → ℝ} {a : ℝ≥0}
    (htr : ∀ b', m.IsLinearTradingEquilibrium a b' (x b') (P b')) (b : Fin m.I → ℝ≥0)
    (i : Fin m.I) (c : ℝ≥0) :
    m.blockholderObjective x P a (Function.update b i c) i - m.blockholderObjective x P a b i =
      m.φb * m.β / m.I * (Real.log (1 + (∑ j, (b j : ℝ) - b i) + c) -
        Real.log (1 + (∑ j, (b j : ℝ) - b i) + b i)) - (c - b i) := by
  rw [blockholderObjective_eq htr, blockholderObjective_eq htr]
  simp only [firmValue, Function.update_self, sum_update]
  have e : 1 + (∑ j, (b j : ℝ) - b i) + b i = 1 + ∑ j, (b j : ℝ) := by ring
  rw [e]
  ring_nf

-- The manager's action in any first-stage equilibrium.
private theorem manager_eq {x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ}
    {P : (Fin m.I → ℝ≥0) → ℝ → ℝ} {a : ℝ≥0} {b : Fin m.I → ℝ≥0}
    (h : m.IsFirstStageEquilibrium x P a b) :
    (a : ℝ) = m.φa * m.α * m.I / (m.I + 1) - 1 := by
  have hd := m.one_lt_manager
  have hmax : ∀ c, 0 ≤ c → m.φa * m.α * m.I / (m.I + 1) * Real.log (1 + 0 + c) - c ≤
      m.φa * m.α * m.I / (m.I + 1) * Real.log (1 + 0 + a) - a := by
    intro c hc
    have h1 := h.2.1 ⟨c, hc⟩
    have h2 : m.managerObjective x P ⟨c, hc⟩ b - m.managerObjective x P a b =
        m.φa * m.α * m.I / (m.I + 1) * (Real.log (1 + c) - Real.log (1 + a)) - (c - a) :=
      managerObjective_sub h.1 ⟨c, hc⟩ b
    simp only [add_zero]
    nlinarith
  have := eq_of_log_sub_le (by linarith) le_rfl a.coe_nonneg (by linarith) hmax
  linarith

-- The combined blockholder action in any first-stage equilibrium in which blockholder `i` acts.
private theorem sum_eq {x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ}
    {P : (Fin m.I → ℝ≥0) → ℝ → ℝ} {a : ℝ≥0} {b : Fin m.I → ℝ≥0}
    (h : m.IsFirstStageEquilibrium x P a b) {i : Fin m.I} (hi : 0 < b i) :
    ∑ j, (b j : ℝ) = m.φb * m.β / m.I - 1 := by
  have hd := m.one_lt_blockholders
  have hmax : ∀ c, 0 ≤ c → m.φb * m.β / m.I * Real.log (1 + (∑ j, (b j : ℝ) - b i) + c) - c ≤
      m.φb * m.β / m.I * Real.log (1 + (∑ j, (b j : ℝ) - b i) + b i) - b i := by
    intro c hc
    have h1 := h.2.2 i ⟨c, hc⟩
    have h2 : m.blockholderObjective x P a (Function.update b i ⟨c, hc⟩) i -
        m.blockholderObjective x P a b i =
        m.φb * m.β / m.I * (Real.log (1 + (∑ j, (b j : ℝ) - b i) + c) -
          Real.log (1 + (∑ j, (b j : ℝ) - b i) + b i)) - (c - b i) :=
      blockholderObjective_sub h.1 b i ⟨c, hc⟩
    nlinarith
  have := eq_of_log_sub_le_of_pos (by linarith) (sum_sub_nonneg b i) (NNReal.coe_pos.mpr hi)
    hmax
  linarith

-- The symmetric first-stage equilibrium.
private theorem exists_symmetric :
    ∃ (x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ) (P : (Fin m.I → ℝ≥0) → ℝ → ℝ) (a : ℝ≥0)
      (b : Fin m.I → ℝ≥0), m.IsFirstStageEquilibrium x P a b ∧
        ∀ i, (b i : ℝ) = m.φb * m.β / m.I ^ 2 - 1 / m.I := by
  have hI : (0 : ℝ) < m.I := by exact_mod_cast m.one_le_I
  have hdm := m.one_lt_manager
  have hdb := m.one_lt_blockholders
  have hbf : m.φb * m.β / m.I ^ 2 - 1 / m.I = (m.φb * m.β / m.I - 1) / m.I := by
    field_simp
  have hbpos : 0 ≤ m.φb * m.β / m.I ^ 2 - 1 / m.I := by
    rw [hbf]
    exact div_nonneg (by linarith) hI.le
  let a : ℝ≥0 := ⟨m.φa * m.α * m.I / (m.I + 1) - 1, by linarith⟩
  let b : Fin m.I → ℝ≥0 := fun _ => ⟨m.φb * m.β / m.I ^ 2 - 1 / m.I, hbpos⟩
  let μ : (Fin m.I → ℝ≥0) → ℝ := fun b' =>
    m.φa * Real.log (1 + a) + m.φb * Real.log (1 + ∑ i, (b' i : ℝ))
  let lam := √(m.I : ℝ) / (m.I + 1) * (m.ση / m.σε)
  let γ := 1 / √(m.I : ℝ) * (m.σε / m.ση)
  let x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ := fun b' _ v => γ * (v - μ b')
  let P : (Fin m.I → ℝ≥0) → ℝ → ℝ := fun b' y => μ b' + lam * y
  have htr : ∀ b', m.IsLinearTradingEquilibrium a b' (x b') (P b') := fun b' =>
    ((m.kyle_trading_equilibrium a b').1 (x b') (P b')).2 ⟨fun _ _ => rfl, fun _ => rfl⟩
  have hb : ∀ j, (b j : ℝ) = m.φb * m.β / m.I ^ 2 - 1 / m.I := fun _ => rfl
  have ha : (a : ℝ) = m.φa * m.α * m.I / (m.I + 1) - 1 := rfl
  have hsum : ∑ j, (b j : ℝ) = m.φb * m.β / m.I - 1 := by
    simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hbf]
    field_simp
  refine ⟨x, P, a, b, ⟨htr, fun a' => ?_, fun i c => ?_⟩, fun _ => rfl⟩
  · have h := managerObjective_sub htr a' b
    have h1 : 1 + 0 + (a : ℝ) = m.φa * m.α * m.I / (m.I + 1) := by rw [ha]; ring
    have := log_sub_le (by linarith) le_rfl a'.coe_nonneg h1
    simp only [add_zero] at this
    nlinarith
  · have h := blockholderObjective_sub htr b i c
    have h1 : 1 + (∑ j, (b j : ℝ) - b i) + b i = m.φb * m.β / m.I := by linarith
    have := log_sub_le (by linarith) (sum_sub_nonneg b i) c.coe_nonneg h1
    nlinarith

-- Every blockholder acts in a symmetric first-stage equilibrium, with the action
-- `φ_b β / I² - 1 / I`.
private theorem symmetric_eq {x : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ}
    {P : (Fin m.I → ℝ≥0) → ℝ → ℝ} {a : ℝ≥0} {b : Fin m.I → ℝ≥0}
    (h : m.IsFirstStageEquilibrium x P a b) (hs : ∀ i j, b i = b j) (i : Fin m.I) :
    (b i : ℝ) = m.φb * m.β / m.I ^ 2 - 1 / m.I := by
  have hI : (0 : ℝ) < m.I := by exact_mod_cast m.one_le_I
  have hdb := m.one_lt_blockholders
  set d := m.φb * m.β / m.I with hd
  have hsum : ∑ j, (b j : ℝ) = m.I * b i := by
    rw [Finset.sum_congr rfl fun j _ => congrArg (fun t : ℝ≥0 => (t : ℝ)) (hs j i),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpos : 0 < b i := by
    by_contra h0
    have hz : (b i : ℝ) = 0 := by
      have : b i = 0 := le_antisymm (not_lt.1 h0) zero_le
      rw [this]; rfl
    have h1 := h.2.2 i ⟨d - 1, by linarith⟩
    have h2 : m.blockholderObjective x P a (Function.update b i ⟨d - 1, by linarith⟩) i -
        m.blockholderObjective x P a b i =
        d * (Real.log (1 + (∑ j, (b j : ℝ) - b i) + (d - 1)) -
          Real.log (1 + (∑ j, (b j : ℝ) - b i) + b i)) - ((d - 1) - b i) :=
      blockholderObjective_sub h.1 b i ⟨d - 1, by linarith⟩
    rw [hsum, hz] at h2
    simp only [mul_zero, sub_zero, add_zero, Real.log_one] at h2
    have e : 1 + (d - 1) = d := by ring
    rw [e] at h2
    have hl := Real.log_lt_sub_one_of_pos (x := 1 / d) (by positivity)
      (by rw [ne_eq, div_eq_one_iff_eq (by linarith)]; linarith)
    rw [Real.log_div one_ne_zero (by linarith), Real.log_one, zero_sub] at hl
    have h3 : d * Real.log d > d - 1 := by
      have := mul_lt_mul_of_pos_left hl (by linarith : (0 : ℝ) < d)
      rw [mul_sub, mul_one_div_cancel (by linarith), mul_one, mul_neg] at this
      linarith
    linarith
  have := sum_eq h hpos
  rw [hsum] at this
  have hb : (b i : ℝ) = (m.φb * m.β / m.I - 1) / m.I := by
    rw [eq_div_iff hI.ne']
    linarith
  rw [hb]
  field_simp

-- Two symmetric first-stage equilibria coincide.
private theorem symmetric_unique {x x' : (Fin m.I → ℝ≥0) → Fin m.I → ℝ → ℝ}
    {P P' : (Fin m.I → ℝ≥0) → ℝ → ℝ} {a a' : ℝ≥0} {b b' : Fin m.I → ℝ≥0}
    (h : m.IsFirstStageEquilibrium x P a b) (hs : ∀ i j, b i = b j)
    (h' : m.IsFirstStageEquilibrium x' P' a' b') (hs' : ∀ i j, b' i = b' j) :
    x = x' ∧ P = P' ∧ a = a' ∧ b = b' := by
  have ha : a = a' := NNReal.eq (by rw [manager_eq h, manager_eq h'])
  subst ha
  refine ⟨?_, ?_, rfl, funext fun i => NNReal.eq (by rw [symmetric_eq h hs, symmetric_eq h' hs'])⟩
  · funext c i v
    rw [(((m.kyle_trading_equilibrium a c).1 (x c) (P c)).1 (h.1 c)).1 i v,
      (((m.kyle_trading_equilibrium a c).1 (x' c) (P' c)).1 (h'.1 c)).1 i v]
  · funext c y
    rw [(((m.kyle_trading_equilibrium a c).1 (x c) (P c)).1 (h.1 c)).2 y,
      (((m.kyle_trading_equilibrium a c).1 (x' c) (P' c)).1 (h'.1 c)).2 y]

/-- **Managerial and blockholder actions with multiple blockholders.** In the Edmans–Manso model
with $I \ge 1$ blockholders, the manager holds the stake $\alpha$ and each blockholder the stake
$\beta / I$, with $\alpha + \beta < 1$. The manager's private action $a \ge 0$ and the blockholders'
public actions $b_1, \dots, b_I \ge 0$ give firm value
$\tilde v = \varphi_a \log(1 + a) + \varphi_b \log(1 + \sum_i b_i) + \tilde\eta$, with
$\varphi_a, \varphi_b > 0$, $\varphi_a \alpha I / (I + 1) > 1$, $\varphi_b \beta / I > 1$ and
$\tilde\eta \sim N(0, \sigma_\eta^2)$, where $\sigma_\eta > 0$. In the trading stage blockholder $i$
orders $x_i(\tilde v)$, noise traders order $\tilde\varepsilon \sim N(0, \sigma_\varepsilon^2)$,
where $\sigma_\varepsilon > 0$, independent of $\tilde\eta$, and the price is
$\tilde p = P(\sum_i x_i(\tilde v) + \tilde\varepsilon)$. An equilibrium of the first stage, with
the trading equilibrium, consists of actions $a$ and $b_1, \dots, b_I$ and, after every profile $b'$
of public actions, orders and a pricing rule that form the linear trading equilibrium for the
conjectures $a$ and $b'$ (affine orders and pricing rule, each order maximizing the blockholder's
expected trading profit at every firm value, and the price equal to the conditional expectation of
firm value given the order flow when the actions are $a$ and $b'$), such that $a$ maximizes the
manager's objective $\alpha E[\tilde p] - a$ given $b$, and each $b_i$ maximizes blockholder $i$'s
objective $E[x_i(\tilde v)(\tilde v - \tilde p)] + E[(\beta / I) \tilde v] - b_i$ given $a$ and the
other blockholders' actions. Then:

* in any equilibrium of the first stage in which some blockholder acts, $b_i > 0$ for some $i$,
  the manager's action is $a = \varphi_a \alpha I / (I + 1) - 1$ and the combined blockholder
  action is $\sum_i b_i = \varphi_b \beta / I - 1$;
* there is exactly one equilibrium of the first stage, with the trading equilibrium, in which all
  blockholders take the same action, and in it $b_i = \varphi_b \beta / I^2 - 1 / I$ for every
  $i$;
* if a second such model has the same $\alpha$, $\beta$, $\varphi_a$ and $\varphi_b$ but
  $I' > I$ blockholders, then in any equilibria of the first stage of the two models in which
  some blockholder acts, the manager's action is larger and the combined blockholder action
  smaller in the model with $I'$ blockholders.

The result does not use the condition $\alpha + \beta < 1$, which is part of the model.

Source: A. Edmans and G. Manso, *Rev. Financ. Stud.* 24(7) (2011) 2395–2428, numbering of the
authors' manuscript marked as forthcoming in the journal (the version read): Section 2.2
(Proposition 3, equations (7)–(9), its proof and the discussion after it). -/
theorem actions_of_isFirstStageEquilibrium :
    (∀ x P a b, m.IsFirstStageEquilibrium x P a b → (∃ i, 0 < b i) →
        (a : ℝ) = m.φa * m.α * m.I / (m.I + 1) - 1 ∧ ∑ i, (b i : ℝ) = m.φb * m.β / m.I - 1) ∧
      (∃ x P a b, m.IsFirstStageEquilibrium x P a b ∧
        ∀ i, (b i : ℝ) = m.φb * m.β / m.I ^ 2 - 1 / m.I) ∧
      (∀ x P a b x' P' a' b', m.IsFirstStageEquilibrium x P a b → (∀ i j, b i = b j) →
        m.IsFirstStageEquilibrium x' P' a' b' → (∀ i j, b' i = b' j) →
          x = x' ∧ P = P' ∧ a = a' ∧ b = b') ∧
      ∀ m' : BlockholderModel, m'.α = m.α → m'.β = m.β → m'.φa = m.φa → m'.φb = m.φb →
        m.I < m'.I → ∀ x P a b x' P' a' b', m.IsFirstStageEquilibrium x P a b →
          (∃ i, 0 < b i) → m'.IsFirstStageEquilibrium x' P' a' b' → (∃ i, 0 < b' i) →
            (a : ℝ) < a' ∧ ∑ i, (b' i : ℝ) < ∑ i, (b i : ℝ) := by
  refine ⟨fun x P a b h ⟨i, hi⟩ => ⟨manager_eq h, sum_eq h hi⟩, exists_symmetric,
    fun x P a b x' P' a' b' h hs h' hs' => symmetric_unique h hs h' hs', ?_⟩
  intro m' hα hβ hφa hφb hII x P a b x' P' a' b' h ⟨i, hi⟩ h' ⟨i', hi'⟩
  have hI : (0 : ℝ) < m.I := by exact_mod_cast m.one_le_I
  have hII' : (m.I : ℝ) < m'.I := by exact_mod_cast hII
  have hαp := m.α_pos
  have hβp := m.β_pos
  have hφa0 := m.φa_pos
  have hφb0 := m.φb_pos
  rw [manager_eq h, manager_eq h', sum_eq h hi, sum_eq h' hi', hα, hβ, hφa, hφb]
  constructor
  · have : (m.I : ℝ) / (m.I + 1) < m'.I / (m'.I + 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hp : 0 < m.φa * m.α := mul_pos hφa0 hαp
    have e1 : m.φa * m.α * m.I / (m.I + 1) = m.φa * m.α * (m.I / (m.I + 1)) := by ring
    have e2 : m.φa * m.α * m'.I / (m'.I + 1) = m.φa * m.α * (m'.I / (m'.I + 1)) := by ring
    rw [e1, e2]
    nlinarith
  · have : m.φb * m.β / m'.I < m.φb * m.β / m.I :=
      div_lt_div_of_pos_left (mul_pos hφb0 hβp) hI hII'
    linarith

end Domains.Economics.Finance.BlockholderModel
