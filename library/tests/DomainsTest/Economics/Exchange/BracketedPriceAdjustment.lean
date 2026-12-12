/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Exchange.BracketedPriceAdjustment
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Filter Topology
open MathlibExt.Economics

namespace MathlibExtTest.Economics.Exchange.BracketedPriceAdjustment

/-! ## An analytic two-consumer economy with genuine optimal demands

Both consumers have utility `y₀ y₁` on the nonnegative orthant; consumer `0` owns one unit of
good `0`, consumer `1` one unit of good `1`. At prices `(q, 1)` with `q > 0` and wealth `w ≥ 0` the
bundle `(w/(2q), w/2)` is utility maximizing. For `q > 0` the first good's excess demand is
`1/(2q) - 1/2`, which is positive at `q = 1/2`, negative at `q = 2`, and vanishes only at
`q = 1`. -/

/-- The utility `y₀ y₁`. -/
def prodUtility (y : Fin 2 → ℝ) : ℝ := y 0 * y 1

/-- The bundle `(w/(2q), w/2)`. For `q > 0` it spends half of the wealth `w` on each good at
prices `(q, 1)` (`dotProduct_halfDemand`); for `q > 0` and `w ≥ 0` it is utility maximizing
(`isMarshallianDemand_halfDemand`). -/
noncomputable def halfDemand (q w : ℝ) : Fin 2 → ℝ := ![w / (2 * q), w / 2]

theorem dotProduct_halfDemand {q : ℝ} (hq : 0 < q) (w : ℝ) :
    normalizedPrice q ⬝ᵥ halfDemand q w = w := by
  rw [normalizedPrice_dotProduct]
  simp only [halfDemand, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- For `q > 0` and `w ≥ 0`, `(w/(2q), w/2)` maximizes `y₀ y₁` over nonnegative bundles with
`q y₀ + y₁ ≤ w`. -/
theorem isMarshallianDemand_halfDemand {q w : ℝ} (hq : 0 < q) (hw : 0 ≤ w) :
    _root_.Economics.Consumer.IsMarshallianDemand prodUtility {z | 0 ≤ z} (normalizedPrice q) w
      (halfDemand q w) := by
  refine ⟨⟨?_, (dotProduct_halfDemand hq w).le⟩, ?_⟩
  · intro l
    fin_cases l
    · show 0 ≤ w / (2 * q)
      positivity
    · show 0 ≤ w / 2
      positivity
  · rintro y ⟨hy, hyw⟩
    have hy0 : 0 ≤ y 0 := hy 0
    have hy1 : 0 ≤ y 1 := hy 1
    rw [normalizedPrice_dotProduct] at hyw
    simp only [prodUtility, halfDemand, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show w / (2 * q) * (w / 2) = (w ^ 2 / 4) / q by field_simp; ring, le_div_iff₀ hq]
    have hs : 0 ≤ q * y 0 + y 1 := by positivity
    nlinarith [sq_nonneg (q * y 0 - y 1), mul_le_mul hyw hyw hs hw]

/-- Consumer `i` owns one unit of good `i`; both have utility `y₀ y₁`. -/
def econ : ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := ![![1, 0], ![0, 1]]
  utility := fun _ => prodUtility

/-- The selection at relative price `q`, with endowment wealth `q e₀ + e₁`; it is optimal for
every `q > 0` (`sel_opt`). -/
noncomputable def sel (q : ℝ) (i : Fin 2) : Fin 2 → ℝ :=
  halfDemand q (q * econ.endowment i 0 + econ.endowment i 1)

theorem wealth_eq (q : ℝ) (i : Fin 2) :
    normalizedPrice q ⬝ᵥ econ.endowment i = q * econ.endowment i 0 + econ.endowment i 1 :=
  normalizedPrice_dotProduct q _

theorem sel_opt {q : ℝ} (hq : 0 < q) (i : Fin 2) :
    _root_.Economics.Consumer.IsMarshallianDemand (econ.utility i) {z | 0 ≤ z}
      (normalizedPrice q) (normalizedPrice q ⬝ᵥ econ.endowment i) (sel q i) := by
  rw [wealth_eq]
  apply isMarshallianDemand_halfDemand hq
  fin_cases i
  · norm_num [econ]
    exact hq.le
  · norm_num [econ]

theorem sel_exhaust {q : ℝ} (hq : 0 < q) (i : Fin 2) :
    normalizedPrice q ⬝ᵥ sel q i = normalizedPrice q ⬝ᵥ econ.endowment i := by
  rw [wealth_eq, sel, dotProduct_halfDemand hq]

/-- First-good excess demand of the selection: `1/(2q) - 1/2` at every relative price `q > 0`. -/
theorem excess_eq {q : ℝ} (hq : 0 < q) :
    ∑ i, (sel q i 0 - econ.endowment i 0) = 1 / (2 * q) - 1 / 2 := by
  simp only [Fin.sum_univ_two, sel, halfDemand, econ, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

theorem sel_continuousOn (i : Fin 2) : ContinuousOn (fun q => sel q i) (Set.Ioi 0) := by
  rw [continuousOn_pi]
  intro l
  fin_cases l
  · change ContinuousOn
      (fun q : ℝ => (q * econ.endowment i 0 + econ.endowment i 1) / (2 * q)) (Set.Ioi 0)
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => by
      have : (0 : ℝ) < q := hq
      positivity
  · change ContinuousOn (fun q : ℝ => (q * econ.endowment i 0 + econ.endowment i 1) / 2)
      (Set.Ioi 0)
    fun_prop

theorem excess_continuousOn :
    ContinuousOn (fun q => ∑ i, (sel q i 0 - econ.endowment i 0)) (Set.Icc (1 / 2) 2) := by
  apply continuousOn_finsetSum
  intro i _
  have hsub : Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ioi 0 := fun q hq =>
    show (0 : ℝ) < q from lt_of_lt_of_le (by norm_num) hq.1
  exact (((continuous_apply 0).comp_continuousOn (sel_continuousOn i)).mono hsub).sub
    continuousOn_const

/-- **Exercise.** Every bisection run on `[1/2, 2]` converges to the relative price `1`, with
error at most `(3/2)/2^(n+1)` after `n` steps, and `((1, 1), x(1))` is a Walrasian equilibrium in
which both goods clear. -/
theorem econ_bisection (u v : ℕ → ℝ)
    (huv : MetaMathlibExt.IsBisectionSequence
      (fun q => -∑ i, (sel q i 0 - econ.endowment i 0)) (1 / 2) 2 u v) :
    econ.IsWalrasianEquilibrium (normalizedPrice 1) (sel 1) ∧
      ∑ i, sel 1 i = ∑ i, econ.endowment i ∧
      Tendsto (fun n => (u n + v n) / 2) atTop (𝓝 1) ∧
      ∀ n, |(u n + v n) / 2 - 1| ≤ (2 - 1 / 2) / (2 : ℝ) ^ (n + 1) := by
  obtain ⟨c, hc, heq, hclear, htend, hrate⟩ :=
    econ.bisection_isWalrasianEquilibrium_with_rate sel (by norm_num) (by norm_num)
      (fun q hq => sel_opt (lt_of_lt_of_le (by norm_num) hq.1))
      (fun q hq => sel_exhaust (lt_of_lt_of_le (by norm_num) hq.1))
      excess_continuousOn
      (by rw [excess_eq (by norm_num)]; norm_num)
      (by rw [excess_eq (by norm_num)]; norm_num) u v huv
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num) hc.1
  have hc1 : c = 1 := by
    have h0 : ∑ i, (sel c i 0 - econ.endowment i 0) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      simpa [Finset.sum_apply] using congrFun hclear 0
    rw [excess_eq hcpos] at h0
    field_simp at h0
    linarith
  subst hc1
  exact ⟨heq, hclear, htend, hrate⟩

/-- The same economy through the **aggregate-sign** generalization of Osborne and Rubinstein,
Proposition 10.2: strict signs of *aggregate* first-good excess demand at `1/2` and `2`, and
continuity of each selection at all positive prices, give an equilibrium strictly between, which
is `(1, 1)` up to positive rescaling. At the low endpoint one corner-endowed consumer's excess
demand is negative (`econ_not_individual_signs`), so this example uses the aggregate signs. -/
theorem econ_signChange :
    ∃ c, 1 / 2 < c ∧ c < 2 ∧ econ.IsWalrasianEquilibrium (normalizedPrice c) (sel c) ∧
      ∀ t : ℝ, 0 < t → econ.IsWalrasianEquilibrium (t • normalizedPrice c) (sel c) := by
  obtain ⟨c, h0, h1, heq, -, hscale⟩ :=
    econ.exists_isWalrasianEquilibrium_of_two_good_sign_change sel
      (fun q hq => sel_opt hq) (fun q hq => sel_exhaust hq) sel_continuousOn
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2)
      (by rw [excess_eq (by norm_num)]; norm_num)
      (by rw [excess_eq (by norm_num)]; norm_num)
  exact ⟨c, h0, h1, heq, hscale⟩

/-- The unordered sign-change theorem applied to the same economy: positive excess demand at `1/2`
and negative at `2` locate an equilibrium price strictly between them, which must be `1`. -/
theorem econ_oppositeSigns :
    ∃ c, min (1 / 2) 2 < c ∧ c < max (1 / 2) 2 ∧
      econ.IsWalrasianEquilibrium (normalizedPrice c) (sel c) ∧ c = 1 := by
  obtain ⟨c, h0, h1, heq, hclear⟩ :=
    econ.exists_isWalrasianEquilibrium_of_opposite_signs sel
      (fun q hq => sel_opt hq) (fun q hq => sel_exhaust hq) sel_continuousOn
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
      (by rw [excess_eq (by norm_num)]; norm_num)
      (by rw [excess_eq (by norm_num)]; norm_num)
  have hcpos : 0 < c := lt_of_le_of_lt (by norm_num) h0
  have h0' : ∑ i, (sel c i 0 - econ.endowment i 0) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simpa [Finset.sum_apply] using congrFun hclear 0
  rw [excess_eq hcpos] at h0'
  field_simp at h0'
  exact ⟨c, h0, h1, heq, by linarith⟩

/-- Consumer `0`, who owns only good `0`, has negative excess demand for good `0` at the low
price `1/2`: the individual signs of the source form fail for `econ`. -/
theorem econ_not_individual_signs : ¬ ∀ i, econ.endowment i 0 < sel (1 / 2) i 0 := by
  intro h
  have := h 0
  simp only [sel, halfDemand, econ, Matrix.cons_val_zero] at this
  norm_num at this

/-! ## The source form: individual signs and monotone preferences

Two consumers each own `(1, 1)` and have utility `y₀ y₁`, which is monotone on the nonnegative
orthant. For `q > 0` each consumer's excess demand for good `0` is `1/(2q) - 1/2`: strictly
positive at `q = 1/2` and strictly negative at `q = 2` for every consumer. -/

/-- `y₀ y₁` strictly increases when both goods strictly increase from a nonnegative bundle. -/
theorem prodUtility_mono (y y' : Fin 2 → ℝ) (hy : 0 ≤ y) (hlt : ∀ l, y l < y' l) :
    prodUtility y < prodUtility y' := by
  have h0 : 0 ≤ y 0 := hy 0
  have h1 : 0 ≤ y 1 := hy 1
  have h0' := hlt 0
  have h1' := hlt 1
  simp only [prodUtility]
  nlinarith [mul_le_mul_of_nonneg_left h1'.le h0, mul_lt_mul_of_pos_right h0' (h1.trans_lt h1')]

/-- Both consumers own one unit of each good and have utility `y₀ y₁`. -/
def econSym : ExchangeEconomy (Fin 2) (Fin 2) where
  endowment := fun _ => ![1, 1]
  utility := fun _ => prodUtility

/-- The selection of `econSym`: wealth `q + 1`; for `q > 0` half of it is spent on each good and
the bundle is optimal (`selSym_opt`). -/
noncomputable def selSym (q : ℝ) (_ : Fin 2) : Fin 2 → ℝ := halfDemand q (q * 1 + 1)

theorem selSym_opt {q : ℝ} (hq : 0 < q) (i : Fin 2) :
    _root_.Economics.Consumer.IsMarshallianDemand (econSym.utility i) {z | 0 ≤ z}
      (normalizedPrice q) (normalizedPrice q ⬝ᵥ econSym.endowment i) (selSym q i) := by
  have hw : normalizedPrice q ⬝ᵥ econSym.endowment i = q * 1 + 1 := by
    rw [normalizedPrice_dotProduct]
    simp [econSym]
  rw [hw]
  exact isMarshallianDemand_halfDemand hq (by positivity)

/-- Only the first good's demand is shown continuous; the source form needs nothing more. -/
theorem selSym0_continuousOn (i : Fin 2) :
    ContinuousOn (fun q => selSym q i 0) (Set.Ioi 0) := by
  change ContinuousOn (fun q : ℝ => (q * 1 + 1) / (2 * q)) (Set.Ioi 0)
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => by
    have : (0 : ℝ) < q := hq
    positivity

theorem selSym_excess {q : ℝ} (hq : 0 < q) (i : Fin 2) :
    selSym q i 0 - econSym.endowment i 0 = 1 / (2 * q) - 1 / 2 := by
  simp only [selSym, halfDemand, econSym, Matrix.cons_val_zero]
  field_simp
  ring

/-- At the unnormalized price vector `(2, 2)`, consumer `0` of the induced demand-form economy
demands `(1, 1)`: the relative price passed to `selSym` is `2 / 2 = 1`. -/
theorem econSym_selectionEconomy_demand_two_two :
    (econSym.selectionEconomy selSym).demand 0 ![2, 2] = ![1, 1] := by
  funext l
  fin_cases l <;> norm_num [ExchangeEconomy.selectionEconomy, selSym, halfDemand]

/-- Control for the regression: evaluating the selection at `p 0 = 2` instead of `p 0 / p 1 = 1`
gives a different bundle, so the regression detects that mistake. -/
theorem selSym_two_ne : selSym 2 0 ≠ ![1, 1] := by
  intro h
  have := congrFun h 0
  norm_num [selSym, halfDemand] at this

/-- **Exercise (source form).** Every consumer's excess demand for good `0` is strictly positive
at `1/2` and strictly negative at `2`, preferences are monotone, and only the first good's demand
is shown continuous; budget exhaustion is not assumed. Proposition 10.2 then gives an equilibrium
strictly between, and it is `(1, 1)`. -/
theorem econSym_individualSigns :
    ∃ c, 1 / 2 < c ∧ c < 2 ∧ econSym.IsWalrasianEquilibrium (normalizedPrice c) (selSym c) ∧
      c = 1 := by
  have hlow : ∀ i, econSym.endowment i 0 < selSym (1 / 2) i 0 := by
    intro i
    have := selSym_excess (q := 1 / 2) (by norm_num) i
    norm_num at this
    linarith
  have hhigh : ∀ i, selSym 2 i 0 < econSym.endowment i 0 := by
    intro i
    have := selSym_excess (q := 2) (by norm_num) i
    norm_num at this
    linarith
  obtain ⟨c, h0, h1, heq, hclear, -⟩ :=
    econSym.exists_isWalrasianEquilibrium_of_individual_signs_of_monotone
      (fun _ => prodUtility_mono) selSym (fun q hq => selSym_opt hq) selSym0_continuousOn
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 2) hlow hhigh
  have hcpos : 0 < c := lt_trans (by norm_num) h0
  have hsum : ∑ i, (selSym c i 0 - econSym.endowment i 0) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simpa [Finset.sum_apply] using congrFun hclear 0
  simp only [selSym_excess hcpos, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  field_simp at hsum
  norm_num at hsum
  exact ⟨c, h0, h1, heq, by linarith⟩

/-! ## Demand-form economies with a prescribed first-good excess demand

One consumer owns `(1, 1)` and at prices `(q, 1)` demands `(1 + z(q), 1 - q z(q))`, which costs
exactly `q + 1`. Its first-good excess demand is `z(q)`. -/

/-- The one-consumer demand-form economy with first-good excess demand `z`. -/
def ofExcess (z : ℝ → ℝ) : ExchangeEquilibriumExistence.ExchangeEconomy Unit (Fin 2) where
  endowment := fun _ => ![1, 1]
  demand := fun _ p => ![1 + z (p 0), 1 - p 0 * z (p 0)]

theorem ofExcess_budget (z : ℝ → ℝ) (q : ℝ) (i : Unit) :
    normalizedPrice q ⬝ᵥ (ofExcess z).demand i (normalizedPrice q) =
      normalizedPrice q ⬝ᵥ (ofExcess z).endowment i := by
  simp only [normalizedPrice_dotProduct, ofExcess, normalizedPrice_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

theorem ofExcess_excessDemand_zero (z : ℝ → ℝ) (q : ℝ) :
    (ofExcess z).excessDemand (normalizedPrice q) 0 = z q := by
  simp [ExchangeEquilibriumExistence.ExchangeEconomy.excessDemand, ofExcess]

/-! ### Zero excess demand: the bisection limit depends on tie-breaking -/

/-- On a tie, always keep the lower half. -/
noncomputable def lowU (_ : ℕ) : ℝ := 1

noncomputable def lowV (n : ℕ) : ℝ := 1 + 2 * (1 / 2 : ℝ) ^ n

/-- On a tie, always keep the upper half. -/
noncomputable def highU (n : ℕ) : ℝ := 3 - 2 * (1 / 2 : ℝ) ^ n

noncomputable def highV (_ : ℕ) : ℝ := 3

/-- **Nonunique limits.** With zero excess demand every price clears both markets. Two valid
bisection runs on `[1, 3]`, breaking ties differently, converge to the different equilibrium
prices `1` and `3`. -/
theorem zero_bisection_limits_differ :
    MetaMathlibExt.IsBisectionSequence (fun q => -(ofExcess 0).excessDemand (normalizedPrice q) 0)
        1 3 lowU lowV ∧
      MetaMathlibExt.IsBisectionSequence
        (fun q => -(ofExcess 0).excessDemand (normalizedPrice q) 0) 1 3 highU highV ∧
      Tendsto (fun n => (lowU n + lowV n) / 2) atTop (𝓝 1) ∧
      Tendsto (fun n => (highU n + highV n) / 2) atTop (𝓝 3) ∧
      (ofExcess 0).excessDemand (normalizedPrice 1) = 0 ∧
      (ofExcess 0).excessDemand (normalizedPrice 3) = 0 := by
  have hf : ∀ q, -(ofExcess 0).excessDemand (normalizedPrice q) 0 = 0 := by
    intro q
    rw [ofExcess_excessDemand_zero]
    simp
  have hclear : ∀ q, (ofExcess 0).excessDemand (normalizedPrice q) = 0 := fun q =>
    (ofExcess 0).excessDemand_eq_zero_of_excessDemand_zero (ofExcess_budget 0 q)
      (by rw [ofExcess_excessDemand_zero]; rfl)
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)
  refine ⟨⟨rfl, by norm_num [lowV], fun n => ?_⟩, ⟨by norm_num [highU], rfl, fun n => ?_⟩, ?_, ?_,
    hclear 1, hclear 3⟩
  · right
    refine ⟨(hf _).ge, rfl, ?_⟩
    simp only [lowU, lowV, pow_succ]
    ring
  · left
    refine ⟨(hf _).le, ?_, rfl⟩
    simp only [highU, highV, pow_succ]
    ring
  · have : Tendsto (fun n => 1 + (1 / 2 : ℝ) ^ n) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hp
    rw [add_zero] at this
    refine this.congr fun n => ?_
    simp only [lowU, lowV]
    ring
  · have : Tendsto (fun n => 3 - (1 / 2 : ℝ) ^ n) atTop (𝓝 (3 - 0)) := tendsto_const_nhds.sub hp
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    simp only [highU, highV]
    ring

/-! ### Fixed-step price adjustment need not converge -/

/-- Fixed-step price adjustment `qₙ₊₁ = qₙ + h Z₁(qₙ)` from `q₀`. -/
noncomputable def fixedStep (E : ExchangeEquilibriumExistence.ExchangeEconomy Unit (Fin 2))
    (h q₀ : ℝ) : ℕ → ℝ
  | 0 => q₀
  | n + 1 => fixedStep E h q₀ n + h * E.excessDemand (normalizedPrice (fixedStep E h q₀ n)) 0

/-- The economy with linear first-good excess demand `1 - q`; its unique clearing price is `1`. -/
def linearEcon : ExchangeEquilibriumExistence.ExchangeEconomy Unit (Fin 2) :=
  ofExcess fun q => 1 - q

theorem linearEcon_excess (q : ℝ) : linearEcon.excessDemand (normalizedPrice q) 0 = 1 - q :=
  ofExcess_excessDemand_zero _ q

theorem fixedStep_linear_alternates (n : ℕ) :
    fixedStep linearEcon 2 (1 / 2) n = 1 / 2 ∨ fixedStep linearEcon 2 (1 / 2) n = 3 / 2 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
      simp only [fixedStep, linearEcon_excess]
      rcases ih with h | h <;> rw [h] <;> norm_num

/-- With step `2` from `q₀ = 1/2`, the fixed-step iterates stay positive but do not converge. -/
theorem fixedStep_linear_not_tendsto :
    ¬ ∃ c, Tendsto (fixedStep linearEcon 2 (1 / 2)) atTop (𝓝 c) := by
  rintro ⟨c, hc⟩
  set q := fixedStep linearEcon 2 (1 / 2)
  have hstep : ∀ n, q (n + 1) = 2 - q n := by
    intro n
    simp only [q, fixedStep, linearEcon_excess]
    ring
  have hsucc : Tendsto (fun n => q (n + 1)) atTop (𝓝 c) := hc.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => q (n + 1)) atTop (𝓝 (2 - c)) := by
    simpa only [hstep] using (tendsto_const_nhds (x := (2 : ℝ))).sub hc
  have hc1 : c = 1 := by
    have := tendsto_nhds_unique hsucc h2
    linarith
  subst hc1
  have hfar : ∀ n, 1 / 2 ≤ |q n - 1| := by
    intro n
    rcases fixedStep_linear_alternates n with h | h <;> simp only [q] at * <;> rw [h] <;>
      norm_num [abs_of_neg, abs_of_pos]
  have hzero : Tendsto (fun n => |q n - 1|) atTop (𝓝 0) := by
    have := (hc.sub_const 1).abs
    simpa using this
  have := ge_of_tendsto hzero (Eventually.of_forall hfar)
  norm_num at this

/-- **No universal fixed-step convergence from existence alone.** It is false that for every
two-good demand-form economy with exhausted budgets and a positive clearing price, every step size
`h > 0` and every start `q₀ > 0`, fixed-step price adjustment converges. -/
theorem not_forall_fixedStep_converges :
    ¬ ∀ (E : ExchangeEquilibriumExistence.ExchangeEconomy Unit (Fin 2)) (h q₀ : ℝ), 0 < h → 0 < q₀ →
      (∀ q i, normalizedPrice q ⬝ᵥ E.demand i (normalizedPrice q) =
        normalizedPrice q ⬝ᵥ E.endowment i) →
      (∃ c, 0 < c ∧ E.excessDemand (normalizedPrice c) = 0) →
      ∃ c, Tendsto (fixedStep E h q₀) atTop (𝓝 c) := by
  intro H
  refine fixedStep_linear_not_tendsto (H linearEcon 2 (1 / 2) (by norm_num) (by norm_num)
    (ofExcess_budget _) ⟨1, one_pos, ?_⟩)
  exact linearEcon.excessDemand_eq_zero_of_excessDemand_zero (ofExcess_budget _ 1)
    (by rw [linearEcon_excess]; norm_num)

/-- Bisection on the same economy converges to the clearing price `1` from the bracket
`[1/2, 3/2]`. -/
theorem linear_bisection (u v : ℕ → ℝ)
    (huv : MetaMathlibExt.IsBisectionSequence
      (fun q => -linearEcon.excessDemand (normalizedPrice q) 0) (1 / 2) (3 / 2) u v) :
    Tendsto (fun n => (u n + v n) / 2) atTop (𝓝 1) ∧
      ∀ n, |(u n + v n) / 2 - 1| ≤ (3 / 2 - 1 / 2) / (2 : ℝ) ^ (n + 1) := by
  have hZ : ∀ q, linearEcon.excessDemand (normalizedPrice q) 0 = 1 - q := linearEcon_excess
  obtain ⟨c, -, -, hzero, htend, hrate⟩ :=
    linearEcon.bisection_excessDemand_eq_zero_with_rate (by norm_num) (by norm_num)
      (by simp only [hZ]; fun_prop) (by rw [hZ]; norm_num) (by rw [hZ]; norm_num)
      (fun q _ => ofExcess_budget _ q) u v huv
  have hc : c = 1 := by
    have := congrFun hzero 0
    rw [hZ] at this
    simp at this
    linarith
  subst hc
  exact ⟨htend, hrate⟩

/-! ## Negative controls -/

/-- **Without exhausted budgets the second market need not clear.** A consumer owning `(1, 1)` who
always demands `(1, 0)` leaves the first market cleared at every price while the second is in
excess supply, and does not spend the endowment value. -/
def underspend : ExchangeEquilibriumExistence.ExchangeEconomy Unit (Fin 2) where
  endowment := fun _ => ![1, 1]
  demand := fun _ _ => ![1, 0]

theorem underspend_control (q : ℝ) :
    underspend.excessDemand (normalizedPrice q) 0 = 0 ∧
      underspend.excessDemand (normalizedPrice q) ≠ 0 ∧
      normalizedPrice q ⬝ᵥ underspend.demand () (normalizedPrice q) ≠
        normalizedPrice q ⬝ᵥ underspend.endowment () := by
  refine ⟨by simp [ExchangeEquilibriumExistence.ExchangeEconomy.excessDemand, underspend], ?_, ?_⟩
  · intro h
    have := congrFun h 1
    simp [ExchangeEquilibriumExistence.ExchangeEconomy.excessDemand, underspend] at this
  · rw [normalizedPrice_dotProduct, normalizedPrice_dotProduct]
    simp [underspend]

/-- **Continuity cannot be dropped.** The excess demand `1` below `q = 1` and `-1` from `q = 1`
on is bracketed on `[1/2, 3/2]` and budgets are exhausted, but no price clears the market. -/
noncomputable def stepExcess (q : ℝ) : ℝ := if q < 1 then 1 else -1

theorem stepExcess_control :
    0 ≤ (ofExcess stepExcess).excessDemand (normalizedPrice (1 / 2)) 0 ∧
      (ofExcess stepExcess).excessDemand (normalizedPrice (3 / 2)) 0 ≤ 0 ∧
      ∀ q, (ofExcess stepExcess).excessDemand (normalizedPrice q) 0 ≠ 0 := by
  simp only [ofExcess_excessDemand_zero, stepExcess]
  refine ⟨by norm_num, by norm_num, fun q => ?_⟩
  split_ifs <;> norm_num

/-- **The sign bracket cannot be dropped.** Constant excess demand `1` is continuous with exhausted
budgets but is never zero; it is positive at the high end of every interval. -/
theorem constExcess_control :
    ContinuousOn (fun q => (ofExcess fun _ => 1).excessDemand (normalizedPrice q) 0)
        (Set.Icc (1 / 2) 2) ∧
      ¬ (ofExcess fun _ => 1).excessDemand (normalizedPrice 2) 0 ≤ 0 ∧
      ∀ q, (ofExcess fun _ => 1).excessDemand (normalizedPrice q) 0 ≠ 0 := by
  simp only [ofExcess_excessDemand_zero]
  exact ⟨continuousOn_const, by norm_num, fun _ => one_ne_zero⟩

end MathlibExtTest.Economics.Exchange.BracketedPriceAdjustment
