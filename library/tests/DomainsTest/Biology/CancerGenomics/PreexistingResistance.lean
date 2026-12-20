/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PreexistingResistance

/-!
# Tests for `Domains.Biology.CancerGenomics.PreexistingResistance`

Concrete checks of the mutation predicates, discriminating marginal checks of `coinLaw` and
`modelLaw`, the sensitive and resistant counts of an explicit tumour realisation, and
instances of the expectation formulas.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval NNReal ENNReal

namespace DomainsTest.Biology.CancerGenomics.PreexistingResistance

open Domains.Biology.CancerGenomics.BirthDeathTumourTree
open Domains.Biology.CancerGenomics.PreexistingResistance

/-! ### `Mutates` and `IsResistant` -/

example : Mutates (1 / 2) (fun _ ↦ 0) (0, []) := by
  norm_num [Mutates]

example : ¬ Mutates (1 / 2) (fun _ ↦ 1) (0, []) := by
  norm_num [Mutates]

example (ξ : Coins) (c : Cell) : ¬ Mutates 0 ξ c :=
  not_lt.2 (ξ c).2.1

example : IsResistant (1 / 2) (fun _ ↦ 0) 0 [true] := by
  norm_num [IsResistant, Mutates]

example : ¬ IsResistant (1 / 2) (fun _ ↦ 0) 0 [false] := by
  simp [IsResistant]

example : IsResistant (1 / 2) (fun _ ↦ 0) 0 [false, true] := by
  norm_num [IsResistant, Mutates]

example : ¬ IsResistant (1 / 2) (fun _ ↦ 1) 0 [true, true] := by
  norm_num [IsResistant, Mutates]

example (u : ℝ) (ξ : Coins) (i : ℕ) : ¬ IsResistant u ξ i [] :=
  fun h ↦ h

/-! ### The laws `coinLaw` and `modelLaw` -/

/-- The point `1 / 2` of `[0, 1]`. -/
noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The point `1 / 4` of `[0, 1]`. -/
noncomputable def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩

theorem coinLaw_eval (c : Cell) {S : Set I} (hS : MeasurableSet S) :
    coinLaw {ξ | ξ c ∈ S} = volume S :=
  (measurePreserving_eval_infinitePi (fun _ : Cell ↦ (volume : Measure I)) c).measure_preimage
    hS.nullMeasurableSet

example (c : Cell) : coinLaw {ξ | ξ c ∈ Iic half} = ENNReal.ofReal (1 / 2) := by
  rw [coinLaw_eval c measurableSet_Iic, unitInterval.volume_Iic]
  rfl

example (c : Cell) : coinLaw {ξ | ξ c ∈ Iic half} ≠ 1 := by
  rw [coinLaw_eval c measurableSet_Iic, unitInterval.volume_Iic, Ne, ENNReal.ofReal_eq_one]
  change ¬ (1 / 2 : ℝ) = 1
  norm_num

example : coinLaw {ξ | ξ (0, []) ∈ Iic half ∧ ξ (0, [true]) ∈ Iic half} =
    ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 2) := by
  have hset : {ξ : Coins | ξ (0, []) ∈ Iic half ∧ ξ (0, [true]) ∈ Iic half} =
      Set.pi ((({(0, []), (0, [true])} : Finset Cell)) : Set Cell) fun _ ↦ Iic half := by
    ext ξ
    simp
  rw [hset, coinLaw, Measure.infinitePi_pi, Finset.prod_pair (by simp), unitInterval.volume_Iic]
  · rfl
  · exact fun _ _ ↦ measurableSet_Iic

theorem modelLaw_mutates (c : Cell) :
    modelLaw {ω | Mutates (1 / 4) ω.2 c} = ENNReal.ofReal (1 / 4) := by
  have hset : {ω : Noise × Coins | Mutates (1 / 4) ω.2 c} = univ ×ˢ {ξ | ξ c ∈ Iio quarter} := by
    ext ω
    exact ⟨fun h ↦ ⟨mem_univ _, h⟩, fun h ↦ h.2⟩
  rw [hset, modelLaw, Measure.prod_prod, measure_univ, one_mul,
    coinLaw_eval c measurableSet_Iio, unitInterval.volume_Iio]
  rfl

example (c : Cell) : modelLaw {ω | Mutates (1 / 4) ω.2 c} ≠ 1 := by
  rw [modelLaw_mutates, Ne, ENNReal.ofReal_eq_one]
  norm_num

theorem modelLaw_divides (c : Cell) :
    modelLaw {ω | Divides 1 1 ω.1 c} = ENNReal.ofReal (1 / 2) := by
  have hset : {ω : Noise × Coins | Divides 1 1 ω.1 c} =
      ((fun ω : Noise ↦ ω c) ⁻¹' (univ ×ˢ (Iio half ×ˢ univ))) ×ˢ univ := by
    ext ω
    simp only [mem_prod, mem_preimage, mem_univ, true_and, and_true, mem_Iio]
    change (((ω.1 c).2.1 : I) : ℝ) < 1 / (1 + 1) ↔ (ω.1 c).2.1 < half
    rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num]
    rfl
  rw [hset, modelLaw, Measure.prod_prod, measure_univ, mul_one, noiseLaw,
    (measurePreserving_eval_infinitePi _ c).measure_preimage
      (MeasurableSet.univ.prod (measurableSet_Iio.prod MeasurableSet.univ)).nullMeasurableSet,
    cellLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one,
    unitInterval.volume_Iio]
  rfl

example (c : Cell) : modelLaw {ω | Divides 1 1 ω.1 c} ≠ 1 := by
  rw [modelLaw_divides, Ne, ENNReal.ofReal_eq_one]
  norm_num

theorem noiseLaw_divides (c : Cell) :
    noiseLaw 0 {ω | Divides 1 1 ω c} = ENNReal.ofReal (1 / 2) := by
  have hset : {ω : Noise | Divides 1 1 ω c} =
      (fun ω : Noise ↦ ω c) ⁻¹' (univ ×ˢ (Iio half ×ˢ univ)) := by
    ext ω
    simp only [mem_prod, mem_preimage, mem_univ, true_and, mem_Iio]
    change (((ω c).2.1 : I) : ℝ) < 1 / (1 + 1) ↔ (ω c).2.1 < half ∧ True
    rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, and_true]
    rfl
  rw [hset, noiseLaw, (measurePreserving_eval_infinitePi _ c).measure_preimage
      (MeasurableSet.univ.prod (measurableSet_Iio.prod MeasurableSet.univ)).nullMeasurableSet,
    cellLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one,
    unitInterval.volume_Iio]
  rfl

theorem coinLaw_mutates (c : Cell) :
    coinLaw {ξ | Mutates (1 / 4) ξ c} = ENNReal.ofReal (1 / 4) := by
  rw [show {ξ : Coins | Mutates (1 / 4) ξ c} = {ξ | ξ c ∈ Iio quarter} from rfl,
    coinLaw_eval c measurableSet_Iio, unitInterval.volume_Iio]
  rfl

/-- The division coordinate of the cell noise and the coin of the same cell are independent
under `modelLaw`. -/
theorem modelLaw_divides_mutates (c : Cell) :
    modelLaw {ω | Divides 1 1 ω.1 c ∧ Mutates (1 / 4) ω.2 c} =
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (1 / 4) := by
  change modelLaw ({ω | Divides 1 1 ω c} ×ˢ {ξ | Mutates (1 / 4) ξ c}) = _
  rw [modelLaw, Measure.prod_prod, noiseLaw_divides, coinLaw_mutates]

example (c : Cell) :
    modelLaw {ω | Divides 1 1 ω.1 c ∧ Mutates (1 / 4) ω.2 c} ≠ ENNReal.ofReal (1 / 4) := by
  rw [modelLaw_divides_mutates, ← ENNReal.ofReal_mul (by norm_num), Ne,
    ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)]
  norm_num

/-! ### The counts of an explicit realisation

Every cell lives `ln 2` and divides (`U = V = 1 / 2`, `b = 1`, `d = 0`); with all coins `0`
and `u = 1 / 2` every division of a sensitive cell makes its `true` daughter resistant. -/

/-- Constant cell noise `U = V = 1 / 2`, with no new mutations. -/
noncomputable def halfNoise : Noise := fun _ ↦ (half, half, 0)

theorem lifetime_halfNoise (c : Cell) : lifetime 1 0 halfNoise c = Real.log 2 := by
  change -Real.log (1 / 2) / (1 + 0) = Real.log 2
  rw [add_zero, div_one, one_div, Real.log_inv, neg_neg]

theorem isBorn_halfNoise (i : ℕ) : ∀ p : List Bool, IsBorn 1 1 0 halfNoise i p ↔ i < 1
  | [] => Iff.rfl
  | _ :: p => by
      rw [IsBorn, isBorn_halfNoise i p]
      have hdiv : Divides 1 0 halfNoise (i, p) := by
        change (1 / 2 : ℝ) < 1 / (1 + 0)
        norm_num
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hdiv⟩⟩

theorem birthTime_halfNoise (i : ℕ) :
    ∀ p : List Bool, birthTime 1 0 halfNoise i p = p.length * Real.log 2
  | [] => by simp [birthTime]
  | _ :: p => by
      rw [birthTime, birthTime_halfNoise i p, lifetime_halfNoise, List.length_cons]
      push_cast
      ring

theorem isAlive_halfNoise (t : ℝ) (i : ℕ) (p : List Bool) :
    IsAlive 1 1 0 halfNoise t (i, p) ↔
      i = 0 ∧ p.length * Real.log 2 ≤ t ∧ t < (p.length + 1) * Real.log 2 := by
  change (IsBorn 1 1 0 halfNoise i p ∧ birthTime 1 0 halfNoise i p ≤ t) ∧
      t < birthTime 1 0 halfNoise i p + lifetime 1 0 halfNoise (i, p) ↔ _
  rw [isBorn_halfNoise, birthTime_halfNoise, lifetime_halfNoise, Nat.lt_one_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, by linarith⟩

theorem isAlive_halfNoise_log_two (i : ℕ) (p : List Bool) :
    IsAlive 1 1 0 halfNoise (Real.log 2) (i, p) ↔ i = 0 ∧ p.length = 1 := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [isAlive_halfNoise]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_⟩
    have ha : (p.length : ℝ) ≤ 1 := by nlinarith
    have hb : (0 : ℝ) < p.length := by nlinarith
    have ha' : p.length ≤ 1 := by exact_mod_cast ha
    have hb' : 0 < p.length := by exact_mod_cast hb
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_⟩ <;> rw [h2] <;> push_cast <;> linarith

theorem not_isAlive_halfNoise_neg (c : Cell) : ¬ IsAlive 1 1 0 halfNoise (-1) c := by
  obtain ⟨i, p⟩ := c
  rw [isAlive_halfNoise]
  rintro ⟨-, h, -⟩
  have : 0 ≤ (p.length : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_pos one_lt_two).le
  linarith

/-- At time `ln 2` the two daughters of the founder are alive; the `false` one is sensitive. -/
example : sensitiveCount 1 0 (1 / 2) (Real.log 2) (halfNoise, fun _ ↦ 0) = 1 := by
  have h : {c : Cell | IsAlive 1 1 0 halfNoise (Real.log 2) c ∧
      ¬ IsResistant (1 / 2) (fun _ ↦ 0) c.1 c.2} = {(0, [false])} := by
    ext ⟨i, p⟩
    change IsAlive 1 1 0 halfNoise (Real.log 2) (i, p) ∧ ¬ IsResistant (1 / 2) (fun _ ↦ 0) i p ↔
      (i, p) = (0, [false])
    rw [isAlive_halfNoise_log_two, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hp⟩, hr⟩
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hp
      cases x
      · exact ⟨rfl, rfl⟩
      · exact absurd (by norm_num [IsResistant, Mutates]) hr
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, by simp [IsResistant]⟩
  change Set.ncard {c : Cell | IsAlive 1 1 0 halfNoise (Real.log 2) c ∧
      ¬ IsResistant (1 / 2) (fun _ ↦ 0) c.1 c.2} = 1
  rw [h, Set.ncard_singleton]

/-- At time `ln 2` the `true` daughter of the founder is resistant. -/
example : resistantCount 1 0 (1 / 2) (Real.log 2) (halfNoise, fun _ ↦ 0) = 1 := by
  have h : {c : Cell | IsAlive 1 1 0 halfNoise (Real.log 2) c ∧
      IsResistant (1 / 2) (fun _ ↦ 0) c.1 c.2} = {(0, [true])} := by
    ext ⟨i, p⟩
    change IsAlive 1 1 0 halfNoise (Real.log 2) (i, p) ∧ IsResistant (1 / 2) (fun _ ↦ 0) i p ↔
      (i, p) = (0, [true])
    rw [isAlive_halfNoise_log_two, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hp⟩, hr⟩
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hp
      cases x
      · exact absurd hr (by simp [IsResistant])
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨rfl, rfl⟩, by norm_num [IsResistant, Mutates]⟩
  change Set.ncard {c : Cell | IsAlive 1 1 0 halfNoise (Real.log 2) c ∧
      IsResistant (1 / 2) (fun _ ↦ 0) c.1 c.2} = 1
  rw [h, Set.ncard_singleton]

/-- With `u = 0` both daughters alive at time `ln 2` are sensitive. -/
example : sensitiveCount 1 0 0 (Real.log 2) (halfNoise, fun _ ↦ 0) = 2 := by
  have h : {c : Cell | IsAlive 1 1 0 halfNoise (Real.log 2) c ∧
      ¬ IsResistant 0 (fun _ ↦ 0) c.1 c.2} = {(0, [false]), (0, [true])} := by
    ext ⟨i, p⟩
    change IsAlive 1 1 0 halfNoise (Real.log 2) (i, p) ∧ ¬ IsResistant 0 (fun _ ↦ 0) i p ↔
      (i, p) = (0, [false]) ∨ (i, p) = (0, [true])
    rw [isAlive_halfNoise_log_two, Prod.mk.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, hp⟩, -⟩
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hp
      cases x
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨rfl, rfl⟩, by simp [IsResistant]⟩
      · exact ⟨⟨rfl, rfl⟩, by norm_num [IsResistant, Mutates]⟩
  change Set.ncard {c : Cell | IsAlive 1 1 0 halfNoise (Real.log 2) c ∧
      ¬ IsResistant 0 (fun _ ↦ 0) c.1 c.2} = 2
  rw [h, Set.ncard_pair (by simp)]

/-- With `u = 0` no cell is resistant. -/
example : resistantCount 1 0 0 (Real.log 2) (halfNoise, fun _ ↦ 0) = 0 := by
  have h : {c : Cell | IsAlive 1 1 0 halfNoise (Real.log 2) c ∧
      IsResistant 0 (fun _ ↦ 0) c.1 c.2} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun ⟨i, p⟩ hc ↦ ?_
    obtain ⟨hal, hr⟩ := hc
    obtain ⟨-, hp⟩ := (isAlive_halfNoise_log_two i p).1 hal
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hp
    revert hr
    norm_num [IsResistant, Mutates]
  change Set.ncard {c : Cell | IsAlive 1 1 0 halfNoise (Real.log 2) c ∧
      IsResistant 0 (fun _ ↦ 0) c.1 c.2} = 0
  rw [h, Set.ncard_empty]

/-- Before time `0` no cell is alive. -/
example (u : ℝ) (ξ : Coins) : sensitiveCount 1 0 u (-1) (halfNoise, ξ) = 0 := by
  have h : {c : Cell | IsAlive 1 1 0 halfNoise (-1) c ∧ ¬ IsResistant u ξ c.1 c.2} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun c hc ↦ not_isAlive_halfNoise_neg c hc.1
  change Set.ncard {c : Cell | IsAlive 1 1 0 halfNoise (-1) c ∧ ¬ IsResistant u ξ c.1 c.2} = 0
  rw [h, Set.ncard_empty]

example (u : ℝ) (ξ : Coins) : resistantCount 1 0 u (-1) (halfNoise, ξ) = 0 := by
  have h : {c : Cell | IsAlive 1 1 0 halfNoise (-1) c ∧ IsResistant u ξ c.1 c.2} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun c hc ↦ not_isAlive_halfNoise_neg c hc.1
  change Set.ncard {c : Cell | IsAlive 1 1 0 halfNoise (-1) c ∧ IsResistant u ξ c.1 c.2} = 0
  rw [h, Set.ncard_empty]

/-! ### The expectation formulas at concrete parameters -/

/-- With `u = 1`, `b = 1` and `d = 0` the sensitive mean stays `1`. -/
example (t : ℝ) (ht : 0 ≤ t) : ∫ ω, (sensitiveCount 1 0 1 t ω : ℝ) ∂modelLaw = 1 := by
  rw [integral_sensitiveCount zero_le_one le_rfl (by norm_num) zero_le_one le_rfl ht]
  norm_num

/-- With `b = 1`, `d = 1` and `u = 1 / 2` the sensitive mean is `e^{-t / 2}`. -/
example (t : ℝ) (ht : 0 ≤ t) :
    ∫ ω, (sensitiveCount 1 1 (1 / 2) t ω : ℝ) ∂modelLaw = Real.exp (-(1 / 2) * t) := by
  rw [integral_sensitiveCount zero_le_one zero_le_one (by norm_num) (by norm_num) (by norm_num)
    ht]
  congr 1
  ring

/-- With `u = 0` the resistant mean is `0`. -/
example (t : ℝ) (ht : 0 ≤ t) : ∫ ω, (resistantCount 1 0 0 t ω : ℝ) ∂modelLaw = 0 := by
  rw [integral_resistantCount zero_le_one le_rfl (by norm_num) le_rfl zero_le_one ht]
  norm_num

/-- With `u = 1 / 2`, `b = 1`, `d = 0` and `t = 2` the resistant mean is `e^2 - e`, which is
not the first-order value `u b t e^{(b - d) t} = e^2`. -/
example : ∫ ω, (resistantCount 1 0 (1 / 2) 2 ω : ℝ) ∂modelLaw = Real.exp 2 - Real.exp 1 := by
  rw [integral_resistantCount zero_le_one le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

example : ∫ ω, (resistantCount 1 0 (1 / 2) 2 ω : ℝ) ∂modelLaw ≠
    1 / 2 * 1 * 2 * Real.exp ((1 - 0) * 2) := by
  rw [integral_resistantCount zero_le_one le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)]
  norm_num

example : ∫ ω, (popSize 1 1 0 0 ω : ℝ) ∂noiseLaw 0 = 1 := by
  rw [(integral_popSize 0 1 zero_le_one le_rfl (by norm_num) le_rfl).2]
  norm_num

end DomainsTest.Biology.CancerGenomics.PreexistingResistance
