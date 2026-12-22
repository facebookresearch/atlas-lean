/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess

public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.PoissonProcess
open scoped NNReal ENNReal ProbabilityTheory

namespace MathlibExtTest.Probability.Process.PoissonProcess

/-! ### Definitions unfold as expected -/

/-- No arrival has happened before the first interarrival time. -/
example {Ω : Type*} (T : ℕ → Ω → ℝ) (ω : Ω) : arrivalTime T 0 ω = 0 := by
  simp [arrivalTime]

example {Ω : Type*} (T : ℕ → Ω → ℝ) (ω : Ω) : arrivalTime T 2 ω = T 0 ω + T 1 ω := by
  simp [arrivalTime, Finset.sum_range_succ]

/-- With interarrival times all equal to `1`, the arrival times are `1, 2, 3, …`, so two arrivals
lie in `[0, 2.5]`. -/
example : count (fun _ (_ : Unit) ↦ (1 : ℝ)) (5 / 2) () = 2 := by
  have h : {n : ℕ | arrivalTime (fun _ (_ : Unit) ↦ (1 : ℝ)) (n + 1) () ≤ ((5 / 2 : ℝ≥0) : ℝ)}
      = {0, 1} := by
    ext n
    simp only [arrivalTime, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    push_cast
    constructor
    · intro hn
      have : (n : ℝ) < 2 := by linarith
      have : n < 2 := by exact_mod_cast this
      omega
    · rintro (rfl | rfl) <;> norm_num
  rw [count, h, Set.ncard_pair (by norm_num)]

/-- The thinning by marks that are all `false` keeps nothing. -/
example {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω) :
    thinning N (fun _ _ ↦ false) t ω = 0 := by
  simp [thinning]

/-- The thinning by marks that are all `true` keeps everything. -/
example {Ω : Type*} (N : ℝ≥0 → Ω → ℕ) (t : ℝ≥0) (ω : Ω) :
    thinning N (fun _ _ ↦ true) t ω = N t ω := by
  simp [thinning]

/-! ### Non-vacuity of `IsPoissonProcess` -/

/-- The Poisson law of mean `0` is the point mass at `0`. -/
theorem poissonMeasure_zero : poissonMeasure 0 = Measure.dirac 0 := by
  ext s hs
  rw [poissonMeasure, Measure.sum_apply _ hs, Measure.dirac_apply' _ hs,
    tsum_eq_single 0 fun i hi ↦ by simp [zero_pow hi]]
  by_cases h : 0 ∈ s <;> simp [h]

/-- Boundary case: the zero process is a Poisson process of rate `0` (on the one-point probability
space). The witness of positive rate is `isPoissonProcess_expCount` below. -/
theorem isPoissonProcess_zero : IsPoissonProcess (fun _ _ ↦ (0 : ℕ)) 0 (Measure.dirac ()) where
  ae_zero := by simp
  ae_monotone := by simp [monotone_const]
  hasIndepIncrements := by
    intro n t _
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    classical
    simp only [Measure.dirac_apply, Set.indicator, Pi.one_apply]
    rw [Finset.prod_boole]
    simp only [Set.mem_iInter]
    congr
  hasLaw_sub := by
    intro s t _
    refine ⟨aemeasurable_const, ?_⟩
    simp [poissonMeasure_zero]

/-! ### The exponential counting process on a concrete probability space -/

/-- The coordinates of the infinite product of rate-`2` exponential laws are i.i.d. rate-`2`
exponential. -/
theorem expCoord_hasLaw (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω i) (expMeasure ((2 : ℝ≥0) : ℝ))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 2) := by
  have : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
  exact ⟨(measurable_pi_apply i).aemeasurable, by
    simpa using Measure.infinitePi_map_eval (fun _ : ℕ ↦ expMeasure 2) i⟩

/-- The coordinates of the infinite product of rate-`2` exponential laws are independent. -/
theorem expCoord_iIndepFun :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi fun _ : ℕ ↦ expMeasure 2) := by
  have : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure (by norm_num)
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id

/-- **Non-vacuity of `IsPoissonProcess` at positive rate**: on the infinite product of rate-`2`
exponential laws, the coordinate counting process is a Poisson process of rate `2`. -/
theorem isPoissonProcess_expCount :
    IsPoissonProcess (count fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) 2
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 2) :=
  isPoissonProcess_count (by norm_num) expCoord_hasLaw expCoord_iIndepFun

/-- In particular `N t ~ Poisson(2 t)`. -/
example (t : ℝ≥0) :
    HasLaw (count (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) t) (poissonMeasure (2 * t))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 2) :=
  hasLaw_count (by norm_num) expCoord_hasLaw expCoord_iIndepFun t

/-- The probability of no arrival in `(1, 3]` is `e^{-4}`. -/
example :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure 2)
        {ω | count (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) 3 ω -
          count (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) 1 ω = 0} =
      ENNReal.ofReal (Real.exp (-4)) := by
  have h := (isPoissonProcess_expCount.hasLaw_sub (show (1 : ℝ≥0) ≤ 3 by norm_num)).measure_eq
    (p := fun k : ℕ ↦ k = 0) (MeasurableSet.of_discrete)
  have h31 : (3 : ℝ≥0) - 1 = 2 := tsub_eq_of_eq_add (by norm_num)
  rw [Set.ofPred_eq_eq_singleton, poissonMeasure_singleton, h31] at h
  rw [h]
  norm_num

/-- The increments over `(0, 1]` and `(1, 3]` are independent with laws `Poisson(2)` and
`Poisson(4)`. -/
example :
    HasLaw (fun ω (i : Fin 2) ↦ count (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (![0, 1, 3] i.succ) ω -
        count (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (![0, 1, 3] i.castSucc) ω)
      (Measure.pi ![poissonMeasure 2, poissonMeasure 4])
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 2) := by
  have hmono : Monotone (![0, 1, 3] : Fin 3 → ℝ≥0) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  convert hasLaw_count_increments (by norm_num) expCoord_hasLaw expCoord_iIndepFun 2 _ hmono
    using 2
  have h31 : (3 : ℝ≥0) - 1 = 2 := tsub_eq_of_eq_add (by norm_num)
  funext i
  fin_cases i
  · simp
  · simp [h31]
    norm_num

/-! ### Superposition and thinning instances -/

/-- Superposing two independent rate-`1` processes gives rate `2`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N₁ N₂ : ℝ≥0 → Ω → ℕ}
    (h₁ : IsPoissonProcess N₁ 1 P) (h₂ : IsPoissonProcess N₂ 1 P)
    (hind : IndepFun (fun ω t ↦ N₁ t ω) (fun ω t ↦ N₂ t ω) P) :
    IsPoissonProcess (N₁ + N₂) 2 P := by
  simpa [one_add_one_eq_two] using h₁.add h₂ hind

/-- Keeping each point with probability `1 / 2` halves the rate. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {B : ℕ → Ω → Bool} (h : IsPoissonProcess N 2 P)
    (hBm : ∀ i, Measurable (B i)) (hB : ∀ i, P.real {ω | B i ω = true} = (1 / 2 : ℝ≥0))
    (hBind : iIndepFun B P) (hNB : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ B i ω) P) :
    IsPoissonProcess (thinning N B) 1 P := by
  have := h.thinning (by norm_num) hBm hB hBind hNB
  rwa [show (1 / 2 : ℝ≥0) * 2 = 1 by norm_num] at this

/-- Boundary case `p = 0`: the thinned process is a rate-`0` process. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} {B : ℕ → Ω → Bool} (h : IsPoissonProcess N r P)
    (hBm : ∀ i, Measurable (B i)) (hB : ∀ i, P.real {ω | B i ω = true} = (0 : ℝ≥0))
    (hBind : iIndepFun B P) (hNB : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ B i ω) P) :
    IsPoissonProcess (thinning N B) 0 P := by
  simpa using h.thinning (zero_le_one' ℝ≥0) hBm hB hBind hNB

/-- The increment from time `0` is Poisson of mean `r t`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}
    (h : IsPoissonProcess N r P) (t : ℝ≥0) :
    HasLaw (fun ω ↦ N t ω - N 0 ω) (poissonMeasure (r * t)) P := by
  simpa using h.hasLaw_sub (bot_le : (0 : ℝ≥0) ≤ t)

/-! ### The generating functional of the arrival times -/

/-- With `g = 1` the generating functional is the Poisson mass of `N t`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℕ → Ω → ℝ} {r : ℝ≥0}
    (hr : 0 < r) (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) (t : ℝ≥0)
    (n : ℕ) :
    P {ω | count T t ω = n} =
      ENNReal.ofReal (Real.exp (-(r * t)) * r ^ n * t ^ n / (n.factorial : ℝ)) := by
  have := setLIntegral_prod_arrivalTime hr hT hind (g := fun _ ↦ 1) continuous_const
    (fun _ ↦ zero_le_one) t n
  simpa using this

/-- The unnormalised second moment of the first arrival on `N t = 1`:
`E[1{N t = 1} S₁²] = e^{-r t} r t³ / 3`. For `t > 0` this is `P(N t = 1) t² / 3`, as when, given
one arrival in `[0, t]`, its time is uniform on `[0, t]`; at `t = 0` the identity still holds,
both sides being `0`, while the conditioning event has probability zero. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T : ℕ → Ω → ℝ} {r : ℝ≥0}
    (hr : 0 < r) (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hind : iIndepFun T P) (t : ℝ≥0) :
    ∫⁻ ω in {ω | count T t ω = 1}, ENNReal.ofReal (arrivalTime T 1 ω ^ 2) ∂P =
      ENNReal.ofReal (Real.exp (-(r * t)) * r * t ^ 3 / 3) := by
  have := setLIntegral_prod_arrivalTime hr hT hind (g := fun s ↦ s ^ 2) (continuous_pow 2)
    (fun s ↦ sq_nonneg s) t 1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, zero_add,
    Finset.prod_singleton, integral_pow, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one] at this
  rw [this]
  congr 1
  ring

/-! ### Thinning with a time-dependent acceptance probability -/

/-- From the start `⊤` nothing is ever kept. -/
example {Ω : Type*} (p : ℝ → ℝ) (T U : ℕ → Ω → ℝ) (ω : Ω) :
    firstAccepted p (fun _ ↦ ⊤) T U ω = ⊤ :=
  top_unique (le_firstAccepted p (fun _ ↦ ⊤) T U ω)

/-- With acceptance probability `0` and positive marks, no proposal is kept. -/
example {Ω : Type*} (s : Ω → ℝ≥0∞) (T U : ℕ → Ω → ℝ) (ω : Ω) (hU : ∀ j, 0 < U j ω) :
    firstAccepted (fun _ ↦ 0) s T U ω = ⊤ := by
  simp [firstAccepted, fun j ↦ not_le.2 (hU j)]

/-- `lt_firstAccepted` requires only `0 < T 0 ω` and `0 ≤ T i ω` for all `i`. -/
example {Ω : Type*} (p : ℝ → ℝ) (U : ℕ → Ω → ℝ) (ω : Ω) :
    (0 : ℝ≥0∞) < firstAccepted p (fun _ ↦ 0) (fun i _ ↦ if i = 0 then 1 else 0) U ω :=
  lt_firstAccepted p (fun _ ↦ 0) (fun i _ ↦ if i = 0 then 1 else 0) U
    (by simp) (fun i ↦ by split_ifs <;> norm_num) (by simp)

/-- With acceptance probability `1`, marks at most `1` and nonnegative interarrival times, the
first proposal is kept. -/
theorem firstAccepted_one {Ω : Type*} (s : ℝ≥0) (T U : ℕ → Ω → ℝ) (ω : Ω)
    (hT : ∀ i, 0 ≤ T i ω) (hU : ∀ j, U j ω ≤ 1) :
    firstAccepted (fun _ ↦ 1) (fun _ ↦ (s : ℝ≥0∞)) T U ω = s + ENNReal.ofReal (T 0 ω) := by
  have h1 : arrivalTime T 1 ω = T 0 ω := by simp [arrivalTime]
  refine le_antisymm ?_ (le_iInf fun j ↦ ?_)
  · refine (iInf_le _ 0).trans ?_
    simp [hU 0, h1]
  · simp only [hU j, ↓reduceIte]
    gcongr
    rw [← h1]
    exact arrivalTime_mono T ω hT (by omega)

/-- With acceptance probability `1 / 2` and proposals at rate `2`, the first kept point after `0`
exceeds `x` with probability `e^{-x}`: it is exponential of rate `1`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T U : ℕ → Ω → ℝ}
    (hTm : ∀ i, Measurable (T i)) (hUm : ∀ i, Measurable (U i))
    (hT : ∀ i, HasLaw (T i) (expMeasure ((2 : ℝ≥0) : ℝ)) P)
    (hU : ∀ i, pdf.IsUniform (U i) (Set.Icc 0 1) P) (hind : iIndepFun (Sum.elim T U) P)
    (x : ℝ≥0) :
    P {ω | (x : ℝ≥0∞) < firstAccepted (fun _ ↦ 1 / 2) (fun _ ↦ ((0 : ℝ≥0) : ℝ≥0∞)) T U ω} =
      ENNReal.ofReal (Real.exp (-x)) := by
  rw [measure_lt_firstAccepted (by norm_num) hTm hUm hT hU hind measurable_const
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (zero_le (a := x))]
  simp only [intervalIntegral.integral_const, NNReal.coe_zero, sub_zero, smul_eq_mul]
  congr 2
  push_cast
  ring

/-- At `x = s` the survival probability is `1`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T U : ℕ → Ω → ℝ} {r : ℝ≥0}
    (hr : 0 < r) (hTm : ∀ i, Measurable (T i)) (hUm : ∀ i, Measurable (U i))
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hU : ∀ i, pdf.IsUniform (U i) (Set.Icc 0 1) P)
    (hind : iIndepFun (Sum.elim T U) P) {p : ℝ → ℝ} (hp : Measurable p)
    (hp01 : ∀ y, 0 ≤ y → p y ∈ Set.Icc 0 1) (s : ℝ≥0) :
    P {ω | (s : ℝ≥0∞) < firstAccepted p (fun _ ↦ s) T U ω} = 1 := by
  rw [measure_lt_firstAccepted hr hTm hUm hT hU hind hp hp01 le_rfl]
  simp

/-- The conditional version with the trivial σ-algebra and the start `0`. -/
example {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {T U : ℕ → Ω → ℝ} {r : ℝ≥0}
    (hr : 0 < r) (hTm : ∀ i, Measurable (T i)) (hUm : ∀ i, Measurable (U i))
    (hT : ∀ i, HasLaw (T i) (expMeasure r) P) (hU : ∀ i, pdf.IsUniform (U i) (Set.Icc 0 1) P)
    (hind : iIndepFun (Sum.elim T U) P) {p : ℝ → ℝ} (hp : Measurable p)
    (hp01 : ∀ y, 0 ≤ y → p y ∈ Set.Icc 0 1) (x : ℝ≥0) :
    P⟦{ω | (x : ℝ≥0∞) < firstAccepted p (fun _ ↦ 0) T U ω} | ⊥⟧ =ᵐ[P]
      fun _ ↦ Real.exp (-(r * ∫ y in (0 : ℝ)..x, p y)) := by
  have := hind.isProbabilityMeasure
  filter_upwards [condExp_lt_firstAccepted (m := ⊥) hr hTm hUm hT hU hind hp hp01 bot_le
    (S := fun _ ↦ 0) measurable_const (indep_bot_left _) x] with ω hω
  simpa using hω

/-! ### Independent exponential interarrival times and uniform marks on a concrete space -/

/-- The laws of the coordinates `inl i` (exponential of rate `2`) and `inr i` (uniform on
`[0, 1]`). -/
noncomputable def thinLaw : ℕ ⊕ ℕ → Measure ℝ
  | Sum.inl _ => expMeasure 2
  | Sum.inr _ => cond volume (Set.Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureThinLaw (i : ℕ ⊕ ℕ) :
    IsProbabilityMeasure (thinLaw i) := by
  rcases i with i | i
  · exact isProbabilityMeasure_expMeasure (by norm_num)
  · exact cond_isProbabilityMeasure_of_finite (by simp [Real.volume_Icc])
      (by simp [Real.volume_Icc])

/-- **Non-vacuity of the thinning hypotheses**: on the product of the laws `thinLaw`, the
coordinates `inl i` and `inr i` are measurable, mutually independent, exponential of rate `2`
and uniform on `[0, 1]`. -/
theorem thinCoord_hyps :
    (∀ i, Measurable fun ω : ℕ ⊕ ℕ → ℝ ↦ ω (Sum.inl i)) ∧
    (∀ i, Measurable fun ω : ℕ ⊕ ℕ → ℝ ↦ ω (Sum.inr i)) ∧
    (∀ i, HasLaw (fun ω : ℕ ⊕ ℕ → ℝ ↦ ω (Sum.inl i)) (expMeasure ((2 : ℝ≥0) : ℝ))
      (Measure.infinitePi thinLaw)) ∧
    (∀ i, pdf.IsUniform (fun ω : ℕ ⊕ ℕ → ℝ ↦ ω (Sum.inr i)) (Set.Icc 0 1)
      (Measure.infinitePi thinLaw)) ∧
    iIndepFun (Sum.elim (fun i (ω : ℕ ⊕ ℕ → ℝ) ↦ ω (Sum.inl i))
      (fun i (ω : ℕ ⊕ ℕ → ℝ) ↦ ω (Sum.inr i))) (Measure.infinitePi thinLaw) := by
  refine ⟨fun i ↦ measurable_pi_apply _, fun i ↦ measurable_pi_apply _, fun i ↦ ?_, fun i ↦ ?_,
    ?_⟩
  · exact ⟨(measurable_pi_apply _).aemeasurable, by
      simpa [thinLaw] using Measure.infinitePi_map_eval thinLaw (Sum.inl i)⟩
  · exact ⟨(measurable_pi_apply _).aemeasurable, by
      simpa [thinLaw] using Measure.infinitePi_map_eval thinLaw (Sum.inr i)⟩
  · have h := iIndepFun_infinitePi (P := thinLaw) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
    convert h using 1
    funext i
    rcases i with i | i <;> rfl

end MathlibExtTest.Probability.Process.PoissonProcess
