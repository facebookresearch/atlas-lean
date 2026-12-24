/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.HQC
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Expect

import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Non-explicit pseudorandom generators

`Cslib.Complexity.exists_nonexplicit_prg` proves that there is an absolute constant `C > 0`
such that, for every `T > 0`, `ε > 0`, `m ≤ T`, and seed length
`ℓ > C (log₂ T + log₂ (1 / ε))`, some function from `ℓ` bits to `m` bits works for every
single-output NAND circuit with `m` inputs and at most `T` gates. For each such circuit, its
acceptance probabilities on the image of a uniform seed and on a uniform `m`-bit input differ
by strictly less than `ε`. The same generator works for every circuit. No efficiency of the
generator is asserted.

## Main results

* `Cslib.Complexity.exists_nonexplicit_prg`: a single generator fools every circuit in the bound.

## Implementation

`Cslib.Complexity.uniform_integral` connects uniform sampling to finite averages.
`Cslib.Complexity.exact_generator` handles seeds at least as long as the output, and
`Cslib.Complexity.advantage_le_one` handles errors greater than one.
`Cslib.Complexity.sample_tail` applies Hoeffding's inequality, and
`Cslib.Complexity.exists_sample` takes a union bound over finitely many tests.
`Cslib.Complexity.circuitCode` and `Cslib.Complexity.circuitCode_injective` encode bounded circuits;
`Cslib.Complexity.boundedCircuitFintype` makes bounded circuits a finite type through
`Cslib.Complexity.circuitCode`, and `Cslib.Complexity.circuit_count` bounds their number by
`(2 * T) ^ (2 * T + 2)` when `0 < T` and `m ≤ T`.
`Cslib.Complexity.seed_sample_bound` and `Cslib.Complexity.union_bound_lt_one` show that, for
`2 ≤ T`, `0 < ε ≤ 1`, and the seed bound with `C = 16`, the probability that some test fails is
strictly less than one (the main proof handles `ε > 1` and `m ≤ ℓ` separately before using them).

## References

B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
Definition 20.9, p. 571, and Lemma 20.12, p. 577 (not read; unverified).
-/

@[expose] public section

namespace Cslib.Complexity

open scoped BigOperators
open MeasureTheory ProbabilityTheory
open Cslib.Crypto.HQC (NANDCircuit)
open Cslib.Probability.PMF (uniformOfFintype)

private theorem uniform_integral (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (f : α → ℝ) :
    ∫ x, f x ∂(uniformOfFintype α).toMeasure = 𝔼 x, f x := by
  rw [PMF.integral_eq_sum, Fintype.expect_eq_sum_div_card]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  rw [← Finset.mul_sum, div_eq_inv_mul]

private theorem exact_generator (ℓ m : ℕ) (h : m ≤ ℓ) :
    ∃ G : (Fin ℓ → Bool) → Fin m → Bool, ∀ f : (Fin m → Bool) → ℝ,
      (𝔼 s, f (G s)) = 𝔼 r, f r := by
  classical
  let e : (Fin ℓ → Bool) ≃ ((Fin m → Bool) × (Fin (ℓ - m) → Bool)) :=
    Fintype.equivOfCardEq (by simp [← pow_add, Nat.add_sub_of_le h])
  refine ⟨fun s => (e s).1, fun f => ?_⟩
  rw [Fintype.expect_equiv e _ (fun p => f p.1) (fun _ => rfl)]
  rw [← Finset.univ_product_univ, Finset.expect_product]
  simp only [Fintype.expect_const]

private theorem advantage_le_one (ℓ m : ℕ) (G : (Fin ℓ → Bool) → Fin m → Bool)
    (f : (Fin m → Bool) → Bool) :
    |(𝔼 s, if f (G s) then (1 : ℝ) else 0) -
      (𝔼 r, if f r then (1 : ℝ) else 0)| ≤ 1 := by
  have ha : (𝔼 s, if f (G s) then (1 : ℝ) else 0) ∈ Set.Icc 0 1 :=
    ⟨Finset.expect_nonneg (fun _ _ => by split <;> norm_num),
      Finset.expect_le Finset.univ_nonempty (fun _ _ => by split <;> norm_num)⟩
  have hb : (𝔼 r, if f r then (1 : ℝ) else 0) ∈ Set.Icc 0 1 :=
    ⟨Finset.expect_nonneg (fun _ _ => by split <;> norm_num),
      Finset.expect_le Finset.univ_nonempty (fun _ _ => by split <;> norm_num)⟩
  exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private theorem sample_tail (α ι : Type*) [Fintype α] [Nonempty α]
    [Fintype ι] [Nonempty ι] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : α → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) (ε : ℝ) (hε : 0 ≤ ε) :
    (Measure.pi (fun _ : ι => (uniformOfFintype α).toMeasure)).real
      {s | ε ≤ |(𝔼 i, f (s i)) - (𝔼 x, f x)|} ≤
        2 * Real.exp (-2 * ε ^ 2 * Fintype.card ι) := by
  classical
  let ν := (uniformOfFintype α).toMeasure
  let μ := Measure.pi (fun _ : ι => ν)
  let a := 𝔼 x, f x
  let X : α → ℝ := fun x => f x - a
  have hm : Measurable f := measurable_of_countable f
  have hs : HasSubgaussianMGF X (1 / 4) ν := by
    have h := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable
      (Filter.Eventually.of_forall hf) (μ := ν)
    norm_num [ν, uniform_integral, X, a] at h ⊢
    exact h
  have hi : iIndepFun (fun i (s : ι → α) => X (s i)) μ :=
    iIndepFun_pi (fun _ => (hm.sub_const a).aemeasurable)
  have ht : ∀ i : ι, HasSubgaussianMGF (fun s : ι → α => X (s i)) (1 / 4) μ := by
    intro i
    have hmap := (measurePreserving_eval (fun _ : ι => ν) i).map_eq
    have h : HasSubgaussianMGF X (1 / 4) (μ.map (Function.eval i)) := by
      rwa [hmap]
    exact HasSubgaussianMGF.of_map (μ := μ) (X := X)
      (Y := fun s : ι → α => s i) (c := (1 / 4 : NNReal))
      ((measurable_pi_apply i) : Measurable (fun s : ι → α => s i)).aemeasurable h
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hi
    (s := Finset.univ) (c := fun _ => 1 / 4) (fun i _ => ht i)
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have heq : ∀ s : ι → α, (∑ i, X (s i)) =
      (Fintype.card ι : ℝ) * ((𝔼 i, f (s i)) - a) := by
    intro s
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_sub]
    rw [Fintype.card_mul_expect]
  have hright := hsum.measure_ge_le (mul_nonneg hn.le hε)
  have hleft := hsum.neg.measure_ge_le (mul_nonneg hn.le hε)
  have hbound : -(Fintype.card ι * ε) ^ 2 /
      (2 * (↑(∑ _i : ι, (1 / 4 : NNReal)) : ℝ)) =
      -2 * ε ^ 2 * Fintype.card ι := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [ne_of_gt hn]
    ring
  rw [hbound] at hright hleft
  have hset : {s : ι → α | ε ≤ |(𝔼 i, f (s i)) - a|} =
      {s | Fintype.card ι * ε ≤ ∑ i, X (s i)} ∪
        {s | Fintype.card ι * ε ≤ -(∑ i, X (s i))} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_union, heq, le_abs]
    constructor
    · rintro (h | h)
      · left
        nlinarith
      · right
        nlinarith
    · rintro (h | h)
      · left
        nlinarith
      · right
        nlinarith
  change μ.real {s | ε ≤ |(𝔼 i, f (s i)) - a|} ≤ _
  rw [hset]
  change μ.real {s | Fintype.card ι * ε ≤ -(∑ i, X (s i))} ≤ _ at hleft
  exact (measureReal_union_le _ _).trans (by linarith [hright, hleft])

private def circuitCode (T m : ℕ) (hn : 0 < m + T)
    (D : {D : NANDCircuit m 1 // D.gates.length ≤ T}) :
    Fin (T + 1) × (Fin T → Fin (m + T) × Fin (m + T)) × Fin (m + T) :=
  (⟨D.val.gates.length, by omega⟩,
    (fun i => if hi : i.val < D.val.gates.length then
      (⟨(D.val.gates[i.val]).1, by have h := (D.val.acyclic i.val hi).1; omega⟩,
        ⟨(D.val.gates[i.val]).2, by have h := (D.val.acyclic i.val hi).2; omega⟩)
    else (⟨0, hn⟩, ⟨0, hn⟩)),
    ⟨(D.val.output 0).val, by have h := (D.val.output 0).isLt; omega⟩)

private theorem circuitCode_injective (T m : ℕ) (hn : 0 < m + T) :
    Function.Injective (circuitCode T m hn) := by
  intro D E h
  rcases D with ⟨⟨dg, da, dout⟩, db⟩
  rcases E with ⟨⟨eg, ea, eout⟩, eb⟩
  have hlen : dg.length = eg.length := congrArg (fun c => c.1.val) h
  have hg : dg = eg := by
    apply List.ext_getElem hlen
    intro i hi hj
    have hiT : i < T := lt_of_lt_of_le hi db
    have hc := congrFun (congrArg (fun c => c.2.1) h) ⟨i, hiT⟩
    simpa [circuitCode, hi, hj, Prod.ext_iff, Fin.ext_iff] using hc
  subst eg
  have ho : (dout 0).val = (eout 0).val := congrArg (fun c => c.2.2.val) h
  have hout : dout = eout := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact Fin.ext ho
  cases hout
  rfl

private theorem exists_sample (α ι δ : Type*) [Fintype α] [Nonempty α]
    [Fintype ι] [Nonempty ι] [Fintype δ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : δ → α → ℝ) (hf : ∀ d x, f d x ∈ Set.Icc 0 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hbound : Fintype.card δ * (2 * Real.exp (-2 * ε ^ 2 * Fintype.card ι)) < 1) :
    ∃ s : ι → α, ∀ d, |(𝔼 i, f d (s i)) - (𝔼 x, f d x)| < ε := by
  classical
  let μ := Measure.pi (fun _ : ι => (uniformOfFintype α).toMeasure)
  let bad : δ → Set (ι → α) := fun d =>
    {s | ε ≤ |(𝔼 i, f d (s i)) - (𝔼 x, f d x)|}
  have hbad : μ.real (⋃ d, bad d) ≤
      Fintype.card δ * (2 * Real.exp (-2 * ε ^ 2 * Fintype.card ι)) := by
    apply (measureReal_iUnion_fintype_le bad).trans
    calc ∑ d, μ.real (bad d)
        ≤ ∑ _d : δ, 2 * Real.exp (-2 * ε ^ 2 * Fintype.card ι) :=
          Finset.sum_le_sum (fun d _ => sample_tail α ι (f d) (hf d) ε hε)
      _ = _ := by simp
  by_contra! h
  have hall : (⋃ d, bad d) = Set.univ := by
    ext s
    simpa only [bad, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true] using h s
  rw [hall] at hbad
  have hone : μ.real Set.univ = 1 := by simp [Measure.real, μ]
  rw [hone] at hbad
  exact (not_le_of_gt hbound) hbad

private noncomputable abbrev boundedCircuitFintype (T m : ℕ) (hn : 0 < m + T) :
    Fintype {D : NANDCircuit m 1 // D.gates.length ≤ T} :=
  Fintype.ofInjective (circuitCode T m hn) (circuitCode_injective T m hn)

private theorem circuit_count (T m : ℕ) (hT : 0 < T) (hm : m ≤ T)
    [Fintype {D : NANDCircuit m 1 // D.gates.length ≤ T}] :
    Fintype.card {D : NANDCircuit m 1 // D.gates.length ≤ T} ≤ (2 * T) ^ (2 * T + 2) := by
  have hn : 0 < m + T := by omega
  have h := Fintype.card_le_of_injective (circuitCode T m hn) (circuitCode_injective T m hn)
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at h
  calc Fintype.card {D : NANDCircuit m 1 // D.gates.length ≤ T}
      ≤ (T + 1) * ((m + T) * (m + T)) ^ T * (m + T) := by
        simpa only [mul_assoc] using h
    _ ≤ (2 * T) * ((2 * T) * (2 * T)) ^ T * (2 * T) := by
      gcongr <;> omega
    _ = (2 * T) ^ (2 * T + 2) := by
      rw [← pow_two, ← pow_mul, show 2 * T + 2 = (2 * T + 1) + 1 by omega,
        pow_succ, pow_succ]
      ac_rfl

private theorem seed_sample_bound (T ℓ : ℕ) (ε : ℝ) (hT : 2 ≤ T)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hseed : 16 * (Real.logb 2 T + Real.logb 2 (1 / ε)) < ℓ) :
    16 * (T : ℝ) ^ 2 < (2 : ℝ) ^ ℓ * ε ^ 2 := by
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTp : (0 : ℝ) < T := by linarith
  have hlogT : 1 ≤ Real.logb 2 T := by
    have h := (Real.logb_le_logb (b := 2) (by norm_num) (by norm_num) hTp).mpr hTr
    simpa using h
  have hlogε : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ hε).mpr (by simpa using hε1))
  have hlog16 : Real.logb 2 16 = 4 := by
    have h := Real.logb_pow 2 2 4
    norm_num at h
    exact h
  have hlog : Real.logb 2 (16 * (T : ℝ) ^ 2 / ε ^ 2) < ℓ := by
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_mul (by norm_num) (by positivity), hlog16, Real.logb_pow, Real.logb_pow]
    have hinv : Real.logb 2 (1 / ε) = -Real.logb 2 ε := by
      rw [Real.logb_div (by norm_num) (ne_of_gt hε), Real.logb_one, zero_sub]
    norm_num
    linarith
  have hpow := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 16 * (T : ℝ) ^ 2 / ε ^ 2)).mp hlog
  rw [Real.rpow_natCast] at hpow
  exact (div_lt_iff₀ (sq_pos_of_pos hε)).mp hpow

private theorem union_bound_lt_one (T ℓ : ℕ) (ε : ℝ) (hT : 2 ≤ T)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hseed : 16 * (Real.logb 2 T + Real.logb 2 (1 / ε)) < ℓ) :
    ((2 * T) ^ (2 * T + 2) : ℝ) *
      (2 * Real.exp (-2 * ε ^ 2 * (2 : ℝ) ^ ℓ)) < 1 := by
  have hTr : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hn := seed_sample_bound T ℓ ε hT hε hε1 hseed
  have hp : 0 < (2 : ℝ) * (2 * T) ^ (2 * T + 2) := by positivity
  have hlog : Real.log (2 * (2 * T : ℝ) ^ (2 * T + 2)) ≤ 8 * (T : ℝ) ^ 2 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have ht := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * T)
    have hmul := mul_le_mul_of_nonneg_left ht
      (by positivity : (0 : ℝ) ≤ (2 * T + 2 : ℕ))
    push_cast at hmul ⊢
    nlinarith
  calc ((2 * T) ^ (2 * T + 2) : ℝ) * (2 * Real.exp (-2 * ε ^ 2 * (2 : ℝ) ^ ℓ))
      = Real.exp (Real.log (2 * (2 * T : ℝ) ^ (2 * T + 2)) -
          2 * ε ^ 2 * (2 : ℝ) ^ ℓ) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hp]
        rw [show -2 * ε ^ 2 * (2 : ℝ) ^ ℓ = -(2 * ε ^ 2 * (2 : ℝ) ^ ℓ) by ring]
        ring
    _ < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith [hlog, hn])
    _ = 1 := Real.exp_zero

/-- **Existence of non-explicit pseudorandom generators.** There is an absolute $C>0$ such that
for positive circuit size bound $T$, error $\varepsilon>0$, output length $m\le T$, and seed
length $\ell>C(\log_2 T+\log_2(1/\varepsilon))$, a function from $\ell$ bits to $m$ bits
fools every single-output NAND circuit with at most $T$ gates: its acceptance probabilities
on a uniform seed's image and on a uniform $m$-bit input differ by strictly less than
$\varepsilon$. The same generator works for every circuit. No efficiency of the generator
is asserted.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
Definition 20.9, p. 571, and Lemma 20.12, p. 577 (not read; unverified). -/
public theorem exists_nonexplicit_prg :
    ∃ C : ℝ, 0 < C ∧ ∀ (T ℓ m : ℕ) (ε : ℝ), 0 < T → 0 < ε → m ≤ T →
      C * (Real.logb 2 T + Real.logb 2 (1 / ε)) < ℓ →
      ∃ G : (Fin ℓ → Bool) → Fin m → Bool, ∀ D : NANDCircuit m 1, D.gates.length ≤ T →
        |(𝔼 s : Fin ℓ → Bool, if D.eval (G s) 0 then (1 : ℝ) else 0) -
          (𝔼 r : Fin m → Bool, if D.eval r 0 then (1 : ℝ) else 0)| < ε
    := by
  classical
  refine ⟨16, by norm_num, ?_⟩
  intro T ℓ m ε hT hε hm hseed
  by_cases hε1 : 1 < ε
  · refine ⟨fun _ _ => false, fun D _ => ?_⟩
    exact (advantage_le_one ℓ m _ (fun r => D.eval r 0)).trans_lt hε1
  have hεle : ε ≤ 1 := le_of_not_gt hε1
  by_cases hml : m ≤ ℓ
  · obtain ⟨G, hG⟩ := exact_generator ℓ m hml
    refine ⟨G, fun D _ => ?_⟩
    rw [hG (fun r => if D.eval r 0 then (1 : ℝ) else 0), sub_self, abs_zero]
    exact hε
  have hlogT : 0 ≤ Real.logb 2 T :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hT)
  have hlogε : 0 ≤ Real.logb 2 (1 / ε) :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ hε).mpr (by simpa using hεle))
  have hℓ : 0 < ℓ := by
    have h : (0 : ℝ) < ℓ := by nlinarith
    exact_mod_cast h
  have hT2 : 2 ≤ T := by omega
  let : MeasurableSpace (Fin m → Bool) := ⊤
  let : Fintype {D : NANDCircuit m 1 // D.gates.length ≤ T} :=
    boundedCircuitFintype T m (by omega)
  have hcount : (Fintype.card {D : NANDCircuit m 1 // D.gates.length ≤ T} : ℝ) ≤
      (2 * T : ℝ) ^ (2 * T + 2) := by exact_mod_cast circuit_count T m hT hm
  have hbound : Fintype.card {D : NANDCircuit m 1 // D.gates.length ≤ T} *
      (2 * Real.exp (-2 * ε ^ 2 * Fintype.card (Fin ℓ → Bool))) < 1 := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_right hcount (by positivity)).trans_lt
      (union_bound_lt_one T ℓ ε hT2 hε hεle hseed)
  obtain ⟨G, hG⟩ := exists_sample (Fin m → Bool) (Fin ℓ → Bool)
    {D : NANDCircuit m 1 // D.gates.length ≤ T}
    (fun D r => if D.val.eval r 0 then (1 : ℝ) else 0)
    (fun _ _ => by constructor <;> split <;> norm_num) ε hε.le hbound
  exact ⟨G, fun D hD => hG ⟨D, hD⟩⟩

end Cslib.Complexity

end
