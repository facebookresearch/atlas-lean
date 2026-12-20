/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Algebra.BigOperators.Field



open scoped BigOperators ENNReal

namespace InformationTheory
namespace ErasedNoiseBit

private abbrev Prob := Set.Icc (0 : ℝ) 1

private abbrev Output := Option Bool × Bool

private noncomputable def bitWeight (p : ℝ) : Bool → ℝ
  | false => 1 - p
  | true => p

private noncomputable def outputBias (p d : ℝ) : ℝ :=
  (1 - p) * d + p * (1 - d)

private noncomputable def rowWeight (d e : ℝ) (x : Bool) : Output → ℝ
  | (none, y) => e * bitWeight d (Bool.xor x y)
  | (some z, y) =>
    if y = Bool.xor x z then (1 - e) * bitWeight d z else 0

private theorem bit_nonneg (d : Prob) (z : Bool) : 0 ≤ bitWeight d.val z := by
  cases z
  · exact sub_nonneg.mpr d.property.2
  · exact d.property.1

private theorem row_nonneg (d e : Prob) (x : Bool) (o : Output) :
    0 ≤ rowWeight d.val e.val x o := by
  obtain ⟨z, y⟩ := o
  cases z with
  | none => exact mul_nonneg e.property.1 (bit_nonneg d _)
  | some z =>
    change 0 ≤ if y = Bool.xor x z then (1 - e.val) * bitWeight d.val z else 0
    split
    · exact mul_nonneg (sub_nonneg.mpr e.property.2) (bit_nonneg d z)
    · exact le_rfl

private theorem row_sum (d e : ℝ) (x : Bool) :
    (∑ o : Output, rowWeight d e x o) = 1 := by
  cases x <;>
    simp [Fintype.sum_prod_type, Fintype.sum_option,
      rowWeight, bitWeight, Bool.xor] <;> ring

private theorem sum_real_mass {A : Type*} [Fintype A] (p : PMF A) :
    (∑ a, (p a).toReal) = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a),
    ← tsum_fintype (L := .unconditional A), p.tsum_coe, ENNReal.toReal_one]

private noncomputable def joint (u : PMF Bool) (d e : Prob) : PMF (Bool × Output) :=
  PMF.ofFintype
    (fun t => ENNReal.ofReal ((u t.1).toReal * rowWeight d.val e.val t.1 t.2))
    (by
      have hn (t : Bool × Output) :
          0 ≤ (u t.1).toReal * rowWeight d.val e.val t.1 t.2 :=
        mul_nonneg ENNReal.toReal_nonneg (row_nonneg d e t.1 t.2)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => hn t)]
      have hmass :
          (∑ t : Bool × Output, (u t.1).toReal * rowWeight d.val e.val t.1 t.2) = 1 := by
        rw [Fintype.sum_prod_type]
        simpa only [← Finset.mul_sum, row_sum, mul_one] using sum_real_mass u
      rw [hmass, ENNReal.ofReal_one])

private theorem joint_mass (u : PMF Bool) (d e : Prob) (x : Bool) (o : Output) :
    ((joint u d e) (x, o)).toReal =
      (u x).toReal * rowWeight d.val e.val x o := by
  change (ENNReal.ofReal ((u x).toReal * rowWeight d.val e.val x o)).toReal = _
  exact ENNReal.toReal_ofReal
    (mul_nonneg ENNReal.toReal_nonneg (row_nonneg d e x o))

private theorem false_mass (u : PMF Bool) :
    (u false).toReal = 1 - (u true).toReal := by
  have h := sum_real_mass u
  rw [Fintype.sum_bool] at h
  linarith

private theorem input_entropy (u : PMF Bool) :
    (∑ x, Real.negMulLog ((u x).toReal)) = Real.binEntropy (u true).toReal := by
  rw [Fintype.sum_bool, false_mass, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

-- On a reveal, the pair (z,y) determines x, so its mass factors into
-- reveal probability, noise-bit mass, and input-bit mass.
private noncomputable def outWeight (p d e : ℝ) : Output → ℝ
  | (none, y) => e * bitWeight (outputBias p d) y
  | (some z, y) => (1 - e) * bitWeight d z * bitWeight p (Bool.xor z y)

private theorem mix_rows (u : PMF Bool) (d e : ℝ) (o : Output) :
    (∑ x, (u x).toReal * rowWeight d e x o) =
      outWeight (u true).toReal d e o := by
  obtain ⟨s, y⟩ := o
  cases s with
  | none =>
    cases y <;>
      simp [rowWeight, outWeight, outputBias, bitWeight,
        Bool.xor, false_mass] <;> ring
  | some z =>
    cases z <;> cases y <;>
      simp [rowWeight, outWeight, bitWeight, Bool.xor,
        false_mass] <;> ring

private theorem row_entropy (d e : ℝ) (x : Bool) :
    (∑ o : Output, Real.negMulLog (rowWeight d e x o)) =
      Real.binEntropy e + Real.binEntropy d := by
  cases x <;>
    simp [Fintype.sum_prod_type, Fintype.sum_option,
      rowWeight, bitWeight, Bool.xor, Real.negMulLog_mul,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] <;> ring

private theorem out_entropy (p d e : ℝ) :
    (∑ o : Output, Real.negMulLog (outWeight p d e o)) =
      Real.binEntropy e + (1 - e) * Real.binEntropy d +
        (1 - e) * Real.binEntropy p + e * Real.binEntropy (outputBias p d) := by
  simp [Fintype.sum_prod_type, Fintype.sum_option,
    outWeight, bitWeight, Bool.xor, Real.negMulLog_mul,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]; ring

private theorem joint_entropy (u : PMF Bool) (d e : Prob) :
    (∑ t : Bool × Output, Real.negMulLog (((joint u d e) t).toReal)) =
      Real.binEntropy (u true).toReal + (Real.binEntropy e.val + Real.binEntropy d.val) := by
  have splitTerm (a b : ℝ) :
      Real.negMulLog (a * b) = b * Real.negMulLog a + a * Real.negMulLog b := by
    rw [Real.negMulLog_mul]
  calc
    _ = ∑ x : Bool, ∑ o : Output,
          Real.negMulLog ((u x).toReal * rowWeight d.val e.val x o) := by
      rw [Fintype.sum_prod_type]
      simp only [joint_mass]
    _ = ∑ x : Bool, (Real.negMulLog ((u x).toReal) +
          (u x).toReal * (Real.binEntropy e.val + Real.binEntropy d.val)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [splitTerm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        row_sum, one_mul, row_entropy]
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_real_mass, one_mul, input_entropy]

end ErasedNoiseBit

open ErasedNoiseBit

private theorem erased_noise_bit_information (u : PMF Bool) (d e : Prob) :
    finiteMutualInformation (joint u d e) =
      ((1 - e.val) * Real.binEntropy (u true).toReal +
        e.val * (Real.binEntropy (outputBias (u true).toReal d.val) -
          Real.binEntropy d.val)) / Real.log 2 := by
  let J := joint u d e
  have hf (x : Bool) : ((J.map Prod.fst) x).toReal = (u x).toReal := by
    rw [PMF.toReal_map_fst_apply]
    change (∑ o : Output, ((joint u d e) (x, o)).toReal) = _
    simp only [ErasedNoiseBit.joint_mass, ← Finset.mul_sum, ErasedNoiseBit.row_sum, mul_one]
  have hs (o : Output) : ((J.map Prod.snd) o).toReal =
      ErasedNoiseBit.outWeight (u true).toReal d.val e.val o := by
    rw [PMF.toReal_map_snd_apply]
    change (∑ x : Bool, ((joint u d e) (x, o)).toReal) = _
    simpa only [ErasedNoiseBit.joint_mass] using
      ErasedNoiseBit.mix_rows u d.val e.val o
  have hj : (∑ t : Bool × Output, Real.negMulLog ((J t).toReal)) =
      Real.binEntropy (u true).toReal + (Real.binEntropy e.val + Real.binEntropy d.val) :=
    ErasedNoiseBit.joint_entropy u d e
  change finiteMutualInformation J = _
  rw [finiteMutualInformation_eq]
  unfold shannonEntropy
  simp_rw [hf, hs]
  rw [ErasedNoiseBit.input_entropy, ErasedNoiseBit.out_entropy, hj]
  ring

private theorem capacity (d e : Prob) :
    IsGreatest (Set.range (fun u : PMF Bool => finiteMutualInformation (joint u d e)))
      (1 - e.val * Real.binEntropy d.val / Real.log 2) ∧
    finiteMutualInformation (joint (PMF.uniformFintype Bool) d e) =
      1 - e.val * Real.binEntropy d.val / Real.log 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : ((PMF.uniformFintype Bool) true).toReal = (2 : ℝ)⁻¹ := by
    norm_num [PMF.uniformFintype_apply, ENNReal.toReal_inv]
  have hm : outputBias (2 : ℝ)⁻¹ d.val = (2 : ℝ)⁻¹ := by
    unfold outputBias
    ring
  have hfair : finiteMutualInformation (joint (PMF.uniformFintype Bool) d e) =
      1 - e.val * Real.binEntropy d.val / Real.log 2 := by
    rw [erased_noise_bit_information, hb, hm, Real.binEntropy_two_inv]
    field_simp [hlog.ne'] ; ring
  refine ⟨⟨⟨PMF.uniformFintype Bool, hfair⟩, ?_⟩, hfair⟩
  rintro _ ⟨u, rfl⟩
  change finiteMutualInformation (joint u d e) ≤ _
  rw [erased_noise_bit_information]
  have h₁ : Real.binEntropy (u true).toReal ≤ Real.log 2 := Real.binEntropy_le_log_two
  have h₂ : Real.binEntropy (outputBias (u true).toReal d.val) ≤ Real.log 2 :=
    Real.binEntropy_le_log_two
  have hnum :
      (1 - e.val) * Real.binEntropy (u true).toReal +
          e.val * (Real.binEntropy (outputBias (u true).toReal d.val) -
            Real.binEntropy d.val) ≤ Real.log 2 - e.val * Real.binEntropy d.val := by
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr e.property.2),
      mul_le_mul_of_nonneg_left h₂ e.property.1]
  calc
    _ ≤ (Real.log 2 - e.val * Real.binEntropy d.val) / Real.log 2 :=
      div_le_div_of_nonneg_right hnum hlog.le
    _ = _ := by field_simp [hlog.ne']

/-- **Revealing a crossover bit except for erasures costs only the unrevealed noise entropy.**
Let the input be a bit with one-probability $p$, the independent crossover probability $d$,
and the independent probability of hiding the noise bit $e$, all in $[0,1]$. The receiver
observes the flipped bit as well as the crossover bit when revealed. Put $q=(1-p)d+p(1-d)$.
In bits the mutual information is $[(1-e)h(p)+e(h(q)-h(d))]/\log 2$, with binary entropy
$h$ in nats. Its maximum over input laws is $1-e h(d)/\log 2$, attained by a fair input.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.35(a), p. 471, asks for the ordinary capacity with
interior crossover and erasure probabilities. The six-output joint law, all-input formula
and one-use information maximum including endpoints are proved here; no feedback is assumed.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erased_noise_bit_capacity (d e : Set.Icc (0 : ℝ) 1) :
    let b := fun (z : Bool) => if z then d.val else 1-d.val
    ∃ J : PMF Bool → PMF (Bool × (Option Bool × Bool)),
      (∀ u x k y, ((J u) (x,k,y)).toReal = (u x).toReal * (match k with
        | none => e.val * b (Bool.xor x y)
        | some z => if y = Bool.xor x z then (1-e.val) * b z else 0)) ∧
      (∀ u, let p := (u true).toReal
        finiteMutualInformation (J u) = ((1-e.val)*Real.binEntropy p +
          e.val*(Real.binEntropy ((1-p)*d.val+p*(1-d.val))-Real.binEntropy d.val))/Real.log 2) ∧
      IsGreatest (Set.range (fun u => finiteMutualInformation (J u)))
        (1-e.val*Real.binEntropy d.val/Real.log 2) ∧
      finiteMutualInformation (J (PMF.uniformFintype Bool)) =
        1-e.val*Real.binEntropy d.val/Real.log 2 := by
  intro b
  refine ⟨fun u => joint u d e,?_,fun u => erased_noise_bit_information u d e,capacity d e⟩
  intro u x k y
  rw [joint_mass]
  cases k with
  | none => cases x <;> cases y <;> rfl
  | some z => cases z <;> rfl

end InformationTheory
