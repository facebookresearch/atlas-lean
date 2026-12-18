/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators Topology
open Filter

namespace InformationTheory.ErasedMarkov

private def emission (d : ℝ) (b : Bool) (z : Fin 3) : ℝ :=
  if z = 0 then d else if z = (if b then 2 else 1) then 1-d else 0

private def wordMass (t d : ℝ) : (n : ℕ) → ℝ → (Fin n → Fin 3) → ℝ
  | 0, _, _ => 1
  | n+1, u, x =>
      (1-u) * emission d false (x 0) * wordMass t d n t (Fin.tail x) +
        u * emission d true (x 0) * wordMass t d n (1-t) (Fin.tail x)

private noncomputable def blockEntropy (t d : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  ∑ w : Fin n → Fin 3, Real.negMulLog (wordMass t d n u w)

private def advance (t u : ℝ) : ℝ := (1-u)*t + u*(1-t)

private lemma word_affine (t d : ℝ) (n : ℕ) (u a b : ℝ) (w : Fin n → Fin 3) :
    wordMass t d n ((1-u)*a + u*b) w =
      (1-u)*wordMass t d n a w + u*wordMass t d n b w := by
  cases n <;> simp only [wordMass] <;> ring

private lemma erase_cons (t d u : ℝ) (n : ℕ) (w : Fin n → Fin 3) :
    wordMass t d (n+1) u (Fin.cons 0 w) =
      d * wordMass t d n (advance t u) w := by
  unfold advance
  rw [word_affine t d n u t (1-t) w]
  simp [wordMass, emission, Fin.tail_cons]; ring

private lemma zero_cons (t d u : ℝ) (n : ℕ) (w : Fin n → Fin 3) :
    wordMass t d (n+1) u (Fin.cons 1 w) =
      ((1-d)*(1-u)) * wordMass t d n t w := by
  norm_num [wordMass, emission, Fin.tail_cons]; ring_nf; simp

private lemma one_cons (t d u : ℝ) (n : ℕ) (w : Fin n → Fin 3) :
    wordMass t d (n+1) u (Fin.cons 2 w) =
      ((1-d)*u) * wordMass t d n (1-t) w := by
  norm_num [wordMass, emission, Fin.tail_cons]; ring_nf; simp

private lemma sum_words (n : ℕ) (f : (Fin (n + 1) → Fin 3) → ℝ) :
    (∑ w, f w) =
      (∑ w : Fin n → Fin 3, f (Fin.cons 0 w)) +
      (∑ w : Fin n → Fin 3, f (Fin.cons 1 w)) +
      (∑ w : Fin n → Fin 3, f (Fin.cons 2 w)) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)).sum_comp f,
    Fintype.sum_prod_type, Fin.sum_univ_three]; rfl

private theorem wordMass_sum (t d : ℝ) (n : ℕ) (u : ℝ) :
    (∑ w : Fin n → Fin 3, wordMass t d n u w) = 1 := by
  classical
  induction n generalizing u with
  | zero =>
      simp [wordMass]
  | succ n ih =>
      rw [sum_words]
      simp only [erase_cons, zero_cons, one_cons, ← Finset.mul_sum, ih, mul_one]
      ring

private theorem wordMass_nonneg {t d : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hd : 0 ≤ d ∧ d ≤ 1) (n : ℕ) :
    ∀ (u : ℝ), 0 ≤ u → u ≤ 1 → ∀ w, 0 ≤ wordMass t d n u w := by
  have hem (b : Bool) (z : Fin 3) : 0 ≤ emission d b z := by
    unfold emission
    split_ifs <;> linarith [hd.1, hd.2]
  induction n with
  | zero => intro u hu hu' w; simp [wordMass]
  | succ n ih =>
      intro u hu hu' w
      change 0 ≤
        (1-u) * emission d false (w 0) * wordMass t d n t (Fin.tail w) +
        u * emission d true (w 0) * wordMass t d n (1-t) (Fin.tail w)
      exact add_nonneg
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hu') (hem _ _))
          (ih t ht.1 ht.2 _))
        (mul_nonneg (mul_nonneg hu (hem _ _))
          (ih (1-t) (sub_nonneg.mpr ht.2) (by linarith [ht.1]) _))

private lemma entropy_zero (t d u : ℝ) : blockEntropy t d 0 u = 0 := by
  simp [blockEntropy, wordMass, Real.negMulLog]

private lemma scaled_entropy (t d u c : ℝ) (n : ℕ) :
    (∑ w : Fin n → Fin 3, Real.negMulLog (c * wordMass t d n u w)) =
      Real.negMulLog c + c * blockEntropy t d n u := by
  unfold blockEntropy
  simp only [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, wordMass_sum, one_mul]

private lemma entropy_succ (t d : ℝ) (n : ℕ) (u : ℝ) :
    blockEntropy t d (n+1) u =
      Real.binEntropy d + (1-d) * Real.binEntropy u +
      d * blockEntropy t d n (advance t u) +
      ((1-d)*(1-u)) * blockEntropy t d n t +
      ((1-d)*u) * blockEntropy t d n (1-t) := by
  calc
    _ =
        (∑ w : Fin n → Fin 3, Real.negMulLog (wordMass t d (n+1) u (Fin.cons 0 w))) +
        (∑ w : Fin n → Fin 3, Real.negMulLog (wordMass t d (n+1) u (Fin.cons 1 w))) +
        (∑ w : Fin n → Fin 3, Real.negMulLog (wordMass t d (n+1) u (Fin.cons 2 w))) :=
      sum_words n _
    _ = _ := by
      simp only [erase_cons, zero_cons, one_cons]
      rw [scaled_entropy,scaled_entropy,scaled_entropy]
      simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_mul]
      ring

-- Hidden-one probability after n unobserved transitions from prior u.
private noncomputable def biasAfter (t : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  1/2 + (u-1/2) * (1-2*t)^n

private noncomputable def gapFlip (t : ℝ) (j : ℕ) : ℝ :=
  (1 - (1-2*t)^(j+1))/2

private noncomputable def incrementFormula (t d : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  Real.binEntropy d + (1-d) *
    (d^n * Real.binEntropy (biasAfter t n u) +
      (1-d) * ∑ j ∈ Finset.range n, d^j * Real.binEntropy (gapFlip t j))

private lemma increment_rec (t d : ℝ) (n : ℕ) (u : ℝ) :
    incrementFormula t d (n+1) u =
      d * incrementFormula t d n (advance t u) +
      ((1-d)*(1-u)) * incrementFormula t d n t +
      ((1-d)*u) * incrementFormula t d n (1-t) := by
  have ha : biasAfter t (n+1) u = biasAfter t n (advance t u) := by
    unfold biasAfter advance
    rw [pow_succ]
    ring
  have hb : biasAfter t n t = gapFlip t n := by
    unfold biasAfter gapFlip
    rw [pow_succ]
    ring
  have hc : biasAfter t n (1-t) = 1-gapFlip t n := by
    unfold biasAfter gapFlip
    rw [pow_succ]
    ring
  simp only [incrementFormula, ha, hb, hc, Real.binEntropy_one_sub,
    Finset.sum_range_succ, pow_succ]
  ring

private lemma entropy_increment (t d : ℝ) (n : ℕ) (u : ℝ) :
    blockEntropy t d (n+1) u - blockEntropy t d n u =
      incrementFormula t d n u := by
  induction n generalizing u with
  | zero =>
      rw [entropy_succ]
      simp [entropy_zero, incrementFormula, biasAfter]
  | succ n ih =>
      calc
        _ = d * (blockEntropy t d (n+1) (advance t u) -
                   blockEntropy t d n (advance t u)) +
            ((1-d)*(1-u)) * (blockEntropy t d (n+1) t - blockEntropy t d n t) +
            ((1-d)*u) * (blockEntropy t d (n+1) (1-t) -
                          blockEntropy t d n (1-t)) := by
                rw [entropy_succ t d (n+1) u, entropy_succ t d n u]
                ring
        _ = _ := by
          rw [ih (advance t u), ih t, ih (1-t), ← increment_rec]

private lemma gap_mem {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (j : ℕ) :
    0 ≤ gapFlip t j ∧ gapFlip t j ≤ 1 := by
  have hb : |1-2*t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hp : |(1-2*t)^(j+1)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hb
  unfold gapFlip
  constructor <;> linarith [(abs_le.mp hp).1, (abs_le.mp hp).2]

private lemma gap_summable {t d : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hd : 0 ≤ d ∧ d < 1) :
    Summable (fun j : ℕ => d^j * Real.binEntropy (gapFlip t j)) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
    ((summable_geometric_of_lt_one hd.1 hd.2).mul_right (Real.log 2))
  · exact mul_nonneg (pow_nonneg hd.1 j)
      (Real.binEntropy_nonneg (gap_mem ht j).1 (gap_mem ht j).2)
  · exact mul_le_mul_of_nonneg_left Real.binEntropy_le_log_two (pow_nonneg hd.1 j)

private theorem limit_formula {t d : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hd : 0 ≤ d ∧ d < 1) :
    Summable (fun j : ℕ => d^j * Real.binEntropy (gapFlip t j)) ∧
    Tendsto (fun n : ℕ => blockEntropy t d n (1/2) / (n : ℝ)) atTop
      (𝓝 (Real.binEntropy d +
        (1-d)^2 * ∑' j : ℕ, d^j * Real.binEntropy (gapFlip t j))) := by
  have hs := gap_summable ht hd
  refine ⟨hs, ?_⟩
  let s : ℝ := ∑' j : ℕ, d^j * Real.binEntropy (gapFlip t j)
  have hsum : Tendsto
      (fun n : ℕ => ∑ j ∈ Finset.range n, d^j * Real.binEntropy (gapFlip t j))
      atTop (𝓝 s) := hs.hasSum.tendsto_sum_nat
  have hpow : Tendsto (fun n : ℕ => d^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hd.1 hd.2
  have hfair (n : ℕ) : biasAfter t n (1/2) = 1/2 := by simp [biasAfter]
  have hinc : Tendsto (fun n : ℕ => incrementFormula t d n (1/2)) atTop
      (𝓝 (Real.binEntropy d + (1-d)^2 * s)) := by
    have h := (((hpow.mul_const (Real.binEntropy (1/2))).add
      (hsum.const_mul (1-d))).const_mul (1-d)).const_add (Real.binEntropy d)
    simpa only [incrementFormula, hfair, zero_mul, zero_add, pow_two, mul_assoc] using h
  have htel (n : ℕ) :
      (∑ j ∈ Finset.range n, incrementFormula t d j (1/2)) =
        blockEntropy t d n (1/2) := by
    induction n with
    | zero => simp [entropy_zero]
    | succ n ih =>
        rw [Finset.sum_range_succ, ih, ← entropy_increment]
        ring
  have havg : Tendsto
      (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, incrementFormula t d j (1/2))
      atTop (𝓝 (Real.binEntropy d + (1-d)^2 * s)) := hinc.cesaro
  simp_rw [htel] at havg
  simpa only [div_eq_inv_mul] using havg

/-- **Independent erasures turn the entropy rate of a symmetric binary chain into a gap sum.**
Start a binary chain with a fair bit, change its state with probability $t\in[0,1]$, and
independently erase each observation with probability $0\le d<1$. The word alphabet encodes
erasure, zero and one in that order. The output entropy per position converges in nats to
$h(d)+(1-d)^2\sum_{j\ge0}d^j h((1-(1-2t)^{j+1})/2)$, where $h$ is binary entropy. The
series converges, including for deterministic hidden transitions.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.32, p. 181, asks for the entropy rate of a symmetric
hidden Markov chain under binary erasure and permits a series answer. The output-word proof,
using the probability of erasure as the parameter and a fair initial law, is given here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem erased_markov_entropy_rate {t d : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (hd : 0 ≤ d ∧ d < 1) :
    let em := fun (b : Bool) (z : Fin 3) =>
      if z = 0 then d else if z = (if b then 2 else 1) then 1-d else 0
    let mass := Nat.rec (motive := fun n => ℝ → (Fin n → Fin 3) → ℝ) (fun _ _ => 1)
      (fun _ rec u x => (1-u)*em false (x 0)*rec t (Fin.tail x) +
        u*em true (x 0)*rec (1-t) (Fin.tail x))
    let g := fun j : ℕ => (1-(1-2*t)^(j+1))/2
    (∀ n, (∀ w, 0 ≤ mass n (1/2) w) ∧ (∑ w, mass n (1/2) w) = 1) ∧
      Summable (fun j : ℕ => d^j * Real.binEntropy (g j)) ∧
      Tendsto (fun n : ℕ => (∑ w, Real.negMulLog (mass n (1/2) w)) / (n : ℝ)) atTop
        (𝓝 (Real.binEntropy d + (1-d)^2 * ∑' j : ℕ, d^j * Real.binEntropy (g j))) := by
  intro em mass g
  have eq (n : ℕ) (u : ℝ) (w : Fin n → Fin 3) : mass n u w = wordMass t d n u w := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      change (1-u)*em false (w 0)*mass n t (Fin.tail w) +
        u*em true (w 0)*mass n (1-t) (Fin.tail w) = _
      rw [ih,ih];rfl
  simp_rw [eq];refine ⟨fun n => ⟨wordMass_nonneg ht ⟨hd.1,hd.2.le⟩ n _ (by norm_num)
    (by norm_num), wordMass_sum _ _ _ _⟩,?_⟩
  exact limit_formula ht hd

end InformationTheory.ErasedMarkov
