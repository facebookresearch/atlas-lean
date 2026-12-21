/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace InformationTheory

private noncomputable def IsNatMass (p : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ p k) ∧ HasSum p 1

private noncomputable def HasUnitMeanBudget (p : ℕ → ℝ) : Prop :=
  IsNatMass p ∧ ∃ m : ℝ, HasSum (fun k : ℕ => (k : ℝ) * p k) m ∧ m ≤ 1

private noncomputable def meanBudgetReference (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (k + 1)

private noncomputable def meanBudgetEnvelope (k : ℕ) : ℝ :=
  if k = 0 then 1 else 1 / (k : ℝ)

private lemma natMass_atom_le_one {p : ℕ → ℝ} (h : IsNatMass p) (k : ℕ) :
    p k ≤ 1 := by
  calc
    p k ≤ ∑' j, p j := h.2.summable.le_tsum k fun j _ => h.1 j
    _ = 1 := h.2.tsum_eq

private lemma ref_pos (k : ℕ) : 0 < meanBudgetReference k := by
  unfold meanBudgetReference
  positivity

private lemma ref_law : IsNatMass meanBudgetReference := by
  refine ⟨fun k => (ref_pos k).le, ?_⟩
  have h : HasSum (fun k : ℕ => (1 / 2 : ℝ)^k * (1 / 2))
      ((1 - (1 / 2 : ℝ))⁻¹ * (1 / 2)) :=
    (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right _
  have hv : (1 - (1 / 2 : ℝ))⁻¹ * (1 / 2) = 1 := by norm_num
  rw [hv] at h
  change HasSum (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) 1
  simpa only [pow_succ] using h

private lemma ref_neg_log (k : ℕ) :
    -Real.log (meanBudgetReference k) = ((k : ℝ) + 1) * Real.log 2 := by
  rw [meanBudgetReference, Real.log_pow, Real.log_div (by norm_num) (by norm_num),
    Real.log_one]
  push_cast; ring

-- The lower bound is the relative-entropy tangent inequality. Together
-- with the upper bound it controls both signs of the countable KL series.
private lemma kl_term_between {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) ∧
      x * Real.log (x / y) ≤ x * (-Real.log y) := by
  rcases eq_or_lt_of_le hx with hz | hpos
  · have hx0 : x = 0 := hz.symm
    subst x
    simp [hy.le]
  · have ht := Real.log_le_sub_one_of_pos (div_pos hy hpos)
    rw [Real.log_div hy.ne' hpos.ne'] at ht
    have hmul := mul_le_mul_of_nonneg_left ht hx
    have hc : x * (y / x - 1) = y - x := by
      field_simp [hpos.ne']
    rw [hc] at hmul
    rw [Real.log_div hpos.ne' hy.ne']
    constructor
    · linarith
    · apply mul_le_mul_of_nonneg_left _ hx
      linarith [Real.log_nonpos hx hx']

private lemma reference_KL {p : ℕ → ℝ} (hp : HasUnitMeanBudget p) :
    Summable (fun k => p k * Real.log (p k / meanBudgetReference k)) ∧
      0 ≤ (∑' k, p k * Real.log (p k / meanBudgetReference k)) ∧
      (∑' k, p k * Real.log (p k / meanBudgetReference k)) ≤ 2 * Real.log 2 := by
  rcases hp with ⟨hlaw, m, hm, hm1⟩
  let d : ℕ → ℝ := fun k => p k * Real.log (p k / meanBudgetReference k)
  let l : ℕ → ℝ := fun k => p k - meanBudgetReference k
  let u : ℕ → ℝ := fun k => p k * (-Real.log (meanBudgetReference k))
  have hl : HasSum l 0 := by
    simpa only [l, sub_self] using hlaw.2.sub ref_law.2
  have hu : HasSum u ((m + 1) * Real.log 2) := by
    have he : u = fun k : ℕ => ((k : ℝ) * p k + p k) * Real.log 2 := by
      funext k
      change p k * (-Real.log (meanBudgetReference k)) = _
      rw [ref_neg_log]
      ring
    rw [he]
    exact (hm.add hlaw.2).mul_right _
  have hb (k : ℕ) : l k ≤ d k ∧ d k ≤ u k :=
    kl_term_between (hlaw.1 k) (natMass_atom_le_one hlaw k) (ref_pos k)
  have hgap : Summable (fun k => d k - l k) :=
    Summable.of_nonneg_of_le (fun k => sub_nonneg.mpr (hb k).1)
      (fun k => sub_le_sub_right (hb k).2 (l k)) (hu.summable.sub hl.summable)
  have hd : Summable d := by
    have ha : Summable (fun k => (d k - l k) + l k) := hgap.add hl.summable
    simpa only [sub_add_cancel] using ha
  have hlo := hl.summable.tsum_le_tsum (fun k => (hb k).1) hd
  have hup := hd.tsum_le_tsum (fun k => (hb k).2) hu.summable
  rw [hl.tsum_eq] at hlo
  rw [hu.tsum_eq] at hup
  refine ⟨hd, hlo, hup.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))

private lemma envelope_nonneg (k : ℕ) : 0 ≤ meanBudgetEnvelope k := by
  unfold meanBudgetEnvelope
  split <;> positivity

private lemma envelope_upper {p : ℕ → ℝ} (hp : HasUnitMeanBudget p) (k : ℕ) :
    p k ≤ meanBudgetEnvelope k := by
  rcases hp with ⟨hlaw, m, hm, hm1⟩
  by_cases hk : k = 0
  · simpa [meanBudgetEnvelope, hk] using natMass_atom_le_one hlaw k
  · have hk' : 0 < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    have hterm : (k : ℝ) * p k ≤ m := by
      calc
        _ ≤ ∑' j : ℕ, (j : ℝ) * p j :=
          hm.summable.le_tsum k fun j _ => mul_nonneg (Nat.cast_nonneg j) (hlaw.1 j)
        _ = m := hm.tsum_eq
    rw [meanBudgetEnvelope, ite_eq_right hk]
    exact (le_div_iff₀ hk').2 (by simpa only [mul_comm] using hterm.trans hm1)

-- Put mass a at k and the rest at zero. The additive expression works
-- even when both locations coincide.
private lemma envelope_attained (k : ℕ) :
    ∃ p : ℕ → ℝ, HasUnitMeanBudget p ∧ p k = meanBudgetEnvelope k := by
  let a := meanBudgetEnvelope k
  have ha0 : 0 ≤ a := envelope_nonneg k
  have ha1 : a ≤ 1 := by
    by_cases hk : k = 0
    · simp [a, meanBudgetEnvelope, hk]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hkp : (0 : ℝ) < k := by linarith
      change meanBudgetEnvelope k ≤ 1
      rw [meanBudgetEnvelope, ite_eq_right hk, div_le_iff₀ hkp, one_mul]
      exact hk1
  let v : ℕ → ℝ := fun j =>
    (if j = 0 then 1 - a else 0) + (if j = k then a else 0)
  have hv0 (j : ℕ) : 0 ≤ v j := by
    dsimp only [v]
    exact add_nonneg (by split <;> linarith) (by split <;> linarith)
  have hvsum : HasSum v 1 := by
    have hs : HasSum v ((1 - a) + a) :=
      (hasSum_ite_eq (0 : ℕ) (1 - a)).add (hasSum_ite_eq k a)
    simpa only [sub_add_cancel] using hs
  have hpoint (j : ℕ) :
      (j : ℝ) * v j = if j = k then (k : ℝ) * a else 0 := by
    by_cases hz : j = 0
    · subst j
      by_cases hk : k = 0 <;> simp [Ne.symm, *]
    · by_cases he : j = k
      · subst j
        simp [v, hz]
      · simp [v, hz, he]
  have hmean : HasSum (fun j : ℕ => (j : ℝ) * v j) ((k : ℝ) * a) := by
    simpa only [hpoint] using (hasSum_ite_eq k ((k : ℝ) * a))
  have hcost : (k : ℝ) * a ≤ 1 := by
    by_cases hk : k = 0
    · simp [hk]
    · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      simp [a, meanBudgetEnvelope, hk, one_div, hk']
  refine ⟨v, ⟨⟨hv0, hvsum⟩, (k : ℝ) * a, hmean, hcost⟩, ?_⟩
  by_cases hk : k = 0 <;> simp [v, a, meanBudgetEnvelope, hk]

private lemma envelope_greatest (k : ℕ) :
    IsGreatest {t : ℝ | ∃ p : ℕ → ℝ, HasUnitMeanBudget p ∧ p k = t}
      (meanBudgetEnvelope k) := by
  refine ⟨envelope_attained k, ?_⟩
  rintro t ⟨p, hp, rfl⟩
  exact envelope_upper hp k

-- The Shtarkov normalization argument, independent of the harmonic-series
-- obstruction. Hence the two directions do not follow just by contradiction
-- from impossibility for this particular family.
private lemma shtarkov_criterion {P : (ℕ → ℝ) → Prop} {e : ℕ → ℝ}
    (hne : 0 < e 0) (he : ∀ k, 0 ≤ e k)
    (hmax : ∀ k, IsGreatest {t : ℝ | ∃ p : ℕ → ℝ, P p ∧ p k = t} (e k)) :
    Summable e ↔ ∃ (q : ℕ → ℝ) (C : ℝ),
      IsNatMass q ∧ ∀ p, P p → ∀ k, p k ≤ C * q k := by
  constructor
  · intro h
    let S : ℝ := ∑' k, e k
    have hS : 0 < S := hne.trans_le (h.le_tsum 0 fun k _ => he k)
    have hsum : HasSum e S := h.hasSum
    refine ⟨fun k => e k / S, S, ⟨fun k => div_nonneg (he k) hS.le, ?_⟩, ?_⟩
    · simpa only [div_self hS.ne'] using hsum.div_const S
    · intro p hp k
      calc
        p k ≤ e k := (hmax k).2 ⟨p, hp, rfl⟩
        _ = S * (e k / S) := by field_simp [hS.ne']
  · rintro ⟨q, C, hq, hdom⟩
    apply Summable.of_nonneg_of_le he _ (hq.2.summable.mul_left C)
    intro k
    obtain ⟨p, hp, hpk⟩ := (hmax k).1
    simpa only [hpk] using hdom p hp k

private lemma envelope_not_summable : ¬ Summable meanBudgetEnvelope := by
  intro h
  apply Real.not_summable_one_div_natCast
  refine Summable.of_nonneg_of_le (fun k : ℕ => by positivity) (fun k => ?_) h
  by_cases hk : k = 0 <;> simp [meanBudgetEnvelope, hk]

/-- **Average and pointwise redundancy separate under a unit mean budget.**
On the nonnegative integers, the geometric reference gives every admissible
law an absolutely convergent relative-entropy series with value between
zero and $2\log 2$. The pointwise envelope is attained, equals $1$ at zero
and $1/k$ at positive $k$, and is not summable. Against every probability
reference and every finite factor, some admissible law beats that factor at
some atom.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part II, Exercise II.21(a–c), p. 271, asks for the redundancy bound, the
Shtarkov criterion and the displayed envelope. The direct geometric-reference proof,
summability of the KL series, and multiplicative pointwise obstruction are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mean_budget_redundancy_separation :
    let IsNatMass := fun (p : ℕ → ℝ) => (∀ k, 0 ≤ p k) ∧ HasSum p 1
    let HasUnitMeanBudget := fun (p : ℕ → ℝ) => IsNatMass p ∧
      ∃ m : ℝ, HasSum (fun k : ℕ => (k : ℝ) * p k) m ∧ m ≤ 1
    let meanBudgetReference := fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)
    let meanBudgetEnvelope := fun k : ℕ => if k = 0 then (1 : ℝ) else 1 / (k : ℝ)
    IsNatMass meanBudgetReference ∧
    (∀ p : ℕ → ℝ, HasUnitMeanBudget p →
      Summable (fun k => p k * Real.log (p k / meanBudgetReference k)) ∧
      0 ≤ (∑' k, p k * Real.log (p k / meanBudgetReference k)) ∧
      (∑' k, p k * Real.log (p k / meanBudgetReference k)) ≤ 2 * Real.log 2) ∧
    (∀ k, IsGreatest {t : ℝ | ∃ p : ℕ → ℝ, HasUnitMeanBudget p ∧ p k = t}
      (meanBudgetEnvelope k)) ∧
    ¬ Summable meanBudgetEnvelope ∧
    (∀ q : ℕ → ℝ, IsNatMass q → ∀ C : ℝ,
      ∃ (p : ℕ → ℝ) (k : ℕ), HasUnitMeanBudget p ∧ C * q k < p k) := by
  refine ⟨ref_law, fun _ hp => reference_KL hp, envelope_greatest,
    envelope_not_summable, ?_⟩
  intro q hq C
  by_contra h
  apply envelope_not_summable
  apply (shtarkov_criterion (P := HasUnitMeanBudget) (e := meanBudgetEnvelope)
    (by norm_num [meanBudgetEnvelope]) envelope_nonneg envelope_greatest).2
  refine ⟨q, C, hq, ?_⟩
  intro p hp k
  exact le_of_not_gt (fun hgt => h ⟨p, k, hp, hgt⟩)

end InformationTheory
