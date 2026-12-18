/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ConditionalMutualInformation

/-!
# Information about independent inputs in a common observation

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §6.1, Theorem 6.1(b), (6.2), pp. 106–107.
-/

public section

namespace InformationTheory

open MeasureTheory Real Finset
open scoped ENNReal

private noncomputable abbrev logMass {Ω A : Type*} (p : PMF Ω) (f : Ω → A) (t : Ω) :=
  log ((p.map f) (f t)).toReal

private lemma info_mul_log_two {Ω A B : Type*} [Fintype Ω] [Finite A] [Finite B]
    (p : PMF Ω) (f : Ω → A) (g : Ω → B) :
    finiteMutualInformation (p.map fun t ↦ (f t, g t)) * log 2 = ∑ t, (p t).toReal *
      (logMass p (fun t ↦ (f t, g t)) t - logMass p f t - logMass p g t) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  simp only [logMass, mul_sub, sum_sub_distrib, sum_mul_log_map, finiteMutualInformation_eq,
    PMF.map_comp, Function.comp_def]
  ring

variable {ι Y : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [Fintype Y]

private abbrev xi (i : ι) (t : ((j : ι) → A j) × Y) := t.1 i
private abbrev pairY (i : ι) (t : ((j : ι) → A j) × Y) := (t.1 i, t.2)

variable (p : PMF (((i : ι) → A i) × Y))

private noncomputable def conditionalProduct : PMF (((i : ι) → A i) × Y) := by
  classical
  let s := p.map Prod.snd
  let J := fun i ↦ p.map (pairY i)
  refine PMF.ofFintype (fun t ↦ s t.2 * ∏ i, (J i (t.1 i, t.2) / s t.2)) ?_
  rw [Fintype.sum_prod_type_right, ← s.tsum_coe, tsum_fintype]
  refine sum_congr rfl fun y _ ↦ ?_
  change (∑ x : (i : ι) → A i, s y * (∏ i, J i (x i, y) / s y)) = s y
  rw [← mul_sum, ← Fintype.prod_sum (fun (i : ι) (u : A i) ↦ J i (u, y) / s y)]
  by_cases hy : s y = 0
  · simp [hy]
  · have hsum (i : ι) : ∑ a, J i (a, y) = s y := by
      rw [← PMF.map_snd_apply]
      change ((p.map (pairY i)).map Prod.snd) y = _
      rw [PMF.map_comp]; rfl
    simp_rw [← ENNReal.sum_div, hsum, ENNReal.div_self hy (s.apply_ne_top y)]
    simp

private lemma conditionalProduct_apply (x : (i : ι) → A i) (y : Y) :
    conditionalProduct p (x, y) = (p.map Prod.snd) y *
      ∏ i, (p.map (pairY i) (x i, y) / (p.map Prod.snd) y) := PMF.ofFintype_apply _ _

private lemma map_pos {Ω B : Type*} (p : PMF Ω) (f : Ω → B) (t : Ω) (ht : p t ≠ 0) :
    0 < ((p.map f) (f t)).toReal :=
  (ENNReal.toReal_pos ht (p.apply_ne_top t)).trans_le (toReal_le_map_apply p f t)

private lemma ref_ne_zero_of_pos {t : ((i : ι) → A i) × Y} (ht : p t ≠ 0) :
    conditionalProduct p t ≠ 0 := by
  rw [conditionalProduct_apply p t.1 t.2]
  have h (i : ι) := map_pos p (pairY i) t ht
  exact mul_ne_zero ((ENNReal.toReal_pos_iff.mp (map_pos p Prod.snd t ht)).1.ne')
    (prod_ne_zero_iff.mpr fun i _ ↦ ENNReal.div_ne_zero.mpr
      ⟨(ENNReal.toReal_pos_iff.mp (h i)).1.ne', (p.map Prod.snd).apply_ne_top _⟩)

private lemma gap_identity
    (hind : ∀ x, p.map Prod.fst x = ∏ i, p.map (xi i) (x i)) :
    letI : MeasurableSpace (((i : ι) → A i) × Y) := ⊤
    (finiteMutualInformation p - ∑ i, finiteMutualInformation (p.map (pairY i))) * log 2 =
      (klDiv p.toMeasure (conditionalProduct p).toMeasure).toReal := by
  let : MeasurableSpace (((i : ι) → A i) × Y) := ⊤
  have : MeasurableSingletonClass (((i : ι) → A i) × Y) := ⟨fun _ ↦ trivial⟩
  have hall := info_mul_log_two p Prod.fst Prod.snd
  change finiteMutualInformation (p.map id) * log 2 = _ at hall
  rw [PMF.map_id] at hall
  rw [sub_mul, sum_mul, hall,
    toReal_klDiv_toMeasure (fun t ↦ not_imp_not.mp (ref_ne_zero_of_pos p (t := t)))]
  simp_rw [show ∀ i, finiteMutualInformation (p.map (pairY i)) * log 2 = _ from
    fun i ↦ info_mul_log_two p (xi i) Prod.snd]
  rw [sum_comm (s := (univ : Finset ι)), ← sum_sub_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [← mul_sum, ← mul_sub]
  by_cases ht : p t = 0
  · simp [ht]
  have h0 := ENNReal.toReal_ne_zero.mpr ⟨ht, p.apply_ne_top _⟩
  have hy := (map_pos p Prod.snd t ht).ne'
  have hx (i : ι) := (map_pos p (xi i) t ht).ne'
  have hj (i : ι) := (map_pos p (pairY i) t ht).ne'
  congr 1
  change log ((p.map id) t).toReal - log ((p.map Prod.fst) t.1).toReal -
    log ((p.map Prod.snd) t.2).toReal -
    (∑ i, (log ((p.map (pairY i)) (t.1 i, t.2)).toReal - log ((p.map (xi i)) (t.1 i)).toReal -
      log ((p.map Prod.snd) t.2).toReal)) = _
  rw [Real.log_div h0 (ENNReal.toReal_ne_zero.mpr ⟨ref_ne_zero_of_pos p ht, PMF.apply_ne_top _ _⟩),
    PMF.map_id, hind, conditionalProduct_apply p t.1 t.2, ENNReal.toReal_mul]
  simp only [ENNReal.toReal_prod, ENNReal.toReal_div]
  rw [Real.log_mul hy (prod_ne_zero_iff.mpr fun i _ ↦ div_ne_zero (hj i) hy),
    Real.log_prod (fun i _ ↦ hx i), Real.log_prod (fun i _ ↦ div_ne_zero (hj i) hy)]
  simp_rw [Real.log_div (hj _) hy, sum_sub_distrib]
  ring

omit [DecidableEq ι] [∀ i, Fintype (A i)] [Fintype Y] in
/-- **Information about independent inputs.** For a joint distribution on a finite input tuple
and a finite observation $Y$, assume that the input marginal is the product of its coordinate
marginals. Then $\sum_i I(X_i;Y)\le I(X;Y)$, in bits. The bound is attained precisely when,
for each $y$ of positive mass, the conditional input distribution factors over all coordinates.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §6.1, Theorem 6.1(b), equation (6.2), pp. 106–107.
The formulation here is for finite alphabets. -/
theorem sum_finiteMutualInformation_le_of_independent_inputs [∀ i, Finite (A i)] [Finite Y]
    (hind : ∀ x, p.map Prod.fst x = ∏ i, p.map (fun t ↦ t.1 i) (x i)) :
    let J := fun i ↦ p.map (fun t ↦ (t.1 i, t.2))
    (∑ i, finiteMutualInformation (J i)) ≤ finiteMutualInformation p ∧
      ((∑ i, finiteMutualInformation (J i)) = finiteMutualInformation p ↔
        ∀ y, (p.map Prod.snd) y ≠ 0 → ∀ x, p (x, y) / (p.map Prod.snd) y =
          ∏ i, J i (x i, y) / (p.map Prod.snd) y) := by
  classical
  let _ : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  let _ := Fintype.ofFinite Y
  intro J
  let : MeasurableSpace (((i : ι) → A i) × Y) := ⊤
  have : MeasurableSingletonClass (((i : ι) → A i) × Y) := ⟨fun _ ↦ trivial⟩
  have hg := gap_identity p hind
  change (finiteMutualInformation p - ∑ i, finiteMutualInformation (J i)) * log 2 =
    (klDiv p.toMeasure (conditionalProduct p).toMeasure).toReal at hg
  have hlog := log_pos one_lt_two
  have hkl := klDiv_ne_top (toMeasure_absolutelyContinuous (fun t ↦ not_imp_not.mp
    (ref_ne_zero_of_pos p (t := t)))) Integrable.of_finite
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (hg.trans_ge ENNReal.toReal_nonneg) hlog), ?_⟩
  have heq : (∑ i, finiteMutualInformation (J i)) = finiteMutualInformation p ↔
      p = conditionalProduct p := by
    rw [← PMF.toMeasure_inj, ← klDiv_eq_zero_iff, ← (ENNReal.toReal_eq_zero_iff _).trans
      (or_iff_left hkl), ← hg, mul_eq_zero, or_iff_left hlog.ne', sub_eq_zero, eq_comm]
  rw [heq, PMF.ext_iff]
  constructor
  · intro h y hy x
    rw [h (x, y), conditionalProduct_apply, mul_comm,
      ENNReal.mul_div_cancel_right hy (PMF.apply_ne_top _ _)]
  · rintro h ⟨x, y⟩
    rw [conditionalProduct_apply]
    by_cases hy : p.map Prod.snd y = 0
    · have hz : p (x, y) = 0 := bot_unique ((le_map_apply p Prod.snd (x, y)).trans hy.le)
      simp [hy, hz]
    · exact ((ENNReal.eq_div_iff hy (PMF.apply_ne_top _ _)).mp (h y hy x).symm).symm

end InformationTheory
