/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Semiring

namespace InformationTheory

open ProbabilityTheory MeasureTheory Set Finset
open scoped NNReal ENNReal

/-- **Independent grid increments give an exponential upper bound on Brownian confinement.**
For a real standard Brownian motion $W$ on $[0,1]$ and radius $e>0$, let $p$ be the standard
normal mass of $[-2,2]$. Then $0<p<1$ and the probability of remaining inside $[-e,e]$ at
all times is at most $p^{\lfloor 1/e^2\rfloor}$. The bound uses only the finite-dimensional
Brownian laws: at consecutive grid points separated by $e^2$, confinement forces each increment
to have magnitude at most $2e$. No sample-path continuity assumption is needed for this
upper bound on the outer measure of the confinement event.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.30(a,b), p. 553, asks for rescaling and a one-step
upper bound with the standard normal mass of $[-1,1]$. The direct grid bound using the larger
interval $[-2,2]$, including the integer part of the exponent, is proved here; it does not
assert the sharp constant or the opposite inequality.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem brownian_grid_confinement {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) :
    let p := gaussianReal 0 1 (Icc (-2) 2)
    0 < p ∧ p < 1 ∧ ∀ e : ℝ≥0, 0 < e →
      P {ω | ∀ t : ℝ≥0, t ≤ 1 → |W t ω| ≤ e} ≤ p ^ ⌊1/(e:ℝ)^2⌋₊ := by
  classical
  intro p
  have nz {a b : ℝ} (h : a<b) : 0<gaussianReal 0 1 (Ioo a b) := by
    by_contra! z
    have v := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) (nonpos_iff_eq_zero.mp z)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at v;linarith
  have left : 0<p :=
    (nz (a := -2) (b := 2) (by norm_num)).trans_le (measure_mono Ioo_subset_Icc_self)
  have right : p<1 := by
    refine lt_of_le_of_ne prob_le_one ?_;intro h
    change gaussianReal 0 1 (Icc (-2:ℝ) 2)=1 at h
    have z : gaussianReal 0 1 (Icc (-2:ℝ) 2)ᶜ=0 := by
      rw [prob_compl_eq_one_sub measurableSet_Icc,h,tsub_self]
    have inc : Ioo (2:ℝ) 3 ⊆ (Icc (-2) 2)ᶜ := by intro x hx hin;exact (not_lt_of_ge hin.2) hx.1
    exact (nz (a := 2) (b := 3) (by norm_num)).not_ge ((measure_mono inc).trans_eq z)
  refine ⟨left,right,?_⟩;intro e ep
  let n := ⌊1/(e:ℝ)^2⌋₊
  let t : Fin (n+1) → ℝ≥0 := fun i => i.val*e^2
  have er : 0<(e:ℝ) := ep
  have endt : (n:ℝ)*(e:ℝ)^2≤1 := (le_div_iff₀ (sq_pos_of_pos er)).mp (Nat.floor_le (by positivity))
  have tl i : t i≤1 := by
    change (i.val:ℝ≥0)*e^2≤1;change (↑((i.val:ℝ≥0)*e^2):ℝ)≤(1:ℝ);push_cast
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show i.val≤n by omega)) (sq_nonneg _)).trans endt
  have tm : Monotone t := fun i j h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (sq_nonneg _)
  let D := fun (i : Fin n) (ω : Ω) => W (t i.succ) ω-W (t i.castSucc) ω
  have ind : iIndepFun D P := hW.hasIndepIncrements n t tm
  let J := Icc (-2*(e:ℝ)) (2*(e:ℝ))
  have law i : HasLaw (D i) (gaussianReal 0 (e^2)) P := by
    have h := hW.hasLaw_sub (t i.succ) (t i.castSucc)
    have distance : nndist ((t i.succ:ℝ≥0):ℝ) ((t i.castSucc:ℝ≥0):ℝ)=e^2 := by
      apply NNReal.eq;rw [coe_nndist, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast tm (Fin.castSucc_le_succ i)))]
      simp [t,Fin.val_succ];ring
    change HasLaw (D i) (gaussianReal 0 (nndist ((t i.succ:ℝ≥0):ℝ) ((t i.castSucc:ℝ≥0):ℝ))) P at h
    rwa [distance] at h
  have per i : P (D i ⁻¹' J)=p := by
    have sc := gaussianReal_map_const_mul (μ := 0) (v := 1) (e:ℝ)
    have v : (⟨(e:ℝ)^2,sq_nonneg _⟩:ℝ≥0)*1=e^2 := by
      rw [mul_one];apply NNReal.eq;exact (NNReal.coe_pow _ _).symm
    change (gaussianReal 0 1).map (fun x => (e:ℝ)*x)=
      gaussianReal ((e:ℝ)*0) (⟨(e:ℝ)^2,sq_nonneg _⟩*1) at sc
    have sc2 : (gaussianReal 0 1).map (fun x : ℝ => (e:ℝ)*x)=gaussianReal 0 (e^2) := by
      exact sc.trans (congrArg₂ gaussianReal (mul_zero _) v)
    have pre : (fun x : ℝ => (e:ℝ)*x) ⁻¹' J=Set.Icc (-2:ℝ) 2 := by
      ext x;change (-2*(e:ℝ)≤(e:ℝ)*x ∧ (e:ℝ)*x≤2*e) ↔ -2≤x ∧ x≤2
      rw [mul_comm (-2:ℝ), mul_comm (2:ℝ)]
      exact and_congr (mul_le_mul_iff_right₀ er) (mul_le_mul_iff_right₀ er)
    calc _ = gaussianReal 0 (e^2) J := (law i).measure_eq measurableSet_Icc
         _ = p := by rw [← sc2,Measure.map_apply (by fun_prop) measurableSet_Icc,pre]
  have h := ind.measure_inter_preimage_eq_mul (Finset.univ : Finset (Fin n))
    (sets := fun _ => J) (fun _ _ => measurableSet_Icc)
  simp only [Finset.mem_univ, iInter_true, per, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at h
  apply (measure_mono ?_).trans_eq h
  intro ω hω;apply mem_iInter.mpr;intro i
  have a := abs_le.mp (hω (t i.succ) (tl _));have b := abs_le.mp (hω (t i.castSucc) (tl _))
  change -2*(e:ℝ) ≤ W (t i.succ) ω-W (t i.castSucc) ω ∧ _ ≤ 2*(e:ℝ)
  constructor <;> linarith

end InformationTheory
