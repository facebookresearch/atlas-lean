/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EarlyStateBackwardUniqueness.Pivot
import MathlibExt.Analysis.SobolevMorrey.WeakChain
import Mathlib.Tactic.Linarith

/-! # Multiplication on the gradient graph and in the negative norm -/

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev

open MeasureTheory L2Slices Set Filter WithLp
open scoped RealInnerProductSpace

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

variable {n : ℕ} {Ω : Set (E n)} {A B : ℝ} {p m : E n → ℝ} {Dp : Fin n → E n → ℝ}
local notation "ν" => volume.restrict Ω

/-- An almost-everywhere majorant by two absolute values with nonnegative coefficients
bounds the `L²` norm by the corresponding sum of norms. -/
public lemma norm_le_pair {f g h : H Ω} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : ∀ᵐ x ∂ν, |f x| ≤ A * |g x| + B * |h x|) : ‖f‖ ≤ A * ‖g‖ + B * ‖h‖ := by
  let a : H Ω := (Lp.memLp g).norm.toLp _
  let b : H Ω := (Lp.memLp h).norm.toLp _
  have hn (k : H Ω) : ‖(Lp.memLp k).norm.toLp _‖ = ‖k‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp k).aestronglyMeasurable, Lp.norm_def]
  calc ‖f‖ ≤ ‖A • a + B • b‖ := by
         apply Lp.norm_le_norm_of_ae_le
         filter_upwards [he, Lp.coeFn_add (A • a) (B • b), Lp.coeFn_smul A a,
           Lp.coeFn_smul B b, (Lp.memLp g).norm.coeFn_toLp, (Lp.memLp h).norm.coeFn_toLp]
           with x hx h₁ h₂ h₃ h₄ h₅
         change a x = ‖g x‖ at h₄
         change b x = ‖h x‖ at h₅
         simp only [h₁, Pi.add_apply, h₂, h₃, Pi.smul_apply, h₄, h₅, smul_eq_mul, Real.norm_eq_abs]
         exact hx.trans (le_abs_self _)
    _ ≤ ‖A • a‖ + ‖B • b‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
        abs_of_nonneg hb, show ‖a‖ = _ from hn g, show ‖b‖ = _ from hn h]

/-- If all coordinates of a vector in the Hilbert sum have norm at most `A`, its norm
is at most `(n+1) A`. -/
public lemma norm_le_coords {w : V Ω} (h : ‖w.fst‖ ≤ A) (hd : ∀ i, ‖w.snd i‖ ≤ A) :
    ‖w‖ ≤ (n + 1 : ℝ) * A := by
  have hA := (norm_nonneg _).trans h
  apply le_of_sq_le_sq _ (by positivity)
  rw [prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  have he : ∑ i, ‖w.snd i‖ ^ 2 ≤ (n : ℝ) * A ^ 2 := by
    calc _ ≤ ∑ _ : Fin n, A ^ 2 := Finset.sum_le_sum fun i _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hd i) _
      _ = _ := by simp
  calc _ ≤ A ^ 2 + n * A ^ 2 := add_le_add (pow_le_pow_left₀ (norm_nonneg _) h _) he
    _ = (n + 1 : ℝ) * A ^ 2 := by ring
    _ ≤ _ := by rw [mul_pow]; gcongr; nlinarith [(Nat.cast_nonneg (α := ℝ) n)]

private lemma mul_mem {f : E n → ℝ} (hp : MemLp p 2 ν) (hf : MemLp f 2 ν)
    (h : ∀ᵐ x ∂ν, |p x| ≤ A) : MemLp (fun x => p x * f x) 2 ν := by
  refine hf.of_le_mul (c := A) (hp.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [h] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

private lemma mul_graph [IsFiniteMeasure ν] (ho : IsOpen Ω) (hp : IsWeakGradient Ω p Dp)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : ∀ᵐ x ∂ν, |p x| ≤ A)
    (hd : ∀ i, ∀ᵐ x ∂ν, |Dp i x| ≤ B) {w : V Ω} (hw : w ∈ graph Ω) :
    ∃ q ∈ graph Ω, q.fst = pack ν (fun x => p x * w.fst x) ∧
      ‖q‖ ≤ (n + 1 : ℝ) * ((A + B) * ‖w‖) := by
  let f x := p x * w.fst x
  let Df i x := Dp i x * w.fst x + p x * w.snd i x
  have hf : MemLp f 2 ν := mul_mem hp.1 (Lp.memLp _) h
  have hdf (i : Fin n) : MemLp (Df i) 2 ν :=
    (mul_mem (hp.2 i).1 (Lp.memLp w.fst) (hd i)).add (mul_mem hp.1 (Lp.memLp (w.snd i)) h)
  refine ⟨jet Ω f Df, (jet_mem_iff hf hdf).mpr ⟨hf, fun i => ⟨hdf i, ?_⟩⟩, rfl,
    norm_le_coords ?_ (fun i => ?_)⟩
  · exact (hp.2 i).2.mul_bounded ((weak_of_mem hw).2 i).2 ho (hp.1.integrable (by norm_num))
      ((hp.2 i).1.integrable (by norm_num)) ((Lp.memLp w.fst).integrable (by norm_num))
      ((Lp.memLp (w.snd i)).integrable (by norm_num)) ha hb h (hd i)
  · change ‖pack ν f‖ ≤ _
    rw [pack_eq hf]
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := w.fst) (c := A) ?_).trans
      (mul_le_mul (le_add_of_nonneg_right hb) (WithLp.norm_fst_le _ w) (norm_nonneg _)
        (add_nonneg ha hb))
    filter_upwards [hf.coeFn_toLp, h] with x hx hx'
    rw [hx, show f x = _ from rfl, norm_mul]
    exact mul_le_mul_of_nonneg_right hx' (norm_nonneg _)
  · change ‖pack ν (Df i)‖ ≤ _
    rw [pack_eq (hdf i)]
    refine (norm_le_pair (g := w.fst) (h := w.snd i) hb ha ?_).trans ?_
    · filter_upwards [(hdf i).coeFn_toLp, h, hd i] with x hx hx₁ hx₂
      rw [hx]
      dsimp [Df]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hx₂ (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hx₁ (abs_nonneg _))
    · rw [add_comm A B, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le _ w) hb)
        (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le w.snd i).trans
          (WithLp.norm_snd_le _ w)) ha)

/-- On an open set of finite measure, multiplication by a function with a weak gradient
and essential bounds `A ≥ 0` on the function and `B ≥ 0` on each partial has norm at
most `(n+1)(A+B)` in the negative norm of `L²` data. -/
public theorem J_mul_le [IsFiniteMeasure ν] (ho : IsOpen Ω) (hp : IsWeakGradient Ω p Dp)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h : ∀ᵐ x ∂ν, |p x| ≤ A)
    (hd : ∀ i, ∀ᵐ x ∂ν, |Dp i x| ≤ B) (hm : MemLp m 2 ν) :
    ‖J Ω (pack ν (fun x => p x * m x))‖ ≤ (n + 1 : ℝ) * (A + B) * ‖J Ω (pack ν m)‖ := by
  let w := J Ω (pack ν (fun x => p x * m x))
  have hw : w ∈ graph Ω := J_mem _
  obtain ⟨q, hq, hf, hn⟩ := mul_graph ho hp ha hb h hd hw
  have he : ‖w‖ ^ 2 = ⟪J Ω (pack ν m), q⟫ := by
    rw [← real_inner_self_eq_norm_sq, J_inner _ hq, hf, inner_pack hm (mul_mem hp.1 (Lp.memLp _) h)]
    change ⟪J Ω _, w⟫ = _
    rw [J_inner _ hw]
    have hrep := inner_pack (mul_mem hp.1 hm h) (Lp.memLp w.fst)
    rw [pack_eq (Lp.memLp w.fst), Lp.toLp_coeFn] at hrep
    rw [hrep]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  by_cases hw0 : ‖w‖ = 0
  · change ‖w‖ ≤ _
    rw [hw0]
    positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0))
  calc ‖w‖ * ‖w‖ = ⟪J Ω (pack ν m), q⟫ := (sq _).symm.trans he
    _ ≤ ‖J Ω (pack ν m)‖ * ‖q‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq (by ring)

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates.Sobolev
