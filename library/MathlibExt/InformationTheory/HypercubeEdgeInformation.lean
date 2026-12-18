/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset Set

private lemma binaryEntropyGap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog ((a+b)/2) - (negMulLog a+negMulLog b)/2 ≤ |a-b| * log 2/2 := by
  have ordered (x y : ℝ) (hx : 0≤x) (hxy : x≤y) :
      negMulLog ((x+y)/2) - (negMulLog x+negMulLog y)/2 ≤ (y-x)*log 2/2 := by
    let F := fun t : ℝ => (t-x)*log 2/2-negMulLog ((x+t)/2)+(negMulLog x+negMulLog t)/2
    have der t (ht : t ∈ interior (Set.Icc x y)) : HasDerivAt F
        ((log 2+log ((x+t)/2)-log t)/2) t := by
      rw [interior_Icc] at ht; have t0 := hx.trans_lt ht.1
      have m0 : 0 < (x+t)/2 := by linarith
      have h := ((((hasDerivAt_id t).sub_const x).mul_const (log 2)).div_const 2).sub
        ((hasDerivAt_negMulLog m0.ne').comp t (((hasDerivAt_id t).const_add x).div_const 2))
      have tot := h.add (((hasDerivAt_negMulLog t0.ne').const_add (negMulLog x)).div_const 2)
      change HasDerivAt F _ t at tot; convert tot using 1; ring
    have mono : MonotoneOn F (Set.Icc x y) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (by dsimp [F]; fun_prop)
        (fun t ht => (der t ht).hasDerivWithinAt)
      intro t ht; rw [interior_Icc] at ht; have t0 := hx.trans_lt ht.1
      have m0 : 0 < (x+t)/2 := by linarith
      rw [← log_mul (by norm_num : (2:ℝ) ≠ 0) m0.ne']; apply div_nonneg _ (by norm_num)
      exact sub_nonneg.mpr (log_le_log t0 (by linarith))
    have min := mono (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
    have zero : F x=0 := by dsimp only [F]; rw [show (x+x)/2=x by ring]; ring
    rw [zero] at min; dsimp only [F] at min; linarith
  rcases le_total a b with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith [ordered a b ha h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    simpa only [add_comm b a,add_comm (negMulLog b)] using ordered b a hb h

private noncomputable def cubeAvg (n : ℕ) (f : (Fin n → Bool) → ℝ) := (∑ b, f b)/(2:ℝ)^n

private lemma cubeSplit (n : ℕ) (f : (Fin (n + 1) → Bool) → ℝ) :
    cubeAvg (n+1) f = (cubeAvg n (fun b => f (Fin.cons false b))+
      cubeAvg n (fun b => f (Fin.cons true b)))/2 := by
  have eq := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f
  dsimp only [cubeAvg]; rw [← eq,Fintype.sum_prod_type]; simp [Fin.consEquiv,pow_succ]; ring

/-- **Neighboring observation laws bound the information in a uniform binary cube.**
A uniform word of $d$ independent fair bits selects a probability law $P_b$ on a finite
observation alphabet. If the total variation of the two laws at every cube edge is at most
$\delta\ge0$, then observing one draw conveys at most $d\delta\log 2$ nats about the word.
Total variation is half the sum of absolute mass differences, and information is entropy of
the mixture minus mean row entropy. The inequality also holds for nonnegative row weights
without normalization when those same finite sums define the two sides.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §31.3, (31.7)–(31.8), pp. 598–599, bound the information in independent fair
bits using edge total variations between conditional probability laws. The finite-sum inequality
for nonnegative rows without normalization is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hypercube_edge_information {Y : Type*} [Fintype Y] (d : ℕ)
    (P : (Fin d → Bool) → Y → ℝ) (hp : ∀ b y, 0 ≤ P b y) (δ : ℝ)
    (edges : ∀ b c, (∃ i, ∀ j : Fin d, j ≠ i → b j = c j) →
      (∑ y, |P b y - P c y|) / 2 ≤ δ) :
    (∑ y, negMulLog ((∑ b, P b y) / (2:ℝ) ^ d)) -
      (∑ b, ∑ y, negMulLog (P b y)) / (2:ℝ) ^ d ≤ d * δ * log 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    let Q := fun (t : Bool) (b : Fin d → Bool) y => P (Fin.cons t b) y
    let m := fun t y => cubeAvg d (fun b => Q t b y)
    let C := fun t => cubeAvg d (fun b => ∑ y, negMulLog (Q t b y))
    have sub t : (∑ y, negMulLog (m t y))-C t ≤ d*δ*log 2 := by
      apply ih (Q t) (fun b y => hp _ _)
      intro b c ⟨i,e⟩; apply edges; refine ⟨i.succ,?_⟩; intro j h
      refine Fin.cases ?_ (fun k hk => ?_) j h
      · simp
      · simpa [Q] using e k (fun eq => hk (congrArg Fin.succ eq))
    have nn t y : 0 ≤ m t y := div_nonneg (sum_nonneg fun b _ => hp _ _) (by positivity)
    have edge b : (∑ y, |Q false b y-Q true b y|)/2 ≤ δ := by
      apply edges; refine ⟨0,?_⟩; intro j; refine Fin.cases ?_ (fun i _ => ?_) j <;> simp
    have diff y : |m false y-m true y| ≤ cubeAvg d (fun b => |Q false b y-Q true b y|) := by
      dsimp only [m,cubeAvg]
      rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^d)]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)
    have tv : (∑ y, |m false y-m true y|)/2 ≤ δ := by
      have le := sum_le_sum (s := univ) fun y _ => diff y
      dsimp only [cubeAvg] at le; rw [← sum_div,sum_comm] at le
      have lim := sum_le_sum (s := univ) (fun b _ =>
        (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp (edge b))
      simp only [sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, prod_const,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at lim
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      exact le.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [lim]))
    have j := sum_le_sum (s := univ) fun y _ => binaryEntropyGap (nn false y) (nn true y)
    simp only [sum_sub_distrib,← sum_div,sum_add_distrib,← sum_mul] at j
    have J := mul_le_mul_of_nonneg_right tv (log_pos one_lt_two).le
    change (∑ y, negMulLog (cubeAvg (d+1) (fun b => P b y))) - cubeAvg (d+1) _ ≤ _
    simp_rw [cubeSplit]; change (∑ y, negMulLog ((m false y+m true y)/2)) - (C false+C true)/2 ≤ _
    push_cast; nlinarith only [j,J,sub false,sub true]

end InformationTheory
