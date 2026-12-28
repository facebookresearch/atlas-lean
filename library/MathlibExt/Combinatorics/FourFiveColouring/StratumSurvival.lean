/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.TrackedRows
public import MathlibExt.Combinatorics.FourFiveColouring.SharedAsymptotic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! High-probability *realized* survival of an original rooted square stratum. Slot and
outside-column multiplicities are derived from the marked geometry. -/

@[expose] public section

namespace FourFiveColouring

namespace StratumSurvival

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare unitInterval TrackedRows
open HistoryUnion OneRoundMarginal OutsideSandwich GroupedMoment

/-- **Radius for the linear fluctuation.** For order $r$, peak $P$ and variance budget $V$, put
$u=r\log 4$ and take $\sqrt{2Vu}+Pu+1$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
noncomputable def radius (r : ℕ) (P V : ℝ) :=
  let u := (r : ℝ) * Real.log 4
  Real.sqrt (2 * V * u) + P * u + 1

/-- **The chosen radius gives a geometric tail.** For $P>0$, $V\geq0$ and
$t=\sqrt{2Vr\log4}+Pr\log4+1$, the two-sided Bernstein expression $2\exp(-t^2/(2(V+Pt/3)))$ is at
most $2\cdot4^{-r}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem radius_tail (r : ℕ) {P V : ℝ} (hP : 0 < P) (hV : 0 ≤ V) :
    let t := radius r P V
    2 * Real.exp (-(t ^ 2 / (2 * (V + P * t / 3)))) ≤ 2 * (1 / 4 : ℝ) ^ r := by
  let u := (r : ℝ) * Real.log 4
  let s := Real.sqrt (2 * V * u)
  let t := radius r P V
  have hu : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = 2 * V * u := Real.sq_sqrt (by positivity)
  have et : t = s + P * u + 1 := rfl
  have hp := mul_nonneg hP.le hu
  have ht : 0 < t := by linarith only [et,hp,hs]
  have den : 0 < 2 * (V + P * t / 3) := by positivity
  have hr : u ≤ t ^ 2 / (2 * (V + P * t / 3)) := by
    apply (le_div_iff₀ den).mpr
    have h := mul_le_mul (show s ≤ t by linarith) (show s ≤ t - 2 * (P * u) / 3 by linarith)
      hs ht.le
    nlinarith only [h,hsq]
  have exp : Real.exp (-u) = (1 / 4 : ℝ) ^ r := by
    rw [Real.exp_neg]; dsimp [u]; rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
    simp [one_div]
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (neg_le_neg hr)).trans_eq exp) (by norm_num)

/-- **Survival of original rows at a fixed grade.** For an eligible matching, $n\geq2$, at most
$n$ colours, an available root and $j\leq2$, assume $qD\leq1$, $3qd_0\leq1$ for the residual and
square scales, and a nonnegative cap on common blockers with each support-disjoint available
label. For arbitrary dummy deletions the mass of root survival together with failure of the
row-survival interval centred at $W-qU$ is at most $8n^{-10}$. Here $W$ counts original rows, $U$
sums their outside loads, and the interval includes linear fluctuation, dummy and higher losses,
double hits and rejected hits.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem original_rows {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (e : Label V C) (he : e ∈ H) (j : ℕ) (hj : j ≤ 2)
    (q : I) (Z : (Label V C → Bool) → Finset (Label V C)) (τ : ℝ) (hτ : 0 ≤ τ) :
    let n := Fintype.card V
    let r := SharedAsymptotic.order n
    let d := ResidualProfile.D n
    let d₀ := 3 * SquareProxy.D n
    let s := (chart V C).support
    let K := killers s (system B) M H
    let J := stratum B M H e j
    let T := slots e M
    let O := fun U => outside K e (T U)
    let v := fun _ : Finset (Label V C) => (1 : ℝ)
    let a := load J O v
    let b := load J T v
    let U := ∑ g, a g
    let U' := ∑ g ∈ H, b g
    let W := (J.card : ℝ)
    let G := (slotCap n j : ℝ)
    let P := columnCap n j τ + 1
    let μ := (q : ℝ) * U
    let t := radius r P ((q : ℝ) * P * U)
    let A := fun ω => H ∩ raw ω
    let L := fun ω => live s (system B) M H (accepted s (system B) M (A ω)) (Z ω)
    let Y := fun ω => ((J.filter (fun S => T S ⊆ L ω)).card : ℝ)
    let du := fun ω => ∑ S ∈ J, ((T S ∩ Z ω).card : ℝ)
    let bon := cutoff 2 r (W * ((q : ℝ) * d₀) ^ 2) P
    let rej := fun k : ℕ => cutoff k r ((d : ℝ) ^ (k - 1) * U * (q : ℝ) ^ k) (k * P)
    let ex := fun k : ℕ => cutoff (k - 1) r (U' * ((q : ℝ) * d) ^ (k - 1)) ((U' + G * k * d) / n)
    (q : ℝ) * d ≤ 1 → (q : ℝ) * d₀ ≤ 1 → (∀ g ∈ H,
      Disjoint (s e) (s g) → ((K e ∩ K g).card : ℝ) ≤ τ) →
    mass (atom q) (fun ω => e ∈ L ω ∧ (Y ω + du ω < W - μ - t - ∑ k ∈ ({3,4} : Finset ℕ), ex k ∨
      W - μ + t + bon + (∑ k ∈ ({2,3,4} : Finset ℕ), rej k) < Y ω)) ≤ 8 / (n : ℝ) ^ 10 := by
  classical
  intro n r d d₀ s K J T O v a b U U' W G P μ t A L Y du bon rej ex hqd hqd₀ shared
  have hpos : 0 < n := by dsimp [n]; omega
  have capcol := outside_cap B M H hm hk hpos e he (hel e he).1 j hj τ hτ shared
  have p₀ : 0 ≤ columnCap n j τ := by unfold columnCap; split <;> positivity
  have pp : 0 < P := by dsimp [P]; positivity
  have a₀ (g : Label V C) : 0 ≤ a g := ChargeAssembly.load_nn J O v (fun _ _ => zero_le_one) g
  have uu : 0 ≤ U := sum_nonneg (fun g _ => a₀ g)
  have vv := mul_nonneg (mul_nonneg q.2.1 pp.le) uu
  have tt : 0 ≤ t := by
    dsimp [t,radius]
    have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    positivity
  have bound := RealizedOutside.one_round B M H hm hel hk hpos e J T
    (fun i hi => (mem_filter.mp hi).2.2.2) v (fun _ _ => zero_le_one) q Z r tt pp.le
    (show 0 ≤ G from Nat.cast_nonneg _) d₀ hqd₀ hqd
    (fun i hi => outside_size B M H hm hk e j hi) (fun g => (show a g ≤ columnCap n j τ by
      simpa only [a,load,v,sum_const,nsmul_eq_mul,mul_one] using capcol g).trans
        (by dsimp [P]; linarith))
    (fun g _ => by simpa only [b,load,v,sum_const,nsmul_eq_mul,mul_one,G] using
      (show (((stratum B M H e j).filter fun S => g ∈ slots e M S).card : ℝ) ≤
        (slotCap n j : ℝ) by exact_mod_cast slot_bound B M H hm hk hpos e g j hj))
  have gauss := radius_tail r pp vv
  have prob := bound.trans (add_le_add gauss le_rfl)
  have pow := SharedAsymptotic.failure_le hn
  have lim : 2 * (1 / 4 : ℝ) ^ r + 6 * (1 / 4 : ℝ) ^ r ≤ 8 / (n : ℝ) ^ 10 := by
    calc
      _ = 8 * (1 / 4 : ℝ) ^ r := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left pow (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring)
  simpa only [v,W,Y,du,one_mul,sum_const,nsmul_eq_mul,mul_one] using prob.trans lim

end StratumSurvival

end FourFiveColouring
