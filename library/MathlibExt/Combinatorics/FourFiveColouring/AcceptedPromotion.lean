/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.IncomingCharge

import MathlibExt.Combinatorics.FourFiveColouring.DisjointPairEnvelope
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two-sided realized *accepted* one-new promotion in the actual nibble. Two kinds of
correction are kept pointwise, so that separate independent dummy tables and the cumulative
historical-envelope theorem may be used without conditioning on future flags. -/

@[expose] public section

namespace FourFiveColouring

namespace AcceptedPromotion

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare TrackedRows GroupedMoment
open HistoryUnion OneRoundMarginal unitInterval

private theorem combine {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (live : Ω → Prop)
    (raw accepted re si correction : Ω → ℝ) (higher : ℕ → Ω → ℝ) (highCut : ℕ → ℝ)
    (μ t reCut siCut p : ℝ)
    (account : ∀ ω, live ω → accepted ω ≤ raw ω ∧ raw ω ≤ accepted ω + re ω + si ω +
      correction ω + (∑ k ∈ ({3,4} : Finset ℕ), higher k ω))
    (rawTail : mass w (fun ω => t ≤ |raw ω - μ|) ≤ p)
    (reTail : mass w (fun ω => reCut < re ω) ≤ p) (siTail : mass w (fun ω => siCut ≤ si ω) ≤ p)
    (hiTail : ∀ k ∈ ({3,4} : Finset ℕ), mass w (fun ω => highCut k ≤ higher k ω) ≤ p) :
    mass w (fun ω => live ω ∧ (accepted ω + correction ω < μ - t - reCut - siCut -
      (∑ k ∈ ({3,4} : Finset ℕ), highCut k) ∨ μ + t < accepted ω)) ≤ 5 * p := by
  classical
  let S : Finset ℕ := {0,1,2,3,4}
  let bad (i : ℕ) (ω : Ω) := if i = 0 then t ≤ |raw ω - μ| else if i = 1 then reCut < re ω
    else if i = 2 then siCut ≤ si ω else highCut i ≤ higher i ω
  apply (DisjointPairEnvelope.union_mass S _ bad w hw p ?_ ?_).trans_eq
    (by rw [show S.card = 5 by decide]; norm_num)
  · rintro ω ⟨he,hb⟩
    obtain ⟨low,up⟩ := account ω he
    by_contra! h
    have hl : |raw ω - μ| < t := lt_of_not_ge (h 0 (by decide))
    have hR : re ω ≤ reCut := le_of_not_gt (h 1 (by decide))
    have hS : si ω < siCut := lt_of_not_ge (h 2 (by decide))
    have h3 : higher 3 ω < highCut 3 := lt_of_not_ge (h 3 (by decide))
    have h4 : higher 4 ω < highCut 4 := lt_of_not_ge (h 4 (by decide))
    obtain ⟨hxl,hxu⟩ := abs_lt.mp hl
    norm_num [sum_insert] at up hb
    rcases hb with hb | hb <;> linarith
  · intro i hi
    simp only [S,mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · simpa [bad] using rawTail
    · simpa [bad] using reTail
    · simpa [bad] using siTail
    · simpa [bad] using hiTail 3 (by decide)
    · simpa [bad] using hiTail 4 (by decide)

/-- **Accepted promotions with live siblings.** Fix an eligible matching history on $n\geq2$
vertices with at most $n$ colours, an available root, grade $j=0,1$, and an independent rate $q$
with $qD\leq1$ at the residual scale $D$. For arbitrary dummy deletions, the one-new count is
centred at $q(3-j)W$ for $W$ old rows. The upper error is the linear fluctuation radius; the lower
error also charges rejected marks, distinct blockers, dummy losses and higher and shared-mark
conflicts. The probability of root survival together with failure of either bound is at most
$15n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem one_round {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (e : Label V C) (he : e ∈ H) (j : ℕ) (hj : j ≤ 1) (q : I)
    (Z : (Label V C → Bool) → Finset (Label V C))
    (hs : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1) :
    let n := Fintype.card V
    let r := SharedAsymptotic.order n
    let s := (chart V C).support
    let C' := system B
    let J := stratum B M H e j
    let T := slots e M
    let raw := fun ω => H ∩ OneRoundMarginal.raw ω
    let N := fun ω => accepted s C' M (raw ω)
    let L := fun ω => FiniteNibble.live s C' M H (N ω) (Z ω)
    let Y := fun ω => ∑ U ∈ J, ((StratumTransfer.promoted (T U) (N ω) (L ω)).card : ℝ)
    let correction := fun ω => ((IncomingCharge.dummy B M H (raw ω) (Z ω) e j : ℝ) +
      (PickedCharge.shared B M H (N ω) e j).card)
    let P := (slotCap n j : ℝ)
    let D := (ResidualProfile.D n : ℝ)
    let d₀ := SquareProxy.D n
    let W := (J.card : ℝ)
    let m := ((3-j : ℕ) : ℝ) * W
    let μ := (q : ℝ) * m
    let t := StratumSurvival.radius r (P + 1) ((q : ℝ) * (P+1) * m)
    let reCut := ∑ k ∈ ({2,3,4} : Finset ℕ), cutoff k r (D ^ (k-1) * m * (q : ℝ)^k) (k*P)
    let siCut := 2 * cutoff 2 r (W * 3 * (3*d₀ : ℕ) * (q : ℝ)^2)
      (q * ((3*d₀*slotCap n j + 3*(d₀*slotCap n j) : ℕ) : ℝ) + 2 * P)
    let hiCut := fun k : ℕ => cutoff k r (q * ((9*W) * ((q:ℝ)*D)^(k-1)))
      (q * ((9*W + (3*P)*k*D)/n) + k*(3*P))
    mass (atom q) (fun ω => e ∈ L ω ∧ (Y ω + correction ω < μ - t - reCut - siCut -
      (∑ k ∈ ({3,4} : Finset ℕ), hiCut k) ∨ μ+t < Y ω)) ≤ 15 / (n : ℝ) ^ 10 := by
  classical
  intro n r s C' J T A N L Y correction P D d₀ W m μ t reCut siCut hiCut
  let X := @OneRoundMarginal.raw (Label V C) _
  let raw := fun ω => ∑ U ∈ J, ((T U ∩ A ω).card : ℝ)
  let re := fun ω => ∑ U ∈ J, ((T U ∩ (A ω \ N ω)).card : ℝ)
  let O := fun U => OutsideSandwich.outside (killers s C' M H) e (T U)
  let si := fun ω => ∑ U ∈ J, ((IncomingPair.failed (T U) (O U) (A ω)).card : ℝ)
  let hi := fun k ω =>
    count (MarkedHigher.tags J T) (IncomingCharge.high B M H k) (fun _ => 1) (X ω)
  have small : 1 / (n : ℝ)^10 ≤ 3 / (n : ℝ)^10 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have small₂ : 2 / (n : ℝ)^10 ≤ 3 / (n : ℝ)^10 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have bnd := combine (atom q) (fun _ => MeasureTheory.measureReal_nonneg) (fun ω => e ∈ L ω)
    raw Y re si correction hi hiCut μ t reCut siCut (3/(n:ℝ)^10)
  apply le_trans (b := 5 * (3 / (n : ℝ)^10)) _ (by ring_nf; exact le_rfl)
  apply bnd
  · intro ω hv
    obtain ⟨h1,h2⟩ := IncomingCharge.bound B M H (A ω) (Z ω) (X ω) hel inter_subset_left
      inter_subset_right e j hv
    refine ⟨h1,?_⟩
    change raw ω ≤ Y ω + re ω + si ω + (IncomingCharge.dummy B M H (A ω) (Z ω) e j : ℝ) +
      (PickedCharge.shared B M H (N ω) e j).card + ∑ k ∈ ({3,4} : Finset ℕ), hi k ω at h2
    dsimp only [correction]; linarith only [h2]
  · refine (RawPromotion.one B M H hm hk hn e j (by omega) q).trans ?_
    exact small₂
  · exact PromotionRejection.tail B M H hm hel hk hn e j hj q hs
  · refine (IncomingPair.distinct_tail B M H hm hel hk hn e he j hj q).trans ?_
    exact small
  · intro k h
    simp only [mem_insert,mem_singleton] at h
    exact (MarkedHigher.tail B M H hm hk hn e j hj k (by omega) (by omega) q hs).trans small

end AcceptedPromotion

end FourFiveColouring
