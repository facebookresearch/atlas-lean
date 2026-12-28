/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.NibbleIteration
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding exact spread fractional covers to arbitrary output precision
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem rounds (k : ℕ) (ε : ℝ) (he : 0 < ε) : ∃ R : ℕ, ∃ η ξ : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < ξ ∧
    Real.exp (-(R * η)) + (R * collisionCoefficient k * η ^ 2 + ξ) ≤ ε := by
  let ξ := min ε 1 / 4
  have xp : 0 < ξ := div_pos (lt_min he zero_lt_one) (by norm_num)
  have x1 : ξ < 1 := by dsimp only [ξ]; linarith [min_le_right ε (1:ℝ)]
  let H := -Real.log ξ
  have hp : 0 < H := neg_pos.mpr (Real.log_neg xp x1)
  let K := collisionCoefficient k
  have kn : 0 ≤ K := by dsimp only [K,collisionCoefficient]; positivity
  obtain ⟨R,large⟩ := exists_nat_gt (max H (K * H^2 / ξ))
  have hr := (le_max_left ..).trans_lt large
  have rp : 0 < (R : ℝ) := hp.trans hr
  let η := H / R
  have ne := div_mul_cancel₀ H rp.ne'
  have eq : (R:ℝ)*η = H := by dsimp only [η]; rw [mul_comm,ne]
  have loss : (R:ℝ) * K * η^2 ≤ ξ := by
    have bound := (div_lt_iff₀ xp).mp ((le_max_right ..).trans_lt large)
    have same : (R:ℝ) * K * η^2 = K * H^2 / R := by dsimp only [η]; field_simp
    rw [same]; exact (div_le_iff₀ rp).mpr (by linarith)
  refine ⟨R,η,ξ,div_pos hp rp,(div_le_one rp).mpr hr.le,xp,?_⟩
  rw [eq,show -H = Real.log ξ by simp [H],Real.exp_log xp]
  change ξ + ((R:ℝ) * K * η^2 + ξ) ≤ ε; dsimp only [ξ] at *
  linarith only [loss,min_le_left ε 1,he]

/-- **Rounding a spread cover on all prescribed stars.** Fix tile size $k\ge2$, spread
constant $C>0$, a polynomial exponent $d$, and target $\epsilon>0$. For all sufficiently
large $n$, let each host edge have exact unit load under a nonnegative rational weighting
of $k$-edge tiles, and every distinct pair have load at most $C/n$. With at most $3n^d$
root and star events and stars of size at most $n$, some edge-disjoint subfamily leaves at
most $\epsilon n$ actual uncovered edges in every star simultaneously. Indexed tiles may
repeat. The requirement $k\ge2$ lets the pair bound control each individual probability.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; weighted finite rounding)][glockKuhnLoOsthus2023]. -/
public theorem round_spread_fractional (k d : ℕ) (hk : 2 ≤ k) (C ε : ℝ) (hc : 0 < C)
    (he : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    ∀ {I E J : Type*} [Fintype I] [DecidableEq E] [Fintype J] (H : Finset E) (P : I → Finset E)
      (w : I → ℚ) (T : J → Finset E), (∀ i, (P i).card = k ∧ 0 ≤ w i ∧ P i ⊆ H) →
      (∀ e ∈ H, (∑ i, if e ∈ P i then w i else 0) = 1) → (∀ e ∈ H, ∀ f ∈ H, e ≠ f →
        (∑ i, if e ∈ P i ∧ f ∈ P i then w i else 0 : ℚ) ≤ C / n) → (∀ j, T j ⊆ H) →
      (∀ j, (T j).card ≤ n) → H.card + 2 * Fintype.card J ≤ 3 * n ^ d →
      ∃ K : Finset I, (↑K : Set I).PairwiseDisjoint P ∧
        ∀ j, (((T j) \ K.biUnion P).card : ℝ) ≤ ε * n := by
  classical
  obtain ⟨R,η,ξ,hη,_,hx,limit⟩ := rounds k ε he
  obtain ⟨δ,dp,N,np,go⟩ := iterated_weighted_nibble k d R (by omega) η C hη hc 1 ξ
    zero_lt_one le_rfl hx
  refine ⟨N,np,?_⟩
  intro n big I E J fi de fj H P w T legal full pair test short events
  let g := (Fintype.equivFin I).symm
  have pos (i) : 0 ≤ (w i : ℝ) := by exact_mod_cast (legal i).2.1
  have pairAll (e f : E) (ne : e ≠ f) :
      (∑ i, if e ∈ P i ∧ f ∈ P i then (w i : ℝ) else 0) ≤ C/n := by
    by_cases used : ∃ i, e ∈ P i ∧ f ∈ P i
    · obtain ⟨i,ei,ff⟩ := used
      simpa only [Rat.cast_sum,apply_ite,Rat.cast_zero] using pair e ((legal i).2.2 ei) f
        ((legal i).2.2 ff) ne
    · rw [Finset.sum_eq_zero (fun i _ ↦ ite_eq_right (fun hit ↦ used ⟨i,hit⟩))]; positivity
  have spread : SpreadTiles (fun i ↦ P (g i)) (fun i ↦ w (g i)) k n C := by
    constructor
    · intro i; refine ⟨(legal _).1,(legal _).2.1,?_⟩
      obtain ⟨e,f,ei,ff,ne⟩ := Finset.one_lt_card_iff.mp (show 1 < (P (g i)).card by
        rw [(legal _).1]; omega)
      have term (j : I) : 0 ≤ (if e ∈ P j ∧ f ∈ P j then (w j : ℝ) else 0) := by
        split_ifs <;> simp [pos]
      have le := Finset.single_le_sum (fun j _ ↦ term j) (Finset.mem_univ (g i))
      rw [ite_eq_left (And.intro ei ff)] at le; exact le.trans (pairAll e f ne)
    · intro e f ne; rw [g.sum_comp (fun i ↦ if e ∈ P i ∧ f ∈ P i then (w i : ℝ) else 0)]
      exact pairAll e f ne
  have exactLoad (e) (eh : e ∈ H) : liveWeight (fun i ↦ P (g i)) Finset.univ
      (fun i ↦ (w (g i) : ℝ)) e = 1 := by
    rw [liveWeight,Finset.sum_filter,g.sum_comp (fun i ↦ if e ∈ P i then (w i : ℝ) else 0)]
    simpa only [Rat.cast_sum,apply_ite,Rat.cast_zero,Rat.cast_one] using
      congrArg (fun x : ℚ ↦ (x : ℝ)) (full e eh)
  obtain ⟨K,_,sep,cover⟩ := go n big _ _ spread Finset.univ H T (fun i _ ↦ (legal _).2.2)
    test short events (fun e eh ↦ by rw [exactLoad e eh,sub_self,abs_zero]; exact dp.le)
  refine ⟨K.image g,?_,?_⟩
  · intro i hi j hj ne; obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj; exact sep ha hb (fun eq ↦ ne (congrArg g eq))
  · intro j; rw [Finset.image_biUnion]; apply (cover j).trans
    have st : ((T j).card : ℝ) ≤ n := by exact_mod_cast short j
    have first := mul_le_mul_of_nonneg_right st (Real.exp_pos (-(R*η))).le
    have last := mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg (α := ℝ) n)
    nlinarith only [first,last]

end MathlibExt.Combinatorics.UniversalCycles
