/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.CoordinateStar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Realized one-round coordinate-star update when the coordinate is uncovered. -/

@[expose] public section

namespace FourFiveColouring

namespace CoordinateStar

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare RequestRows OldColouring
open OutsideSandwich HistoryUnion OneRoundMarginal GroupedMoment unitInterval

/-- **Exact total outside-star load.** For a coordinate star $J$, count each outside label once
for every $b\in J$ it blocks. The resulting total load is $\sum_{b\in J}|K(b)|-|J|^2$, with $K(b)$
the single blockers of $b$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem mean_eq {V C : Type*} [Fintype (Label V C)] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (x : Coord V C) :
    let J := star H x
    let K := killers (chart V C).support (system B) M H
    (∑ g, load J (fun b => K b \ J) (fun _ => (1 : ℝ)) g) =
      (∑ b ∈ J, ((K b).card : ℝ)) - (J.card : ℝ) ^ 2 := by
  classical
  intro J K
  rw [← OutsideSandwich.flip]
  simp only [one_mul,inter_univ]
  apply eq_sub_iff_add_eq.mpr
  have h (b : Label V C) (hb : b ∈ J) :
      ((K b \ J).card : ℝ) + J.card = (K b).card := by exact_mod_cast subtract_exact B M H x hb
  have hh := sum_congr rfl h
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hh
  simpa only [pow_two] using hh

/-- **One-round concentration of a surviving star.** For an eligible matching history on $n\geq2$
vertices with at most $n$ colours and independent rate $q$ satisfying $qD,qd_0\leq1$ for the
residual and square scales, take any dummy deletions. For a star of size $m$ and outside load $U$,
the next size is centred at $m-qU$ with the linear, higher, dummy, pair and rejection corrections.
The joint probability of the star missing all accepted labels and failure of its two-sided bounds
is at most $8n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem one_round {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hel : Eligible (chart V C).support (system B) M H) (hk : Fintype.card C ≤ Fintype.card V)
    (hn : 2 ≤ Fintype.card V) (x : Coord V C) (q : I)
    (Z : (Label V C → Bool) → Finset (Label V C)) :
    let n := Fintype.card V
    let d := ResidualProfile.D n
    let d₀ := SquareProxy.D n
    let J := star H x
    let m := (J.card : ℝ)
    let s := (chart V C).support
    let K := killers s (system B) M H
    let U := (∑ b ∈ J, ((K b).card : ℝ)) - m ^ 2
    let P := (1560 * n ^ 2 : ℕ) + (1 : ℝ)
    let r := SharedAsymptotic.order n
    let t := StratumSurvival.radius r P ((q : ℝ) * P * U)
    let A := fun ω => H ∩ raw ω
    let N := fun ω => accepted s (system B) M (A ω)
    let L := fun ω => live s (system B) M H (N ω) (Z ω)
    let nxt := fun ω => ((star (L ω) x).card : ℝ)
    let du := fun ω => ((J ∩ Z ω).card : ℝ)
    let pairCut := cutoff 2 r (m * ((q : ℝ) * d₀) ^ 2) P
    let rejCut := fun k : ℕ => cutoff k r ((d : ℝ) ^ (k - 1) * U * (q : ℝ) ^ k) (k * P)
    let lossCut := fun k : ℕ => cutoff (k - 1) r (m * ((q : ℝ) * d) ^ (k - 1))
      ((m + k * (d : ℝ)) / n)
    (q : ℝ) * d ≤ 1 → (q : ℝ) * d₀ ≤ 1 →
    mass (atom q) (fun ω => Disjoint J (N ω) ∧
      (nxt ω + du ω < m - q * U - t - ∑ k ∈ ({3,4} : Finset ℕ), lossCut k ∨
        m - q * U + t + pairCut + (∑ k ∈ ({2,3,4} : Finset ℕ), rejCut k) < nxt ω)) ≤
        8 / (n : ℝ) ^ 10 := by
  classical
  intro n d d₀ J m s K U P r t A N L nxt du pairCut rejCut lossCut hs hs₀
  let v := fun _ : Label V C => (1 : ℝ)
  let T := fun b : Label V C => ({b} : Finset _)
  let O := fun b : Label V C => (T b).biUnion K \ J
  let a := load J O v
  let b := load J T v
  have hpos : 0 < n := by dsimp [n]; omega
  have oo (f : Label V C) : O f = K f \ J := by simp [O,T]
  have sumA : ∑ g, a g = U := by
    have hO : O = fun f => K f \ J := funext oo
    simpa only [a,hO,v] using mean_eq B M H x
  have bn (g : Label V C) : b g = if g ∈ J then (1:ℝ) else 0 := by
    change (∑ i ∈ J with g ∈ ({i} : Finset _), (1 : ℝ)) = _
    simp only [mem_singleton,sum_filter]
    by_cases h : g ∈ J <;> simp [h]
  have JH : J ⊆ H := filter_subset ..
  have sumB : ∑ g ∈ H, b g = m := by
    simp_rw [bn]; rw [← sum_filter]
    have eq : H.filter (· ∈ J) = J := by
      ext g; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨JH h,h⟩⟩
    simp [eq,m]
  have positive : 0 < P := by dsimp [P]; positivity
  have hU : 0 ≤ U := sumA ▸ sum_nonneg fun g _ =>
    ChargeAssembly.load_nn J O v (fun _ _ => zero_le_one) g
  have vv := mul_nonneg (mul_nonneg q.2.1 positive.le) hU
  have tt : 0 ≤ t := by
    have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    dsimp [t,StratumSurvival.radius]; positivity
  have rawBound := RealizedOutside.protected_round B M H hm hel hk hpos J J T
    (fun g hg => singleton_subset_iff.mpr (JH hg)) v (fun _ _ => zero_le_one) q Z r tt
    positive.le (G := 1) zero_le_one d₀ hs₀ hs (fun f _ => by
      change (O f).card ≤ _; rw [oo]
      refine (card_le_card sdiff_subset).trans ((card_le_card (killers_subset B H M hm f)).trans ?_)
      exact (JointOverlap.blockers_size (degree_le_two hm) hk H f).trans (Nat.mul_le_mul_right _
        (Nat.le_add_right ..))) (fun f => by
      have hb := outside_column B M H hm hk x f
      change load J O v f ≤ P
      simp only [load,oo,v,sum_const,nsmul_eq_mul,mul_one]
      exact (show (((star H x).filter fun b => f ∈ K b \ J).card : ℝ) ≤
        (1560 * n ^ 2 : ℕ) by exact_mod_cast hb).trans (by dsimp [P]; linarith)) (fun g _ => by
      change b g ≤ 1; rw [bn]; split <;> norm_num)
  have bound :
      mass (atom q) (fun ω => Disjoint J (N ω) ∧
        ((∑ i ∈ J with T i ⊆ L ω, v i) + (∑ i ∈ J, v i * ((T i ∩ Z ω).card : ℝ)) <
          (∑ i ∈ J, v i) - q * (∑ g, a g) - t - ∑ k ∈ ({3,4} : Finset ℕ),
            cutoff (k - 1) r ((∑ g ∈ H, b g) * ((q : ℝ) * d) ^ (k - 1))
              (((∑ g ∈ H, b g) + 1 * k * d) / n) ∨
          (∑ i ∈ J, v i) - q * (∑ g, a g) + t +
            cutoff 2 r ((∑ i ∈ J, v i) * ((q : ℝ) * d₀) ^ 2) P +
            (∑ k ∈ ({2,3,4} : Finset ℕ), cutoff k r ((d : ℝ) ^ (k - 1) * (∑ g, a g) * (q : ℝ) ^ k)
              (k * P)) < ∑ i ∈ J with T i ⊆ L ω, v i)) ≤
        2 * Real.exp (-(t ^ 2 / (2 * (((q : ℝ) * P * ∑ g, a g) + P * t / 3)))) +
        6 * (1 / 4 : ℝ) ^ r := rawBound
  have ee (ω : Label V C → Bool) : J.filter (fun i => T i ⊆ L ω) = star (L ω) x := by
    ext g
    have hsub : L ω ⊆ H := by
      intro f hf
      simp only [L,FiniteNibble.live,mem_filter,mem_sdiff] at hf
      exact hf.1.1
    simp only [T,star,mem_filter,singleton_subset_iff,J]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hsub h.1,h.2⟩,h.1⟩⟩
  have zz (ω : Label V C → Bool) : (∑ i ∈ J, v i * ((T i ∩ Z ω).card : ℝ)) = du ω := by
    have row (i : Label V C) : v i * ((T i ∩ Z ω).card : ℝ) = if i ∈ Z ω then 1 else 0 := by
      by_cases h : i ∈ Z ω <;> simp [v,T,h]
    simp_rw [row]
    rw [← sum_filter,Finset.filter_mem_eq_inter]; simp [du]
  simp_rw [zz,ee] at bound
  simp only [sumA,sumB,one_mul,v,sum_const,nsmul_eq_mul,mul_one] at bound
  have p0 := (StratumSurvival.radius_tail r positive vv).trans
    ((mul_le_mul_of_nonneg_left (SharedAsymptotic.failure_le hn)
      (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
      (show 2 * (1 / (n : ℝ) ^ 10) = 2 / (n : ℝ) ^ 10 by ring))
  have lim : 2 / (n : ℝ) ^ 10 + 6 * (1 / 4 : ℝ) ^ r ≤ 8 / (n : ℝ) ^ 10 := by
    have h := mul_le_mul_of_nonneg_left (SharedAsymptotic.failure_le hn) (by norm_num : (0 : ℝ) ≤ 6)
    calc
      _ ≤ 2 / (n : ℝ) ^ 10 + 6 * (1 / (n : ℝ) ^ 10) := add_le_add le_rfl h
      _ = _ := by ring
  exact bound.trans ((add_le_add p0 le_rfl).trans lim)

end CoordinateStar

end FourFiveColouring
