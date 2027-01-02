/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.EnergyPrefixes
public import MathlibExt.GraphTheory.RamseyInducedSizes.InnerEvents
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Bounded-energy switching between the two outer vertex sets

For columns with a common total, subtracting the common mean centers every column. The resulting
prefix energy bound controls the distribution of petal degrees throughout a one-vertex-at-a-time
walk. Its centres are the linear interpolation of the two fixed endpoint degrees.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

private theorem degree_prefixes {n k d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (P : Finset (Fin n)) (M : Finset (Finset (Fin n))) (hP : 0 < P.card)
    (h : ∀ x ∈ M, x.card ≤ k ∧ entries G.Adj x P = d) (hd : (d : ℝ) / P.card ≤ k) :
    ∃ A : ℕ → Finset (Fin n), A 0 = ∅ ∧ A P.card = P ∧
      (∀ i ≤ P.card, A i ⊆ P ∧ (A i).card = i ∧
        ∑ x ∈ M, ((entries G.Adj x (A i) : ℝ) - i * ((d : ℝ) / P.card)) ^ 2 ≤
          i * ((k : ℝ) ^ 2 * M.card)) ∧ ∀ i < P.card, ∃ v ∈ P \ A i, A (i+1) = insert v (A i) := by
  let a := (d : ℝ) / P.card
  let w v x := multiDegree G x v - a
  have hp : 0 < (P.card : ℝ) := Nat.cast_pos.mpr hP
  have he (A : Finset (Fin n)) (x : Finset (Fin n)) :
      (∑ v ∈ A, w v x) = (entries G.Adj x A : ℝ) - A.card * a := by
    simp only [w,sum_sub_distrib,sum_multiDegree,sum_const,nsmul_eq_mul]
  obtain ⟨A,hA₀,hAP,hA,hstep⟩ := exists_energy_prefixes P M w ((k : ℝ)^2*M.card) (by
    intro x hx
    rw [he,(h x hx).2]
    dsimp only [a]
    field_simp
    ring) (by
    intro v _
    have hw (x : Finset (Fin n)) (hx : x ∈ M) : w v x ^ 2 ≤ (k : ℝ)^2 := by
      rw [← sq_abs (w v x)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      apply abs_le.mpr
      have hb := (card_filter_le x (G.Adj v)).trans (h x hx).1
      have hb' : (multiDegree G x v : ℝ) ≤ k := Nat.cast_le.mpr hb
      have h₀ : 0 ≤ multiDegree G x v := Nat.cast_nonneg _
      have ha : 0 ≤ a := by dsimp only [a]; positivity
      change a ≤ k at hd
      dsimp only [w]
      constructor <;> linarith only [ha,hd,hb',h₀]
    have hb := sum_le_sum hw
    simpa only [sum_const, nsmul_eq_mul, mul_comm ((M.card : ℝ))] using hb)
  refine ⟨A,hA₀,hAP,fun i hi => ?_,hstep⟩
  obtain ⟨hsub,hc,hb⟩ := hA i hi
  exact ⟨hsub,hc,by simpa only [he,hc,a] using hb⟩

/-- Suppose `L` and `H` are disjoint sets of the same positive size `s`, and `M` is a nonempty
family of petals of size at most `k` with common degrees `d₁` into `L` and `d₂` into `H`.
There is a walk of `s`-vertex sets from `L` to `H` that exchanges one vertex at each step.
Its degree centres start at `d₁`, end at `d₂`, and change by at most `k` per step. At each
index the sum over `M` of squared deviations from the centre is at most `4s k² |M|`. -/
public theorem outer_energy_walk {n k d₁ d₂ s : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L H : Finset (Fin n)) (M : Finset (Finset (Fin n))) (hL : L.card = s) (hH : H.card = s)
    (hs : 0 < s) (hd : Disjoint L H) (hne : M.Nonempty)
    (h : ∀ x ∈ M, x.card ≤ k ∧ entries G.Adj x L = d₁ ∧ entries G.Adj x H = d₂) :
    ∃ W : ℕ → Finset (Fin n), ∃ a : ℕ → ℝ, W 0 = L ∧ W s = H ∧ a 0 = d₁ ∧ a s = d₂ ∧
      (∀ i ≤ s, W i ⊆ L ∪ H ∧ (W i).card = s ∧
        ∑ x ∈ M, ((entries G.Adj x (W i) : ℝ) - a i) ^ 2 ≤ 4 * s * ((k : ℝ) ^ 2 * M.card)) ∧
      ∀ i < s, |a (i + 1) - a i| ≤ k ∧ ∃ u v : Fin n, ∃ C : Finset (Fin n),
        u ∉ C ∧ v ∉ C ∧ W i = insert u C ∧ W (i + 1) = insert v C := by
  classical
  obtain ⟨p,hp⟩ := hne
  have hposs : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hbound (P : Finset (Fin n)) (hc : P.card = s) : (entries G.Adj p P : ℝ) / s ≤ k := by
    apply (div_le_iff₀ hposs).mpr
    rw [← hc]
    exact_mod_cast (Rel.card_interedges_le_mul G.Adj p P).trans
      (Nat.mul_le_mul_right _ (h p hp).1)
  have hd₁ := hbound L hL
  rw [(h p hp).2.1] at hd₁
  have hd₂ := hbound H hH
  rw [(h p hp).2.2] at hd₂
  obtain ⟨A,ha₀,ha₁,ha,ha'⟩ := degree_prefixes G L M (hL ▸ hs) (fun x hx =>
    ⟨(h x hx).1,(h x hx).2.1⟩) (hL ▸ hd₁)
  obtain ⟨B,hb₀,hb₁,hb,hb'⟩ := degree_prefixes G H M (hH ▸ hs) (fun x hx =>
    ⟨(h x hx).1,(h x hx).2.2⟩) (hH ▸ hd₂)
  rw [hL] at ha₁ ha ha'
  rw [hH] at hb₁ hb hb'
  let W i := (L \ A i) ∪ B i
  let a (i : ℕ) := (d₁ : ℝ) - i*((d₁ : ℝ)/s) + i*((d₂ : ℝ)/s)
  refine ⟨W,a,by simp [W,ha₀,hb₀],by simp [W,ha₁,hb₁],by simp [a],?_,?_,?_⟩
  · dsimp only [a]
    field_simp
    ring
  · intro i hi
    obtain ⟨hAL,hAc,hAE⟩ := ha i hi
    obtain ⟨hBH,hBc,hBE⟩ := hb i hi
    have hdis := hd.mono (show L \ A i ⊆ L from sdiff_subset) hBH
    refine ⟨union_subset_union sdiff_subset hBH, ?_, ?_⟩
    · dsimp only [W]
      rw [card_union_of_disjoint hdis,card_sdiff_of_subset hAL,hL,hAc,hBc]; omega
    have he (x : Finset (Fin n)) (hx : x ∈ M) : entries G.Adj x (W i) + entries G.Adj x (A i) =
        d₁ + entries G.Adj x (B i) := by
      have sym ⦃v w⦄ : G.Adj v w → G.Adj w v := G.adj_symm
      have hsum := entries_union_left G.Adj
        (show Disjoint (L \ A i) (A i) from disjoint_sdiff_self_left) x
      rw [sdiff_union_of_subset hAL] at hsum
      have hLx := (h x hx).2.1
      rw [entries_swap G.Adj sym x L] at hLx
      simp only [W,entries_swap G.Adj sym x _,entries_union_left G.Adj hdis]
      omega
    have hrow (x : Finset (Fin n)) (hx : x ∈ M) : ((entries G.Adj x (W i) : ℝ) - a i)^2 ≤
        2*((entries G.Adj x (A i) : ℝ) - i*((d₁ : ℝ)/s))^2 +
        2*((entries G.Adj x (B i) : ℝ) - i*((d₂ : ℝ)/s))^2 := by
      have he' := congrArg (Nat.cast : ℕ → ℝ) (he x hx)
      simp only [Nat.cast_add] at he'
      dsimp only [a]
      rw [show (entries G.Adj x (W i) : ℝ) = d₁ + entries G.Adj x (B i) - entries G.Adj x (A i)
        by linarith only [he']]
      nlinarith only [sq_nonneg (((entries G.Adj x (A i) : ℝ) - i*((d₁ : ℝ)/s)) +
        ((entries G.Adj x (B i) : ℝ) - i*((d₂ : ℝ)/s)))]
    have he' := sum_le_sum hrow
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at he'
    have hle := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hi)
      (show 0 ≤ (k : ℝ)^2*M.card by positivity)
    linarith only [hAE,hBE,he',hle]
  · intro i hi
    obtain ⟨u,hu,heA⟩ := ha' i hi
    obtain ⟨v,hv,heB⟩ := hb' i hi
    have hAL := (ha i hi.le).1
    have hBH := (hb i hi.le).1
    refine ⟨?_,u,v,(L \ insert u (A i)) ∪ B i, ?_, ?_, ?_, ?_⟩
    · dsimp only [a]
      push_cast
      apply abs_le.mpr
      constructor <;> linarith only [hd₁,hd₂,div_nonneg (Nat.cast_nonneg d₁) hposs.le,
        div_nonneg (Nat.cast_nonneg d₂) hposs.le]
    all_goals obtain ⟨huL,huA⟩ := mem_sdiff.mp hu
    all_goals obtain ⟨hvH,hvB⟩ := mem_sdiff.mp hv
    all_goals have hnotu : u ∉ B i := fun h => disjoint_left.mp hd huL (hBH h)
    all_goals have hnotv : v ∉ L := fun h => disjoint_left.mp hd h hvH
    · simp [hnotu]
    · simp [hnotv,hvB]
    · ext t
      by_cases ht : t = u <;> simp [W,ht,huL,huA]
    · ext t
      simp only [W,heA,heB,mem_union,mem_insert]
      tauto

end MathlibExt.GraphTheory.RamseyInducedSizes
