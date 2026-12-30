/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.RescaledNibble
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterating the weighted nibble while charging collision waste only once
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem join_batches {I E : Type*} [DecidableEq I] [DecidableEq E] (P : I → Finset E)
    {K C : Finset I} {S : Finset E} (sep : (↑K : Set I).PairwiseDisjoint P)
    (dis : Disjoint S (K.biUnion P)) (inside : ∀ i ∈ C, P i ⊆ S)
    (next : (↑C : Set I).PairwiseDisjoint P) : (↑(K ∪ C) : Set I).PairwiseDisjoint P := by
  have cross (i j) (hi : i ∈ K) (hj : j ∈ C) : Disjoint (P i) (P j) :=
    dis.symm.mono (fun _ he ↦ Finset.mem_biUnion.mpr ⟨i,hi,he⟩) (inside j hj)
  intro i hi j hj ne; rcases Finset.mem_union.mp hi with hi | hi
  · exact (Finset.mem_union.mp hj).elim (fun h ↦ sep hi h ne) (cross i j hi)
  · exact (Finset.mem_union.mp hj).elim (fun h ↦ (cross j i h hi).symm) (fun h ↦ next hi h ne)

private theorem residue_bound {I E : Type*} [Fintype I] [DecidableEq I] [DecidableEq E]
    (P : I → Finset E) (b : I → Bool) (T : Finset E) (C : Finset I) :
    (T \ ((isolatedTiles P b ∪ C).biUnion P)).card ≤ (untouchedPart P T b \ C.biUnion P).card +
      (collisionWaste P T b).card := by
  have split := (uncovered_star_split P T b).1
  have inc : T \ ((isolatedTiles P b ∪ C).biUnion P) ⊆
      (untouchedPart P T b \ C.biUnion P) ∪ collisionWaste P T b := by
    rw [Finset.union_biUnion]; intro e he; obtain ⟨et,out⟩ := Finset.mem_sdiff.mp he
    have miss := Finset.mem_sdiff.mpr ⟨et,fun hit ↦ out (Finset.mem_union_left _ hit)⟩
    rcases Finset.mem_union.mp (split ▸ miss) with active | lost
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨active,fun hit ↦
        out (Finset.mem_union_right _ hit)⟩)
    · exact Finset.mem_union_right _ lost
  exact (Finset.card_le_card inc).trans (Finset.card_union_le ..)

/-- **Packing after finitely many weighted nibble rounds.** Fix $k>0$, $d,R\ge0$, $C,\eta,\xi>0$
and $0<A\le1$. There are $\delta,N>0$ such that for $n\ge N$ the following holds. All tiles have
size $k$; the nonnegative rational weights and the weight through any distinct pair of edges are
bounded by $C/n$. Available tiles and all tests $T_j$ lie in $H$, each $|T_j|\le n$, and
$|H|+2|J|\le3n^d$. Suppose the available weight through each host edge differs from $A$ by at
most $\delta$. Some pairwise edge-disjoint set of available tiles leaves at most
$|T_j|e^{-R\eta}+(R C_k\eta^2+\xi)n$ edges uncovered in every test, where
$C_k=2k(k+1)((4k+1)/\log 2+1)$ is the collision coefficient.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; tracked rounds)][glockKuhnLoOsthus2023]. -/
public theorem iterated_weighted_nibble (k d R : ℕ) (hk : 0 < k) (η C : ℝ) (hη : 0 < η)
    (hc : 0 < C) (A ξ : ℝ) (ha : 0 < A) (a1 : A ≤ 1) (hx : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    ∀ {m : ℕ} {E J : Type*} [DecidableEq E] [Fintype J] (P : Fin m → Finset E) (w : Fin m → ℚ),
      SpreadTiles P w k n C → ∀ (L : Finset (Fin m)) (H : Finset E) (T : J → Finset E),
      (∀ i ∈ L, P i ⊆ H) → (∀ j, T j ⊆ H) → (∀ j, (T j).card ≤ n) →
      H.card + 2 * Fintype.card J ≤ 3 * n ^ d →
      (∀ e ∈ H, |liveWeight P L (fun i ↦ (w i : ℝ)) e - A| ≤ δ) →
      ∃ K ⊆ L, (↑K : Set (Fin m)).PairwiseDisjoint P ∧ ∀ j,
        (((T j) \ K.biUnion P).card : ℝ) ≤ (T j).card * Real.exp (-(R * η)) +
          (R * collisionCoefficient k * η ^ 2 + ξ) * n := by
  classical
  induction R generalizing A ξ with
  | zero =>
    refine ⟨1,zero_lt_one,1,Nat.zero_lt_one,?_⟩
    intro n _ m E J de fj P w spread L H T inH test short events near
    refine ⟨∅,Finset.empty_subset _,by simp,fun j ↦ ?_⟩; simp [mul_nonneg hx.le (Nat.cast_nonneg n)]
  | succ R ih =>
    let g := Real.exp (-(((k-1 : ℕ) : ℝ)*η))
    have gp : 0 < g := Real.exp_pos _
    have small : g ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hη.le))
    obtain ⟨ε,ep,M,mp,follow⟩ := ih (A*g) (ξ/2) (mul_pos ha gp)
      ((mul_le_mul_of_nonneg_left small ha.le).trans_eq (mul_one A) |>.trans a1) (half_pos hx)
    let acc := min ε (ξ/2)
    obtain ⟨δ,dp,N,np,first⟩ := rescaled_nibble_step k d hk η C A acc hη hc ha a1
      (lt_min ep (half_pos hx))
    refine ⟨δ,dp,max M N,lt_of_lt_of_le mp (le_max_left ..),?_⟩
    intro n large m E J de fj P w spread L H T inH test short events near
    obtain ⟨b,ks,sep,dis,ds,inside,sub,tests,roots,stars⟩ := first n ((le_max_right ..).trans large)
      P w spread L H T inH test short events near
    let T' := fun j ↦ untouchedPart P (T j) b
    have short' (j) : (T' j).card ≤ n := (Finset.card_le_card (show T' j ⊆ T j by
      intro e he; simp only [T',untouchedPart,Finset.mem_filter] at he; exact he.1)).trans (short j)
    obtain ⟨K,available,ind,cover⟩ := follow n ((le_max_left ..).trans large) P w spread
      (survivingTiles P L b) (untouchedPart P H b) T' inside tests short'
      (by have le := Finset.card_le_card sub; omega)
      (fun e he ↦ (roots e he).trans (min_le_left ..))
    refine ⟨isolatedTiles P b ∪ K,Finset.union_subset ks (available.trans ds),
      join_batches P sep dis (fun i hi ↦ inside i (available hi)) ind,fun j ↦ ?_⟩
    let α := Real.exp (-(R * η))
    have αn : 0 ≤ α := (Real.exp_pos _).le
    have αU : α ≤ 1 := Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hη.le))
    have star : ((T' j).card : ℝ) ≤ (T j).card * Real.exp (-η) + acc*n := by
      have h := (abs_le.mp (stars j).1).2; change (T' j).card - _ ≤ acc*n at h; linarith
    have compose : Real.exp (-((R+1 : ℕ) * η)) = Real.exp (-η) * α := by
      dsimp only [α]; rw [← Real.exp_add]; push_cast; congr 1; ring
    have before := cover j
    have partial_bound := mul_le_mul_of_nonneg_right star αn
    have remainder := (stars j).2
    have bound := (show (((T j) \ ((isolatedTiles P b ∪ K).biUnion P)).card : ℝ) ≤
      ((T' j \ K.biUnion P).card : ℝ) + (collisionWaste P (T j) b).card by
      exact_mod_cast residue_bound P b (T j) K)
    rw [compose]; push_cast
    have dn : 0 ≤ acc*n := mul_nonneg (le_of_lt (lt_min ep (half_pos hx))) (Nat.cast_nonneg n)
    have wiggle := mul_le_mul_of_nonneg_left αU dn
    have limit := mul_le_mul_of_nonneg_right (min_le_right ε (ξ/2)) (Nat.cast_nonneg (α := ℝ) n)
    dsimp only [α,acc] at *
    nlinarith only [bound,before,partial_bound,remainder,wiggle,limit]

end MathlibExt.Combinatorics.UniversalCycles
