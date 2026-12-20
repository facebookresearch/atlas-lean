/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A square-root exponent for graph Ramsey numbers

A book consists of a clique (its spine) and a reservoir of common neighbours. We double
its spine repeatedly, allowing the colour to change. With the high-degree vertices on
the spine, failure of greedy embedding in the reservoir gives a pair almost complete
in the opposite colour. Dependent random choice lets us join spines across that pair.
Recursing on both halves gives a long spine at the cost of only logarithmically many
splits along a path. The degree threshold halves between stages, so the total cost in
the exponent is bounded by a constant times the initial threshold.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record `UM-30006926`, `EP-546`), CC BY 4.0. The original statement also notes a comparison
with Formal Conjectures, `ErdosProblems/546.lean` (not read; unverified). No code from
that file is used here.
-/

namespace MathlibExt.GraphTheory.RamseyNumberSqrtEdgesErdosProblem546Wanted

open Finset SimpleGraph

variable {W V : Type} {H : SimpleGraph W} {Y : Finset W} {a n : ℕ}

-- We will use this integer Bernoulli bound both for biased Ramsey selection and
-- for survival under sampling. Each block of M choices costs at most a factor two.
private lemma survive {M x y : ℕ} (hM : 0 < M) (hxy : x ≤ y)
    (h : 2 * M * y ≤ 2 * M * x + y) (d : ℕ) : y ^ (M * d) ≤ 2 ^ d * x ^ (M * d) := by
  have aux (j : ℕ) : 2 * M * y ^ j ≤ 2 * M * x ^ j + j * y ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ := Nat.mul_le_mul_right (y ^ j) h
      have h₂ := Nat.mul_le_mul_right x ih
      have h₃ := Nat.mul_le_mul_left (j * y ^ j) hxy
      rw [pow_succ, pow_succ]
      linarith only [h₁, h₂, h₃]
  have block : y ^ M ≤ 2 * x ^ M := by
    apply Nat.le_of_mul_le_mul_left _ hM
    linarith only [aux M]
  simpa only [pow_mul, mul_pow] using Nat.pow_le_pow_left block d

private def Book (H : SimpleGraph W) (Y : Finset W) (n a : ℕ) : Prop :=
  ∃ X ⊆ Y, #X = n ∧ H.IsClique X ∧
    ∃ Z ⊆ Y, a ≤ #Z ∧ ∀ x ∈ X, ∀ z ∈ Z, H.Adj x z

private lemma Book.mono {U : Finset W} (h : Book H U n a) (sub : U ⊆ Y) : Book H Y n a := by
  obtain ⟨X, hx, size, cl, Z, hz, large, adj⟩ := h
  exact ⟨X, hx.trans sub, size, cl, Z, hz.trans sub, large, adj⟩

private lemma Book.step {v : W} [DecidablePred (H.Adj v)] (hv : v ∈ Y)
    (h : Book H (Y.filter (H.Adj v)) n a) :
    Book H Y (n + 1) a := by
  classical
  obtain ⟨X, hx, size, cl, Z, hz, large, adj⟩ := h
  have hnot : v ∉ X := fun h => H.irrefl (mem_filter.mp (hx h)).2
  refine ⟨insert v X, insert_subset hv (hx.trans (filter_subset ..)), by simp [hnot, size], ?_,
    Z, hz.trans (filter_subset ..), large, ?_⟩
  · rw [coe_insert]
    exact cl.insert fun x h _ => (mem_filter.mp (hx h)).2
  · intro x h z hz'
    rcases mem_insert.mp h with rfl | h
    · exact (mem_filter.mp (hz hz')).2
    · exact adj x h z hz'

private lemma Book.zero (H : SimpleGraph W) (h : a ≤ #Y) : Book H Y 0 a :=
  ⟨∅, empty_subset _, rfl, by simp, Y, Subset.rfl, h, by simp⟩

private lemma split_count [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {v : W} (hv : v ∈ Y) :
    #(Y.filter (H.Adj v)) + #(Y.filter (Hᶜ.Adj v)) + 1 = #Y := by
  have blue : Y.filter (Hᶜ.Adj v) = (Y.erase v).filter (fun x => ¬H.Adj v x) := by
    ext x
    simp [compl_adj, ne_comm, and_left_comm, and_assoc]
  have red : Y.filter (H.Adj v) = (Y.erase v).filter (H.Adj v) := by
    ext x
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [red, blue, card_filter_add_card_filter_not, card_erase_add_one hv]

-- Giving red a weight K - 1 lets the red spine be much longer than the blue one.
private lemma biased (H : SimpleGraph W) {K : ℕ} (hK : 2 ≤ K) (r b : ℕ)
    (h : K ^ (r + b) * (a + 1) ≤ (K - 1) ^ r * (#Y + 1)) :
    Book H Y r a ∨ Book Hᶜ Y b a := by
  classical
  have enough {r b t : ℕ} (hh : K ^ (r + b) * (a + 1) ≤ (K - 1) ^ r * (t + 1)) :
      a ≤ t := by
    have le : (K - 1) ^ r ≤ K ^ (r + b) :=
      (Nat.pow_le_pow_left (Nat.sub_le ..) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have he := Nat.le_of_mul_le_mul_left (hh.trans (Nat.mul_le_mul_right _ le))
      (Nat.pow_pos (show 0 < K by omega))
    omega
  induction r generalizing Y b with
  | zero => exact Or.inl (Book.zero H (enough h))
  | succ r ihr =>
    induction b generalizing Y with
    | zero => exact Or.inr (Book.zero Hᶜ (enough h))
    | succ b ihb =>
      have hpos : 0 < #Y := by
        by_contra! he
        have le : (K - 1) ^ (r + 1) ≤ K ^ (r + 1 + b) :=
          (Nat.pow_le_pow_left (Nat.sub_le ..) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.add_succ, pow_succ, show #Y = 0 by omega, zero_add, mul_one] at h
        have hp := Nat.pow_pos (n := r + 1 + b) (show 0 < K by omega)
        rw [mul_assoc] at h
        have := Nat.le_of_mul_le_mul_left ((h.trans le).trans_eq (Nat.mul_one _).symm) hp
        nlinarith
      obtain ⟨v, hv⟩ := card_pos.mp hpos
      have split := split_count H hv
      by_cases hr : (K - 1) * (#Y + 1) ≤ K * (#(Y.filter (H.Adj v)) + 1)
      · have next : K ^ (r + (b + 1)) * (a + 1) ≤
            (K - 1) ^ r * (#(Y.filter (H.Adj v)) + 1) := by
          apply Nat.le_of_mul_le_mul_left _ (show 0 < K by omega)
          rw [Nat.succ_add, pow_succ, pow_succ (K - 1)] at h
          linarith only [h, Nat.mul_le_mul_left ((K - 1) ^ r) hr]
        rcases ihr _ next with p | p
        · exact Or.inl (p.step hv)
        · exact Or.inr (p.mono (filter_subset ..))
      · have hb : #Y + 1 ≤ K * (#(Y.filter (Hᶜ.Adj v)) + 1) := by
          have he : K - 1 + 1 = K := by omega
          nlinarith only [hr, congrArg (K * ·) split, congrArg (· * (#Y + 1)) he]
        have next : K ^ (r + 1 + b) * (a + 1) ≤
            (K - 1) ^ (r + 1) * (#(Y.filter (Hᶜ.Adj v)) + 1) := by
          apply Nat.le_of_mul_le_mul_left _ (show 0 < K by omega)
          rw [Nat.add_succ, pow_succ] at h
          linarith only [h, Nat.mul_le_mul_left ((K - 1) ^ (r + 1)) hb]
        rcases ihb next with p | p
        · exact Or.inl (p.mono (filter_subset ..))
        · exact Or.inr (p.step hv)

private lemma biased_pow (H : SimpleGraph W) (L d e : ℕ) (hd : 0 < d)
    (h : 2 ^ (e + (L + 3) * d) ≤ #Y) :
    Book H Y (2 ^ L * d) (2 ^ e) ∨ Book Hᶜ Y d (2 ^ e) := by
  let K := 2 ^ (L + 1)
  have hK : K = 2 * 2 ^ L := by rw [show K = _ from pow_succ 2 L, mul_comm]
  have hp : 0 < 2 ^ L := by positivity
  have hk : 2 ≤ K := by omega
  have block : K ^ (2 ^ L * d) ≤ 2 ^ d * (K - 1) ^ (2 ^ L * d) := by
    apply survive hp (Nat.sub_le ..)
    rw [← hK, ← mul_add_one, Nat.sub_add_cancel (by omega)]
  have room : 2 ^ d * K ^ d * (2 ^ e + 1) ≤ #Y + 1 := by
    have ha : 2 ^ e + 1 ≤ 2 ^ (e + 1) := by
      rw [pow_succ]; have : 0 < 2 ^ e := by positivity
      omega
    refine (Nat.mul_le_mul_left _ ha).trans (le_trans ?_ (h.trans (Nat.le_succ _)))
    dsimp only [K]
    rw [← pow_mul, ← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    linarith
  apply biased H hk
  rw [pow_add]
  calc
    _ ≤ (2 ^ d * (K - 1) ^ (2 ^ L * d)) * K ^ d * (2 ^ e + 1) := by gcongr
    _ = (K - 1) ^ (2 ^ L * d) * (2 ^ d * K ^ d * (2 ^ e + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ room

/- The usual single-host dependent random choice lemma does not track which side
contains the common neighbours. Here the two pools need not even be disjoint. Count
ordered samples from B; a sample witnessing any bad r-set is discarded in full. -/
private lemma select_pool (J : SimpleGraph W) [DecidableRel J.Adj] (A B : Finset W)
    {M d r z : ℕ} (hM : 0 < M) (hb : 0 < #B) (ha : (z + 2) * 2 ^ d ≤ #A)
    (dense : ∀ x ∈ A, 2 * M * #B ≤ 2 * M * #(B.filter (J.Adj x)) + #B)
    (budget : #A ^ (r + 1) * z ^ (M * d) ≤ #B ^ (M * d)) :
    ∃ U ⊆ A, z ≤ #U ∧ ∀ X ⊆ U, #X = r →
      ∃ T ⊆ B, z ≤ #T ∧ ∀ x ∈ X, ∀ y ∈ T, J.Adj x y := by
  classical
  let t := M * d
  let F := Fintype.piFinset fun _ : Fin t => B
  let pool (f : Fin t → W) := A.filter fun x => ∀ i, J.Adj x (f i)
  let common (X : Finset W) := B.filter fun y => ∀ x ∈ X, J.Adj x y
  let bad := (A.powersetCard r).filter fun X => #(common X) < z
  let draws (X : Finset W) := Fintype.piFinset fun _ : Fin t => common X
  let discard := bad.biUnion draws
  have hf : #F = #B ^ t := Fintype.card_piFinset_const B t
  have hcost : #discard * #A ≤ #F := by
    have hd : #discard ≤ #A ^ r * z ^ t := calc
      _ ≤ ∑ X ∈ bad, #(draws X) := card_biUnion_le
      _ ≤ ∑ _X ∈ bad, z ^ t := by
        refine sum_le_sum fun X hx => ?_
        simp only [draws, Fintype.card_piFinset_const]
        exact Nat.pow_le_pow_left (mem_filter.mp hx).2.le _
      _ = #bad * z ^ t := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ <| (card_filter_le ..).trans
        ((card_powersetCard ..).le.trans (Nat.choose_le_pow ..))
    rw [hf]
    refine (Nat.mul_le_mul_right _ hd).trans (le_trans ?_ budget)
    rw [pow_succ, mul_right_comm]
  have count : (∑ f ∈ F, #(pool f)) = ∑ x ∈ A, #(B.filter (J.Adj x)) ^ t := by
    simp only [pool, card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_boole, ← card_filter, ← Fintype.card_piFinset_const]
    simp only [Nat.cast_id]
    congr 1
    ext f
    simp [F, forall_and]
  have lower : #F * (z + 2) ≤ ∑ f ∈ F, #(pool f) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) (n := d))
    rw [count, mul_sum]
    calc
      _ = ((z + 2) * 2 ^ d) * #F := by ring
      _ ≤ #A * #F := Nat.mul_le_mul_right _ ha
      _ = ∑ _x ∈ A, #F := by simp
      _ ≤ _ := sum_le_sum fun x hx => by
        rw [hf]
        exact survive hM (card_filter_le ..) (dense x hx) d
  have good : ∃ f ∈ F, f ∉ discard ∧ z ≤ #(pool f) := by
    by_contra! h
    have upper : ∑ f ∈ F, #(pool f) ≤ #F * z + #F := calc
      _ ≤ ∑ f ∈ F, (z + if f ∈ discard then #A else 0) := by
        refine sum_le_sum fun f hF => ?_
        split_ifs with hd
        · exact (card_filter_le ..).trans (Nat.le_add_left ..)
        · exact (h f hF hd).le.trans (Nat.le_add_right ..)
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ (card_le_card
          (show F.filter (· ∈ discard) ⊆ discard from fun _ h => (mem_filter.mp h).2))).trans
            hcost) _
    have pos : 0 < #F := hf.symm ▸ Nat.pow_pos hb
    linarith
  obtain ⟨f, hF, safe, size⟩ := good
  refine ⟨pool f, filter_subset .., size, fun X hX hx => ?_⟩
  refine ⟨common X, filter_subset .., ?_, fun x hx y hy => (mem_filter.mp hy).2 x hx⟩
  by_contra! small
  apply safe
  refine mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨hX.trans (filter_subset ..), hx⟩, small⟩, Fintype.mem_piFinset.mpr fun i => ?_⟩
  exact mem_filter.mpr ⟨Fintype.mem_piFinset.mp hF i, fun x hx => (mem_filter.mp (hX hx)).2 i⟩

private lemma join_books {X T : Finset W} (hx : X ⊆ Y) (cl : H.IsClique X)
    (size : #X = n) (ht : T ⊆ Y) (edges : ∀ x ∈ X, ∀ y ∈ T, H.Adj x y)
    (book : Book H T n a) : Book H Y (n + n) a := by
  classical
  obtain ⟨S, hs, sz, cs, Z, hz, large, adj⟩ := book
  have disj : Disjoint X S := disjoint_left.mpr fun x h k => H.irrefl (edges x h x (hs k))
  refine ⟨X ∪ S, union_subset hx (hs.trans ht), by rw [card_union_of_disjoint disj, size, sz],
    ?_, Z, hz.trans ht, large, ?_⟩
  · intro x h y k ne
    rcases mem_union.mp h with h | h <;> rcases mem_union.mp k with k | k
    · exact cl h k ne
    · exact edges x h y (hs k)
    · exact (edges y k x (hs h)).symm
    · exact cs h k ne
  · intro x h y k
    exact (mem_union.mp h).elim (fun h => edges x h y (hz k)) (fun h => adj x h y k)

section Greedy

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj] {K z : ℕ}

-- A failed split guarantees that all but fewer than z vertices have useful red
-- degree into each large candidate set. The extra one accounts for the diagonal.
private def SparsePair (Y : Finset W) (K z : ℕ) : Prop :=
  ∃ A ⊆ Y, ∃ B ⊆ Y, z ≤ #A ∧ z ≤ #B ∧
    ∀ x ∈ A, K * #B ≤ K * #(B.filter (Hᶜ.Adj x)) + #B

private lemma few_bad (no : ¬SparsePair H Y K z) {B : Finset W} (sub : B ⊆ Y)
    (large : z ≤ #B) : #(Y.filter fun x => K * (#(B.filter (H.Adj x)) + 1) < #B) < z := by
  classical
  by_contra! many
  apply no
  refine ⟨_, filter_subset .., B, sub, many, large, fun x hx => ?_⟩
  have bound : #B ≤ #(B.filter (H.Adj x)) + #(B.filter (Hᶜ.Adj x)) + 1 := by
    have h := split_count H (mem_insert_self x B)
    simp [filter_insert] at h
    exact (card_le_card (subset_insert x B)).trans h.ge
  linarith only [(mem_filter.mp hx).2, Nat.mul_le_mul_left K bound]

-- The candidates of y pay a factor K per remaining neighbour, and one spare vertex
-- per remaining step, so that injectivity never forces an extra factor K.
private lemma greedy [Nonempty W] (hk : 0 < K) (no : ¬SparsePair H Y K z)
    (s : Finset V) (C : V → Finset W) (sub : ∀ y ∈ s, C y ⊆ Y)
    (room : ∀ y ∈ s, ((Fintype.card V + 1) * z + #s) * K ^ #(s.filter (G.Adj y)) ≤ #(C y)) :
    ∃ f : V → W, Set.InjOn f s ∧ (∀ y ∈ s, f y ∈ C y) ∧
      ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → H.Adj (f x) (f y) := by
  classical
  let p := (Fintype.card V + 1) * z
  induction s using Finset.induction_on generalizing C with
  | empty => exact ⟨fun _ => Classical.arbitrary W, by simp, by simp, by simp⟩
  | @insert v s hv ih =>
    have big (y) (hy : y ∈ insert v s) : p + (#s + 1) ≤ #(C y) := by
      have := room y hy
      rw [card_insert_of_notMem hv] at this
      exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hk)) this
    let bad (y : V) := Y.filter fun u => K * (#((C y).filter (H.Adj u)) + 1) < #(C y)
    have few : #(s.biUnion bad) < #(C v) := by
      have le : #(s.biUnion bad) ≤ #s * z := calc
        _ ≤ ∑ y ∈ s, #(bad y) := card_biUnion_le
        _ ≤ ∑ _y ∈ s, z := by
          refine sum_le_sum fun y hy => ?_
          have hi : y ∈ insert v s := mem_insert_of_mem hy
          have h := big y hi
          have hz : z ≤ p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          exact (few_bad H no (sub y hi) (by omega)).le
        _ = _ := by simp
      have hp : #s * z ≤ p := Nat.mul_le_mul_right _ ((card_le_univ s).trans (Nat.le_succ _))
      have := big v (mem_insert_self ..)
      omega
    obtain ⟨u, hu, good⟩ : ∃ u ∈ C v, u ∉ s.biUnion bad := by
      by_contra! h
      exact (not_le_of_gt few) (card_le_card h)
    let D (y : V) := if G.Adj y v then (C y).filter (H.Adj u) else (C y).erase u
    have smaller (y) : D y ⊆ C y := by
      dsimp only [D]; split <;> first | exact filter_subset .. | exact erase_subset ..
    have step (y) (hy : y ∈ s) : (p + #s) * K ^ #(s.filter (G.Adj y)) ≤ #(D y) := by
      have hi : y ∈ insert v s := mem_insert_of_mem hy
      have h := room y hi
      rw [card_insert_of_notMem hv, filter_insert] at h
      have pos : 0 < K ^ #(s.filter (G.Adj y)) := Nat.pow_pos hk
      dsimp only [D]
      by_cases adj : G.Adj y v
      · rw [ite_eq_left adj, card_insert_of_notMem (fun h => hv (mem_filter.mp h).1), pow_succ] at h
        rw [ite_eq_left adj]
        have useful : #(C y) ≤ K * (#((C y).filter (H.Adj u)) + 1) := by
          by_contra! small
          exact good (mem_biUnion.mpr
            ⟨y, hy, mem_filter.mpr ⟨sub v (mem_insert_self ..) hu, small⟩⟩)
        have h' := h.trans useful
        rw [← mul_assoc, mul_comm K] at h'
        have := Nat.le_of_mul_le_mul_right h' hk
        dsimp [p]; linarith
      · rw [ite_eq_right adj] at h ⊢
        refine (le_trans ?_ (pred_card_le_card_erase (s := C y) (a := u)))
        dsimp [p]
        exact Nat.le_sub_one_of_lt (by linarith)
    obtain ⟨f, inj, mem, edges⟩ := ih D
      (fun y hy => (smaller y).trans (sub y (mem_insert_of_mem hy))) step
    have avoid (y) (hy : y ∈ s) : f y ≠ u := by
      have h := mem y hy
      dsimp only [D] at h
      split at h
      · exact (mem_filter.mp h).2.ne.symm
      · exact (mem_erase.mp h).1
    have link (y) (hy : y ∈ s) (adj : G.Adj y v) : H.Adj u (f y) := by
      have h := mem y hy
      simp only [D, ite_eq_left adj, mem_filter] at h
      exact h.2
    have ne {x} (h : x ∈ s) : x ≠ v := fun e => hv (e ▸ h)
    refine ⟨Function.update f v u, ?_, ?_, ?_⟩
    · intro x h₁ y h₂
      rcases mem_insert.mp h₁ with rfl | hx <;> rcases mem_insert.mp h₂ with rfl | hy
      · exact fun _ => rfl
      · simp [ne hy, Ne.symm (avoid y hy)]
      · simp [ne hx, avoid x hx]
      · simpa only [Function.update_of_ne (ne hx), Function.update_of_ne (ne hy)] using
          (fun e => inj hx hy e : f x = f y → x = y)
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · simpa using hu
      · rw [Function.update_of_ne (ne hy)]
        exact smaller y (mem y hy)
    · intro x h₁ y h₂ adj
      rcases mem_insert.mp h₁ with rfl | hx <;> rcases mem_insert.mp h₂ with rfl | hy
      · exact (adj.ne rfl).elim
      · simpa [ne hy] using link y hy adj.symm
      · simpa [ne hx] using (link x hx adj).symm
      · simpa [ne hx, ne hy] using edges x hx y hy adj

-- Put vertices of degree greater than d on the spine. This works with *any*
-- sufficiently large subset of the reservoir, so we can recurse inside both pools.
private lemma force_pair [Nonempty W] (free : ¬G.IsContained H) {X : Finset W}
    (cl : H.IsClique X) (cross : ∀ x ∈ X, ∀ y ∈ Y, H.Adj x y)
    {d : ℕ} (hd : 0 < d) (total : ∑ v, G.degree v ≤ #X * d) (hk : 0 < K)
    (room : ((Fintype.card V + 1) * z + Fintype.card V) * K ^ d ≤ #Y) :
    SparsePair H Y K z := by
  classical
  by_contra no
  let S := univ.filter fun v => G.degree v ≤ d
  let T := univ \ S
  have hT : #T ≤ #X := by
    apply Nat.le_of_mul_le_mul_right _ hd
    calc
      _ = ∑ _v ∈ T, d := by simp
      _ ≤ ∑ v ∈ T, G.degree v := by
        refine sum_le_sum fun v hv => ?_
        exact (not_le.mp (fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _, h⟩))).le
      _ ≤ _ := (sum_le_sum_of_subset (subset_univ _)).trans total
  obtain ⟨g, hg⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card ↥T ≤ #X by simpa using hT)
  have hgX (v : T) : g v ∈ X := hg ⟨v, rfl⟩
  have low (y) (hy : y ∈ S) : #(S.filter (G.Adj y)) ≤ d := by
    have sub : S.filter (G.Adj y) ⊆ G.neighborFinset y := fun x hx =>
      (G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2
    exact (card_le_card sub).trans
      ((G.card_neighborFinset_eq_degree y).le.trans (mem_filter.mp hy).2)
  obtain ⟨f, inj, mem, edges⟩ := greedy G H hk no S (fun _ => Y) (fun _ _ => Subset.rfl)
    (fun y hy => (Nat.mul_le_mul (Nat.add_le_add_left (card_le_univ S) _)
      (Nat.pow_le_pow_right hk (low y hy))).trans room)
  let high (x : V) (h : x ∉ S) : T := ⟨x, mem_sdiff.mpr ⟨mem_univ x, h⟩⟩
  let F (x : V) := if h : x ∈ S then f x else g (high x h)
  have maps (x y) (adj : G.Adj x y) : H.Adj (F x) (F y) := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simpa [F, hx, hy] using edges x hx y hy adj
    · simpa [F, hx, hy] using (cross _ (hgX (high y hy)) _ (mem x hx)).symm
    · simpa [F, hx, hy] using cross _ (hgX (high x hx)) _ (mem y hy)
    · simp only [F, hx, hy, dite_false]
      exact cl (hgX _) (hgX _) (fun e => adj.ne (congrArg Subtype.val (g.injective e)))
  refine free ⟨⟨⟨F, fun {x y} => maps x y⟩, ?_⟩⟩
  intro x y eq
  change F x = F y at eq
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · exact inj hx hy (by simpa [F, hx, hy] using eq)
  · exact ((cross _ (hgX (high y hy)) _ (mem x hx)).ne (by simpa [F, hx, hy] using eq.symm)).elim
  · exact ((cross _ (hgX (high x hx)) _ (mem y hy)).ne (by simpa [F, hx, hy] using eq)).elim
  · simp only [F, hx, hy, dite_false] at eq
    exact congrArg Subtype.val (g.injective eq)

end Greedy

/- At stage i the maximum degree left for greedy embedding is d, and a spine of
length 2 · 4^i · d can absorb the other vertices. The next spine is twice as long,
so the binary recursion needs depth 2i + 2 to build it out of spines of length d.
The exponent reserve is quadratic in i, times d. -/
private def reserve (i : ℕ) := 1024 * (i + 4) ^ 2

private def depth (i : ℕ) := 2 * i + 2

private def samples (i : ℕ) := 2 ^ (4 * i + 21)

private def cost (i : ℕ) := 8 * (i + 4)

private lemma samples_bound (i : ℕ) : reserve i * (2 ^ depth i + 1) ≤ samples i := by
  have h : i + 4 ≤ 2 ^ (i + 4) := (Nat.lt_two_pow_self).le
  have h' : 2 ^ depth i + 1 ≤ 2 ^ (depth i + 1) := by
    rw [pow_succ]; have : 0 < 2 ^ depth i := by positivity
    omega
  calc
    _ ≤ 2 ^ 10 * (2 ^ (i + 4)) ^ 2 * 2 ^ (depth i + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left h _)) h'
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add]; unfold samples depth; ring_nf

private lemma sample_budget {i j b d u v : ℕ} (hd : 0 < d) (hj : j ≤ depth i)
    (hu : u ≤ 2 ^ (reserve i * d)) (hv : 2 ^ (b + d + 2) ≤ v) :
    u ^ (2 ^ j * d + 1) * (2 ^ b) ^ (samples i * d) ≤ v ^ (samples i * d) := by
  have sz : 2 ^ j * d + 1 ≤ (2 ^ depth i + 1) * d := by
    rw [add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj)) hd
  have bound := Nat.mul_le_mul_right (d * d) (samples_bound i)
  calc
    _ ≤ (2 ^ (reserve i * d)) ^ (2 ^ j * d + 1) * (2 ^ b) ^ (samples i * d) := by gcongr
    _ ≤ (2 ^ (b + d + 2)) ^ (samples i * d) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      linarith only [Nat.mul_le_mul_left (reserve i * d) sz, bound, Nat.zero_le (samples i * d)]
    _ ≤ _ := Nat.pow_le_pow_left hv _

private lemma greedy_budget {i d n : ℕ} (hd : 0 < d) (hn : n ≤ 2 * (2 ^ i * d) ^ 2) (b : ℕ) :
    ((n + 1) * 2 ^ (b + d + 2) + n) * (2 * samples i) ^ d ≤ 2 ^ (b + cost i * d) := by
  let P := 2 ^ (2 * i + 1 + 2 * d)
  let z := 2 ^ (b + d + 2)
  have np : n ≤ P := calc
    _ ≤ 2 * (2 ^ i * d) ^ 2 := hn
    _ ≤ 2 * (2 ^ i * 2 ^ d) ^ 2 := by gcongr; exact (Nat.lt_two_pow_self).le
    _ = P := by
      unfold P
      rw [← pow_add, ← pow_mul, mul_comm 2, ← pow_succ]
      congr 1; ring
  have hp : 1 ≤ P := Nat.pow_pos (by decide)
  have hz : 1 ≤ z := Nat.pow_pos (by decide)
  have hK : 2 * samples i = 2 ^ (4 * i + 22) := by rw [samples, mul_comm, ← pow_succ]
  calc
    _ ≤ (2 ^ 2 * P * z) * (2 * samples i) ^ d := by
      apply Nat.mul_le_mul_right
      change (n + 1) * z + n ≤ _
      linarith only [np, Nat.mul_le_mul_right z np, Nat.mul_le_mul_right z hp,
        Nat.mul_le_mul_left P hz, Nat.zero_le (P * z)]
    _ ≤ _ := by
      unfold P z cost
      rw [hK, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

private lemma reserve_step (i d : ℕ) :
    reserve (i + 1) * d + (depth i + 3 + depth i * cost i) * (d * 2) ≤
      reserve i * (d * 2) := by
  unfold reserve depth cost
  linarith only [Nat.zero_le d, Nat.zero_le (i * d), Nat.zero_le (i ^ 2 * d)]

-- Both branches need the same amount of space. Only after choosing the first blue
-- spine do we specify the second pool, inside its common neighbourhood.
private lemma amplify [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {i d e : ℕ} (hd : 0 < d) (cap : #Y ≤ 2 ^ (reserve i * d))
    (split : ∀ P ⊆ Y, ∀ b : ℕ, 2 ^ (b + cost i * d) ≤ #P →
      SparsePair H P (2 * samples i) (2 ^ (b + d + 2)))
    (j : ℕ) (hj : j ≤ depth i) (P : Finset W) (sub : P ⊆ Y)
    (size : 2 ^ (e + (depth i + 3 + j * cost i) * d) ≤ #P) :
    Book H P (2 ^ depth i * d) (2 ^ e) ∨ Book Hᶜ P (2 ^ j * d) (2 ^ e) := by
  induction j generalizing P with
  | zero => simpa using biased_pow H (depth i) d e hd (by simpa using size :
      2 ^ (e + (depth i + 3) * d) ≤ #P)
  | succ j ih =>
    let b := e + (depth i + 3 + j * cost i) * d
    have room : 2 ^ (b + cost i * d) ≤ #P := by
      convert size using 2
      dsimp only [b]; ring
    obtain ⟨A, ha, B, hb, na, nb, dense⟩ := split P sub b room
    have big : (2 ^ b + 2) * 2 ^ d ≤ #A := by
      refine le_trans ?_ na
      rw [pow_add _ _ 2, pow_add _ b d]
      have h : 1 ≤ 2 ^ b := Nat.pow_pos (by decide)
      linarith only [Nat.mul_le_mul_right (2 ^ d) h, Nat.zero_le (2 ^ b * 2 ^ d)]
    have small := (card_le_card (ha.trans sub)).trans cap
    have hj' := Nat.le_of_succ_le hj
    have hM : 0 < samples i := by unfold samples; positivity
    obtain ⟨U, hu, nu, choose⟩ := select_pool Hᶜ A B hM (lt_of_lt_of_le (by positivity) nb)
      big dense (sample_budget hd hj' small nb)
    rcases ih hj' U (hu.trans (ha.trans sub)) nu with red | blue
    · exact Or.inl (red.mono (hu.trans ha))
    obtain ⟨X, hx, nx, cl, _⟩ := blue
    obtain ⟨T, ht, nt, edges⟩ := choose X hx nx
    rcases ih hj' T (ht.trans (hb.trans sub)) nt with red | blue
    · exact Or.inl (red.mono (ht.trans hb))
    right
    rw [pow_succ, mul_two, add_mul]
    exact join_books (hx.trans (hu.trans ha)) cl nx (ht.trans hb) edges blue

-- At the last stage the spine alone already contains the whole graph.
private lemma finish [Fintype V] (G : SimpleGraph V) {X : Finset W} (cl : H.IsClique X)
    (size : Fintype.card V ≤ #X) : G.IsContained H := by
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset size
  exact ⟨⟨⟨f, fun {x y} h => cl (hf ⟨x, rfl⟩) (hf ⟨y, rfl⟩) (f.injective.ne h.ne)⟩,
    f.injective⟩⟩

private lemma stages [Fintype V] [Nonempty W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) (k i : ℕ)
    (hn : Fintype.card V ≤ 2 * (2 ^ i * 2 ^ k) ^ 2)
    (hs : ∑ v, G.degree v ≤ 2 * (2 ^ i * 2 ^ k) ^ 2)
    (book : Book H Y (2 ^ (2 * i + 1) * 2 ^ k) (2 ^ (reserve i * 2 ^ k))) :
    G.IsContained H ∨ G.IsContained Hᶜ := by
  classical
  induction k generalizing i H Y with
  | zero =>
    obtain ⟨X, _, size, cl, _⟩ := book
    left
    apply finish G cl
    rw [size, pow_succ, mul_comm 2 i, pow_mul]
    simpa [mul_comm] using hn
  | succ k ih =>
    by_cases free : G.IsContained H
    · exact Or.inl free
    obtain ⟨X, _, size, cl, Z, _, large, cross⟩ := book
    obtain ⟨U, hu, nu⟩ := exists_subset_card_eq large
    have total : ∑ v, G.degree v ≤ #X * 2 ^ (k + 1) := by
      rw [size, pow_succ 2 (2 * i), mul_comm 2 i, pow_mul]
      exact hs.trans_eq (by ring)
    have split (P : Finset W) (hp : P ⊆ U) (b : ℕ)
        (room : 2 ^ (b + cost i * 2 ^ (k + 1)) ≤ #P) :
        SparsePair H P (2 * samples i) (2 ^ (b + 2 ^ (k + 1) + 2)) := by
      refine force_pair G H free cl (fun x hx y hy => cross x hx y (hu (hp hy)))
        (by positivity) total ?_ ((greedy_budget (by positivity) hn b).trans room)
      unfold samples; positivity
    have next := amplify H (e := reserve (i + 1) * 2 ^ k) (by positivity) nu.le split
      (depth i) le_rfl U Subset.rfl (by
        rw [nu]
        apply Nat.pow_le_pow_right (by decide)
        rw [pow_succ 2 k]
        exact reserve_step i (2 ^ k))
    have shift : 2 ^ i * 2 ^ (k + 1) = 2 ^ (i + 1) * 2 ^ k := by
      rw [pow_succ, pow_succ]; ring
    have spine : 2 ^ depth i * 2 ^ (k + 1) = 2 ^ (2 * (i + 1) + 1) * 2 ^ k := by
      rw [pow_succ 2 k, show 2 * (i + 1) + 1 = depth i + 1 by unfold depth; omega,
        pow_succ 2 (depth i)]
      ring
    rw [shift] at hn hs
    rw [spine] at next
    rcases next with red | blue
    · exact ih H (i + 1) hn hs red
    · simpa only [compl_compl, or_comm] using ih Hᶜ (i + 1) hn hs blue

private lemma dyadic_bound [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ)
    (hn : Fintype.card V ≤ 2 * (2 ^ p) ^ 2) (hs : ∑ v, G.degree v ≤ 2 * (2 ^ p) ^ 2) :
    diagonalGraphRamsey G ≤ 2 ^ ((reserve 0 + 6) * 2 ^ p) := by
  classical
  let N := 2 ^ ((reserve 0 + 6) * 2 ^ p)
  have pos : 0 < N := Nat.pow_pos (by decide)
  let _ : Nonempty (Fin N) := ⟨⟨0, pos⟩⟩
  apply Nat.sInf_le
  intro H
  have ok (J : SimpleGraph (Fin N))
      (h : Book J univ (2 * 2 ^ p) (2 ^ (reserve 0 * 2 ^ p))) :
      G.IsContained J ∨ G.IsContained Jᶜ :=
    stages G J p 0 (by simpa using hn) (by simpa using hs) (by simpa using h)
  have size : 2 ^ (reserve 0 * 2 ^ p + (0 + 3) * (2 * 2 ^ p)) ≤ #(univ : Finset (Fin N)) := by
    rw [card_univ, Fintype.card_fin]
    unfold N
    exact le_of_eq (congrArg (fun t : ℕ => 2 ^ t) (by ring))
  rcases biased_pow H 0 (2 * 2 ^ p) _ (by positivity) size with red | blue
  · exact ok H (by simpa using red)
  · simpa only [compl_compl, or_comm] using ok Hᶜ blue

private lemma round_up {m : ℕ} (hm : 0 < m) :
    ∃ p : ℕ, m ≤ (2 ^ p) ^ 2 ∧ (2 : ℝ) ^ p ≤ 2 * Real.sqrt m := by
  let p := Nat.clog 4 m
  have sq : (2 ^ p) ^ 2 = 4 ^ p := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  refine ⟨p, by rw [sq]; exact Nat.le_pow_clog (by decide) m, ?_⟩
  have bound : (2 ^ p) ^ 2 ≤ 4 * m := by
    rw [sq]
    by_cases small : m = 1
    · simp [p, small]
    have hp : 0 < p := Nat.clog_pos (by decide) (by omega)
    have h : 4 ^ p.pred ≤ m := (Nat.pow_pred_clog_lt_self 4 (by omega : 1 < m)).le
    rw [← Nat.succ_pred_eq_of_pos hp, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ h
  have realBound : ((2 : ℝ) ^ p) ^ 2 ≤ 4 * (m : ℝ) := by exact_mod_cast bound
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg m), Real.sqrt_nonneg m]

/-- Erdős Problem 546: there is a constant `C` such that every finite graph `G` with no isolated
vertices and `m` edges has `R(G) ≤ 2 ^ (C √m)`. -/
@[expose] public def ramseyNumberSqrtEdgeBound : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), (∀ v, ∃ w, G.Adj v w) →
    (SimpleGraph.diagonalGraphRamsey G : ℝ) ≤ (2 : ℝ) ^ (C * Real.sqrt G.edgeSet.ncard)

/-- **Resolution of Erdős Problem 546.** There is a real constant $C$ such that each finite
simple graph $G$ with $m$ edges and no isolated vertices has diagonal Ramsey number
$R(G) \le 2^{C\sqrt{m}}$. Here $R(G)$ is the least $N$ such that every graph on $N$ vertices
contains a copy of $G$ in the graph or in its complement, and is zero if no such $N$ exists.
Copies need not be induced. The empty graph on no vertices is included.

Source: T. F. Bloom, Erdős Problems, [Problem #546](https://www.erdosproblems.com/546)
(status PROVED) (not read; unverified). Resolution credited to
[B. Sudakov, *A conjecture of Erdős on graph Ramsey numbers*
(arXiv:1002.0095, abstract)][sudakov2011conjecture] (not read; unverified). -/
public theorem ramseyNumberSqrtEdgeBound_holds : ramseyNumberSqrtEdgeBound := by
  classical
  refine ⟨2 * ((reserve 0 : ℝ) + 6), ?_⟩
  intro V _ G noIso
  have sum : ∑ v, G.degree v = 2 * G.edgeSet.ncard := by
    rw [G.sum_degrees_eq_twice_card_edges, edgeFinset, Set.ncard_eq_toFinset_card']
  have count : Fintype.card V ≤ 2 * G.edgeSet.ncard := calc
    _ = ∑ _v : V, 1 := by simp
    _ ≤ ∑ v, G.degree v := sum_le_sum fun v _ => by
      obtain ⟨w, hw⟩ := noIso v
      rw [← G.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨w, (G.mem_neighborFinset ..).mpr hw⟩
    _ = _ := sum
  by_cases empty : G.edgeSet.ncard = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
    have zero : diagonalGraphRamsey G ≤ 0 := by
      apply Nat.sInf_le
      intro H
      exact Or.inl ⟨⟨⟨isEmptyElim, fun {x} => isEmptyElim x⟩, fun {x} => isEmptyElim x⟩⟩
    rw [Nat.eq_zero_of_le_zero zero, Nat.cast_zero]
    positivity
  obtain ⟨p, hp, root⟩ := round_up (Nat.pos_of_ne_zero empty)
  have le := Nat.mul_le_mul_left 2 hp
  have bound := dyadic_bound G p (count.trans le) (sum.le.trans le)
  refine ((Nat.cast_le (α := ℝ)).mpr bound).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left root (by positivity : (0 : ℝ) ≤ reserve 0 + 6)]

end MathlibExt.GraphTheory.RamseyNumberSqrtEdgesErdosProblem546Wanted
