/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Spans
import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesman.Separation
import Mathlib.Tactic.Ring

/-!
# Tours from satisfying assignments

For a satisfied grid with at least one column there is an ordering of all the points
whose total surcharge, including the return edge, is twice the number of vertical
interfaces.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout

-- A column pivot selects one satisfied literal in each clause.
def strip (g : Grid) (k : ℕ → ℕ) (i m : ℕ) :=
  (List.range m).flatMap fun j =>
    (patch (g i j) (decide (i ≤ k j)) (decide (k j ≤ i))).map (shift i j)

def upPart (k : ℕ → ℕ) (i m : ℕ) :=
  (List.range m).flatMap fun j => if i ≤ k j then token.map (shift i j) else []

def downPart (k : ℕ → ℕ) (i m : ℕ) :=
  (List.range m).flatMap fun j => if k j < i then token.map (shift i j) else []

def bare (g : Grid) (i m : ℕ) :=
  (List.range m).flatMap fun j => (tile (g i j)).map (shift i j)

def fullGap (i m : ℕ) := (List.range m).flatMap fun j => token.map (shift i j)

def leftPort (a : ℕ → Bool) (i : ℕ) : Pt := (23, 60 * i + portY (a i))

def rightPort (a : ℕ → Bool) (i m : ℕ) : Pt := (38 * m + 17, 60 * i + portY (a i))

private theorem shift_next (i j : ℕ) : shift i j ∘ shift 1 0 = shift (i + 1) j := by
  funext p; simp [shift, Nat.mul_add, Nat.add_assoc]

private theorem strip_perm (g : Grid) (k : ℕ → ℕ) (i m : ℕ) :
    (strip g k i m).Perm (bare g i m ++ upPart k i m ++ downPart k (i + 1) m) := by
  induction m with
  | zero => exact List.Perm.refl []
  | succ m ih =>
    rw [← Multiset.coe_eq_coe] at *
    simp only [strip, bare, upPart, downPart, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, ← Multiset.coe_add] at *
    rw [ih]
    simp only [patch, List.map_append, apply_ite (List.map _), List.map_nil, decide_eq_true_eq,
      List.map_map, shift_next, Nat.lt_succ_iff]
    ac_rfl

private theorem split_gap (k : ℕ → ℕ) (i m : ℕ) :
    (downPart k i m ++ upPart k i m).Perm (fullGap i m) := by
  induction m with
  | zero => exact List.Perm.refl []
  | succ m ih =>
    rw [← Multiset.coe_eq_coe] at *
    simp only [upPart, downPart, fullGap, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, ← Multiset.coe_add] at *
    rw [← ih]
    by_cases h : k m < i
    · simp only [h, ite_true, Nat.not_le.mpr h, ite_false, Multiset.coe_nil, add_zero]; ac_rfl
    · simp only [h, ite_false, Nat.le_of_not_gt h, ite_true, Multiset.coe_nil, add_zero]; ac_rfl

private theorem strips_perm (g : Grid) (k : ℕ → ℕ) (r m : ℕ) :
    ((List.range r).flatMap fun i => strip g k i m).Perm
      (((List.range r).flatMap fun i => bare g i m) ++
       ((List.range r).flatMap fun i => fullGap i m) ++ downPart k r m) := by
  induction r with
  | zero => simp [downPart]
  | succ r ih =>
    rw [← Multiset.coe_eq_coe] at *
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← Multiset.coe_add]
    rw [ih, Multiset.coe_eq_coe.mpr (strip_perm g k r m),
      ← Multiset.coe_eq_coe.mpr (split_gap k r m)]
    simp only [← Multiset.coe_add]; ac_rfl

private theorem strip_spans {g : Grid} {a : ℕ → Bool} {k : ℕ → ℕ} {i m : ℕ}
    (hm : 0 < m) (h : ∀ j < m, k j = i → (if a i then (g i j).2 else (g i j).1) = true) :
    ∃ c, Spans (strip g k i m) (leftPort a i) (rightPort a i m) c ∧
      (strip g k i m).length = 36 * m + 3 * c := by
  induction m with
  | zero => omega
  | succ m ih =>
    let u := decide (i ≤ k m)
    let d := decide (k m ≤ i)
    have hu : u || d := by simp [u, d]; omega
    have hd : u → d → (if a i then (g i m).2 else (g i m).1) = true := by
      intro h₁ h₂
      exact h m (by omega) (Nat.le_antisymm (of_decide_eq_true h₂) (of_decide_eq_true h₁))
    have hp := (patch_spans (g i m) (a i) u d hu hd).shifted i m
    have hr : shift i m (55, portY (a i)) = rightPort a i (m + 1) := by
      simp [shift, rightPort]; omega
    rw [hr] at hp
    have hlen : ((patch (g i m) u d).map (shift i m)).length =
        36 + 3 * (2 * (u.toNat + d.toNat)) := by
      cases u <;> cases d <;> simp [patch, tile_length, token_length]
    have hs : strip g k i (m + 1) = strip g k i m ++ (patch (g i m) u d).map (shift i m) := by
      simp only [strip, List.range_succ, List.flatMap_append, List.flatMap_singleton, u, d]
    rw [hs]
    by_cases hm' : m = 0
    · subst m
      rw [show strip g k i 0 = [] from rfl, List.nil_append]
      exact ⟨_, hp, hlen⟩
    · obtain ⟨c, hc, he⟩ := ih (by omega) fun j hj => h j (by omega)
      have hx : sq (rightPort a i m) (shift i m (23, portY (a i))) ≤ 36 := by
        simp [rightPort, shift, sq, Nat.add_sub_add_left]
      refine ⟨_, hc.join hp hx, ?_⟩
      rw [List.length_append, he, hlen]; omega

private theorem spans_line (x y k : ℕ) :
    Spans ((List.range (k + 1)).map fun i => (x, y + 6 * i)) (x, y) (x, y + 6 * k) 0 := by
  induction k with
  | zero => exact ⟨[(x, y)], by simp, rfl, by simp, rfl⟩
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    have h : Spans [(x, y + 6 * (k + 1))] (x, y + 6 * (k + 1)) (x, y + 6 * (k + 1)) 0 :=
      ⟨_, List.Perm.refl _, rfl, rfl, rfl⟩
    apply ih.join h
    simp [sq, Nat.mul_add, ← Nat.add_assoc]

private theorem spans_bridge (x y i : ℕ) (h : x + 6 = y ∨ y + 6 = x) :
    Spans (bridge x y i) (x, 60 * i + 35) (x, 60 * i + 95) 0 := by
  have h₁ : Spans [(x, 60 * i + 35)] (x, 60 * i + 35) (x, 60 * i + 35) 0 :=
    ⟨_, List.Perm.refl _, rfl, rfl, rfl⟩
  have h₂ := spans_line y (60 * i + 35) 10
  have h₃ : Spans [(x, 60 * i + 95)] (x, 60 * i + 95) (x, 60 * i + 95) 0 :=
    ⟨_, List.Perm.refl _, rfl, rfl, rfl⟩
  have hx : x - y + (y - x) = 6 := by omega
  have hy : y - x + (x - y) = 6 := by omega
  exact (h₁.join h₂ (by simp [sq, hx])).join h₃ (by simp [sq, hy, Nat.add_assoc])

private theorem spans_closure (n : ℕ) : Spans (closure n) (18, 35) (18, 120 * n + 95) 0 := by
  have h₁ : Spans [(18, 35), (12, 35), (6, 35)] (18, 35) (6, 35) 0 :=
    ⟨_, List.Perm.refl _, rfl, rfl, rfl⟩
  have h₂ := spans_line 0 35 (20 * n + 10)
  have h₃ : Spans [(6, 120 * n + 95), (12, 120 * n + 95), (18, 120 * n + 95)]
      (6, 120 * n + 95) (18, 120 * n + 95) 0 := by
    refine ⟨_, List.Perm.refl _, rfl, rfl, ?_⟩
    simp [fees, fee, sq]
  rw [show 35 + 6 * (20 * n + 10) = 120 * n + 95 by omega] at h₂
  exact (h₁.join h₂ (by decide)).join h₃ (by simp [sq])

private theorem left_dist (a : ℕ → Bool) (i : ℕ) : sq (leftPort a i) (18, 60 * i + 35) ≤ 36 := by
  unfold leftPort portY; cases a i <;> simp [sq, Nat.add_sub_add_left]

private theorem right_dist (a : ℕ → Bool) (i m : ℕ) :
    sq (rightPort a i m) (38 * m + 22, 60 * i + 35) ≤ 36 := by
  unfold rightPort portY; cases a i <;> simp [sq, Nat.add_sub_add_left]

def bands (g : Grid) (k : ℕ → ℕ) (r m : ℕ) := (List.range r).flatMap fun i => strip g k i m

def turns (n m : ℕ) := ((List.range (n + 1)).flatMap fun t => rhs m (2 * t)) ++
  ((List.range n).flatMap fun t => lhs (2 * t + 1))

private theorem bands_spans {g : Grid} {a : ℕ → Bool} {k : ℕ → ℕ} {m : ℕ}
    (hm : 0 < m) (h : ∀ j < m, (if a (k j) then (g (k j) j).2 else (g (k j) j).1) = true)
    (n : ℕ) : ∃ c, Spans (bands g k (2 * n + 2) m ++ turns n m)
        (leftPort a 0) (leftPort a (2 * n + 1)) c ∧
      (bands g k (2 * n + 2) m).length = 36 * m * (2 * n + 2) + 3 * c := by
  have hs (i : ℕ) := strip_spans (i := i) (g := g) (k := k) (a := a) hm
    (fun j hj he => by rw [← he]; exact h j hj)
  induction n with
  | zero =>
    obtain ⟨c, hc, he⟩ := hs 0
    obtain ⟨d, hd, hf⟩ := hs 1
    have r := spans_bridge (38 * m + 22) (38 * m + 28) 0 (by omega)
    have hv := (hc.join r (right_dist a 0 m)).join hd.rev
      (by rw [sq_flip]; exact right_dist a 1 m)
    refine ⟨_, hv.perm ?_, ?_⟩
    · change (strip g k 0 m ++ rhs m 0 ++ strip g k 1 m).Perm
        (bands g k 2 m ++ turns 0 m)
      simp only [bands, turns, List.range_succ, List.range_zero, List.flatMap_append,
        List.flatMap_singleton, List.flatMap_nil, List.nil_append, List.append_nil,
        ← Multiset.coe_eq_coe, ← Multiset.coe_add, Nat.mul_zero]
      ac_rfl
    · change (bands g k 2 m).length = 36 * m * 2 + 3 * (c + 0 + d)
      simp [bands, List.range_succ, he, hf]; omega
  | succ n ih =>
    obtain ⟨c, hc, he⟩ := ih
    obtain ⟨d, hd, hf⟩ := hs (2 * n + 2)
    obtain ⟨e, he', hg⟩ := hs (2 * n + 3)
    have l := spans_bridge 18 12 (2 * n + 1) (by omega)
    have r := spans_bridge (38 * m + 22) (38 * m + 28) (2 * n + 2) (by omega)
    have hv := (hc.join l (left_dist a _)).join hd (by
      rw [sq_flip, show 60 * (2 * n + 1) + 95 = 60 * (2 * n + 2) + 35 by omega]
      exact left_dist a _)
    have hw := (hv.join r (right_dist a _ m)).join he'.rev (by
      rw [sq_flip, show 60 * (2 * n + 2) + 95 = 60 * (2 * n + 3) + 35 by omega]
      exact right_dist a _ m)
    rw [show 2 * (n + 1) = 2 * n + 2 by omega]
    refine ⟨_, hw.perm ?_, ?_⟩
    · change ((bands g k (2 * n + 2) m ++ turns n m) ++ lhs (2 * n + 1) ++
        strip g k (2 * n + 2) m ++ rhs m (2 * n + 2) ++ strip g k (2 * n + 3) m).Perm _
      rw [← Multiset.coe_eq_coe]
      unfold bands turns
      rw [List.range_succ (n := 2 * n + 3), List.range_succ (n := 2 * n + 2),
        List.range_succ (n := n + 1), List.range_succ (n := n)]
      simp only [List.flatMap_append, List.flatMap_singleton, ← Multiset.coe_add, Nat.mul_add,
        Nat.mul_one]
      ac_rfl
    · unfold bands at *
      rw [List.range_succ (n := 2 * n + 3), List.range_succ (n := 2 * n + 2)]
      simp only [List.flatMap_append, List.flatMap_singleton, List.length_append, he, hf, hg]
      ring

private theorem body_length (n m : ℕ) (g : Grid) :
    (cells n m g ++ gaps n m).length = 36 * m * (2 * n + 2) + 6 * ((2 * n + 3) * m) := by
  simp [cells, gaps, List.length_flatMap, tile_length, token_length]; ring

private theorem body_perm {n m : ℕ} (g : Grid) (k : ℕ → ℕ) (hk : ∀ j < m, k j < 2 * n + 2) :
    (bands g k (2 * n + 2) m).Perm (cells n m g ++ gaps n m) := by
  have he : downPart k (2 * n + 2) m = fullGap (2 * n + 2) m := by
    unfold downPart fullGap
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro j hj
    simp [hk j (List.mem_range.mp hj)]
  apply (strips_perm g k (2 * n + 2) m).trans
  rw [he]
  unfold cells gaps bare fullGap
  rw [List.range_succ (n := 2 * n + 2)]
  simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc, List.Perm.refl]

theorem board_spans {n m : ℕ} {g : Grid} (hm : 0 < m) (hs : Sat n m g) :
    ∃ p q, Spans (board n m g) p q (2 * ((2 * n + 3) * m)) ∧ sq q p ≤ 36 := by
  obtain ⟨a, ha⟩ := hs
  have hsel (j : ℕ) : ∃ i, j < m → i < 2 * n + 2 ∧
      (if a i then (g i j).2 else (g i j).1) = true := by
    by_cases hj : j < m
    · exact (ha _ hj).imp (fun i hi _ => hi)
    · exact ⟨0, fun h => (hj h).elim⟩
  choose k hk using hsel
  have hp := body_perm g k (n := n) (m := m) (fun j hj => (hk j hj).1)
  obtain ⟨c, hc, hlen⟩ := bands_spans (g := g) (k := k) (a := a) hm
    (fun j hj => (hk j hj).2) n
  rw [hp.length_eq, body_length] at hlen
  have he : c = 2 * ((2 * n + 3) * m) := by
    have hr : 36 * m * (2 * n + 2) + 6 * ((2 * n + 3) * m) =
        36 * m * (2 * n + 2) + 3 * (2 * ((2 * n + 3) * m)) := by ring
    omega
  have hclose : sq (leftPort a (2 * n + 1)) (18, 120 * n + 95) ≤ 36 := by
    rw [show 120 * n + 95 = 60 * (2 * n + 1) + 35 by omega]; exact left_dist a _
  have ht := (hc.perm (hp.append (List.Perm.refl _))).join (spans_closure n).rev hclose
  rw [Nat.add_zero, he] at ht
  refine ⟨_, _, ht.perm ?_, by rw [sq_flip]; exact left_dist a 0⟩
  unfold board frame turns
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]; ac_rfl

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesman.Layout
