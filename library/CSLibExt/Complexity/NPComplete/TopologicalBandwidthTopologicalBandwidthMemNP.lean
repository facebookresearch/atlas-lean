/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.BandwidthMemNP

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TopologicalBandwidth

open MetaMathlibExt.Complexity.NPComplete.Bandwidth (BandwidthInstance)

/-!
# Topological Bandwidth belongs to NP

The theorem `topologicalBandwidth_mem_NP` proves NP membership using a word that records
the nonisolated original vertices and labels subdivision vertices by their edge. For each
edge, every window of width `k` strictly between its endpoints must contain its label.
This condition lets us reconstruct paths of bandwidth at most `k`.

Long gaps between original vertices can be shortened while preserving the window condition.
The resulting word has polynomial encoded length even when the vertex count is binary.
A polynomial-time verifier checks the input and the word by iterating over edges and positions.
-/

/-- The edges of the subdivided graph: starting with fresh vertex `next`, the edge `(a, b)` with
subdivision count `m` becomes the path `a, next, …, next + m - 1, b` (its consecutive pairs);
the remaining edges continue with fresh vertex `next + m`. -/
def subdivideEdges : ℕ → List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | next, e :: es, m :: ms =>
      List.zip (e.1 :: List.range' next m) (List.range' next m ++ [e.2]) ++
        subdivideEdges (next + m) es ms
  | _, _, _ => []

/-- The graph obtained by subdividing the `k`-th edge with `s[k]` new degree-two vertices,
as a BANDWIDTH instance with the same bound `K`: `n + Σ s` vertices, the fresh vertices
numbered from `n` on. -/
def subdivide (i : BandwidthInstance) (s : List ℕ) : BandwidthInstance :=
  (i.1 + s.sum, subdivideEdges i.1 i.2.1 s, i.2.2)

/-- Well-formedness of an instance: a well-formed BANDWIDTH instance (a simple graph given by
an edge list on `Fin n`) with `0 < K`. -/
def WellFormed (i : BandwidthInstance) : Prop :=
  Bandwidth.WellFormed i ∧ 0 < i.2.2

/-- Some subdivision of the graph (one count per edge) has bandwidth at most `K`. -/
def TopologicalBandwidthFeasible (i : BandwidthInstance) : Prop :=
  ∃ s : List ℕ, s.length = i.2.1.length ∧ Bandwidth.BandwidthFeasible (subdivide i s)

open Classical in
/-- TOPOLOGICAL BANDWIDTH as a decision problem over bitstrings. -/
noncomputable def topologicalBandwidthDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := BandwidthInstance) x with
  | some i => decide (WellFormed i ∧ TopologicalBandwidthFeasible i)
  | none => false

section Windows

/-- Every full window of width `k` contains the symbol `a`. -/
private def Frequent (k : ℕ) (a : ℕ) (w : List ℕ) : Prop :=
  ∀ i, i + k ≤ w.length → ∃ j, i ≤ j ∧ j < i + k ∧ w[j]? = some a

private theorem frequent_infix {k a : ℕ} {u v w : List ℕ}
    (h : Frequent k a (u ++ v ++ w)) : Frequent k a v := by
  intro i hi
  obtain ⟨j, hj, hj', ha⟩ := h (u.length + i) (by simp; omega)
  have hju : u.length ≤ j := by omega
  have hjv : j < (u ++ v).length := by simp; omega
  rw [List.getElem?_append_left hjv,
    List.getElem?_append_right hju] at ha
  exact ⟨j - u.length, by omega, by omega, ha⟩

private theorem frequent_mem {k a : ℕ} {w : List ℕ} (h : Frequent k a w)
    (hk : k ≤ w.length) : a ∈ w := by
  obtain ⟨j, -, hj, he⟩ := h 0 (by simpa using hk)
  exact List.mem_of_getElem? he

/-- There are occurrences on opposite sides of the join at most `k` apart. -/
private def Join (k a : ℕ) (u v : List ℕ) : Prop :=
  ∃ i j, u[i]? = some a ∧ v[j]? = some a ∧ u.length + j ≤ i + k

private theorem frequent_append {k a : ℕ} {u v : List ℕ}
    (hu : Frequent k a u) (hv : Frequent k a v) (h : Join k a u v) :
    Frequent k a (u ++ v) := by
  intro t ht
  by_cases hl : t + k ≤ u.length
  · obtain ⟨j, hj, hj', he⟩ := hu t hl
    exact ⟨j, hj, hj', by rwa [List.getElem?_append_left (by omega)]⟩
  by_cases hr : u.length ≤ t
  · obtain ⟨j, hj, hj', he⟩ := hv (t - u.length) (by simp at ht; omega)
    refine ⟨u.length + j, by omega, by omega, ?_⟩
    rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  obtain ⟨i, j, hi, hj, hd⟩ := h
  have hi' : i < u.length := List.getElem?_eq_some_iff.mp hi |>.choose
  by_cases hti : t ≤ i
  · exact ⟨i, hti, by omega, by rwa [List.getElem?_append_left hi']⟩
  · refine ⟨u.length + j, by omega, by omega, ?_⟩
    rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem sublist_index {u v : List ℕ} (h : u.Sublist v) {j a : ℕ}
    (hj : u[j]? = some a) :
    ∃ i, v[i]? = some a ∧ j ≤ i ∧ i + u.length ≤ j + v.length := by
  induction h generalizing j with
  | slnil => simp at hj
  | cons b _ ih =>
    obtain ⟨i, hi, h₁, h₂⟩ := ih hj
    exact ⟨i + 1, by simpa using hi, by omega, by simp; omega⟩
  | cons_cons b hs ih =>
    cases j with
    | zero => exact ⟨0, by simpa using hj, by omega, by simpa using hs.length_le⟩
    | succ j =>
      obtain ⟨i, hi, h₁, h₂⟩ := ih (j := j) (by simpa using hj)
      exact ⟨i + 1, by simpa using hi, by omega, by simp; omega⟩

private theorem join_sublist {k a : ℕ} {u v : List ℕ} (h : u.Sublist v)
    (hv : v.length ≤ k) (ha : a ∈ u) : Join k a v u ∧ Join k a u v := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨i, hi, h₁, h₂⟩ := sublist_index h hj
  exact ⟨⟨i, j, hi, hj, by omega⟩, ⟨j, i, hj, hi, by omega⟩⟩

private theorem frequent_small {k a : ℕ} {w : List ℕ}
    (hk : w.length ≤ k) (ha : a ∈ w) : Frequent k a w := by
  intro i hi
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ha
  have h := List.getElem?_eq_some_iff.mp hj |>.choose
  exact ⟨j, by omega, by omega, hj⟩

/-- A succession of rounds, each obtained by swapping adjacent symbols in the previous round. -/
private inductive Rounds : ℕ → List ℕ → List ℕ → List (List ℕ) → Prop
  | stay (u) : Rounds 0 u u []
  | swap (p q : List ℕ) (a b : ℕ) :
      Rounds 1 (p ++ a :: b :: q) (p ++ b :: a :: q) [p ++ b :: a :: q]
  | append {i j u v w ls rs} : Rounds i u v ls → Rounds j v w rs →
      Rounds (i + j) u w (ls ++ rs)

private theorem Rounds.cons {i u v ls} (h : Rounds i u v ls) (a : ℕ) :
    Rounds i (a :: u) (a :: v) (ls.map (a :: ·)) := by
  induction h with
  | stay => exact .stay _
  | swap p q b c => exact .swap (a :: p) q b c
  | append _ _ hl hr => simpa only [List.map_append] using hl.append hr

private theorem move_to_front (p q : List ℕ) (a : ℕ) :
    ∃ rs, Rounds p.length (p ++ a :: q) (a :: (p ++ q)) rs := by
  induction p with
  | nil => exact ⟨[], .stay _⟩
  | cons b p ih =>
    obtain ⟨rs, hrs⟩ := ih
    exact ⟨_, (hrs.cons b).append (.swap [] (p ++ q) b a)⟩

private theorem rounds_of_perm {u v : List ℕ} (h : u.Perm v) :
    ∃ i rs, i ≤ u.length ^ 2 ∧ Rounds i u v rs := by
  induction v generalizing u with
  | nil =>
    have hu := h.eq_nil
    subst u
    exact ⟨0, [], by simp, .stay _⟩
  | cons a v ih =>
    obtain ⟨p, q, rfl⟩ := List.append_of_mem (h.mem_iff.2 (List.mem_cons_self ..))
    have hmove : (p ++ a :: q).Perm (a :: (p ++ q)) := List.perm_middle
    have htail : (p ++ q).Perm v := (hmove.symm.trans h).cons_inv
    obtain ⟨i, rs, hi, hrs⟩ := ih htail
    obtain ⟨ls, hls⟩ := move_to_front p q a
    refine ⟨p.length + i, ls ++ rs.map (a :: ·), ?_, hls.append (hrs.cons a)⟩
    simp only [List.length_append, List.length_cons] at hi ⊢
    rw [← Nat.add_assoc, add_sq]
    omega

private theorem join_swap {k : ℕ} {p q : List ℕ} {a b c : ℕ}
    (hk : (p ++ a :: b :: q).length < k) (hc : c ∈ p ++ a :: b :: q) :
    Join k c (p ++ a :: b :: q) (p ++ b :: a :: q) := by
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with h | rfl | rfl | h
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
    have hlt : j < p.length := List.getElem?_eq_some_iff.mp hj |>.choose
    exact ⟨j, j, by rwa [List.getElem?_append_left hlt],
      by rwa [List.getElem?_append_left hlt], by omega⟩
  · refine ⟨p.length, p.length + 1, ?_, ?_, by omega⟩ <;>
      rw [List.getElem?_append_right (by omega)] <;> simp
  · refine ⟨p.length + 1, p.length, ?_, ?_, by omega⟩ <;>
      rw [List.getElem?_append_right (by omega)] <;> simp
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
    refine ⟨p.length + 2 + j, p.length + 2 + j, ?_, ?_, by omega⟩ <;>
      rw [List.getElem?_append_right (by omega),
        show p.length + 2 + j - p.length = j + 2 by omega] <;> exact hj

private theorem Rounds.properties {i u v rs} (h : Rounds i u v rs) {k a : ℕ}
    (hk : u.length < k) (ha : a ∈ u) :
    v.length = u.length ∧ a ∈ v ∧ rs.flatten.length = i * u.length ∧
    ∀ tail, Frequent k a tail → Join k a v tail →
      Frequent k a (u ++ rs.flatten ++ tail) ∧ Join k a u (rs.flatten ++ tail) := by
  induction h with
  | stay =>
    refine ⟨rfl, ha, by simp, fun t ht hj => ?_⟩
    simpa using And.intro (frequent_append (frequent_small hk.le ha) ht hj) hj
  | swap p q b c =>
    have hm : a ∈ p ++ c :: b :: q := by
      simpa [or_left_comm, or_comm, or_assoc] using ha
    refine ⟨by simp, hm, by simp, fun t ht hj => ?_⟩
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    have hv : (p ++ c :: b :: q).length ≤ k := by simpa [Nat.add_comm] using hk.le
    have hvt := frequent_append (frequent_small hv hm) ht hj
    have hjoin : Join k a (p ++ b :: c :: q) ((p ++ c :: b :: q) ++ t) := by
      obtain ⟨x, y, hx, hy, hd⟩ := join_swap hk ha
      have hy' : y < (p ++ c :: b :: q).length := List.getElem?_eq_some_iff.mp hy |>.choose
      exact ⟨x, y, hx, by rwa [List.getElem?_append_left hy'], hd⟩
    simpa only [List.append_assoc] using
      And.intro (frequent_append (frequent_small hk.le ha) hvt hjoin) hjoin
  | append hl hr ihl ihr =>
    obtain ⟨hv, hm, hls, hleft⟩ := ihl hk ha
    obtain ⟨hw, hwmem, hrs, hright⟩ := ihr (hv ▸ hk) hm
    refine ⟨hw.trans hv, hwmem, by simp [hls, hrs, hv, Nat.add_mul], fun t ht hj => ?_⟩
    obtain ⟨hvt, hjoin⟩ := hright t ht hj
    have ht' : Frequent k a (_ ++ t) := frequent_infix (u := _) (w := [])
      (by simpa only [List.append_nil, List.append_assoc] using hvt)
    simpa only [List.flatten_append, List.append_assoc] using hleft _ ht' hjoin

private theorem window_subset {k : ℕ} {S : Finset ℕ} {w : List ℕ}
    (h : ∀ a ∈ S, Frequent k a w) {i : ℕ} (hi : i + k ≤ w.length) :
    S ⊆ ((w.drop i).take k).toFinset := by
  intro a ha
  obtain ⟨j, hj, hj', he⟩ := h a ha i hi
  apply List.mem_toFinset.mpr
  apply List.mem_iff_getElem?.2
  refine ⟨j - i, ?_⟩
  rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
  rwa [show i + (j - i) = j by omega]

private theorem periodic_of_full_windows {k : ℕ} {S : Finset ℕ} {w : List ℕ}
    (hk : 0 < k) (hS : S.card = k) (h : ∀ a ∈ S, Frequent k a w)
    {i : ℕ} (hi : i + k < w.length) : w[i + k]? = w[i]? := by
  let l := (w.drop i).take k
  have hl : l.length = k := by simp [l]; omega
  have hs : S = l.toFinset :=
    Finset.eq_of_subset_of_card_le (window_subset h (by omega))
      (by rw [hS, ← hl]; exact List.toFinset_card_le _)
  have hn : l.Nodup := by
    rw [List.nodup_iff_length_dedup_eq, ← List.card_toFinset, ← hs, hS, hl]
  let a := w[i]'(by omega)
  have ha : a ∈ S := by
    rw [hs, List.mem_toFinset]
    refine List.mem_iff_getElem?.2 ⟨0, ?_⟩
    simp [l, List.getElem?_take_of_lt hk, a, List.getElem?_eq_getElem (by omega : i < w.length)]
  obtain ⟨j, hj, hj', he⟩ := h a ha (i + 1) (by omega)
  have hjk : j = i + k := by
    by_contra hne
    have hlt : j - i < k := by omega
    have hget : l[j - i]? = some a := by
      simpa [l, List.getElem?_take_of_lt hlt, show i + (j - i) = j by omega] using he
    have hzero : l[0]? = some a := by
      simp [l, List.getElem?_take_of_lt hk, a, List.getElem?_eq_getElem (by omega : i < w.length)]
    obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.1 hget
    obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.1 hzero
    have := hn.getElem_inj_iff.1 (e₁.trans e₂.symm)
    omega
  rw [hjk] at he
  simpa [a, List.getElem?_eq_getElem (by omega : i < w.length)] using he

private theorem Rounds.length_flatten {i u v rs} (h : Rounds i u v rs) :
    v.length = u.length ∧ rs.flatten.length = i * u.length := by
  induction h with
  | stay => simp
  | swap p q a b => simp
  | append _ _ hl hr =>
    exact ⟨hr.1.trans hl.1, by
      simp only [List.flatten_append, List.length_append, hl.2, hr.2, hl.1, Nat.add_mul]⟩

private theorem Rounds.mem_flatten {i u v rs} (h : Rounds i u v rs) :
    (∀ a, a ∈ v ↔ a ∈ u) ∧ ∀ a ∈ rs.flatten, a ∈ u := by
  induction h with
  | stay => simp
  | swap p q a b => simp [or_left_comm]
  | append _ _ hl hr =>
    refine ⟨fun a => (hr.1 a).trans (hl.1 a), fun a ha => ?_⟩
    simp only [List.flatten_append, List.mem_append] at ha
    exact ha.elim (hl.2 a) fun ha => (hl.1 a).1 (hr.2 a ha)

private theorem frequent_prefix {k a : ℕ} {w : List ℕ} (h : Frequent k a w) (i : ℕ) :
    Frequent k a (w.take i) := by
  apply frequent_infix (u := []) (w := w.drop i)
  simpa only [List.nil_append, List.take_append_drop] using h

private theorem frequent_suffix {k a : ℕ} {w : List ℕ} (h : Frequent k a w) (i : ℕ) :
    Frequent k a (w.drop i) := by
  apply frequent_infix (u := w.take i) (w := [])
  simpa only [List.append_nil, List.take_append_drop] using h

private theorem selected_round (S : Finset ℕ) {w : List ℕ} (h : ∀ a ∈ S, a ∈ w) :
    ∃ r : List ℕ, r.Sublist w ∧ r.Nodup ∧ ∀ a, a ∈ r ↔ a ∈ S := by
  classical
  refine ⟨(w.filter (fun a => decide (a ∈ S))).dedup,
    (List.dedup_sublist _).trans (List.filter_sublist), List.nodup_dedup _, fun a => ?_⟩
  simp only [List.mem_dedup, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun ha => ⟨h a ha, ha⟩⟩

private theorem gap_shortening {k : ℕ} {S : Finset ℕ} {w : List ℕ}
    (hk : 0 < k) (hw : 3 * k + k ^ 3 < w.length)
    (h : ∀ a ∈ S, Frequent k a w) :
    ∃ w' : List ℕ, w'.length < w.length ∧ 2 * k ≤ w'.length ∧
      w'.take k = w.take k ∧ w'.drop (w'.length - k) = w.drop (w.length - k) ∧
      (∀ a ∈ w', a ∈ w) ∧ (∀ a ∈ S, Frequent k a w') := by
  have hlen : 3 * k ≤ w.length := by omega
  have hcard := (Finset.card_le_card (window_subset h (i := 0) (by omega))).trans
    (List.toFinset_card_le _)
  simp only [List.drop_zero, List.length_take, Nat.min_eq_left (show k ≤ w.length by omega)]
    at hcard
  by_cases hs : S.card = k
  · refine ⟨w.drop k, by simp; omega, by simp; omega, ?_, ?_, ?_, fun a ha =>
      frequent_suffix (h a ha) k⟩
    · apply List.ext_getElem?
      intro i
      by_cases hi : i < k
      · simp only [List.getElem?_take_of_lt hi, List.getElem?_drop]
        simpa [Nat.add_comm] using periodic_of_full_windows hk hs h (i := i) (by omega)
      · simp only [List.getElem?_take, ite_eq_right hi]
    · rw [List.length_drop, List.drop_drop]
      congr 1
      omega
    · exact fun a ha => List.mem_of_mem_drop ha
  · have hsk : S.card < k := lt_of_le_of_ne hcard hs
    let l := w.take k
    let r := w.drop (w.length - k)
    have hl : l.length = k := by simp [l]; omega
    have hr : r.length = k := by simp [r]; omega
    have hfl : ∀ a ∈ S, Frequent k a l := fun a ha => frequent_prefix (h a ha) k
    have hfr : ∀ a ∈ S, Frequent k a r := fun a ha => frequent_suffix (h a ha) _
    obtain ⟨u, hu, hun, hum⟩ := selected_round S fun a ha => frequent_mem (hfl a ha) hl.ge
    obtain ⟨v, hv, hvn, hvm⟩ := selected_round S fun a ha => frequent_mem (hfr a ha) hr.ge
    have hp : u.Perm v := (List.perm_ext_iff_of_nodup hun hvn).2 fun a =>
      (hum a).trans (hvm a).symm
    have huS : u.toFinset = S := by ext a; simp [hum]
    have hul : u.length = S.card := by rw [← List.toFinset_card_of_nodup hun, huS]
    obtain ⟨i, rs, hi, hrs⟩ := rounds_of_perm hp
    have hlenR := hrs.length_flatten
    let leading := l ++ u ++ rs.flatten
    have hpre : k ≤ leading.length := by simp [leading, hl]
    refine ⟨leading ++ r, ?_, by simp only [List.length_append, hr]; omega, ?_, ?_, ?_, ?_⟩
    · have hb : i * u.length ≤ k ^ 3 := by
        calc
          i * u.length ≤ u.length ^ 2 * u.length := Nat.mul_le_mul_right _ hi
          _ = u.length ^ 3 := by ring
          _ ≤ k ^ 3 := Nat.pow_le_pow_left (by omega) _
      simp only [leading, List.length_append, hl, hr, hlenR.2]
      omega
    · simp only [leading, List.take_append_of_le_length hpre]
      rw [List.take_append_of_le_length (by simp [hl]),
        List.take_append_of_le_length (by simp [hl]), List.take_of_length_le hl.le]
    · simp only [List.length_append, hr, Nat.add_sub_cancel, List.drop_left, r]
    · intro a ha
      simp only [leading, List.mem_append] at ha
      rcases ha with ((ha | ha) | ha) | ha
      · exact List.mem_of_mem_take ha
      · exact List.mem_of_mem_take (hu.subset ha)
      · exact List.mem_of_mem_take (hu.subset (hrs.mem_flatten.2 a ha))
      · exact List.mem_of_mem_drop ha
    · intro a ha
      have hau := (hum a).2 ha
      have hav := (hvm a).2 ha
      have hroute := (hrs.properties (by rwa [hul]) hau).2.2.2 r (hfr a ha)
        (join_sublist hv hr.le hav).2
      have hj : Join k a l (u ++ rs.flatten ++ r) := by
        obtain ⟨x, y, hx, hy, hd⟩ := (join_sublist hu hl.le hau).1
        have hy' := (List.getElem?_eq_some_iff.1 hy).1
        refine ⟨x, y, hx, ?_, hd⟩
        rw [List.append_assoc, List.getElem?_append_left hy', hy]
      simpa only [leading, List.append_assoc] using frequent_append (hfl a ha) hroute.1 hj

end Windows

section Layouts

private abbrev Edge := ℕ × ℕ

/-- The original vertices incident to at least one edge. -/
private def endpoints (es : List Edge) : List ℕ :=
  (es.flatMap fun e => [e.1, e.2]).dedup

private theorem mem_endpoints {v : ℕ} {es : List Edge} :
    v ∈ endpoints es ↔ ∃ e ∈ es, v = e.1 ∨ v = e.2 := by
  simp [endpoints]

private theorem endpoints_length (es : List Edge) : (endpoints es).length ≤ 2 * es.length := by
  refine (List.dedup_sublist _).length_le.trans ?_
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_nil]
    omega

/-- An edge symbol occurs in each full window strictly between the endpoints. -/
private def Span (k a : ℕ) (w : List ℕ) (lo hi : ℕ) : Prop :=
  ∀ t, lo < t → t + k ≤ hi → ∃ j, t ≤ j ∧ j < t + k ∧ w[j]? = some a

/-- Original vertices retain their names. Subdivision vertices on edge `j` use `n+j`,
and unused positions use `n+es.length`. -/
private def Layout (n : ℕ) (es : List Edge) (k : ℕ) (w : List ℕ) : Prop :=
  (w.filter fun a => decide (a < n)).Perm (endpoints es) ∧
  (∀ a ∈ w, a ≤ n + es.length) ∧
  ∀ p ∈ es.zipIdx, ∀ l r, w[l]? = some p.1.1 → w[r]? = some p.1.2 →
    Span k (n + p.2) w (min l r) (max l r)

open List (getElem?_append_left getElem?_append_right)

set_option maxHeartbeats 1800000 in
-- Transporting windows across both boundaries of a shorter gap needs many index inequalities.
private theorem layout_shorten {n k : ℕ} {es : List Edge} {u g v : List ℕ}
    (hk : 0 < k) (hg : 3 * k + k ^ 3 < g.length) (htags : ∀ a ∈ g, n ≤ a)
    (h : Layout n es k (u ++ (g ++ v))) :
    ∃ g' : List ℕ, g'.length < g.length ∧ Layout n es k (u ++ (g' ++ v)) := by
  classical
  let crosses : Edge → Prop := fun e =>
    (e.1 ∈ u ∧ e.2 ∈ v) ∨ (e.2 ∈ u ∧ e.1 ∈ v)
  let S := ((es.zipIdx.filter fun p => decide (crosses p.1)).map fun p => n + p.2).toFinset
  have hS : ∀ a ∈ S, Frequent k a g := by
    intro a ha
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at ha
    obtain ⟨p, ⟨hp, hc⟩, rfl⟩ := ha
    have cross : ∀ x ∈ u, ∀ y ∈ v,
        (∀ i j : ℕ, (u ++ (g ++ v))[i]? = some x → (u ++ (g ++ v))[j]? = some y →
          Span k (n + p.2) (u ++ (g ++ v)) (min i j) (max i j)) →
        Frequent k (n + p.2) g := by
      intro x hx y hy hxy t ht
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hy
      have hi' := (List.getElem?_eq_some_iff.1 hi).1
      have hleft : (u ++ (g ++ v))[i]? = some x := by rwa [getElem?_append_left hi']
      have hright : (u ++ (g ++ v))[u.length + g.length + j]? = some y := by
        rw [getElem?_append_right (by omega), getElem?_append_right (by omega)]
        simpa only [show u.length + g.length + j - u.length - g.length = j by omega]
          using hj
      have hspan := hxy i (u.length + g.length + j) hleft hright
      obtain ⟨q, hq, hqt, he⟩ := hspan (u.length + t) (by omega) (by omega)
      rw [getElem?_append_right (by omega), getElem?_append_left (by omega)] at he
      exact ⟨q - u.length, by omega, by omega, he⟩
    rcases hc with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact cross _ ha _ hb (h.2.2 p hp)
    · refine cross _ hb _ ha ?_
      intro i j hi hj
      rw [min_comm, max_comm]
      exact h.2.2 p hp j i hj hi
  obtain ⟨g', hshort, hlong, htake, hdrop, hsub, hnew⟩ := gap_shortening hk hg hS
  let d := g.length - g'.length
  let f := fun i : ℕ => if i < u.length then i else i + d
  have htranslate : ∀ q, u.length + g'.length ≤ q →
      (u ++ (g' ++ v))[q]? = (u ++ (g ++ v))[q + d]? := by
    intro q hq
    have he : g.length = g'.length + d := by unfold d; omega
    rw [getElem?_append_right (by omega), getElem?_append_right (by omega),
      getElem?_append_right (by omega), getElem?_append_right (by omega)]
    rw [show q + d - u.length - g.length = q - u.length - g'.length by omega]
  have hpre : ∀ q, q < u.length + k →
      (u ++ (g' ++ v))[q]? = (u ++ (g ++ v))[q]? := by
    intro q hq
    by_cases hu : q < u.length
    · rw [getElem?_append_left hu, getElem?_append_left hu]
    · rw [getElem?_append_right (by omega), getElem?_append_left (by omega),
        getElem?_append_right (by omega), getElem?_append_left (by omega),
        ← List.getElem?_take_of_lt (show q - u.length < k by omega),
        htake, List.getElem?_take_of_lt (by omega)]
  have hsuf : ∀ q, u.length + g'.length - k ≤ q →
      (u ++ (g' ++ v))[q]? = (u ++ (g ++ v))[q + d]? := by
    intro q hq
    by_cases hq' : u.length + g'.length ≤ q
    · exact htranslate q hq'
    · rw [getElem?_append_right (by omega), getElem?_append_left (by omega),
        getElem?_append_right (by dsimp [d]; omega), getElem?_append_left (by dsimp [d]; omega)]
      have e₁ : q - u.length = g'.length - k + (q - (u.length + g'.length - k)) := by omega
      have e₂ : q + d - u.length = g.length - k + (q - (u.length + g'.length - k)) := by
        dsimp [d]
        omega
      rw [e₁, e₂, ← List.getElem?_drop, ← List.getElem?_drop, hdrop]
  have hgfilter : (g.filter fun a => decide (a < n)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact (Nat.not_lt_of_ge (htags a ha.1)) ha.2
  have hg'filter : (g'.filter fun a => decide (a < n)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a ha
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    exact (Nat.not_lt_of_ge (htags a (hsub a ha.1))) ha.2
  refine ⟨g', hshort, ?_, ?_, ?_⟩
  · simpa only [List.filter_append, hgfilter, hg'filter, List.nil_append] using h.1
  · intro a ha
    apply h.2.1 a
    simp only [List.mem_append] at ha ⊢
    exact ha.imp_right (fun ha => ha.imp_left (hsub a))
  · intro p hp l r hl hr
    -- Only original vertices can be endpoints, so their positions avoid the replaced gap.
    have hverts : p.1.1 < n ∧ p.1.2 < n := by
      -- Endpoint occurrences are part of the input graph.
      have : p.1 ∈ es := by
        exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp)
      have h₀ := (mem_endpoints (v := p.1.1)).2 ⟨_, this, Or.inl rfl⟩
      have h₁ := (mem_endpoints (v := p.1.2)).2 ⟨_, this, Or.inr rfl⟩
      have getlt : ∀ a ∈ endpoints es, a < n := by
        intro a ha
        have := h.1.mem_iff.2 ha
        exact of_decide_eq_true (List.mem_filter.1 this).2
      exact ⟨getlt _ h₀, getlt _ h₁⟩
    have locate : ∀ q a, a < n → (u ++ (g' ++ v))[q]? = some a →
        (q < u.length ∨ u.length + g'.length ≤ q) ∧
        (u ++ (g ++ v))[f q]? = some a := by
      intro q a ha he
      by_cases hu : q < u.length
      · exact ⟨Or.inl hu, by simpa only [f, ite_eq_left hu, getElem?_append_left hu] using he⟩
      by_cases hv : u.length + g'.length ≤ q
      · exact ⟨Or.inr hv, by simpa only [f, ite_eq_right hu, ← htranslate q hv] using he⟩
      rw [getElem?_append_right (by omega), getElem?_append_left (by omega)] at he
      exact False.elim ((Nat.not_lt_of_ge (htags a (hsub a (List.mem_of_getElem? he)))) ha)
    obtain ⟨hloc, hl₀⟩ := locate l p.1.1 hverts.1 hl
    obtain ⟨hroc, hr₀⟩ := locate r p.1.2 hverts.2 hr
    have hspan := h.2.2 p hp (f l) (f r) hl₀ hr₀
    have mono : Monotone f := by
      intro a b hab
      dsimp [f]
      split_ifs <;> omega
    rw [← mono.map_min, ← mono.map_max] at hspan
    intro t ht htk
    by_cases hleft : t ≤ u.length ∧ min l r < u.length
    · have hmin := hleft.2
      obtain ⟨j, hj, hj', he⟩ := hspan t (by simpa only [f, ite_eq_left hmin] using ht)
        (by dsimp [f]; split <;> omega)
      exact ⟨j, hj, hj', (hpre j (by omega)).trans he⟩
    by_cases hright : u.length + g'.length - k ≤ t ∧ u.length + g'.length ≤ max l r
    · have hmax : ¬max l r < u.length := by omega
      obtain ⟨j, hj, hj', he⟩ := hspan (t + d) (by dsimp [f]; split <;> omega)
        (by rw [show f (max l r) = max l r + d by simp [f, hmax]]; omega)
      exact ⟨j - d, by omega, by omega, by
        rw [hsuf (j - d) (by omega), show j - d + d = j by omega, he]⟩
    have hcross : min l r < u.length ∧ u.length + g'.length ≤ max l r := by
      rcases hloc with hl | hl <;> rcases hroc with hr | hr <;> omega
    have hs : n + p.2 ∈ S := by
      simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      refine ⟨p, ⟨hp, ?_⟩, rfl⟩
      rcases hloc with hL | hL <;> rcases hroc with hR | hR
      · omega
      · rw [getElem?_append_left hL] at hl
        rw [getElem?_append_right (by omega), getElem?_append_right (by omega)] at hr
        exact Or.inl ⟨List.mem_of_getElem? hl, List.mem_of_getElem? hr⟩
      · rw [getElem?_append_left hR] at hr
        rw [getElem?_append_right (by omega), getElem?_append_right (by omega)] at hl
        exact Or.inr ⟨List.mem_of_getElem? hr, List.mem_of_getElem? hl⟩
      · omega
    have hT : u.length ≤ t := by omega
    obtain ⟨j, hj, hj', he⟩ := hnew _ hs (t - u.length) (by omega)
    refine ⟨u.length + j, by omega, by omega, ?_⟩
    rwa [getElem?_append_right (by omega), Nat.add_sub_cancel_left, getElem?_append_left (by omega)]

private theorem length_of_short_gaps (n B : ℕ) (w : List ℕ)
    (h : ∀ u g v, w = u ++ (g ++ v) → (∀ a ∈ g, n ≤ a) → g.length ≤ B) :
    w.length ≤ (w.filter fun a => decide (a < n)).length +
      ((w.filter fun a => decide (a < n)).length + 1) * B := by
  induction hwlen : w.length using Nat.strong_induction_on generalizing w with
  | _ m ih =>
    let g := w.takeWhile (fun a => decide (n ≤ a))
    let v := w.dropWhile (fun a => decide (n ≤ a))
    have eq : g ++ v = w := List.takeWhile_append_dropWhile
    have hg : ∀ a ∈ g, n ≤ a := by
      intro a ha
      have htake := List.mem_takeWhile_imp ha
      exact of_decide_eq_true htake
    have hgl := h [] g v (by simpa using eq.symm) hg
    have hgf : (g.filter fun a => decide (a < n)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact Nat.not_lt_of_ge (hg a ha.1) ha.2
    rw [← hwlen]
    cases hv : v with
    | nil =>
      have hw : w = g := by simpa [hv] using eq.symm
      simpa [hw, hgf] using hgl
    | cons a rest =>
      have hn := List.head?_dropWhile_not (fun a => decide (n ≤ a)) w
      rw [hv] at eq
      unfold v at hv
      rw [hv] at hn
      have ha : a < n := by simpa using hn
      have hrest : rest.length < w.length := by
        have := congrArg List.length eq
        simp only [List.length_append, List.length_cons] at this
        omega
      have hr := ih rest.length (by omega) rest (fun u g' v' he htag =>
        h (g ++ a :: u) g' v' (by simp [← eq, he, List.append_assoc]) htag) rfl
      rw [← eq]
      simp only [List.filter_append, hgf, List.nil_append, List.filter_cons,
        decide_eq_true ha, ite_true, List.length_append, List.length_cons]
      rw [Nat.add_mul, one_mul]
      omega

private def wordBound (m : ℕ) : ℕ := 2 * m + (2 * m + 1) * (3 * (2 * m) + (2 * m) ^ 3)

private theorem exists_short_layout {n k : ℕ} {es : List Edge}
    (hk : 0 < k) (hex : ∃ w, Layout n es k w) :
    ∃ w, Layout n es k w ∧ w.length ≤ wordBound es.length := by
  classical
  have he : ∀ a ∈ endpoints es, a < n := by
    obtain ⟨w, hw⟩ := hex
    exact fun a ha => of_decide_eq_true (List.mem_filter.1 (hw.1.mem_iff.2 ha)).2
  have hends := endpoints_length es
  by_cases hlarge : 2 * es.length ≤ k
  · refine ⟨endpoints es, ⟨?_, fun a ha => by have := he a ha; omega, ?_⟩, ?_⟩
    · rw [List.filter_eq_self.2 fun a ha => decide_eq_true (he a ha)]
    · intro p hp l r hl hr t ht htk
      have h₁ := (List.getElem?_eq_some_iff.1 hl).1
      have h₂ := (List.getElem?_eq_some_iff.1 hr).1
      omega
    · exact hends.trans (Nat.le_add_right ..)
  · let P := fun d => ∃ w : List ℕ, w.length = d ∧ Layout n es k w
    have hP : ∃ d, P d := by
      obtain ⟨w, hw⟩ := hex
      exact ⟨w.length, w, rfl, hw⟩
    obtain ⟨w, hwlen, hw⟩ := Nat.find_spec hP
    have hlen := length_of_short_gaps n (3 * k + k ^ 3) w (fun u g v hsplit htag => by
      by_contra hlong
      obtain ⟨g', hg', hw'⟩ := layout_shorten hk (lt_of_not_ge hlong) htag (hsplit ▸ hw)
      have hm := Nat.find_min' hP (show P (u ++ (g' ++ v)).length from ⟨_, rfl, hw'⟩)
      rw [← hwlen, hsplit] at hm
      simp only [List.length_append] at hm
      omega)
    rw [hw.1.length_eq] at hlen
    have hk' : k ≤ 2 * es.length := by omega
    have hb : 3 * k + k ^ 3 ≤ 3 * (2 * es.length) + (2 * es.length) ^ 3 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hk') (Nat.pow_le_pow_left hk' _)
    exact ⟨w, hw, hlen.trans (Nat.add_le_add hends
      (Nat.mul_le_mul (Nat.succ_le_succ hends) hb))⟩

end Layouts

section Subdivisions

private def Close (k x y : ℕ) : Prop := Nat.dist x y ≤ k

private theorem chain_iff_zip {R : ℕ → ℕ → Prop} (p : ℕ → ℕ)
    (a b : ℕ) (us : List ℕ) :
    ((a :: us ++ [b]).map p).IsChain R ↔
      ∀ e ∈ List.zip (a :: us) (us ++ [b]), R (p e.1) (p e.2) := by
  induction us generalizing a with
  | nil => simp [List.isChain_cons_cons]
  | cons u us ih =>
    simp only [List.cons_append, List.map_cons, List.isChain_cons_cons, List.zip_cons_cons,
      List.mem_cons, forall_eq_or_imp]
    rw [← ih u, List.cons_append, List.map_cons]

private theorem window_of_chain {k t a b : ℕ} {us : List ℕ}
    (ht : a < t) (hb : t + k ≤ b) (h : (a :: us ++ [b]).IsChain (Close k)) :
    ∃ j ∈ us, t ≤ j ∧ j < t + k := by
  induction us generalizing a with
  | nil =>
    have h' := (List.isChain_cons_cons.1 h).1
    simp only [Close, Nat.dist] at h'
    omega
  | cons q us ih =>
    obtain ⟨haq, hq⟩ := List.isChain_cons_cons.1 h
    by_cases htq : q < t
    · obtain ⟨j, hj, h₁, h₂⟩ := ih htq hq
      exact ⟨j, by simp [hj], h₁, h₂⟩
    · simp only [Close, Nat.dist] at haq
      exact ⟨q, by simp, by omega, by omega⟩

private theorem chain_reverse {k a b : ℕ} {us : List ℕ}
    (h : (a :: us ++ [b]).IsChain (Close k)) :
    (b :: us.reverse ++ [a]).IsChain (Close k) := by
  have h' : (a :: us ++ [b]).reverse.IsChain (Close k) := by
    rw [List.isChain_reverse]
    exact h.imp fun _ _ hxy => by simpa only [Close, Nat.dist_comm] using hxy
  simpa [List.reverse_append] using h'

private theorem of_chain_span {k tag l r : ℕ} {w us : List ℕ}
    (h : (l :: us ++ [r]).IsChain (Close k)) (htags : ∀ x ∈ us, w[x]? = some tag) :
    Span k tag w (min l r) (max l r) := by
  intro t ht htk
  by_cases hlr : l ≤ r
  · obtain ⟨j, hj, h₁, h₂⟩ := window_of_chain (t := t) (by omega) (by omega) h
    exact ⟨j, h₁, h₂, htags j hj⟩
  · obtain ⟨j, hj, h₁, h₂⟩ := window_of_chain (t := t) (by omega) (by omega) (chain_reverse h)
    exact ⟨j, h₁, h₂, htags j (List.mem_reverse.1 hj)⟩

private theorem increasing_chain_of_span {k tag : ℕ} {w : List ℕ} (lo hi : ℕ)
    (hle : lo ≤ hi) (h : Span k tag w lo hi) :
    ∃ us : List ℕ, us.Nodup ∧ (∀ j ∈ us, lo < j ∧ j < hi ∧ w[j]? = some tag) ∧
      (lo :: us ++ [hi]).IsChain (Close k) := by
  by_cases hclose : hi ≤ lo + k
  · refine ⟨[], List.nodup_nil, by simp, ?_⟩
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true, Close, Nat.dist]
    omega
  · obtain ⟨j, hmin, hmax, hj⟩ := h (lo + 1) (by omega) (by omega)
    obtain ⟨us, hus, hpts, hchain⟩ :=
      increasing_chain_of_span j hi (by omega) (fun t ht => h t (by omega))
    refine ⟨j :: us, List.nodup_cons.2 ⟨fun hm => ?_, hus⟩, ?_, ?_⟩
    · exact (Nat.lt_irrefl j) (hpts j hm).1
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨by omega, by omega, hj⟩
      · obtain ⟨h₁, h₂, h₃⟩ := hpts p hp
        exact ⟨by omega, h₂, h₃⟩
    · refine List.isChain_cons_cons.2 ⟨?_, hchain⟩
      simp only [Close, Nat.dist]
      omega
termination_by hi - lo
decreasing_by omega

private theorem chain_of_span {k tag l r : ℕ} {w : List ℕ}
    (h : Span k tag w (min l r) (max l r)) :
    ∃ us : List ℕ, us.Nodup ∧ (∀ j ∈ us, w[j]? = some tag) ∧
      (l :: us ++ [r]).IsChain (Close k) := by
  by_cases hlr : l ≤ r
  · obtain ⟨us, hn, hpts, hc⟩ := increasing_chain_of_span l r hlr
      (by simpa only [min_eq_left hlr, max_eq_right hlr] using h)
    exact ⟨us, hn, fun j hj => (hpts j hj).2.2, hc⟩
  · have hrl : r ≤ l := by omega
    obtain ⟨us, hn, hpts, hc⟩ := increasing_chain_of_span r l hrl
      (by simpa only [min_eq_right hrl, max_eq_left hrl] using h)
    exact ⟨us.reverse, by simpa using hn, fun j hj => (hpts j (List.mem_reverse.1 hj)).2.2,
      chain_reverse hc⟩

/-- All positions of a list, viewed as a function on the corresponding interval. -/
private theorem range_map_get (l : List ℕ) (p : ℕ → ℕ) (next : ℕ)
    (h : ∀ i (hi : i < l.length), p (next + i) = l[i]) :
    (List.range' next l.length).map p = l := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simpa only [List.getElem_map, List.getElem_range'_1] using h i hj

/-- Assign distinct coordinates to the fresh vertices of each successive edge path. -/
private theorem realize_paths {n k : ℕ} {w : List ℕ} (es : List Edge)
    (j next : ℕ) (p : ℕ → ℕ) (hn : n ≤ next)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (hpos : Set.InjOn p (Set.Iio next))
    (hfree : ∀ x < next, ∀ t ≥ j, w[p x]? ≠ some (n + t))
    (hspan : ∀ e ∈ es.zipIdx j,
      Span k (n + e.2) w (min (p e.1.1) (p e.1.2)) (max (p e.1.1) (p e.1.2))) :
    ∃ (s : List ℕ) (q : ℕ → ℕ), s.length = es.length ∧ (∀ x < next, q x = p x) ∧
      Set.InjOn q (Set.Iio (next + s.sum)) ∧
      ∀ e ∈ subdivideEdges next es s,
        e.1 < next + s.sum ∧ e.2 < next + s.sum ∧ Close k (q e.1) (q e.2) := by
  induction es generalizing j next p with
  | nil => exact ⟨[], p, rfl, fun _ _ => rfl, by simpa using hpos, by simp [subdivideEdges]⟩
  | cons e es ih =>
    have hhead : (e, j) ∈ (e :: es).zipIdx j := by simp [List.zipIdx_cons]
    obtain ⟨us, hun, hu, hc⟩ := chain_of_span (hspan (e, j) hhead)
    let p' := fun x => if x < next then p x else us[x - next]?.getD 0
    have hnew : ∀ i (hi : i < us.length), p' (next + i) = us[i] := by
      intro i hi
      simp [p', Nat.not_lt_of_ge (Nat.le_add_right next i), List.getElem?_eq_getElem hi]
    have hnew' : ∀ x, next ≤ x → x < next + us.length →
        w[p' x]? = some (n + j) := by
      intro x hx hlt
      rw [← Nat.add_sub_of_le hx, hnew _ (by omega)]
      exact hu _ (List.getElem_mem _)
    have hpos' : Set.InjOn p' (Set.Iio (next + us.length)) := by
      intro x hx y hy he
      change x < next + us.length at hx
      change y < next + us.length at hy
      by_cases h₁ : x < next <;> by_cases h₂ : y < next
      · exact hpos h₁ h₂ (by simpa only [p', ite_eq_left h₁, ite_eq_left h₂] using he)
      · have hlabel := hnew' y (by omega) hy
        rw [← he] at hlabel
        exact False.elim (hfree x h₁ j le_rfl (by simpa only [p', ite_eq_left h₁] using hlabel))
      · have hlabel := hnew' x (by omega) hx
        rw [he] at hlabel
        exact False.elim (hfree y h₂ j le_rfl (by simpa only [p', ite_eq_left h₂] using hlabel))
      · have ha : p' x = us[x - next]'(by omega) := by
          rw [← hnew _ (by omega), Nat.add_sub_of_le (by omega)]
        have hb' : p' y = us[y - next]'(by omega) := by
          rw [← hnew _ (by omega), Nat.add_sub_of_le (by omega)]
        have := hun.getElem_inj_iff.1 (ha.symm.trans (he.trans hb'))
        omega
    have hfree' : ∀ x < next + us.length, ∀ t ≥ j + 1, w[p' x]? ≠ some (n + t) := by
      intro x hx t ht he
      by_cases h : x < next
      · apply hfree x h t (by omega)
        simpa only [p', ite_eq_left h] using he
      · have := Option.some.inj ((hnew' x (by omega) hx).symm.trans he)
        omega
    have htail : ∀ q ∈ es.zipIdx (j + 1), Span k (n + q.2) w
        (min (p' q.1.1) (p' q.1.2)) (max (p' q.1.1) (p' q.1.2)) := by
      intro q hq
      have he : q.1 ∈ es := by
        simpa only [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) hq
      obtain ⟨h₁, h₂⟩ := hb q.1 (by simp [he])
      simpa only [p', ite_eq_left (show q.1.1 < next by omega),
        ite_eq_left (show q.1.2 < next by omega)] using hspan q (by simp [List.zipIdx_cons, hq])
    obtain ⟨s, q, hs, hqp, hq, hdist⟩ := ih (j + 1) (next + us.length) p' (by omega)
      (fun z hz => hb z (by simp [hz])) hpos' hfree' htail
    have eq : next + (us.length :: s).sum = next + us.length + s.sum := by
      simp only [List.sum_cons]
      omega
    refine ⟨us.length :: s, q, by simp [hs], fun x hx => ?_, by rw [eq]; exact hq, ?_⟩
    · simpa only [p', ite_eq_left hx] using hqp x (by omega)
    · intro z hz
      rw [eq]
      simp only [subdivideEdges, List.mem_append] at hz
      rcases hz with hz | hz
      · have hz' : z.1 < next + us.length ∧ z.2 < next + us.length := by
          obtain ⟨hz₁, hz₂⟩ := List.of_mem_zip hz
          obtain ⟨h₁, h₂⟩ := hb e (by simp)
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
            List.mem_range'_1] at hz₁ hz₂
          omega
        have hm := range_map_get us p' next hnew
        obtain ⟨h₁, h₂⟩ := hb e (by simp)
        have hc' : ((e.1 :: List.range' next us.length ++ [e.2]).map p').IsChain (Close k) := by
          simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, hm]
          simpa only [List.cons_append, p', ite_eq_left (show e.1 < next by omega),
            ite_eq_left (show e.2 < next by omega)] using hc
        have hd := (chain_iff_zip p' e.1 e.2 _).1 hc' z hz
        exact ⟨by omega, by omega, by simpa only [hqp z.1 hz'.1, hqp z.2 hz'.2] using hd⟩
      · exact hdist z hz

private theorem index_gap {p : ℕ → ℕ} {xs : List ℕ}
    (h : xs.Pairwise (fun x y => p x < p y)) :
    ∀ j (hj : j < xs.length) i (hij : i ≤ j),
      p (xs[i]'(by omega)) + j ≤ p xs[j] + i := by
  intro j
  induction j with
  | zero =>
    intro hj i hi
    obtain rfl : i = 0 := by omega
    rfl
  | succ j ih =>
    intro hj i hi
    by_cases he : i ≤ j
    · have hj' : j < xs.length := by omega
      have h₁ := ih hj' i he
      have h₂ := List.pairwise_iff_getElem.1 h j (j + 1) hj' hj (by omega)
      omega
    · obtain rfl : i = j + 1 := by omega
      rfl

private theorem feasible_of_coordinates {n k : ℕ} {es : List Edge} {p : ℕ → ℕ}
    (hi : Set.InjOn p (Set.Iio n))
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ Close k (p e.1) (p e.2)) :
    Bandwidth.BandwidthFeasible (n, es, k) := by
  let cmp := fun a b => decide (p a ≤ p b)
  let l := (List.range n).mergeSort cmp
  have hp : l.Perm (List.range n) := List.mergeSort_perm _ _
  have hm : ∀ v, v ∈ l ↔ v < n := fun v => hp.mem_iff.trans List.mem_range
  have hnd : l.Nodup := hp.nodup_iff.2 List.nodup_range
  have hq : l.Pairwise (fun x y => p x ≤ p y) := by
    exact (List.pairwise_mergeSort (le := cmp)
      (fun a b c hab hbc => decide_eq_true (le_trans (of_decide_eq_true hab)
        (of_decide_eq_true hbc))) (fun a b => by simp [cmp, le_total]) _).imp
      fun h => of_decide_eq_true h
  have hs : l.Pairwise (fun x y => p x < p y) := by
    rw [List.pairwise_iff_getElem] at hq ⊢
    intro i j hi' hj' hij
    refine lt_of_le_of_ne (hq i j hi' hj' hij) fun he => ?_
    have he' := hi ((hm _).1 (List.getElem_mem hi')) ((hm _).1 (List.getElem_mem hj')) he
    exact (Nat.ne_of_lt hij) (hnd.getElem_inj_iff.1 he')
  refine ⟨l, hp, fun e he => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h e he
  have hun := List.idxOf_lt_length_iff.2 ((hm _).2 h₁)
  have hvn := List.idxOf_lt_length_iff.2 ((hm _).2 h₂)
  have hd : ∀ x y (hx : x ∈ l) (hy : y ∈ l), l.idxOf x ≤ l.idxOf y →
      l.idxOf y - l.idxOf x ≤ p y - p x := by
    intro x y hx hy hxy
    have hh := index_gap hs _ (List.idxOf_lt_length_iff.2 hy) _ hxy
    rw [List.getElem_idxOf, List.getElem_idxOf] at hh
    omega
  have h₄ := hd e.1 e.2 ((hm _).2 h₁) ((hm _).2 h₂)
  have h₅ := hd e.2 e.1 ((hm _).2 h₂) ((hm _).2 h₁)
  change Nat.dist (l.idxOf e.1) (l.idxOf e.2) ≤ k
  simp only [Close, Nat.dist] at h₃ ⊢
  omega

private theorem layout_sound {n k : ℕ} {es : List Edge} {w : List ℕ}
    (hw : Bandwidth.WellFormed (n, es, k)) (hl : Layout n es k w) :
    TopologicalBandwidthFeasible (n, es, k) := by
  classical
  have hm : ∀ v ∈ endpoints es, v ∈ w := fun v hv =>
    List.mem_of_mem_filter (hl.1.mem_iff.2 hv)
  let p := fun v => if v ∈ endpoints es then w.idxOf v else w.length + v
  have hit : ∀ v ∈ endpoints es, w[p v]? = some v := by
    intro v hv
    simpa only [p, ite_eq_left hv] using List.getElem?_idxOf (hm v hv)
  have hinj : Set.InjOn p (Set.Iio n) := by
    intro a ha b hb hab
    by_cases ha' : a ∈ endpoints es <;> by_cases hb' : b ∈ endpoints es
    · exact Option.some.inj ((hit a ha').symm.trans (by rw [hab]; exact hit b hb'))
    · have := List.idxOf_lt_length_iff.2 (hm a ha')
      simp only [p, ite_eq_left ha', ite_eq_right hb'] at hab
      omega
    · have := List.idxOf_lt_length_iff.2 (hm b hb')
      simp only [p, ite_eq_left hb', ite_eq_right ha'] at hab
      omega
    · simp only [p, ite_eq_right ha', ite_eq_right hb'] at hab
      omega
  have hfree : ∀ x < n, ∀ t ≥ 0, w[p x]? ≠ some (n + t) := by
    intro x hx t _ he
    by_cases h : x ∈ endpoints es
    · have := Option.some.inj ((hit x h).symm.trans he)
      omega
    · have hlt := (List.getElem?_eq_some_iff.1 he).1
      simp [p, h] at hlt
  have hspan : ∀ e ∈ es.zipIdx, Span k (n + e.2) w
      (min (p e.1.1) (p e.1.2)) (max (p e.1.1) (p e.1.2)) := by
    intro e he
    have he' : e.1 ∈ es := by
      simpa only [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) he
    exact hl.2.2 e he _ _ (hit _ (mem_endpoints.2 ⟨_, he', Or.inl rfl⟩))
      (hit _ (mem_endpoints.2 ⟨_, he', Or.inr rfl⟩))
  obtain ⟨s, q, hs, _, hq, hd⟩ := realize_paths es 0 n p le_rfl
    (fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1⟩) hinj hfree hspan
  exact ⟨s, hs, feasible_of_coordinates hq hd⟩

/-- Mark the original layout by assigning a separate symbol to each subdivided edge. -/
private theorem mark_paths {n k : ℕ} (es : List Edge) (s : List ℕ)
    (j next : ℕ) (p f : ℕ → ℕ) (hs : s.length = es.length)
    (hf : ∀ x, f x ≤ n + j + es.length)
    (hclose : ∀ e ∈ subdivideEdges next es s, Close k (p e.1) (p e.2)) :
    ∃ F : ℕ → ℕ, (∀ v < next, F v = f v) ∧ (∀ v, F v ≤ n + j + es.length) ∧
      (∀ v, F v < n → F v = f v) ∧
      ∀ e ∈ es.zipIdx j, ∃ us : List ℕ,
        (∀ u ∈ us, u < next + s.sum ∧ F u = n + e.2) ∧
        (p e.1.1 :: us.map p ++ [p e.1.2]).IsChain (Close k) := by
  induction es generalizing s j next f with
  | nil => exact ⟨f, fun _ _ => rfl, hf, fun _ _ => rfl, by simp⟩
  | cons e es ih =>
    cases s with
    | nil => simp at hs
    | cons m ms =>
      let g := fun x => if next ≤ x ∧ x < next + m then n + j else f x
      have hg : ∀ x, g x ≤ n + (j + 1) + es.length := by
        intro x
        have hx := hf x
        simp only [List.length_cons] at hx
        dsimp [g]
        split <;> omega
      obtain ⟨F, hF, hFb, hFs, htail⟩ := ih ms (j + 1) (next + m) g (by simpa using hs)
        hg (fun e he => hclose e (by simp [subdivideEdges, he]))
      refine ⟨F, fun v hv => ?_, ?_, fun v hv => ?_, ?_⟩
      · rw [hF v (by omega)]
        exact ite_eq_right (by omega)
      · intro v
        have hb := hFb v
        simp only [List.length_cons]
        omega
      · have hv' := hFs v hv
        rw [hv'] at hv ⊢
        dsimp [g] at hv ⊢
        split_ifs at hv ⊢ <;> omega
      · intro a ha
        simp only [List.zipIdx_cons, List.mem_cons] at ha
        rcases ha with rfl | ha
        · refine ⟨List.range' next m, fun u hu => ?_, ?_⟩
          · rw [List.mem_range'_1] at hu
            exact ⟨by simp; omega, by rw [hF u (by omega)]; exact ite_eq_left (by omega)⟩
          · have hz := (chain_iff_zip (R := Close k) p e.1 e.2 (List.range' next m)).2
              (fun z hz => hclose z (by simp [subdivideEdges, hz]))
            simpa using hz
        · obtain ⟨us, hu, hc⟩ := htail a ha
          exact ⟨us, fun u hu' => ⟨by have := (hu u hu').1; simp; omega, (hu u hu').2⟩, hc⟩

private theorem layout_complete {n k : ℕ} {es : List Edge}
    (hw : Bandwidth.WellFormed (n, es, k)) (hf : TopologicalBandwidthFeasible (n, es, k)) :
    ∃ w, Layout n es k w := by
  classical
  obtain ⟨s, hs, perm, hp, hc⟩ := hf
  change perm.Perm (List.range (n + s.sum)) at hp
  have hnd := hp.nodup_iff.2 List.nodup_range
  have hm : ∀ v, v ∈ perm ↔ v < n + s.sum := fun v => hp.mem_iff.trans List.mem_range
  have he : ∀ v ∈ endpoints es, v < n := by
    intro v hv
    obtain ⟨e, he, rfl | rfl⟩ := mem_endpoints.1 hv
    · exact (hw.2 _ he).1
    · exact (hw.2 _ he).2.1
  let f := fun v => if v ∈ endpoints es then v else n + es.length
  obtain ⟨F, hF, hFb, hFs, hpath⟩ := mark_paths (n := n) es s 0 n perm.idxOf f hs
    (fun v => by
      dsimp [f]
      split
      next h => have := he v h; omega
      next => omega) hc
  let w := perm.map F
  have htag : ∀ v, F v < n ↔ v ∈ endpoints es := by
    intro v
    constructor
    · intro h
      rw [hFs v h] at h
      exact by_contra fun hn => by simp [f, hn] at h
    · intro h
      rw [hF v (he v h)]
      simpa [f, h] using he v h
  have hid : ∀ v, F v < n → F v = v := by
    intro v h
    simpa only [f, ite_eq_left ((htag v).1 h)] using hFs v h
  have hfilter : ∀ l : List ℕ,
      ((l.map F).filter fun a => decide (a < n)) = l.filter fun a => decide (a ∈ endpoints es) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases ha : a ∈ endpoints es
      · simp [ih, ha, he a ha, hid a ((htag a).2 ha)]
      · simp [ih, ha, show ¬ F a < n from fun h => ha ((htag a).1 h)]
  have eqpos : ∀ l v, v < n → w[l]? = some v → l = perm.idxOf v := by
    intro l v hv h
    obtain ⟨hl, hv'⟩ := List.getElem?_eq_some_iff.1 h
    have hlt : l < perm.length := by simpa [w] using hl
    have hval : F perm[l] = v := by simpa only [w, List.getElem_map] using hv'
    have hval' := hid perm[l] (hval ▸ hv)
    rw [← hval, hval', hnd.idxOf_getElem l hlt]
  refine ⟨w, ⟨?_, ?_, ?_⟩⟩
  · unfold w
    rw [hfilter]
    apply (List.perm_ext_iff_of_nodup (hnd.filter _) (List.nodup_dedup _)).2
    intro v
    simp only [List.mem_filter, decide_eq_true_eq, hm]
    exact ⟨And.right, fun hv => ⟨by have := he v hv; omega, hv⟩⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
    simpa using hFb v
  · intro e hE l r hl hr
    have he' : e.1 ∈ es := by
      simpa only [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) hE
    rw [eqpos l e.1.1 (hw.2 _ he').1 hl, eqpos r e.1.2 (hw.2 _ he').2.1 hr]
    obtain ⟨us, hus, hchain⟩ := hpath e hE
    refine of_chain_span hchain fun j hj => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hj
    obtain ⟨hv', hcolor⟩ := hus v hv
    rw [show w = perm.map F from rfl, List.getElem?_map,
      List.getElem?_idxOf ((hm v).2 hv'), Option.map_some, hcolor]

end Subdivisions

section Verifier

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (size_decodeNat_le)

private abbrev Input := BandwidthInstance × List ℕ

/-- The layout conditions with all quantifiers bounded by explicit lists. -/
private def CheckSpec (q : Input) : Prop :=
  let n := q.1.1
  let es := q.1.2.1
  let k := q.1.2.2
  let w := q.2
  0 < k ∧
  (∀ e ∈ es.zipIdx, e.1.1 < n ∧ e.1.2 < n ∧ e.1.1 ≠ e.1.2 ∧
    (∀ f ∈ es.zipIdx, (e.2 ≠ f.2 → (e.1.1 ≠ f.1.1 ∨ e.1.2 ≠ f.1.2)) ∧
      (e.1.1 ≠ f.1.2 ∨ e.1.2 ≠ f.1.1)) ∧
    (∃ a ∈ w, a = e.1.1) ∧ (∃ b ∈ w, b = e.1.2) ∧
    ∀ a ∈ w.zipIdx, ∀ b ∈ w.zipIdx, (a.1 = e.1.1 ∧ b.1 = e.1.2) →
      ∀ t ∈ w.zipIdx, ((a.2 < t.2 ∧ t.2 + k ≤ b.2) ∨ (b.2 < t.2 ∧ t.2 + k ≤ a.2)) →
        ∃ c ∈ w.zipIdx, t.2 ≤ c.2 ∧ c.2 < t.2 + k ∧ c.1 = n + e.2) ∧
  ∀ a ∈ w.zipIdx, a.1 ≤ n + es.length ∧ (a.1 < n →
    (∃ e ∈ es, a.1 = e.1 ∨ a.1 = e.2) ∧
    ∀ b ∈ w.zipIdx, a.1 = b.1 → a.2 = b.2)

open List renaming mk_mem_zipIdx_iff_getElem? → mem_zip_position

private theorem original_unique {l : List ℕ} {n : ℕ} :
    (l.filter fun a => decide (a < n)).Nodup ↔
      ∀ a ∈ l.zipIdx, ∀ b ∈ l.zipIdx, a.1 < n → a.1 = b.1 → a.2 = b.2 := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_filter, List.pairwise_iff_getElem]
  constructor
  · intro h a ha b hb hlt he
    obtain ⟨a, i⟩ := a
    obtain ⟨b, j⟩ := b
    obtain ⟨hi, h₁⟩ := List.getElem?_eq_some_iff.1 (mem_zip_position.1 ha)
    obtain ⟨hj, h₂⟩ := List.getElem?_eq_some_iff.1 (mem_zip_position.1 hb)
    change a = b at he
    rw [← he] at h₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact h i j hi hj hij (by simpa [h₁] using hlt) (by simpa [h₂] using hlt)
        (h₁.trans h₂.symm)
    · exact h j i hj hi hji (by simpa [h₂] using hlt) (by simpa [h₁] using hlt)
        (h₂.trans h₁.symm)
  · intro h i j hi hj hij h₁ _ he
    exact (Nat.ne_of_lt hij) (h (l[i], i) (mem_zip_position.2 (List.getElem?_eq_getElem hi))
      (l[j], j) (mem_zip_position.2 (List.getElem?_eq_getElem hj)) (of_decide_eq_true h₁) he)

private theorem check_spec_iff (n k : ℕ) (es : List Edge) (w : List ℕ) :
    CheckSpec ((n, es, k), w) ↔ WellFormed (n, es, k) ∧ Layout n es k w := by
  simp only [CheckSpec, WellFormed]
  have zip_mem : ∀ {α : Type} {l : List α} (p : α × ℕ), p ∈ l.zipIdx → p.1 ∈ l := by
    intro α l p hp
    simpa only [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) hp
  have mem_zip : ∀ {α : Type} {l : List α} (a : α), a ∈ l → ∃ i, (a, i) ∈ l.zipIdx :=
    fun a ha => by simpa only [mem_zip_position] using (List.mem_iff_getElem?.1 ha)
  constructor
  · rintro ⟨hk, hE, hW⟩
    have hnodup : es.Nodup := by
      rw [List.nodup_iff_injective_getElem]
      intro i j he
      apply Fin.ext
      by_contra hn
      have h := (hE (es[i], i) (mem_zip_position.2 (List.getElem?_eq_getElem i.isLt))).2.2.2.1
        (es[j], j) (mem_zip_position.2 (List.getElem?_eq_getElem j.isLt))
      simpa [he] using h.1 hn
    have hwell : Bandwidth.WellFormed (n, es, k) := by
      refine ⟨hnodup, fun e he => ?_⟩
      obtain ⟨i, hi⟩ := mem_zip e he
      obtain ⟨h₁, h₂, h₃, hp, _⟩ := hE (e, i) hi
      refine ⟨h₁, h₂, h₃, fun hr => ?_⟩
      obtain ⟨j, hj⟩ := mem_zip (e.2, e.1) hr
      simpa using (hp _ hj).2
    refine ⟨⟨hwell, hk⟩, ⟨?_, ?_, ?_⟩⟩
    · have hnd : (endpoints es).Nodup := List.nodup_dedup _
      refine (List.perm_ext_iff_of_nodup ?_ hnd).2 ?_
      · apply original_unique.2
        exact fun a ha b hb ht he => (hW a ha).2 ht |>.2 b hb he
      · intro a
        simp only [List.mem_filter, decide_eq_true_eq, mem_endpoints]
        constructor
        · rintro ⟨ha, hlt⟩
          obtain ⟨i, hi⟩ := mem_zip a ha
          exact ((hW (a, i) hi).2 hlt).1
        · rintro ⟨e, he, rfl | rfl⟩
          · obtain ⟨i, hi⟩ := mem_zip e he
            obtain ⟨ha, ham, rfl⟩ := (hE (e, i) hi).2.2.2.2.1
            exact ⟨ham, (hwell.2 e he).1⟩
          · obtain ⟨i, hi⟩ := mem_zip e he
            obtain ⟨ha, ham, rfl⟩ := (hE (e, i) hi).2.2.2.2.2.1
            exact ⟨ham, (hwell.2 e he).2.1⟩
    · intro a ha
      obtain ⟨i, hi⟩ := mem_zip a ha
      exact (hW (a, i) hi).1
    · intro e he l r hl hr t ht htk
      have ht' : t < w.length := by
        have := (List.getElem?_eq_some_iff.1 hl).1
        have := (List.getElem?_eq_some_iff.1 hr).1
        omega
      obtain ⟨c, hcm, hc₁, hc₂, hc₃⟩ := (hE e he).2.2.2.2.2.2
        (e.1.1, l) (mem_zip_position.2 hl) (e.1.2, r) (mem_zip_position.2 hr) ⟨rfl, rfl⟩
        (w[t], t) (mem_zip_position.2 (List.getElem?_eq_getElem ht')) (by omega)
      refine ⟨c.2, hc₁, hc₂, ?_⟩
      rw [← hc₃]
      exact List.mem_zipIdx_iff_getElem?.1 hcm
  · rintro ⟨⟨hw, hk⟩, hl⟩
    refine ⟨hk, fun e he => ?_, fun a ha => ?_⟩
    · have hem := zip_mem e he
      obtain ⟨hu, hv, hn, hr⟩ := hw.2 e.1 hem
      refine ⟨hu, hv, hn, fun f hf => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
      · intro hij
        by_contra! hsame
        obtain ⟨e, i⟩ := e
        obtain ⟨f, j⟩ := f
        have heq : e = f := Prod.ext hsame.1 hsame.2
        obtain ⟨hi, hi'⟩ := List.getElem?_eq_some_iff.1 (mem_zip_position.1 he)
        obtain ⟨hj, hj'⟩ := List.getElem?_eq_some_iff.1 (mem_zip_position.1 hf)
        exact hij (hw.1.getElem_inj_iff.1 (hi'.trans (heq.trans hj'.symm)))
      · by_contra! hsame
        exact hr (show (e.1.2, e.1.1) ∈ es by
          rw [show (e.1.2, e.1.1) = f.1 from Prod.ext hsame.2 hsame.1]
          exact zip_mem f hf)
      · exact ⟨_, List.mem_of_mem_filter (hl.1.mem_iff.2
          (mem_endpoints.2 ⟨_, hem, Or.inl rfl⟩)), rfl⟩
      · exact ⟨_, List.mem_of_mem_filter (hl.1.mem_iff.2
          (mem_endpoints.2 ⟨_, hem, Or.inr rfl⟩)), rfl⟩
      · intro a ha b hb heq t ht hw'
        obtain ⟨a, i⟩ := a
        obtain ⟨b, j⟩ := b
        change a = _ ∧ b = _ at heq
        rw [heq.1] at ha
        rw [heq.2] at hb
        obtain ⟨c, hc₁, hc₂, hc₃⟩ :=
          hl.2.2 e he i j (mem_zip_position.1 ha) (mem_zip_position.1 hb)
            t.2 (by omega) (by omega)
        exact ⟨(n + e.2, c), mem_zip_position.2 hc₃, hc₁, hc₂, rfl⟩
    · have ham := zip_mem a ha
      refine ⟨hl.2.1 a.1 ham, fun hn => ⟨?_, ?_⟩⟩
      · exact mem_endpoints.1 (hl.1.mem_iff.1 (List.mem_filter.2 ⟨ham, decide_eq_true hn⟩))
      · exact fun b hb he => original_unique.1
          (hl.1.nodup_iff.2 (List.nodup_dedup _)) a ha b hb hn he

/-- A Boolean test on encoded inputs whose truth is equivalent to the predicate. -/
private def Checked {α : Type} [BitstringEncoding α] (p : α → Prop) : Prop :=
  ∃ f : α → Bool, PolyRaw f ∧ ∀ a, f a = true ↔ p a

private theorem checked_and {α : Type} [BitstringEncoding α] {p q : α → Prop}
    (hp : Checked p) (hq : Checked q) : Checked (fun a => p a ∧ q a) := by
  obtain ⟨f, hf, he⟩ := hp
  obtain ⟨g, hg, ge⟩ := hq
  exact ⟨fun a => f a && g a, PolyRaw.boolOp Bool.and hf hg, fun a => by simp [he, ge]⟩

private theorem checked_or {α : Type} [BitstringEncoding α] {p q : α → Prop}
    (hp : Checked p) (hq : Checked q) : Checked (fun a => p a ∨ q a) := by
  obtain ⟨f, hf, he⟩ := hp
  obtain ⟨g, hg, ge⟩ := hq
  exact ⟨fun a => f a || g a, PolyRaw.boolOp Bool.or hf hg, fun a => by simp [he, ge]⟩

private theorem checked_not {α : Type} [BitstringEncoding α] {p : α → Prop}
    (hp : Checked p) : Checked (fun a => ¬ p a) := by
  obtain ⟨f, hf, he⟩ := hp
  exact ⟨fun a => !f a, PolyRaw.boolOp (fun b _ => !b) hf (PolyRaw.const false),
    fun a => by simp only [← he]; cases f a <;> decide⟩

private theorem checked_imp {α : Type} [BitstringEncoding α] {p q : α → Prop}
    (hp : Checked p) (hq : Checked q) : Checked (fun a => p a → q a) := by
  classical
  simpa only [imp_iff_not_or] using checked_or (checked_not hp) hq

private theorem checked_lt {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : Checked (fun a => f a < g a) :=
  ⟨_, (hf.pair hg).comp PolyRaw.natLt, fun _ => decide_eq_true_iff⟩

private theorem checked_le {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : Checked (fun a => f a ≤ g a) := by
  simpa only [Nat.not_lt] using checked_not (checked_lt hg hf)

private theorem checked_eq {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : Checked (fun a => f a = g a) :=
  ⟨_, (hf.pair hg).comp PolyRaw.natEq, fun _ => decide_eq_true_iff⟩

private theorem polyAllBool : PolyRaw (fun l : List Bool => l.all id) := by
  refine ⟨fun x => [allF (fun _ p => p.headD false) [] x],
    polyBit (polyAllF (polyHead polyAfterFrame) (polyConst [])
      Cslib.Complexity.PolynomialEncoding.polyId), fun l => ?_⟩
  have ht := allF_decode (P := fun _ p => p.headD false) (c := [])
    (bitDecode_bitEncode l) (Q := id) (fun b a he => by simp [bool_eq_of_decode he])
  simpa only [PolyRaw.encode_bool] using congrArg (fun b : Bool => [b]) ht

private theorem checked_all {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Checked (fun q : α × β => p q.1 q.2)) :
    Checked (fun a => ∀ x ∈ l a, p a x) := by
  obtain ⟨f, hf, he⟩ := hp
  refine ⟨fun a => ((l a).map fun x => f (a, x)).all id,
    (PolyRaw.listMap hl hf).comp polyAllBool, fun a => ?_⟩
  simp [List.all_eq_true, he]

private theorem checked_any {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Checked (fun q : α × β => p q.1 q.2)) :
    Checked (fun a => ∃ x ∈ l a, p a x) := by
  classical
  simpa only [not_forall, exists_prop, not_not] using
    checked_not (checked_all (p := fun a b => ¬p a b) hl (checked_not hp))

private theorem raw_first {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : PolyRaw f) :
    PolyRaw (fun a => (f a).1) := hf.comp PolyRaw.fst

private theorem raw_second {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] {f : α → β × γ} (hf : PolyRaw f) :
    PolyRaw (fun a => (f a).2) := hf.comp PolyRaw.snd

private theorem raw_index {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} (hf : PolyRaw f) : PolyRaw (fun a => (f a).zipIdx) :=
  hf.comp PolyRaw.zipIdx

private theorem raw_length {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f : α → List β} (hf : PolyRaw f) : PolyRaw (fun a => (f a).length) :=
  hf.comp PolyRaw.length

private theorem raw_add {α : Type} [BitstringEncoding α] {f g : α → ℕ}
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun a => f a + g a) :=
  (hf.pair hg).comp Cslib.Complexity.PolynomialEncoding.BinaryNatArith.natAdd_raw

set_option maxHeartbeats 2500000 in
-- The verifier traverses nested lists of edges and positions with several projections per test.
private theorem checked_spec : Checked CheckSpec := by
  unfold CheckSpec
  simp only [ne_eq]
  with_reducible
    repeat' first
      | apply checked_and
      | apply checked_or
      | apply checked_not
      | apply checked_lt
      | apply checked_le
      | apply checked_eq
      | apply checked_all
      | apply checked_any
      | apply checked_imp
      | exact PolyRaw.fst
      | exact PolyRaw.snd
      | apply PolyRaw.const
      | apply raw_first
      | apply raw_second
      | apply raw_index
      | apply raw_length
      | apply raw_add

private def decodeInput (q : List Bool × List Bool) : Option Input :=
  bitDecode (delimit q.1 ++ q.2)

private theorem decode_input_eq (q : List Bool × List Bool) :
    decodeInput q = (bitDecode (α := BandwidthInstance) q.1).bind fun i =>
      (bitDecode (α := List ℕ) q.2).map (i, ·) := by
  simp only [decodeInput, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, Option.bind_some]

private theorem polyVerifier {f : Input → Bool} (hf : PolyRaw f) :
    IsPolyTime (fun q : List Bool × List Bool => (decodeInput q).elim false f) := by
  have hcN := polyCanonical_nat
  have hcE := polyCanonical_list (polyCanonical_prod hcN hcN)
  have hc := polyCanonical_prod (polyCanonical_prod hcN (polyCanonical_prod hcE hcN))
    (polyCanonical_list hcN)
  have hdN := polyDecodable_nat
  have hdE := polyDecodable_list (polyDecodable_prod hdN hdN)
  have hd := polyDecodable_prod (polyDecodable_prod hdN (polyDecodable_prod hdE hdN))
    (polyDecodable_list hdN)
  have huf : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have h := (polyPack (polyFirstFrame.comp huf) (polyAfterFrame.comp huf)).comp
    (PolyRaw.decodeElim hc hd hf false)
  apply polyFromRaw h
  rintro ⟨x, w⟩
  simp only [Function.comp_apply, decodeInput, PolyRaw.encode_pair, firstFrame_delimit,
    afterFrame_delimit, unframeBits_encode]

private noncomputable def witnessBound : Polynomial ℕ :=
  let X := Polynomial.X
  (2 * X + (2 * X + 1) * (3 * (2 * X) + (2 * X) ^ 3)) * (2 * (X + 2) + 1)

private theorem certificate_length {x : List Bool} {n k : ℕ} {es : List Edge} {w : List ℕ}
    (hx : bitDecode (α := BandwidthInstance) x = some (n, es, k))
    (hw : Layout n es k w) (hl : w.length ≤ wordBound es.length) :
    (bitEncode w).length ≤ witnessBound.eval x.length := by
  have hm : es.length ≤ x.length := decoded_middle_list_length_le hx
  have hn : n.size ≤ x.length + 1 := by
    obtain ⟨a, r, rfl, ha, _⟩ := decoded_pair_parts hx
    have h := size_decodeNat_le a
    rw [Option.some.inj ha] at h
    simp only [List.length_append, length_delimit]
    omega
  have hn' : n < 2 ^ (x.length + 1) := Nat.size_le.mp hn
  have hm' : es.length < 2 ^ (x.length + 1) := by
    refine lt_of_le_of_lt hm ?_
    generalize x.length = l
    induction l with
    | zero => decide
    | succ l ih => rw [pow_succ]; omega
  have hbits : ∀ a ∈ w, a.size ≤ x.length + 2 := by
    intro a ha
    have h := hw.2.1 a ha
    rw [Nat.size_le, show x.length + 2 = (x.length + 1) + 1 by omega, pow_succ]
    omega
  have h2 : 2 * es.length ≤ 2 * x.length := Nat.mul_le_mul_left _ hm
  have hlen : wordBound es.length ≤ wordBound x.length := by
    unfold wordBound
    exact Nat.add_le_add h2 (Nat.mul_le_mul (Nat.succ_le_succ h2)
      (Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.pow_le_pow_left h2 _)))
  exact (list_nat_encode_length_le w (x.length + 2) hbits).trans (by
    simpa [witnessBound, wordBound] using
      Nat.mul_le_mul_right (2 * (x.length + 2) + 1) (hl.trans hlen))

/-- **TOPOLOGICAL BANDWIDTH belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem topologicalBandwidth_mem_NP :
    topologicalBandwidthDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨f, hf, hcheck⟩ := checked_spec
  refine ⟨witnessBound, fun q => (decodeInput q).elim false f, polyVerifier hf, ?_⟩
  intro x
  cases hx : bitDecode (α := BandwidthInstance) x with
  | none => simp [topologicalBandwidthDec, decode_input_eq, hx]
  | some i =>
    obtain ⟨n, es, k⟩ := i
    simp only [topologicalBandwidthDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hfeasible⟩
      obtain ⟨w, hl, hb⟩ := exists_short_layout hw.2 (layout_complete hw.1 hfeasible)
      refine ⟨bitEncode w, certificate_length hx hl hb, ?_⟩
      simpa only [decode_input_eq, hx, bitDecode_bitEncode, Option.bind_some, Option.map_some,
        Option.elim_some] using (hcheck _).2 ((check_spec_iff n k es w).2 ⟨hw, hl⟩)
    · rintro ⟨c, -, hc⟩
      cases hw : bitDecode (α := List ℕ) c with
      | none => simp [decode_input_eq, hx, hw] at hc
      | some w =>
        simp only [decode_input_eq, hx, hw, Option.bind_some, Option.map_some, Option.elim_some]
          at hc
        have h := (check_spec_iff n k es w).1 ((hcheck _).1 hc)
        exact ⟨h.1, layout_sound h.1.1 h.2⟩

end Verifier

end MetaMathlibExt.Complexity.NPComplete.TopologicalBandwidth
