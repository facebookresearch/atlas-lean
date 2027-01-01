/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ModularTotalSearch
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CircuitSatMemNP
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.UniformCircuits
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Dynamics.PeriodicPts.Defs
import MathlibExt.Combinatorics.SimpleGraph.BipartiteDegreeMod
import MathlibExt.Computability.TuringMachine.Composition

/-!
# LONELY_q defines the class PPA_q

For every integer `q ≥ 2`, the total search problems that reduce to LONELY_q are those that reduce
to BIPARTITE_q (`Cslib.Complexity.ModularTotalSearch.syntacticClass_lonelyMod`). The problems and
their classes are those of `CSLibExt.Computability.Complexity.ModularTotalSearch`.

## References

* Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
  Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2.
-/

set_option autoImplicit false

namespace Cslib.Complexity.ModularTotalSearch

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.CircuitSat
open Cslib.Complexity.PolynomialEncoding Cslib.SearchProblemsWanted

variable {α : Type} [BitstringEncoding α] {q : ℕ}

/-! ### Reductions to a total problem -/

-- If `S'` is total and polynomial-time maps `A` and `B` turn every solution `y'` of `A x` in `S'`
-- into the solution `B (x, y')` of `x` in `S`, then the class of `S` lies in the class of `S'`.
private theorem syntacticClass_mono {S S' : SearchRel} (hS' : ∀ x, ∃ y, S' x y = true)
    (h : ∃ A : List Bool → List Bool, ∃ B : List Bool × List Bool → List Bool,
      IsPolyTime A ∧ IsPolyTime B ∧ ∀ x y', S' (A x) y' = true → S x (B (x, y')) = true) :
    syntacticClass S ⊆ syntacticClass S' := by
  obtain ⟨A, B, hA, hB, hAB⟩ := h
  rintro R ⟨hR, A₀, B₀, hA₀, hB₀, h⟩
  refine ⟨hR, fun x => A (A₀ x), fun p => B₀ (p.1, B (A₀ p.1, p.2)), hA₀.comp hA, ?_, fun x => ?_⟩
  · open MetaMathlibExt.ComplexityTheory.PolyTime in
    exact (pair fst ((pair (fst.comp hA₀) snd).comp hB)).comp hB₀
  · obtain ⟨y', hy'⟩ := hS' (A (A₀ x))
    exact ⟨fun hn => absurd hy' (by simp [hn y']), fun z hz => (h x).2 _ (hAB _ _ hz)⟩

/-! ### Blocks of bits -/

private theorem take_drop_flatten {b : ℕ} : ∀ {L : List (List Bool)}, (∀ u ∈ L, u.length = b) →
    ∀ {i : ℕ} (hi : i < L.length), (L.flatten.drop (i * b)).take b = L[i]
  | [], _, _, hi => absurd hi (by simp)
  | u :: L, hL, 0, _ => by simp [hL u List.mem_cons_self]
  | u :: L, hL, i + 1, hi => by
    have hu := hL u List.mem_cons_self
    rw [List.flatten_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' hu,
      take_drop_flatten (fun u' hu' => hL u' (List.mem_cons_of_mem _ hu')) (by simpa using hi)]
    rfl

private theorem flatMap_chunks {b : ℕ} : ∀ (n : ℕ) (w : List Bool), w.length = n * b →
    (List.range n).flatMap (fun i => (w.drop (i * b)).take b) = w
  | 0, w, hw => by simpa using (List.length_eq_zero_iff.1 (by simpa using hw)).symm
  | n + 1, w, hw => by
    have h := flatMap_chunks (b := b) n (w.drop b) (by
      rw [List.length_drop, hw, Nat.succ_mul]
      omega)
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    conv_rhs => rw [← List.take_append_drop b w, ← h]
    congr 1
    · simp
    · refine List.flatMap_congr fun i _ => ?_
      rw [List.drop_drop, Nat.succ_mul, Nat.add_comm b]

-- The nodes listed by a circuit whose last values are the entries of `L`.
private theorem listedNodes_of_eval {C : List (ℕ × ℕ × ℕ)} {k : ℕ} {v : List Bool}
    {L : List (List Bool)} (h : L.flatten <:+ EvalCircuit v C) (hL : ∀ u ∈ L, u.length = v.length)
    (hk : L.length = k) : listedNodes C k v = L := by
  obtain ⟨pre, h⟩ := h
  have hl : L.flatten.length = k * v.length := by
    rw [List.length_flatten, List.map_congr_left hL]
    simp [hk]
  simp only [listedNodes, ← h, List.length_append, hl, Nat.add_sub_cancel, List.drop_left']
  exact List.ext_getElem (by simp [hk]) fun i _ hi => by simpa using take_drop_flatten hL hi

/-! ### Digits and vertices -/

-- The bits of the digit `a`, as in `lonelyBits`.
private def blk (q a : ℕ) : List Bool := (List.range (Nat.clog 2 q)).map fun t => a.testBit t

-- The bits of the digits below `q`, in order.
private def digits (q : ℕ) : List (List Bool) := (List.range q).map (blk q)

private theorem length_blk (q a : ℕ) : (blk q a).length = Nat.clog 2 q := by simp [blk]

private theorem blk_inj {a a' : ℕ} (ha : a < q) (ha' : a' < q) (h : blk q a = blk q a') :
    a = a' := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  by_cases ht : t < Nat.clog 2 q
  · simpa [blk, ht] using congrArg (fun l => l[t]?) h
  · have hpow : q ≤ 2 ^ t :=
      (Nat.le_pow_clog (by norm_num) q).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow (ha.trans_le hpow), Nat.testBit_lt_two_pow (ha'.trans_le hpow)]

private theorem nodup_digits (q : ℕ) : (digits q).Nodup :=
  List.nodup_range.map_on fun _ ha _ ha' => blk_inj (List.mem_range.1 ha) (List.mem_range.1 ha')

private theorem mem_digits {d : List Bool} : d ∈ digits q ↔ ∃ a < q, blk q a = d := by
  simp [digits]

private theorem getD_digits {a : ℕ} (ha : a < q) : (digits q).getD a [] = blk q a := by
  simp [digits, List.getD_eq_getElem?_getD, ha]

private theorem idxOf_digits {a : ℕ} (ha : a < q) : (digits q).idxOf (blk q a) = a := by
  have ha' : a < (digits q).length := by simpa [digits] using ha
  have h := (nodup_digits q).idxOf_getElem a ha'
  simpa [digits] using h

private theorem lonelyBits_eq {n : ℕ} (z : Fin n → Fin q) :
    lonelyBits q z = ((List.ofFn z).map fun a => blk q a.val).flatten := List.flatMap_def ..

private theorem length_lonelyBits {n : ℕ} (z : Fin n → Fin q) :
    (lonelyBits q z).length = n * Nat.clog 2 q := by
  rw [lonelyBits_eq, List.length_flatten, List.map_map]
  simp [Function.comp_def, length_blk]

private theorem lonelyBits_chunk {n : ℕ} (z : Fin n → Fin q) (i : Fin n) :
    ((lonelyBits q z).drop (i * Nat.clog 2 q)).take (Nat.clog 2 q) = blk q (z i) := by
  rw [lonelyBits_eq, take_drop_flatten (fun u hu => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hu
    exact length_blk q _) (by simp)]
  simp

private theorem lonelyBits_injective (q n : ℕ) : Function.Injective (lonelyBits q (n := n)) :=
  fun z z' h => funext fun i => Fin.ext <| blk_inj (z i).2 (z' i).2 <| by
    rw [← lonelyBits_chunk z i, h, lonelyBits_chunk]

-- Whether `w` is the bitstring of a vertex of `[q]ⁿ`.
private def okB (q n : ℕ) (w : List Bool) : Bool :=
  decide (w.length = n * Nat.clog 2 q) && (List.range n).all fun i =>
    decide ((w.drop (i * Nat.clog 2 q)).take (Nat.clog 2 q) ∈ digits q)

private theorem okB_iff {n : ℕ} {w : List Bool} :
    okB q n w = true ↔ ∃ z : Fin n → Fin q, lonelyBits q z = w := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, mem_digits,
    List.mem_range]
  constructor
  · rintro ⟨hw, h⟩
    choose z hz hz' using h
    refine ⟨fun i => ⟨z i i.2, hz i i.2⟩, ?_⟩
    rw [lonelyBits_eq, ← List.flatMap_def, ← flatMap_chunks n w hw, List.ofFn_eq_map,
      List.flatMap_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]
    exact List.flatMap_congr fun i _ => hz' i i.2
  · rintro ⟨z, rfl⟩
    exact ⟨length_lonelyBits z, fun i hi => ⟨z ⟨i, hi⟩, Fin.isLt _,
      (lonelyBits_chunk z ⟨i, hi⟩).symm⟩⟩

private theorem okB_length {n : ℕ} {w : List Bool} (h : okB q n w = true) :
    w.length = n * Nat.clog 2 q := by
  obtain ⟨z, rfl⟩ := okB_iff.1 h
  exact length_lonelyBits z

-- `w` with the digit `a` as first digit.
private def set0 (q a : ℕ) (w : List Bool) : List Bool :=
  (digits q).getD a [] ++ w.drop (Nat.clog 2 q)

private theorem set0_eq {a : ℕ} (ha : a < q) (w : List Bool) :
    set0 q a w = blk q a ++ w.drop (Nat.clog 2 q) := by rw [set0, getD_digits ha]

private theorem drop_set0 {a : ℕ} (ha : a < q) (w : List Bool) :
    (set0 q a w).drop (Nat.clog 2 q) = w.drop (Nat.clog 2 q) := by
  rw [set0_eq ha, List.drop_left' (length_blk q _)]

private theorem okB_set0 {n a : ℕ} {w : List Bool} (hn : 0 < n) (ha : a < q)
    (h : okB q n w = true) : okB q n (set0 q a w) = true := by
  obtain ⟨z, rfl⟩ := okB_iff.1 h
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine okB_iff.2 ⟨Fin.cons ⟨a, ha⟩ (Fin.tail z), ?_⟩
  rw [set0_eq ha, lonelyBits_eq, lonelyBits_eq, List.ofFn_succ, List.ofFn_succ, List.map_cons,
    List.map_cons, List.flatten_cons, List.flatten_cons, List.drop_left' (length_blk q _)]
  rfl

private theorem set0_set0 {a' : ℕ} (ha' : a' < q) (a : ℕ) (w : List Bool) :
    set0 q a (set0 q a' w) = set0 q a w := by
  rw [set0, drop_set0 ha', set0]

private theorem exists_set0 {n : ℕ} {w : List Bool} (hn : 0 < n) (h : okB q n w = true) :
    ∃ a < q, set0 q a w = w := by
  obtain ⟨z, rfl⟩ := okB_iff.1 h
  refine ⟨z ⟨0, hn⟩, Fin.isLt _, ?_⟩
  rw [set0_eq (Fin.isLt _), ← lonelyBits_chunk z ⟨0, hn⟩]
  simp

private theorem set0_inj {a a' : ℕ} {w : List Bool} (ha : a < q) (ha' : a' < q)
    (h : set0 q a w = set0 q a' w) : a = a' := by
  rw [set0_eq ha, set0_eq ha'] at h
  exact blk_inj ha ha' (List.append_inj h (by simp [length_blk])).1

/-! ### Hyperedges as cycles -/

-- The bitstring that a circuit lists after `w`.
private def nxt (C : List (ℕ × ℕ × ℕ)) (w : List Bool) : List Bool :=
  ((EvalCircuit w C).drop ((EvalCircuit w C).length - w.length)).take w.length

private theorem mem_listedNodes_one {C : List (ℕ × ℕ × ℕ)} {w x : List Bool} :
    x ∈ listedNodes C 1 w ↔ x = nxt C w := by
  simp [listedNodes, nxt]

-- The first `q` bitstrings that the circuit lists one after the other, from `w` on.
private def orbit (q : ℕ) (C : List (ℕ × ℕ × ℕ)) (w : List Bool) : List (List Bool) :=
  (List.range q).map fun j => (nxt C)^[j] w

private theorem mem_orbit {C : List (ℕ × ℕ × ℕ)} {w x : List Bool} :
    x ∈ orbit q C w ↔ ∃ j < q, (nxt C)^[j] w = x := by
  simp [orbit, eq_comm]

-- `w` is the bitstring of a vertex of `[q]ⁿ` that lies on a hyperedge.
private def Cov (q n : ℕ) (C : List (ℕ × ℕ × ℕ)) (w : List Bool) : Prop :=
  (∀ x ∈ orbit q C w, okB q n x = true) ∧ (orbit q C w).Nodup ∧ (nxt C)^[q] w = w

section Cov

variable {n : ℕ} {C : List (ℕ × ℕ × ℕ)} {w x : List Bool}

private theorem inj_of_nodup (h : (orbit q C w).Nodup) {i j : ℕ} (hi : i < q) (hj : j < q)
    (hij : (nxt C)^[i] w = (nxt C)^[j] w) : i = j :=
  List.inj_on_of_nodup_map h (List.mem_range.2 hi) (List.mem_range.2 hj) hij

private theorem Cov.mod (h : Cov q n C w) (m : ℕ) : (nxt C)^[m] w = (nxt C)^[m % q] w :=
  (Function.IsPeriodicPt.iterate_mod_apply (f := nxt C) (x := w) (n := q) h.2.2 m).symm

private theorem Cov.mem_iff (hq : 2 ≤ q) (h : Cov q n C w) :
    x ∈ orbit q C w ↔ ∃ m, (nxt C)^[m] w = x := by
  rw [mem_orbit]
  exact ⟨fun ⟨j, _, h⟩ => ⟨j, h⟩, fun ⟨m, hm⟩ =>
    ⟨m % q, Nat.mod_lt _ (by omega), by rw [← h.mod, hm]⟩⟩

private theorem Cov.self_mem (hq : 2 ≤ q) (h : Cov q n C w) : w ∈ orbit q C w :=
  (h.mem_iff hq).2 ⟨0, rfl⟩

private theorem Cov.of_mem (hq : 2 ≤ q) (h : Cov q n C w) (hx : x ∈ orbit q C w) :
    Cov q n C x := by
  obtain ⟨m, rfl⟩ := (h.mem_iff hq).1 hx
  refine ⟨fun y hy => ?_, List.nodup_range.map_on fun i hi j hj hij => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_orbit.1 hy
    rw [← Function.iterate_add_apply]
    exact h.1 _ ((h.mem_iff hq).2 ⟨_, rfl⟩)
  · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, h.mod, h.mod (j + m)] at hij
    have := inj_of_nodup h.2.1 (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hij
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' m this) (List.mem_range.1 hi)
      (List.mem_range.1 hj)
  · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, h.2.2]

private theorem Cov.mem_orbit_iff (hq : 2 ≤ q) (h : Cov q n C w) (hx : x ∈ orbit q C w)
    {y : List Bool} : y ∈ orbit q C x ↔ y ∈ orbit q C w := by
  rw [(h.of_mem hq hx).mem_iff hq, h.mem_iff hq]
  obtain ⟨i, rfl⟩ := (h.mem_iff hq).1 hx
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m + i, Function.iterate_add_apply ..⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m + (q - 1) * i, ?_⟩
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    rw [← Function.iterate_add_apply, h.mod, h.mod m,
      show m + (p + 1 - 1) * i + i = m + (p + 1) * i by rw [Nat.add_sub_cancel]; ring,
      Nat.add_mul_mod_self_left]

end Cov

open Fin.NatCast in
open Classical in
-- A hyperedge is the cycle through each of its vertices.
private theorem lonelyEdges_spec (hq : 2 ≤ q) {C : List (ℕ × ℕ × ℕ)} {n : ℕ}
    {e : Finset (Fin n → Fin q)} (he : e ∈ lonelyEdges q C n) {z : Fin n → Fin q} (hz : z ∈ e) :
    Cov q n C (lonelyBits q z) ∧
      ∀ u, u ∈ e ↔ lonelyBits q u ∈ orbit q C (lonelyBits q z) := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  obtain ⟨w, hinj, rfl, hw⟩ := (Finset.mem_filter.1 he).2
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
  have hit : ∀ j : ℕ, (nxt C)^[j] (lonelyBits (p + 1) (w i)) =
      lonelyBits (p + 1) (w (i + (j : Fin (p + 1)))) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := mem_listedNodes_one.1 (hw (i + (j : Fin (p + 1))))
      rw [finRotate_apply] at this
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ, ← add_assoc, this]
  refine ⟨⟨fun x hx => ?_, List.nodup_range.map_on fun j hj k hk h => ?_, ?_⟩, fun u => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_orbit.1 hx
    exact okB_iff.2 ⟨_, (hit j).symm⟩
  · rw [hit, hit] at h
    have := congrArg Fin.val (add_left_cancel (hinj (lonelyBits_injective _ _ h)))
    rwa [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt (List.mem_range.1 hj),
      Nat.mod_eq_of_lt (List.mem_range.1 hk)] at this
  · rw [hit]
    simp
  · rw [Finset.mem_image, mem_orbit]
    constructor
    · rintro ⟨m, -, rfl⟩
      exact ⟨(m - i).val, Fin.isLt _, by rw [hit]; simp⟩
    · rintro ⟨j, -, h⟩
      rw [hit] at h
      exact ⟨_, Finset.mem_univ _, lonelyBits_injective _ _ h⟩

open Classical in
private theorem lonelyDegree_eq (hq : 2 ≤ q) (C : List (ℕ × ℕ × ℕ)) {n : ℕ}
    (z : Fin n → Fin q) :
    lonelyDegree q C z = if Cov q n C (lonelyBits q z) then 1 else 0 := by
  have hle : lonelyDegree q C z ≤ 1 := Finset.card_le_one.2 fun e₁ h₁ e₂ h₂ => by
    rw [Finset.mem_filter] at h₁ h₂
    ext u
    rw [(lonelyEdges_spec hq h₁.1 h₁.2).2, (lonelyEdges_spec hq h₂.1 h₂.2).2]
  split_ifs with hc
  · refine le_antisymm hle (Finset.card_pos.2 ?_)
    obtain ⟨h1, h2, h3⟩ := id hc
    have h1' : ∀ j < q, ∃ u : Fin n → Fin q, lonelyBits q u = (nxt C)^[j] (lonelyBits q z) :=
      fun j hj => okB_iff.1 (h1 _ (mem_orbit.2 ⟨j, hj, rfl⟩))
    have : Nonempty (Fin n → Fin q) := ⟨z⟩
    choose! c hcz using h1'
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    refine ⟨Finset.univ.image fun i : Fin (p + 1) => c i.val, Finset.mem_filter.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => c i.val, fun i j hij => ?_, rfl,
        fun i => ?_⟩, Finset.mem_image.2 ⟨0, Finset.mem_univ _,
          lonelyBits_injective _ _ (hcz 0 (by omega))⟩⟩⟩
    · refine Fin.ext (inj_of_nodup h2 i.2 j.2 ?_)
      rw [← hcz _ i.2, ← hcz _ j.2]
      exact congrArg _ hij
    · rw [mem_listedNodes_one, hcz _ (Fin.isLt _), hcz _ i.2,
        ← Function.iterate_succ_apply' (nxt C), finRotate_apply]
      rcases Nat.lt_or_ge (i.val + 1) (p + 1) with hi | hi
      · rw [Fin.val_add_one_of_lt' hi]
      · obtain rfl : i = Fin.last p := Fin.ext (by have := i.2; simp; omega)
        rw [Fin.last_add_one]
        exact h3.symm
  · refine Nat.eq_zero_of_not_pos fun hpos => hc ?_
    obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
    rw [Finset.mem_filter] at he
    exact (lonelyEdges_spec hq he.1 he.2).1

open Classical in
-- LONELY_q is total: `q` divides the number `q ^ n` of the vertices and the number of those on a
-- hyperedge, but not the number of the designated ones.
private theorem lonelyMod_total (hq : 2 ≤ q) (x : List Bool) :
    ∃ y, lonelyMod q x y = true := by
  unfold lonelyMod
  rcases bitDecode (α := LonelyInstance) x with _ | ⟨d, C, S⟩
  · exact ⟨[], by simp⟩
  by_cases hI : LonelyValid q (d, C, S)
  swap
  · exact ⟨[], by simp [hI]⟩
  simp only [hI, ↓reduceIte, decide_eq_true_eq]
  obtain ⟨hn, hS, ht1, htq⟩ := hI
  simp only at hn hS ht1 htq
  by_contra hno
  have hdeg : ∀ z : Fin d.length → Fin q,
      lonelyDegree q C z = if lonelyBits q z ∈ S then 0 else 1 := fun z => by
    have h : ¬ ((lonelyBits q z ∈ S ∧ lonelyDegree q C z = 1) ∨
      (lonelyBits q z ∉ S ∧ lonelyDegree q C z = 0)) := fun h => hno ⟨_, z, rfl, h⟩
    rw [lonelyDegree_eq hq] at h ⊢
    split_ifs at h ⊢ <;> simp_all
  have hsum : ∑ z : Fin d.length → Fin q, lonelyDegree q C z =
      q * (lonelyEdges q C d.length).card := by
    have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin d.length → Fin q))) (t := lonelyEdges q C d.length)
      (r := fun z e => z ∈ e)
    simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
    unfold lonelyDegree
    rw [h, Finset.sum_congr rfl (g := fun _ => q), Finset.sum_const, smul_eq_mul, mul_comm]
    intro e he
    obtain ⟨w, hw, rfl, -⟩ := (Finset.mem_filter.1 he).2
    simp [Finset.card_image_of_injective _ hw]
  simp only [hdeg] at hsum
  rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, mul_one,
    zero_add] at hsum
  have hdes : (Finset.univ.filter fun z : Fin d.length → Fin q => lonelyBits q z ∈ S).card =
      S.toFinset.card := by
    rw [← Finset.card_image_of_injective _ (lonelyBits_injective q d.length)]
    congr 1
    ext s
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    refine ⟨fun ⟨z, hz, h⟩ => h ▸ hz, fun hs => ?_⟩
    obtain ⟨z, rfl⟩ := hS s hs
    exact ⟨z, hs, rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin d.length → Fin q))) (fun z => lonelyBits q z ∈ S)
  rw [hdes, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hsum] at hsplit
  have hdvd : q ∣ S.toFinset.card := by
    have hqn : q ∣ q ^ d.length := dvd_pow_self q (by omega)
    rw [← hsplit] at hqn
    exact (Nat.dvd_add_left (Dvd.intro _ rfl)).1 hqn
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-! ### Hyperedges in polynomial time -/

-- A number that determines a bitstring.
private def num (u : List Bool) : ℕ := decodeNat (u ++ [true])

private theorem encodeNat_num (u : List Bool) : encodeNat (num u) = u ++ [true] := by
  have h : ∀ u : List Bool, encodePosNum (decodePosNum (u ++ [true])) = u ++ [true] := by
    intro u
    induction u with
    | nil => rfl
    | cons b u ih => cases b <;> simp [decodePosNum, encodePosNum, ih]
  change encodeNum (((decodeNum (u ++ [true]) : Num) : ℕ) : Num) = _
  rw [Num.of_to_nat, decodeNum, ite_eq_right (by simp), PosNum.cast_to_num]
  exact h u

private theorem num_injective : Function.Injective num := fun u v h =>
  List.append_cancel_right <|
    (encodeNat_num u).symm.trans ((congrArg encodeNat h).trans (encodeNat_num v))

-- Whether `w` is the bitstring of a vertex of `[q]ⁿ` that lies on a hyperedge.
private def covB (q n : ℕ) (C : List (ℕ × ℕ × ℕ)) (w : List Bool) : Bool :=
  (orbit q C w).all (okB q n) && decide ((orbit q C w).dedup = orbit q C w) &&
    decide ((nxt C)^[q] w = w)

private theorem covB_iff {n : ℕ} {C : List (ℕ × ℕ × ℕ)} {w : List Bool} :
    covB q n C w = true ↔ Cov q n C w := by
  simp only [covB, Cov, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.dedup_eq_self, and_assoc]

-- Whether `w` has the least number on its cycle.
private def minB (q : ℕ) (C : List (ℕ × ℕ × ℕ)) (w : List Bool) : Bool :=
  (orbit q C w).all fun x => !decide (num x < num w)

private theorem Cov.exists_min (hq : 2 ≤ q) {n : ℕ} {C : List (ℕ × ℕ × ℕ)} {w : List Bool}
    (h : Cov q n C w) :
    ∃ m, ∀ x, (x ∈ orbit q C w ∧ minB q C x = true) ↔ x = m := by
  obtain ⟨m, hm, hmin⟩ := (orbit q C w).toFinset.exists_min_image num
    ⟨w, List.mem_toFinset.2 (h.self_mem hq)⟩
  simp only [List.mem_toFinset] at hm hmin
  refine ⟨m, fun x => ⟨fun ⟨hx, hx'⟩ => ?_, ?_⟩⟩
  · simp only [minB, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hx'
    exact num_injective (le_antisymm (hx' m ((h.mem_orbit_iff hq hx).2 hm)) (hmin x hx))
  · rintro rfl
    simp only [minB, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact ⟨hm, fun y hy => hmin y ((h.mem_orbit_iff hq hm).1 hy)⟩

@[local fun_prop]
private theorem polyNum {f : α → List Bool} (hf : PolyRaw f) : PolyRaw fun a => num (f a) := by
  obtain ⟨F, hF, h⟩ : PolyRaw fun a => f a ++ [true] := by fun_prop
  refine ⟨fun x => StreamScan.unframeBits (F x), hF.comp (StreamScan.polyBlocks _ _ _),
    fun a => ?_⟩
  simp only [h, StreamScan.unframeBits_encode]
  exact (encodeNat_num _).symm

private theorem polyIterate {C : α → List (ℕ × ℕ × ℕ)} {w : α → List Bool} (hC : PolyRaw C)
    (hw : PolyRaw w) : ∀ j : ℕ, PolyRaw fun a => (nxt (C a))^[j] (w a)
  | 0 => hw
  | j + 1 => by
    have h := UniformCircuits.polyRaw_evalCircuit (polyIterate hC hw j) hC
    simp only [Function.iterate_succ_apply', nxt]
    exact (h.drop_comp (h.length_comp.natSub (polyIterate hC hw j).length_comp)).take_comp
      (polyIterate hC hw j).length_comp

@[local fun_prop]
private theorem polyOrbit {C : α → List (ℕ × ℕ × ℕ)} {w : α → List Bool} (hC : PolyRaw C)
    (hw : PolyRaw w) : PolyRaw fun a => orbit q (C a) (w a) :=
  .map_const _ fun j _ => polyIterate hC hw j

@[local fun_prop]
private theorem polyOkB {β : Type} [BitstringEncoding β] {l : α → List β} {w : α → List Bool}
    (hl : PolyRaw l) (hw : PolyRaw w) : PolyRaw fun a => okB q (l a).length (w a) := by
  unfold okB
  fun_prop

@[local fun_prop]
private theorem polyCovB {β : Type} [BitstringEncoding β] {l : α → List β}
    {C : α → List (ℕ × ℕ × ℕ)} {w : α → List Bool} (hl : PolyRaw l) (hC : PolyRaw C)
    (hw : PolyRaw w) : PolyRaw fun a => covB q (l a).length (C a) (w a) := by
  have := polyIterate hC hw q
  unfold covB
  exact .and_comp (.and_comp (by fun_prop) (by fun_prop)) (.decide_eq this hw)

@[local fun_prop]
private theorem polyMinB {C : α → List (ℕ × ℕ × ℕ)} {w : α → List Bool} (hC : PolyRaw C)
    (hw : PolyRaw w) : PolyRaw fun a => minB q (C a) (w a) := by
  unfold minB
  fun_prop

/-! ### Degrees in a graph given by lists of neighbours -/

private theorem bipartite_degree {C : List (ℕ × ℕ × ℕ)} {k N : ℕ}
    {ls : List Bool → List (List Bool)}
    (h : ∀ u : List Bool, u.length = N → ∀ u', u' ∈ ls u ↔ u'.length = N ∧
      u'.headD false ≠ u.headD false ∧ u ∈ listedNodes C k u' ∧ u' ∈ listedNodes C k u)
    (v : Fin N → Bool) [Fintype ((bipartiteGraph C k N).neighborSet v)] :
    (bipartiteGraph C k N).degree v = (ls (List.ofFn v)).toFinset.card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ (List.ofFn_injective (α := Bool) (n := N))]
  congr 1
  ext u
  rw [List.mem_toFinset, h _ (by simp), Finset.mem_image]
  have hadj : ∀ v' : Fin N → Bool, (bipartiteGraph C k N).Adj v v' ↔
      (List.ofFn v').headD false ≠ (List.ofFn v).headD false ∧
        List.ofFn v ∈ listedNodes C k (List.ofFn v') ∧
          List.ofFn v' ∈ listedNodes C k (List.ofFn v) := by
    intro v'
    have hne : (List.ofFn v').headD false ≠ (List.ofFn v).headD false → v ≠ v' :=
      fun h he => h (by rw [he])
    rw [bipartiteGraph, SimpleGraph.fromRel_adj]
    revert hne
    cases (List.ofFn v').headD false <;> cases (List.ofFn v).headD false <;> simp <;> tauto
  simp only [SimpleGraph.mem_neighborFinset, hadj]
  constructor
  · rintro ⟨v', hv', rfl⟩
    exact ⟨by simp, hv'⟩
  · rintro ⟨rfl, h1⟩
    have hu : List.ofFn (fun i : Fin u.length => u[i]) = u := List.ofFn_getElem
    exact ⟨fun i => u[i], by rwa [hu], hu⟩

/-! ### The graph of a LONELY_q instance -/

-- The nodes are the vertices of the instance (tag `0`), one node for the set of the designated
-- vertices (tag `1`), one for each hyperedge, written with its vertex of least number (tag `2`),
-- and `q - 1` copies of a node for each set of `q` vertices that differ at most in the first digit
-- (the tags from `3` on). A vertex is joined to the nodes of the sets that contain it. So its
-- degree is the number of hyperedges through it, plus `q - 1`, plus `1` if it is designated; the
-- designated node of the graph is the one with the tag `1`, and the degree of every other node is
-- `0` or `q`.

-- The node with tag `τ` and payload `w`. Its first bit, the side, is `0` for the tag `0` only.
private def nd (q τ : ℕ) (w : List Bool) : List Bool :=
  (!decide (τ = 0)) :: ((List.range (q + 2)).map (fun i => decide (i = τ)) ++ w)

private theorem length_nd (q τ : ℕ) (w : List Bool) : (nd q τ w).length = q + 3 + w.length := by
  simp [nd]
  omega

private theorem drop_nd (q τ : ℕ) (w : List Bool) : (nd q τ w).drop (q + 3) = w := by
  rw [nd, List.drop_succ_cons, List.drop_left' (by simp)]

private theorem nd_inj {τ τ' : ℕ} {w w' : List Bool} (hτ : τ < q + 2)
    (h : nd q τ w = nd q τ' w') : τ = τ' ∧ w = w' := by
  have h1 := List.append_inj (List.cons.inj h).2 (by simp)
  refine ⟨?_, h1.2⟩
  simpa [hτ] using congrArg (fun l => l[τ]?) h1.1

-- The vertices in the set of the node with tag `τ ≠ 0` and payload `x`.
private def members (q : ℕ) (I : LonelyInstance) (τ : ℕ) (x : List Bool) : List (List Bool) :=
  if τ = 1 then if x = x.map fun _ => false then I.2.2 else []
  else if τ = 2 then if (covB q I.1.length I.2.1 x && minB q I.2.1 x) = true then orbit q I.2.1 x
    else []
  else if (okB q I.1.length x && decide (set0 q 0 x = x)) = true then
    (digits q).map fun d => d ++ x.drop (Nat.clog 2 q) else []

-- The nodes of the sets that contain the vertex with the bits `w`.
private def sets (q : ℕ) (I : LonelyInstance) (w : List Bool) : List (List Bool) :=
  (if w ∈ I.2.2 then [nd q 1 (w.map fun _ => false)] else []) ++
    ((if covB q I.1.length I.2.1 w = true then (orbit q I.2.1 w).filter (minB q I.2.1)
      else []).map (nd q 2) ++
    (List.range (q - 1)).map fun c => nd q (3 + c) (set0 q 0 w))

-- The neighbours of the node with tag `τ` and payload `w`.
private def lsT (q : ℕ) (I : LonelyInstance) (τ : ℕ) (w : List Bool) : List (List Bool) :=
  if τ = 0 then if okB q I.1.length w = true then sets q I w else []
  else (members q I τ w).map (nd q 0)

-- The neighbours of a node.
private def ls (q : ℕ) (I : LonelyInstance) (u : List Bool) : List (List Bool) :=
  (List.range (q + 2)).flatMap fun τ =>
    if u = nd q τ (u.drop (q + 3)) then lsT q I τ (u.drop (q + 3)) else []

private theorem mem_ls {I : LonelyInstance} {u u' : List Bool} :
    u' ∈ ls q I u ↔ ∃ τ < q + 2, ∃ w, u = nd q τ w ∧ u' ∈ lsT q I τ w := by
  simp only [ls, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨τ, hτ, h⟩
    split_ifs at h with hu
    · exact ⟨τ, hτ, _, hu, h⟩
    · simp at h
  · rintro ⟨τ, hτ, w, rfl, h⟩
    exact ⟨τ, hτ, by simpa [drop_nd] using h⟩

private theorem ls_nd (I : LonelyInstance) {τ : ℕ} (hτ : τ < q + 2) (w u : List Bool) :
    u ∈ ls q I (nd q τ w) ↔ u ∈ lsT q I τ w := by
  rw [mem_ls]
  refine ⟨fun ⟨τ', hτ', w', he, h⟩ => ?_, fun h => ⟨τ, hτ, w, rfl, h⟩⟩
  obtain ⟨rfl, rfl⟩ := nd_inj hτ he
  exact h

-- The vertex with the bits `w` is in the set of the node with tag `τ` and payload `x`.
private def Nb (q : ℕ) (I : LonelyInstance) (w : List Bool) (τ : ℕ) (x : List Bool) : Prop :=
  (τ = 1 ∧ w ∈ I.2.2 ∧ x = w.map fun _ => false) ∨
    (τ = 2 ∧ Cov q I.1.length I.2.1 w ∧ x ∈ orbit q I.2.1 w ∧ minB q I.2.1 x = true) ∨
    (3 ≤ τ ∧ τ < q + 2 ∧ x = set0 q 0 w)

private theorem mem_sets {I : LonelyInstance} {w u : List Bool} :
    u ∈ sets q I w ↔ ∃ τ x, u = nd q τ x ∧ Nb q I w τ x := by
  simp only [sets, Nb, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (h | ⟨x, hx, rfl⟩ | ⟨c, hc, rfl⟩)
    · split_ifs at h with hw
      · exact ⟨1, _, List.mem_singleton.1 h, Or.inl ⟨rfl, hw, rfl⟩⟩
      · simp at h
    · split_ifs at hx with hc
      · exact ⟨2, x, rfl, Or.inr (Or.inl ⟨rfl, covB_iff.1 hc, List.mem_filter.1 hx⟩)⟩
      · simp at hx
    · exact ⟨3 + c, _, rfl, Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)⟩
  · rintro ⟨τ, x, rfl, ⟨rfl, hw, rfl⟩ | ⟨rfl, hc, hx⟩ | ⟨h3, h4, rfl⟩⟩
    · exact Or.inl (by simp [hw])
    · exact Or.inr (Or.inl ⟨x, by simpa [covB_iff.2 hc] using hx, rfl⟩)
    · exact Or.inr (Or.inr ⟨τ - 3, by omega, by rw [Nat.add_sub_cancel' h3]⟩)

private theorem mem_members {I : LonelyInstance} (hq : 2 ≤ q) (hn : 0 < I.1.length)
    (hS : ∀ s ∈ I.2.2, okB q I.1.length s = true) {τ : ℕ} (h0 : τ ≠ 0) (hτ : τ < q + 2)
    {x w : List Bool} (hx : x.length = I.1.length * Nat.clog 2 q) :
    w ∈ members q I τ x ↔ okB q I.1.length w = true ∧ Nb q I w τ x := by
  unfold members Nb
  by_cases h1 : τ = 1
  · subst h1
    have hz : okB q I.1.length w = true →
        ((x = w.map fun _ => false) ↔ x = x.map fun _ => false) := fun hw => by
      simp [List.map_const', okB_length hw, hx]
    simp only [↓reduceIte, List.mem_ite_nil_right, true_and, OfNat.one_ne_ofNat, false_and,
      or_false, Nat.not_ofNat_le_one]
    exact ⟨fun ⟨h, hw⟩ => ⟨hS w hw, hw, (hz (hS w hw)).2 h⟩,
      fun ⟨hw, hw', h⟩ => ⟨(hz hw).1 h, hw'⟩⟩
  by_cases h2 : τ = 2
  · subst h2
    simp only [↓reduceIte, OfNat.ofNat_ne_one, List.mem_ite_nil_right, Bool.and_eq_true, covB_iff,
      true_and, false_and, false_or, Nat.reduceLeDiff, or_false]
    constructor
    · rintro ⟨⟨hc, hm⟩, hw⟩
      exact ⟨hc.1 w hw, hc.of_mem hq hw, (hc.mem_orbit_iff hq hw).2 (hc.self_mem hq), hm⟩
    · rintro ⟨-, hc, hx, hm⟩
      exact ⟨⟨hc.of_mem hq hx, hm⟩, (hc.mem_orbit_iff hq hx).2 (hc.self_mem hq)⟩
  have h3 : 3 ≤ τ := by omega
  simp only [h1, h2, ↓reduceIte, List.mem_ite_nil_right, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_map, false_and, false_or, h3, hτ, true_and]
  constructor
  · rintro ⟨⟨hok, hx0⟩, d, hd, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_digits.1 hd
    rw [← set0_eq ha]
    exact ⟨okB_set0 hn ha hok, by rw [set0_set0 ha, hx0]⟩
  · rintro ⟨hw, rfl⟩
    have hq0 : 0 < q := by omega
    obtain ⟨a, ha, ha'⟩ := exists_set0 hn hw
    exact ⟨⟨okB_set0 hn hq0 hw, set0_set0 hq0 _ _⟩, blk q a, mem_digits.2 ⟨a, ha, rfl⟩, by
      rw [drop_set0 hq0, ← set0_eq ha, ha']⟩

-- Neighbours list each other, on opposite sides.
private theorem ls_symm {I : LonelyInstance} (hq : 2 ≤ q) (hn : 0 < I.1.length)
    (hS : ∀ s ∈ I.2.2, okB q I.1.length s = true) {u u' : List Bool}
    (hu : u.length = q + 3 + I.1.length * Nat.clog 2 q) (h : u' ∈ ls q I u) :
    u'.length = q + 3 + I.1.length * Nat.clog 2 q ∧ u'.headD false ≠ u.headD false ∧
      u ∈ ls q I u' := by
  obtain ⟨τ, hτ, w, rfl, h'⟩ := mem_ls.1 h
  clear h
  have hw : w.length = I.1.length * Nat.clog 2 q := by
    rw [length_nd] at hu
    omega
  unfold lsT at h'
  by_cases h0 : τ = 0
  · subst h0
    simp only [↓reduceIte, List.mem_ite_nil_right, mem_sets] at h'
    obtain ⟨hok, τ', x, rfl, hx⟩ := h'
    have hx' : τ' ≠ 0 ∧ τ' < q + 2 ∧ x.length = I.1.length * Nat.clog 2 q := by
      rcases hx with ⟨rfl, -, rfl⟩ | ⟨rfl, hc, hx, -⟩ | ⟨h3, h4, rfl⟩
      · exact ⟨by omega, by omega, by rw [List.length_map, hw]⟩
      · exact ⟨by omega, by omega, okB_length (hc.1 x hx)⟩
      · exact ⟨by omega, h4, okB_length (okB_set0 hn (by omega) hok)⟩
    refine ⟨by rw [length_nd, hx'.2.2], by simp [nd, hx'.1], ?_⟩
    rw [ls_nd I hx'.2.1, lsT, ite_eq_right hx'.1, List.mem_map]
    exact ⟨w, (mem_members hq hn hS hx'.1 hx'.2.1 hx'.2.2).2 ⟨hok, hx⟩, rfl⟩
  · rw [ite_eq_right h0, List.mem_map] at h'
    obtain ⟨w', h, rfl⟩ := h'
    obtain ⟨hok, hx⟩ := (mem_members hq hn hS h0 hτ hw).1 h
    refine ⟨by rw [length_nd, okB_length hok], by simp [nd, h0], ?_⟩
    rw [ls_nd I (by omega), lsT, ite_eq_left rfl, ite_eq_left hok, mem_sets]
    exact ⟨τ, w, rfl, hx⟩

private theorem card_map_nd {τ : ℕ} (hτ : τ < q + 2) {l : List (List Bool)} (hl : l.Nodup) :
    (l.map (nd q τ)).toFinset.card = l.length := by
  rw [List.toFinset_card_of_nodup (hl.map fun x y h => (nd_inj hτ h).2), List.length_map]

open Classical in
-- The degree of a vertex of the instance.
private theorem card_ls_left {I : LonelyInstance} (hq : 2 ≤ q) {w : List Bool}
    (hok : okB q I.1.length w = true) : (ls q I (nd q 0 w)).toFinset.card =
      (if w ∈ I.2.2 then 1 else 0) + ((if Cov q I.1.length I.2.1 w then 1 else 0) + (q - 1)) := by
  have e : (ls q I (nd q 0 w)).toFinset = (sets q I w).toFinset := by
    ext u
    rw [List.mem_toFinset, List.mem_toFinset, ls_nd I (by omega), lsT, ite_eq_left rfl,
      ite_eq_left hok]
  rw [e, sets, List.toFinset_append, List.toFinset_append, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint]
  · congr 1
    · split_ifs <;> simp
    congr 1
    · rw [card_map_nd (by omega)]
      · split_ifs with h1 h2 h2
        · obtain ⟨m, hm⟩ := h2.exists_min hq
          exact ((List.perm_ext_iff_of_nodup (h2.2.1.filter _) (List.nodup_singleton m)).2
            fun x => by rw [List.mem_filter, hm, List.mem_singleton]).length_eq
        · exact absurd (covB_iff.1 h1) h2
        · exact absurd (covB_iff.2 h2) h1
        · rfl
      · split_ifs with h1
        · exact (covB_iff.1 h1).2.1.filter _
        · exact List.nodup_nil
    · rw [List.toFinset_card_of_nodup, List.length_map, List.length_range]
      refine List.nodup_range.map_on fun c hc c' _ h => ?_
      have := (nd_inj (by have := List.mem_range.1 hc; omega) h).1
      omega
  · rw [Finset.disjoint_left]
    intro u hu hu'
    rw [List.mem_toFinset, List.mem_map] at hu hu'
    obtain ⟨x, -, rfl⟩ := hu
    obtain ⟨c, -, h⟩ := hu'
    have := (nd_inj (by omega) h.symm).1
    omega
  · rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_map] at hu hu'
    split_ifs at hu with hw
    · obtain rfl := List.mem_singleton.1 hu
      rcases hu' with ⟨x, -, h⟩ | ⟨c, -, h⟩ <;>
        · have := (nd_inj (by omega) h.symm).1
          omega
    · simp at hu

-- The degree of the node that is adjacent to the designated vertices.
private theorem card_ls_star {I : LonelyInstance} (m : ℕ) :
    (ls q I (nd q 1 (List.replicate m false))).toFinset.card = I.2.2.toFinset.card := by
  rw [← Finset.card_image_of_injective I.2.2.toFinset
    (f := nd q 0) fun x y h => (nd_inj (by omega) h).2]
  congr 1
  ext x
  rw [List.mem_toFinset, ls_nd I (by omega)]
  simp [lsT, members]

-- The other degrees are multiples of `q`.
private theorem dvd_card_ls {I : LonelyInstance} {u : List Bool}
    (h0 : ∀ w, okB q I.1.length w = true → u ≠ nd q 0 w)
    (h1 : ∀ m, u ≠ nd q 1 (List.replicate m false)) : q ∣ (ls q I u).toFinset.card := by
  by_cases hne : ls q I u = []
  · simp [hne]
  obtain ⟨u', hu'⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨τ, hτ, x, rfl, h⟩ := mem_ls.1 hu'
  have e : (ls q I (nd q τ x)).toFinset = (lsT q I τ x).toFinset := by
    ext
    rw [List.mem_toFinset, List.mem_toFinset, ls_nd I hτ]
  rw [e]
  unfold lsT at h ⊢
  by_cases e0 : τ = 0
  · subst e0
    simp only [↓reduceIte, List.mem_ite_nil_right] at h
    exact absurd rfl (h0 x h.1)
  rw [ite_eq_right e0] at h ⊢
  unfold members at h ⊢
  by_cases e1 : τ = 1
  · subst e1
    by_cases hx : x = x.map fun _ => false
    · rw [List.map_const'] at hx
      exact absurd (by rw [← hx]) (h1 x.length)
    · rw [ite_eq_left rfl, ite_eq_right hx]
      simp
  by_cases e2 : τ = 2
  · subst e2
    simp only [↓reduceIte, OfNat.ofNat_ne_one]
    split_ifs with hc
    · rw [Bool.and_eq_true, covB_iff] at hc
      rw [card_map_nd (by omega) hc.1.2.1]
      simp [orbit]
    · simp
  · simp only [e1, e2, ↓reduceIte]
    split_ifs with hc
    · rw [card_map_nd (by omega) ((nodup_digits q).map_on fun d hd d' hd' h => ?_)]
      · simp [digits]
      · obtain ⟨a, -, rfl⟩ := mem_digits.1 hd
        obtain ⟨a', -, rfl⟩ := mem_digits.1 hd'
        exact (List.append_inj h (by simp [length_blk])).1
    · simp

/-! ### LONELY_q reduces to BIPARTITE_q -/

@[local fun_prop]
private theorem polyNd {τ : α → ℕ} {w : α → List Bool} (hτ : PolyRaw τ) (hw : PolyRaw w) :
    PolyRaw fun a => nd q (τ a) (w a) := by
  unfold nd
  fun_prop

private theorem polyLs (q : ℕ) :
    PolyRaw fun a : LonelyInstance × List Bool => ls q a.1 a.2 := by
  unfold ls lsT sets members set0
  fun_prop

-- A list as long as the list of nodes that the new circuit lists.
private def lsK (q : ℕ) (I : LonelyInstance) : List Bool :=
  (List.replicate (q + 2) true).flatMap fun _ =>
    List.replicate (2 * q + 1) true ++ I.2.2.map fun _ => true

-- The neighbours of a node, then the node itself, up to a fixed number of entries.
private def lsPad (q : ℕ) (I : LonelyInstance) (u : List Bool) : List (List Bool) :=
  (ls q I u ++ (lsK q I).map fun _ => u).take (lsK q I).length

private theorem length_ls_le (I : LonelyInstance) (u : List Bool) :
    (ls q I u).length ≤ (lsK q I).length := by
  have h : ∀ τ w, (lsT q I τ w).length ≤ 2 * q + 1 + I.2.2.length := fun τ w => by
    have := (orbit q I.2.1 w).length_filter_le (minB q I.2.1)
    unfold lsT sets members
    split_ifs <;> simp [orbit, digits] at this ⊢ <;> omega
  rw [ls, lsK, List.length_flatMap, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 * q + 1 + I.2.2.length) fun m hm => ?_).trans (by simp)
  obtain ⟨τ, -, rfl⟩ := List.mem_map.1 hm
  split_ifs
  · exact h _ _
  · simp

private theorem mem_lsPad {I : LonelyInstance} {u u' : List Bool} (hne : u' ≠ u) :
    u' ∈ lsPad q I u ↔ u' ∈ ls q I u := by
  rw [lsPad, List.take_append, List.take_of_length_le (length_ls_le I u), List.mem_append]
  refine ⟨fun h => h.resolve_right fun h' => hne ?_, Or.inl⟩
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_take h')
  rfl

-- `LonelyValid` as a Boolean.
private def validB (q : ℕ) (I : LonelyInstance) : Bool :=
  decide (0 < I.1.length) && I.2.2.all (okB q I.1.length) &&
    (decide (0 < I.2.2.dedup.length) && decide (I.2.2.dedup.length < q))

private theorem validB_iff (I : LonelyInstance) : validB q I = true ↔ LonelyValid q I := by
  simp only [validB, LonelyValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, okB_iff,
    List.card_toFinset, and_assoc]
  exact and_congr_right fun _ => and_congr_right fun _ => by omega

private theorem polyDecode_lonely {β : Type} [BitstringEncoding β] {g : LonelyInstance → β}
    (hg : PolyRaw g) (d : β) :
    IsPolyTime fun x : List Bool => (bitDecode (α := LonelyInstance) x).elim d g :=
  PolyRaw.decodeElim (polyCanonical_prod (polyCanonical_list polyCanonical_bool) (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      polyCanonical_nat polyCanonical_nat))) (polyCanonical_list (polyCanonical_list
        polyCanonical_bool)))) (by
    open FrameLoop in
    exact polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        polyDecodable_nat polyDecodable_nat))) (polyDecodable_list (polyDecodable_list
          polyDecodable_bool)))) hg d

private theorem lonelyMod_red (hq : 2 ≤ q) :
    ∃ A : List Bool → List Bool, ∃ B : List Bool × List Bool → List Bool,
      IsPolyTime A ∧ IsPolyTime B ∧
        ∀ x y', bipartiteMod q (A x) y' = true → lonelyMod q x (B (x, y')) = true := by
  classical
  have hK : PolyRaw (lsK q) := by
    unfold lsK
    fun_prop
  -- The designated node.
  let s : LonelyInstance → List Bool := fun I =>
    nd q 1 (I.1.flatMap fun _ => List.replicate (Nat.clog 2 q) false)
  have hs : PolyRaw s := by fun_prop
  have hsz : ∀ I, s I = nd q 1 (List.replicate (I.1.length * Nat.clog 2 q) false) := fun I => by
    simp only [s]
    induction I.1 with
    | nil => simp
    | cons b l ih =>
      rw [List.flatMap_cons, (nd_inj (by omega) ih).2, List.length_cons, Nat.succ_mul,
        Nat.add_comm, List.replicate_add]
  have hpad : PolyRaw fun p : LonelyInstance × List Bool => (lsPad q p.1 p.2).flatten := by
    have := polyLs q
    unfold lsPad
    fun_prop
  obtain ⟨G, hG, hGe⟩ := UniformCircuits.exists_polyRaw_circuit hpad hs
    (r := fun I => (lsK q I).flatMap fun _ => s I) (by fun_prop)
  have hA : PolyRaw fun I : LonelyInstance =>
      bitEncode ((s I, (lsK q I).length, G I) : BipartiteInstance) :=
    .comp (f := fun I => ((s I, (lsK q I).length, G I) : BipartiteInstance)) (by fun_prop)
      ⟨_, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  have hV : PolyRaw (validB q) := by
    unfold validB
    fun_prop
  have hV : PolyRaw fun p : List Bool × List Bool =>
      (bitDecode (α := LonelyInstance) p.1).elim false (validB q) :=
    .comp .fst (.of_bits (polyDecode_lonely hV _))
  refine ⟨_, fun p => if (bitDecode (α := LonelyInstance) p.1).elim false (validB q) = true then
      p.2.drop (q + 3) else [], polyDecode_lonely hA [],
    (PolyRaw.ite_comp (.decide_eq hV (.const true)) (by fun_prop) .nil).isPolyTime,
    fun x y' h => ?_⟩
  rcases hx : bitDecode (α := LonelyInstance) x with _ | I
  · simp [lonelyMod, hx]
  by_cases hval : LonelyValid q I
  swap
  · simp [lonelyMod, hx, hval, mt (validB_iff I).1 hval]
  obtain ⟨hn, hS, ht1, htq⟩ := id hval
  replace hn : 0 < I.1.length := hn
  replace hS : ∀ s ∈ I.2.2, okB q I.1.length s = true := fun s hs => okB_iff.2 (hS s hs)
  simp only [hx, Option.elim_some, bipartiteMod, bitDecode_bitEncode, decide_eq_true_eq] at h
  obtain ⟨v, rfl, hv⟩ := h
  -- The nodes listed by the circuit.
  have hsl : (s I).length = q + 3 + I.1.length * Nat.clog 2 q := by
    rw [hsz, length_nd, List.length_replicate]
  have hlen : ∀ u : List Bool, u.length = (s I).length → ∀ u' ∈ lsPad q I u,
      u'.length = u.length := fun u hu u' hu' => by
    by_cases hne : u' = u
    · rw [hne]
    · rw [mem_lsPad hne] at hu'
      rw [(ls_symm hq hn hS (hu.trans hsl) hu').1, hu, hsl]
  have hcard : ∀ u, (lsPad q I u).length = (lsK q I).length := fun u => by simp [lsPad]
  have hlist : ∀ u : List Bool, u.length = (s I).length →
      listedNodes (G I) (lsK q I).length u = lsPad q I u := fun u hu =>
    listedNodes_of_eval (hGe I u hu (by
      rw [List.length_flatten, List.map_congr_left (hlen u hu), List.length_flatMap]
      simp [hcard, hu])) (hlen u hu) (hcard u)
  have hdeg := bipartite_degree (C := G I) (k := (lsK q I).length) (ls := ls q I)
    (N := (s I).length) (fun u hu u' => by
      constructor
      · intro h
        obtain ⟨h1, h2, h3⟩ := ls_symm hq hn hS (hu.trans hsl) h
        have hne : u' ≠ u := fun he => h2 (by rw [he])
        have hu' := h1.trans hsl.symm
        exact ⟨hu', h2, by rwa [hlist u' hu', mem_lsPad hne.symm],
          by rwa [hlist u hu, mem_lsPad hne]⟩
      · rintro ⟨-, h2, -, h4⟩
        rwa [hlist u hu, mem_lsPad fun he => h2 (by rw [he])] at h4) v
  rw [hdeg] at hv
  -- The designated node is no solution, since it has between `1` and `q - 1` neighbours.
  rcases hv with ⟨hv, h0⟩ | ⟨hv, h0⟩
  · rw [hv, hsz, card_ls_star, Nat.modEq_zero_iff_dvd] at h0
    exact absurd (Nat.le_of_dvd ht1 h0) (by omega)
  rw [Nat.modEq_zero_iff_dvd] at h0
  -- So the solution is a vertex.
  obtain ⟨w, hw, hvw⟩ : ∃ w, okB q I.1.length w = true ∧ List.ofFn v = nd q 0 w := by
    by_contra hne
    push Not at hne
    refine h0 (dvd_card_ls hne fun m hm => hv ?_)
    have hvl : (List.ofFn v).length = q + 3 + I.1.length * Nat.clog 2 q := by simp [hsl]
    have := (congrArg List.length hm).symm.trans hvl
    rw [length_nd, List.length_replicate] at this
    rw [hm, hsz, show m = I.1.length * Nat.clog 2 q by omega]
  rw [hvw, card_ls_left hq hw] at h0
  obtain ⟨u, rfl⟩ := okB_iff.1 hw
  simp only [lonelyMod, hx, hval, ↓reduceIte, decide_eq_true_eq, Option.elim_some,
    (validB_iff I).2 hval, hvw, drop_nd, lonelyDegree_eq hq]
  refine ⟨u, rfl, ?_⟩
  have h1 : q ∣ 1 + (q - 1) := ⟨1, by omega⟩
  by_cases h2 : lonelyBits q u ∈ I.2.2 <;> by_cases h3 : Cov q I.1.length I.2.1 (lonelyBits q u) <;>
    simp_all

/-! ### Neighbours in a BIPARTITE_q instance -/

section Neighbours

variable {k : ℕ} {C : List (ℕ × ℕ × ℕ)} {w u v : List Bool}

-- The nodes that a circuit lists, without those past the end of its gate values.
private def lnk (k : ℕ) (C : List (ℕ × ℕ × ℕ)) (w : List Bool) : List (List Bool) :=
  ((List.range C.length).filter fun i => decide (i < k)).map fun i =>
    (((EvalCircuit w C).drop ((EvalCircuit w C).length - k * w.length)).drop
      (i * w.length)).take w.length

private theorem mem_lnk (hu : u.length = w.length) (hw : 0 < w.length) :
    u ∈ lnk k C w ↔ u ∈ listedNodes C k w := by
  simp only [lnk, listedNodes, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  refine ⟨fun ⟨i, ⟨_, h2⟩, h⟩ => ⟨i, h2, h⟩, fun ⟨i, h2, h⟩ =>
    ⟨i, ⟨Nat.lt_of_not_le fun hi => ?_, h2⟩, h⟩⟩
  have h1 : (EvalCircuit w C).length = C.length := length_evalCircuit w C
  have h3 : C.length ≤ i * w.length := hi.trans (Nat.le_mul_of_pos_right i hw)
  rw [List.drop_eq_nil_of_le (by rw [List.length_drop, h1]; omega), List.take_nil] at h
  rw [← h, List.length_nil] at hu
  omega

-- The distinct neighbours of a node.
private def nbs (k : ℕ) (C : List (ℕ × ℕ × ℕ)) (w : List Bool) : List (List Bool) :=
  ((lnk k C w).filter fun u => decide (u.length = w.length) &&
    !decide (u.headD false = w.headD false) && decide (w ∈ lnk k C u)).dedup

private theorem nodup_nbs (w : List Bool) : (nbs k C w).Nodup := List.nodup_dedup _

private theorem mem_nbs : u ∈ nbs k C w ↔ u.length = w.length ∧
    u.headD false ≠ w.headD false ∧ w ∈ listedNodes C k u ∧ u ∈ listedNodes C k w := by
  have hw : u.length = w.length → u.headD false ≠ w.headD false → 0 < w.length := fun h h' => by
    rcases w with _ | ⟨b, w⟩
    · exact absurd (by rw [List.length_eq_zero_iff.1 h]) h'
    · simp
  simp only [nbs, List.mem_dedup, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    have := hw h2 h3
    exact ⟨h2, h3, (mem_lnk h2.symm (by omega)).1 h4, (mem_lnk h2 this).1 h1⟩
  · rintro ⟨h2, h3, h4, h1⟩
    have := hw h2 h3
    exact ⟨(mem_lnk h2 this).2 h1, ⟨h2, h3⟩, (mem_lnk h2.symm (by omega)).2 h4⟩

private theorem length_nbs_le (w : List Bool) : (nbs k C w).length ≤ C.length := by
  refine (List.dedup_sublist _).length_le.trans ((List.length_filter_le _ _).trans ?_)
  rw [lnk, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

-- The degrees of a BIPARTITE_q instance.
private theorem degree_eq {N : ℕ} (v : Fin N → Bool)
    [Fintype ((bipartiteGraph C k N).neighborSet v)] :
    (bipartiteGraph C k N).degree v = (nbs k C (List.ofFn v)).length := by
  rw [bipartite_degree (ls := nbs k C) (fun u hu u' => by rw [mem_nbs, hu]) v,
    List.toFinset_card_of_nodup (nodup_nbs _)]

-- The other end `u` of the edge number `j` at `v`.
private theorem nbs_partner {j : ℕ} (hj : j < (nbs k C v).length)
    (hu : (nbs k C v).getD j [] = u) :
    u.length = v.length ∧ u.headD false = !v.headD false ∧
      (nbs k C u).idxOf v < (nbs k C u).length ∧
        (nbs k C u).getD ((nbs k C u).idxOf v) [] = v ∧ (nbs k C v).idxOf u = j := by
  rw [List.getD_eq_getElem _ _ hj] at hu
  subst hu
  have h1 := mem_nbs.1 (List.getElem_mem hj)
  have h2 : v ∈ nbs k C (nbs k C v)[j] := mem_nbs.2 ⟨h1.1.symm, h1.2.1.symm, h1.2.2.2, h1.2.2.1⟩
  have h3 := List.idxOf_lt_length_iff.2 h2
  refine ⟨h1.1, ?_, h3, ?_, (nodup_nbs v).idxOf_getElem j hj⟩
  · have := h1.2.1
    revert this
    cases (nbs k C v)[j].headD false <;> cases v.headD false <;> simp
  · rw [List.getD_eq_getElem _ _ h3, List.getElem_idxOf]

end Neighbours

/-! ### The cycles -/

-- Every node has slots `0, 1, 2, …`, cut into blocks of `q` consecutive ones, and its edges fill
-- the first slots. The slots of all nodes are the vertices of the LONELY_q instance, and they are
-- cut into cycles of `q` slots as follows.
-- * At a node with first bit `0`, the blocks filled with edges are cycles.
-- * At a node with first bit `1`, the blocks without edges are cycles.
-- * For each block of a node with first bit `0`, its slots without an edge and, for its slots with
--   an edge, the slots of the same edges at their other ends form a cycle.
-- What remains is, at a node of degree `d`, the last `d % q` slots with an edge if the first bit is
-- `0`, and, unless `q ∣ d`, the first `q - d % q` slots without an edge if it is `1`.

section Cycles

variable (q) (k : ℕ) (C : List (ℕ × ℕ × ℕ))

-- Slot `j` of the node `w`: its position in its block, the node, and the block.
private def slot (w : List Bool) (j : ℕ) : ℕ × List Bool × ℕ := (j % q, w, j / q)

-- Slot `j` of `v` or, if it holds an edge, the slot of the same edge at the other end.
private def phi (v : List Bool) (j : ℕ) : ℕ × List Bool × ℕ :=
  if j < (nbs k C v).length then
    slot q ((nbs k C v).getD j []) ((nbs k C ((nbs k C v).getD j [])).idxOf v)
  else slot q v j

-- The slot after a slot on its cycle.
private def nextT (t : ℕ × List Bool × ℕ) : ℕ × List Bool × ℕ :=
  if t.2.1.headD false = true then
    if t.2.2 * q < (nbs k C t.2.1).length then
      if t.2.2 * q + t.1 < (nbs k C t.2.1).length then
        phi q k C ((nbs k C t.2.1).getD (t.2.2 * q + t.1) [])
          ((nbs k C ((nbs k C t.2.1).getD (t.2.2 * q + t.1) [])).idxOf t.2.1 / q * q +
            ((nbs k C ((nbs k C t.2.1).getD (t.2.2 * q + t.1) [])).idxOf t.2.1 % q + 1) % q)
      else t
    else ((t.1 + 1) % q, t.2.1, t.2.2)
  else
    if (nbs k C t.2.1).length < (t.2.2 + 1) * q then
      if t.2.2 * q + t.1 < (nbs k C t.2.1).length then t
      else phi q k C t.2.1 (t.2.2 * q + (t.1 + 1) % q)
    else ((t.1 + 1) % q, t.2.1, t.2.2)

-- The slots that remain.
private def Alone (t : ℕ × List Bool × ℕ) : Prop :=
  t.2.2 = (nbs k C t.2.1).length / q ∧ (nbs k C t.2.1).length % q ≠ 0 ∧
    if t.2.1.headD false = true then (nbs k C t.2.1).length % q ≤ t.1
    else t.1 < (nbs k C t.2.1).length % q

-- The slots that are vertices.
private def Slot (N : ℕ) (t : ℕ × List Bool × ℕ) : Prop :=
  t.1 < q ∧ t.2.1.length = N ∧ t.2.2 ≤ C.length

variable {q k C}

private theorem slot_inj {w w' : List Bool} {j j' : ℕ} (h : slot q w j = slot q w' j') :
    w = w' ∧ j = j' := by
  simp only [slot, Prod.mk.injEq] at h
  refine ⟨h.2.1, ?_⟩
  rw [← Nat.div_add_mod j q, ← Nat.div_add_mod j' q, h.1, h.2.2]

private theorem slot_eq {w : List Bool} {g r : ℕ} (hr : r < q) :
    slot q w (g * q + r) = (r, w, g) := by
  rw [slot, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

private theorem phi_slot {N : ℕ} {v : List Bool} (hv : v.length = N) {g r : ℕ} (hr : r < q)
    (hg : g ≤ C.length) : Slot q C N (phi q k C v (g * q + r)) := by
  unfold phi
  split_ifs with hj
  · obtain ⟨h1, -, h3, -, -⟩ := nbs_partner hj rfl
    exact ⟨Nat.mod_lt _ (by omega), h1.trans hv,
      (Nat.div_le_self _ _).trans (h3.le.trans (length_nbs_le _))⟩
  · rw [slot_eq hr]
    exact ⟨hr, hv, hg⟩

private theorem nextT_phi {v : List Bool} (hv : v.headD false = false) {g r : ℕ} (hr : r < q) :
    nextT q k C (phi q k C v (g * q + r)) = phi q k C v (g * q + (r + 1) % q) := by
  have hsl := Prod.mk.inj (slot_eq (w := v) (g := g) hr)
  have e1 : (g * q + r) % q = r := hsl.1
  have e2 : (g * q + r) / q = g := (Prod.mk.inj hsl.2).2
  by_cases hj : g * q + r < (nbs k C v).length
  · obtain ⟨-, h2, h3, h4, h5⟩ := nbs_partner hj rfl
    rw [phi, ite_eq_left hj]
    revert h2 h3 h4 h5
    generalize (nbs k C v).getD (g * q + r) [] = u
    intro h2 h3 h4 h5
    have e3 : (nbs k C u).idxOf v / q * q + (nbs k C u).idxOf v % q = (nbs k C u).idxOf v :=
      Nat.div_add_mod' _ _
    unfold nextT slot
    simp only [h2, hv, Bool.not_false, ↓reduceIte, e3, h4, h5, e1, e2, h3]
    rw [ite_eq_left (by omega)]
  · rw [phi, ite_eq_right hj, slot_eq hr]
    unfold nextT
    simp only [hv, Bool.false_eq_true, ↓reduceIte, hj]
    rw [ite_eq_left (by rw [Nat.succ_mul]; omega)]

private theorem phi_inj {v : List Bool} {j j' : ℕ} (h : phi q k C v j = phi q k C v j') :
    j = j' := by
  have hne : ∀ j < (nbs k C v).length, (nbs k C v).getD j [] ≠ v := fun j hj he => by
    simpa using (nbs_partner hj he).2.1
  unfold phi at h
  split_ifs at h with h1 h2 h2
  · have h3 := (slot_inj h).1
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at h3
    exact (nodup_nbs v).getElem_inj_iff.1 h3
  · exact absurd (slot_inj h).1 (hne _ h1)
  · exact absurd (slot_inj h).1.symm (hne _ h2)
  · exact (slot_inj h).2

-- A slot that does not remain lies on a cycle of `q` slots.
private theorem exists_cycle {N : ℕ} {t : ℕ × List Bool × ℕ} (ht : Slot q C N t)
    (h : ¬ Alone q k C t) : ∃ e : ℕ → ℕ × List Bool × ℕ, (∃ r < q, e r = t) ∧
      (∀ r < q, nextT q k C (e r) = e ((r + 1) % q)) ∧
        (∀ r < q, ∀ r' < q, e r = e r' → r = r') ∧ ∀ r < q, Slot q C N (e r) := by
  obtain ⟨p, w, g⟩ := t
  obtain ⟨hp, hw, hg⟩ := ht
  simp only at hp hw hg
  have hself : (∀ r < q, nextT q k C (r, w, g) = ((r + 1) % q, w, g)) →
      ∃ e : ℕ → ℕ × List Bool × ℕ, (∃ r < q, e r = (p, w, g)) ∧
        (∀ r < q, nextT q k C (e r) = e ((r + 1) % q)) ∧
          (∀ r < q, ∀ r' < q, e r = e r' → r = r') ∧ ∀ r < q, Slot q C N (e r) := fun hn =>
    ⟨fun r => (r, w, g), ⟨p, hp, rfl⟩, hn, fun r _ r' _ hr => congrArg Prod.fst hr,
      fun r hr => ⟨hr, hw, hg⟩⟩
  have hdm := Nat.div_add_mod' (nbs k C w).length q
  have hml := Nat.mod_lt (nbs k C w).length (show 0 < q by omega)
  have hsm : (g + 1) * q = g * q + q := Nat.succ_mul g q
  have hal : g * q < (nbs k C w).length → (nbs k C w).length < (g + 1) * q →
      g = (nbs k C w).length / q ∧ (nbs k C w).length % q ≠ 0 ∧
        (nbs k C w).length = g * q + (nbs k C w).length % q := fun h1 h2 => by
    have hgd : (nbs k C w).length / q = g := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hgd] at hdm
    exact ⟨hgd.symm, by omega, hdm.symm⟩
  cases hs : w.headD false
  · by_cases h1 : (nbs k C w).length < (g + 1) * q
    · by_cases h2 : g * q + p < (nbs k C w).length
      · obtain ⟨h3, h4, h5⟩ := hal (by omega) h1
        exact absurd ⟨h3, h4, by simp only [hs, Bool.false_eq_true, ↓reduceIte]; omega⟩ h
      · exact ⟨fun r => phi q k C w (g * q + r),
          ⟨p, hp, by simp only [phi, ite_eq_right h2, slot_eq hp]⟩,
          fun r hr => nextT_phi hs hr, fun r _ r' _ hr => by have := phi_inj hr; omega,
          fun r hr => phi_slot hw hr hg⟩
    · refine hself fun r _ => ?_
      unfold nextT
      simp only [hs, Bool.false_eq_true, h1, ↓reduceIte]
  · by_cases h1 : g * q < (nbs k C w).length
    · by_cases h2 : g * q + p < (nbs k C w).length
      · obtain ⟨h4, h5, h6, h7, h8⟩ := nbs_partner h2 rfl
        revert h4 h5 h6 h7 h8
        generalize (nbs k C w).getD (g * q + p) [] = v
        intro h4 h5 h6 h7 h8
        refine ⟨fun r => phi q k C v ((nbs k C v).idxOf w / q * q + r),
          ⟨(nbs k C v).idxOf w % q, Nat.mod_lt _ (by omega), ?_⟩,
          fun r hr => nextT_phi (by rw [h5, hs]; rfl) hr,
          fun r _ r' _ hr => by have := phi_inj hr; omega,
          fun r hr => phi_slot (h4.trans hw) hr
            ((Nat.div_le_self _ _).trans (h6.le.trans (length_nbs_le v)))⟩
        simp only [Nat.div_add_mod', phi, ite_eq_left h6, h7, h8, slot_eq hp]
      · obtain ⟨h3, h4, h5⟩ := hal h1 (by omega)
        exact absurd ⟨h3, h4, by simp only [hs, ↓reduceIte]; omega⟩ h
    · refine hself fun r _ => ?_
      unfold nextT
      simp only [hs, h1, ↓reduceIte]

private theorem nextT_alone {t : ℕ × List Bool × ℕ} (hp : t.1 < q) (h : Alone q k C t) :
    nextT q k C t = t := by
  obtain ⟨p, w, g⟩ := t
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3 hp
  have hdm := Nat.div_add_mod' (nbs k C w).length q
  have hml := Nat.mod_lt (nbs k C w).length (show 0 < q by omega)
  rw [← h1] at hdm
  have hsm : (g + 1) * q = g * q + q := Nat.succ_mul g q
  unfold nextT
  cases hs : w.headD false <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at h3 ⊢
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega)]

end Cycles

/-! ### The vertices of the LONELY_q instance -/

section Codes

variable (q) (C : List (ℕ × ℕ × ℕ))

-- The digits of a node, one for each bit, and of the number of a block, in unary.
private def rst (w : List Bool) (g : ℕ) : List (List Bool) :=
  (w ++ (List.range C.length).map fun i => decide (i < g)).map fun c =>
    if c = true then blk q 1 else blk q 0

-- The bits of a slot.
private def code (t : ℕ × List Bool × ℕ) : List Bool :=
  ((digits q).getD t.1 [] :: rst q C t.2.1 t.2.2).flatten

-- The slot of a vertex, for nodes as long as `s`.
private def dec (s v : List Bool) : ℕ × List Bool × ℕ :=
  ((digits q).idxOf (v.take (Nat.clog 2 q)),
    (List.range s.length).map fun i => v.getD ((i + 1) * Nat.clog 2 q) false,
    ((List.range C.length).filter fun i =>
      v.getD ((s.length + i + 1) * Nat.clog 2 q) false).length)

variable {q C}

private theorem length_of_mem_rst {w : List Bool} {g : ℕ} {u : List Bool}
    (hu : u ∈ rst q C w g) : u.length = Nat.clog 2 q := by
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hu
  split_ifs <;> exact length_blk q _

private theorem getD_code (hq : 2 ≤ q) {d w : List Bool} (hd : d.length = Nat.clog 2 q)
    (g : ℕ) {i : ℕ} (hi : i < w.length + C.length) :
    (d :: rst q C w g).flatten.getD ((i + 1) * Nat.clog 2 q) false =
      (w ++ (List.range C.length).map fun i => decide (i < g)).getD i false := by
  have hb : 0 < Nat.clog 2 q := Nat.clog_pos (by norm_num) hq
  have hi' : i < (w ++ (List.range C.length).map fun i => decide (i < g)).length := by
    simpa using hi
  have hL : ∀ u ∈ d :: rst q C w g, u.length = Nat.clog 2 q := fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hd
    · exact length_of_mem_rst hu
  have h := congrArg (fun u => u.getD 0 false)
    (take_drop_flatten hL (i := i + 1) (by simpa [rst] using hi))
  simp only [List.getElem_cons_succ, rst, List.getElem_map] at h
  have h1 : (if (w ++ (List.range C.length).map fun i => decide (i < g))[i] = true then blk q 1
      else blk q 0).getD 0 false = (w ++ (List.range C.length).map fun i => decide (i < g))[i] := by
    obtain ⟨m, hm⟩ : ∃ m, Nat.clog 2 q = m + 1 := ⟨Nat.clog 2 q - 1, by omega⟩
    split_ifs with hc <;> simp [blk, hm, List.range_succ_eq_map, hc]
  rw [List.getD_eq_getElem _ _ hi', ← h1, ← h]
  simp [List.getD_eq_getElem?_getD, hb, rst]

private theorem length_filter_lt (r : ℕ) : ∀ n : ℕ,
    ((List.range n).filter fun i => decide (i < r)).length = min n r
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, length_filter_lt r n]
    by_cases h : n < r <;> simp [h] <;> omega

-- The digits after the first one determine the node and the block.
private theorem dec_snd (hq : 2 ≤ q) {d s w : List Bool} (hd : d.length = Nat.clog 2 q)
    (hw : w.length = s.length) {g : ℕ} (hg : g ≤ C.length) :
    (dec q C s (d :: rst q C w g).flatten).2 = (w, g) := by
  refine Prod.ext (List.ext_getElem (by simp [dec, hw]) fun i h1 h2 => ?_) ?_
  · replace h2 : i < w.length := h2
    simp only [dec, List.getElem_map, List.getElem_range]
    rw [getD_code hq hd g (by omega), List.getD_append _ _ _ _ h2, List.getD_eq_getElem _ _ h2]
  · simp only [dec]
    rw [List.filter_congr (q := fun i => decide (i < g)), length_filter_lt, Nat.min_eq_right hg]
    intro i hi
    rw [List.mem_range] at hi
    rw [getD_code hq hd g (by omega), List.getD_append_right _ _ _ _ (by omega), hw,
      Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp

private theorem dec_code (hq : 2 ≤ q) {s : List Bool} {t : ℕ × List Bool × ℕ}
    (ht : Slot q C s.length t) : dec q C s (code q C t) = t := by
  obtain ⟨h1, h2, h3⟩ := ht
  rw [code, getD_digits h1]
  refine Prod.ext ?_ (dec_snd hq (length_blk q _) h2 h3)
  simp only [dec, List.flatten_cons]
  rw [List.take_left' (length_blk q _), idxOf_digits h1]

private theorem okB_code {N : ℕ} {t : ℕ × List Bool × ℕ} (hq : 2 ≤ q) (ht : Slot q C N t) :
    okB q (1 + (N + C.length)) (code q C t) = true := by
  have hL : ∀ u ∈ (digits q).getD t.1 [] :: rst q C t.2.1 t.2.2, u ∈ digits q := fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact mem_digits.2 ⟨_, ht.1, (getD_digits ht.1).symm⟩
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hu
      split_ifs
      · exact mem_digits.2 ⟨1, by omega, rfl⟩
      · exact mem_digits.2 ⟨0, by omega, rfl⟩
  have hL' : ∀ u ∈ (digits q).getD t.1 [] :: rst q C t.2.1 t.2.2, u.length = Nat.clog 2 q :=
    fun u hu => by
      obtain ⟨a, -, rfl⟩ := mem_digits.1 (hL u hu)
      exact length_blk q a
  have hl : ((digits q).getD t.1 [] :: rst q C t.2.1 t.2.2).length = 1 + (N + C.length) := by
    simp only [rst, List.length_cons, List.length_map, List.length_append, List.length_range,
      ht.2.1]
    omega
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [code, List.length_flatten, List.map_congr_left hL', ← hl, List.map_const',
      List.sum_replicate, smul_eq_mul]
  · rw [code, take_drop_flatten hL' (hl ▸ hi)]
    exact hL _ (List.getElem_mem _)

end Codes

/-! ### The successor map of the LONELY_q instance -/

-- The map that the circuit of the LONELY_q instance computes: slots follow their cycles, and the
-- first digit of any other vertex goes around.
private def stepS (q : ℕ) (I : BipartiteInstance) (v : List Bool) : List Bool :=
  if code q I.2.2 (dec q I.2.2 I.1 v) = v then
    code q I.2.2 (nextT q I.2.1 I.2.2 (dec q I.2.2 I.1 v))
  else (digits q).getD (((dec q I.2.2 I.1 v).1 + 1) % q) [] ++ v.drop (Nat.clog 2 q)

private theorem cov_of_cycle (hq : 2 ≤ q) {m : ℕ} {D : List (ℕ × ℕ × ℕ)} {E : ℕ → List Bool}
    (h1 : ∀ r < q, nxt D (E r) = E ((r + 1) % q))
    (h2 : ∀ r < q, ∀ r' < q, E r = E r' → r = r') (h3 : ∀ r < q, okB q m (E r) = true) {r : ℕ}
    (hr : r < q) : Cov q m D (E r) := by
  have hq0 : 0 < q := by omega
  have hit : ∀ j, (nxt D)^[j] (E r) = E ((r + j) % q) := by
    intro j
    induction j with
    | zero => rw [Function.iterate_zero_apply, Nat.add_zero, Nat.mod_eq_of_lt hr]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, h1 _ (Nat.mod_lt _ hq0), Nat.mod_add_mod,
        Nat.add_assoc]
  refine ⟨fun x hx => ?_, List.nodup_range.map_on fun i hi j hj h => ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_orbit.1 hx
    rw [hit]
    exact h3 _ (Nat.mod_lt _ hq0)
  · rw [hit, hit] at h
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' r
      (h2 _ (Nat.mod_lt _ hq0) _ (Nat.mod_lt _ hq0) h)) (List.mem_range.1 hi) (List.mem_range.1 hj)
  · rw [hit, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

section Step

variable {I : BipartiteInstance}

private theorem dec_set0 {v : List Bool} (hv : Nat.clog 2 q ≤ v.length) {r : ℕ}
    (hr : r < q) : dec q I.2.2 I.1 (set0 q r v) = (r, (dec q I.2.2 I.1 v).2) := by
  have h : ∀ i, (set0 q r v).getD ((i + 1) * Nat.clog 2 q) false =
      v.getD ((i + 1) * Nat.clog 2 q) false := fun i => by
    conv_rhs => rw [← List.take_append_drop (Nat.clog 2 q) v]
    rw [set0_eq hr, Nat.succ_mul, List.getD_append_right _ _ _ _ (by rw [length_blk]; omega),
      List.getD_append_right _ _ _ _ (by rw [List.length_take]; omega), length_blk,
      List.length_take, Nat.min_eq_left hv]
  simp only [dec, h]
  rw [set0_eq hr, List.take_left' (length_blk q _), idxOf_digits hr]

private theorem slot_dec {v : List Bool}
    (hv : okB q (1 + (I.1.length + I.2.2.length)) v = true) :
    Slot q I.2.2 I.1.length (dec q I.2.2 I.1 v) := by
  obtain ⟨p, hp, hpv⟩ := exists_set0 (by omega) hv
  have hvl : Nat.clog 2 q ≤ v.length := by
    rw [okB_length hv, Nat.add_mul, one_mul]
    omega
  refine ⟨?_, by simp [dec], (List.length_filter_le _ _).trans (by simp)⟩
  rw [← hpv, dec_set0 hvl hp]
  exact hp

private theorem okB_stepS (hq : 2 ≤ q) {v : List Bool}
    (hv : okB q (1 + (I.1.length + I.2.2.length)) v = true) :
    okB q (1 + (I.1.length + I.2.2.length)) (stepS q I v) = true := by
  have ht := slot_dec hv
  unfold stepS
  split_ifs
  · refine okB_code hq ?_
    by_cases ha : Alone q I.2.1 I.2.2 (dec q I.2.2 I.1 v)
    · rwa [nextT_alone ht.1 ha]
    · obtain ⟨e, ⟨r, hr, he⟩, h1, -, h3⟩ := exists_cycle ht ha
      rw [← he, h1 r hr]
      exact h3 _ (Nat.mod_lt _ (by omega))
  · exact okB_set0 (by omega) (Nat.mod_lt _ (by omega)) hv

variable {D : List (ℕ × ℕ × ℕ)}
  (hD : ∀ v, okB q (1 + (I.1.length + I.2.2.length)) v = true → nxt D v = stepS q I v)

include hD

-- A vertex that is not the code of a slot lies on a hyperedge.
private theorem cov_of_ne (hq : 2 ≤ q) {v : List Bool}
    (hv : okB q (1 + (I.1.length + I.2.2.length)) v = true)
    (hne : code q I.2.2 (dec q I.2.2 I.1 v) ≠ v) :
    Cov q (1 + (I.1.length + I.2.2.length)) D v := by
  have hvl : Nat.clog 2 q ≤ v.length := by
    rw [okB_length hv, Nat.add_mul, one_mul]
    omega
  obtain ⟨p, hp, hpv⟩ := exists_set0 (by omega) hv
  rw [← hpv]
  refine cov_of_cycle hq (E := fun r => set0 q r v) (fun r hr => ?_)
    (fun r hr r' hr' h => set0_inj hr hr' h) (fun r hr => okB_set0 (by omega) hr hv) hp
  rw [hD _ (okB_set0 (by omega) hr hv), stepS, dec_set0 hvl hr, ite_eq_right, drop_set0 hr,
    set0]
  refine fun h => hne ?_
  have hdv : dec q I.2.2 I.1 v = (p, (dec q I.2.2 I.1 v).2) := by
    conv_lhs => rw [← hpv]
    exact dec_set0 hvl hp
  rw [code, getD_digits hr, set0_eq hr, List.flatten_cons] at h
  rw [hdv, code, getD_digits hp, List.flatten_cons, (List.append_inj h rfl).2, ← set0_eq hp, hpv]

-- The code of a slot lies on a hyperedge exactly when the slot does not remain.
private theorem cov_code_iff (hq : 2 ≤ q) {t : ℕ × List Bool × ℕ}
    (ht : Slot q I.2.2 I.1.length t) :
    Cov q (1 + (I.1.length + I.2.2.length)) D (code q I.2.2 t) ↔ ¬ Alone q I.2.1 I.2.2 t := by
  have hs : ∀ t, Slot q I.2.2 I.1.length t →
      nxt D (code q I.2.2 t) = code q I.2.2 (nextT q I.2.1 I.2.2 t) := fun t ht => by
    rw [hD _ (okB_code hq ht), stepS, dec_code hq ht, ite_eq_left rfl]
  constructor
  · intro hc ha
    have := inj_of_nodup hc.2.1 (i := 1) (j := 0) (by omega) (by omega) (by
      rw [Function.iterate_one, hs t ht, nextT_alone ht.1 ha]
      rfl)
    omega
  · intro ha
    obtain ⟨e, ⟨r, hr, rfl⟩, h1, h2, h3⟩ := exists_cycle ht ha
    exact cov_of_cycle hq (E := fun r => code q I.2.2 (e r))
      (fun r hr => by rw [hs _ (h3 r hr), h1 r hr])
      (fun r hr r' hr' h => h2 r hr r' hr' (by
        rw [← dec_code hq (h3 r hr), h, dec_code hq (h3 r' hr')]))
      (fun r hr => okB_code hq (h3 r hr)) hr

end Step

/-! ### BIPARTITE_q reduces to LONELY_q -/

-- The designated vertices of the LONELY_q instance.
private def des (q : ℕ) (I : BipartiteInstance) : List (List Bool) :=
  ((List.range q).filter fun p => if I.1.headD false = true then
      !decide (p < (nbs I.2.1 I.2.2 I.1).length % q)
    else decide (p < (nbs I.2.1 I.2.2 I.1).length % q)).map fun p =>
    code q I.2.2 (p, I.1, (nbs I.2.1 I.2.2 I.1).length / q)

-- The designated vertices are the slots of the designated node that remain.
private theorem mem_des {I : BipartiteInstance} (hd : (nbs I.2.1 I.2.2 I.1).length % q ≠ 0)
    {u : List Bool} : u ∈ des q I ↔ ∃ t, Slot q I.2.2 I.1.length t ∧ t.2.1 = I.1 ∧
      Alone q I.2.1 I.2.2 t ∧ code q I.2.2 t = u := by
  have h : ∀ p, (if I.1.headD false = true then
      !decide (p < (nbs I.2.1 I.2.2 I.1).length % q)
    else decide (p < (nbs I.2.1 I.2.2 I.1).length % q)) = true ↔
      if I.1.headD false = true then (nbs I.2.1 I.2.2 I.1).length % q ≤ p
        else p < (nbs I.2.1 I.2.2 I.1).length % q := fun p => by
    split_ifs <;> simp
  simp only [des, List.mem_map, List.mem_filter, List.mem_range, h]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨hp.1, rfl, (Nat.div_le_self _ _).trans (length_nbs_le _)⟩, rfl, ⟨rfl, hd, hp.2⟩, rfl⟩
  · rintro ⟨⟨p, w, g⟩, ⟨h1, -, -⟩, rfl, ⟨h3, -, h4⟩, rfl⟩
    exact ⟨p, ⟨h1, h4⟩, by rw [show g = _ from h3]⟩

private theorem card_des {I : BipartiteInstance} (hq : 2 ≤ q)
    (hd : (nbs I.2.1 I.2.2 I.1).length % q ≠ 0) :
    1 ≤ (des q I).toFinset.card ∧ (des q I).toFinset.card ≤ q - 1 := by
  have hnd : (des q I).Nodup := (List.nodup_range.filter _).map_on fun p hp p' hp' h => by
    rw [List.mem_filter, List.mem_range] at hp hp'
    have hs : ∀ p < q, Slot q I.2.2 I.1.length (p, I.1, (nbs I.2.1 I.2.2 I.1).length / q) :=
      fun p hp => ⟨hp, rfl, (Nat.div_le_self _ _).trans (length_nbs_le _)⟩
    exact congrArg Prod.fst ((dec_code hq (hs p hp.1)).symm.trans
      ((congrArg _ h).trans (dec_code hq (hs p' hp'.1))))
  rw [List.toFinset_card_of_nodup hnd, des, List.length_map]
  have hlt := Nat.mod_lt (nbs I.2.1 I.2.2 I.1).length (show 0 < q by omega)
  have h1 := length_filter_lt ((nbs I.2.1 I.2.2 I.1).length % q) q
  split_ifs
  · have h2 := List.length_eq_length_filter_add (l := List.range q)
      fun i => decide (i < (nbs I.2.1 I.2.2 I.1).length % q)
    rw [h1, List.length_range] at h2
    omega
  · omega

attribute [local fun_prop] BinaryNatGcd.mod2

@[local fun_prop]
private theorem polyNbs {k : α → ℕ} {C : α → List (ℕ × ℕ × ℕ)} {w : α → List Bool}
    (hk : PolyRaw k) (hC : PolyRaw C) (hw : PolyRaw w) :
    PolyRaw fun a => nbs (k a) (C a) (w a) := by
  have h : PolyRaw fun p : ℕ × List (ℕ × ℕ × ℕ) × List Bool => lnk p.1 p.2.1 p.2.2 := by
    have := UniformCircuits.polyRaw_evalCircuit (α := ℕ × List (ℕ × ℕ × ℕ) × List Bool)
      (x := fun p => p.2.2) (C := fun p => p.2.1) (by fun_prop) (by fun_prop)
    unfold lnk
    fun_prop
  have h₁ : PolyRaw fun a => lnk (k a) (C a) (w a) := .comp (.pair hk (.pair hC hw)) h
  have h₂ : PolyRaw fun p : α × List Bool => lnk (k p.1) (C p.1) p.2 :=
    .comp (.pair (.comp .fst hk) (.pair (.comp .fst hC) .snd)) h
  unfold nbs
  fun_prop

@[local fun_prop]
private theorem polyPhi {k j : α → ℕ} {C : α → List (ℕ × ℕ × ℕ)} {v : α → List Bool}
    (hk : PolyRaw k) (hC : PolyRaw C) (hv : PolyRaw v) (hj : PolyRaw j) :
    PolyRaw fun a => phi q (k a) (C a) (v a) (j a) := by
  unfold phi slot
  fun_prop

@[local fun_prop]
private theorem polyCode {C : α → List (ℕ × ℕ × ℕ)} {t : α → ℕ × List Bool × ℕ}
    (hC : PolyRaw C) (ht : PolyRaw t) : PolyRaw fun a => code q (C a) (t a) := by
  unfold code rst
  fun_prop

@[local fun_prop]
private theorem polyDec {C : α → List (ℕ × ℕ × ℕ)} {s v : α → List Bool} (hC : PolyRaw C)
    (hs : PolyRaw s) (hv : PolyRaw v) : PolyRaw fun a => dec q (C a) (s a) (v a) := by
  unfold dec
  fun_prop

private theorem polyDecode_bipartite {β : Type} [BitstringEncoding β] {g : BipartiteInstance → β}
    (hg : PolyRaw g) (d : β) :
    IsPolyTime fun x : List Bool => (bitDecode (α := BipartiteInstance) x).elim d g :=
  PolyRaw.decodeElim (polyCanonical_prod (polyCanonical_list polyCanonical_bool) (polyCanonical_prod
    polyCanonical_nat (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))) (by
    open FrameLoop in
    exact polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))) hg d

private theorem bipartiteMod_red (hq : 2 ≤ q) :
    ∃ A : List Bool → List Bool, ∃ B : List Bool × List Bool → List Bool,
      IsPolyTime A ∧ IsPolyTime B ∧
        ∀ x y', lonelyMod q (A x) y' = true → bipartiteMod q x (B (x, y')) = true := by
  classical
  -- Lists as long as the dimension and as the vertices.
  let e : BipartiteInstance → List Bool := fun I => true :: (I.1 ++ I.2.2.map fun _ => true)
  have hel : ∀ I, (e I).length = 1 + (I.1.length + I.2.2.length) := fun I => by
    simp [e]
    omega
  let n : BipartiteInstance → List Bool := fun I =>
    (e I).flatMap fun _ => List.replicate (Nat.clog 2 q) true
  have hn : PolyRaw n := by fun_prop
  have hnl : ∀ I, (n I).length = (1 + (I.1.length + I.2.2.length)) * Nat.clog 2 q := fun I => by
    rw [List.length_flatMap, ← hel I]
    simp
  have hstep : PolyRaw fun p : BipartiteInstance × List Bool => stepS q p.1 p.2 := by
    unfold stepS nextT
    fun_prop
  obtain ⟨G, hG, hGe⟩ := UniformCircuits.exists_polyRaw_circuit hstep hn hn
  have hD : ∀ I v, okB q (1 + (I.1.length + I.2.2.length)) v = true →
      nxt (G I) v = stepS q I v := fun I v hv => by
    have h1 := okB_length hv
    have h2 := okB_length (okB_stepS hq hv)
    have h := listedNodes_of_eval (C := G I) (k := 1) (v := v) (L := [stepS q I v])
      (by simpa using hGe I v (by rw [hnl, h1]) (by rw [hnl]; exact h2)) (by simp [h1, h2]) rfl
    exact (mem_listedNodes_one.1 (h ▸ List.mem_singleton_self _)).symm
  have hdes : PolyRaw (des q) := by
    unfold des
    fun_prop
  have hA : PolyRaw fun I : BipartiteInstance =>
      bitEncode ((e I, G I, des q I) : LonelyInstance) :=
    .comp (f := fun I => ((e I, G I, des q I) : LonelyInstance)) (by fun_prop)
      ⟨_, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  -- The designated node, with the bit that says whether it is a solution.
  let φ : BipartiteInstance → List Bool × Bool := fun I =>
    (I.1, decide ((nbs I.2.1 I.2.2 I.1).length % q = 0))
  have hφ : PolyRaw fun p : List Bool × List Bool =>
      (bitDecode (α := BipartiteInstance) p.1).elim ([], true) φ :=
    .comp .fst (.of_bits (polyDecode_bipartite (by fun_prop) _))
  have hB : PolyRaw fun p : List Bool × List Bool =>
      if ((bitDecode (α := BipartiteInstance) p.1).elim ([], true) φ).2 = true then
        ((bitDecode (α := BipartiteInstance) p.1).elim ([], true) φ).1
      else (dec q [] ((bitDecode (α := BipartiteInstance) p.1).elim ([], true) φ).1 p.2).2.1 :=
    .ite_comp (.decide_eq (.snd_comp hφ) (.const true)) (.fst_comp hφ)
      (.fst_comp (.snd_comp (polyDec (.const []) (.fst_comp hφ) .snd)))
  refine ⟨_, _, polyDecode_bipartite hA [], hB.isPolyTime, fun x y' h => ?_⟩
  rcases hx : bitDecode (α := BipartiteInstance) x with _ | I
  · simp [bipartiteMod, hx]
  have hof : ∀ w : List Bool, (hw : w.length = I.1.length) →
      List.ofFn (fun i : Fin I.1.length => w[i]'(by omega)) = w := fun w hw =>
    List.ext_getElem (by simp [hw]) fun i _ _ => by simp
  by_cases hd : (nbs I.2.1 I.2.2 I.1).length % q = 0
  · -- The designated node is a solution.
    simp only [φ, hx, Option.elim_some, hd, decide_true, ↓reduceIte, bipartiteMod,
      decide_eq_true_eq]
    refine ⟨_, hof I.1 rfl, Or.inl ⟨trivial, ?_⟩⟩
    rw [degree_eq, hof I.1 rfl]
    exact hd
  -- Otherwise the slots of the designated node that remain are the designated vertices.
  simp only [φ, Option.elim_some, hd, decide_false, Bool.false_eq_true, ↓reduceIte]
  have hval : LonelyValid q (e I, G I, des q I) := by
    refine ⟨by rw [hel]; omega, fun s hs => ?_, card_des hq hd⟩
    obtain ⟨t, ht, -, -, rfl⟩ := (mem_des hd).1 hs
    exact okB_iff.1 (by rw [hel]; exact okB_code hq ht)
  simp only [hx, Option.elim_some, lonelyMod, bitDecode_bitEncode, hval, ↓reduceIte,
    decide_eq_true_eq] at h
  obtain ⟨z, rfl, h⟩ := h
  rw [lonelyDegree_eq hq] at h
  have hz : okB q (1 + (I.1.length + I.2.2.length)) (lonelyBits q z) = true := by
    rw [← hel]
    exact okB_iff.2 ⟨z, rfl⟩
  have hcov : ∀ w, Cov q (e I).length (G I) w ↔
      Cov q (1 + (I.1.length + I.2.2.length)) (G I) w := fun w => by rw [hel]
  rw [hcov] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- A designated vertex lies on no hyperedge.
    obtain ⟨t, ht, -, ha, hc⟩ := (mem_des hd).1 h1
    rw [← hc, ite_eq_right (by rw [cov_code_iff (hD I) hq ht]; exact fun h => h ha)] at h2
    omega
  -- Another vertex on no hyperedge is a slot that remains at another node.
  have hnc : ¬ Cov q (1 + (I.1.length + I.2.2.length)) (G I) (lonelyBits q z) := fun hc => by
    simp [hc] at h2
  by_cases hc : code q I.2.2 (dec q I.2.2 I.1 (lonelyBits q z)) = lonelyBits q z
  swap
  · exact absurd (cov_of_ne (hD I) hq hz hc) hnc
  have ht := slot_dec hz
  rw [← hc, cov_code_iff (hD I) hq ht, not_not] at hnc
  have hne : (dec q I.2.2 I.1 (lonelyBits q z)).2.1 ≠ I.1 := fun h =>
    h1 ((mem_des hd).2 ⟨_, ht, h, hnc, hc⟩)
  have hdeg := hnc.2.1
  have hlen := ht.2.1
  simp only [bipartiteMod, hx, decide_eq_true_eq]
  change ∃ v : Fin I.1.length → Bool, List.ofFn v = (dec q I.2.2 I.1 (lonelyBits q z)).2.1 ∧ _
  refine ⟨_, hof _ hlen, Or.inr ⟨hne, ?_⟩⟩
  rw [degree_eq, hof _ hlen]
  exact hdeg

open Classical in
-- BIPARTITE_q is total.
private theorem bipartiteMod_total (x : List Bool) : ∃ y, bipartiteMod q x y = true := by
  unfold bipartiteMod
  rcases bitDecode (α := BipartiteInstance) x with _ | ⟨s, k, C⟩
  · exact ⟨[], by simp⟩
  simp only [decide_eq_true_eq]
  have hof : List.ofFn (fun i : Fin s.length => s[i]) = s := List.ofFn_getElem
  by_cases h0 : (bipartiteGraph C k s.length).degree (fun i : Fin s.length => s[i]) ≡ 0 [MOD q]
  · exact ⟨s, _, hof, Or.inl ⟨rfl, h0⟩⟩
  have hbip : (bipartiteGraph C k s.length).IsBipartite := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => bif (List.ofFn v).headD false then (1 : Fin 2) else 0) fun {v u} h => ?_⟩
    simp only [bipartiteGraph, SimpleGraph.fromRel_adj] at h
    rcases h with ⟨-, ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩⟩ <;> rw [h1, h2] <;> simp
  rw [Nat.modEq_zero_iff_dvd] at h0
  obtain ⟨w, hw, hd⟩ := hbip.exists_ne_not_dvd_degree h0
  exact ⟨List.ofFn w, w, rfl, Or.inr ⟨fun h => hw (List.ofFn_injective (h.trans hof.symm)),
    by rwa [Nat.modEq_zero_iff_dvd]⟩⟩

/-! ### LONELY_q defines PPA_q -/

/-- **LONELY_q defines the class PPA_q.** For every integer $q \ge 2$, the class of the total search
problems that reduce to LONELY$_q$ (whose valid instances have dimension $n \ge 1$ and
$1 \le |V^*| \le q - 1$ designated vertices) is $\mathsf{PPA}_q$, the class of the total search
problems that reduce to BIPARTITE$_q$. Here a total search problem is a search relation in TFNP
(polynomially balanced, decidable in polynomial time, and total: every input has a solution), and it
reduces to a search relation $S$ when it has a search reduction to $S$: a pair of maps $A$ and $B$
computable in polynomial time such that, for every input $x$, the input $A(x)$ of $S$ has a
solution, and $B(x, y')$ is a solution of $x$ for every solution $y'$ of $A(x)$.

Source: Mika Göös, Pritish Kamath, Katerina Sotiraki and Manolis Zampetakis, "On the Complexity of
Modulo-q Arguments and the Chevalley–Warning Theorem", CCC (2020), arXiv:1912.04467v2: Theorem 5,
p. 11, proved in Appendix A, for its Definitions 2.1 and 2.2. The source does not prove the
statement for the problems as defined here: the designated node of BIPARTITE$_q$ may be any node
here, as in its §1 (p. 1), where Definition 2.1 puts it on the side $V$; and the valid instances of
LONELY$_q$ also have $n \ge 1$ and $|V^*| \ge 1$, where Definition 2.2 asks only $|V^*| \le q - 1$
(its reduction (3a) in Appendix A builds instances with $1 \le |V^*| \le q - 1$, and its reduction
(3b) assumes $n \ge q - 1$). -/
public theorem syntacticClass_lonelyMod (q : ℕ) (hq : 2 ≤ q) :
    syntacticClass (lonelyMod q) = PPAMod q :=
  Set.Subset.antisymm (syntacticClass_mono bipartiteMod_total (lonelyMod_red hq))
    (syntacticClass_mono (lonelyMod_total hq) (bipartiteMod_red hq))

end Cslib.Complexity.ModularTotalSearch
