/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LongestCircuitDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# LONGEST CIRCUIT belongs to NP

A certificate lists the vertices of a closed walk, including both copies of its start, each
paired with the distance travelled so far. We check the increments against the weighted edge
list, accepting either orientation. Distinct vertices after the first entry and at least three
steps make the walk a cycle. The number of steps is bounded by the number of listed edges,
not just by the binary vertex count, so even a graph with many isolated vertices has short
certificates whenever it has a qualifying cycle.

The verifier scans successive suffixes of a framed list. This gives access both to consecutive
entries and to the entire remainder for duplicate checks. Comparisons and additions operate on
decoded naturals, so the input need not use shortest encodings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LongestCircuit

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MaximumWeightConnectedSubgraph (frames_of_decode length_encode_list_le polyNatAdd
  size_decodeNat_le)
open SimpleGraph (Walk)

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Entry := ℕ × ℕ
private abbrev Bits := List Bool

private def ends (e : Edge) := (e.1, e.2.1)
private def key (e : Edge) := s(e.1, e.2.1)

variable {i : LongestCircuitInstance}

/-! ### Reading a walk from the certificate -/

private theorem listed {u v : Fin i.1} (h : (Graph i).Adj u v) :
    ∃ e ∈ i.2.1, s(u.val, v.val) = key e := by
  change u ≠ v ∧ ((u.val, v.val) ∈ i.2.1.map ends ∨ (v.val, u.val) ∈ i.2.1.map ends) at h
  rcases h.2 with h | h
  · obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    exact ⟨e, he, Sym2.eq_iff.mpr (.inl (Prod.mk.inj eq.symm))⟩
  · obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    exact ⟨e, he, Sym2.eq_iff.mpr (.inr (Prod.mk.inj eq.symm).symm)⟩

private theorem weight_eq (hw : WellFormed i) {u v : Fin i.1} {e : Edge}
    (he : e ∈ i.2.1) (hk : s(u.val, v.val) = key e) : edgeLength i s(u, v) = e.2.2 := by
  let P := fun f : Edge => decide (s(u.val, v.val) = key f)
  change ((i.2.1.find? P).map fun f => f.2.2).getD 0 = _
  cases h : i.2.1.find? P with
  | none => exact absurd (decide_eq_true hk) (List.find?_eq_none.mp h e he)
  | some f =>
    have hf := List.mem_of_find?_eq_some h
    have hP := List.find?_some h
    have eq : key e = key f := hk.symm.trans (of_decide_eq_true hP)
    rcases Sym2.eq_iff.mp eq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have : e = f := List.inj_on_of_nodup_map hw.1.1 he hf (Prod.ext h₁ h₂)
      subst f
      rfl
    · exact absurd (List.mem_map.mpr ⟨f, hf, Prod.ext h₂.symm h₁.symm⟩) (hw.1.2 e he).2.2.2

private def hop (i : LongestCircuitInstance) (a b : Entry) : Prop :=
  ∃ e ∈ i.2.1, s(a.1, b.1) = key e ∧ a.2 + e.2.2 = b.2

private def chain (i : LongestCircuitInstance) (r : ℕ) : List Entry → Prop
  | [] => True
  | [a] => a.1 = r ∧ i.2.2 ≤ a.2
  | a :: b :: l => hop i a b ∧ chain i r (b :: l)

private def valid (i : LongestCircuitInstance) : List Entry → Prop
  | [] => False
  | a :: l => 3 ≤ l.length ∧ a.1 < i.1 ∧ a.2 = 0 ∧ (l.map Prod.fst).Nodup ∧
      chain i a.1 (a :: l)

private theorem walk_of_chain (hw : WellFormed i) (r : Fin i.1) (l : List Entry)
    (u : Fin i.1) (d : ℕ) (h : chain i r.val ((u.val, d) :: l)) :
    ∃ p : (Graph i).Walk u r, p.support.tail.map Fin.val = l.map Prod.fst ∧
      i.2.2 ≤ d + (p.edges.map (edgeLength i)).sum := by
  induction l generalizing u d with
  | nil =>
    rw [chain] at h
    have : u = r := Fin.ext h.1
    subst u
    exact ⟨.nil, rfl, by simpa using h.2⟩
  | cons b l ih =>
    rw [chain] at h
    obtain ⟨⟨e, he, hk, hd⟩, ht⟩ := h
    obtain ⟨hx, hy, hn, -⟩ := hw.1.2 e he
    have hb : b.1 < i.1 ∧ u.val ≠ b.1 ∧
        ((u.val, b.1) ∈ i.2.1.map ends ∨ (b.1, u.val) ∈ i.2.1.map ends) := by
      rcases Sym2.eq_iff.mp hk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨h₂ ▸ hy, fun eq => hn (h₁.symm.trans (eq.trans h₂)),
          .inl (List.mem_map.mpr ⟨e, he, Prod.ext h₁.symm h₂.symm⟩)⟩
      · exact ⟨h₂ ▸ hx, fun eq => hn (h₂.symm.trans (eq.symm.trans h₁)),
          .inr (List.mem_map.mpr ⟨e, he, Prod.ext h₂.symm h₁.symm⟩)⟩
    let v : Fin i.1 := ⟨b.1, hb.1⟩
    have adj : (Graph i).Adj u v := ⟨fun eq => hb.2.1 (congrArg Fin.val eq), hb.2.2⟩
    obtain ⟨p, hp, hs⟩ := ih v b.2 ht
    refine ⟨.cons adj p, ?_, ?_⟩
    · rw [Walk.support_cons, List.tail_cons, ← p.cons_tail_support, List.map_cons, hp]
      rfl
    · rw [Walk.edges_cons, List.map_cons, List.sum_cons, weight_eq hw he hk, ← Nat.add_assoc]
      exact hd.symm ▸ hs

private theorem sound (hw : WellFormed i) {C : List Entry} (h : valid i C) :
    LongestCircuitFeasible i := by
  match C with
  | [] => exact False.elim h
  | (r, d) :: l =>
    obtain ⟨hl, hr, hd, hnd, hc⟩ := h
    change d = 0 at hd
    subst d
    let v : Fin i.1 := ⟨r, hr⟩
    obtain ⟨p, hp, hs⟩ := walk_of_chain hw v l v 0 hc
    have eq : l.length = p.length := by simpa using (congrArg List.length hp).symm
    have hlen := hl.trans_eq eq
    refine ⟨v, p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hlen⟩, by simpa using hs⟩
    rw [Walk.isPath_def, p.support_tail_of_not_nil (mt Walk.length_eq_zero_iff.mpr (by omega))]
    exact List.Nodup.of_map Fin.val (hp.symm ▸ hnd)

/-! ### Constructing a short certificate -/

private theorem chain_of_walk (hw : WellFormed i) {u r : Fin i.1} (p : (Graph i).Walk u r)
    (d : ℕ) (hs : i.2.2 ≤ d + (p.edges.map (edgeLength i)).sum) :
    ∃ l : List Entry, chain i r.val ((u.val, d) :: l) ∧
      l.map Prod.fst = p.support.tail.map Fin.val ∧
      ∀ b ∈ l, b.1 < i.1 ∧ b.2 ≤ d + (p.edges.map (edgeLength i)).sum := by
  induction p generalizing d with
  | nil => exact ⟨[], ⟨rfl, by simpa using hs⟩, rfl, by simp⟩
  | @cons u v r adj p ih =>
    obtain ⟨e, he, hk⟩ := listed adj
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, weight_eq hw he hk, ← Nat.add_assoc] at hs ⊢
    obtain ⟨l, hc, hl, hb⟩ := ih _ hs
    refine ⟨(v.val, d + e.2.2) :: l, ⟨⟨e, he, hk, rfl⟩, hc⟩, ?_, ?_⟩
    · rw [Walk.support_cons, List.tail_cons, ← p.cons_tail_support, List.map_cons, hl]
      rfl
    · exact List.forall_mem_cons.mpr ⟨⟨v.isLt, Nat.le_add_right _ _⟩, hb⟩

private theorem steps_le {v : Fin i.1} {p : (Graph i).Walk v v} (hc : p.IsCycle) :
    p.length ≤ i.2.1.length := by
  have hn := hc.edges_nodup.map (Sym2.map.injective Fin.val_injective)
  have h : p.edges.map (Sym2.map Fin.val) ⊆ i.2.1.map key := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    induction e using Sym2.inductionOn with
    | _ u w =>
      obtain ⟨f, hf, hk⟩ := listed (p.adj_of_mem_edges he)
      exact List.mem_map.mpr ⟨f, hf, hk.symm⟩
  simpa using (hn.subperm h).length_le

private theorem complete (hw : WellFormed i) (hf : LongestCircuitFeasible i) :
    ∃ C : List Entry, valid i C ∧ C.length ≤ i.2.1.length + 1 ∧
      ∀ a ∈ C, a.1 < i.1 ∧ a.2 ≤ i.2.1.length * 2 ^ ((i.2.1.map fun e => e.2.2.size).sum) := by
  obtain ⟨v, p, hc, hs⟩ := hf
  obtain ⟨l, hchain, hl, hb⟩ := chain_of_walk hw p 0 (by simpa using hs)
  have hlen : l.length = p.length := by simpa using congrArg List.length hl
  have hsteps := steps_le hc
  refine ⟨(v.val, 0) :: l, ⟨by rw [hlen]; exact hc.three_le_length, v.isLt, rfl,
    hl.symm ▸ hc.support_nodup.map Fin.val_injective, hchain⟩, by simp [hlen, hsteps], ?_⟩
  refine List.forall_mem_cons.mpr ⟨⟨v.isLt, Nat.zero_le _⟩, fun a ha => ?_⟩
  refine ⟨(hb a ha).1, (hb a ha).2.trans ?_⟩
  rw [Nat.zero_add]
  have bound := List.sum_le_length_nsmul (p.edges.map (edgeLength i))
      (2 ^ (i.2.1.map fun e => e.2.2.size).sum) (by
    intro b h
    obtain ⟨s, he, rfl⟩ := List.mem_map.mp h
    induction s using Sym2.inductionOn with
    | _ u w =>
      obtain ⟨e, he', hk⟩ := listed (p.adj_of_mem_edges he)
      rw [weight_eq hw he' hk]
      exact (Nat.size_le.mp (List.le_sum_of_mem
        (List.mem_map_of_mem (f := fun e : Edge => e.2.2.size) he'))).le)
  simp only [List.length_map, Walk.length_edges, smul_eq_mul] at bound
  exact bound.trans (Nat.mul_le_mul_right _ hsteps)

private theorem short {x : Bits} (hx : bitDecode x = some i) {C : List Entry}
    (hlen : C.length ≤ i.2.1.length + 1)
    (hb : ∀ a ∈ C, a.1 < i.1 ∧ a.2 ≤ i.2.1.length * 2 ^ (i.2.1.map fun e => e.2.2.size).sum) :
    (bitEncode C).length ≤ 12 * (x.length + 1) ^ 2 := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  have he := (decode_pair_fields hr).1
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  have hN := size_decodeNat_le (firstFrame x)
  rw [Option.some.inj hn] at hN
  have hm : i.2.1.length ≤ x.length := (decoded_list_length_le he).trans (by omega)
  have hw : (i.2.1.map fun e => e.2.2.size).sum ≤ x.length := by
    refine (sum_le_of_decode (fun e : Edge => e.2.2.size) ?_ he).trans (by omega)
    rintro q ⟨a, b, d⟩ hq
    obtain ⟨p, r, rfl, -, h⟩ := decoded_pair_parts hq
    have hd := size_decodeNat_le (afterFrame r)
    rw [Option.some.inj (decode_pair_fields h).2] at hd
    have := length_afterFrame_le r
    simp only [List.length_append, length_delimit]
    omega
  have ht : i.2.1.length * 2 ^ (i.2.1.map fun e => e.2.2.size).sum < 2 ^ (x.length + x.length) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (hm.trans_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) hw) (by positivity)
  have hC := length_encode_list_le (4 * x.length + 3) C (by
    rintro ⟨a, d⟩ ha
    obtain ⟨hu, hd⟩ := hb _ ha
    have ha' : a.size ≤ i.1.size := Nat.size_le_size hu.le
    have hd' : d.size ≤ x.length + x.length := Nat.size_le.mpr (hd.trans_lt ht)
    change (delimit (bitEncode a) ++ bitEncode d).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    omega)
  refine hC.trans ((Nat.mul_le_mul_right _ (show C.length ≤ x.length + 1 by omega)).trans ?_)
  nlinarith

/-! ### A polynomial-time loop over nonempty suffixes -/

-- The state is a framed context followed by the unprocessed list. The empty string signals
-- failure. Once the list is exhausted, the state retains just the framed context.
private def suffixStep (P : Bits → Bits → Bool) (s : Bits) : Bits :=
  if !s.isEmpty && ((afterFrame s).isEmpty || P (firstFrame s) (afterFrame s)) then
    delimit (firstFrame s) ++ afterFrame (afterFrame s)
  else []

private def suffixCheck (P : Bits → Bits → Bool) (c x : Bits) : Bool :=
  let s := delimit c ++ x
  !((suffixStep P)^[(bitEncode s).length + 1] s).isEmpty

private theorem polySuffix {P : Bits → Bits → Bool}
    (hp : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {c x : Bits → Bits} (hc : IsPolyTime c) (hx : IsPolyTime x) :
    IsPolyTime fun s => suffixCheck P (c s) (x s) := by
  have step : IsPolyTime (suffixStep P) :=
    polyIte (combine Bool.and (polyNotB polyIsEmpty)
      (combine Bool.or (polyAfterFrame.comp polyIsEmpty) hp))
      (polyPack polyFirstFrame (polyAfterFrame.comp polyAfterFrame)) (polyConst [])
  have loop := step.iterate 3 (by
    intro s
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_frames s
    have := length_afterFrame_le (afterFrame s)
    unfold suffixStep
    split <;> simp only [List.length_append, length_delimit, List.length_nil] <;> omega)
  exact polyNotB (((polyPack hc hx).comp loop).comp polyIsEmpty)

private theorem decode_nil {α : Type} [BitstringEncoding α] {x : Bits}
    (h : bitDecode x = some ([] : List α)) : x = [] := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  cases hf
  rfl

private theorem decode_cons {α : Type} [BitstringEncoding α] {x : Bits} {a : α} {l : List α}
    (h : bitDecode x = some (a :: l)) :
    ∃ p t, x = delimit p ++ t ∧ bitDecode p = some a ∧ bitDecode t = some l := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  cases hf with
  | @cons p _ ps _ hp _ =>
    refine ⟨p, (ps.map delimit).flatten, rfl, hp, ?_⟩
    simpa [decode_list_delimit, hp] using h

private theorem framed_nonempty (p t : Bits) : (delimit p ++ t).isEmpty = false := by
  cases p <;> simp [delimit]

private theorem suffix_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c x : Bits} {l : List α} (hx : bitDecode x = some l) (Q : List α → Prop) (h₀ : Q [])
    (hs : ∀ p t a as, bitDecode p = some a → bitDecode t = some as →
      (P c (delimit p ++ t) = true ∧ Q as ↔ Q (a :: as))) :
    suffixCheck P c x = true ↔ Q l := by
  have hn := decoded_list_length_le hx
  have hlen : l.length ≤ (bitEncode (delimit c ++ x)).length + 1 := by
    rw [length_bitEncode_bits, List.length_append]; omega
  dsimp only [suffixCheck]
  generalize (bitEncode (delimit c ++ x)).length + 1 = k at hlen ⊢
  clear hn
  induction l generalizing x k with
  | nil =>
    obtain rfl := decode_nil hx
    have hfix : suffixStep P (delimit c ++ []) = delimit c ++ [] := by
      simp only [suffixStep, framed_nonempty, afterFrame_delimit, firstFrame_delimit,
        afterFrame_nil, List.isEmpty_nil, Bool.true_or, Bool.not_false, Bool.true_and, ite_true]
    rw [Function.iterate_fixed hfix k, framed_nonempty]
    simp [h₀]
  | cons a l ih =>
    obtain ⟨p, t, rfl, hp, ht⟩ := decode_cons hx
    cases k with
    | zero => simp at hlen
    | succ k =>
      rw [Function.iterate_succ_apply, ← hs p t a l hp ht]
      simp only [suffixStep, framed_nonempty, firstFrame_delimit, afterFrame_delimit,
        Bool.not_false, Bool.true_and, Bool.false_or]
      by_cases h : P c (delimit p ++ t) = true
      · rw [ite_eq_left h, and_iff_right h]
        exact ih ht k (Nat.le_of_succ_le_succ hlen)
      · have hfix : suffixStep P [] = [] := by simp [suffixStep]
        rw [ite_eq_right h, Function.iterate_fixed hfix k]
        simp [h]

private theorem any_iff {α : Type} [BitstringEncoding α] {P : Bits → Bits → Bool}
    {c x : Bits} {l : List α} (hx : bitDecode x = some l) (Q : α → Prop)
    (h : ∀ p a, bitDecode p = some a → (P c p = true ↔ Q a)) :
    anyF P c x = true ↔ ∃ a ∈ l, Q a := by
  classical
  rw [anyF_decode (Q := fun a => decide (Q a)) hx (fun p a ha => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, h _ _ ha])]
  simp only [List.any_eq_true, decide_eq_true_eq]

-- A key occurs at most once if each entry has no matching entry in its strict suffix.
private def distinctRaw (same : Bits → Bits → Bool) (x : Bits) : Bool :=
  suffixCheck (fun _ t => !anyF same (firstFrame t) (afterFrame t)) [] x

private theorem distinct_iff {α β : Type} [BitstringEncoding α] {same : Bits → Bits → Bool}
    {x : Bits} {l : List α} (hx : bitDecode x = some l) (f : α → β)
    (h : ∀ p q a b, bitDecode p = some a → bitDecode q = some b →
      (same p q = true ↔ f b = f a)) : distinctRaw same x = true ↔ (l.map f).Nodup := by
  refine suffix_iff hx (fun as => (as.map f).Nodup) (by simp) ?_
  intro p t a as hp ht
  have he := any_iff (P := same) (c := p) ht (fun b => f b = f a) (fun q b => h p q a b hp)
  simp only [firstFrame_delimit, afterFrame_delimit, Bool.not_eq_true', ← Bool.not_eq_true,
    he, List.map_cons, List.nodup_cons, List.mem_map]

private theorem polyDistinct {same : Bits → Bits → Bool}
    (h : IsPolyTime fun s => same (firstFrame s) (afterFrame s)) {x : Bits → Bits}
    (hx : IsPolyTime x) : IsPolyTime fun s => distinctRaw same (x s) :=
  polySuffix (P := fun _ t => !anyF same (firstFrame t) (afterFrame t))
    (polyNotB (polyAnyF h (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))) (polyConst []) hx

/-! ### Well-formedness on the input bits -/

-- Raw triples are framed twice: the last field is the remaining string.
private def fstN (p : Bits) := decodeNat (firstFrame p)
private def midN (p : Bits) := decodeNat (firstFrame (afterFrame p))
private def lastN (p : Bits) := decodeNat (afterFrame (afterFrame p))
private def edgesRaw (x : Bits) := firstFrame (afterFrame x)

private theorem triple {p : Bits} {e : Edge} (h : bitDecode p = some e) :
    fstN p = e.1 ∧ midN p = e.2.1 ∧ lastN p = e.2.2 := by
  obtain ⟨hu, hr⟩ := decode_pair_fields h
  obtain ⟨hv, hw⟩ := decode_pair_fields hr
  exact ⟨Option.some.inj hu, Option.some.inj hv, Option.some.inj hw⟩

private def sameEnds (p q : Bits) := decide (fstN q = fstN p) && decide (midN q = midN p)
private def reverseEnds (p q : Bits) := decide (fstN q = midN p) && decide (midN q = fstN p)

private def edgeRaw (x p : Bits) : Bool :=
  decide (fstN p < fstN x) && decide (midN p < fstN x) && !decide (fstN p = midN p) &&
    !anyF reverseEnds p (edgesRaw x) && decide (0 < lastN p)

private def wellRaw (x : Bits) : Bool :=
  distinctRaw sameEnds (edgesRaw x) && allF edgeRaw x (edgesRaw x) && decide (0 < lastN x)

private theorem well_iff {x : Bits} (hx : bitDecode x = some i) :
    wellRaw x = true ↔ WellFormed i := by
  classical
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  have hd : distinctRaw sameEnds (edgesRaw x) = true ↔ (i.2.1.map ends).Nodup := by
    refine distinct_iff he ends (fun p q a b hp hq => ?_)
    obtain ⟨h₁, h₂, -⟩ := triple hp
    obtain ⟨h₃, h₄, -⟩ := triple hq
    simp [ends, sameEnds, h₁, h₂, h₃, h₄]
  let good (e : Edge) := e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.1 ≠ e.2.1 ∧
    (e.2.1, e.1) ∉ i.2.1.map ends
  have hg : allF edgeRaw x (edgesRaw x) = i.2.1.all (fun e => decide (good e ∧ 0 < e.2.2)) := by
    refine allF_decode he (fun p e hp => ?_)
    obtain ⟨h₁, h₂, h₃⟩ := triple hp
    have rev : anyF reverseEnds p (edgesRaw x) = true ↔ (e.2.1, e.1) ∈ i.2.1.map ends := by
      rw [List.mem_map]
      refine any_iff he (fun f => ends f = (e.2.1, e.1)) (fun q f hq => ?_)
      obtain ⟨h₄, h₅, -⟩ := triple hq
      simp [reverseEnds, ends, h₁, h₂, h₄, h₅]
    have hN : fstN x = i.1 := Option.some.inj hn
    rw [Bool.eq_iff_iff]
    simp only [edgeRaw, h₁, h₂, h₃, hN, good, Bool.and_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, rev, decide_eq_true_eq, and_assoc, ne_eq]
  have hK : lastN x = i.2.2 := Option.some.inj hk
  simp only [wellRaw, Bool.and_eq_true, hd, hg, hK, List.all_eq_true, decide_eq_true_eq,
    forall_and, good, WellFormed, and_assoc]
  rfl

/-! ### The certificate check on bits -/

private def sameVertex (p q : Bits) := decide (fstN q = fstN p)

-- The first two frames of t are consecutive entries, and e is a possible edge between them.
private def hopRaw (t e : Bits) : Bool :=
  let a := firstFrame t
  let b := firstFrame (afterFrame t)
  ((decide (fstN a = fstN e) && decide (fstN b = midN e)) ||
    (decide (fstN a = midN e) && decide (fstN b = fstN e))) &&
    decide (decodeNat (afterFrame a) + lastN e = decodeNat (afterFrame b))

-- Context: the instance and the starting entry. At the final entry, check closure and the bound.
private def linkRaw (c t : Bits) : Bool :=
  if (afterFrame t).isEmpty then
    decide (fstN (firstFrame t) = fstN (afterFrame c)) &&
      !decide (decodeNat (afterFrame (firstFrame t)) < lastN (firstFrame c))
  else anyF hopRaw t (edgesRaw (firstFrame c))

private def validRaw (x w : Bits) : Bool :=
  frameLt (bitEncode (3 : ℕ)) w && decide (fstN (firstFrame w) < fstN x) &&
    decide (decodeNat (afterFrame (firstFrame w)) = 0) &&
    distinctRaw sameVertex (afterFrame w) && suffixCheck linkRaw (delimit x ++ firstFrame w) w

private theorem chain_iff {x w r : Bits} {C : List Entry} (hx : bitDecode x = some i)
    (hw : bitDecode w = some C) :
    suffixCheck linkRaw (delimit x ++ r) w = true ↔ chain i (fstN r) C := by
  obtain ⟨he, hk⟩ := decode_pair_fields (decode_pair_fields hx).2
  have hK : lastN x = i.2.2 := Option.some.inj hk
  refine suffix_iff hw (chain i (fstN r)) trivial ?_
  intro p t a as hp ht
  obtain ⟨ha, hd⟩ := decode_pair_fields hp
  have hu : fstN p = a.1 := Option.some.inj ha
  cases as with
  | nil =>
    obtain rfl := decode_nil ht
    simp only [linkRaw, afterFrame_delimit, firstFrame_delimit, List.isEmpty_nil, ite_true,
      hu, Option.some.inj hd, hK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, chain, and_true]
  | cons b l =>
    obtain ⟨q, s, rfl, hq, -⟩ := decode_cons ht
    obtain ⟨hb, hd'⟩ := decode_pair_fields hq
    have hv : fstN q = b.1 := Option.some.inj hb
    simp only [linkRaw, afterFrame_delimit, firstFrame_delimit, framed_nonempty,
      Bool.false_eq_true, ite_false, chain]
    refine and_congr_left' ?_
    refine any_iff he (fun e => s(a.1, b.1) = key e ∧ a.2 + e.2.2 = b.2) ?_
    intro y e hy
    obtain ⟨h₁, h₂, h₃⟩ := triple hy
    simp only [hopRaw, firstFrame_delimit, afterFrame_delimit, hu, hv, Option.some.inj hd,
      Option.some.inj hd', h₁, h₂, h₃, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      key, Sym2.eq_iff]

private theorem valid_iff {x w : Bits} {C : List Entry} (hx : bitDecode x = some i)
    (hw : bitDecode w = some C) : validRaw x w = true ↔ valid i C := by
  have hl := frameLt_decode hw (bitEncode (3 : ℕ))
  have h3 : decodeNat (bitEncode (3 : ℕ)) = 3 := Option.some.inj (bitDecode_bitEncode (3 : ℕ))
  rw [h3] at hl
  cases C with
  | nil => rw [validRaw, hl]; simp [valid]
  | cons a l =>
    obtain ⟨p, t, rfl, hp, ht⟩ := decode_cons hw
    obtain ⟨ha, hd⟩ := decode_pair_fields hp
    have hu : fstN p = a.1 := Option.some.inj ha
    have hn : fstN x = i.1 := Option.some.inj (decode_pair_fields hx).1
    have hnd : distinctRaw sameVertex t = true ↔ (l.map Prod.fst).Nodup := by
      refine distinct_iff ht Prod.fst (fun q r b d hq hr => ?_)
      unfold sameVertex fstN
      rw [Option.some.inj (decode_pair_fields hq).1, Option.some.inj (decode_pair_fields hr).1,
        decide_eq_true_iff]
    simp only [validRaw, hl, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true, hnd,
      chain_iff hx hw, hu, hn, Option.some.inj hd, decide_eq_true_eq, List.length_cons,
      Nat.lt_succ_iff, valid, and_assoc]

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := LongestCircuitInstance) q.1).isSome &&
    (bitDecode (α := List Entry) q.2).isSome && wellRaw q.1 && validRaw q.1 q.2

/-! ### Polynomial running time -/

private theorem polyWell {X : Bits → Bits} (hX : IsPolyTime X) :
    IsPolyTime fun s => wellRaw (X s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have M := A.comp F
  have L := A.comp A
  have hSame : IsPolyTime fun s => sameEnds (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (A.comp F) (F.comp F)) (polyNatEq (A.comp M) (F.comp M))
  have hRev : IsPolyTime fun s => reverseEnds (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (A.comp F) (F.comp M)) (polyNatEq (A.comp M) (F.comp F))
  have hEdge : IsPolyTime fun s => edgeRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (polyNatLt (A.comp F) (F.comp F)) (polyNatLt (A.comp M) (F.comp F)))
      (polyNotB (polyNatEq (A.comp F) (A.comp M)))) (polyNotB (polyAnyF hRev A (F.comp M))))
      (polyNatLt (polyConst []) (A.comp L))
  exact combine Bool.and (combine Bool.and (polyDistinct hSame (hX.comp M))
    (polyAllF hEdge hX (hX.comp M))) (polyNatLt (polyConst []) (hX.comp L))

private theorem polyLink : IsPolyTime fun s => linkRaw (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have a := F.comp F
  have b := (F.comp A).comp F
  have u := A.comp F
  have v := (A.comp A).comp F
  have hHop : IsPolyTime fun s => hopRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.or
      (combine Bool.and (polyNatEq (a.comp F) u) (polyNatEq (b.comp F) v))
      (combine Bool.and (polyNatEq (a.comp F) v) (polyNatEq (b.comp F) u)))
      (polyNatAdd (a.comp A) ((A.comp A).comp A) (b.comp A))
  exact polyIteB ((A.comp A).comp polyIsEmpty)
    (combine Bool.and (polyNatEq (u.comp F) b)
      (polyNotB (polyNatLt (u.comp A) ((a.comp A).comp A))))
    (polyAnyF hHop A ((a.comp A).comp F))

private theorem polyValid {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => validRaw (X s) (W s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hSame : IsPolyTime fun s => sameVertex (firstFrame s) (afterFrame s) :=
    polyNatEq (A.comp F) (F.comp F)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameLt (polyConst (bitEncode (3 : ℕ))) hw) (polyNatLt ((hw.comp F).comp F) (hx.comp F)))
    (polyNatEq ((hw.comp F).comp A) (polyConst []))) (polyDistinct hSame (hw.comp A)))
    (polySuffix polyLink (polyPack hx (hw.comp F)) hw)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have pair : PolyDecodable Entry := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst : PolyDecodable LongestCircuitInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat pair))
      polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and
    (combine Bool.and (inst _ hx) (polyDecodable_list pair _ hw)) (polyWell hx)) (polyValid hx hw)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have eq : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [eq, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **LONGEST CIRCUIT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem longestCircuit_mem_NP :
    longestCircuitDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 12 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := LongestCircuitInstance) x with
  | none => simp [longestCircuitDec, hx, verify]
  | some i =>
    simp only [longestCircuitDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, hc, hl, hb⟩ := complete hw hf
      refine ⟨bitEncode C, ?_, ?_⟩
      · simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] using short hx hl hb
      · simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.and_eq_true,
          well_iff hx, valid_iff hx (bitDecode_bitEncode C), hw, hc, and_self]
    · rintro ⟨w, -, h⟩
      simp only [verify, Bool.and_eq_true, well_iff hx] at h
      obtain ⟨⟨⟨-, hd⟩, hw⟩, hc⟩ := h
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp hd
      exact ⟨hw, sound hw ((valid_iff hx hC).mp hc)⟩

end MetaMathlibExt.Complexity.NPComplete.LongestCircuit
