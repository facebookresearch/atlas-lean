/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CryptarithmDefs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.NPComplete.MultipleDepotVehicleSchedulingMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.Forall2
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# CRYPTARITHM belongs to NP
-/

-- The certificate gives a table of letter-digit pairs, the digits and leading zero padding of
-- each word, and the columns of the padded addition, most significant first. Each column records
-- its three digits, carry out, sum of the addends and sum including the incoming carry. A lockstep
-- scan of the columns against a shifted copy checks all the additions, with a dummy zero column
-- at each boundary. Thus the arithmetic uses only binary addition and comparisons. The verifier
-- never computes powers of the input base and never allocates a table indexed by that base.
--
-- `Reads` and `Checks` compose polynomial-time operations on raw frames with their specifications
-- on decoded values. The frame payloads need not be canonical. `checksValid` builds the check this
-- way, `sound` recovers the assignment and sum, and `complete` constructs a certificate of at most
-- `150 (|x| + 1)²` bits.

namespace MetaMathlibExt.Complexity.NPComplete.Cryptarithm

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)
open MaximumWeightConnectedSubgraph (size_decodeNat_le)
open MultipleDepotVehicleScheduling (decodeAppend)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open DecodedInputTests

/-! ### Columns, most significant first -/

-- Carry out, the three digits, the sum before and the sum after adding the carry in.
private abbrev Col := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev blank : Col := (0, 0, 0, 0, 0, 0)
private abbrev leftD (p : Col) := p.2.1
private abbrev rightD (p : Col) := p.2.2.1
private abbrev resultD (p : Col) := p.2.2.2.1

private def Step (b : ℕ) (p : Col) (r : ℕ) : Prop :=
  leftD p + rightD p = p.2.2.2.2.1 ∧ p.2.2.2.2.1 + r = p.2.2.2.2.2 ∧
    ((p.1 = 0 ∧ resultD p = p.2.2.2.2.2) ∨ (p.1 = 1 ∧ resultD p + b = p.2.2.2.2.2))

private def Chain (b : ℕ) (p : Col) (cs : List Col) : Prop :=
  List.Forall₂ (fun e f => Step b e f.1) (p :: cs) (cs ++ [blank])

private def val (b : ℕ) (ds : List ℕ) := Nat.ofDigits b ds.reverse

private theorem chain_sound {b : ℕ} {p : Col} {cs : List Col} (h : Chain b p cs) :
    ∃ k, Step b p k ∧ val b (cs.map leftD) + val b (cs.map rightD) =
      val b (cs.map resultD) + b ^ cs.length * k := by
  induction cs generalizing p with
  | nil => exact ⟨0, (List.forall₂_cons.mp h).1, by simp [val]⟩
  | cons e cs ih =>
    obtain ⟨hp, hc⟩ := List.forall₂_cons.mp h
    obtain ⟨r, hr, hs⟩ := ih hc
    refine ⟨e.1, hp, ?_⟩
    have he : leftD e + rightD e + r = resultD e + b * e.1 := by
      rcases hr with ⟨h₁, h₂, ⟨hk, hz⟩ | ⟨hk, hz⟩⟩ <;> simp [hk, h₁, h₂, hz]
    have hm := congrArg (b ^ cs.length * ·) he
    unfold val at hs ⊢
    simp only [List.map_cons, Nat.ofDigits_reverse_cons, List.length_map, List.length_cons,
      pow_succ]
    simp only [Nat.mul_add, ← Nat.mul_assoc] at hm
    omega

private theorem val_lt {b : ℕ} (hb : 1 < b) {ds : List ℕ} (h : ∀ d ∈ ds, d < b) :
    val b ds < b ^ ds.length := by
  simpa only [List.length_reverse, val] using Nat.ofDigits_lt_base_pow_length (l := ds.reverse) hb
    (fun d hd => h d (List.mem_reverse.mp hd))

-- Splitting at a place of value `m` leaves a carry of zero or one from the lower digits.
private theorem split_carry {m x y z u v : ℕ} (hx : x < m) (hy : y < m) (hz : z < m)
    (h : x + y + m * u = z + m * v) : ∃ r ≤ 1, x + y = z + m * r ∧ u + r = v := by
  have huv : u ≤ v := by
    by_contra! hlt
    have := Nat.mul_le_mul_left m hlt
    rw [Nat.mul_succ] at this
    omega
  have hvu : v ≤ u + 1 := by
    by_contra! hlt
    have := Nat.mul_le_mul_left m hlt
    rw [Nat.mul_succ, Nat.mul_succ] at this
    omega
  rcases eq_or_lt_of_le huv with he | he
  · subst v
    exact ⟨0, by decide, by simp; omega, rfl⟩
  · obtain rfl : v = u + 1 := by omega
    rw [Nat.mul_succ] at h
    exact ⟨1, le_rfl, by omega, rfl⟩

private def Small (b : ℕ) (e : Col) : Prop :=
  e.1 ≤ 2 * b ∧ leftD e ≤ 2 * b ∧ rightD e ≤ 2 * b ∧ resultD e ≤ 2 * b ∧
    e.2.2.2.2.1 ≤ 2 * b ∧ e.2.2.2.2.2 ≤ 2 * b

private theorem chain_complete {b : ℕ} (hb : 1 < b) {xs ys zs : List ℕ}
    (hx : ∀ x ∈ xs, x < b) (hy : ∀ y ∈ ys, y < b) (hz : ∀ z ∈ zs, z < b)
    (hxy : ys.length = xs.length) (hxz : zs.length = xs.length) {k : ℕ} (hk : k ≤ 1)
    (he : val b xs + val b ys = val b zs + b ^ xs.length * k) :
    ∃ cs : List Col, cs.map leftD = xs ∧ cs.map rightD = ys ∧ cs.map resultD = zs ∧
      (∀ e ∈ cs, Small b e) ∧ ∀ p, Step b p k → Chain b p cs := by
  induction xs generalizing ys zs k with
  | nil =>
    simp only [List.length_nil, List.length_eq_zero_iff] at hxy hxz
    subst ys zs
    have hk₀ : k = 0 := by simpa [val] using he.symm
    subst k
    exact ⟨[], rfl, rfl, rfl, by simp, fun _ h => .cons h .nil⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at hxy
    | cons y ys =>
    cases zs with
    | nil => simp at hxz
    | cons z zs =>
    simp only [List.length_cons, Nat.succ.injEq] at hxy hxz
    simp only [List.forall_mem_cons] at hx hy hz
    have hs : val b xs + val b ys + b ^ xs.length * (x + y) =
        val b zs + b ^ xs.length * (z + b * k) := by
      simp only [val, Nat.ofDigits_reverse_cons, hxy, hxz, List.length_cons, pow_succ,
        Nat.mul_add, ← Nat.mul_assoc] at he ⊢
      omega
    obtain ⟨r, hr, ht, hd⟩ := split_carry (val_lt hb hx.2) (hxy ▸ val_lt hb hy.2 :
      val b ys < b ^ xs.length) (hxz ▸ val_lt hb hz.2 : val b zs < b ^ xs.length) hs
    obtain ⟨cs, h₁, h₂, h₃, hsmall, hc⟩ := ih hx.2 hy.2 hz.2 hxy hxz hr ht
    let e : Col := (k, x, y, z, x + y, x + y + r)
    have hstep : Step b e r := by
      refine ⟨rfl, rfl, ?_⟩
      rcases Nat.eq_zero_or_pos k with h | h
      · exact Or.inl ⟨h, by simpa [h, e] using hd.symm⟩
      · have hk' : k = 1 := by omega
        exact Or.inr ⟨hk', by simpa [hk', e] using hd.symm⟩
    refine ⟨e :: cs, by simp [e, h₁], by simp [e, h₂], by simp [e, h₃], ?_,
      fun p hp => .cons hp (hc e hstep)⟩
    rw [List.forall_mem_cons]
    exact ⟨by dsimp [Small, e, leftD, rightD, resultD]; omega, hsmall⟩

/-! ### The table and rows of the certificate -/

-- A row consists of its leading zero padding and its actual digits. The assignment table
-- uses pairs of letters and digits rather than an array indexed by letter or base.
private abbrev Cert := List (ℕ × ℕ) × List Col ×
  (List ℕ × List ℕ) × (List ℕ × List ℕ) × (List ℕ × List ℕ)
private abbrev Data := CryptarithmInstance × Cert

private def Good (b : ℕ) (t : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ t, e.2 < b ∧ ∀ d ∈ t, (e.1 = d.1 ↔ e.2 = d.2)

private def RowOk (t : List (ℕ × ℕ)) (cs : List Col) (get : Col → ℕ) (w : List ℕ)
    (r : List ℕ × List ℕ) : Prop :=
  w ≠ [] ∧ (∀ d ∈ r.1, d = 0) ∧
    List.Forall₂ (fun x d => ∃ e ∈ t, e.1 = x ∧ e.2 = d) w r.2 ∧
    List.Forall₂ (fun e d => get e = d) cs (r.1 ++ r.2)

private def Valid (q : Data) : Prop :=
  let i := q.1
  let t := q.2.1
  let cs := q.2.2.1
  1 < i.1 ∧ Good i.1 t ∧ Chain i.1 blank cs ∧
    RowOk t cs leftD i.2.1 q.2.2.2.1 ∧ RowOk t cs rightD i.2.2.1 q.2.2.2.2.1 ∧
    RowOk t cs resultD i.2.2.2 q.2.2.2.2.2

private theorem checksRow {get : Col → ℕ} (hg : Reads get) {w : Data → List ℕ} (hw : Reads w)
    {r : Data → List ℕ × List ℕ} (hr : Reads r) :
    Checks fun q : Data => RowOk q.2.1 q.2.2.1 get (w q) (r q) := by
  have h : Reads (fun q : Data => q) := Reads.self
  have hrow : Reads (fun q => (r q).1 ++ (r q).2) := by
    obtain ⟨_, hf, h₁⟩ := hr.fst
    obtain ⟨_, hg, h₂⟩ := hr.snd
    exact ⟨_, polyAppend hf hg, fun h => decodeAppend (h₁ h) (h₂ h)⟩
  unfold RowOk
  apply Checks.and
  · simpa using (Checks.lengthEq hw (Reads.const 0)).not
  apply Checks.and
  · apply Checks.all hr.fst
    exact Checks.eq Reads.self.snd (Reads.const 0)
  apply Checks.and
  · refine BusRouting.Reads.zip hw hr.snd (p := fun q x d => ∃ e ∈ q.2.1, e.1 = x ∧ e.2 = d) ?_
    apply Checks.any h.snd.fst.lift
    exact (Checks.eq Reads.self.snd.fst Reads.self.fst.snd.fst).and
      (Checks.eq Reads.self.snd.snd Reads.self.fst.snd.snd)
  · refine BusRouting.Reads.zip h.snd.snd.fst hrow (p := fun _ e d => get e = d) ?_
    have a : Reads (fun p : Data × Col × ℕ => p) := Reads.self
    exact Checks.eq (Decoded.Reads.comp a.snd.fst hg) a.snd.snd

private theorem checksValid : Checks Valid := by
  have h : Reads (fun q : Data => q) := Reads.self
  have hb := h.fst.fst
  have ht := h.snd.fst
  have hc := h.snd.snd.fst
  have hr := h.snd.snd.snd
  have he : Reads (fun e : Col => e) := Reads.self
  unfold Valid Good Chain
  apply Checks.and (Checks.lt (Reads.const 1) hb)
  apply Checks.and
  · apply Checks.all ht
    apply Checks.and (Checks.lt Reads.self.snd.snd hb.lift)
    apply Checks.all ht.lift
    have d : Reads (fun p : (Data × ℕ × ℕ) × (ℕ × ℕ) => p) := Reads.self
    have hx := Checks.eq d.fst.snd.fst d.snd.fst
    have hy := Checks.eq d.fst.snd.snd d.snd.snd
    simpa only [iff_iff_implies_and_implies] using (hx.imp hy).and (hy.imp hx)
  apply Checks.and
  · refine BusRouting.Reads.zip (BusRouting.Reads.cons (Reads.const blank) hc)
      (BusRouting.Reads.snoc hc (Reads.const blank)) (p := fun q e f => Step q.1.1 e f.1) ?_
    have a : Reads (fun p : Data × Col × Col => p) := Reads.self
    have e := a.snd.fst
    have z := e.snd.snd.snd.fst
    have sums := e.snd.snd.snd.snd
    exact (Checks.eq (Decoded.Reads.add e.snd.fst e.snd.snd.fst) sums.fst).and
      ((Checks.eq (Decoded.Reads.add sums.fst a.snd.snd.fst) sums.snd).and
        (((Checks.eq e.fst (Reads.const 0)).and (Checks.eq z sums.snd)).or
          ((Checks.eq e.fst (Reads.const 1)).and
            (Checks.eq (Decoded.Reads.add z a.fst.fst.fst) sums.snd))))
  exact (checksRow he.snd.fst h.fst.snd.fst hr.fst).and
    ((checksRow he.snd.snd.fst h.fst.snd.snd.fst hr.snd.fst).and
      (checksRow he.snd.snd.snd.fst h.fst.snd.snd.snd hr.snd.snd))

private theorem row_sound {b : ℕ} {t : List (ℕ × ℕ)} {cs : List Col} {get : Col → ℕ}
    {w : List ℕ} {r : List ℕ × List ℕ} {f : ℕ → ℕ} (hf : ∀ x d, (x, d) ∈ t → f x = d)
    (h : RowOk t cs get w r) :
    (∀ x ∈ w, (x, f x) ∈ t) ∧ val b (cs.map get) = wordValue b f w := by
  obtain ⟨-, hz, hm, hc⟩ := h
  have hm' : ∀ {u ds : List ℕ}, List.Forall₂ (fun x d => ∃ e ∈ t, e.1 = x ∧ e.2 = d) u ds →
      (∀ x ∈ u, (x, f x) ∈ t) ∧ ds = u.map f := by
    intro u ds hrel
    induction hrel with
    | nil => simp
    | @cons x d u ds hxd _ ih =>
      obtain ⟨⟨a, v⟩, hv, rfl, rfl⟩ := hxd
      simp only [List.forall_mem_cons, List.map_cons, List.cons.injEq]
      exact ⟨⟨by rw [hf a v hv]; exact hv, ih.1⟩, (hf a v hv).symm, ih.2⟩
  obtain ⟨hmem, hd⟩ := hm' hm
  have he : cs.map get = r.1 ++ r.2 := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    exact hc
  refine ⟨hmem, ?_⟩
  rw [he, hd, List.eq_replicate_of_mem hz]
  simp [val, wordValue]

private theorem sound {i : CryptarithmInstance} {c : Cert} (h : Valid (i, c)) :
    WellFormed i ∧ CryptarithmFeasible i := by
  classical
  obtain ⟨t, cs, rx, ry, rz⟩ := c
  obtain ⟨hb, ht, hc, hx, hy, hz⟩ := h
  let f (x : ℕ) := if h : ∃ d, (x, d) ∈ t then h.choose else 0
  have hf : ∀ x d, (x, d) ∈ t → f x = d := by
    intro x d hd
    have he : ∃ v, (x, v) ∈ t := ⟨d, hd⟩
    rw [show f x = he.choose by simp [f, he]]
    exact ((ht _ he.choose_spec).2 _ hd).mp rfl
  obtain ⟨mx, ex⟩ := row_sound (b := i.1) hf hx
  obtain ⟨my, ey⟩ := row_sound (b := i.1) hf hy
  obtain ⟨mz, ez⟩ := row_sound (b := i.1) hf hz
  have hm : ∀ x ∈ letters i, (x, f x) ∈ t := by
    simp only [letters, List.forall_mem_append]
    exact ⟨⟨mx, my⟩, mz⟩
  have hd : ∀ x ∈ letters i, f x < i.1 := fun x h => (ht _ (hm x h)).1
  have hi : Set.InjOn f {x | x ∈ letters i} := fun x hx y hy =>
    ((ht _ (hm x hx)).2 _ (hm y hy)).mpr
  refine ⟨⟨hb, hx.1, hy.1, hz.1, ?_⟩, f, hd, hi, ?_⟩
  · rw [← List.toFinset_card_of_nodup (List.nodup_dedup _), ← Finset.card_range i.1]
    apply Finset.card_le_card_of_injOn f
    · intro x hmem
      exact Finset.mem_range.mpr (hd x (by simpa using hmem))
    · exact hi.mono (by intro x hmem; simpa using hmem)
  · obtain ⟨k, hstep, he⟩ := chain_sound hc
    have hk : k = 0 := by simpa [Step, blank, leftD, rightD, resultD] using hstep
    rw [← ex, ← ey, ← ez]
    simpa [hk] using he

/-! ### Building a short certificate -/

private def row (n : ℕ) (f : ℕ → ℕ) (w : List ℕ) : List ℕ × List ℕ :=
  (List.replicate (n - w.length) 0, w.map f)

private def padded (n : ℕ) (f : ℕ → ℕ) (w : List ℕ) : List ℕ :=
  (row n f w).1 ++ (row n f w).2

private theorem row_spec {b n : ℕ} (hb : 1 < b) {f : ℕ → ℕ} {w : List ℕ}
    (hw : w.length ≤ n) (hf : ∀ x ∈ w, f x < b) :
    (padded n f w).length = n ∧ (∀ d ∈ padded n f w, d < b) ∧
      val b (padded n f w) = wordValue b f w := by
  refine ⟨by simp [padded, row, Nat.sub_add_cancel hw], ?_, by simp [padded, row, val, wordValue]⟩
  simp only [padded, row, List.forall_mem_append, List.forall_mem_map]
  exact ⟨fun d hd => (List.mem_replicate.mp hd).2 ▸ (by omega : 0 < b), hf⟩

private def table (f : ℕ → ℕ) (w : List ℕ) : List (ℕ × ℕ) := w.map fun x => (x, f x)

private theorem row_ok {f : ℕ → ℕ} {ls w : List ℕ} {cs : List Col} {get : Col → ℕ} {n : ℕ}
    (hw : w ≠ []) (hsub : w ⊆ ls) (hc : cs.map get = padded n f w) :
    RowOk (table f ls) cs get w (row n f w) := by
  refine ⟨hw, fun _ h => (List.mem_replicate.mp h).2, ?_, ?_⟩
  · simp only [row, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun x hx => ⟨(x, f x), List.mem_map_of_mem (f := fun a => (a, f a)) (hsub hx), rfl, rfl⟩
  · rw [← List.forall₂_map_left_iff (R := Eq) (f := get), List.forall₂_eq_eq_eq]
    exact hc

private theorem col_length {m b : ℕ} (hb : (2 * b).size ≤ m + 2) {e : Col} (he : Small b e) :
    (bitEncode e).length ≤ 11 * (m + 2) + 5 := by
  obtain ⟨k, x, y, z, u, v⟩ := e
  obtain ⟨hk, hx, hy, hz, hu, hv⟩ := he
  have hs : ∀ a ≤ 2 * b, a.size ≤ m + 2 := fun _ ha => (Nat.size_le_size ha).trans hb
  have h₀ := hs k hk
  have h₁ := hs x hx
  have h₂ := hs y hy
  have h₃ := hs z hz
  have h₄ := hs u hu
  have h₅ := hs v hv
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

private theorem row_length {m n : ℕ} (hn : n ≤ m) {f : ℕ → ℕ} {w : List ℕ}
    (hw : w.length ≤ n) (hf : ∀ x ∈ w, (f x).size ≤ m + 2) :
    (bitEncode (row n f w)).length ≤ 2 * (m * (2 * (m + 2) + 1)) + 1 := by
  have hz := list_nat_encode_length_le (List.replicate (n - w.length) 0) (m + 2)
    (fun _ h => by rw [(List.mem_replicate.mp h).2]; simp)
  have hd := list_nat_encode_length_le (w.map f) (m + 2) (by simpa using hf)
  rw [List.length_replicate] at hz
  rw [List.length_map] at hd
  simp only [length_bitEncode_prod, row]
  have h := Nat.mul_le_mul_right (2 * (m + 2) + 1) hn
  rw [← Nat.sub_add_cancel hw, Nat.add_mul] at h
  omega

private theorem complete {s : Bits} {i : CryptarithmInstance} (h : bitDecode s = some i)
    (hw : WellFormed i) (hf : CryptarithmFeasible i) :
    ∃ c : Cert, (bitEncode c).length ≤ 150 * (s.length + 1) ^ 2 ∧ Valid (i, c) := by
  obtain ⟨b, x, y, z⟩ := i
  let ls := x ++ y ++ z
  let n := ls.length
  obtain ⟨hb, hx, hy, hz, -⟩ := hw
  obtain ⟨f, hd, hi, he⟩ := hf
  change 1 < b at hb
  change ∀ a ∈ ls, f a < b at hd
  change Set.InjOn f {a | a ∈ ls} at hi
  obtain ⟨p, r, hs, hp, hr⟩ := decoded_pair_parts h
  obtain ⟨u, t, rfl, hu, ht⟩ := decoded_pair_parts hr
  obtain ⟨v, w, rfl, hv, hw⟩ := decoded_pair_parts ht
  have hls : bitDecode (u ++ v ++ w) = some ls := decodeAppend (decodeAppend hu hv) hw
  have hs' := congrArg List.length hs
  simp only [List.length_append, length_delimit] at hs'
  have hlen : (u ++ v ++ w).length < s.length := by simp only [List.length_append]; omega
  have hn : n ≤ s.length := (decoded_list_length_le hls).trans hlen.le
  have hbase : (2 * b).size ≤ s.length + 2 := by
    have hsize := size_decodeNat_le p
    rw [Option.some.inj hp] at hsize
    rw [Nat.size_le, pow_succ' 2 (s.length + 1)]
    apply Nat.mul_lt_mul_of_pos_left _ (by decide)
    exact Nat.size_le.mp (hsize.trans (by omega))
  -- The base frame leaves room for the extra bit a noncanonical letter may need.
  have ha : ∀ a ∈ ls, a.size ≤ s.length := by
    have hsum := sum_le_of_decode (fun d : ℕ => d.size - 1) (fun q d hq => by
      have := size_decodeNat_le q
      rw [Option.some.inj hq] at this
      omega) hls
    intro a ha
    have : a.size - 1 < s.length :=
      (List.le_sum_of_mem (List.mem_map_of_mem ha)).trans_lt (hsum.trans_lt hlen)
    omega
  have sx : x ⊆ ls := by intro a h; simp [ls, h]
  have sy : y ⊆ ls := by intro a h; simp [ls, h]
  have sz : z ⊆ ls := by intro a h; simp [ls, h]
  have lx : x.length ≤ n := by simp [n, ls]; omega
  have ly : y.length ≤ n := by simp [n, ls]; omega
  have lz : z.length ≤ n := by simp [n, ls]
  obtain ⟨nx, dx, ex⟩ := row_spec hb lx (fun a ha => hd a (sx ha))
  obtain ⟨ny, dy, ey⟩ := row_spec hb ly (fun a ha => hd a (sy ha))
  obtain ⟨nz, dz, ez⟩ := row_spec hb lz (fun a ha => hd a (sz ha))
  obtain ⟨cs, cx, cy, cz, hc, hchain⟩ := chain_complete hb dx dy dz (ny.trans nx.symm)
    (nz.trans nx.symm) (Nat.zero_le 1) (by rw [ex, ey, ez, mul_zero, add_zero]; exact he)
  refine ⟨(table f ls, cs, row n f x, row n f y, row n f z), ?_, hb, ?_,
    hchain blank (by simp [Step, leftD, rightD, resultD]), row_ok hx sx cx,
    row_ok hy sy cy, row_ok hz sz cz⟩
  · have hsize : ∀ a ∈ ls, (f a).size ≤ s.length + 2 := by
      intro a hmem
      have := hd a hmem
      exact (Nat.size_le_size (show f a ≤ 2 * b by omega)).trans hbase
    have ht : (bitEncode (table f ls)).length ≤ s.length * (2 * (3 * s.length + 3) + 1) := by
      refine (length_bitEncode_list_le (m := 3 * s.length + 3) ?_).trans
        (Nat.mul_le_mul_right _ (by simpa only [table, List.length_map] using hn))
      intro e hem
      obtain ⟨a, hm, rfl⟩ := List.mem_map.mp hem
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      have := hsize a hm
      have := ha a hm
      omega
    have hlen : cs.length = n := by simpa using (congrArg List.length cx).trans nx
    have hcols := (length_bitEncode_list_le (l := cs) fun e he =>
      col_length hbase (hc e he)).trans (Nat.mul_le_mul_right _ (hlen.le.trans hn))
    have rx := row_length hn lx (fun a h => hsize a (sx h))
    have ry := row_length hn ly (fun a h => hsize a (sy h))
    have rz := row_length hn lz (fun a h => hsize a (sz h))
    simp only [length_bitEncode_prod] at rx ry rz ⊢
    nlinarith
  · intro e hem
    obtain ⟨a, hm, rfl⟩ := List.mem_map.mp hem
    refine ⟨hd a hm, ?_⟩
    intro d hdm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hdm
    exact ⟨congrArg f, hi hm hu⟩

/-- **CRYPTARITHM belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem cryptarithm_mem_NP : cryptarithmDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hr : PolyDecodable (List ℕ × List ℕ) := polyDecodable_prod hl hl
  have hi : PolyDecodable CryptarithmInstance :=
    polyDecodable_prod hn (polyDecodable_prod hl hr)
  have he : PolyDecodable Col := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn))
    (polyDecodable_prod (polyDecodable_list he) (polyDecodable_prod hr (polyDecodable_prod hr hr)))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ CryptarithmFeasible i)
    (check := fun i c => Valid (i, c)) hi hc (Polynomial.C 150 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checksValid (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := CryptarithmInstance) x <;> simp [cryptarithmDec, hx]
  · obtain ⟨c, hlen, hc⟩ := complete hx hg.1 hg.2
    exact ⟨c, hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.Cryptarithm
