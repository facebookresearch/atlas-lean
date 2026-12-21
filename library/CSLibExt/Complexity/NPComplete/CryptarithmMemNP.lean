/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CryptarithmDefs
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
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
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph
  (frames_of_decode polyNatAdd size_decodeNat_le length_encode_list_le)

/-! ### Reading predicates on decoded data through the frame loops -/

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

-- Keep the actual bitstring maps alongside their proofs, so the verifier can run the
-- composite test directly. Readers preserve decoding, not necessarily canonical encoding.
private structure Reads (f : α → β) where
  run : Bits → Bits
  poly : IsPolyTime run
  correct : ∀ s a, bitDecode s = some a → bitDecode (run s) = some (f a)

private structure Checks (P : α → Prop) where
  run : Bits → Bool
  poly : IsPolyTime run
  correct : ∀ s a, bitDecode s = some a → (run s = true ↔ P a)

private def input : Reads (fun a : α => a) where
  run := id
  poly := ⟨Turing.idComputableInPolyTime bitEncode⟩
  correct _ _ h := h

private def constRead (b : β) : Reads (fun _ : α => b) where
  run _ := bitEncode b
  poly := polyConst _
  correct _ _ _ := bitDecode_bitEncode b

private def Reads.comp {f : α → β} {g : β → γ} (u : Reads f) (v : Reads g) :
    Reads fun a => g (f a) where
  run := v.run ∘ u.run
  poly := u.poly.comp v.poly
  correct s a ha := v.correct _ _ (u.correct s a ha)

variable {pair : α → β × γ}

private def Reads.fst (r : Reads pair) : Reads fun a => (pair a).1 where
  run := firstFrame ∘ r.run
  poly := r.poly.comp polyFirstFrame
  correct s a h := (decode_pair_fields (r.correct s a h)).1

private def Reads.snd (r : Reads pair) : Reads fun a => (pair a).2 where
  run := afterFrame ∘ r.run
  poly := r.poly.comp polyAfterFrame
  correct s a h := (decode_pair_fields (r.correct s a h)).2

private def Reads.append {f g : α → List β} (hf : Reads f) (hg : Reads g) :
    Reads (fun a => f a ++ g a) where
  run s := hf.run s ++ hg.run s
  poly := polyAppend hf.poly hg.poly
  correct s a h := by
    obtain ⟨xs, hx, hxs⟩ := frames_of_decode (hf.correct s a h)
    obtain ⟨ys, hy, hys⟩ := frames_of_decode (hg.correct s a h)
    change (undelimitBlocks (hf.run s ++ hg.run s)).bind (List.mapM bitDecode) = _
    rw [hx, hy, ← List.flatten_append, ← List.map_append, undelimitBlocks_flatten_delimit,
      Option.bind_some]
    exact List.mapM_eq_some_iff_forall₂.mpr (List.rel_append hxs hys)

variable {f g k : α → ℕ}

private def Reads.eq (u : Reads f) (v : Reads g) : Checks fun a => f a = g a where
  run s := decide (decodeNat (u.run s) = decodeNat (v.run s))
  poly := polyNatEq u.poly v.poly
  correct s a h := by
    rw [decide_eq_true_eq, Option.some.inj (u.correct s a h), Option.some.inj (v.correct s a h)]

private def Reads.lt (u : Reads f) (v : Reads g) : Checks fun a => f a < g a where
  run s := decide (decodeNat (u.run s) < decodeNat (v.run s))
  poly := polyNatLt u.poly v.poly
  correct s a h := by
    rw [decide_eq_true_eq, Option.some.inj (u.correct s a h), Option.some.inj (v.correct s a h)]

private def Reads.add (u : Reads f) (v : Reads g) (w : Reads k) : Checks fun a => f a + g a = k a
    where
  run s := decide (decodeNat (u.run s) + decodeNat (v.run s) = decodeNat (w.run s))
  poly := polyNatAdd u.poly v.poly w.poly
  correct s a h := by
    rw [decide_eq_true_eq, Option.some.inj (u.correct s a h), Option.some.inj (v.correct s a h),
      Option.some.inj (w.correct s a h)]

private def Reads.nonempty {l : α → List β} (u : Reads l) : Checks fun a => l a ≠ [] where
  run s := frameLt [] (u.run s)
  poly := polyFrameLt (polyConst []) u.poly
  correct s a h := by
    rw [frameLt_decode (u.correct s a h), decide_eq_true_eq]
    exact List.length_pos_iff

variable {P Q : α → Prop}

private def Checks.and (u : Checks P) (v : Checks Q) : Checks fun a => P a ∧ Q a where
  run s := u.run s && v.run s
  poly := IsPolyTime.combine Bool.and u.poly v.poly
  correct s a h := by rw [Bool.and_eq_true, u.correct s a h, v.correct s a h]

private def Checks.or (u : Checks P) (v : Checks Q) : Checks fun a => P a ∨ Q a where
  run s := u.run s || v.run s
  poly := IsPolyTime.combine Bool.or u.poly v.poly
  correct s a h := by rw [Bool.or_eq_true, u.correct s a h, v.correct s a h]

private def Checks.iff (u : Checks P) (v : Checks Q) : Checks fun a => P a ↔ Q a where
  run s := u.run s == v.run s
  poly := IsPolyTime.combine (· == ·) u.poly v.poly
  correct s a h := by rw [beq_iff_eq, Bool.eq_iff_iff, u.correct s a h, v.correct s a h]

-- A context and an element are passed together to each inner test.
private theorem pack_decode {s t : Bits} {a : α} {b : β} :
    bitDecode (delimit s ++ t) = some (a, b) ↔ bitDecode s = some a ∧ bitDecode t = some b := by
  simp [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit,
    Option.bind_eq_some_iff, Option.map_eq_some_iff]

private def Reads.all {f : α → List β} (hf : Reads f) (R : α → β → Prop)
    (hr : Checks fun p : α × β => R p.1 p.2) : Checks fun a => ∀ b ∈ f a, R a b := by
  classical
  obtain ⟨u, hu, h₁⟩ := hf
  obtain ⟨v, hv, h₂⟩ := hr
  let test := fun s t => v (delimit s ++ t)
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := test) ((polyPack polyFirstFrame polyAfterFrame).comp hv) hid hu,
    fun s a h => ?_⟩
  have he : allF test s (u s) = (f a).all fun b => decide (R a b) := by
    refine allF_decode (h₁ s a h) fun t b hb => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact h₂ _ _ (pack_decode.mpr ⟨h, hb⟩)
  simp only [he, List.all_eq_true, decide_eq_true_eq]

private def Reads.any {f : α → List β} (hf : Reads f) (R : α → β → Prop)
    (hr : Checks fun p : α × β => R p.1 p.2) : Checks fun a => ∃ b ∈ f a, R a b := by
  classical
  obtain ⟨u, hu, h₁⟩ := hf
  obtain ⟨v, hv, h₂⟩ := hr
  let test := fun s t => v (delimit s ++ t)
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := test) ((polyPack polyFirstFrame polyAfterFrame).comp hv) hid hu,
    fun s a h => ?_⟩
  have he : anyF test s (u s) = (f a).any fun b => decide (R a b) := by
    refine anyF_decode (h₁ s a h) fun t b hb => ?_
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact h₂ _ _ (pack_decode.mpr ⟨h, hb⟩)
  simp only [he, List.any_eq_true, decide_eq_true_eq]

private def Reads.zip {f : α → List β} {g : α → List γ} (hf : Reads f) (hg : Reads g)
    (R : α → β → γ → Prop) (hr : Checks fun p : α × β × γ => R p.1 p.2.1 p.2.2) :
    Checks fun a => List.Forall₂ (R a) (f a) (g a) := by
  classical
  obtain ⟨u, hu, h₁⟩ := hf
  obtain ⟨v, hv, h₂⟩ := hg
  obtain ⟨w, hw, h₃⟩ := hr
  let test := fun s t r => w (delimit s ++ (delimit t ++ r))
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have ht := polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
    (polyAfterFrame.comp polyAfterFrame))
  refine ⟨_, polyAll2 (P := test) (ht.comp hw) hid hu hv, fun s a h => ?_⟩
  have he := all2_decode (P := test) (c := s) (Q := fun b c => decide (R a b c))
    (h₁ s a h) (h₂ s a h) (by
      intro t r b c hb hc
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact h₃ _ _ (pack_decode.mpr ⟨h, pack_decode.mpr ⟨hb, hc⟩⟩))
  simp only [he, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
    List.forall₂_iff_zip]

end Tests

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

private def checksRow {get : Col → ℕ} (hg : Reads get) {w : Data → List ℕ} (hw : Reads w)
    {r : Data → List ℕ × List ℕ} (hr : Reads r) :
    Checks fun q : Data => RowOk q.2.1 q.2.2.1 get (w q) (r q) := by
  have h : Reads (fun q : Data => q) := input
  refine hw.nonempty.and ((hr.fst.all (fun _ d => d = 0) ?_).and
    ((hw.zip hr.snd (fun q x d => ∃ e ∈ q.2.1, e.1 = x ∧ e.2 = d) ?_).and
      (h.snd.snd.fst.zip (hr.fst.append hr.snd) (fun _ e d => get e = d) ?_)))
  · have a : Reads (fun p : Data × ℕ => p) := input
    exact a.snd.eq (constRead 0)
  · have a : Reads (fun p : Data × ℕ × ℕ => p) := input
    refine a.fst.snd.fst.any (fun p e => e.1 = p.2.1 ∧ e.2 = p.2.2) ?_
    have d : Reads (fun p : (Data × ℕ × ℕ) × (ℕ × ℕ) => p) := input
    exact (d.snd.fst.eq d.fst.snd.fst).and (d.snd.snd.eq d.fst.snd.snd)
  · have a : Reads (fun p : Data × Col × ℕ => p) := input
    exact (a.snd.fst.comp hg).eq a.snd.snd

private def checksValid : Checks Valid := by
  have h : Reads (fun q : Data => q) := input
  have hb := h.fst.fst
  have ht := h.snd.fst
  have hc := h.snd.snd.fst
  have hr := h.snd.snd.snd
  have he : Reads (fun e : Col => e) := input
  refine ((constRead 1).lt hb).and ((ht.all
    (fun q e => e.2 < q.1.1 ∧ ∀ d ∈ q.2.1, (e.1 = d.1 ↔ e.2 = d.2)) ?_).and
    ((((constRead [blank]).append hc).zip (hc.append (constRead [blank]))
      (fun q e f => Step q.1.1 e f.1) ?_).and
      ((checksRow he.snd.fst h.fst.snd.fst hr.fst).and
        ((checksRow he.snd.snd.fst h.fst.snd.snd.fst hr.snd.fst).and
          (checksRow he.snd.snd.snd.fst h.fst.snd.snd.snd hr.snd.snd)))))
  · have a : Reads (fun p : Data × ℕ × ℕ => p) := input
    refine (a.snd.snd.lt a.fst.fst.fst).and (a.fst.snd.fst.all
      (fun p d => (p.2.1 = d.1 ↔ p.2.2 = d.2)) ?_)
    have d : Reads (fun p : (Data × ℕ × ℕ) × (ℕ × ℕ) => p) := input
    exact (d.fst.snd.fst.eq d.snd.fst).iff (d.fst.snd.snd.eq d.snd.snd)
  · have a : Reads (fun p : Data × Col × Col => p) := input
    have e := a.snd.fst
    have z := e.snd.snd.snd.fst
    have sums := e.snd.snd.snd.snd
    exact (e.snd.fst.add e.snd.snd.fst sums.fst).and
      ((sums.fst.add a.snd.snd.fst sums.snd).and
        (((e.fst.eq (constRead 0)).and (z.eq sums.snd)).or
          ((e.fst.eq (constRead 1)).and (z.add a.fst.fst.fst sums.snd))))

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

-- A decoded letter can use one more bit than its raw payload, even when the latter is
-- noncanonical. The delimiter of its frame already pays for this extra bit.
private theorem letter_size {s : Bits} {w : List ℕ} (h : bitDecode s = some w) :
    ∀ a ∈ w, a.size ≤ s.length := by
  obtain ⟨bs, rfl, hs⟩ := frames_of_decode h
  clear h
  induction hs with
  | nil => simp
  | @cons p a ps as ha _ ih =>
    have hb := size_decodeNat_le p
    rw [Option.some.inj ha] at hb
    simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
      List.forall_mem_cons]
    exact ⟨by omega, fun d hd => (ih d hd).trans (by omega)⟩

private theorem input_bounds {s : Bits} {i : CryptarithmInstance} (h : bitDecode s = some i) :
    (letters i).length ≤ s.length ∧ (2 * i.1).size ≤ s.length + 2 ∧
      ∀ x ∈ letters i, x.size ≤ s.length := by
  obtain ⟨b, x, y, z⟩ := i
  obtain ⟨p, r, rfl, hp, hr⟩ := decoded_pair_parts h
  obtain ⟨u, t, rfl, hx, ht⟩ := decoded_pair_parts hr
  obtain ⟨v, w, rfl, hy, hz⟩ := decoded_pair_parts ht
  have hb := size_decodeNat_le p
  rw [Option.some.inj hp] at hb
  have hb' : (2 * b).size ≤ p.length + 2 := by
    rw [Nat.size_le, pow_succ' 2 (p.length + 1)]
    exact Nat.mul_lt_mul_of_pos_left (Nat.size_le.mp hb) (by decide)
  have h₁ := decoded_list_length_le hx
  have h₂ := decoded_list_length_le hy
  have h₃ := decoded_list_length_le hz
  simp only [letters, List.length_append, length_delimit, List.forall_mem_append]
  exact ⟨by omega, by omega, ⟨fun a ha => (letter_size hx a ha).trans (by omega),
    fun a ha => (letter_size hy a ha).trans (by omega)⟩,
    fun a ha => (letter_size hz a ha).trans (by omega)⟩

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
  change (delimit (bitEncode k) ++ (delimit (bitEncode x) ++ (delimit (bitEncode y) ++
    (delimit (bitEncode z) ++ (delimit (bitEncode u) ++ bitEncode v))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem row_length {m n : ℕ} (hn : n ≤ m) {f : ℕ → ℕ} {w : List ℕ}
    (hw : w.length ≤ n) (hf : ∀ x ∈ w, (f x).size ≤ m + 2) :
    (bitEncode (row n f w)).length ≤ 2 * (m * (2 * (m + 2) + 1)) + 1 := by
  have hz := list_nat_encode_length_le (List.replicate (n - w.length) 0) (m + 2)
    (fun _ h => by rw [(List.mem_replicate.mp h).2]; simp)
  have hd := list_nat_encode_length_le (w.map f) (m + 2) (by simpa using hf)
  rw [List.length_replicate] at hz
  rw [List.length_map] at hd
  change (delimit (bitEncode (List.replicate (n - w.length) 0)) ++ bitEncode (w.map f)).length ≤ _
  rw [List.length_append, length_delimit]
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
  obtain ⟨hn, hbase, ha⟩ := input_bounds h
  change n ≤ s.length at hn
  change (2 * b).size ≤ s.length + 2 at hbase
  change ∀ a ∈ ls, a.size ≤ s.length at ha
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
      refine (length_encode_list_le (3 * s.length + 3) _ ?_).trans
        (Nat.mul_le_mul_right _ (by simpa only [table, List.length_map] using hn))
      intro e hem
      obtain ⟨a, hm, rfl⟩ := List.mem_map.mp hem
      change (delimit (bitEncode a) ++ bitEncode (f a)).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      have := hsize a hm
      have := ha a hm
      omega
    have hlen : cs.length = n := by simpa using (congrArg List.length cx).trans nx
    have hcols := (length_encode_list_le _ cs (fun e he => col_length hbase (hc e he))).trans
      (Nat.mul_le_mul_right _ (hlen.le.trans hn))
    have rx := row_length hn lx (fun a h => hsize a (sx h))
    have ry := row_length hn ly (fun a h => hsize a (sy h))
    have rz := row_length hn lz (fun a h => hsize a (sz h))
    change (delimit (bitEncode (table f ls)) ++ (delimit (bitEncode cs) ++
      (delimit (bitEncode (row n f x)) ++ (delimit (bitEncode (row n f y)) ++
        bitEncode (row n f z))))).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith
  · intro e hem
    obtain ⟨a, hm, rfl⟩ := List.mem_map.mp hem
    refine ⟨hd a hm, ?_⟩
    intro d hdm
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hdm
    exact ⟨congrArg f, hi hm hu⟩

/-! ### The verifier rejects all malformed encodings -/

private def verifyColumns (p : Bits × Bits) : Bool :=
  (bitDecode (α := CryptarithmInstance) p.1).isSome &&
    (bitDecode (α := Cert) p.2).isSome && checksValid.run (delimit p.1 ++ p.2)

private theorem isPolyTime_verifyColumns : IsPolyTime verifyColumns := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hl := polyDecodable_list hn
  have hr : PolyDecodable (List ℕ × List ℕ) := polyDecodable_prod hl hl
  have hi : PolyDecodable CryptarithmInstance :=
    polyDecodable_prod hn (polyDecodable_prod hl hr)
  have he : PolyDecodable Col := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))))
  have hc : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn hn))
    (polyDecodable_prod (polyDecodable_list he) (polyDecodable_prod hr (polyDecodable_prod hr hr)))
  have h := IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw))
    ((polyPack hx hw).comp checksValid.poly)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hp, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verifyColumns]

/-- **CRYPTARITHM belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem cryptarithm_mem_NP : cryptarithmDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 150 * (Polynomial.X + 1) ^ 2, verifyColumns, isPolyTime_verifyColumns,
    fun x => ?_⟩
  cases hx : bitDecode (α := CryptarithmInstance) x with
  | none => simp [cryptarithmDec, verifyColumns, hx]
  | some i =>
    simp only [cryptarithmDec, hx, decide_eq_true_eq, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hlen, hc⟩ := complete hx hw hf
      refine ⟨bitEncode c, hlen, ?_⟩
      have h := (checksValid.correct _ _ (pack_decode.mpr ⟨hx, bitDecode_bitEncode c⟩)).mpr hc
      simp [verifyColumns, hx, h]
    · rintro ⟨w, -, h⟩
      simp only [verifyColumns, Bool.and_eq_true] at h
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h.1.2
      exact sound ((checksValid.correct _ _ (pack_decode.mpr ⟨hx, hc⟩)).mp h.2)

end MetaMathlibExt.Complexity.NPComplete.Cryptarithm
