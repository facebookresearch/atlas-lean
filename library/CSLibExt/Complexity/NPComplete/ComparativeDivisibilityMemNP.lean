/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ComparativeDivisibilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# COMPARATIVE DIVISIBILITY belongs to NP

A certificate gives a divisor `c`, a number `n`, and for every entry `a` of each sequence its
quotient `q` and remainder `r` by `c` together with a flag: `a = c q + r`, `r < c`, and the flag
is set exactly when `r = 0`, that is, when `c` divides `a`. The verifier checks that every entry
is positive and checks its certificate with one multiplication and one addition. It compares
the counts of flagged entries with `n`: the second sequence has exactly `n` flagged entries
and the first more than `n`. A positive divisor that divides more
entries of the first sequence than of the second divides some entry of the first sequence, so it
is at most that entry, and the certificate has polynomial length.

The original verifier followed
`MetaMathlibExt.Complexity.NPComplete.CoveringPointsByLines.coveringPointsByLines_mem_NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ComparativeDivisibility

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

-- The certificate of one entry: its quotient and remainder by the divisor, and a flag.
private abbrev Entry := (ℕ × ℕ) × Bool

-- The certificate: the divisor `c` and the number `n` of divisible entries of the second
-- sequence, then the entry certificates of the two sequences.
private abbrev Cert := (ℕ × ℕ) × (List Entry × List Entry)

/-! ### The check on decoded certificates -/

-- The entry `a` is positive and the entry certificate `e` is right for it and the divisor `c`.
private abbrev EntryOk (c a : ℕ) (e : Entry) : Prop :=
  0 < a ∧ a = c * e.1.1 + e.1.2 ∧ e.1.2 < c ∧ (e.2 = true ↔ e.1.2 = 0)

-- The entry certificates `es` are right for the entries `as`, one by one.
private abbrev ListOk (c : ℕ) (as : List ℕ) (es : List Entry) : Prop :=
  as.length = es.length ∧ ∀ p ∈ as.zip es, EntryOk c p.1 p.2

private theorem listOk_mem {c : ℕ} {as : List ℕ} {es : List Entry} (h : ListOk c as es) {a : ℕ}
    (ha : a ∈ as) : ∃ e, EntryOk c a e := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
  have hk' : k < es.length := h.1 ▸ hk
  exact ⟨es[k], h.2 (as[k], es[k]) (List.mem_iff_getElem.mpr ⟨k, by simp [hk, hk'], by simp⟩)⟩

private theorem entryOk_flag {c a : ℕ} {e : Entry} (h : EntryOk c a e) :
    e.2 = true ↔ c ∣ a := by
  obtain ⟨-, ha, hr, hf⟩ := h
  rw [hf, ha, Nat.dvd_add_right (Dvd.intro _ rfl)]
  exact ⟨fun h0 => h0 ▸ dvd_zero c, fun hd => Nat.eq_zero_of_dvd_of_lt hd hr⟩

private theorem listOk_countP {c : ℕ} :
    ∀ {as : List ℕ} {es : List Entry}, ListOk c as es →
      es.countP (fun e => e.2) = as.countP (fun a => c ∣ a)
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.1 (by simp)
  | _ :: _, [], h => absurd h.1 (by simp)
  | a :: as, e :: es, h => by
    have hae : e.2 = true ↔ c ∣ a := entryOk_flag (h.2 (a, e) (by simp))
    have ih := listOk_countP (as := as) (es := es)
      ⟨by simpa using h.1, fun p hp => h.2 p (by simp [hp])⟩
    by_cases hd : c ∣ a
    · have hpos : e.2 = true := hae.mpr hd
      simp [hpos, hd, ih]
    · have hne : e.2 = false := by simpa [hd] using hae
      simp [hne, hd, ih]

-- The check: both lists of entry certificates are right, the second sequence has `n` flagged
-- entries, and the first more than `n`.
private abbrev Check (i : ComparativeDivisibilityInstance) (w : Cert) : Prop :=
  ListOk w.1.1 i.1 w.2.1 ∧ ListOk w.1.1 i.2 w.2.2 ∧
    w.2.2.countP (fun e => e.2) = w.1.2 ∧ w.1.2 < w.2.1.countP (fun e => e.2)

private theorem check_sound {i : ComparativeDivisibilityInstance} {w : Cert} (h : Check i w) :
    WellFormed i ∧ ComparativeDivisibilityFeasible i := by
  obtain ⟨hA, hB, hn, hlt⟩ := h
  refine ⟨⟨fun a ha => (listOk_mem hA ha).choose_spec.1,
    fun b hb => (listOk_mem hB hb).choose_spec.1⟩, w.1.1, ?_, ?_⟩
  · rw [listOk_countP hA] at hlt
    obtain ⟨a, ha, -⟩ := List.countP_pos_iff.mp (Nat.zero_lt_of_lt hlt)
    exact Nat.zero_lt_of_lt (listOk_mem hA ha).choose_spec.2.2.1
  · rw [← listOk_countP hA, ← listOk_countP hB, hn]
    exact hlt

-- The certificate of an entry for a positive divisor.
private def entryOf (c a : ℕ) : Entry := ((a / c, a % c), decide (a % c = 0))

private theorem listOk_map {c : ℕ} (hc : 0 < c) :
    ∀ as : List ℕ, (∀ a ∈ as, 0 < a) → ListOk c as (as.map (entryOf c))
  | [], _ => ⟨rfl, by simp⟩
  | a :: as, hpos => by
    obtain ⟨hl, hz⟩ := listOk_map hc as fun b hb => hpos b (List.mem_cons_of_mem a hb)
    refine ⟨by simp, fun p hp => ?_⟩
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact ⟨hpos _ List.mem_cons_self, (Nat.div_add_mod _ c).symm, Nat.mod_lt _ hc,
        by simp [entryOf]⟩
    · exact hz p hp

-- A feasible instance passes the certificate of a divisor `c`, which is at most an entry of
-- the first sequence.
private theorem check_of_feasible {i : ComparativeDivisibilityInstance} (hw : WellFormed i)
    (hf : ComparativeDivisibilityFeasible i) :
    ∃ c, 0 < c ∧ (∃ a ∈ i.1, c ≤ a) ∧
      Check i ((c, i.2.countP (fun b => c ∣ b)), (i.1.map (entryOf c), i.2.map (entryOf c))) := by
  obtain ⟨c, hc, hlt⟩ := hf
  refine ⟨c, hc, ?_, listOk_map hc _ hw.1, listOk_map hc _ hw.2,
    listOk_countP (listOk_map hc _ hw.2), ?_⟩
  · obtain ⟨a, ha, hd⟩ := List.countP_pos_iff.mp (Nat.zero_lt_of_lt hlt)
    exact ⟨a, ha, Nat.le_of_dvd (hw.1 a ha) (by simpa using hd)⟩
  · rw [listOk_countP (listOk_map hc _ hw.1)]
    exact hlt

/-! ### Polynomial time on decoded certificates -/

-- On a pair of raw strings this is the same test as on their framed concatenation.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ComparativeDivisibilityInstance × Cert) (delimit q.1 ++ q.2)).elim false
    fun z => decide (Check z.1 z.2)

private theorem verify_decode {x w : List Bool} {i : ComparativeDivisibilityInstance} {v : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some v) :
    verify (x, w) = true ↔ Check i v := by
  have h : bitDecode (delimit x ++ w) = some (i, v) := by
    simp [GraphColoring.Verification.Top.decode_delimit_append, hx, hw]
  simp only [verify, h, Option.elim_some, decide_eq_true_eq]

private theorem polyListOk {α : Type} [enc : BitstringEncoding α]
    {c : α → ℕ} {as : α → List ℕ} {es : α → List Entry}
    (hc : PolyRaw c) (ha : PolyRaw as) (he : PolyRaw es) :
    PolyRaw fun z => decide (ListOk (c z) (as z) (es z)) := by
  have pairs := (ha.pair he).comp PolyRaw.zip
  have entries := PolyRaw.all_comp (p := fun z p =>
    decide (0 < p.1 ∧ p.1 = c z * p.2.1.1 + p.2.1.2 ∧ p.2.1.2 < c z ∧
      p.2.2 = decide (p.2.1.2 = 0))) pairs (by fun_prop)
  refine ((PolyRaw.decide_eq ha.length_comp he.length_comp).and_comp entries).congr fun z => ?_
  have flag (b : Bool) (r : ℕ) : b = decide (r = 0) ↔ (b = true ↔ r = 0) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
  rw [Bool.eq_iff_iff]
  simp only [ListOk, EntryOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, flag]

private theorem polyCheck : PolyRaw fun z : ComparativeDivisibilityInstance × Cert =>
    decide (Check z.1 z.2) := by
  have h := PolyRaw.id (α := ComparativeDivisibilityInstance × Cert)
  have c := h.snd_comp.fst_comp.fst_comp
  have es := h.snd_comp.snd_comp
  simp only [Check, Bool.decide_and, List.countP_eq_length_filter]
  apply PolyRaw.and_comp (polyListOk c h.fst_comp.fst_comp es.fst_comp)
  apply PolyRaw.and_comp (polyListOk c h.fst_comp.snd_comp es.snd_comp)
  fun_prop

/-! ### Bounding the certificate -/

-- A quotient and a remainder use no more bits than their dividend. Charge the framing
-- and the flag to the input entry's own frame, including when the dividend is zero.
private theorem length_entries_le (c : ℕ) (as : List ℕ) :
    (bitEncode (as.map (entryOf c))).length ≤ 9 * (bitEncode as).length := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    have hq := Nat.size_le_size (Nat.div_le_self a c)
    have hr := Nat.size_le_size (Nat.mod_le a c)
    rw [List.map_cons, length_bitEncode_cons, length_bitEncode_cons]
    simp only [entryOf, length_bitEncode_prod, length_bitEncode_bool,
      BinaryNatEncoding.length_bitEncode] at ih ⊢
    omega

private theorem certificate_length {x : List Bool} {i : ComparativeDivisibilityInstance} {c : ℕ}
    (hx : bitDecode x = some i) (hc : ∃ a ∈ i.1, c ≤ a) :
    (bitEncode (((c, i.2.countP (fun b => c ∣ b)), (i.1.map (entryOf c), i.2.map (entryOf c))) :
      Cert)).length ≤ 100 * x.length + 4 := by
  obtain ⟨hA, hB⟩ := decode_pair_fields hx
  obtain ⟨a, ha, hca⟩ := hc
  have aLen := length_bitEncode_le_of_mem ha
  rw [BinaryNatEncoding.length_bitEncode] at aLen
  have hcs := Nat.size_le_size hca
  have hn : (i.2.countP fun b => c ∣ b).size ≤ i.2.length :=
    (size_le_self _).trans List.countP_le_length
  have := decoded_list_length_le hB
  have := length_frames x
  have := decoded_list_nat_encode_length_le hA
  have := decoded_list_nat_encode_length_le hB
  have := length_entries_le c i.1
  have := length_entries_le c i.2
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-- **COMPARATIVE DIVISIBILITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem comparativeDivisibility_mem_NP :
    comparativeDivisibilityDec ∈ Cslib.Complexity.NP := by
  classical
  refine DecodedInputTests.mem_NP_of_checks (check := Check)
    (good := fun i => WellFormed i ∧ ComparativeDivisibilityFeasible i)
    (fun _ hf => hf.comp (Decodable.isSome (α := ComparativeDivisibilityInstance)))
    (fun _ hf => hf.comp (Decodable.isSome (α := Cert)))
    (Polynomial.C 100 * Polynomial.X + Polynomial.C 4) (fun x => ?_) ?_
    (fun _ _ h => check_sound h) (fun _ _ hx h => ?_)
  · cases hx : bitDecode (α := ComparativeDivisibilityInstance) x <;>
      simp [comparativeDivisibilityDec, hx]
  · refine ⟨_, polyDecodeThen polyCheck.isPolyTime false, ?_⟩
    rintro s ⟨i, v⟩ h
    obtain ⟨x, w, rfl, hx, hw⟩ := decoded_pair_parts h
    exact verify_decode hx hw
  · obtain ⟨c, -, ha, hch⟩ := check_of_feasible h.1 h.2
    exact ⟨_, hch, by simpa using certificate_length hx ha⟩

end MetaMathlibExt.Complexity.NPComplete.ComparativeDivisibility
