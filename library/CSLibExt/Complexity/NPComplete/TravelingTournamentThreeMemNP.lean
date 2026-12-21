/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TravelingTournamentThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# The traveling tournament problem with maximum streak 3 belongs to NP

The certificate gives the opponent and home flag at each team and round. Two running totals
record travel before each team and on arrival at each match. The verifier checks each addition
against the binary payloads, including the return home. A separate list supplies witnesses for
the two-edge sums in the triangle inequalities. A checked list of indices lets the verifier
quantify over teams and rounds with frame loops, without iterating up to a binary input value.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TravelingTournamentThree

open UnconstrainedTravelingTournament
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Composing tests on decoded data

The realizing functions must be polynomial on *all* bit strings. We only prescribe their
answers on successful decodings, including noncanonical encodings of naturals.
-/

private abbrev Bits := List Bool

private def Fast {X A : Type} [BitstringEncoding X] [BitstringEncoding A] (f : X → A) : Prop :=
  ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → bitDecode (g s) = some (f x)

private def Checks {X : Type} [BitstringEncoding X] (P : X → Prop) : Prop :=
  ∃ g : Bits → Bool, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → (g s = true ↔ P x)

section
variable {X A B : Type} [BitstringEncoding X] [BitstringEncoding A] [BitstringEncoding B]
  {P Q : X → Prop} {a b c : X → ℕ}

private theorem decodePack {s t : Bits} {x : X} {a : A}
    (hs : bitDecode s = some x) (ht : bitDecode t = some a) :
    bitDecode (delimit s ++ t) = some (x, a) := by
  change (match undelimit (delimit s ++ t) with
    | none => none
    | some (p, q) => match bitDecode p, bitDecode q with
      | some u, some v => some (u, v)
      | _, _ => none) = some (x, a)
  simp [undelimit_delimit, hs, ht]

private theorem Fast.self : Fast (fun x : X => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Fast.const (a : A) : Fast (fun _ : X => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode _⟩

private theorem Fast.fst {f : X → A × B} (h : Fast f) : Fast (fun x => (f x).1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyFirstFrame, fun s x hs => (decode_pair_fields (e s x hs)).1⟩

private theorem Fast.snd {f : X → A × B} (h : Fast f) : Fast (fun x => (f x).2) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, hg.comp polyAfterFrame, fun s x hs => (decode_pair_fields (e s x hs)).2⟩

private theorem Fast.up {f : X → A} (h : Fast f) : Fast (fun x : X × B => f x.1) := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ hs => e _ _ (decode_pair_fields hs).1⟩

private theorem Checks.and (h : Checks P) (k : Checks Q) : Checks fun x => P x ∧ Q x := by
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨f, hf, d⟩ := k
  exact ⟨_, combine Bool.and hg hf, fun s x hs => by simp [e s x hs, d s x hs]⟩

private theorem Checks.neg (h : Checks P) : Checks fun x => ¬P x := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨_, polyNotB hg, fun s x hs => by simp [← e s x hs]⟩

private theorem Checks.imp (h : Checks P) (k : Checks Q) : Checks fun x => P x → Q x := by
  simpa only [not_and, not_not] using (h.and k.neg).neg

private theorem Checks.all {l : X → List A} {R : X → A → Prop} (hl : Fast l)
    (h : Checks fun x : X × A => R x.1 x.2) : Checks fun x => ∀ a ∈ l x, R x a := by
  classical
  obtain ⟨f, hf, d⟩ := hl
  obtain ⟨g, hg, e⟩ := h
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAllF (P := fun s t => g (delimit s ++ t))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg) hi hf, fun s x hs => ?_⟩
  rw [allF_decode (Q := fun a => decide (R x a)) (d s x hs) (by
    intro t a ht
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact e _ _ (decodePack hs ht))]
  simp

private theorem Checks.ex {l : X → List A} {R : X → A → Prop} (hl : Fast l)
    (h : Checks fun x : X × A => R x.1 x.2) : Checks fun x => ∃ a ∈ l x, R x a := by
  classical
  simpa only [not_forall, exists_prop, not_not] using
    (Checks.all (R := fun x a => ¬R x a) hl h.neg).neg

private theorem Fast.number (h : Fast a) :
    ∃ g : Bits → Bits, IsPolyTime g ∧ ∀ s x, bitDecode s = some x → decodeNat (g s) = a x := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨g, hg, fun s x hs => Option.some.inj (e s x hs)⟩

private theorem Fast.eq (h : Fast a) (k : Fast b) : Checks fun x => a x = b x := by
  obtain ⟨_, hg, e⟩ := h.number
  obtain ⟨_, hf, d⟩ := k.number
  exact ⟨_, polyNatEq hg hf, fun s x hs => by simp [e s x hs, d s x hs]⟩

private theorem Fast.lt (h : Fast a) (k : Fast b) : Checks fun x => a x < b x := by
  obtain ⟨_, hg, e⟩ := h.number
  obtain ⟨_, hf, d⟩ := k.number
  exact ⟨_, polyNatLt hg hf, fun s x hs => by simp [e s x hs, d s x hs]⟩

private theorem Fast.le (h : Fast a) (k : Fast b) : Checks fun x => a x ≤ b x := by
  simpa only [not_lt] using (k.lt h).neg

private theorem Fast.add (h : Fast a) (k : Fast b) (i : Fast c) :
    Checks fun x => a x + b x = c x := by
  obtain ⟨_, hg, e⟩ := h.number
  obtain ⟨_, hf, d⟩ := k.number
  obtain ⟨_, hu, p⟩ := i.number
  exact ⟨_, ResourceConstrainedScheduling.polyAddEq hg hf hu, fun s x hs => by
    simp [e s x hs, d s x hs, p s x hs]⟩

private theorem Fast.len {l : X → List A} (hl : Fast l) (ha : Fast a) :
    Checks fun x => (l x).length = a x := by
  obtain ⟨f, hf, d⟩ := hl
  obtain ⟨g, hg, e⟩ := ha.number
  exact ⟨_, polyFrameCountEq hg hf, fun s x hs => by
    rw [frameCountEq_decode (d s x hs), e s x hs, decide_eq_true_eq]⟩

private theorem Fast.get {l : X → List A} (hl : Fast l) (ha : Fast a) (z : A) :
    Fast fun x => (l x).getD (a x) z := by
  obtain ⟨f, hf, d⟩ := hl
  obtain ⟨g, hg, e⟩ := ha.number
  refine ⟨_, polyIte (polyFrameLt hg hf) (polyFrameAt hg hf) (polyConst (bitEncode z)),
    fun s x hs => ?_⟩
  dsimp only
  rw [frameLt_decode (d s x hs), ← e s x hs]
  split
  · rename_i h
    have hi := of_decide_eq_true h
    rw [List.getD_eq_getElem _ _ hi]
    exact frameAt_decode (d s x hs) hi
  · rename_i h
    rw [List.getD_eq_default _ _ (le_of_not_gt (mt decide_eq_true h)), bitDecode_bitEncode]

private theorem Fast.cell {l : X → List (List A)} (hl : Fast l) (ha : Fast a) (hb : Fast b)
    (z : A) : Fast fun x => ((l x).getD (a x) []).getD (b x) z :=
  (hl.get ha []).get hb z

private theorem Fast.flag {f : X → Bool} (h : Fast f) : Checks fun x => f x = true := by
  obtain ⟨_, hg, e⟩ := h
  exact ⟨_, polyHead hg, fun s x hs => by rw [bool_eq_of_decode (e s x hs)]; rfl⟩

private theorem Fast.choose {f : X → Bool} (h : Fast f) (ha : Fast a) (hb : Fast b) :
    Fast fun x => if f x then a x else b x := by
  obtain ⟨_, hg, e⟩ := h.flag
  obtain ⟨_, hu, d⟩ := ha
  obtain ⟨_, hv, p⟩ := hb
  refine ⟨_, polyIte hg hu hv, fun s x hs => ?_⟩
  simp only [e s x hs, apply_ite bitDecode, d s x hs, p s x hs, apply_ite some]

private theorem Fast.same {f g : X → Bool} (h : Fast f) (k : Fast g) :
    Checks fun x => f x = g x := by
  have e : (fun x => f x = g x) = fun x =>
      (f x = true → g x = true) ∧ (g x = true → f x = true) := by
    funext x
    rw [Bool.eq_iff_iff, iff_iff_implies_and_implies]
  rw [e]
  exact (h.flag.imp k.flag).and (k.flag.imp h.flag)

end

/-! ### A bounded index domain -/

private def Covers (J : List ℕ) (R : ℕ) : Prop :=
  (∃ t ∈ J, t = 0) ∧ ∀ r ∈ J, r < R → ∃ s ∈ J, r + 1 = s

private def Each (J : List ℕ) (n : ℕ) (P : ℕ → Prop) : Prop := ∀ t ∈ J, t < n → P t

private def Next (J : List ℕ) (r : ℕ) (P : ℕ → Prop) : Prop := ∀ s ∈ J, r + 1 = s → P s

private theorem Covers.mem {J R} (h : Covers J R) {r : ℕ} (hr : r ≤ R) : r ∈ J := by
  induction r with
  | zero => simpa using h.1
  | succ r ih =>
    obtain ⟨_, hs, rfl⟩ := h.2 r (ih (by omega)) hr
    exact hs

private theorem Covers.each {J R n} (h : Covers J R) (hn : n ≤ R) (P : ℕ → Prop) :
    Each J n P ↔ ∀ t < n, P t :=
  ⟨fun k t ht => k t (h.mem (ht.le.trans hn)) ht, fun k t _ => k t⟩

private theorem Covers.next {J R r} (h : Covers J R) (hr : r < R) (P : ℕ → Prop) :
    Next J r P ↔ P (r + 1) :=
  ⟨fun k => k _ (h.mem hr) rfl, fun k _ _ e => e ▸ k⟩

section
variable {X : Type} [BitstringEncoding X] {J : X → List ℕ} {n : X → ℕ} {P : X → ℕ → Prop}

private theorem index : Fast (fun x : X × ℕ => x.2) := Fast.self.snd

private theorem Fast.each (h : Fast J) (hn : Fast n) (hp : Checks fun x : X × ℕ => P x.1 x.2) :
    Checks fun x => Each (J x) (n x) (P x) :=
  Checks.all (R := fun x r => r < n x → P x r) h ((index.lt hn.up).imp hp)

private theorem Fast.next (h : Fast J) (hn : Fast n) (hp : Checks fun x : X × ℕ => P x.1 x.2) :
    Checks fun x => Next (J x) (n x) (P x) :=
  Checks.all (R := fun x r => n x + 1 = r → P x r) h
    ((hn.up.add (Fast.const 1) index).imp hp)

private theorem Fast.covers (h : Fast J) (hn : Fast n) : Checks fun x => Covers (J x) (n x) := by
  unfold Covers
  refine Checks.and (Checks.ex h (index.eq (Fast.const 0))) (Checks.all h ?_)
  refine (index.lt hn.up).imp (Checks.ex h.up ?_)
  exact index.up.add (Fast.const 1) index

end

/-! ### The local tests -/

private abbrev Instance := TravelingTournamentInstance
private abbrev Matrix := List (List ℕ)
private abbrev Flags := List (List Bool)

private def lookup (M : Matrix) (t r : ℕ) : ℕ := (M.getD t []).getD r 0
private def flag (H : Flags) (t r : ℕ) : Bool := (H.getD t []).getD r false

private def Metric (i : Instance) (J S : List ℕ) (n : ℕ) : Prop :=
  (∀ row ∈ i.1, row.length = n) ∧
  Each J n fun a => distance i a a = 0 ∧ Each J n fun b =>
    distance i a b = distance i b a ∧ Each J n fun c =>
      ∃ s ∈ S, distance i a b + distance i b c = s ∧ distance i a c ≤ s

private def Games (J : List ℕ) (n R : ℕ) (O : Matrix) (H : Flags) : Prop :=
  (Each J n fun t => Each J R fun r =>
    lookup O t r < n ∧ lookup O t r ≠ t ∧ lookup O (lookup O t r) r = t ∧
      flag H (lookup O t r) r ≠ flag H t r) ∧
  Each J n fun a => Each J n fun b => a ≠ b →
    ∃ r ∈ J, r < R ∧ lookup O a r = b ∧ flag H a r = true ∧
      Each J R fun s => lookup O a s = b → flag H a s = true → s = r

private def Streaks (J : List ℕ) (n R : ℕ) (O : Matrix) (H : Flags) : Prop :=
  Each J n fun t => Each J R fun r => Next J r fun s => s < R →
    lookup O t r ≠ lookup O t s ∧ Next J s fun u => u < R → Next J u fun v => v < R →
      ¬ (flag H t r = flag H t s ∧ flag H t s = flag H t u ∧ flag H t u = flag H t v)

private def Travel (i : Instance) (J : List ℕ) (n L : ℕ) (O : Matrix) (H : Flags)
    (B : List ℕ) (A : Matrix) : Prop :=
  let v := venue (lookup O) (flag H)
  B.getD 0 0 = 0 ∧ B.getD n 0 ≤ i.2 ∧ Each J n fun t =>
    B.getD t 0 + distance i t (v t 0) = lookup A t 0 ∧
    (Each J L fun r => Next J r fun s =>
      lookup A t r + distance i (v t r) (v t s) = lookup A t s) ∧
    Next J t fun u => lookup A t L + distance i (v t L) t = B.getD u 0

-- Team count, half the team count, predecessor, round count and last round.
private abbrev Header := ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Cert := Header × List ℕ × List ℕ × Matrix × Flags × List ℕ × Matrix

private def Accept (i : Instance) (c : Cert) : Prop :=
  let (n, h, m, R, L) := c.1
  let (J, S, O, H, B, A) := c.2
  i.1.length = n ∧ 2 ≤ n ∧ h + h = n ∧ m + 1 = n ∧ m + m = R ∧ L + 1 = R ∧
    Covers J R ∧ Metric i J S n ∧ Games J n R O H ∧ Streaks J n R O H ∧ Travel i J n L O H B A

section
variable {X : Type} [BitstringEncoding X] {i : X → Instance} {J S : X → List ℕ}
  {n R : X → ℕ} {O : X → Matrix} {H : X → Flags}

private theorem testMetric (hi : Fast i) (hj : Fast J) (hs : Fast S) (hn : Fast n) :
    Checks fun x => Metric (i x) (J x) (S x) (n x) := by
  unfold Metric distance
  refine Checks.and (Checks.all hi.fst (Fast.self.snd.len hn.up)) (hj.each hn ?_)
  refine ((hi.fst.up.cell index index 0).eq (Fast.const 0)).and (hj.up.each hn.up ?_)
  refine ((hi.fst.up.up.cell index.up index 0).eq (hi.fst.up.up.cell index index.up 0)).and
    (hj.up.up.each hn.up.up (Checks.ex hs.up.up.up ?_))
  have d := hi.fst.up (B := ℕ) |>.up (B := ℕ) |>.up (B := ℕ) |>.up (B := ℕ)
  exact ((d.cell index.up.up.up index.up.up 0).add (d.cell index.up.up index.up 0) index).and
    ((d.cell index.up.up.up index.up 0).le index)

private theorem testGames (hj : Fast J) (hn : Fast n) (hr : Fast R) (ho : Fast O) (hh : Fast H) :
    Checks fun x => Games (J x) (n x) (R x) (O x) (H x) := by
  unfold Games lookup flag
  refine Checks.and (hj.each hn (hj.up.each hr.up ?_)) (hj.each hn (hj.up.each hn.up ?_))
  · have o := ho.up (B := ℕ) |>.up (B := ℕ)
    have h := hh.up (B := ℕ) |>.up (B := ℕ)
    have b := o.cell index.up index 0
    exact (b.lt hn.up.up).and ((b.eq index.up).neg.and (((o.cell b index 0).eq index.up).and
      ((h.cell b index false).same (h.cell index.up index false)).neg))
  · refine (index.up.eq index).neg.imp (Checks.ex hj.up.up ?_)
    refine (index.lt hr.up.up.up).and (((ho.up.up.up.cell index.up.up index 0).eq index.up).and
      ((hh.up.up.up.cell index.up.up index false).flag.and (hj.up.up.up.each hr.up.up.up ?_)))
    exact ((ho.up.up.up.up.cell index.up.up.up index 0).eq index.up.up).imp
      ((hh.up.up.up.up.cell index.up.up.up index false).flag.imp (index.eq index.up))

private theorem testStreaks (hj : Fast J) (hn : Fast n) (hr : Fast R) (ho : Fast O)
    (hh : Fast H) : Checks fun x => Streaks (J x) (n x) (R x) (O x) (H x) := by
  unfold Streaks lookup flag
  refine hj.each hn (hj.up.each hr.up (hj.up.up.next index ((index.lt hr.up.up.up).imp ?_)))
  refine ((ho.up.up.up.cell index.up.up index.up 0).eq
    (ho.up.up.up.cell index.up.up index 0)).neg.and ?_
  refine hj.up.up.up.next index ((index.lt hr.up.up.up.up).imp
    (hj.up.up.up.up.next index ((index.lt hr.up.up.up.up.up).imp ?_)))
  have h := hh.up (B := ℕ) |>.up (B := ℕ) |>.up (B := ℕ) |>.up (B := ℕ) |>.up (B := ℕ)
  have r := h.cell index.up.up.up.up index.up.up.up false
  have s := h.cell index.up.up.up.up index.up.up false
  have u := h.cell index.up.up.up.up index.up false
  have v := h.cell index.up.up.up.up index false
  exact ((r.same s).and ((s.same u).and (u.same v))).neg

private theorem Fast.venueAt {t r : X → ℕ} (ho : Fast O) (hh : Fast H) (ht : Fast t)
    (hr : Fast r) :
    Fast fun x => venue (lookup (O x)) (TravelingTournamentThree.flag (H x)) (t x) (r x) :=
  (hh.cell ht hr false).choose ht (ho.cell ht hr 0)

private theorem testTravel {B : X → List ℕ} {A : X → Matrix} (hi : Fast i) (hj : Fast J)
    (hn : Fast n) (hl : Fast R) (ho : Fast O) (hh : Fast H) (hb : Fast B) (ha : Fast A) :
    Checks fun x => Travel (i x) (J x) (n x) (R x) (O x) (H x) (B x) (A x) := by
  unfold Travel distance lookup
  refine ((hb.get (Fast.const 0) 0).eq (Fast.const 0)).and
    (((hb.get hn 0).le hi.snd).and (hj.each hn ?_))
  refine ((hb.up.get index 0).add
    (hi.fst.up.cell index (ho.up.venueAt hh.up index (Fast.const 0)) 0)
    (ha.up.cell index (Fast.const 0) 0)).and (Checks.and (hj.up.each hl.up ?_) ?_)
  · refine hj.up.up.next index ?_
    exact (ha.up.up.up.cell index.up.up index.up 0).add
      (hi.fst.up.up.up.cell (ho.up.up.up.venueAt hh.up.up.up index.up.up index.up)
        (ho.up.up.up.venueAt hh.up.up.up index.up.up index) 0)
      (ha.up.up.up.cell index.up.up index 0)
  · exact hj.up.next index ((ha.up.up.cell index.up hl.up.up 0).add
      (hi.fst.up.up.cell (ho.up.up.venueAt hh.up.up index.up hl.up.up) index.up 0)
      (hb.up.up.get index 0))

end

private theorem testAccept : Checks fun x : Instance × Cert => Accept x.1 x.2 := by
  have i : Fast (fun x : Instance × Cert => x.1) := Fast.self.fst
  have c : Fast (fun x : Instance × Cert => x.2) := Fast.self.snd
  have n := c.fst.fst
  have h := c.fst.snd.fst
  have m := c.fst.snd.snd.fst
  have R := c.fst.snd.snd.snd.fst
  have L := c.fst.snd.snd.snd.snd
  have J := c.snd.fst
  have S := c.snd.snd.fst
  have O := c.snd.snd.snd.fst
  have H := c.snd.snd.snd.snd.fst
  have B := c.snd.snd.snd.snd.snd.fst
  have A := c.snd.snd.snd.snd.snd.snd
  refine (i.fst.len n).and (((Fast.const 2).le n).and ((h.add h n).and ?_))
  refine (m.add (Fast.const 1) n).and ((m.add m R).and ((L.add (Fast.const 1) R).and ?_))
  exact (J.covers R).and ((testMetric i J S n).and ((testGames J n R O H).and
    ((testStreaks J n R O H).and (testTravel i J n L O H B A))))

private theorem verifier : ∃ v : Bits × Bits → Bool, IsPolyTime v ∧ ∀ x w,
    v (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  obtain ⟨f, hf, ef⟩ := testAccept
  have N := polyDecodable_nat
  have M := polyDecodable_list (polyDecodable_list N)
  have I : PolyDecodable Instance := polyDecodable_prod M N
  have D : PolyDecodable Header := polyDecodable_prod N (polyDecodable_prod N
    (polyDecodable_prod N (polyDecodable_prod N N)))
  have U := polyDecodable_list N
  have H := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have C : PolyDecodable Cert := polyDecodable_prod D (polyDecodable_prod U
    (polyDecodable_prod U (polyDecodable_prod M (polyDecodable_prod H (polyDecodable_prod U M)))))
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hv := combine Bool.and (combine Bool.and (I _ hx) (C _ hw)) ((polyPack hx hw).comp hf)
  refine ⟨fun q => (bitDecode (α := Instance) q.1).isSome && (bitDecode (α := Cert) q.2).isSome &&
    f (delimit q.1 ++ q.2), polyFromRaw hv ?_, fun x w => ?_⟩
  · rintro ⟨x, w⟩
    simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
      Function.comp_apply, firstFrame_delimit, afterFrame_delimit, StreamScan.unframeBits_encode]
  · cases h : bitDecode (α := Instance) x with
    | none => simp [h]
    | some i =>
      cases k : bitDecode (α := Cert) w with
      | none => simp [k]
      | some c => simp [h, k, ef _ _ (decodePack h k)]

/-! ### Correctness of the local tests -/

private theorem rounds_ge {n : ℕ} (hn : 2 ≤ n) : n ≤ numRounds n := by
  unfold numRounds
  omega

private theorem games_iff {J n O H} (hn : 2 ≤ n) (hj : Covers J (numRounds n)) :
    Games J n (numRounds n) O H ↔ IsDoubleRoundRobin n (lookup O) (flag H) := by
  have he (a b : Bool) : a ≠ b ↔ a = !b := by cases a <;> cases b <;> decide
  simp only [Games, IsDoubleRoundRobin, hj.each (rounds_ge hn), hj.each le_rfl, he]
  refine and_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ =>
    forall_congr' fun b => imp_congr_right fun _ => imp_congr_right fun _ => ?_
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨r, -, hr, ho, hh, hu⟩
    refine ⟨r, Finset.ext fun s => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    exact ⟨fun h => hu s h.1 h.2.1 h.2.2, by rintro rfl; exact ⟨hr, ho, hh⟩⟩
  · rintro ⟨r, er⟩
    have e := Finset.ext_iff.mp er
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton] at e
    obtain ⟨hr, ho, hh⟩ := (e r).2 rfl
    exact ⟨r, hj.mem hr.le, hr, ho, hh, fun s hs o h => (e s).1 ⟨hs, o, h⟩⟩

private theorem streaks_iff {J n O H} (hn : 2 ≤ n) (hj : Covers J (numRounds n)) :
    Streaks J n (numRounds n) O H ↔
      AtMostThreeConsecutive n (flag H) ∧ NoRepeaters n (lookup O) := by
  simp only [Streaks, hj.each (rounds_ge hn), hj.each le_rfl]
  constructor
  · intro h
    constructor
    · intro t ht r hr
      have k := (hj.next (r := r) (by omega) _).1 (h t ht r (by omega)) (by omega)
      have g := (hj.next (r := r + 1) (by omega) _).1 k.2 (by omega)
      exact (hj.next (r := r + 2) (by omega) _).1 g hr
    · intro t ht r hr
      exact ((hj.next (r := r) (by omega) _).1 (h t ht r (by omega)) hr).1
  · rintro ⟨hs, ho⟩ t ht r _ s _ rfl hr
    exact ⟨ho t ht r hr, by rintro u _ rfl _ v _ rfl hv; exact hs t ht r hv⟩

private def arrival (i : Instance) (v : ℕ → ℕ → ℕ) (t r : ℕ) : ℕ :=
  distance i t (v t 0) + ∑ k ∈ Finset.range r, distance i (v t k) (v t (k + 1))

private def spent (i : Instance) (v : ℕ → ℕ → ℕ) (L k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range k, (arrival i v t L + distance i (v t L) t)

private theorem arrival_succ (i v t r) : arrival i v t (r + 1) =
    arrival i v t r + distance i (v t r) (v t (r + 1)) := by
  simp [arrival, Finset.sum_range_succ, Nat.add_assoc]

private theorem spent_succ (i v L t) : spent i v L (t + 1) =
    spent i v L t + (arrival i v t L + distance i (v t L) t) :=
  Finset.sum_range_succ _ _

private theorem travel_sound {i J n L O H B A} (hn : 2 ≤ n) (hj : Covers J (numRounds n))
    (hl : L = numRounds n - 1) (h : Travel i J n L O H B A) :
    totalTravel (distance i) n (lookup O) (flag H) ≤ i.2 := by
  let v := venue (lookup O) (flag H)
  obtain ⟨hz, hb, h⟩ := h
  have e (t : ℕ) (ht : t ≤ n) : B.getD t 0 = spent i v L t := by
    induction t with
    | zero => simpa [spent] using hz
    | succ t ih =>
      obtain ⟨h0, hstep, he⟩ := h t (hj.mem (by have := rounds_ge hn; omega)) ht
      have ha (r : ℕ) (hr : r ≤ L) : lookup A t r = B.getD t 0 + arrival i v t r := by
        induction r with
        | zero => simpa [arrival, v] using h0.symm
        | succ r ihr =>
          have hs := hstep r (hj.mem (by omega)) hr (r + 1) (hj.mem (by omega)) rfl
          rw [← hs, ihr (by omega), arrival_succ, Nat.add_assoc]
      rw [← he (t + 1) (hj.mem (ht.trans (rounds_ge hn))) rfl, ha L le_rfl,
        ih (by omega), spent_succ, Nat.add_assoc]
  rw [e n le_rfl, hl] at hb
  exact hb

private theorem sound {i c} (h : Accept i c) :
    WellFormed i ∧ TravelingTournamentThreeFeasible i := by
  obtain ⟨⟨n, k, m, R, L⟩, J, S, O, H, B, A⟩ := c
  obtain ⟨rfl, hn, hk, hm, hr, hl, hj, hd, hg, hs, ht⟩ := h
  have er : R = numRounds (numTeams i) := by unfold numRounds numTeams; omega
  subst er
  obtain ⟨rows, hd⟩ := hd
  have hteam := fun {t : ℕ} (h : t < numTeams i) => hj.mem (h.le.trans (rounds_ge hn))
  have hmetric (a) (ha : a < numTeams i) := hd a (hteam ha) ha
  refine ⟨⟨hn, ⟨k, hk.symm⟩, rows, fun a ha => (hmetric a ha).1,
    fun a ha b hb => ((hmetric a ha).2 b (hteam hb) hb).1, ?_⟩, lookup O, flag H,
    (games_iff hn hj).1 hg, ((streaks_iff hn hj).1 hs).1, ((streaks_iff hn hj).1 hs).2,
    travel_sound hn hj (by omega) ht⟩
  intro a ha b hb d hd'
  obtain ⟨s, -, rfl, hle⟩ := ((hmetric a ha).2 b (hteam hb) hb).2 d (hteam hd') hd'
  exact hle

/-! ### Constructing certificates -/

private def tab {α : Type} (n R : ℕ) (f : ℕ → ℕ → α) : List (List α) :=
  (List.range n).map fun t => (List.range R).map (f t)

private theorem entry {α : Type} (z : α) {n R t r} (ht : t < n) (hr : r < R)
    (f : ℕ → ℕ → α) : ((tab n R f).getD t []).getD r z = f t r := by
  have ht' : t < (tab n R f).length := by simpa [tab] using ht
  rw [List.getD_eq_getElem _ _ ht']
  simp only [tab, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map, List.getElem_range]

private def sums (i : Instance) : List ℕ :=
  let ts := List.range (numTeams i)
  ts.flatMap fun a => ts.flatMap fun b => ts.map fun c => distance i a b + distance i b c

private def cert (i : Instance) (o : ℕ → ℕ → ℕ) (h : ℕ → ℕ → Bool) : Cert :=
  let n := numTeams i
  let R := numRounds n
  let L := R - 1
  let v := venue o h
  ((n, n / 2, n - 1, R, L), List.range (R + 1), sums i, tab n R o, tab n R h,
    (List.range (n + 1)).map (spent i v L), tab n R fun t r => spent i v L t + arrival i v t r)

private theorem games_tab {n o h} (hg : IsDoubleRoundRobin n o h) :
    IsDoubleRoundRobin n (lookup (tab n (numRounds n) o)) (flag (tab n (numRounds n) h)) := by
  constructor
  · intro t ht r hr
    obtain ⟨hb, hn, he, hh⟩ := hg.1 t ht r hr
    unfold lookup flag
    rw [entry _ ht hr, entry _ hb hr, entry _ hb hr, entry _ ht hr]
    exact ⟨hb, hn, he, hh⟩
  · intro a ha b hb hab
    rw [← hg.2 a ha b hb hab]
    congr 1
    apply Finset.filter_congr
    intro r hr
    have hr' := Finset.mem_range.mp hr
    unfold lookup flag
    rw [entry _ ha hr', entry _ ha hr']

private theorem travel_tab {i : Instance} {n : ℕ} {o h} (hn : 2 ≤ n)
    (ht : totalTravel (distance i) n o h ≤ i.2) :
    let R := numRounds n
    let L := R - 1
    let v := venue o h
    Travel i (List.range (R + 1)) n L (tab n R o) (tab n R h)
      ((List.range (n + 1)).map (spent i v L))
      (tab n R fun t r => spent i v L t + arrival i v t r) := by
  intro R L v
  have hR : n ≤ R := rounds_ge hn
  have hL : L < R := by unfold L; omega
  have eb (t) (ht : t ≤ n) : ((List.range (n + 1)).map (spent i v L)).getD t 0 =
      spent i v L t := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  refine ⟨?_, ?_, fun t _ htt => ?_⟩
  · rw [eb 0 (by omega)]
    simp [spent]
  · rw [eb n le_rfl]
    exact ht
  have ev (r) (hr : r < R) : venue (lookup (tab n R o)) (flag (tab n R h)) t r = v t r := by
    unfold venue flag lookup
    rw [entry _ htt hr, entry _ htt hr]
    rfl
  have hz : 0 < R := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [eb t htt.le, ev 0 hz, lookup, entry _ htt hz]
    simp [arrival]
  · rintro r _ hr s _ rfl
    have hr' : r + 1 < R := by omega
    rw [ev r (by omega), ev (r + 1) hr']
    unfold lookup
    rw [entry _ htt (by omega : r < R), entry _ htt hr', arrival_succ, Nat.add_assoc]
  · rintro u _ rfl
    rw [eb (t + 1) htt, ev L hL, lookup, entry _ htt hL, spent_succ, Nat.add_assoc]

private theorem complete {i o h} (hw : WellFormed i) (hg : IsDoubleRoundRobin (numTeams i) o h)
    (hs : AtMostThreeConsecutive (numTeams i) h) (ho : NoRepeaters (numTeams i) o)
    (ht : totalTravel (distance i) (numTeams i) o h ≤ i.2) : Accept i (cert i o h) := by
  let n := numTeams i
  let R := numRounds n
  obtain ⟨hn, ⟨k, hk⟩, rows, hd, symm, tri⟩ := hw
  have hn' : 2 ≤ n := hn
  have hR : n ≤ R := rounds_ge hn
  have hj : Covers (List.range (R + 1)) R := by
    refine ⟨⟨0, by simp, rfl⟩, fun r _ hr => ⟨r + 1, by simp [hr], rfl⟩⟩
  refine ⟨rfl, hn, show n / 2 + n / 2 = n by unfold n; omega,
    show n - 1 + 1 = n by omega, (two_mul (n - 1)).symm, show R - 1 + 1 = R by omega,
    hj, ⟨rows, ?_⟩, (games_iff hn hj).2 (games_tab hg), (streaks_iff hn hj).2 ⟨?_, ?_⟩,
    travel_tab hn ht⟩
  · intro a _ ha
    refine ⟨hd a ha, fun b _ hb => ⟨symm a ha b hb, fun c _ hc => ?_⟩⟩
    refine ⟨_, ?_, rfl, tri a ha b hb c hc⟩
    exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, List.mem_flatMap.mpr
      ⟨b, List.mem_range.mpr hb, List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩⟩
  · intro t htt r hr
    dsimp only [cert, flag]
    change r + 3 < R at hr
    rw [entry _ htt (show r < R by omega), entry _ htt (show r + 1 < R by omega),
      entry _ htt (show r + 2 < R by omega), entry _ htt hr]
    exact hs t htt r hr
  · intro t htt r hr
    dsimp only [cert, lookup]
    change r + 1 < R at hr
    rw [entry _ htt (show r < R by omega), entry _ htt hr]
    exact ho t htt r hr

/-! ### Size of the constructed certificate -/

private theorem input_sizes {x : Bits} {i : Instance} (hx : bitDecode x = some i) :
    i.2.size ≤ x.length + 1 ∧ ∀ a b, (distance i a b).size ≤ x.length + 1 := by
  obtain ⟨p, q, rfl, hp, hq⟩ := decoded_pair_parts hx
  have hs (r : Bits) (a : ℕ) (ha : bitDecode r = some a) : a.size - 1 ≤ r.length := by
    have e : decodeNat r = a := Option.some.inj ha
    have := ResourceConstrainedScheduling.size_decodeNat_le r
    rw [e] at this
    omega
  have hrows := sum_le_of_decode (fun row : List ℕ => (row.map fun a => a.size - 1).sum)
    (fun _ _ h => sum_le_of_decode (fun a => a.size - 1) hs h) hp
  rw [List.length_append, length_delimit]
  refine ⟨by have := hs q _ hq; omega, fun a b => ?_⟩
  unfold distance
  by_cases ha : a < i.1.length
  · rw [List.getD_eq_getElem _ _ ha]
    by_cases hb : b < i.1[a].length
    · rw [List.getD_eq_getElem _ _ hb]
      have hr := List.le_sum_of_mem (List.mem_map_of_mem
        (f := fun row : List ℕ => (row.map fun k => k.size - 1).sum) (List.getElem_mem ha))
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun k : ℕ => k.size - 1)
        (List.getElem_mem hb))
      omega
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  · rw [List.getD_eq_default _ _ (by omega : i.1.length ≤ a)]
    simp

private theorem sums_length (i : Instance) :
    (sums i).length = numTeams i * numTeams i * numTeams i := by
  simp [sums, List.length_flatMap, List.map_const', List.sum_replicate, Nat.mul_assoc]

private theorem encodedSums {x : Bits} {i : Instance} (hx : bitDecode x = some i) {y : ℕ}
    (hy : 2 * (x.length + 1) = y) : (bitEncode (sums i)).length ≤ y * y * y * (2 * y + 1) := by
  have hn : numTeams i ≤ x.length := decoded_fst_list_length_le hx
  refine (list_nat_encode_length_le _ y ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro a ha
    obtain ⟨b, -, hb⟩ := List.mem_flatMap.mp ha
    obtain ⟨c, -, hc⟩ := List.mem_flatMap.mp hb
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
    have hd := (input_sizes hx).2
    have h₁ := Nat.size_le.mp (hd b c)
    have h₂ := Nat.size_le.mp (hd c d)
    apply Nat.size_le.mpr
    have h : x.length + 1 + 1 ≤ y := by omega
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    rw [pow_succ]
    omega
  · rw [sums_length]
    have e : numTeams i ≤ y := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul e e) e

private theorem encodedTable {α : Type} [BitstringEncoding α] {n R y : ℕ} {f : ℕ → ℕ → α}
    (hn : n ≤ y) (hr : R ≤ y) (hf : ∀ t < n, ∀ r < R, (bitEncode (f t r)).length ≤ y) :
    (bitEncode (tab n R f)).length ≤ y * (2 * (y * (2 * y + 1)) + 1) := by
  refine (MinimumEquivalentDigraph.length_encode_list_le _ (y * (2 * y + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [tab] using hn))
  intro row hrow
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hrow
  refine (MinimumEquivalentDigraph.length_encode_list_le _ y ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hr))
  intro a ha
  obtain ⟨r, h, rfl⟩ := List.mem_map.mp ha
  exact hf t (List.mem_range.mp ht) r (List.mem_range.mp h)

private theorem pairLength {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]

-- Two lists, three tables, the cubic list of two-edge sums and the fixed header.
private def budget {α : Type} [Semiring α] (k : α) : α :=
  let y := 2 * (k + 1)
  let row := y * (2 * y + 1)
  let table := y * (2 * row + 1)
  2 * (9 * y + 4) + 4 * row + 5 * table + 2 * (y * y * y * (2 * y + 1)) + 6

private theorem short {x : Bits} {i : Instance} (hx : bitDecode x = some i) {o h}
    (hg : IsDoubleRoundRobin (numTeams i) o h)
    (ht : totalTravel (distance i) (numTeams i) o h ≤ i.2) :
    (bitEncode (cert i o h)).length ≤ budget x.length := by
  let n := numTeams i
  let R := numRounds n
  let L := R - 1
  let v := venue o h
  let y := 2 * (x.length + 1)
  have hn : n ≤ x.length := decoded_fst_list_length_le hx
  have hn' : n + 1 ≤ y := by unfold y; omega
  have hr : R + 1 ≤ y := by unfold R numRounds y; omega
  have hk : i.2.size ≤ y := (input_sizes hx).1.trans (by unfold y; omega)
  have small (k : ℕ) (h : k ≤ y) : k.size ≤ y := Nat.size_le.mpr (h.trans_lt Nat.lt_two_pow_self)
  have hJ := bounded_nat_list_encode_length_le (List.range (R + 1)) y (by simpa using hr)
    (fun _ h => (List.mem_range.mp h).trans_le hr)
  have hS := encodedSums hx (y := y) rfl
  have hO := encodedTable (f := o) (Nat.le_of_succ_le hn') (Nat.le_of_succ_le hr) (by
    intro t htt r hrr
    rw [BinaryNatEncoding.length_bitEncode]
    exact small _ ((hg.1 t htt r hrr).1.le.trans (Nat.le_of_succ_le hn')))
  have hH := encodedTable (f := h) (Nat.le_of_succ_le hn') (Nat.le_of_succ_le hr) (by
    intro t _ r _
    change 1 ≤ y
    omega)
  have sm : Monotone (spent i v L) := monotone_nat_of_le_succ fun t => by
    rw [spent_succ]
    exact Nat.le_add_right _ _
  have bound (t : ℕ) (he : t ≤ n) : spent i v L t ≤ i.2 := (sm he).trans ht
  have hB : (bitEncode ((List.range (n + 1)).map (spent i v L))).length ≤ y * (2 * y + 1) := by
    refine (list_nat_encode_length_le _ y ?_).trans (Nat.mul_le_mul_right _ (by simpa using hn'))
    intro a ha
    obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
    exact (Nat.size_le_size (bound t (Nat.le_of_lt_succ (List.mem_range.mp ht')))).trans hk
  have hA := encodedTable (f := fun t r => spent i v L t + arrival i v t r)
    (Nat.le_of_succ_le hn') (Nat.le_of_succ_le hr) (by
      intro t htt r hrr
      have am : Monotone (arrival i v t) := monotone_nat_of_le_succ fun k => by
        rw [arrival_succ]
        exact Nat.le_add_right _ _
      have e := am (show r ≤ L by unfold L; omega)
      have b := bound (t + 1) htt
      rw [spent_succ] at b
      rw [BinaryNatEncoding.length_bitEncode]
      exact (Nat.size_le_size (by omega)).trans hk)
  have hheader : (bitEncode (n, n / 2, n - 1, R, L)).length ≤ 9 * y + 4 := by
    simp only [pairLength, BinaryNatEncoding.length_bitEncode]
    have := small n (by omega)
    have := small (n / 2) (by omega)
    have := small (n - 1) (by omega)
    have := small R (by omega)
    have := small L (by unfold L; omega)
    omega
  change (bitEncode ((n, n / 2, n - 1, R, L), List.range (R + 1), sums i, tab n R o, tab n R h,
    (List.range (n + 1)).map (spent i v L),
    tab n R fun t r => spent i v L t + arrival i v t r)).length ≤ _
  rw [pairLength, pairLength (List.range _), pairLength (sums _), pairLength (tab _ _ o),
    pairLength (tab _ _ h), pairLength (List.map _ _)]
  dsimp only [budget]
  unfold y at hJ hB hO hH hA hS
  omega

/-- **TRAVELING TOURNAMENT PROBLEM with maximum streak 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem travelingTournamentThree_mem_NP :
    travelingTournamentThreeDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨v, hv, e⟩ := verifier
  refine ⟨budget Polynomial.X, v, hv, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [travelingTournamentThreeDec, hx, e]
  | some i =>
    simp only [travelingTournamentThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, o, h, hg, hs, ho, ht⟩
      refine ⟨bitEncode (cert i o h), ?_, (e _ _).2
        ⟨i, cert i o h, hx, bitDecode_bitEncode _, complete hw hg hs ho ht⟩⟩
      simpa [budget] using short hx hg ht
    · rintro ⟨w, -, hw⟩
      obtain ⟨j, c, hj, -, hc⟩ := (e x w).1 hw
      obtain rfl := Option.some.inj (hx.symm.trans hj)
      exact sound hc

end MetaMathlibExt.Complexity.NPComplete.TravelingTournamentThree
