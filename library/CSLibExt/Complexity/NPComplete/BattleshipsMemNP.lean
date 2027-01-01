/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BattleshipsDefs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.DecodedTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.RawFrames
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Enum

/-!
# Battleships belongs to NP

The certificate is the list of placements itself. The first cells are distinct and lie on
the board, so their number is at most the product of the lengths of the two tally lists.
The fleet list bounds the length of each ship, even though the multiplicities are binary.

The verifier indexes lists by pairing each entry with its position. To compute a tally it
emits one bit per occupied cell in the row or column and takes the length of the result.
No loop uses a binary input number as its running time.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Battleships

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit
open DecodedInputTests

/-! ### Counting and indexing decoded lists -/

section

variable {X α β : Type} [BitstringEncoding X] [BitstringEncoding α] [BitstringEncoding β]

private theorem Reads.cond {P : X → Prop} [inst : DecidablePred P] {f g : X → α}
    (hp : Checks P) (hf : Reads f) (hg : Reads g) :
    Reads fun x => if P x then f x else g x := by
  obtain ⟨t, ht, he⟩ := hp
  obtain ⟨r, hr, ef⟩ := hf
  obtain ⟨u, hu, eg⟩ := hg
  refine ⟨_, polyIte ht hr hu, ?_⟩
  intro s x hx
  simp only [he hx]
  split
  · exact ef hx
  · exact eg hx

private theorem Checks.isTrue {b : X → Bool} (hb : Reads b) : Checks fun x => b x = true := by
  obtain ⟨t, ht, he⟩ := hb
  refine ⟨_, polyHead ht, ?_⟩
  intro s x hx
  rw [bool_eq_of_decode (he hx)]
  rfl

-- Canonicalize only the list passed to the raw map, not the surrounding input.
private theorem Reads.mapList {L : X → List α} {f : List α → β} (hl : Reads L)
    (hc : PolyCanonical α) (hf : PolyRaw f) : Reads fun x => f (L x) := by
  obtain ⟨r, hr, er⟩ := hl
  obtain ⟨c, ht, ec⟩ := polyCanonical_list hc
  obtain ⟨g, hg, eg⟩ := hf
  refine ⟨_, (hr.comp ht).comp hg, ?_⟩
  intro s x hx
  simp only [Function.comp_apply, ec _ _ (er hx), eg, bitDecode_bitEncode]

private theorem Checks.allAt {L : X → List α} (hl : Reads L) (hc : PolyCanonical α)
    {R : X → α → ℕ → Prop} (hp : Checks fun y : X × (α × ℕ) => R y.1 y.2.1 y.2.2) :
    Checks fun x => ∀ k : Fin (L x).length, R x (L x)[k] k := by
  have h := Checks.all (p := fun x y => R x y.1 y.2) (Reads.mapList hl hc PolyRaw.zipIdx) hp
  simpa only [List.forall_mem_zipIdx', Fin.forall_iff, Fin.getElem_fin] using h

-- Emit one bit for each matching entry; the length in binary is its count.
private theorem Reads.count {L : X → List α} (hl : Reads L) {r : X → α → Bool}
    (hp : Checks fun y : X × α => r y.1 y.2 = true) : Reads fun x => (L x).countP (r x) := by
  obtain ⟨f, hf, ef⟩ := hl
  obtain ⟨p, ht, ep⟩ := Decoded.Tests.pair hp
  let emit (s b : List Bool) := if p (delimit s ++ b) then [false] else []
  have he : IsPolyTime fun t => emit (firstFrame t) (afterFrame t) :=
    polyIte ((polyPack polyFirstFrame polyAfterFrame).comp ht)
      (PolyRaw.const [false]).isPolyTime (PolyRaw.const []).isPolyTime
  refine ⟨_, (polyFlatMapFrames (F := emit) polyId hf he).comp polyLengthBinary, ?_⟩
  intro s x hx
  let mark (a : α) := if r x a then [false] else []
  have hlen (l : List α) : (l.flatMap mark).length = l.countP (r x) := by
    induction l with
    | nil => rfl
    | cons a l ih => cases ha : r x a <;> simp [mark, ha, ih]
  have hbits (b a) (hb : bitDecode b = some a) : emit s b = mark a := by
    simp only [emit, mark, ep hx hb]
  simp only [Function.comp_apply, flatMapFrames_eq (ef hx) hbits, hlen]
  exact bitDecode_bitEncode _

private theorem Reads.indices {L : X → List ℕ} (hl : Reads L) :
    Reads fun x => List.range (L x).length :=
  Reads.mapList hl polyCanonical_nat PolyRaw.rangeLength

private theorem Reads.card {L : X → List ℕ} (hl : Reads L) {R : X → ℕ → Prop}
    (hp : Checks fun y : X × ℕ => R y.1 y.2) :
    Reads fun x => {j | j < (L x).length ∧ R x j}.ncard := by
  classical
  have h := Reads.count (Reads.indices hl) (r := fun x j => decide (R x j)) (by simpa using hp)
  convert h using 1
  funext x
  let t := (List.range (L x).length).filter fun j => decide (R x j)
  have he : {j | j < (L x).length ∧ R x j} = (t.toFinset : Set ℕ) := by ext; simp [t]
  rw [he, Set.ncard_coe_finset, List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.countP_eq_length_filter]

end

/-! ### A finite check for the placement -/

private abbrev Cell := ℕ × ℕ

-- On long ships we deliberately inspect only the prefix indexed by the fleet list.
-- The fleet check independently rejects every such ship.
private def segment (F : List ℕ) (s : Ship) (t : ℕ) : Cell :=
  if s.2.1 then (s.1.1 + min t F.length, s.1.2) else (s.1.1, s.1.2 + min t F.length)

private def cells (F : List ℕ) (s : Ship) : Set Cell :=
  {p | ∃ t < F.length, t < s.2.2 ∧ p = segment F s t}

private def filled (F : List ℕ) (P : List Ship) (p : Cell) : Prop :=
  ∃ s ∈ P, p ∈ cells F s

private def fleet (F : List ℕ) (P : List Ship) : Prop :=
  (∀ k : Fin F.length, P.countP (fun s => s.2.2 = k.val + 1) = F[k]) ∧
    ∀ s ∈ P, s.2.2 ≤ F.length

private theorem fleet_iff (F : List ℕ) (P : List Ship) :
    fleet F P ↔ ∀ k, P.countP (fun s => s.2.2 = k + 1) = F.getD k 0 := by
  constructor
  · rintro ⟨h, hb⟩ k
    by_cases hk : k < F.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact h ⟨k, hk⟩
    · rw [List.getD_eq_default _ _ (by omega), List.countP_eq_zero]
      intro s hs
      have := hb s hs
      simp only [decide_eq_true_eq]
      omega
  · intro h
    constructor
    · intro k
      rw [h, List.getD_eq_getElem _ _ k.isLt]
      rfl
    · intro s hs
      by_contra! he
      have hp : 0 < P.countP (fun a => a.2.2 = (s.2.2 - 1) + 1) :=
        List.countP_pos_iff.mpr ⟨s, hs, by simp only [decide_eq_true_eq]; omega⟩
      rw [h, List.getD_eq_default _ _ (by omega)] at hp
      exact (lt_irrefl _ hp)

private def check (i : BattleshipsInstance) (P : List Ship) : Prop :=
  WellFormed i ∧ fleet i.2.2.1 P ∧
    (∀ s ∈ P, 0 < s.2.2 ∧ ∀ p ∈ cells i.2.2.1 s, p.1 < i.1.length ∧ p.2 < i.2.1.length) ∧
    (∀ c ∈ i.2.2.2, (filled i.2.2.1 P c.1 ↔ c.2 = true)) ∧
    (∀ a b : Fin P.length, a ≠ b →
      ∀ p ∈ cells i.2.2.1 P[a], ∀ q ∈ cells i.2.2.1 P[b], ¬Near p q) ∧
    (∀ r : Fin i.1.length, {c | c < i.2.1.length ∧ filled i.2.2.1 P (r, c)}.ncard = i.1[r]) ∧
    ∀ c : Fin i.2.1.length, {r | r < i.1.length ∧ filled i.2.2.1 P (r, c)}.ncard = i.2.1[c]

private theorem cells_eq {F : List ℕ} {s : Ship} (h : s.2.2 ≤ F.length) :
    cells F s = shipCells s := by
  ext p
  constructor
  · rintro ⟨t, ht, hs, rfl⟩
    exact ⟨t, hs, by simp only [segment, min_eq_left ht.le]⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht.trans_le h, ht, by simpa only [segment, min_eq_left (ht.le.trans h)] using he⟩

private theorem feasible_iff (i : BattleshipsInstance) :
    WellFormed i ∧ BattleshipsFeasible i ↔ ∃ P, check i P := by
  unfold BattleshipsFeasible check
  rw [← exists_and_left]
  refine exists_congr fun P => and_congr_right fun _ => ?_
  rw [← fleet_iff]
  refine and_congr_right fun hf => ?_
  have hc (s : Ship) (hs : s ∈ P) := cells_eq (hf.2 s hs)
  have ho : filled i.2.2.1 P = Occupied P := by
    funext p
    exact propext (exists_congr fun s => and_congr_right fun hs => by rw [hc s hs])
  have hi (j : Fin P.length) := hc P[j] (List.getElem_mem _)
  simp only [ho, hi]
  apply and_congr_left'
  exact forall_congr' fun s => forall_congr' fun hs => by rw [hc s hs]

/-! ### Polynomial time for each clause -/

section

variable {X : Type} [BitstringEncoding X] {F : X → List ℕ} {P : X → List Ship}
  {s : X → Ship} {p q : X → Cell}

private theorem Checks.sameCell (hp : Reads p) (hq : Reads q) : Checks fun x => p x = q x := by
  simpa only [Prod.ext_iff] using (Checks.eq hp.fst hq.fst).and (Checks.eq hp.snd hq.snd)

private theorem Checks.near (hp : Reads p) (hq : Reads q) : Checks fun x => Near (p x) (q x) := by
  have next {a b : X → ℕ} (ha : Reads a) (hb : Reads b) : Checks fun x => a x ≤ b x + 1 :=
    Decoded.Test.le ha (Decoded.Readable.add hb (Reads.const 1))
  exact (next hp.fst hq.fst).and ((next hq.fst hp.fst).and
    ((next hp.snd hq.snd).and (next hq.snd hp.snd)))

private theorem Reads.segmentAt (hF : Reads F) (hs : Reads s) {t : X → ℕ} (ht : Reads t) :
    Reads fun x => segment (F x) (s x) (t x) := by
  have hlen : Reads (fun x => (F x).length) := Decoded.Readable.len hF
  have offset : Reads (fun x => min (t x) (F x).length) := by
    simpa only [min_def] using Reads.cond (P := fun x => t x ≤ (F x).length)
      (Decoded.Test.le ht hlen) ht hlen
  unfold segment
  exact Reads.cond (Checks.isTrue hs.snd.fst)
    (Reads.pair (Decoded.Readable.add hs.fst.fst offset) hs.fst.snd)
    (Reads.pair hs.fst.fst (Decoded.Readable.add hs.fst.snd offset))

private theorem Checks.allCells (hF : Reads F) (hs : Reads s) {R : X → Cell → Prop}
    (hp : Checks fun y : X × ℕ => R y.1 (segment (F y.1) (s y.1) y.2)) :
    Checks fun x => ∀ a ∈ cells (F x) (s x), R x a := by
  have h := Checks.all (Reads.indices hF)
    (p := fun x t => t < (s x).2.2 → R x (segment (F x) (s x) t))
    ((Checks.lt Reads.self.snd hs.lift.snd.snd).imp hp)
  simp only [List.mem_range] at h
  convert h using 1
  funext x
  apply propext
  constructor
  · exact fun ha t ht hlen => ha _ ⟨t, ht, hlen, rfl⟩
  · rintro ha _ ⟨t, ht, hlen, rfl⟩
    exact ha t ht hlen

private theorem Checks.inCells (hF : Reads F) (hs : Reads s) (hp : Reads p) :
    Checks fun x => p x ∈ cells (F x) (s x) := by
  have h := Checks.any (Reads.indices hF)
    (p := fun x t => t < (s x).2.2 ∧ p x = segment (F x) (s x) t)
    ((Checks.lt Reads.self.snd hs.lift.snd.snd).and
      (Checks.sameCell hp.lift (Reads.segmentAt hF.lift hs.lift Reads.self.snd)))
  simpa [cells] using h

private theorem Checks.occupied (hF : Reads F) (hP : Reads P) (hp : Reads p) :
    Checks fun x => filled (F x) (P x) (p x) := by
  unfold filled
  apply Checks.any hP
  exact Checks.inCells hF.lift Reads.self.snd hp.lift

private theorem Checks.fleetOk (hF : Reads F) (hP : Reads P) :
    Checks fun x => fleet (F x) (P x) := by
  unfold fleet
  apply Checks.and
  · apply Checks.allAt hF polyCanonical_nat
      (R := fun x n k => (P x).countP (fun a => a.2.2 = k + 1) = n)
    refine Checks.eq (Reads.count hP.lift
      (r := fun (y : X × ℕ × ℕ) a => decide (a.2.2 = y.2.2 + 1)) ?_) Reads.self.snd.fst
    simp only [decide_eq_true_eq]
    exact Checks.eq Reads.self.snd.snd.snd (Decoded.Readable.add Reads.self.fst.snd.snd
      (Reads.const 1))
  · apply Checks.all hP
    exact Decoded.Test.le Reads.self.snd.snd.snd (Decoded.Readable.len hF.lift)

private theorem Checks.away (hF : Reads F) (hp : Reads p) (hs : Reads s) :
    Checks fun x => ∀ q ∈ cells (F x) (s x), ¬Near (p x) q :=
  Checks.allCells hF hs (R := fun x q => ¬Near (p x) q)
    (Checks.near hp.lift (Reads.segmentAt hF.lift hs.lift Reads.self.snd)).not

private theorem Checks.apart (hF : Reads F) (hs : Reads s) {t : X → Ship} (ht : Reads t) :
    Checks fun x => ∀ p ∈ cells (F x) (s x), ∀ q ∈ cells (F x) (t x), ¬Near p q :=
  Checks.allCells hF hs (R := fun x p => ∀ q ∈ cells (F x) (t x), ¬Near p q)
    (Checks.away hF.lift (Reads.segmentAt hF.lift hs.lift Reads.self.snd) ht.lift)

private theorem Checks.separated (hF : Reads F) (hP : Reads P) :
    Checks fun x => ∀ a b : Fin (P x).length, a ≠ b →
      ∀ p ∈ cells (F x) (P x)[a], ∀ q ∈ cells (F x) (P x)[b], ¬Near p q := by
  have hc : PolyCanonical Ship := polyCanonical_prod
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
    (polyCanonical_prod polyCanonical_bool polyCanonical_nat)
  simp only [ne_eq, ← Fin.val_inj]
  apply Checks.allAt hP hc (R := fun x s j => ∀ b : Fin (P x).length, j ≠ b.val →
    ∀ p ∈ cells (F x) s, ∀ q ∈ cells (F x) (P x)[b], ¬Near p q)
  apply Checks.allAt hP.lift hc (R := fun (y : X × Ship × ℕ) s j => y.2.2 ≠ j →
    ∀ p ∈ cells (F y.1) y.2.1, ∀ q ∈ cells (F y.1) s, ¬Near p q)
  exact (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.snd).not.imp
    (Checks.apart hF.lift.lift Reads.self.fst.snd.fst Reads.self.snd.fst)

private theorem Checks.uniqueGivens {G : X → List (Cell × Bool)} (hg : Reads G) :
    Checks fun x => ((G x).map Prod.fst).Nodup := by
  have hc := polyCanonical_prod (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
    polyCanonical_bool
  suffices h : Checks (fun x => ∀ a b : Fin (G x).length, (G x)[a].1 = (G x)[b].1 →
      a.val = b.val) by
    simpa only [List.nodup_iff_injective_getElem, Function.Injective, Fin.forall_iff,
      List.length_map, List.getElem_map, Fin.getElem_fin, Fin.mk.injEq] using h
  apply Checks.allAt hg hc (R := fun x a j => ∀ b : Fin (G x).length, a.1 = (G x)[b].1 → j = b.val)
  apply Checks.allAt hg.lift hc (R := fun (y : X × (Cell × Bool) × ℕ) b k =>
    y.2.1.1 = b.1 → y.2.2 = k)
  exact (Checks.sameCell Reads.self.fst.snd.fst.fst Reads.self.snd.fst.fst).imp
    (Checks.eq Reads.self.fst.snd.snd Reads.self.snd.snd)

variable {i : X → BattleshipsInstance}

private theorem Checks.wellFormed (hi : Reads i) : Checks fun x => WellFormed (i x) := by
  unfold WellFormed
  refine Checks.and ?_ (Checks.uniqueGivens hi.snd.snd.snd)
  apply Checks.all hi.snd.snd.snd
  exact Checks.and (Decoded.Reads.ltLen Reads.self.snd.fst.fst hi.fst.lift)
    (Decoded.Reads.ltLen Reads.self.snd.fst.snd hi.snd.fst.lift)

private theorem Checks.inside (hi : Reads i) (hs : Reads s) : Checks fun x =>
    0 < (s x).2.2 ∧ ∀ p ∈ cells (i x).2.2.1 (s x),
      p.1 < (i x).1.length ∧ p.2 < (i x).2.1.length := by
  refine (Checks.lt (Reads.const 0) hs.snd.snd).and ?_
  apply Checks.allCells hi.snd.snd.fst hs (R := fun x p =>
    p.1 < (i x).1.length ∧ p.2 < (i x).2.1.length)
  have h := Reads.segmentAt (hi.snd.snd.fst.lift (γ := ℕ)) hs.lift Reads.self.snd
  exact Checks.and (Decoded.Reads.ltLen h.fst hi.fst.lift)
    (Decoded.Reads.ltLen h.snd hi.snd.fst.lift)

private theorem Checks.tallies (hi : Reads i) (hP : Reads P) : Checks fun x =>
    (∀ r : Fin (i x).1.length,
      {c | c < (i x).2.1.length ∧ filled (i x).2.2.1 (P x) (r, c)}.ncard = (i x).1[r]) ∧
    ∀ c : Fin (i x).2.1.length,
      {r | r < (i x).1.length ∧ filled (i x).2.2.1 (P x) (r, c)}.ncard = (i x).2.1[c] := by
  apply Checks.and
  · apply Checks.allAt hi.fst polyCanonical_nat (R := fun x n r =>
      {c | c < (i x).2.1.length ∧ filled (i x).2.2.1 (P x) (r, c)}.ncard = n)
    refine Checks.eq (Reads.card hi.snd.fst.lift (R := fun (y : X × ℕ × ℕ) c =>
      filled (i y.1).2.2.1 (P y.1) (y.2.2, c)) ?_) Reads.self.snd.fst
    exact Checks.occupied hi.snd.snd.fst.lift.lift hP.lift.lift
      (Reads.self.fst.snd.snd.pair Reads.self.snd)
  · apply Checks.allAt hi.snd.fst polyCanonical_nat (R := fun x n c =>
      {r | r < (i x).1.length ∧ filled (i x).2.2.1 (P x) (r, c)}.ncard = n)
    refine Checks.eq (Reads.card hi.fst.lift (R := fun (y : X × ℕ × ℕ) r =>
      filled (i y.1).2.2.1 (P y.1) (r, y.2.2)) ?_) Reads.self.snd.fst
    exact Checks.occupied hi.snd.snd.fst.lift.lift hP.lift.lift
      (Reads.self.snd.pair Reads.self.fst.snd.snd)

private theorem checkPoly (hi : Reads i) (hP : Reads P) :
    Checks fun x => check (i x) (P x) := by
  have hF := hi.snd.snd.fst
  unfold check
  refine (Checks.wellFormed hi).and ((Checks.fleetOk hF hP).and (Checks.and ?_ (Checks.and ?_
    ((Checks.separated hF hP).and (Checks.tallies hi hP)))))
  · apply Checks.all hP
    exact Checks.inside hi.lift Reads.self.snd
  · apply Checks.all hi.snd.snd.snd
    have h := Checks.occupied (hF.lift (γ := Cell × Bool)) hP.lift Reads.self.snd.fst
    have k := Checks.isTrue (Reads.self (α := X × Cell × Bool)).snd.snd
    simpa only [iff_iff_implies_and_implies] using (h.imp k).and (k.imp h)

end

/-! ### The certificate bound -/

private theorem first_mem {i : BattleshipsInstance} {P : List Ship} (h : check i P)
    {s : Ship} (hs : s ∈ P) : s.1 ∈ cells i.2.2.1 s := by
  rw [cells_eq (h.2.1.2 s hs)]
  exact ⟨0, (h.2.2.1 s hs).1, by simp⟩

-- Non-touching gives an injection into the grid even if the input asks for huge counts.
private theorem placements_le {i : BattleshipsInstance} {P : List Ship} (h : check i P) :
    P.length ≤ i.1.length * i.2.1.length := by
  have hmem (j : Fin P.length) : P[j].1 ∈ cells i.2.2.1 P[j] := first_mem h (List.getElem_mem _)
  have hb (j : Fin P.length) := (h.2.2.1 P[j] (List.getElem_mem _)).2 _ (hmem j)
  let pos : Fin P.length → Fin i.1.length × Fin i.2.1.length :=
    fun j => (⟨P[j].1.1, (hb j).1⟩, ⟨P[j].1.2, (hb j).2⟩)
  have hinj : Function.Injective pos := by
    intro a b he
    by_contra hne
    apply h.2.2.2.2.1 a b hne _ (hmem a) _ (hmem b)
    have hr : P[a].1.1 = P[b].1.1 := congrArg (fun t => t.1.val) he
    have hc : P[a].1.2 = P[b].1.2 := congrArg (fun t => t.2.val) he
    rw [Near, hr, hc]
    simp
  simpa using Fintype.card_le_of_injective pos hinj

private theorem certificate_bound {x : List Bool} {i : BattleshipsInstance} {P : List Ship}
    (hx : bitDecode x = some i) (h : check i P) :
    (bitEncode P).length ≤ 14 * (x.length + 1) ^ 3 := by
  have hr := decoded_fst_list_length_le hx
  have hc := decoded_middle_list_length_le hx
  have hf := (decoded_middle_list_length_le (decode_pair_fields hx).2).trans
    (length_afterFrame_le x)
  have hp := (placements_le h).trans (Nat.mul_le_mul hr hc)
  have hs (s : Ship) (hs : s ∈ P) : (bitEncode s).length ≤ 7 * x.length + 6 := by
    have hb := (h.2.2.1 s hs).2 _ (first_mem h hs)
    have := (size_le_self s.1.1).trans (hb.1.le.trans hr)
    have := (size_le_self s.1.2).trans (hb.2.le.trans hc)
    have := (size_le_self s.2.2).trans ((h.2.1.2 s hs).trans hf)
    simp only [length_bitEncode_prod, length_bitEncode_bool, BinaryNatEncoding.length_bitEncode]
    omega
  refine (length_bitEncode_list_le hs).trans ?_
  calc
    _ ≤ x.length * x.length * (2 * (7 * x.length + 6) + 1) := Nat.mul_le_mul_right _ hp
    _ ≤ 14 * (x.length + 1) ^ 3 := by nlinarith

/-- **BATTLESHIPS belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem battleships_mem_NP :
    battleshipsDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_list polyDecodable_nat
  have hc := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi : PolyDecodable BattleshipsInstance := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_list (polyDecodable_prod hc polyDecodable_bool))))
  have hs : PolyDecodable (List Ship) := polyDecodable_list
    (polyDecodable_prod hc (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ BattleshipsFeasible i)
    (check := check) hi hs (Polynomial.C 14 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    (checkPoly Reads.self.fst Reads.self.snd) (fun i P h => (feasible_iff i).mpr ⟨P, h⟩)
    (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := BattleshipsInstance) x <;> simp [battleshipsDec, hx]
  · obtain ⟨P, h⟩ := (feasible_iff i).mp hg
    exact ⟨P, h, by simpa using certificate_bound hx h⟩

end MetaMathlibExt.Complexity.NPComplete.Battleships
