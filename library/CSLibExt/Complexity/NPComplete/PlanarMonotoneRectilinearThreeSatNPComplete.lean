/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSatDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.Preimage
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Planar monotone rectilinear 3SAT

For membership, check the drawing supplied with the instance, then pad the clauses to
monotone triples. For hardness, read a monotone formula one clause per row, passing the
assignment down columns. A fixed crossover transmits a column bit past a row bit. A second
pass in reverse column order connects each row to the next by nested pairs of implications.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSat

open BitstringEncoding ComplexityTheory Cslib.Logic.LegacyPL
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private abbrev Drawing := PlanarMonotoneRectilinearThreeSatInstance
private abbrev Formula := MonotoneThreeSat.MonotoneThreeSatInstance

/-! ### Bounded tests on the canonical encoding -/

section Tests

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawFst {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).1 :=
  h.comp PolyRaw.fst

private theorem rawSnd {f : α → β × γ} (h : PolyRaw f) : PolyRaw fun a => (f a).2 :=
  h.comp PolyRaw.snd

private theorem rawLen {f : α → List β} (h : PolyRaw f) : PolyRaw fun a => (f a).length :=
  h.comp PolyRaw.length

private theorem rawIndices {f : α → List β} (h : PolyRaw f) :
    PolyRaw fun a => List.range (f a).length := h.comp PolyRaw.rangeLength

-- Index the canonical frames, using the default exactly when the index is out of range.
private theorem rawGet {f : α → List β} {g : α → ℕ} (d : β) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => (f a).getD (g a) d := by
  refine (hf.pair hg).comp (g := fun q => q.1.getD q.2 d) ?_
  refine ⟨fun s => if frameLt (afterFrame s) (firstFrame s) then
      frameAt (afterFrame s) (firstFrame s) else bitEncode d,
    polyIte (polyFrameLt polyAfterFrame polyFirstFrame)
      (polyFrameAt polyAfterFrame polyFirstFrame) (polyConst _), ?_⟩
  rintro ⟨l, k⟩
  have hb : undelimitBlocks (bitEncode l) = some (l.map bitEncode) := by
    rw [PolyRaw.encode_list, undelimitBlocks_flatten_delimit]
  rw [PolyRaw.encode_pair]
  simp only [firstFrame_delimit, afterFrame_delimit, frameLt_decode (bitDecode_bitEncode l)]
  change (if decide (Computability.decodeNat (Computability.encodeNat k) < l.length) then
    frameAt (Computability.encodeNat k) (bitEncode l) else bitEncode d) = _
  rw [Computability.decode_encodeNat]
  by_cases hk : k < l.length
  · simp [hk, frameAt, hb, Computability.decode_encodeNat]
  · simp [hk]

private def Test (P : α → Prop) := ∃ f : α → Bool, PolyRaw f ∧ ∀ a, f a = true ↔ P a

variable {P Q : α → Prop}

private theorem Test.congr (h : Test P) (e : ∀ a, P a ↔ Q a) : Test Q := by
  obtain ⟨f, hf, he⟩ := h
  exact ⟨f, hf, fun a => (he a).trans (e a)⟩

private theorem Test.branch {f g : α → β} [d : ∀ a, Decidable (P a)] (h : Test P)
    (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun a => if P a then f a else g a := by
  obtain ⟨p, hp, he⟩ := h
  exact (hp.ite hf hg).congr fun a => by simp only [he]

private theorem Test.both (hp : Test P) (hq : Test Q) : Test fun a => P a ∧ Q a := by
  obtain ⟨p, h, e⟩ := hp
  obtain ⟨q, k, d⟩ := hq
  exact ⟨_, PolyRaw.boolOp (· && ·) h k, fun _ => by simp [e, d]⟩

private theorem Test.either (hp : Test P) (hq : Test Q) : Test fun a => P a ∨ Q a := by
  obtain ⟨p, h, e⟩ := hp
  obtain ⟨q, k, d⟩ := hq
  exact ⟨_, PolyRaw.boolOp (· || ·) h k, fun _ => by simp [e, d]⟩

private theorem Test.neg (hp : Test P) : Test fun a => ¬ P a := by
  obtain ⟨p, h, e⟩ := hp
  exact ⟨_, h.ite (PolyRaw.const false) (PolyRaw.const true), fun a => by
    simp only [← e a]; cases p a <;> simp⟩

private theorem Test.imp (hp : Test P) (hq : Test Q) : Test fun a => P a → Q a :=
  (hp.neg.either hq).congr fun _ => imp_iff_not_or.symm

private theorem testEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test fun a => f a = g a := ⟨_, (hf.pair hg).comp PolyRaw.natEq, fun _ => by simp⟩

private theorem testBool {f g : α → Bool} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test fun a => f a = g a := ⟨_, PolyRaw.boolOp (· == ·) hf hg, fun _ => by simp⟩

private theorem testLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test fun a => f a < g a := ⟨_, (hf.pair hg).comp PolyRaw.natLt, fun _ => by simp⟩

private theorem testLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    Test fun a => f a ≤ g a := (testLt hg hf).neg.congr fun _ => not_lt

private theorem testAll {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Test fun z : α × β => p z.1 z.2) : Test fun a => ∀ x ∈ l a, p a x := by
  obtain ⟨f, hf, he⟩ := hp
  have h := PolyRaw.listMap (f := fun a b => f (a, b)) hl hf
  have fold := PolyRaw.foldl (PolyRaw.boolOp (· && ·) PolyRaw.fst PolyRaw.snd) (Polynomial.C 1)
    (fun (_ : Bool) (_ : List Bool) => by simp [PolyRaw.encode_bool])
  refine ⟨_, ((PolyRaw.const true).pair h).comp fold, fun a => ?_⟩
  suffices ∀ (L : List β) (b : Bool),
      (L.map (fun x => f (a, x))).foldl (· && ·) b = true ↔ b = true ∧ ∀ x ∈ L, p a x by
    simpa using this (l a) true
  intro L
  induction L with
  | nil => simp
  | cons x L ih => intro b; simp [ih, he, and_assoc]

private theorem testBound {l : α → List β} {p : α → ℕ → Prop} (hl : PolyRaw l)
    (hp : Test fun z : α × ℕ => p z.1 z.2) : Test fun a => ∀ j < (l a).length, p a j :=
  (testAll (p := p) (rawIndices hl) hp).congr fun _ => by simp

private theorem testSome {l : α → List β} {p : α → β → Prop} (hl : PolyRaw l)
    (hp : Test fun z : α × β => p z.1 z.2) : Test fun a => ∃ x ∈ l a, p a x :=
  (testAll (p := fun a x => ¬ p a x) hl hp.neg).neg.congr fun _ => by simp

end Tests

local macro "drawing_poly" : tactic => `(tactic| with_reducible
  repeat' first
    | exact PolyRaw.id | apply PolyRaw.const
    | apply rawFst | apply rawSnd | apply rawLen | apply rawIndices | apply rawGet
    | apply PolyRaw.listMap | apply PolyRaw.listFlatMap | apply PolyRaw.pair
    | apply PolyRaw.natAdd | apply PolyRaw.natMul | apply PolyRaw.natSub
    | apply PolyRaw.cons | apply PolyRaw.append | apply PolyRaw.ite | apply PolyRaw.natDiv
    | apply Test.branch
    | apply Test.both | apply Test.either | apply Test.neg | apply Test.imp
    | apply testLt | apply testLe | apply testEq | apply testBool
    | apply testBound | apply testAll | apply testSome)

private theorem testMono : Test MonotoneThreeSat.WellFormed := by
  unfold MonotoneThreeSat.WellFormed
  drawing_poly

/-! ### Checking the drawing, with all loops bounded by lists -/

private theorem nodup_iff (l : List ℕ) : l.Nodup ↔
    ∀ j < l.length, ∀ k < l.length, l.getD j 0 = l.getD k 0 → j = k := by
  constructor
  · intro h j hj k hk
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
    exact h.getElem_inj_iff.mp
  · intro h
    apply List.nodup_iff_injective_get.2
    intro i j e
    apply Fin.ext
    apply h _ i.isLt _ j.isLt
    rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
    exact e

private theorem lists_eq (l m : List ℕ) : l = m ↔
    l.length = m.length ∧ ∀ j < l.length, l.getD j 0 = m.getD j 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨e, h⟩
    exact List.ext_getElem e fun j hj hk => by
      simpa only [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] using h j hj

-- The variable count may be very large on malformed inputs. Test it for equality
-- with the interval count, and range over the latter, not the binary number.
set_option maxHeartbeats 1600000 in
-- The leg-versus-bar test composes five nested index scans with their shared input.
private theorem testDrawing : Test WellFormed := by
  unfold WellFormed IsMonotoneRectilinearRepresentation
  simp only [nodup_iff, lists_eq, side, List.headD_eq_getD, clause, leg, height, varInterval,
    ne_eq, Prod.mk.injEq]
  apply Test.both
  · drawing_poly
  apply Test.both
  · drawing_poly
  apply Test.congr (P := fun i : Drawing => i.2.2.1.length = i.1 ∧
    IsMonotoneRectilinearRepresentation (i.2.2.1.length, i.2))
  · unfold IsMonotoneRectilinearRepresentation
    simp only [lists_eq, side, List.headD_eq_getD, clause, leg, height, varInterval,
      ne_eq, Prod.mk.injEq, true_and]
    drawing_poly
  · intro i
    by_cases e : i.2.2.1.length = i.1
    · rw [e, Prod.mk.eta]
      simp only [IsMonotoneRectilinearRepresentation, lists_eq, side, List.headD_eq_getD,
        clause, leg, height, varInterval, ne_eq, Prod.mk.injEq, e, true_and]
    · simp [e]

private def pad (c : CNFClause) : CNFClause :=
  let a := c.getD 0 (0, true)
  [a, c.getD 1 a, c.getD 2 a]

private theorem pad_mem {c : CNFClause} (h : c.length ≤ 3) (hn : 0 < c.length)
    (l : ℕ × Bool) : l ∈ pad c ↔ l ∈ c := by
  match c with
  | [] => simp at hn
  | [a] | [a, b] | [a, b, d] => simp [pad, or_comm]
  | _ :: _ :: _ :: _ :: _ => simp at h; omega

private def short (i : Drawing) := WellFormed i ∧ ∀ c ∈ i.2.1, 0 < c.length

private def triples (i : Drawing) : Formula := (i.1, i.2.1.map pad)

private theorem triples_ok (i : Drawing) (h : short i) :
    MonotoneThreeSat.WellFormed (triples i) ∧
    (MonotoneThreeSat.MonotoneThreeSatFeasible (triples i) ↔
      PlanarMonotoneRectilinearThreeSatFeasible i) := by
  have mem (c) (hc : c ∈ i.2.1) := pad_mem (h.1.1 c hc).1 (h.2 c hc)
  constructor
  · intro C hC
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hC
    refine ⟨rfl, fun l hl => (h.1.1 c hc).2.2 l ((mem c hc l).mp hl), ?_⟩
    simpa only [mem c hc] using h.1.2.1 c hc
  · unfold MonotoneThreeSat.MonotoneThreeSatFeasible PlanarMonotoneRectilinearThreeSatFeasible
      PlanarThreeSat.PlanarThreeSatFeasible triples
    simp only [CNF.Satisfies, CNFClause.Satisfies, List.forall_mem_map]
    apply exists_congr
    intro a
    apply and_congr_right
    intro _
    exact forall_congr' fun c => forall_congr' fun hc => exists_congr fun l =>
      and_congr_left' (mem c hc l)

private theorem rawPad {α : Type} [BitstringEncoding α] {c : α → CNFClause}
    (hc : PolyRaw c) : PolyRaw fun a => pad (c a) := by
  have head := rawGet (0, true) hc (PolyRaw.const 0)
  have pick (k : ℕ) : PolyRaw (fun a => (c a).getD k ((c a).getD 0 (0, true))) := by
    refine ((testLt (PolyRaw.const k) (rawLen hc)).branch
      (rawGet (0, true) hc (PolyRaw.const k)) head).congr fun a => ?_
    by_cases h : k < (c a).length
    · simp only [ite_eq_left h, List.getD_eq_getElem _ _ h]
    · simp only [ite_eq_right h, List.getD_eq_default _ _ (not_lt.mp h)]
  exact head.cons ((pick 1).cons (pick 2).singleton)

private def noTriple : Formula := (0, [[]])

open Classical in
private noncomputable def forget (i : Drawing) : Formula := if short i then triples i else noTriple

private theorem rawForget : PolyRaw forget := by
  classical
  have h : Test short := by
    apply Test.both testDrawing
    drawing_poly
  unfold forget triples
  apply Test.branch h _ (PolyRaw.const _)
  exact PolyRaw.fst.pair (PolyRaw.listMap (f := fun _ c => pad c)
    (rawFst PolyRaw.snd) (rawPad PolyRaw.snd))

local macro "decode_lists" : tactic => `(tactic| repeat' first
    | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
    | exact polyCanonical_bool | apply polyDecodable_prod | apply polyDecodable_list
    | exact polyDecodable_nat | exact polyDecodable_bool)

private theorem membership : planarMonotoneRectilinearThreeSatDec ∈ NP := by
  apply mem_NP_of_polyManyOneRed MonotoneThreeSat.monotoneThreeSat_npComplete.1
  refine ⟨_, (PolyRaw.decodeElim (by decode_lists) (by decode_lists) rawForget noTriple).comp
    polyEncode, fun x => ?_⟩
  have no : ¬MonotoneThreeSat.WellFormed noTriple := by simp [noTriple, MonotoneThreeSat.WellFormed]
  have accept (j : Formula) : MonotoneThreeSat.monotoneThreeSatDec (bitEncode j) = true ↔
      MonotoneThreeSat.WellFormed j ∧ MonotoneThreeSat.MonotoneThreeSatFeasible j := by
    simp [MonotoneThreeSat.monotoneThreeSatDec, bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, Function.comp_apply, accept]
  unfold planarMonotoneRectilinearThreeSatDec
  cases bitDecode (α := Drawing) x with
  | none => simp [no]
  | some i =>
    by_cases h : short i
    · obtain ⟨hw, he⟩ := triples_ok i h
      have ef : forget i = triples i := ite_eq_left h
      simp [ef, hw, he, h.1]
    · have hn : ¬ (WellFormed i ∧ PlanarMonotoneRectilinearThreeSatFeasible i) := by
        rintro ⟨hw, a, _, ha⟩
        apply h
        refine ⟨hw, fun c hc => ?_⟩
        obtain ⟨l, hl, _⟩ := ha c hc
        exact List.length_pos_of_mem hl
      simp [forget, h, no, hn]

/-! ### Bars and their legs

A bar records its sign, height, and list of leg positions. First we work with one
position per variable. The final drawing uses the interval `[4u, 4u+2]` for variable `u`.
-/

private abbrev Bar := Bool × ℕ × List ℕ

private def Good (v : ℕ → ℕ) (n : ℕ) (b : Bar) : Prop :=
  0 < b.2.1 ∧ 0 < b.2.2.length ∧ b.2.2.length ≤ 3 ∧ (b.2.2.map v).Nodup ∧
    ∀ x ∈ b.2.2, v x < n

private def Outside (x : ℕ) (b : Bar) : Prop :=
  ∀ y ∈ b.2.2, ∀ z ∈ b.2.2, ¬ (y ≤ x ∧ x ≤ z)

private def Clears (b c : Bar) : Prop := c.2.1 ≤ b.2.1 → ∀ x ∈ b.2.2, Outside x c

private def Apart (b c : Bar) : Prop := b.1 = c.1 → Clears b c ∧ Clears c b

private def Valid (v : ℕ → ℕ) (n : ℕ) (B : List Bar) : Prop :=
  (∀ b ∈ B, Good v n b) ∧ B.Pairwise Apart

private theorem Apart.symm {b c : Bar} (h : Apart b c) : Apart c b := fun e => (h e.symm).symm

private theorem separated {b c : Bar} (h : ∀ x ∈ b.2.2, ∀ y ∈ c.2.2, x < y) : Apart b c := by
  intro _
  exact ⟨fun _ x hx y hy _ _ hc => (h x hx y hy).not_ge hc.1,
    fun _ y hy _ _ x hx hc => (h x hx y hy).not_ge hc.2⟩

private theorem Valid.join {v : ℕ → ℕ} {n} {B C : List Bar} (hb : Valid v n B)
    (hc : Valid v n C) (h : ∀ b ∈ B, ∀ c ∈ C, Apart b c) : Valid v n (B ++ C) := by
  exact ⟨by simpa only [List.forall_mem_append] using And.intro hb.1 hc.1,
    List.pairwise_append.2 ⟨hb.2, hc.2, h⟩⟩

private theorem validRange {v : ℕ → ℕ} {n k} {f : ℕ → List Bar}
    (h : ∀ i < k, Valid v n (f i))
    (d : ∀ i j, i < j → j < k → ∀ b ∈ f i, ∀ c ∈ f j, Apart b c) :
    Valid v n ((List.range k).flatMap f) := by
  refine ⟨fun b hb => ?_, List.pairwise_flatMap.2 ⟨fun i hi => (h i (List.mem_range.1 hi)).2,
    List.pairwise_iff_getElem.2 ?_⟩⟩
  · obtain ⟨i, hi, hb⟩ := List.mem_flatMap.1 hb
    exact (h i (List.mem_range.1 hi)).1 _ hb
  · intro i j hi hj hij
    simpa only [List.getElem_range] using d i j hij (by simpa using hj)

private def coord (x : ℕ) := x / 4

private def literals (b : Bar) : CNFClause := b.2.2.map fun x => (coord x, b.1)

private def draw (n : ℕ) (B : List Bar) : Drawing :=
  (n, B.map literals, (List.range n).map fun x => (4 * x, 4 * x + 2), B.map fun b => b.2.1,
    B.map fun b => b.2.2)

private theorem getMap {α β : Type} {B : List α} {j : ℕ} (h : j < B.length)
    (f : α → β) (d : β) : (B.map f).getD j d = f B[j] := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]

private theorem draw_ok {n B} (h : Valid coord n B)
    (hw : ∀ b ∈ B, ∀ x ∈ b.2.2, x % 4 ≤ 2) : WellFormed (draw n B) := by
  have good {i} (hi : i < B.length) := h.1 _ (List.getElem_mem hi)
  have getC (i) (hi : i < B.length) : clause (draw n B) i = literals B[i] := getMap hi _ _
  have len (i) (hi : i < B.length) : (clause (draw n B) i).length = B[i].2.2.length := by
    rw [getC i hi, literals, List.length_map]
  have getS (i) (hi : i < B.length) : side (draw n B) i = B[i].1 := by
    rw [side, getC i hi, literals, List.headD_eq_getD, getMap (good hi).2.1]
  have getH (i) (hi : i < B.length) : height (draw n B) i = B[i].2.1 := getMap hi _ _
  have getX (i) (hi : i < B.length) (j) (hj : j < B[i].2.2.length) :
      leg (draw n B) i j = B[i].2.2[j] := by
    unfold leg
    change ((B.map fun b => b.2.2).getD i []).getD j 0 = _
    rw [getMap hi, List.getD_eq_getElem _ _ hj]
  have inter (u) (hu : u < n) : varInterval (draw n B) u = (4 * u, 4 * u + 2) := by
    unfold varInterval
    simp only [draw, getMap (show u < (List.range n).length by simpa using hu), List.getElem_range]
  have apart (i k) (hi : i < B.length) (hk : k < B.length) (hne : i ≠ k) : Apart B[i] B[k] := by
    rcases lt_or_gt_of_ne hne with e | e
    · exact List.pairwise_iff_getElem.1 h.2 i k hi hk e
    · exact (List.pairwise_iff_getElem.1 h.2 k i hk hi e).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    obtain ⟨_, _, hl, hd, hu⟩ := h.1 b hb
    simp only [literals, List.length_map, List.map_map, Function.comp_def, List.forall_mem_map]
    exact ⟨hl, hd, hu⟩
  · intro c hc
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hc
    cases e : b.1 <;> simp [literals, e]
  · simp [draw]
  · simp [draw]
  · simp [draw, literals, Function.comp_def]
  · intro u hu; rw [inter u hu]; simp
  · intro u hu v hv hne
    rw [inter u hu, inter v hv]
    dsimp; omega
  · exact fun z hz => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz
      exact (h.1 b hb).1
  · intro i hi j hj
    have hi' : i < B.length := by simpa [draw] using hi
    rw [len i hi'] at hj
    rw [getX i hi' j hj, getC i hi', literals, getMap hj]
    have hx := List.getElem_mem hj
    rw [inter _ ((good hi').2.2.2.2 _ hx)]
    have := hw _ (List.getElem_mem hi') _ hx
    dsimp [coord]; omega
  · intro i hi k hk hs j hj l hl hne
    have hi' : i < B.length := by simpa [draw] using hi
    have hk' : k < B.length := by simpa [draw] using hk
    rw [len i hi'] at hj
    rw [len k hk'] at hl
    rw [getS i hi', getS k hk'] at hs
    rw [getX i hi' j hj, getX k hk' l hl]
    intro he
    by_cases e : i = k
    · subst k
      have hd := (good hi').2.2.2.1
      have je : j = l := hd.getElem_inj_iff (hi := by simpa using hj)
        (hj := by simpa using hl) |>.mp (by simp only [List.getElem_map, he])
      exact hne (by rw [je])
    · obtain ⟨h₁, h₂⟩ := apart i k hi' hk' e hs
      have hm := List.getElem_mem hj
      have hn := List.getElem_mem hl
      rcases le_total B[i].2.1 B[k].2.1 with ht | ht
      · exact h₂ ht _ hn _ hm _ hm (by simp [he])
      · exact h₁ ht _ hm _ hn _ hn (by simp [he])
  · intro i hi k hk e hs ht j hj l hl m hm
    have hi' : i < B.length := by simpa [draw] using hi
    have hk' : k < B.length := by simpa [draw] using hk
    rw [len i hi'] at hj
    rw [len k hk'] at hl hm
    rw [getS i hi', getS k hk'] at hs
    rw [getH i hi', getH k hk'] at ht
    rw [getX i hi' j hj, getX k hk' l hl, getX k hk' m hm]
    exact (apart i k hi' hk' e hs).1 ht _ (List.getElem_mem hj) _ (List.getElem_mem hl)
      _ (List.getElem_mem hm)

/-! ### Expanding a bit into alternating slots

Within each group of sixteen slots, two unit-height bars on each successive pair
force opposite values. All other incidences use the centers of the intervals, so a
leg ending there cannot cross a unit-height bar.
-/

private abbrev Bits := ℕ → Bool

private def Sat (a : Bits) (B : List Bar) := ∀ b ∈ B, ∃ x ∈ b.2.2, a x = b.1

private theorem sat_append {a : Bits} {B C : List Bar} :
    Sat a (B ++ C) ↔ Sat a B ∧ Sat a C := List.forall_mem_append

private theorem sat_range {a : Bits} {k : ℕ} {f : ℕ → List Bar} :
    Sat a ((List.range k).flatMap f) ↔ ∀ j < k, Sat a (f j) := by
  constructor
  · intro h j hj b hb
    exact h b (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, hb⟩)
  · intro h b hb
    obtain ⟨j, hj, hb⟩ := List.mem_flatMap.1 hb
    exact h j (List.mem_range.1 hj) b hb

private def alt (a : Bits) (x : ℕ) := if x % 2 = 0 then a (x / 16) else !a (x / 16)

private theorem alt_add (a : Bits) (b x : ℕ) : alt a (16 * b + x) = alt (fun i => a (b + i)) x := by
  unfold alt
  rw [Nat.mul_add_div (by decide : 16 > 0), show (16 * b + x) % 2 = x % 2 by omega]

private theorem alt_step (a : Bits) (i j : ℕ) (hj : j < 15) :
    alt a (16 * i + j + 1) = !alt a (16 * i + j) := by
  unfold alt
  rw [show (16 * i + j + 1) / 16 = (16 * i + j) / 16 by omega]
  split <;> split <;> first | rfl | exact (Bool.not_not _).symm | omega

private def high (b : Bar) : Bar := (b.1, b.2.1 + 1, b.2.2.map fun x => 4 * x + 1)

private def tie (x : ℕ) : List Bar :=
  [(true, 1, [4 * x + 2, 4 * x + 4]), (false, 1, [4 * x + 2, 4 * x + 4])]

private def ties (n : ℕ) : List Bar :=
  (List.range n).flatMap fun i => (List.range 15).flatMap fun j => tie (16 * i + j)

private def expand (n : ℕ) (B : List Bar) : Drawing := draw (16 * n) (B.map high ++ ties n)

private theorem high_good {n : ℕ} {b : Bar} (h : Good id (16 * n) b) :
    Good coord (16 * n) (high b) := by
  have f (x : ℕ) : coord (4 * x + 1) = x := by unfold coord; omega
  simpa [Good, high, Function.comp_def, f] using h.2

private theorem high_apart {b c : Bar} (h : Apart b c) : Apart (high b) (high c) := by
  simpa [Apart, Clears, Outside, high, List.forall_mem_map] using h

private theorem tie_ok {n i} (hi : i + 1 < n) : Valid coord n (tie i) := by
  have f : coord (4 * i + 2) = i := by unfold coord; omega
  have g : coord (4 * i + 4) = i + 1 := by unfold coord; omega
  simp [Valid, tie, Good, Apart, f, g, hi, show i < n by omega]

private theorem tie_legs {i} {b : Bar} (hb : b ∈ tie i) :
    b.2.1 = 1 ∧ b.2.2 = [4 * i + 2, 4 * i + 4] := by
  simp only [tie, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem tie_apart {i j} (h : i < j) {b c : Bar} (hb : b ∈ tie i) (hc : c ∈ tie j) :
    Apart b c := by
  apply separated
  rw [(tie_legs hb).2, (tie_legs hc).2]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro x hx y hy; omega

private theorem ties_ok (n : ℕ) : Valid coord (16 * n) (ties n) := by
  apply validRange
  · intro i hi
    apply validRange
    · intro j hj; exact tie_ok (by omega)
    · intro j k hjk _ b hb c hc
      exact tie_apart (by omega) hb hc
  · intro i k hik _ b hb c hc
    obtain ⟨j, hj, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨l, _, hc⟩ := List.mem_flatMap.1 hc
    have := List.mem_range.1 hj
    exact tie_apart (by omega) hb hc

private theorem mem_ties {n} {b : Bar} (h : b ∈ ties n) : ∃ x, b ∈ tie x := by
  obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h
  obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h
  exact ⟨_, h⟩

private theorem expanded_valid {n B} (h : Valid id (16 * n) B) :
    Valid coord (16 * n) (B.map high ++ ties n) := by
  have hB : Valid coord (16 * n) (B.map high) :=
    ⟨List.forall_mem_map.2 fun b hb => high_good (h.1 b hb),
      List.pairwise_map.2 (h.2.imp fun e => high_apart e)⟩
  apply hB.join (ties_ok n)
  intro b hb c hc _
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hb
  obtain ⟨i, hi⟩ := mem_ties hc
  obtain ⟨hh, he⟩ := tie_legs hi
  constructor
  · intro _ x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
    rw [Outside, he]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro y hy z hz; omega
  · intro ht
    have := (h.1 d hd).1
    change d.2.1 + 1 ≤ c.2.1 at ht
    omega

private theorem expand_ok {n B} (h : Valid id (16 * n) B) : WellFormed (expand n B) := by
  apply draw_ok (expanded_valid h)
  intro b hb x hx
  rcases List.mem_append.1 hb with hb | hb
  · obtain ⟨d, _, rfl⟩ := List.mem_map.1 hb
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
    omega
  · obtain ⟨i, hi⟩ := mem_ties hb
    rw [(tie_legs hi).2] at hx
    simp at hx; omega

private theorem bounded_sat {n : ℕ} {F : CNF} (h : ∀ c ∈ F, ∀ l ∈ c, l.1 < n) :
    PlanarThreeSat.PlanarThreeSatFeasible (n, F) ↔ ∃ a, CNF.Satisfies a F := by
  constructor
  · rintro ⟨a, _, e⟩; exact ⟨_, e⟩
  · rintro ⟨a, ha⟩
    refine ⟨(List.range n).map a, by simp, fun c hc => ?_⟩
    obtain ⟨l, hl, he⟩ := ha c hc
    refine ⟨l, hl, ?_⟩
    have hu : l.1 < (List.range n).length := by simpa using h c hc l hl
    simp only [CNFLiteral.Satisfies, getMap hu, List.getElem_range]
    exact he

private theorem sat_tie (a : Bits) (x : ℕ) :
    Sat (fun z => a (coord z)) (tie x) ↔ a (x + 1) = !a x := by
  have f : coord (4 * x + 2) = x := by unfold coord; omega
  have g : coord (4 * x + 4) = x + 1 := by unfold coord; omega
  cases e : a x <;> cases d : a (x + 1) <;> simp [Sat, tie, f, g, e, d]

private theorem existsMap {α β : Type} {L : List α} {f : α → β} {p : β → Prop} :
    (∃ y ∈ L.map f, p y) ↔ ∃ x ∈ L, p (f x) := by
  constructor
  · rintro ⟨y, hy, py⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, py⟩
  · rintro ⟨x, hx, px⟩; exact ⟨_, List.mem_map_of_mem hx, px⟩

private theorem expand_iff {n B} (h : Valid id (16 * n) B) :
    PlanarMonotoneRectilinearThreeSatFeasible (expand n B) ↔ ∃ a, Sat (alt a) B := by
  have cw := expand_ok h
  rw [PlanarMonotoneRectilinearThreeSatFeasible,
    bounded_sat (fun c hc => (cw.1 c hc).2.2)]
  have sat (a : Bits) : CNF.Satisfies a (expand n B).2.1 ↔ Sat a B ∧
      ∀ i < n, ∀ j < 15, a (16 * i + j + 1) = !a (16 * i + j) := by
    have f (x : ℕ) : coord (4 * x + 1) = x := by unfold coord; omega
    have e : CNF.Satisfies a (expand n B).2.1 ↔
        Sat (fun z => a (coord z)) (B.map high ++ ties n) := by
      simp only [expand, draw, literals, Sat, CNF.Satisfies, CNFClause.Satisfies,
        CNFLiteral.Satisfies, List.forall_mem_map, existsMap]
    rw [e, sat_append]
    apply and_congr
    · simp only [Sat, high, f, List.forall_mem_map, existsMap]
    · simp only [ties, sat_range, sat_tie]
  simp only [sat]
  constructor
  · rintro ⟨a, ha, ht⟩
    let v := fun i => a (16 * i)
    have e (i) (hi : i < n) (j : ℕ) (hj : j < 16) : alt v (16 * i + j) = a (16 * i + j) := by
      induction j with
      | zero => rw [alt_add]; rfl
      | succ j ih =>
        rw [← Nat.add_assoc, alt_step v i j (by omega), ht i hi j (by omega), ih (by omega)]
    refine ⟨v, fun b hb => ?_⟩
    obtain ⟨x, hx, he⟩ := ha b hb
    have hu : x < 16 * n := (h.1 b hb).2.2.2.2 x hx
    have eq := e (x / 16) (by omega) (x % 16) (by omega)
    rw [Nat.div_add_mod] at eq
    exact ⟨x, hx, eq.trans he⟩
  · rintro ⟨a, ha⟩
    exact ⟨alt a, ha, fun i _ j hj => alt_step a i j hj⟩

/-! ### A fixed crossover

The logical order is W f e d c b a N i h g O S E. A four-bar group says exactly
one of `¬corner`, `edge₁`, `edge₂` holds. Three such groups on the vertices of a
triangle therefore require an even number of true corners. We use the triangles
WNO, WOS, NOE, with edge bits abc, def, ghi, respectively. Thus S = N and E = W.
The last bar of a cell tests whether its right neighbor can set W. Positions
112 and 113 above, and 196 and 197 below, are reserved for inter-row links.
-/

private def cross : List Bar :=
  [(true, 97, [3, 98, 66]), (true, 99, [2, 99]), (true, 63, [4, 65]), (true, 32, [97, 67]),
   (false, 31, [114, 97, 85]), (false, 17, [113, 98]), (false, 33, [115, 84]),
   (false, 12, [96, 86]),
   (false, 115, [178, 81, 65]), (false, 97, [177, 82]), (false, 117, [179, 64]),
   (false, 16, [80, 66]),
   (true, 45, [7, 50, 18]), (true, 47, [6, 51]), (true, 11, [8, 17]), (true, 32, [49, 19]),
   (false, 147, [182, 49, 37]), (false, 133, [181, 50]), (false, 149, [183, 36]),
   (false, 12, [48, 38]),
   (false, 179, [194, 33, 17]), (false, 161, [193, 34]), (false, 181, [195, 16]),
   (false, 16, [32, 18]),
   (false, 45, [118, 161, 129]), (false, 47, [117, 162]), (false, 11, [119, 128]),
   (false, 32, [160, 130]),
   (true, 29, [177, 162, 150]), (true, 15, [176, 163]), (true, 31, [178, 149]),
   (true, 12, [161, 151]),
   (true, 81, [209, 146, 130]), (true, 63, [208, 147]), (true, 83, [210, 129]),
   (true, 16, [145, 131])]

private def gate (p q : Bool) : List Bar :=
  if p then (if q then [] else [(false, 59, [199, 209, 256])])
  else if q then [(false, 60, [198, 209, 256])] else [(false, 49, [209, 256])]

private def tile (p q : Bool) := cross ++ gate p q

private def PortFree (b : Bar) :=
  (b.1 = true → Outside 112 b ∧ Outside 113 b ∧ ∀ x ∈ b.2.2, 1 < x ∧ x < 256) ∧
  (b.1 = false → Outside 196 b ∧ Outside 197 b ∧ ∀ x ∈ b.2.2, 3 < x)

private def Local (B : List Bar) :=
  Valid id 257 B ∧ ∀ b ∈ B, b.2.1 < 300 ∧ (∀ x ∈ b.2.2, 0 < x) ∧ PortFree b

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 1600000 in
-- The kernel checks every pair of bars in each of the four fixed layouts.
private theorem local_tile (p q : Bool) : Local (tile p q) := by
  cases p <;> cases q <;>
    unfold Local Valid Good Apart Clears PortFree Outside <;> decide +kernel

private def corner (x y z : Bool) :=
  (x = false ∨ y = true ∨ z = true) ∧ (x = true ∨ y = false) ∧
    (x = true ∨ z = false) ∧ (y = false ∨ z = false)

private def triangle (x y z u v w : Bool) :=
  corner x u w ∧ corner y u v ∧ corner z v w

set_option synthInstance.maxSize 2000 in
private theorem parity (x y z u v w : Bool) (h : triangle x y z u v w) : z = (x ^^ y) := by
  unfold triangle corner at h
  revert h w v u z y x
  decide +kernel

private def network (a : Bits) :=
  triangle (a 0) (a 7) (a 11) (a 6) (a 5) (a 4) ∧
  triangle (a 0) (a 11) (a 12) (a 3) (a 2) (a 1) ∧
  triangle (a 7) (a 11) (a 13) (a 10) (a 9) (a 8)

set_option maxHeartbeats 800000 in
-- Normalize all 36 clauses to the nine corner conditions at once.
private theorem sat_cross (a : Bits) : Sat (alt a) cross ↔ network a := by
  simp only [Sat, cross, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil,
    false_and, exists_false, or_false, false_implies, implies_true, and_true]
  simp [alt, network, triangle, corner, and_assoc]

private theorem outputs {a : Bits} (h : network a) : a 12 = a 7 ∧ a 13 = a 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [parity _ _ _ _ _ _ h₂, parity _ _ _ _ _ _ h₃, parity _ _ _ _ _ _ h₁]
  cases a 0 <;> cases a 7 <;> decide

private def fill (w n : Bool) (j : ℕ) : Bool :=
  let o := w ^^ n
  [w, n && w, o && n, w && o, o && w, n && o, w && n, n, w && n, o && w, n && o,
    o, n, w].getD j false

private theorem filled (w n : Bool) : network (fill w n) := by
  cases w <;> cases n <;> unfold network triangle corner <;> simp [fill]

private def Hit (p q x : Bool) := (p = true ∧ x = true) ∨ (q = true ∧ x = false)

private theorem sat_tile (a : Bits) (p q : Bool) : Sat (alt a) (tile p q) ↔
    network a ∧ (a 16 = true → a 0 = true ∨ Hit p q (a 7)) := by
  rw [tile, sat_append, sat_cross]
  apply and_congr_right
  intro h
  obtain ⟨hs, he⟩ := outputs h
  cases p <;> cases q <;> simp [gate, Sat, alt, hs, he, Hit] <;> grind

/-! ### Laying out a row

A block of 256 slots has sixteen logical bits. The last clause of a tile uses the
first slot of the following block. Unit clauses pin the left input to false and
the right output to true. Every row reserves space for a return pass.
-/

private def start (w r : ℕ) := (2 * w + 2) * r

private theorem start_next (w r : ℕ) : start w (r + 1) = start w r + (2 * w + 2) := Nat.mul_succ _ _

private theorem start_lt {r s : ℕ} (w : ℕ) (h : r < s) :
    start w r + (2 * w + 2) ≤ start w s := by
  rw [← start_next]; exact Nat.mul_le_mul_left _ h

private def shift (i : ℕ) (b : Bar) : Bar :=
  (b.1, b.2.1, b.2.2.map fun x => 256 * i + x)

private def pin (s : Bool) (x : ℕ) : Bar := (s, 1, [x])

private abbrev Matrix := ℕ → ℕ → Bool

private def cells (w r : ℕ) (p q : Matrix) : List Bar :=
  (List.range w).flatMap fun j => (tile (p r j) (q r j)).map (shift (start w r + j))

private def line (w r : ℕ) (p q : Matrix) : List Bar :=
  [pin false (256 * start w r)] ++ cells w r p q ++ [pin true (256 * (start w r + w) + 2)]

private def Port (s : Bool) (x : ℕ) :=
  if s then x % 256 = 112 ∨ x % 256 = 113 ∨ x % 256 = 0 ∨ x % 256 = 1
  else x % 256 = 196 ∨ x % 256 = 197 ∨ x % 256 = 2 ∨ x % 256 = 3

private def Low (b : Bar) := b.2.1 < 300 ∧ ∀ x, Port b.1 x → Outside x b

private theorem shift_good {i n : ℕ} {b : Bar} (hb : Good id 257 b) (hi : 256 * (i + 1) < n) :
    Good id n (shift i b) := by
  obtain ⟨hh, hl, hu, hd, he⟩ := hb
  have hd' : b.2.2.Nodup := by simpa using hd
  simp only [Good, shift, List.length_map, List.map_id, List.forall_mem_map, id_eq]
  refine ⟨hh, hl, hu, hd'.map (fun _ _ e => Nat.add_left_cancel e), fun x hx => ?_⟩
  have h : x < 257 := he x hx
  omega

private theorem shift_apart {i : ℕ} {b c : Bar} (h : Apart b c) :
    Apart (shift i b) (shift i c) := by
  simpa only [Apart, Clears, Outside, shift, List.forall_mem_map, Nat.add_le_add_iff_left] using h

private theorem shift_bounds {i : ℕ} {p q : Bool} {b : Bar}
    (hb : b ∈ (tile p q).map (shift i)) :
    Low b ∧ ∀ x ∈ b.2.2, 256 * i < x ∧ x ≤ 256 * (i + 1) := by
  obtain ⟨b, hmem, rfl⟩ := List.mem_map.1 hb
  obtain ⟨hh, hp, hf⟩ := (local_tile p q).2 b hmem
  have hu : ∀ x ∈ b.2.2, x < 257 := ((local_tile p q).1.1 b hmem).2.2.2.2
  simp only [Low, Outside, shift, List.forall_mem_map]
  refine ⟨⟨hh, ?_⟩, fun x hx => by have := hp x hx; have := hu x hx; omega⟩
  intro x h y hy z hz
  have hy' := hp y hy
  have hz' := hu z hz
  cases e : b.1 with
  | false =>
    obtain ⟨ha, hb, hc⟩ := hf.2 e
    have := hc y hy
    have := ha y hy z hz
    have := hb y hy z hz
    simp only [Port, e, Bool.false_eq_true, ↓reduceIte] at h
    omega
  | true =>
    obtain ⟨ha, hb, hc⟩ := hf.1 e
    have := hc y hy
    have := hc z hz
    have := ha y hy z hz
    have := hb y hy z hz
    simp only [Port, e, ↓reduceIte] at h
    omega

private theorem cell_bounds {w r : ℕ} {p q : Matrix} {b : Bar} (hb : b ∈ cells w r p q) :
    Low b ∧ ∀ x ∈ b.2.2, 256 * start w r < x ∧ x ≤ 256 * (start w r + w) := by
  obtain ⟨j, hj, hb⟩ := List.mem_flatMap.1 hb
  have := List.mem_range.1 hj
  obtain ⟨hl, hu⟩ := shift_bounds hb
  exact ⟨hl, fun x hx => by have := hu x hx; omega⟩

private theorem line_bounds {w r : ℕ} {p q : Matrix} {b : Bar} (hb : b ∈ line w r p q) :
    Low b ∧ ∀ x ∈ b.2.2, 256 * start w r ≤ x ∧ x ≤ 256 * (start w r + w) + 2 := by
  simp only [line, List.mem_append, List.mem_singleton] at hb
  rcases hb with (rfl | h) | rfl
  · refine ⟨⟨by simp [pin], fun x hx => ?_⟩, ?_⟩
    · simp [pin, Port] at hx; simp [Outside, pin]; omega
    · simp [pin]; omega
  · exact ⟨(cell_bounds h).1, fun x hx => by have := (cell_bounds h).2 x hx; omega⟩
  · refine ⟨⟨by simp [pin], fun x hx => ?_⟩, ?_⟩
    · simp [pin, Port] at hx; simp [Outside, pin]; omega
    · simp [pin]; omega

private theorem valid_pin {s : Bool} {x n : ℕ} (hx : x < n) : Valid id n [pin s x] := by
  simp [Valid, Good, pin, hx]

private theorem valid_line {w r n : ℕ} {p q : Matrix} (hn : 256 * (start w r + w) + 2 < n) :
    Valid id n (line w r p q) := by
  have hc : Valid id n (cells w r p q) := by
    apply validRange
    · intro j hj
      have ht := (local_tile (p r j) (q r j)).1
      exact ⟨List.forall_mem_map.2 fun b hb => shift_good (ht.1 b hb) (by omega),
        List.pairwise_map.2 (ht.2.imp fun h => shift_apart h)⟩
    · intro j k hj _ b hb c hc
      apply separated
      intro x hx y hy
      have := (shift_bounds hb).2 x hx
      have := (shift_bounds hc).2 y hy
      omega
  unfold line
  refine Valid.join ?_ (valid_pin hn) ?_
  · refine Valid.join (valid_pin (by omega)) hc ?_
    intro b hb c hc
    obtain rfl := List.mem_singleton.1 hb
    apply separated
    intro x hx y hy
    obtain rfl := List.mem_singleton.1 hx
    exact ((cell_bounds hc).2 y hy).1
  · intro b hb c hc
    obtain rfl := List.mem_singleton.1 hc
    apply separated
    intro x hx y hy
    obtain rfl := List.mem_singleton.1 hy
    rcases List.mem_append.1 hb with hb | hb
    · obtain rfl := List.mem_singleton.1 hb
      obtain rfl := List.mem_singleton.1 hx
      omega
    · have := (cell_bounds hb).2 x hx; omega

/-! ### Inter-row links

A pair of arches connects two adjacent slots at each end in reverse order. Arch
heights increase strictly with span. On the lower side the right endpoints lie in
the return pass; on the upper side the left endpoints do. Thus on each side the
arches of one row are nested, and those belonging to different rows are disjoint.
-/

private def arch (s : Bool) (x y : ℕ) : Bar := (s, 300 + (y - x), [x, y])

private def wire (s : Bool) (x y : ℕ) := [arch s x (y + 1), arch s (x + 1) y]

private def back (w r j : ℕ) := start w r + (2 * w + 1 - j)

private def lower (w r j : ℕ) :=
  wire false (256 * (start w r + j) + 196) (256 * back w r j + 2)

private def upper (w r j : ℕ) :=
  wire true (256 * back w r j) (256 * (start w (r + 1) + j) + 112)

private def links (w r : ℕ) :=
  (List.range w).flatMap fun j => lower w r j ++ upper w r j

private def board (w h : ℕ) (p q : Matrix) : List Bar :=
  (List.range h).flatMap (fun r => line w r p q) ++ (List.range h).flatMap (links w)

private def size (w h : ℕ) := 16 * start w (h + 1)

private theorem nested {s : Bool} {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Apart (arch s a d) (arch s b c) := by
  intro _
  constructor
  · simp only [Clears, Outside, arch, List.mem_cons, List.not_mem_nil, or_false]
    intro _ x hx y hy z hz; omega
  · intro h
    change 300 + (d - a) ≤ 300 + (c - b) at h
    omega

private theorem valid_wire {s : Bool} {x y n : ℕ} (h : x + 1 < y) (hn : y + 1 < n) :
    Valid id n (wire s x y) := by
  refine ⟨?_, List.pairwise_cons.2 ⟨?_, by simp⟩⟩
  · simp [wire, arch, Good]; omega
  · intro b hb
    obtain rfl := List.mem_singleton.1 hb
    exact nested (by omega) h (by omega)

private theorem wire_mem {s : Bool} {x y : ℕ} {b : Bar} (h : b ∈ wire s x y) :
    ∃ u v, (u = x ∨ u = x + 1) ∧ (v = y ∨ v = y + 1) ∧ b = arch s u v := by
  simp only [wire, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_, _, .inl rfl, .inr rfl, rfl⟩
  · exact ⟨_, _, .inr rfl, .inl rfl, rfl⟩

private theorem wire_nested {s : Bool} {x y z t : ℕ} {b c : Bar} (hb : b ∈ wire s x y)
    (hc : c ∈ wire s z t) (h₁ : x + 1 < z) (h₂ : z + 1 < t) (h₃ : t + 1 < y) : Apart b c := by
  obtain ⟨u, v, hu, hv, rfl⟩ := wire_mem hb
  obtain ⟨u', v', hu', hv', rfl⟩ := wire_mem hc
  exact nested (by omega) (by omega) (by omega)

private theorem wire_opposite {x y z t : ℕ} {b c : Bar} (hb : b ∈ wire false x y)
    (hc : c ∈ wire true z t) : Apart b c := by
  obtain ⟨u, v, _, _, rfl⟩ := wire_mem hb
  obtain ⟨u', v', _, _, rfl⟩ := wire_mem hc
  intro h; cases h

private theorem valid_links {w r n : ℕ} (hn : 256 * (start w (r + 1) + w) + 113 < n) :
    Valid id n (links w r) := by
  rw [start_next] at hn
  apply validRange
  · intro j hj
    unfold upper lower back
    rw [start_next]
    exact (valid_wire (by omega) (by omega)).join (valid_wire (by omega) (by omega))
      fun _ hb _ hc => wire_opposite hb hc
  · intro j k hj hk b hb c hc
    simp only [List.mem_append, lower, upper, back, start_next] at hb hc
    rcases hb with hb | hb <;> rcases hc with hc | hc
    · exact wire_nested hb hc (by omega) (by omega) (by omega)
    · exact wire_opposite hb hc
    · exact (wire_opposite hc hb).symm
    · exact (wire_nested hc hb (by omega) (by omega) (by omega)).symm

private theorem links_apart {w r s : ℕ} (hrs : r < s) {b c : Bar}
    (hb : b ∈ links w r) (hc : c ∈ links w s) : Apart b c := by
  obtain ⟨j, hj, hb⟩ := List.mem_flatMap.1 hb
  obtain ⟨k, hk, hc⟩ := List.mem_flatMap.1 hc
  have := start_lt w hrs
  simp only [List.mem_range] at hj hk
  simp only [List.mem_append, lower, upper, back, start_next] at hb hc
  rcases hb with hb | hb <;> rcases hc with hc | hc
  · obtain ⟨u, v, hu, hv, rfl⟩ := wire_mem hb
    obtain ⟨a, d, ha, hd, rfl⟩ := wire_mem hc
    apply separated
    simp only [arch, List.mem_cons, List.not_mem_nil, or_false]
    intro x hx y hy; omega
  · exact wire_opposite hb hc
  · exact (wire_opposite hc hb).symm
  · obtain ⟨u, v, hu, hv, rfl⟩ := wire_mem hb
    obtain ⟨a, d, ha, hd, rfl⟩ := wire_mem hc
    apply separated
    simp only [arch, List.mem_cons, List.not_mem_nil, or_false]
    intro x hx y hy; omega

private theorem low_arch {b : Bar} {s : Bool} {x y : ℕ} (hb : Low b) (hx : Port s x)
    (hy : Port s y) : Apart b (arch s x y) := by
  intro he
  change b.1 = s at he
  subst s
  refine ⟨fun h => ?_, fun _ z hz => ?_⟩
  · change 300 + (y - x) ≤ b.2.1 at h
    have := hb.1; omega
  · rcases List.mem_cons.1 hz with rfl | hz
    · exact hb.2 _ hx
    · obtain rfl := List.mem_singleton.1 hz
      exact hb.2 _ hy

private theorem low_links {b c : Bar} {w r} (hb : Low b) (hc : c ∈ links w r) : Apart b c := by
  obtain ⟨j, _, hc⟩ := List.mem_flatMap.1 hc
  rcases List.mem_append.1 hc with hc | hc <;>
    obtain ⟨x, y, hx, hy, rfl⟩ := wire_mem hc <;>
    apply low_arch hb <;> simp only [Port, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem valid_board (w h : ℕ) (p q : Matrix) :
    Valid id (16 * size w h) (board w h p q) := by
  have big (r : ℕ) (hr : r < h) : 256 * (start w (r + 1) + w) + 113 < 16 * size w h := by
    have := start_lt w (show r + 1 < h + 1 by omega)
    unfold size; omega
  refine Valid.join (validRange ?_ ?_) (validRange (fun r hr => valid_links (big r hr)) ?_) ?_
  · intro r hr
    have := big r hr
    rw [start_next] at this
    exact valid_line (by omega)
  · intro r s hrs _ b hb c hc
    apply separated
    intro x hx y hy
    have := (line_bounds hb).2 x hx
    have := (line_bounds hc).2 y hy
    have := start_lt w hrs
    omega
  · exact fun _ _ hrs _ _ hb _ hc => links_apart hrs hb hc
  · intro b hb c hc
    obtain ⟨r, _, hb⟩ := List.mem_flatMap.1 hb
    obtain ⟨s, _, hc⟩ := List.mem_flatMap.1 hc
    exact low_links (line_bounds hb).1 hc

/-! ### Truth assignments on the board -/

private def block (a : Bits) (i j : ℕ) := a (16 * i + j)

private theorem slot (a : Bits) (i j : ℕ) :
    alt a (256 * i + j) = alt (block a i) j := by
  rw [show 256 * i = 16 * (16 * i) by omega]
  exact alt_add a (16 * i) j

private theorem shifted_sat (a : Bits) (i : ℕ) (B : List Bar) :
    Sat (alt a) (B.map (shift i)) ↔ Sat (alt (block a i)) B := by
  simp only [Sat, List.forall_mem_map, shift, existsMap, slot]

private theorem sat_line (a : Bits) (w r : ℕ) (p q : Matrix) :
    Sat (alt a) (line w r p q) ↔
      (block a (start w r) 0 = false ∧ ∀ j < w,
        network (block a (start w r + j)) ∧ (block a (start w r + (j + 1)) 0 = true →
          block a (start w r + j) 0 = true ∨ Hit (p r j) (q r j) (block a (start w r + j) 7))) ∧
      block a (start w r + w) 0 = true := by
  have e (i) : block a i 16 = block a (i + 1) 0 := by unfold block; congr 1
  have f (i) : alt a (256 * i) = block a i 0 := slot a i 0
  simp only [line, cells, sat_append, sat_range, shifted_sat, sat_tile, e, Nat.add_assoc]
  have g (i) : alt a (256 * i + 2) = block a i 0 := slot a i 2
  simp [Sat, pin, f, g]

private theorem sat_lower (a : Bits) (w r j : ℕ) :
    Sat (alt a) (lower w r j) ↔ block a (start w r + j) 12 = block a (back w r j) 0 := by
  simp only [Sat, lower, wire, arch, List.forall_mem_cons, List.exists_mem_cons_iff,
    List.not_mem_nil, false_and, exists_false, or_false, false_implies, implies_true, and_true,
    Nat.add_assoc, slot]
  simp [alt]; grind

private theorem sat_upper (a : Bits) (w r j : ℕ) :
    Sat (alt a) (upper w r j) ↔ block a (back w r j) 0 = block a (start w (r + 1) + j) 7 := by
  have f (i) : alt a (256 * i) = block a i 0 := slot a i 0
  simp only [Sat, upper, wire, arch, List.forall_mem_cons, List.exists_mem_cons_iff,
    List.not_mem_nil, false_and, exists_false, or_false, false_implies, implies_true, and_true,
    Nat.add_assoc, slot, f]
  simp [alt]; grind

private def Reached (p q : Matrix) (v : Bits) (r k : ℕ) :=
  ∃ j < k, Hit (p r j) (q r j) (v j)

private theorem board_sound {w h} {p q : Matrix} {a : Bits} (hs : Sat (alt a) (board w h p q)) :
    ∃ v, ∀ r < h, Reached p q v r w := by
  simp only [board, sat_append, sat_range, links, sat_lower, sat_upper] at hs
  obtain ⟨rows, wires⟩ := hs
  have row (r) (hr : r < h) := (sat_line a w r p q).1 (rows r hr)
  let v := fun j => block a (start w 0 + j) 7
  have col (r) (hr : r ≤ h) (j) (hj : j < w) : block a (start w r + j) 7 = v j := by
    induction r with
    | zero => rfl
    | succ r ih =>
      have lt : r < h := hr
      obtain ⟨hl, hu⟩ := wires r lt j hj
      have es := (outputs ((row r lt).1.2 j hj).1).1
      rw [← hu, ← hl, es]
      exact ih lt.le
  refine ⟨v, fun r hr => ?_⟩
  obtain ⟨⟨left, steps⟩, right⟩ := row r hr
  suffices ∀ k ≤ w, block a (start w r + k) 0 = true → Reached p q v r k from
    this w le_rfl right
  intro k hk e
  induction k with
  | zero => simp [left] at e
  | succ k ih =>
    rcases (steps k hk).2 e with ht | ht
    · obtain ⟨j, hj, hit⟩ := ih (by omega) ht
      exact ⟨j, by omega, hit⟩
    · rw [col r hr.le k hk] at ht
      exact ⟨k, by omega, ht⟩

open Classical in
private noncomputable def carry (p q : Matrix) (v : Bits) (r j : ℕ) :=
  decide (Reached p q v r j)

private noncomputable def assign (w : ℕ) (p q : Matrix) (v : Bits) (x : ℕ) :=
  let i := x / 16
  let r := i / (2 * w + 2)
  let j := i % (2 * w + 2)
  if j ≤ w then fill (carry p q v r j) (v j) (x % 16) else v (2 * w + 1 - j)

private theorem read_assign (w : ℕ) (p q : Matrix) (v : Bits) (r j k : ℕ)
    (hj : j < 2 * w + 2) (hk : k < 16) :
    block (assign w p q v) (start w r + j) k =
      if j ≤ w then fill (carry p q v r j) (v j) k else v (2 * w + 1 - j) := by
  have e : (start w r + j) / (2 * w + 2) = r := by
    rw [start, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
  have d : (start w r + j) % (2 * w + 2) = j := by
    rw [start, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  unfold block assign
  simp only [Nat.mul_add_div (by decide : 16 > 0), Nat.div_eq_of_lt hk, Nat.add_zero, e, d,
    show (16 * (start w r + j) + k) % 16 = k by omega]

private theorem board_complete {w h} {p q : Matrix} {v : Bits} (hv : ∀ r < h, Reached p q v r w) :
    Sat (alt (assign w p q v)) (board w h p q) := by
  classical
  let a := assign w p q v
  have read (r j) (hj : j ≤ w) (k) (hk : k < 16) :
      block a (start w r + j) k = fill (carry p q v r j) (v j) k := by
    dsimp only [a]
    rw [read_assign _ _ _ _ _ _ _ (by omega) hk, ite_eq_left hj]
  have west (r j) (hj : j ≤ w) : block a (start w r + j) 0 = carry p q v r j :=
    read r j hj 0 (by decide)
  have north (r j) (hj : j ≤ w) : block a (start w r + j) 7 = v j := read r j hj 7 (by decide)
  have south (r j) (hj : j ≤ w) : block a (start w r + j) 12 = v j := read r j hj 12 (by decide)
  have buf (r j) (hj : j < w) : block a (back w r j) 0 = v j := by
    dsimp only [a]
    rw [back, read_assign _ _ _ _ _ _ _ (by omega) (by decide), ite_eq_right (by omega),
      show 2 * w + 1 - (2 * w + 1 - j) = j by omega]
  change Sat (alt a) _
  simp only [board, sat_append, sat_range, sat_line, links, sat_lower, sat_upper]
  constructor
  · intro r hr
    refine ⟨⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩
    · have he := west r 0 (by omega)
      simpa [carry, Reached] using he
    · have he := read r j hj.le
      have hf := filled (carry p q v r j) (v j)
      unfold network at hf ⊢
      simp (disch := decide) only [he]
      exact hf
    · rw [west r _ hj, west r _ hj.le, north r _ hj.le]
      simp only [carry, decide_eq_true_eq]
      rintro ⟨k, hk, ht⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
      · exact .inl ⟨k, h, ht⟩
      · exact .inr ht
    · rw [west r w le_rfl, carry, decide_eq_true_eq]
      exact hv r hr
  · intro r _ j hj
    rw [south r j hj.le, buf r j hj, north (r + 1) j hj.le]
    exact ⟨rfl, rfl⟩

/-! ### From formulas to boards

Use one column for each literal occurrence, but route every mention of a variable
to its first column. The width is independent of the binary variable bound.
-/

private def names (F : CNF) := F.flatten.map Prod.fst

private def firstAt (L : List ℕ) (x j : ℕ) :=
  j < L.length ∧ L.getD j 0 = x ∧ ∀ k < L.length, L.getD k 0 = x → j ≤ k

private theorem firstAt_iff {L : List ℕ} {x : ℕ} (hx : x ∈ L) (j) :
    firstAt L x j ↔ j = L.idxOf x := by
  have hi := List.idxOf_lt_length_of_mem hx
  have e : L.getD (L.idxOf x) 0 = x := by
    rw [List.getD_eq_getElem _ _ hi, List.getElem_idxOf]
  have least (k) (hk : k < L.length) (h : L.getD k 0 = x) : L.idxOf x ≤ k := by
    apply Nat.le_of_lt_succ
    apply (List.mem_take_iff_idxOf_lt hx).1
    refine List.mem_iff_getElem.2 ⟨k, by simp; omega, ?_⟩
    rw [List.getElem_take, ← List.getD_eq_getElem L 0 hk]
    exact h
  constructor
  · rintro ⟨hj, he, hl⟩
    exact Nat.le_antisymm (hl _ hi e) (least j hj he)
  · rintro rfl; exact ⟨hi, e, least⟩

private def occurs (F : CNF) (s : Bool) (r j : ℕ) :=
  ∃ l ∈ F.getD r [], l.2 = s ∧ firstAt (names F) l.1 j

open Classical in
private noncomputable def mark (F : CNF) (s : Bool) : Matrix := fun r j => decide (occurs F s r j)

private theorem hit_iff (F : CNF) (v : Bits) (r : ℕ) (hr : r < F.length) :
    Reached (mark F true) (mark F false) v r (names F).length ↔
      CNFClause.Satisfies (fun x => v ((names F).idxOf x)) F[r] := by
  classical
  have mem (l) (hl : l ∈ F[r]) : l.1 ∈ names F :=
    List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨_, List.getElem_mem hr, hl⟩, rfl⟩
  simp only [Reached, Hit, mark, decide_eq_true_eq, occurs, List.getD_eq_getElem _ _ hr]
  constructor
  · rintro ⟨j, _, (⟨⟨l, hl, e, hf⟩, hv⟩ | ⟨⟨l, hl, e, hf⟩, hv⟩)⟩ <;>
      refine ⟨l, hl, ?_⟩ <;>
      rw [((firstAt_iff (mem l hl) j).1 hf)] at hv <;> exact hv.trans e.symm
  · rintro ⟨l, hl, he⟩
    have hm := mem l hl
    refine ⟨_, List.idxOf_lt_length_of_mem hm, ?_⟩
    have hf := (firstAt_iff hm _).2 rfl
    cases e : l.2
    · exact .inr ⟨⟨l, hl, e, hf⟩, he.trans e⟩
    · exact .inl ⟨⟨l, hl, e, hf⟩, he.trans e⟩

private noncomputable def layout (F : CNF) : Drawing :=
  expand (size (names F).length F.length)
    (board (names F).length F.length (mark F true) (mark F false))

private theorem layout_ok (F : CNF) : WellFormed (layout F) := expand_ok (valid_board _ _ _ _)

private theorem layout_sat (F : CNF) :
    PlanarMonotoneRectilinearThreeSatFeasible (layout F) ↔ ∃ a, CNF.Satisfies a F := by
  rw [layout, expand_iff (valid_board _ _ _ _)]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨v, hv⟩ := board_sound ha
    refine ⟨fun x => v ((names F).idxOf x), fun c hc => ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.1 hc
    exact (hit_iff F v r hr).1 (hv r hr)
  · rintro ⟨a, ha⟩
    let v := fun j => a ((names F).getD j 0)
    refine ⟨_, board_complete (v := v) (fun r hr => (hit_iff F v r hr).2 ?_)⟩
    obtain ⟨l, hl, he⟩ := ha _ (List.getElem_mem hr)
    have hm : l.1 ∈ names F :=
      List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨_, List.getElem_mem hr, hl⟩, rfl⟩
    refine ⟨l, hl, ?_⟩
    simpa only [CNFLiteral.Satisfies, v, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hm),
      List.getElem_idxOf] using he

/-! ### Computing the reduction on bitstrings -/

section Encoding

variable {α : Type} [BitstringEncoding α]

private theorem rangeAdd {n m : α → ℕ} (hn : PolyRaw fun a => List.range (n a))
    (hm : PolyRaw fun a => List.range (m a)) : PolyRaw fun a => List.range (n a + m a) :=
  (rawIndices (hn.append hm)).congr fun _ => by simp

private theorem rangeMul {n m : α → ℕ} (hn : PolyRaw fun a => List.range (n a))
    (hm : PolyRaw fun a => List.range (m a)) : PolyRaw fun a => List.range (n a * m a) := by
  have h := PolyRaw.listFlatMap (f := fun a _ => List.range (m a)) hn (PolyRaw.fst.comp hm)
  refine (rawIndices h).congr fun a => ?_
  simp [List.length_flatMap]

private theorem rawNames {f : α → CNF} (h : PolyRaw f) : PolyRaw fun a => names (f a) :=
  PolyRaw.listMap (f := fun _ (x : ℕ × Bool) => x.1) (h.comp PolyRaw.flatten) (rawFst PolyRaw.snd)

private theorem rawMark {f : α → CNF} {r j : α → ℕ} (s : Bool)
    (hf : PolyRaw f) (hr : PolyRaw r) (hj : PolyRaw j) :
    PolyRaw fun a => mark (f a) s (r a) (j a) := by
  classical
  have h : Test fun z : CNF × ℕ × ℕ => occurs z.1 s z.2.1 z.2.2 := by
    unfold occurs firstAt
    drawing_poly
    all_goals apply rawNames; drawing_poly
  obtain ⟨b, hb, he⟩ := h
  refine ((hf.pair (hr.pair hj)).comp hb).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simpa only [mark, decide_eq_true_eq] using he (f a, r a, j a)

private theorem rawLines : PolyRaw (fun F : CNF => (List.range F.length).flatMap fun r =>
    line (names F).length r (mark F true) (mark F false)) := by
  unfold line cells pin shift tile gate start
  drawing_poly
  all_goals first | apply rawMark | apply rawNames
  all_goals drawing_poly

set_option maxHeartbeats 800000 in
-- The composition proof expands eight leg positions and the four height computations.
private theorem rawLinks : PolyRaw (fun F : CNF => (List.range F.length).flatMap
    (links (names F).length)) := by
  unfold links lower upper wire arch back start
  drawing_poly
  all_goals apply rawNames; drawing_poly

private theorem rawExpand {n : α → ℕ} {B : α → List Bar} (hn : PolyRaw n)
    (hr : PolyRaw fun a => List.range (n a)) (hB : PolyRaw B) :
    PolyRaw fun a => expand (n a) (B a) := by
  have ht : PolyRaw fun a => ties (n a) := by
    unfold ties tie
    drawing_poly
    exact hr
  have hh : PolyRaw fun b : Bar => high b := by unfold high; drawing_poly
  have hc := (PolyRaw.listMap (f := fun _ b => high b) hB (PolyRaw.snd.comp hh)).append ht
  have hi : PolyRaw fun a => List.range (16 * n a) := rangeMul (PolyRaw.const _) hr
  have hd : PolyRaw fun z : ℕ × List ℕ × List Bar =>
      (z.1, z.2.2.map literals, z.2.1.map fun x => (4 * x, 4 * x + 2), z.2.2.map fun b => b.2.1,
        z.2.2.map fun b => b.2.2) := by
    unfold literals coord
    drawing_poly
  exact ((PolyRaw.natMul (PolyRaw.const 16) hn).pair (hi.pair hc)).comp hd

private theorem rawLayout : PolyRaw layout := by
  unfold layout
  refine rawExpand ?_ ?_ (rawLines.append rawLinks)
  · unfold size start
    drawing_poly
    apply rawNames; exact PolyRaw.id
  · unfold size start
    repeat' first
      | apply rangeMul | apply rangeAdd | apply PolyRaw.const | apply rawIndices
      | apply rawNames | exact PolyRaw.id

end Encoding

private def noDrawing : Drawing := (1, [], [], [], [])

open Classical in
private noncomputable def place (i : Formula) : Drawing :=
  if MonotoneThreeSat.WellFormed i then layout i.2 else noDrawing

private theorem rawPlace : PolyRaw place := by
  classical
  exact testMono.branch (PolyRaw.snd.comp rawLayout) (PolyRaw.const noDrawing)

private theorem reduction : Cslib.CookLevin.PolyManyOneRed MonotoneThreeSat.monotoneThreeSatDec
    planarMonotoneRectilinearThreeSatDec := by
  refine ⟨_, (PolyRaw.decodeElim (by decode_lists) (by decode_lists) rawPlace noDrawing).comp
    polyEncode, fun x => ?_⟩
  have no : ¬WellFormed noDrawing := fun h => by cases h.2.2.1
  have accept (j : Drawing) : planarMonotoneRectilinearThreeSatDec (bitEncode j) = true ↔
      WellFormed j ∧ PlanarMonotoneRectilinearThreeSatFeasible j := by
    simp [planarMonotoneRectilinearThreeSatDec, bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, Function.comp_apply, accept]
  unfold MonotoneThreeSat.monotoneThreeSatDec
  cases bitDecode (α := Formula) x with
  | none => simp [no]
  | some i =>
    by_cases h : MonotoneThreeSat.WellFormed i
    · have he : place i = layout i.2 := ite_eq_left h
      have e : MonotoneThreeSat.MonotoneThreeSatFeasible i ↔ ∃ a, CNF.Satisfies a i.2 :=
        bounded_sat (n := i.1) (F := i.2) (fun c hc => (h c hc).2.1)
      simp [h, he, layout_ok, layout_sat, e]
    · simp [h, place, no]

/-- **PLANAR MONOTONE RECTILINEAR 3SAT is NP-complete.** Source: de Berg and Khosravi (2010,
2012). -/
public theorem planarMonotoneRectilinearThreeSat_npComplete :
    planarMonotoneRectilinearThreeSatDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L planarMonotoneRectilinearThreeSatDec := by
  exact ⟨membership, fun L h =>
    (MonotoneThreeSat.monotoneThreeSat_npComplete.2 L h).trans reduction⟩

end MetaMathlibExt.Complexity.NPComplete.PlanarMonotoneRectilinearThreeSat
