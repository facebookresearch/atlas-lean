/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PyramidSolitaireDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat

/-!
# Generalized Pyramid Solitaire belongs to NP

The certificate lists the states along a winning play. We need not trust their order: each
listed state must be terminal or have a legal successor on the list. Every move strictly
decreases the number of cards left, so these local checks suffice. An auxiliary list of
indices lets the verifier check the shape of the layout and uniqueness of the cards.

The polynomial-time arguments below work with arbitrary payloads accepted by the decoder,
not just canonical encodings. We normalize binary numbers before inspecting their low bit,
incrementing them or passing them to the two-summand SUBSET-SUM check.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.SSVerify (incB incB_encodeNat headD_encodeNat)

private abbrev Bits := List Bool
private abbrev Pos := ℕ × ℕ
private abbrev State := List Pos × ℕ
private abbrev Certificate := List ℕ × List State

/-! ### Reading fields of a decoded environment and testing predicates on them -/

variable {E A B : Type} [BitstringEncoding E] [BitstringEncoding A] [BitstringEncoding B]

-- Both witnesses run on all raw inputs. Their specifications apply only after the
-- environment E decodes; `polyVerify` checks that condition separately. A frame loop
-- extends E to E × A, with `Reads.up` retaining access to the outer environment.
private def Reads (f : E → A) : Prop :=
  ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s e, bitDecode s = some e → bitDecode (F s) = some (f e)

private def Test (P : E → Prop) : Prop :=
  ∃ F : Bits → Bool, IsPolyTime F ∧ ∀ s e, bitDecode s = some e → (F s = true ↔ P e)

private theorem Reads.input : Reads (fun x : E => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun _ _ h => h⟩

private theorem Reads.const (a : A) : Reads (fun _ : E => a) :=
  ⟨_, polyConst (bitEncode a), fun _ _ _ => bitDecode_bitEncode a⟩

private theorem Reads.fst {p : E → A × B} (hp : Reads p) : Reads fun e => (p e).1 := by
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨_, hf.comp polyFirstFrame, fun s e he => (decode_pair_fields (h s e he)).1⟩

private theorem Reads.snd {p : E → A × B} (hp : Reads p) : Reads fun e => (p e).2 := by
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨_, hf.comp polyAfterFrame, fun s e he => (decode_pair_fields (h s e he)).2⟩

private theorem Reads.up {f : E → A} (hf : Reads f) : Reads fun p : E × B => f p.1 := by
  obtain ⟨g, hg, h⟩ := hf
  exact ⟨_, polyFirstFrame.comp hg, fun _ _ he => h _ _ (decode_pair_fields he).1⟩

private theorem Test.iff {P Q : E → Prop} (h : ∀ e, P e ↔ Q e) (hq : Test Q) : Test P := by
  rwa [show P = Q from funext fun e => propext (h e)]

private theorem Test.and {P Q : E → Prop} (hp : Test P) (hq : Test Q) :
    Test fun e => P e ∧ Q e := by
  obtain ⟨f, hf, h⟩ := hp
  obtain ⟨g, hg, k⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.and hf hg, fun s e he => by simp [h s e he, k s e he]⟩

private theorem Test.not {P : E → Prop} (hp : Test P) : Test fun e => ¬ P e := by
  obtain ⟨f, hf, h⟩ := hp
  exact ⟨_, polyNotB hf, fun s e he => by simp [← h s e he]⟩

private theorem Test.or {P Q : E → Prop} (hp : Test P) (hq : Test Q) :
    Test fun e => P e ∨ Q e := by
  obtain ⟨f, hf, h⟩ := hp
  obtain ⟨g, hg, k⟩ := hq
  exact ⟨_, IsPolyTime.combine Bool.or hf hg, fun s e he => by simp [h s e he, k s e he]⟩

private theorem Test.imp {P Q : E → Prop} (hp : Test P) (hq : Test Q) :
    Test fun e => P e → Q e :=
  Test.iff (fun _ => imp_iff_not_or) (hp.not.or hq)

private theorem decodePack {x y : Bits} {a : A} {b : B} (ha : bitDecode x = some a)
    (hb : bitDecode y = some b) : bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) => match bitDecode p, bitDecode r with
      | some u, some v => some (u, v)
      | _, _ => none) = some (a, b)
  rw [undelimit_delimit]
  simp [ha, hb]

private theorem Test.someMem {xs : E → List A} {P : E → A → Prop} (hx : Reads xs)
    (hp : Test fun q : E × A => P q.1 q.2) : Test fun e => ∃ a ∈ xs e, P e a := by
  classical
  obtain ⟨f, hf, h⟩ := hx
  obtain ⟨g, hg, k⟩ := hp
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine ⟨_, polyAnyF (P := fun c x => g (delimit c ++ x))
    ((polyPack polyFirstFrame polyAfterFrame).comp hg) hi hf, fun s e he => ?_⟩
  rw [anyF_decode (Q := fun a => decide (P e a)) (h s e he)]
  · simp
  · exact fun b a ha => Bool.eq_iff_iff.mpr ((k _ _ (decodePack he ha)).trans
      decide_eq_true_iff.symm)

private theorem Test.allMem {xs : E → List A} {P : E → A → Prop} (hx : Reads xs)
    (hp : Test fun q : E × A => P q.1 q.2) : Test fun e => ∀ a ∈ xs e, P e a :=
  Test.iff (fun _ => by simp) (Test.someMem (P := fun e a => ¬ P e a) hx hp.not).not

variable {a b c : E → ℕ}

private theorem Test.eq (ha : Reads a) (hb : Reads b) : Test fun e => a e = b e := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨g, hg, k⟩ := hb
  refine ⟨_, polyNatEq hf hg, fun s e he => ?_⟩
  rw [decide_eq_true_eq, (Option.some.inj (h s e he) : decodeNat (f s) = a e),
    (Option.some.inj (k s e he) : decodeNat (g s) = b e)]

private theorem Test.lt (ha : Reads a) (hb : Reads b) : Test fun e => a e < b e := by
  obtain ⟨f, hf, h⟩ := ha
  obtain ⟨g, hg, k⟩ := hb
  refine ⟨_, polyNatLt hf hg, fun s e he => ?_⟩
  rw [decide_eq_true_eq, (Option.some.inj (h s e he) : decodeNat (f s) = a e),
    (Option.some.inj (k s e he) : decodeNat (g s) = b e)]

private theorem Reads.canonical (ha : Reads a) :
    ∃ F : Bits → Bits, IsPolyTime F ∧ ∀ s e, bitDecode s = some e → F s = encodeNat (a e) := by
  obtain ⟨f, hf, h⟩ := ha
  refine ⟨_, hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat,
    fun s e he => ?_⟩
  rw [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    (Option.some.inj (h s e he) : decodeNat (f s) = a e)]

private theorem Test.odd (ha : Reads a) : Test fun e => a e % 2 = 1 := by
  obtain ⟨f, hf, h⟩ := ha.canonical
  exact ⟨_, polyHead hf, fun s e he => by rw [h s e he, headD_encodeNat, decide_eq_true_eq]⟩

private theorem Reads.succ (ha : Reads a) : Reads fun e => a e + 1 := by
  obtain ⟨f, hf, h⟩ := ha.canonical
  let step (carry v : Bool) := (v && carry, [v ^^ carry])
  let finish (carry : Bool) := if carry then [true] else []
  have hi : ∀ (v : Bits) (d : Bool), scan step finish d v = incB d v := by
    intro v
    induction v with
    | nil => intro d; rfl
    | cons x v ih => intro d; simp [scan, step, incB, ih]
  refine ⟨_, hf.comp (polyScan step finish true), fun s e he => ?_⟩
  rw [Function.comp_apply, h s e he, hi, incB_encodeNat]
  exact bitDecode_bitEncode (a e + 1)

private theorem Test.add (ha : Reads a) (hb : Reads b) (hc : Reads c) :
    Test fun e => a e + b e = c e := by
  obtain ⟨f, hf, h⟩ := ha.canonical
  obtain ⟨g, hg, k⟩ := hb.canonical
  obtain ⟨t, ht, l⟩ := hc.canonical
  have hs := polyPack ht (polyPack hf (hg.comp polyDelimit))
  refine ⟨_, (polyPair hs (polyConst [true, true])).comp Cslib.Complexity.Karp.isPolyTime_ssCheck,
    fun s e he => ?_⟩
  simp only [Function.comp_apply, h s e he, k s e he, l s e he]
  simpa [Cslib.Complexity.Karp.encodeSS, Cslib.Complexity.Karp.SSVerify.pick] using
    Cslib.Complexity.Karp.SSVerify.ssCheck_encode [a e, b e] (c e) [true, true]

/-! ### Lists: lookup, length and concatenating the deck -/

private theorem Reads.get {xs : E → List A} (hx : Reads xs) (ha : Reads a) (d : A) :
    Reads fun e => (xs e).getD (a e) d := by
  obtain ⟨f, hf, h⟩ := hx
  obtain ⟨g, hg, k⟩ := ha
  refine ⟨_, polyIte (polyFrameLt hg hf) (polyFrameAt hg hf) (polyConst (bitEncode d)),
    fun s e he => ?_⟩
  have hn : decodeNat (g s) = a e := Option.some.inj (k s e he)
  simp only [frameLt_decode (h s e he), decide_eq_true_eq, ← hn]
  split
  · rename_i hj
    rw [List.getD_eq_getElem _ _ hj]
    exact frameAt_decode (h s e he) hj
  · rename_i hj
    rw [List.getD_eq_default _ _ (le_of_not_gt hj)]
    exact bitDecode_bitEncode _

-- Count a string of one marker per frame in binary, using the unary counter machine.
open Cslib.Complexity Cslib.Complexity.Karp Turing Function TM2Program in
private theorem countBits : IsPolyTime fun x : Bits => encodeNat x.length := by
  apply Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := EmitSS.K.A)
    (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done)
    (Equiv.refl Bool) _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro x
  let S := update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A (x.map fun _ => EmitSS.U)
  obtain ⟨v, U, hr, ho, _⟩ := UnaryNat.run_raw x.length [] false S
    (by simp [S, cnt]) (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  exact ⟨v, U, by simpa [S, UnaryNat.component] using hr,
    by change U .O = List.map id _; simpa using ho⟩

private theorem frames {s : Bits} {xs : List A} (h : bitDecode s = some xs) :
    ∃ ps, s = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p x => bitDecode p = some x) ps xs := by
  change (undelimitBlocks s).bind (List.mapM bitDecode) = some xs at h
  obtain ⟨ps, hp, hx⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hp, List.mapM_eq_some_iff_forall₂.mp hx⟩

private theorem Reads.len {xs : E → List A} (hx : Reads xs) : Reads fun e => (xs e).length := by
  obtain ⟨f, hf, h⟩ := hx
  have hm : IsPolyTime (marks [true]) := polyBlocks _ _ _
  refine ⟨_, (hf.comp hm).comp countBits, fun s e he => ?_⟩
  obtain ⟨ps, hp, hx⟩ := frames (h s e he)
  have hl : (marks [true] (f s)).length = (xs e).length := by
    simp [hp, marks_frames, hx.length_eq]
  simp only [Function.comp_apply, hl]
  exact bitDecode_bitEncode _

private theorem decodeAppend {p q : Bits} {xs ys : List A} (hx : bitDecode p = some xs)
    (hy : bitDecode q = some ys) : bitDecode (p ++ q) = some (xs ++ ys) := by
  obtain ⟨ps, rfl, hp⟩ := frames hx
  clear hx
  induction hp with
  | nil => exact hy
  | cons ha _ ih =>
    rw [List.map_cons, List.flatten_cons, List.append_assoc, decode_list_delimit, ha]
    simp [ih]

private theorem decodeDeck {p q : Bits} {xs : List (List A)} {ys : List A}
    (hx : bitDecode p = some xs) (hy : bitDecode q = some ys) :
    bitDecode (unframeBits p ++ q) = some (xs.flatten ++ ys) := by
  obtain ⟨ps, rfl, hp⟩ := frames hx
  clear hx
  induction hp with
  | nil => simpa [unframeBits] using hy
  | cons ha _ ih =>
    unfold unframeBits at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, List.flatten_cons]
    simpa [List.append_assoc] using decodeAppend ha ih

variable {i : E → PyramidSolitaireInstance} {x y : E → Pos} {r u : E → List Pos}

private theorem Reads.deck (hi : Reads i) : Reads fun e => (i e).2.1.flatten ++ (i e).2.2 := by
  obtain ⟨f, hf, h⟩ := hi.snd.fst
  obtain ⟨g, hg, k⟩ := hi.snd.snd
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  exact ⟨_, polyAppend (hf.comp hu) hg, fun s e he => decodeDeck (h s e he) (k s e he)⟩

private theorem Test.posEq (hx : Reads x) (hy : Reads y) : Test fun e => x e = y e :=
  Test.iff (fun _ => Prod.ext_iff) ((Test.eq hx.fst hy.fst).and (Test.eq hx.snd hy.snd))

private theorem Test.mem (hx : Reads x) (hr : Reads r) : Test fun e => x e ∈ r e := by
  refine Test.iff (Q := fun e => ∃ z ∈ r e, x e = z) (fun _ => by simp) ?_
  exact Test.someMem hr (Test.posEq hx.up Reads.input.snd)

/-! ### Checking one move -/

private def state (s : State) := (s.1.toFinset, s.2)

private theorem Test.exposed (hr : Reads r) (hx : Reads x) :
    Test fun e => Exposed (r e).toFinset (x e) := by
  refine Test.iff (Q := fun e => (x e).1 = 0 ∨ ∀ z ∈ r e, z.1 + 1 = (x e).1 →
    ¬ (z.2 = (x e).2 ∨ z.2 = (x e).2 + 1)) ?_ ?_
  · intro e
    simp only [Exposed, List.mem_toFinset]
    by_cases h : (x e).1 = 0
    · simp [h]
    simp only [h, false_or]
    constructor
    · rintro ⟨h₁, h₂⟩ ⟨j, p⟩ hz hj hp
      change j + 1 = _ at hj
      have he : j = (x e).1 - 1 := by omega
      subst j
      rcases hp with hp | hp
      · exact h₁ (hp ▸ hz)
      · exact h₂ (hp ▸ hz)
    · intro hall
      exact ⟨fun hz => hall _ hz (by dsimp; omega) (.inl rfl),
        fun hz => hall _ hz (by dsimp; omega) (.inr rfl)⟩
  · refine (Test.eq hx.fst (.const 0)).or (Test.allMem hr ?_)
    have hz : Reads (fun q : E × Pos => q.2) := Reads.input.snd
    exact (Test.eq hz.fst.succ hx.fst.up).imp
      ((Test.eq hz.snd hx.snd.up).or (Test.eq hz.snd hx.snd.up.succ)).not

private theorem Test.matches (hi : Reads i) (ha : Reads a) (hb : Reads b) :
    Test fun e => Matches (i e) (a e) (b e) := by
  refine Test.iff (Q := fun e => ((i e).1 % 2 = 1 ∧ a e + b e = (i e).1) ∨
    (¬ (i e).1 % 2 = 1) ∧ a e + b e = (i e).1 + 1) ?_
    (((Test.odd hi.fst).and (Test.add ha hb hi.fst)).or
      ((Test.odd hi.fst).not.and (Test.add ha hb hi.fst.succ)))
  intro e
  unfold Matches
  split <;> omega

private theorem Reads.rank (hi : Reads i) (hx : Reads x) :
    Reads fun e => (card (i e) (x e)).1 :=
  ((hi.snd.fst.get hx.fst []).get hx.snd (0, 0)).fst

-- Taking x = y covers a single erasure. Both inclusions are checked, so the list
-- representation need not be sorted or free of repeats.
private theorem Test.erase (hr : Reads r) (hu : Reads u) (hx : Reads x) (hy : Reads y) :
    Test fun e => (u e).toFinset = ((r e).toFinset.erase (x e)).erase (y e) := by
  refine Test.iff (Q := fun e => (∀ z ∈ u e, z ≠ y e ∧ z ≠ x e ∧ z ∈ r e) ∧
    ∀ z ∈ r e, z ≠ y e → z ≠ x e → z ∈ u e) ?_ ?_
  · intro e
    simp only [Finset.ext_iff, Finset.mem_erase, List.mem_toFinset]
    grind
  · have hz : Reads (fun q : E × Pos => q.2) := Reads.input.snd
    have h₁ := (Test.posEq hz hy.up).not
    have h₂ := (Test.posEq hz hx.up).not
    exact (Test.allMem hu (h₁.and (h₂.and (Test.mem hz hr.up)))).and
      (Test.allMem hr (h₁.imp (h₂.imp (Test.mem hz hu.up))))

private theorem Test.eraseOne (hr : Reads r) (hu : Reads u) (hx : Reads x) :
    Test fun e => (u e).toFinset = (r e).toFinset.erase (x e) := by
  simpa using Test.erase hr hu hx hx

private theorem Test.same (hr : Reads r) (hu : Reads u) :
    Test fun e => (u e).toFinset = (r e).toFinset := by
  refine Test.iff (Q := fun e => (∀ z ∈ u e, z ∈ r e) ∧ ∀ z ∈ r e, z ∈ u e) ?_ ?_
  · intro e
    simp only [Finset.ext_iff, List.mem_toFinset]
    grind
  · exact (Test.allMem hu (Test.mem Reads.input.snd hr.up)).and
      (Test.allMem hr (Test.mem Reads.input.snd hu.up))

private theorem move_iff (i : PyramidSolitaireInstance) (s t : State) :
    Move i (state s) (state t) ↔ s.2 < stockSize i ∧
      ((t.2 = s.2 + 1 ∧ t.1.toFinset = s.1.toFinset) ∨
        ∃ x ∈ s.1, Exposed s.1.toFinset x ∧
          ((t.2 = s.2 + 1 ∧ t.1.toFinset = s.1.toFinset.erase x ∧
            Matches i (card i x).1 (stockCard i s.2).1) ∨
          t.2 = s.2 ∧ ((t.1.toFinset = s.1.toFinset.erase x ∧ IsKing i (card i x).1) ∨
            ∃ y ∈ s.1, x ≠ y ∧ Exposed s.1.toFinset y ∧
              Matches i (card i x).1 (card i y).1 ∧
              t.1.toFinset = (s.1.toFinset.erase x).erase y))) := by
  simp only [← List.mem_toFinset, state]
  constructor
  · generalize s.1.toFinset = R, t.1.toFinset = U, s.2 = m, t.2 = n
    intro h
    cases h with
    | pair hxy hx hy he hf hm ht =>
      exact ⟨ht, .inr ⟨_, hx, he, .inr ⟨rfl, .inr ⟨_, hy, hxy, hf, hm, rfl⟩⟩⟩⟩
    | king hx he hk ht => exact ⟨ht, .inr ⟨_, hx, he, .inr ⟨rfl, .inl ⟨rfl, hk⟩⟩⟩⟩
    | stock hx he hm ht => exact ⟨ht, .inr ⟨_, hx, he, .inl ⟨rfl, rfl, hm⟩⟩⟩
    | discard ht => exact ⟨ht, .inl ⟨rfl, rfl⟩⟩
  · rintro ⟨ht, ⟨hn, hu⟩ | ⟨x, hx, he, ⟨hn, hu, hm⟩ | ⟨hn, ⟨hu, hk⟩ |
        ⟨y, hy, hxy, hf, hm, hu⟩⟩⟩⟩ <;> rw [hu, hn]
    · exact .discard ht
    · exact .stock hx he hm ht
    · exact .king hx he hk ht
    · exact .pair hxy hx hy he hf hm ht

private theorem Test.move {s t : E → State} (hi : Reads i) (hs : Reads s) (ht : Reads t) :
    Test fun e => Move (i e) (state (s e)) (state (t e)) := by
  refine Test.iff (fun _ => move_iff _ _ _) ?_
  refine (Test.lt hs.snd hi.snd.snd.len).and
    (((Test.eq ht.snd hs.snd.succ).and (Test.same hs.fst ht.fst)).or (Test.someMem hs.fst ?_))
  have hx : Reads (fun q : E × Pos => q.2) := Reads.input.snd
  have hr := hi.up.rank hx
  have he := Test.eraseOne hs.fst.up ht.fst.up hx
  refine (Test.exposed hs.fst.up hx).and
    (((Test.eq ht.snd.up hs.snd.up.succ).and (he.and (Test.matches hi.up hr
      (hi.snd.snd.up.get hs.snd.up (0, 0)).fst))).or ((Test.eq ht.snd.up hs.snd.up).and ?_))
  refine (he.and ((Test.odd hi.fst.up).and (Test.eq hr hi.fst.up))).or
    (Test.someMem hs.fst.up ?_)
  have hy : Reads (fun q : (E × Pos) × Pos => q.2) := Reads.input.snd
  exact (Test.posEq hx.up hy).not.and ((Test.exposed hs.fst.up.up hy).and
    ((Test.matches hi.up.up hr.up (hi.up.up.rank hy)).and
      (Test.erase hs.fst.up.up ht.fst.up.up hx.up hy)))

/-! ### Checking the layout and the play -/

-- A supplied index list need not be canonical. Checking zero and successor closure
-- below n prevents a certificate from hiding any layer or any duplicate card.
private def Covers (ns : List ℕ) (n : ℕ) := ∀ j ≤ n, j ∈ ns

private def Valid (i : PyramidSolitaireInstance) (ns : List ℕ) :=
  Covers ns (layers i) ∧ Covers ns (i.2.1.flatten ++ i.2.2).length ∧ WellFormed i

private def Closed (i : PyramidSolitaireInstance) (ss : List State) :=
  ∀ s ∈ ss, state s = (∅, stockSize i) ∨ ∃ t ∈ ss, Move i (state s) (state t)

private def Check (i : PyramidSolitaireInstance) (w : Certificate) :=
  Valid i w.1 ∧ (∃ s ∈ w.2, state s = (positions i, 0)) ∧ Closed i w.2

variable {ns : E → List ℕ} {ss : E → List State}

private theorem Test.covers (hn : Reads ns) (ha : Reads a) : Test fun e => Covers (ns e) (a e) := by
  refine Test.iff (Q := fun e => (∃ j ∈ ns e, j = 0) ∧
    ∀ j ∈ ns e, j < a e → ∃ k ∈ ns e, j + 1 = k) ?_ ?_
  · intro e
    constructor
    · exact fun h => ⟨⟨0, h 0 (by omega), rfl⟩, fun j _ hj => ⟨_, h (j + 1) hj, rfl⟩⟩
    · rintro ⟨⟨_, hz, rfl⟩, hs⟩ j hj
      induction j with
      | zero => exact hz
      | succ j ih =>
        obtain ⟨_, hk, rfl⟩ := hs j (ih (by omega)) hj
        exact hk
  · have hj : Reads (fun q : E × ℕ => q.2) := Reads.input.snd
    exact (Test.someMem hn (Test.eq hj (.const 0))).and (Test.allMem hn
      ((Test.lt hj ha.up).imp (Test.someMem hn.up (Test.eq hj.up.succ Reads.input.snd))))

private def Distinct (ns : List ℕ) (xs : List Pos) :=
  ∀ j ∈ ns, ∀ k ∈ ns, j < xs.length → k < xs.length →
    xs.getD j (0, 0) = xs.getD k (0, 0) → j = k

private theorem distinct_iff {ns : List ℕ} {xs : List Pos} (h : Covers ns xs.length) :
    Distinct ns xs ↔ xs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hd j k he
    refine Fin.ext (hd j (h _ j.isLt.le) k (h _ k.isLt.le) j.isLt k.isLt ?_)
    rwa [List.getD_eq_getElem _ _ j.isLt, List.getD_eq_getElem _ _ k.isLt]
  · intro hd j _ k _ hj hk he
    rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk] at he
    exact congrArg Fin.val (@hd ⟨j, hj⟩ ⟨k, hk⟩ he)

private theorem Test.distinct (hn : Reads ns) (hr : Reads r) :
    Test fun e => Distinct (ns e) (r e) := by
  have hj : Reads (fun q : (E × ℕ) × ℕ => q.1.2) := Reads.input.fst.snd
  have hk : Reads (fun q : (E × ℕ) × ℕ => q.2) := Reads.input.snd
  refine Test.allMem hn (Test.allMem hn.up ?_)
  exact (Test.lt hj hr.up.up.len).imp ((Test.lt hk hr.up.up.len).imp
    ((Test.posEq (hr.up.up.get hj (0, 0)) (hr.up.up.get hk (0, 0))).imp (Test.eq hj hk)))

private theorem valid_iff (i : PyramidSolitaireInstance) (ns : List ℕ) :
    Valid i ns ↔ Covers ns (layers i) ∧ Covers ns (i.2.1.flatten ++ i.2.2).length ∧
      0 < i.1 ∧ (∀ j ∈ ns, j < layers i → j + (i.2.1.getD j []).length = layers i) ∧
      (∀ z ∈ i.2.1.flatten ++ i.2.2, 0 < z.1 ∧ ¬ i.1 < z.1 ∧ z.2 < 4) ∧
      Distinct ns (i.2.1.flatten ++ i.2.2) ∧
      ∃ m ∈ ns, i.1 + i.1 = m ∧ m + m = (i.2.1.flatten ++ i.2.2).length := by
  constructor
  · rintro ⟨hl, hd, hk, rows, cards, nd, len⟩
    refine ⟨hl, hd, hk, fun j _ hj => ?_, fun z hz => ?_, (distinct_iff hd).mpr nd,
      ⟨i.1 + i.1, hd _ (by omega), rfl, by omega⟩⟩
    · rw [rows j hj]; omega
    · obtain ⟨_, _, _⟩ := cards z hz
      omega
  · rintro ⟨hl, hd, hk, rows, cards, nd, m, _, hm, he⟩
    refine ⟨hl, hd, hk, fun j hj => ?_, fun z hz => ?_, (distinct_iff hd).mp nd, by omega⟩
    · have := rows j (hl j hj.le) hj
      omega
    · obtain ⟨_, _, _⟩ := cards z hz
      omega

private theorem Test.valid (hi : Reads i) (hn : Reads ns) : Test fun e => Valid (i e) (ns e) := by
  have hl := hi.snd.fst.len
  have hj : Reads (fun q : E × ℕ => q.2) := Reads.input.snd
  have hz : Reads (fun q : E × Pos => q.2) := Reads.input.snd
  refine Test.iff (fun _ => valid_iff _ _) ?_
  refine (Test.covers hn hl).and ((Test.covers hn hi.deck.len).and
    ((Test.lt (.const 0) hi.fst).and ((Test.allMem hn ?_).and
      ((Test.allMem hi.deck ?_).and ((Test.distinct hn hi.deck).and (Test.someMem hn ?_))))))
  · exact (Test.lt hj hl.up).imp (Test.add hj (hi.snd.fst.up.get hj []).len hl.up)
  · exact (Test.lt (.const 0) hz.fst).and
      ((Test.lt hi.fst.up hz.fst).not.and (Test.lt hz.snd (.const 4)))
  · exact (Test.add hi.fst.up hi.fst.up hj).and (Test.add hj hj hi.deck.len.up)

-- With the layer lengths checked, the bounds on the two list lookups characterize positions.
private def Inside (i : PyramidSolitaireInstance) (x : Pos) :=
  x.1 < layers i ∧ x.2 < (i.2.1.getD x.1 []).length

private def Initial (i : PyramidSolitaireInstance) (ns : List ℕ) (s : State) :=
  s.2 = 0 ∧ (∀ x ∈ s.1, Inside i x) ∧
    ∀ j ∈ ns, ∀ p ∈ ns, Inside i (j, p) → (j, p) ∈ s.1

private theorem initial_iff {i : PyramidSolitaireInstance} {ns : List ℕ} (h : Valid i ns)
    (s : State) : Initial i ns s ↔ state s = (positions i, 0) := by
  have hin (x : Pos) : Inside i x ↔ x ∈ positions i := by
    simp only [Inside, positions, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    by_cases hj : x.1 < layers i
    · rw [h.2.2.2.1 _ hj]; omega
    · simp [hj]
  simp only [Initial, hin, state, Prod.mk.injEq]
  constructor
  · rintro ⟨ht, hsub, hall⟩
    refine ⟨Finset.ext fun x => ?_, ht⟩
    rw [List.mem_toFinset]
    refine ⟨hsub x, fun hx => ?_⟩
    obtain ⟨hj, hp⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hx).1
    exact hall _ (h.1 _ (Finset.mem_range.mp hj).le) _ (h.1 _ (Finset.mem_range.mp hp).le) hx
  · rintro ⟨hs, ht⟩
    simp [← hs, ht]

private theorem Reads.pair {f : E → A} {g : E → B} (hf : Reads f) (hg : Reads g) :
    Reads fun e => (f e, g e) := by
  obtain ⟨u, hu, h⟩ := hf
  obtain ⟨v, hv, k⟩ := hg
  exact ⟨_, polyPack hu hv, fun s e he => decodePack (h s e he) (k s e he)⟩

private theorem Test.inside (hi : Reads i) (hx : Reads x) : Test fun e => Inside (i e) (x e) :=
  (Test.lt hx.fst hi.snd.fst.len).and (Test.lt hx.snd (hi.snd.fst.get hx.fst []).len)

private theorem Test.initial {s : E → State} (hi : Reads i) (hn : Reads ns) (hs : Reads s) :
    Test fun e => Initial (i e) (ns e) (s e) := by
  refine (Test.eq hs.snd (.const 0)).and
    ((Test.allMem hs.fst (Test.inside hi.up Reads.input.snd)).and
      (Test.allMem hn (Test.allMem hn.up ?_)))
  have hx : Reads (fun q : (E × ℕ) × ℕ => (q.1.2, q.2)) :=
    Reads.input.fst.snd.pair Reads.input.snd
  exact (Test.inside hi.up.up hx).imp (Test.mem hx hs.fst.up.up)

private theorem Test.closed (hi : Reads i) (hs : Reads ss) : Test fun e => Closed (i e) (ss e) := by
  have ht : Reads (fun q : E × State => q.2) := Reads.input.snd
  refine Test.allMem hs (Test.or ?_ (Test.someMem hs.up (Test.move hi.up.up ht.up Reads.input.snd)))
  refine Test.iff (Q := fun q : E × State => q.2.1.length = 0 ∧ q.2.2 = stockSize (i q.1)) ?_
    ((Test.eq ht.fst.len (.const 0)).and (Test.eq ht.snd hi.snd.snd.up.len))
  intro q
  simp [state]

private theorem testCheck :
    Test fun q : PyramidSolitaireInstance × Certificate => Check q.1 q.2 := by
  have hi : Reads (fun q : PyramidSolitaireInstance × Certificate => q.1) := Reads.input.fst
  have hw : Reads (fun q : PyramidSolitaireInstance × Certificate => q.2) := Reads.input.snd
  refine Test.iff (Q := fun q => Valid q.1 q.2.1 ∧
    (∃ s ∈ q.2.2, Initial q.1 q.2.1 s) ∧ Closed q.1 q.2.2) ?_
    ((Test.valid hi hw.fst).and ((Test.someMem hw.snd
      (Test.initial hi.up hw.fst.up Reads.input.snd)).and (Test.closed hi hw.snd)))
  intro q
  by_cases h : Valid q.1 q.2.1
  · simp only [Check, initial_iff h]
  · simp [Check, h]

/-! ### Soundness and completeness of the certificate -/

private abbrev Board := Finset Pos × ℕ

private def left (i : PyramidSolitaireInstance) (s : Board) := s.1.card + (stockSize i - s.2)

private def InBounds (i : PyramidSolitaireInstance) (s : Board) :=
  s.1 ⊆ positions i ∧ s.2 ≤ stockSize i

private theorem progress {i : PyramidSolitaireInstance} {s t : Board} (h : Move i s t) :
    left i t < left i s ∧ (InBounds i s → InBounds i t) := by
  cases h with
  | @pair R t x y _ hx _ _ _ _ _ =>
    exact ⟨Nat.add_lt_add_right (lt_of_le_of_lt Finset.card_erase_le
      (Finset.card_erase_lt_of_mem hx)) _, fun h => ⟨(Finset.erase_subset _ _).trans
        ((Finset.erase_subset _ _).trans h.1), h.2⟩⟩
  | king hx _ _ _ =>
    exact ⟨Nat.add_lt_add_right (Finset.card_erase_lt_of_mem hx) _,
      fun h => ⟨(Finset.erase_subset _ _).trans h.1, h.2⟩⟩
  | stock hx _ _ ht =>
    refine ⟨?_, fun h => ⟨(Finset.erase_subset _ _).trans h.1, ht⟩⟩
    have := Finset.card_erase_lt_of_mem hx
    simp only [left]
    omega
  | discard ht =>
    refine ⟨?_, fun h => ⟨h.1, ht⟩⟩
    simp only [left]
    omega

private theorem sound {i : PyramidSolitaireInstance} {w : Certificate} (h : Check i w) :
    WellFormed i ∧ PyramidSolitaireFeasible i := by
  obtain ⟨hv, ⟨s, hs, he⟩, hc⟩ := h
  refine ⟨hv.2.2, ?_⟩
  unfold PyramidSolitaireFeasible
  rw [← he]
  clear he
  induction hl : left i (state s) using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rcases hc s hs with he | ⟨t, ht, hm⟩
    · rw [he]
    · exact .head hm (ih _ (hl ▸ (progress hm).1) t ht rfl)

private noncomputable def row (s : Board) : State := (s.1.toList, s.2)

private theorem state_row (s : Board) : state (row s) = s := by simp [state, row]

-- Record the boards along a path, including the terminal one. The length counts one
-- more than the number of moves, and every board can use the original coordinate bounds.
private theorem play {i : PyramidSolitaireInstance} {s : Board}
    (hp : Relation.ReflTransGen (Move i) s (∅, stockSize i)) (hb : InBounds i s) :
    ∃ ss : List State, row s ∈ ss ∧ Closed i ss ∧ ss.length ≤ left i s + 1 ∧
      ∀ t ∈ ss, ∃ p, InBounds i p ∧ t = row p := by
  induction hp using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨[row (∅, stockSize i)], by simp, ?_, by simp, ?_⟩
    · intro t ht
      rw [List.mem_singleton.mp ht]
      exact .inl (state_row _)
    · exact fun _ ht => ⟨_, hb, List.mem_singleton.mp ht⟩
  | @head s t hm _ ih =>
    obtain ⟨hd, ht⟩ := progress hm
    obtain ⟨ss, hmem, hc, hl, hr⟩ := ih (ht hb)
    refine ⟨row s :: ss, by simp, ?_, by rw [List.length_cons]; omega, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inr ⟨_, List.mem_cons_of_mem _ hmem, by rwa [state_row, state_row]⟩
      rcases hc u hu with he | ⟨v, hv, hm⟩
      · exact .inl he
      · exact .inr ⟨v, List.mem_cons_of_mem _ hv, hm⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨_, hb, rfl⟩
      · exact hr u hu

private theorem positions_le {i : PyramidSolitaireInstance} (h : WellFormed i) :
    (positions i).card ≤ i.2.1.flatten.length := by
  have hl (rows : List (List Pos)) : rows.flatten.length =
      ∑ j ∈ Finset.range rows.length, (rows.getD j []).length := by
    induction rows with
    | nil => simp
    | cons a l ih => simp [Finset.sum_range_succ', ih, add_comm]
  have hm : Set.MapsTo Prod.fst (positions i : Set Pos) (Finset.range (layers i)) :=
    fun _ hx => (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
  rw [Finset.card_eq_sum_card_fiberwise hm, hl]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [h.2.1 j (Finset.mem_range.mp hj), ← Finset.card_range (layers i - j)]
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro x hx
    obtain ⟨hp, rfl⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  · intro x hx y hy he
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) he

private theorem listBits (xs : List A) (n : ℕ) (h : ∀ a ∈ xs, (bitEncode a).length ≤ n) :
    (bitEncode xs).length ≤ xs.length * (2 * n + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih fun a ha => h a (by simp [ha])
    change (delimit (bitEncode x) ++ bitEncode xs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul xs.length]
    omega

private theorem rowBits {i : PyramidSolitaireInstance} {n : ℕ} (hl : layers i ≤ n)
    (hd : (positions i).card + stockSize i ≤ n) {s : Board} (hs : InBounds i s) :
    (bitEncode (row s)).length ≤ 2 * (n * (2 * (3 * n + 1) + 1)) + 1 + n := by
  have size (j : ℕ) (hj : j ≤ n) : j.size ≤ n := Nat.size_le.mpr (hj.trans_lt Nat.lt_two_pow_self)
  have hp : (bitEncode s.1.toList).length ≤ n * (2 * (3 * n + 1) + 1) := by
    refine (listBits _ (3 * n + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · intro x hx
      obtain ⟨hj, hk⟩ := Finset.mem_product.mp
        (Finset.mem_filter.mp (hs.1 (Finset.mem_toList.mp hx))).1
      have ha := size x.1 ((Finset.mem_range.mp hj).le.trans hl)
      have hb := size x.2 ((Finset.mem_range.mp hk).le.trans hl)
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      omega
    · rw [Finset.length_toList]
      exact (Finset.card_le_card hs.1).trans (by omega)
  have ht := size s.2 (hs.2.trans (by omega))
  change (delimit (bitEncode s.1.toList) ++ bitEncode s.2).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem complete {x : Bits} {i : PyramidSolitaireInstance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hp : PyramidSolitaireFeasible i) :
    ∃ w, (bitEncode w).length ≤ 40 * (x.length + 1) ^ 3 ∧ Check i w := by
  have hl : layers i ≤ x.length := decoded_middle_list_length_le hx
  have hd : (i.2.1.flatten ++ i.2.2).length ≤ x.length := by
    obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts hx
    obtain ⟨_, _, rfl, hr, ht⟩ := decoded_pair_parts h
    have hr' := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hr
    have ht' := decoded_list_length_le ht
    simp only [List.length_append, length_delimit, List.length_flatten]
    exact (Nat.add_le_add hr' ht').trans (by omega)
  have hn : (positions i).card + stockSize i ≤ x.length := by
    rw [List.length_append] at hd
    exact (Nat.add_le_add_right (positions_le hw) (stockSize i)).trans hd
  obtain ⟨ss, hm, hc, hb, hr⟩ := play (i := i) (s := (positions i, 0)) hp
    ⟨Finset.Subset.refl _, Nat.zero_le _⟩
  let n := x.length
  have hb' : ss.length ≤ n + 1 := hb.trans (by simp [left, n, hn])
  have hcovers (k : ℕ) (hk : k ≤ n) : Covers (List.range (n + 1)) k :=
    fun j hj => List.mem_range.mpr (by omega)
  refine ⟨(List.range (n + 1), ss), ?_, ⟨hcovers _ hl, hcovers _ hd, hw⟩,
    ⟨_, hm, state_row _⟩, hc⟩
  have hns := bounded_nat_list_encode_length_le (List.range (n + 1)) (n + 1) (by simp)
    (fun _ h => List.mem_range.mp h)
  have hss : (bitEncode ss).length ≤
      (n + 1) * (2 * (2 * (n * (2 * (3 * n + 1) + 1)) + 1 + n) + 1) := by
    refine (listBits _ _ ?_).trans (Nat.mul_le_mul_right _ hb')
    intro t ht
    obtain ⟨p, h, rfl⟩ := hr t ht
    exact rowBits hl hn h
  change (delimit (bitEncode (List.range (n + 1))) ++ bitEncode ss).length ≤ 40 * (n + 1) ^ 3
  rw [List.length_append, length_delimit]
  nlinarith

/-! ### The verifier on arbitrary bit strings -/

open Classical in
private noncomputable def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := PyramidSolitaireInstance) q.1).any fun i =>
    (bitDecode (α := Certificate) q.2).any fun w => decide (Check i w)

private theorem polyVerify : IsPolyTime verify := by
  have pos := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cards := polyDecodable_list pos
  have inst : PolyDecodable PyramidSolitaireInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list cards) cards)
  have cert : PolyDecodable Certificate := polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list (polyDecodable_prod cards polyDecodable_nat))
  obtain ⟨f, hf, hf'⟩ := testCheck
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and (inst _ hx) (cert _ hw)) ((polyPack hx hw).comp hf)
  refine polyFromRaw hp ?_
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  cases h : bitDecode (α := PyramidSolitaireInstance) x with
  | none => simp [verify, h]
  | some i =>
    cases k : bitDecode (α := Certificate) w with
    | none => simp [verify, k]
    | some c =>
      rw [Bool.eq_iff_iff]
      simp [verify, h, k, hf' _ _ (decodePack h k)]

/-- **GENERALIZED PYRAMID SOLITAIRE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem pyramidSolitaire_mem_NP :
    pyramidSolitaireDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PyramidSolitaireInstance) x with
  | none => simp [pyramidSolitaireDec, verify, hx]
  | some i =>
    simp only [pyramidSolitaireDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hp⟩
      obtain ⟨w, hl, hc⟩ := complete hx hw hp
      exact ⟨bitEncode w, by simpa using hl, by simp [verify, hx, hc]⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound (i := i) (w := c) (by simpa [verify, hx, hw] using hv)

end MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire
