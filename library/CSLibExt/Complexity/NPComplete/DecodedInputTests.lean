/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
public import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# Polynomial-time tests on decoded inputs

`Reads f` says that some polynomial-time map on bit strings sends every encoding of `x` to an
encoding of `f x`, and `Checks p` that some polynomial-time test on bit strings decides `p x` on
every encoding of `x`. Projections and pairing preserve `Reads`. Logical connectives, quantifiers
bounded by a decoded list and comparisons of decoded natural numbers give polynomial-time
checks on the actual input encoding.

Each projection keeps the actual input bits, not a re-encoding. A bounded quantifier extends the
current input by one raw frame payload. In particular the test is correct on noncanonical binary
encodings too.

`mem_NP_of_checks` turns such a check, with soundness and a polynomially bounded certificate
for every yes-instance, into membership in NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DecodedInputTests

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MaximumLeafSpanningTree (ascending)
open GraphColoring.Verification (ok)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open StreamScan (polyPair polyAppend polyDelimit)

-- `a` and `b` are distinct and joined by an entry of the edge list `E`, in either orientation.
def joins (E : List (ℕ × ℕ)) (a b : ℕ) : Prop :=
  a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)

theorem joins_iff {n : ℕ} {E : List (ℕ × ℕ)} (u v : Fin n) :
    joins E u v ↔ (Cslib.Complexity.Karp.edgeGraph n E).Adj u v := by
  simp [joins, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

def Reads (f : α → β) : Prop :=
  ∃ F : List Bool → List Bool, IsPolyTime F ∧
    ∀ {s x}, bitDecode s = some x → bitDecode (F s) = some (f x)

def Checks (p : α → Prop) : Prop :=
  ∃ P : List Bool → Bool, IsPolyTime P ∧ ∀ {s x}, bitDecode s = some x → (P s = true ↔ p x)

open GraphColoring.Verification.Top (decode_delimit_append)

theorem Reads.self : Reads (fun x : α => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime bitEncode⟩, fun h => h⟩

theorem Reads.const (b : β) : Reads (fun _ : α => b) :=
  ⟨_, polyConst (bitEncode b), fun _ => bitDecode_bitEncode _⟩

theorem Reads.fst {f : α → β × γ} (h : Reads f) : Reads (fun x => (f x).1) := by
  obtain ⟨F, hf, he⟩ := h
  exact ⟨_, hf.comp polyFirstFrame, fun h => (decode_pair_fields (he h)).1⟩

theorem Reads.snd {f : α → β × γ} (h : Reads f) : Reads (fun x => (f x).2) := by
  obtain ⟨F, hf, he⟩ := h
  exact ⟨_, hf.comp polyAfterFrame, fun h => (decode_pair_fields (he h)).2⟩

theorem Reads.pair {f : α → β} {g : α → γ} (h : Reads f) (k : Reads g) :
    Reads (fun x => (f x, g x)) := by
  obtain ⟨F, hf, he⟩ := h
  obtain ⟨G, hg, hd⟩ := k
  refine ⟨_, polyPack hf hg, ?_⟩
  intro s x h
  simp only [decode_delimit_append, he h, hd h, Option.bind_some, Option.map_some]

variable {p q : α → Prop}

theorem Checks.and (hp : Checks p) (hq : Checks q) : Checks (fun x => p x ∧ q x) := by
  obtain ⟨P, hP, h₁⟩ := hp
  obtain ⟨Q, hQ, h₂⟩ := hq
  refine ⟨_, combine Bool.and hP hQ, fun h => ?_⟩
  simp only [Bool.and_eq_true, h₁ h, h₂ h]

theorem Checks.or (hp : Checks p) (hq : Checks q) : Checks (fun x => p x ∨ q x) := by
  obtain ⟨P, hP, h₁⟩ := hp
  obtain ⟨Q, hQ, h₂⟩ := hq
  refine ⟨_, combine Bool.or hP hQ, fun h => ?_⟩
  simp only [Bool.or_eq_true, h₁ h, h₂ h]

theorem Checks.imp (hp : Checks p) (hq : Checks q) : Checks (fun x => p x → q x) := by
  classical
  obtain ⟨P, hP, h₁⟩ := hp
  obtain ⟨Q, hQ, h₂⟩ := hq
  refine ⟨_, combine Bool.or (polyNotB hP) hQ, fun h => ?_⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, h₁ h, h₂ h, imp_iff_not_or]

theorem Checks.all {l : α → List β} {p : α → β → Prop} (hl : Reads l)
    (hp : Checks (fun z : α × β => p z.1 z.2)) : Checks (fun x => ∀ a ∈ l x, p x a) := by
  classical
  obtain ⟨L, hL, h₁⟩ := hl
  obtain ⟨P, hP, h₂⟩ := hp
  let Q (s t : List Bool) := P (delimit s ++ t)
  have hQ : IsPolyTime fun s => Q (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hP
  refine ⟨_, polyAllF (P := Q) (c := id) hQ ⟨Turing.idComputableInPolyTime bitEncode⟩ hL, ?_⟩
  intro s x h
  rw [allF_decode (Q := fun a => decide (p x a)) (h₁ h) fun t a ha =>
    Bool.eq_iff_iff.mpr ((h₂ (s := delimit s ++ t) (x := (x, a))
      (by simp [decode_delimit_append, h, ha])).trans (Iff.of_eq decide_eq_true_eq.symm))]
  simp only [List.all_eq_true, decide_eq_true_eq]

theorem Checks.any {l : α → List β} {p : α → β → Prop} (hl : Reads l)
    (hp : Checks (fun z : α × β => p z.1 z.2)) : Checks (fun x => ∃ a ∈ l x, p x a) := by
  classical
  obtain ⟨L, hL, h₁⟩ := hl
  obtain ⟨P, hP, h₂⟩ := hp
  let Q (s t : List Bool) := P (delimit s ++ t)
  have hQ : IsPolyTime fun s => Q (firstFrame s) (afterFrame s) :=
    (polyPack polyFirstFrame polyAfterFrame).comp hP
  refine ⟨_, polyAnyF (P := Q) (c := id) hQ ⟨Turing.idComputableInPolyTime bitEncode⟩ hL, ?_⟩
  intro s x h
  rw [anyF_decode (Q := fun a => decide (p x a)) (h₁ h) fun t a ha =>
    Bool.eq_iff_iff.mpr ((h₂ (s := delimit s ++ t) (x := (x, a))
      (by simp [decode_delimit_append, h, ha])).trans (Iff.of_eq decide_eq_true_eq.symm))]
  simp only [List.any_eq_true, decide_eq_true_eq]

variable {a b : α → ℕ}

theorem Checks.eq (ha : Reads a) (hb : Reads b) : Checks (fun x => a x = b x) := by
  obtain ⟨A, hA, h₁⟩ := ha
  obtain ⟨B, hB, h₂⟩ := hb
  refine ⟨_, polyNatEq hA hB, fun h => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h₁ h), Option.some.inj (h₂ h)]

theorem Checks.lt (ha : Reads a) (hb : Reads b) : Checks (fun x => a x < b x) := by
  obtain ⟨A, hA, h₁⟩ := ha
  obtain ⟨B, hB, h₂⟩ := hb
  refine ⟨_, polyNatLt hA hB, fun h => ?_⟩
  rw [decide_eq_true_eq, Option.some.inj (h₁ h), Option.some.inj (h₂ h)]

theorem Checks.lengthEq {l : α → List β} (hl : Reads l) (ha : Reads a) :
    Checks (fun x => (l x).length = a x) := by
  obtain ⟨L, hL, h₁⟩ := hl
  obtain ⟨A, hA, h₂⟩ := ha
  refine ⟨_, polyFrameCountEq hA hL, fun h => ?_⟩
  rw [frameCountEq_decode (h₁ h), decide_eq_true_eq, Option.some.inj (h₂ h)]

theorem Checks.lengthLe {l : α → List β} (hl : Reads l) (ha : Reads a) :
    Checks (fun x => (l x).length ≤ a x) := by
  obtain ⟨L, hL, h₁⟩ := hl
  obtain ⟨A, hA, h₂⟩ := ha
  refine ⟨_, polyNotB (polyFrameLt hA hL), fun h => ?_⟩
  rw [Bool.not_eq_true', frameLt_decode (h₁ h), decide_eq_false_iff_not,
    Option.some.inj (h₂ h), not_lt]

theorem Reads.lift {f : α → β} (hf : Reads f) : Reads (fun x : α × γ => f x.1) := by
  obtain ⟨F, hF, h₁⟩ := hf
  exact ⟨_, polyFirstFrame.comp hF, fun h => h₁ (decode_pair_fields h).1⟩

theorem Checks.mem {l : α → List ℕ} (ha : Reads a) (hl : Reads l) :
    Checks (fun x => a x ∈ l x) := by
  have h := Checks.any (p := fun x v => a x = v) hl (Checks.eq ha.lift Reads.self.snd)
  simpa using h

theorem Checks.edge {l : α → List (ℕ × ℕ)} (hl : Reads l) (ha : Reads a) (hb : Reads b) :
    Checks (fun x => (a x, b x) ∈ l x) := by
  have h := Checks.any (p := fun x e => a x = e.1 ∧ b x = e.2) hl
    ((Checks.eq ha.lift Reads.self.snd.fst).and (Checks.eq hb.lift Reads.self.snd.snd))
  simpa [← Prod.ext_iff] using h

theorem Checks.joins {l : α → List (ℕ × ℕ)} (hl : Reads l) (ha : Reads a) (hb : Reads b) :
    Checks (fun x => joins (l x) (a x) (b x)) := by
  have hne := (Checks.lt ha hb).or (Checks.lt hb ha)
  simp only [← ne_iff_lt_or_gt] at hne
  exact hne.and ((Checks.edge hl ha hb).or (Checks.edge hl hb ha))

theorem Checks.colour {E C : α → List (ℕ × ℕ)} (hn : Reads a) (he : Reads E) (hc : Reads C) :
    Checks (fun x => ok (a x) (a x) (E x) (C x) = true) := by
  obtain ⟨I, hI, hi⟩ := hn.pair (he.pair hn)
  obtain ⟨W, hW, hw⟩ := hc
  refine ⟨_, (polyPair hI hW).comp GraphColoring.Verification.isPolyTime_gcCheck, ?_⟩
  intro s x h
  simp only [Function.comp_apply, GraphColoring.Verification.gcCheck, hi h, hw h]

-- Compare each key with its successor, appending the sentinel to the tail of the raw list.
theorem Checks.ordered {δ : Type} [BitstringEncoding δ] {R : α → List (ℕ × δ)} {d : δ}
    (hr : Reads R) (hn : Reads a) :
    Checks (fun x => ascending Prod.fst (R x) (a x, d) = true) := by
  obtain ⟨X, hX, hx⟩ := hr
  obtain ⟨F, hF, hf⟩ := hn.pair (Reads.const d)
  have hY := polyAppend (hX.comp polyAfterFrame) (hF.comp polyDelimit)
  let P (_ : List Bool) (u v : List Bool) :=
    decide (decodeNat (firstFrame u) < decodeNat (firstFrame v))
  have hP : IsPolyTime fun s => P (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt ((polyAfterFrame.comp polyFirstFrame).comp polyFirstFrame)
      ((polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame)
  refine ⟨_, polyAll2 (P := P) hP (polyConst []) hX hY, ?_⟩
  intro s x h
  have hy := MaximumLeafSpanningTree.decode_shift (hx h) (hf h)
  simp only [Function.comp_apply]
  rw [all2_decode (Q := fun u v : ℕ × δ => decide (u.1 < v.1)) (hx h) hy fun u v r t hu hv => by
    simp only [P, Option.some.inj (decode_pair_fields hu).1,
      Option.some.inj (decode_pair_fields hv).1]]
  rfl

theorem Checks.not {p : α → Prop} (hp : Checks p) : Checks (fun x => ¬ p x) := by
  classical
  obtain ⟨P, hP, h₁⟩ := hp
  refine ⟨_, polyNotB hP, fun h => ?_⟩
  simp only [Bool.not_eq_true', ← Bool.not_eq_true, h₁ h]

-- A check that is polynomial-time on encodings, sound, and met by a polynomially bounded
-- certificate for every yes-instance, puts the decision problem in NP.
theorem mem_NP_of_checks {L : DecisionProblem} {good : α → Prop} {check : α → β → Prop}
    (hα : PolyDecodable α) (hβ : PolyDecodable β) (q : Polynomial ℕ)
    (hL : ∀ x, L x = true ↔ ∃ i, bitDecode x = some i ∧ good i)
    (hpoly : Checks (fun z : α × β => check z.1 z.2))
    (hsound : ∀ i c, check i c → good i)
    (hcomplete : ∀ x i, bitDecode x = some i → good i →
      ∃ c, check i c ∧ (bitEncode c).length ≤ q.eval x.length) :
    L ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨P, hp, hP⟩ := hpoly
  let V (z : List Bool × List Bool) : Bool :=
    (bitDecode (α := α) z.1).isSome && (bitDecode (α := β) z.2).isSome && P (delimit z.1 ++ z.2)
  have hV : IsPolyTime V := by
    have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have h := combine Bool.and (combine Bool.and (hα _ hx) (hβ _ hw)) ((polyPack hx hw).comp hp)
    refine polyFromRaw h fun z => ?_
    obtain ⟨x, w⟩ := z
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode, V]
  refine ⟨q, V, hV, fun x => ?_⟩
  rw [hL]
  constructor
  · rintro ⟨i, hx, hg⟩
    obtain ⟨c, hc, hlen⟩ := hcomplete x i hx hg
    refine ⟨bitEncode c, hlen, ?_⟩
    simp only [V, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
    have hd : bitDecode (delimit x ++ bitEncode c) = some (i, c) := by
      simp [decode_delimit_append, hx]
    exact (hP hd).mpr hc
  · rintro ⟨w, -, hv⟩
    cases hx : bitDecode (α := α) x with
    | none => simp [V, hx] at hv
    | some i =>
      cases hw : bitDecode (α := β) w with
      | none => simp [V, hx, hw] at hv
      | some c =>
        simp only [V, hx, hw, Option.isSome_some, Bool.true_and] at hv
        have hd : bitDecode (delimit x ++ w) = some (i, c) := by
          simp [decode_delimit_append, hx, hw]
        exact ⟨i, rfl, hsound i c ((hP hd).mp hv)⟩

end MetaMathlibExt.Complexity.NPComplete.DecodedInputTests
