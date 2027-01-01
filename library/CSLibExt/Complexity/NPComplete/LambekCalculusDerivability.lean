/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.LambekCalculusDerivabilityDefs
import CSLibExt.Computability.Complexity.DenseSAT
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Nat.Pairing

/-!
# SAT reduces to Lambek calculus derivability

We encode the variables of a dense CNF by Lambek types that can be used at either polarity.
The clause layers follow M. Pentus, *Lambek calculus is NP-complete* (2003 report, §§2–3).
An additional layer lets a relational interpretation recover a single assignment for every clause.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability

open Cslib.Complexity.DenseSAT (Clause CNF)
open MetaMathlibExt.BitstringEncoding

section PolynomialEncoding

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
  (scan polyScan unframeBits unframeBits_encode polyBlocks)

private instance instSlotBitstringEncoding : BitstringEncoding (Option Bool) where
  encode
    | none => [false]
    | some b => [true, b]
  decode
    | [false] => some none
    | [true, b] => some (some b)
    | _ => none
  decode_encode := by rintro (_ | b) <;> rfl

-- The frame body omits the terminator so it can be emitted a slot at a time.
private def frameBody (bits : List Bool) : List Bool :=
  bits.flatMap fun b => [true, b]

private theorem delimit_eq_body (bits : List Bool) : delimit bits = frameBody bits ++ [false] := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    change true :: b :: delimit bits = true :: b :: (frameBody bits ++ [false])
    rw [ih]

private def readPair : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some false, false => (none, [false])
  | some false, true => (none, frameBody (bitEncode ([none] : Clause)))
  | some true, b => (none, frameBody (bitEncode ([some (!b)] : Clause)))

private def completeFrames : List Bool → List Bool := scan readPair (fun _ => [false]) none

private theorem completeFrames_prefix (w : List Bool) (cur : Clause) :
    ∃ tail : Clause, frameBody (bitEncode cur.reverse) ++ completeFrames w =
      bitEncode (Cslib.Complexity.DenseSAT.decodeAux w cur ++ [tail]) := by
  induction w, cur using Cslib.Complexity.DenseSAT.decodeAux.induct with
  | case1 w cur ih =>
    obtain ⟨tail, htail⟩ := ih
    refine ⟨tail, ?_⟩
    simp only [List.reverse_nil, PolyRaw.encode_nil, frameBody, List.flatMap_nil,
      List.nil_append] at htail
    have hd : completeFrames (false :: false :: w) = false :: completeFrames w := rfl
    rw [hd, htail, Cslib.Complexity.DenseSAT.decodeAux]
    simp [PolyRaw.encode_cons, delimit_eq_body, List.append_assoc]
  | case2 w cur ih =>
    obtain ⟨tail, htail⟩ := ih
    refine ⟨tail, ?_⟩
    have hd : completeFrames (false :: true :: w) =
        frameBody (bitEncode ([none] : Clause)) ++ completeFrames w := rfl
    simpa [hd, Cslib.Complexity.DenseSAT.decodeAux, frameBody, PolyRaw.encode_append,
      List.reverse_cons, List.append_assoc] using htail
  | case3 b w cur ih =>
    obtain ⟨tail, htail⟩ := ih
    refine ⟨tail, ?_⟩
    have hd : completeFrames (true :: b :: w) =
        frameBody (bitEncode ([some (!b)] : Clause)) ++ completeFrames w := rfl
    simpa [hd, Cslib.Complexity.DenseSAT.decodeAux, frameBody, PolyRaw.encode_append,
      List.reverse_cons, List.append_assoc] using htail
  | case4 w cur h₁ h₂ h₃ =>
    cases w with
    | nil => exact ⟨cur.reverse, by simp [completeFrames, scan, delimit_eq_body,
        PolyRaw.encode_cons, Cslib.Complexity.DenseSAT.decodeAux, PolyRaw.encode_nil]⟩
    | cons b w =>
      cases w with
      | nil => exact ⟨cur.reverse, by simp [completeFrames, scan, readPair, delimit_eq_body,
          PolyRaw.encode_cons, Cslib.Complexity.DenseSAT.decodeAux, PolyRaw.encode_nil]⟩
      | cons a w =>
        cases b <;> cases a
        · exact (h₁ w rfl).elim
        · exact (h₂ w rfl).elim
        · exact (h₃ false w rfl).elim
        · exact (h₃ true w rfl).elim

private def discardLast (cs : CNF) : CNF :=
  cs.zipIdx.flatMap fun (c, j) => if j + 1 < cs.length then [c] else []

private theorem discardLast_append (cs : CNF) (c : Clause) : discardLast (cs ++ [c]) = cs := by
  have hindex : ∀ (p : Clause × ℕ), p ∈ cs.zipIdx → p.2 < cs.length := by
    rintro ⟨c, j⟩ hj
    exact (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hj)).1
  unfold discardLast
  rw [List.zipIdx_append, List.flatMap_append]
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
    List.length_append, List.length_singleton, Nat.zero_add, lt_irrefl,
    ite_false, List.append_nil]
  calc
    _ = cs.zipIdx.flatMap (fun p => [p.1]) := by
      apply List.flatMap_congr
      intro p hp
      have hj := hindex p hp
      have hlt : p.2 + 1 < cs.length + 1 := by omega
      obtain ⟨_, _⟩ := p
      simp [hlt]
    _ = cs.zipIdx.map Prod.fst := by
      generalize cs.zipIdx = ps
      induction ps with
      | nil => rfl
      | cons p ps ih => simp [ih]
    _ = cs := by simp

private theorem polyDiscardLast : PolyRaw discardLast := by
  unfold discardLast
  apply PolyRaw.listFlatMapIdx PolyRaw.id
  have hl := (PolyRaw.fst (α := CNF) (β := Clause × ℕ)).comp PolyRaw.length
  have hj := (PolyRaw.snd (α := CNF) (β := Clause × ℕ)).comp
    (PolyRaw.snd (α := Clause) (β := ℕ))
  have hc := (PolyRaw.snd (α := CNF) (β := Clause × ℕ)).comp
    (PolyRaw.fst (α := Clause) (β := ℕ))
  apply (PolyRaw.ite (((hj.comp PolyRaw.succ).pair hl).comp PolyRaw.natLt)
    (PolyRaw.singleton hc) PolyRaw.nil).congr
  rintro ⟨cs, c, j⟩
  simp

private theorem polyDenseDecode : PolyRaw Cslib.Complexity.DenseSAT.decodeCNF := by
  obtain ⟨D, hD, hDe⟩ := polyDiscardLast
  refine ⟨fun w => D (completeFrames (unframeBits w)), ?_, ?_⟩
  · exact ((polyBlocks [] (fun b => [b]) (fun _ => [])).comp (polyScan readPair _ none)).comp hD
  · intro w
    obtain ⟨tail, htail⟩ := completeFrames_prefix w []
    have hh : completeFrames w = bitEncode (Cslib.Complexity.DenseSAT.decodeCNF w ++ [tail]) := by
      simpa [Cslib.Complexity.DenseSAT.decodeCNF, frameBody, PolyRaw.encode_nil] using htail
    change D (completeFrames (unframeBits (bitEncode w))) = _
    rw [unframeBits_encode, hh, hDe, discardLast_append]

end PolynomialEncoding

/-- A distinct primitive type for each clause boundary and variable boundary. -/
private def marker (r i : ℕ) : LType := .prim (2 * Nat.pair r i)

/-- The selected occurrence of the literal allows the product to leave the division. -/
private def layer (hit : Bool) (p q A : LType) : LType :=
  if hit then .mul (.under p A) q else .under p (.mul A q)

private theorem layerToUnder {p q A B : LType} (hit : Bool) (h : Derivable [A] B) :
    Derivable [layer hit p q A] (.under p (.mul B q)) := by
  have hB : Derivable [A, q] (.mul B q) := .rightMul h (.ax q)
  cases hit
  · apply Derivable.rightUnder (by simp)
    exact Derivable.leftUnder (Γ := []) (Δ := []) (.ax p)
      (Derivable.leftMul (Γ := []) (Δ := []) hB)
  · have h' : Derivable [p, .under p A, q] (.mul B q) :=
      Derivable.leftUnder (Γ := []) (Δ := [q]) (.ax p) hB
    apply Derivable.leftMul (Γ := []) (Δ := [])
    exact Derivable.rightUnder (by simp) h'

private theorem wrapLayer {r i : ℕ} {hit : Bool} {A C : LType} {Γ Δ : List LType}
    (h : Derivable (Γ ++ A :: marker r (i + 1) :: Δ) C) :
    Derivable (Γ ++ marker r i :: layer hit (marker r i) (marker r (i + 1)) A :: Δ) C := by
  have h' := Derivable.leftUnder (Γ := Γ) (Δ := Δ)
    (Φ := [marker r i]) (.ax _) (Derivable.leftMul h)
  simpa [List.append_assoc] using Derivable.cut (Γ := Γ ++ [marker r i]) (Δ := Δ)
    (layerToUnder hit (.ax A)) (by simpa [List.append_assoc] using h')

/-- Add one clause layer to each of a consecutive list of variables. -/
private def addLayer (r : ℕ) : ℕ → List (LType × Bool) → List LType
  | _, [] => []
  | i, (A, hit) :: xs =>
    layer hit (marker r i) (marker r (i + 1)) A :: addLayer r (i + 1) xs

private theorem carryMarker (r : ℕ) (xs : List (LType × Bool)) {i : ℕ}
    {Γ Δ : List LType} {C : LType}
    (h : Derivable (Γ ++ xs.map Prod.fst ++ marker r (i + xs.length) :: Δ) C) :
    Derivable (Γ ++ marker r i :: addLayer r i xs ++ Δ) C := by
  induction xs generalizing i Γ with
  | nil => simpa [addLayer] using h
  | cons x xs ih =>
    obtain ⟨A, hit⟩ := x
    have hn : i + ((A, hit) :: xs).length = i + 1 + xs.length := by
      simp only [List.length_cons]
      omega
    rw [hn] at h
    have h' := ih (i := i + 1) (Γ := Γ ++ [A]) (by simpa [List.append_assoc] using h)
    simpa [addLayer] using wrapLayer (hit := hit) (Γ := Γ)
      (Δ := addLayer r (i + 1) xs ++ Δ) (by simpa using h')

private theorem addLayer_append (r i : ℕ) (xs ys : List (LType × Bool)) :
    addLayer r i (xs ++ ys) = addLayer r i xs ++ addLayer r (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [addLayer]
  | cons x xs ih =>
    rcases x with ⟨A, hit⟩
    simp only [List.cons_append, addLayer, ih, List.length_cons]
    rw [show i + 1 + xs.length = i + (xs.length + 1) by omega]

private theorem liftSequent {r i : ℕ} {xs ys : List (LType × Bool)} {A C : LType}
    (h : Derivable ((xs ++ (A, true) :: ys).map Prod.fst) C) :
    Derivable (addLayer r i (xs ++ (A, true) :: ys))
      (.mul (.under (marker r i) C) (marker r (i + (xs ++ (A, true) :: ys).length))) := by
  let k := i + xs.length
  let m := k + 1 + ys.length
  let D := LType.under (marker r i) C
  have h₀ : Derivable (xs.map Prod.fst ++ A :: ys.map Prod.fst) C := by simpa using h
  have h₁ := Derivable.leftUnder (Γ := xs.map Prod.fst) (Δ := ys.map Prod.fst)
    (Φ := [marker r k]) (.ax _) h₀
  have h₂ : Derivable
      (marker r i :: addLayer r i xs ++ .under (marker r k) A :: ys.map Prod.fst) C :=
    carryMarker r xs (i := i) (Γ := [])
      (Δ := .under (marker r k) A :: ys.map Prod.fst) (by simpa [k] using h₁)
  have h₃ : Derivable (addLayer r i xs ++ .under (marker r k) A :: ys.map Prod.fst) D :=
    .rightUnder (by simp) h₂
  have h₄ := Derivable.rightMul h₃ (.ax (marker r m))
  have h₅ := carryMarker r ys (i := k + 1)
    (Γ := addLayer r i xs ++ [.under (marker r k) A]) (Δ := []) (C := .mul D (marker r m))
    (by simpa [m] using h₄)
  have h₆ := Derivable.leftMul (Γ := addLayer r i xs) (Δ := addLayer r (k + 1) ys)
    (A := .under (marker r k) A) (B := marker r (k + 1)) (by simpa using h₅)
  have hm : m = i + (xs ++ (A, true) :: ys).length := by
    simp only [m, k, List.length_append, List.length_cons]
    omega
  rw [← hm]
  simpa [addLayer_append, addLayer, layer, k, D] using h₆

private def baseChain : ℕ → ℕ → List LType
  | _, 0 => []
  | i, n + 1 => .under (marker 0 i) (marker 0 (i + 1)) :: baseChain (i + 1) n

private theorem baseChain_apply (i n : ℕ) :
    Derivable (marker 0 i :: baseChain i n) (marker 0 (i + n)) := by
  induction n generalizing i with
  | zero => simpa [baseChain] using Derivable.ax (marker 0 i)
  | succ n ih =>
    have h := Derivable.leftUnder (Γ := []) (Δ := baseChain (i + 1) n)
      (Φ := [marker 0 i]) (.ax _) (ih (i + 1))
    simpa [baseChain, Nat.add_assoc, Nat.add_comm 1 n] using h

private def goalType (n : ℕ) : ℕ → LType
  | 0 => .under (marker 0 0) (marker 0 n)
  | r + 1 => .mul (.under (marker (r + 1) 0) (goalType n r)) (marker (r + 1) n)

private def hits (c : Clause) (i : ℕ) (t : Bool) : Bool :=
  c[i]? == some (some t)

private def choiceType (i : ℕ) (t : Bool) : CNF → LType
  | [] => .under (marker 0 i) (marker 0 (i + 1))
  | c :: cs =>
    layer (hits c i t) (marker (cs.length + 1) i) (marker (cs.length + 1) (i + 1))
      (choiceType i t cs)

private def commonType (i : ℕ) : ℕ → LType
  | 0 => .under (marker 0 i) (marker 0 (i + 1))
  | r + 1 => .under (marker (r + 1) i) (.mul (commonType i r) (marker (r + 1) (i + 1)))

private theorem choiceType_common (i : ℕ) (t : Bool) (cs : CNF) :
    Derivable [choiceType i t cs] (commonType i cs.length) := by
  induction cs with
  | nil => exact .ax _
  | cons c cs ih => exact layerToUnder (hits c i t) ih

private def selectType (A B H : LType) : LType :=
  .mul (.mul (.over A H) H) (.under H B)

private theorem selectType_under {A B H : LType} (h : Derivable [A] H) :
    Derivable [selectType A B H] B := by
  apply Derivable.leftMul (Γ := []) (Δ := [])
  apply Derivable.leftMul (Γ := []) (Δ := [.under H B])
  exact Derivable.leftOver (Γ := []) (Δ := [.under H B]) (.ax H)
    (Derivable.leftUnder (Γ := []) (Δ := []) h (.ax B))

private theorem selectType_over {A B H : LType} (h : Derivable [B] H) :
    Derivable [selectType A B H] A := by
  apply Derivable.leftMul (Γ := []) (Δ := [])
  apply Derivable.leftMul (Γ := []) (Δ := [.under H B])
  exact Derivable.leftOver (Γ := []) (Δ := [])
    (Derivable.leftUnder (Γ := []) (Δ := []) (.ax H) h) (.ax A)

private theorem changeContext {Γ Δ : List LType} {C : LType} (h : List.Forall₂
    (fun A B => Derivable [A] B) Γ Δ) (d : Derivable Δ C) : Derivable Γ C := by
  suffices aux : ∀ pre, Derivable (pre ++ Δ) C → Derivable (pre ++ Γ) C by
    exact aux [] d
  clear d
  induction h with
  | nil => exact fun _ h => h
  | @cons A B Γ Δ hAB _ ih =>
    intro pre d
    have hd := ih (pre ++ [B]) (by simpa [List.append_assoc] using d)
    simpa using Derivable.cut (Γ := pre) (Δ := Γ) hAB
      (by simpa [List.append_assoc] using hd)

private def choices (cs : CNF) (assignment : ℕ → Bool) (i : ℕ) : ℕ → List LType
  | 0 => []
  | n + 1 =>
    choiceType i (assignment i) cs :: choices cs assignment (i + 1) n

private def clauseChoices (c : Clause) (cs : CNF) (assignment : ℕ → Bool) (i : ℕ) :
    ℕ → List (LType × Bool)
  | 0 => []
  | n + 1 =>
    (choiceType i (assignment i) cs, hits c i (assignment i)) ::
      clauseChoices c cs assignment (i + 1) n

private theorem choices_nil (assignment : ℕ → Bool) (i n : ℕ) :
    choices [] assignment i n = baseChain i n := by
  induction n generalizing i <;> simp [choices, baseChain, choiceType, *]

private theorem clauseChoices_fst (c : Clause) (cs : CNF) (assignment : ℕ → Bool) (i n : ℕ) :
    (clauseChoices c cs assignment i n).map Prod.fst = choices cs assignment i n := by
  induction n generalizing i <;> simp [clauseChoices, choices, *]

private theorem clauseChoices_length (c : Clause) (cs : CNF) (assignment : ℕ → Bool) (i n : ℕ) :
    (clauseChoices c cs assignment i n).length = n := by
  induction n generalizing i <;> simp [clauseChoices, *]

private theorem choices_cons (c : Clause) (cs : CNF) (assignment : ℕ → Bool) (i n : ℕ) :
    choices (c :: cs) assignment i n =
      addLayer (cs.length + 1) i (clauseChoices c cs assignment i n) := by
  induction n generalizing i <;> simp [choices, clauseChoices, addLayer, choiceType, *]

private theorem clauseChoices_hit {c : Clause} {cs : CNF} {assignment : ℕ → Bool}
    {i n j : ℕ} (hij : i ≤ j) (hjn : j < i + n) (hit : hits c j (assignment j) = true) :
    (choiceType j (assignment j) cs, true) ∈ clauseChoices c cs assignment i n := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases h : i = j
    · subst i
      simp [clauseChoices, hit]
    · exact List.mem_cons_of_mem _ (ih (i := i + 1) (by omega) (by omega))

private theorem choices_derivable {cs : CNF} {n : ℕ} (hn : n ≠ 0) (assignment : ℕ → Bool)
    (h : ∀ c ∈ cs, ∃ j < n, hits c j (assignment j) = true) :
    Derivable (choices cs assignment 0 n) (goalType n cs.length) := by
  induction cs with
  | nil =>
    rw [choices_nil]
    apply Derivable.rightUnder
    · cases n <;> simp_all [baseChain]
    · simpa using baseChain_apply 0 n
  | cons c cs ih =>
    obtain ⟨j, hj, hyes⟩ := h c (by simp)
    have hm := clauseChoices_hit (cs := cs) (i := 0) (Nat.zero_le j) (by simpa using hj) hyes
    obtain ⟨xs, ys, hs⟩ := List.append_of_mem hm
    have hprev := ih (fun C hC => h C (List.mem_cons_of_mem _ hC))
    have hlen := congrArg List.length hs
    rw [clauseChoices_length] at hlen
    rw [← clauseChoices_fst c] at hprev
    rw [hs] at hprev
    rw [choices_cons, hs]
    simpa [goalType, ← hlen] using liftSequent (r := cs.length + 1) (i := 0) hprev

-- The extra row has a hit at variable zero for either choice of its truth value.
private def tagged (t : Bool) (cs : CNF) : CNF := [some t] :: cs

private def switch (cs : CNF) (i : ℕ) : LType :=
  selectType (choiceType i true (tagged true cs)) (choiceType i false (tagged false cs))
    (commonType i (cs.length + 1))

private def switches (cs : CNF) (i : ℕ) : ℕ → List LType
  | 0 => []
  | n + 1 => switch cs i :: switches cs (i + 1) n

private theorem switches_choose (cs : CNF) (v : ℕ → Bool) (i n : ℕ) :
    List.Forall₂ (fun A B => Derivable [A] B) (switches cs i n)
      (choices (tagged (v 0) cs) v i n) := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih =>
    refine .cons ?_ (ih (i + 1))
    have he : choiceType i (v i) (tagged (v 0) cs) = choiceType i (v i) (tagged (v i) cs) := by
      cases i with
      | zero => rfl
      | succ j => simp [tagged, choiceType, hits]
    rw [he]
    cases hv : v i
    · exact selectType_under (choiceType_common i true (tagged true cs))
    · exact selectType_over (choiceType_common i false (tagged false cs))

private theorem switches_derivable {cs : CNF} {n : ℕ} (hn : n ≠ 0) (a : ℕ → Bool)
    (h : ∀ c ∈ cs, ∃ j < n, hits c j (a j) = true) :
    Derivable (switches cs 0 n) (goalType n (cs.length + 1)) := by
  apply changeContext (switches_choose cs a 0 n)
  apply choices_derivable (cs := tagged (a 0) cs) hn a
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hmem
  · exact ⟨0, by omega, by simp [hits]⟩
  · exact h c hmem

/-! ### Relational interpretation -/

private abbrev Rel (S : Type) := S → S → Prop

private def relType {S : Type} (atoms : ℕ → Rel S) : LType → Rel S
  | .prim k => atoms k
  | .mul A B => fun x y => ∃ z, relType atoms A x z ∧ relType atoms B z y
  | .over B A => fun x y => ∀ z, relType atoms A y z → relType atoms B x z
  | .under A B => fun x y => ∀ z, relType atoms A z x → relType atoms B z y

private def relWord {S : Type} (atoms : ℕ → Rel S) : List LType → Rel S
  | [] => Eq
  | A :: Γ => fun x y => ∃ z, relType atoms A x z ∧ relWord atoms Γ z y

private theorem relWord_append {S : Type} (atoms : ℕ → Rel S) (Γ Δ : List LType) (x y : S) :
    relWord atoms (Γ ++ Δ) x y ↔ ∃ z, relWord atoms Γ x z ∧ relWord atoms Δ z y := by
  induction Γ generalizing x with
  | nil => simp [relWord]
  | cons A Γ ih =>
    change (∃ z, relType atoms A x z ∧ relWord atoms (Γ ++ Δ) z y) ↔ _
    simp only [ih, relWord]
    constructor
    · rintro ⟨a, ha, b, hb, hd⟩
      exact ⟨b, ⟨a, ha, hb⟩, hd⟩
    · rintro ⟨b, ⟨a, ha, hb⟩, hd⟩
      exact ⟨a, ha, b, hb, hd⟩

private theorem rel_sound {S : Type} (atoms : ℕ → Rel S) {Γ : List LType} {A : LType}
    (d : Derivable Γ A) : ∀ x y, relWord atoms Γ x y → relType atoms A x y := by
  induction d with
  | ax A => rintro x y ⟨z, h, rfl⟩; exact h
  | cut _ _ h₁ h₂ =>
    intro x y h
    obtain ⟨z, hz, hd⟩ := (relWord_append ..).mp h
    obtain ⟨w, hw, hf⟩ := (relWord_append ..).mp hz
    exact h₂ _ _ ((relWord_append ..).mpr ⟨w, hw, z, h₁ _ _ hf, hd⟩)
  | rightOver _ _ ih =>
    intro x y h z ha
    exact ih _ _ ((relWord_append ..).mpr ⟨y, h, z, ha, rfl⟩)
  | leftOver _ _ h₁ h₂ =>
    intro x y h
    obtain ⟨u, hu, hd⟩ := (relWord_append ..).mp h
    obtain ⟨v, hv, w, hfun, hw⟩ := (relWord_append ..).mp hu
    exact h₂ _ _ ((relWord_append ..).mpr ⟨v, hv, u, hfun _ (h₁ _ _ hw), hd⟩)
  | rightUnder _ _ ih =>
    intro x y h z ha
    exact ih _ _ ⟨x, ha, h⟩
  | leftUnder _ _ h₁ h₂ =>
    intro x y h
    obtain ⟨w, hw, z, hfun, hd⟩ := (relWord_append ..).mp h
    obtain ⟨v, hv, hf⟩ := (relWord_append ..).mp hw
    exact h₂ _ _ ((relWord_append ..).mpr ⟨v, hv, z, hfun _ (h₁ _ _ hf), hd⟩)
  | rightMul _ _ h₁ h₂ =>
    intro x y h
    obtain ⟨z, hz, hw⟩ := (relWord_append ..).mp h
    exact ⟨z, h₁ _ _ hz, h₂ _ _ hw⟩
  | leftMul _ ih =>
    intro x y h
    obtain ⟨z, hz, w, ⟨v, hv, hw⟩, hd⟩ := (relWord_append ..).mp h
    exact ih _ _ ((relWord_append ..).mpr ⟨z, hz, v, hv, w, hw, hd⟩)

-- The first component records a variable assignment. The second carries one test bit per clause.
private abbrev World := (ℕ → Bool) × (ℕ → Bool)

private def origin : World := (fun _ => false, fun _ => false)

private def satisfied (c : Clause) (i : ℕ) (a : ℕ → Bool) : Prop :=
  ∃ j < i, hits c j (a j) = true

private def varies (k : ℕ) (x y : World) : Prop :=
  x.1 = y.1 ∧ ∀ j, j ≠ k → x.2 j = y.2 j

private theorem varies_self (k : ℕ) (x : World) : varies k x x := ⟨rfl, fun _ _ => rfl⟩

private def setBit (x : World) (k : ℕ) (b : Bool) : World :=
  (x.1, fun j => if j = k then b else x.2 j)

private theorem varies_set (x : World) (k : ℕ) (b : Bool) : varies k (setBit x k b) x :=
  ⟨rfl, fun j hj => by simp [setBit, hj]⟩

private def baseRel (rows : ℕ → Clause) (m i : ℕ) (x y : World) : Prop :=
  ∀ r < m, ¬ satisfied (rows r) i y.1 → x.2 r = y.2 r

-- An ordinary marker allows one test bit to vary. The outer marker sends every world to origin.
private def markerRel (rows : ℕ → Clause) (m : ℕ) : ℕ → ℕ → Rel World
  | 0, i => baseRel rows m i
  | r + 1, _ => if r = m then fun _ y => y = origin else varies r

private def valuation (rows : ℕ → Clause) (m : ℕ) (k : ℕ) : Rel World :=
  markerRel rows m (Nat.unpair (k / 2)).1 (Nat.unpair (k / 2)).2

private theorem interp_marker (rows : ℕ → Clause) (m r i : ℕ) :
    relType (valuation rows m) (marker r i) = markerRel rows m r i := by
  simp [marker, relType, valuation, Nat.mul_comm 2]

private def indexed (rows : ℕ → Clause) (cs : CNF) : Prop :=
  ∀ (pre : CNF) (c : Clause) (tail : CNF), cs = pre ++ c :: tail → rows tail.length = c

private def clauseRows (cs : CNF) (k : ℕ) : Clause := cs.reverse[k]?.getD []

private theorem indexed_rows (cs : CNF) : indexed (clauseRows cs) cs := by
  rintro pre c tail rfl
  simp [clauseRows, List.reverse_append, List.reverse_cons, List.append_assoc]

-- At each level only the test bits of the remaining, unsatisfied rows have to agree.
private theorem choice_rel (rows : ℕ → Clause) (m i : ℕ) (t : Bool) (cs : CNF)
    (hcs : indexed rows cs) (hlen : cs.length ≤ m) (x y : World)
    (hp : ∀ j < i, x.1 j = y.1 j) (ht : y.1 i = t)
    (hq : ∀ r, cs.length ≤ r → r < m → ¬ satisfied (rows r) (i + 1) y.1 → x.2 r = y.2 r) :
    relType (valuation rows m) (choiceType i t cs) x y := by
  induction cs generalizing x y with
  | nil =>
    change ∀ z, relType _ (marker 0 i) z x → relType _ (marker 0 (i + 1)) z y
    simp only [interp_marker, markerRel]
    intro z hz r hr hmiss
    have hm : ¬ satisfied (rows r) i x.1 := by
      rintro ⟨j, hj, hh⟩
      exact hmiss ⟨j, by omega, hp j hj ▸ hh⟩
    exact (hz r hr hm).trans (hq r (Nat.zero_le _) hr hmiss)
  | cons c cs ih =>
    have hi : indexed rows cs := fun pre d tail h => hcs (c :: pre) d tail (congrArg (c :: ·) h)
    have hr := hcs [] c cs rfl
    simp only [List.length_cons] at hlen
    have hk : cs.length ≠ m := by omega
    have hl : cs.length ≤ m := by omega
    have step := ih hi hl
    cases hhit : hits c i t with
    | false =>
      simp only [choiceType, hhit, layer, Bool.false_eq_true, ite_false]
      change ∀ u, relType _ (marker _ _) u x → ∃ v, relType _ _ u v ∧ relType _ (marker _ _) v y
      simp only [interp_marker, markerRel, hk, ite_false]
      intro u hu
      let v := setBit y cs.length (u.2 cs.length)
      refine ⟨v, step u v (fun j hj => (congrFun hu.1 j).trans (hp j hj)) ht ?_,
        varies_set ..⟩
      intro r hle hlt hmiss
      by_cases he : r = cs.length
      · simp [v, setBit, he]
      · have hh := hq r (by simp; omega) hlt hmiss
        simpa [v, setBit, he] using (hu.2 r he).trans hh
    | true =>
      simp only [choiceType, hhit, layer, ite_true]
      change ∃ v, (∀ u, relType _ (marker _ _) u x → relType _ _ u v) ∧
        relType _ (marker _ _) v y
      simp only [interp_marker, markerRel, hk, ite_false]
      refine ⟨y, ?_, varies_self ..⟩
      intro u hu
      apply step u y (fun j hj => (congrFun hu.1 j).trans (hp j hj)) ht
      intro r hle hlt hmiss
      by_cases he : r = cs.length
      · subst r
        exact (hmiss ⟨i, by omega, by simpa [hr, ht] using hhit⟩).elim
      · exact (hu.2 r he).trans (hq r (by simp; omega) hlt hmiss)

-- A missed row requires matching test bits at the base. Its product then exposes a contradiction.
private theorem goal_rel (rows : ℕ → Clause) (m n k : ℕ) (hk : k ≤ m) (x y : World)
    (h : relType (valuation rows m) (goalType n k) x y) (r : ℕ) (hr : r < m)
    (hm : ¬ satisfied (rows r) n y.1) : k ≤ r ∧ x.2 r = y.2 r := by
  induction k generalizing x y with
  | zero =>
    change (∀ z, relType _ (marker 0 0) z x → relType _ (marker 0 n) z y) at h
    simp only [interp_marker, markerRel] at h
    exact ⟨Nat.zero_le _, h x (fun _ _ _ => rfl) r hr hm⟩
  | succ k ih =>
    change (∃ v, (∀ u, relType _ (marker (k + 1) 0) u x → relType _ _ u v) ∧
      relType _ (marker (k + 1) n) v y) at h
    have hne : k ≠ m := by omega
    simp only [interp_marker, markerRel, hne, ite_false] at h
    obtain ⟨v, hall, hv⟩ := h
    have hmiss : ¬ satisfied (rows r) n v.1 := hv.1 ▸ hm
    obtain ⟨hle, he⟩ := ih (by omega) x v (hall x (varies_self ..)) hmiss
    by_cases heq : r = k
    · subst r
      have bad := (ih (by omega) (setBit x k (!v.2 k)) v
        (hall _ (varies_set ..)) hmiss).2
      simp [setBit] at bad
    · exact ⟨by omega, he.trans (hv.2 r heq)⟩

private theorem tagged_rel (cs : CNF) (i : ℕ) (t : Bool) (x : World) :
    relType (valuation (clauseRows cs) cs.length) (choiceType i t (tagged t cs)) x origin := by
  have step := choice_rel (clauseRows cs) cs.length i t cs (indexed_rows cs) le_rfl
  cases i with
  | zero =>
    change relType _ (layer (hits [some t] 0 t) _ _ _) x origin
    have hh : hits [some t] 0 t = true := by simp [hits]
    rw [hh]
    change ∃ v, (∀ u, relType _ (marker _ _) u x → relType _ _ u v) ∧
      relType _ (marker _ _) v origin
    simp only [interp_marker, markerRel]
    refine ⟨((fun _ => t), origin.2), ?_, rfl⟩
    intro u _
    exact step u _ (by omega) rfl (by intros; omega)
  | succ j =>
    change relType _ (layer (hits [some t] (j + 1) t) _ _ _) x origin
    have hh : hits [some t] (j + 1) t = false := by simp [hits]
    rw [hh]
    change ∀ u, relType _ (marker _ _) u x → ∃ v, relType _ _ u v ∧ relType _ (marker _ _) v origin
    simp only [interp_marker, markerRel]
    intro u _
    let v : World := (fun k => if k = j + 1 then t else u.1 k, origin.2)
    refine ⟨v, step u v (fun k hk => by simp [v, Nat.ne_of_lt hk]) (by simp [v]) ?_, rfl⟩
    intros
    omega

private theorem switch_rel (cs : CNF) (i : ℕ) :
    relType (valuation (clauseRows cs) cs.length) (switch cs i) origin origin := by
  let ρ := valuation (clauseRows cs) cs.length
  have common : relType ρ (commonType i (cs.length + 1)) origin origin :=
    rel_sound ρ (choiceType_common i true (tagged true cs)) _ _ ⟨origin, tagged_rel .., rfl⟩
  have endsAt (z : World) (h : relType ρ (commonType i (cs.length + 1)) origin z) : z = origin := by
    change (∀ u, relType ρ (marker _ _) u origin → ∃ v, relType ρ _ u v ∧
      relType ρ (marker _ _) v z) at h
    simp only [ρ, interp_marker, markerRel] at h
    exact (h origin rfl).choose_spec.2
  refine ⟨origin, ⟨origin, ?_, common⟩, ?_⟩
  · intro z hz
    rw [endsAt z hz]
    exact tagged_rel ..
  · intro z _
    exact tagged_rel ..

private theorem switches_rel (cs : CNF) (i n : ℕ) :
    relWord (valuation (clauseRows cs) cs.length) (switches cs i n) origin origin := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact ⟨origin, switch_rel cs i, ih (i + 1)⟩

private theorem extract_assignment (cs : CNF) (n : ℕ)
    (hd : Derivable (switches cs 0 n) (goalType n (cs.length + 1))) :
    ∃ a : ℕ → Bool, ∀ c ∈ cs, satisfied c n a := by
  let rows := clauseRows cs
  have h := rel_sound (valuation rows cs.length) hd _ _ (switches_rel cs 0 n)
  change (∃ v, (∀ u, relType _ (marker _ _) u origin → relType _ (goalType n cs.length) u v) ∧
    relType _ (marker _ _) v origin) at h
  simp only [interp_marker, markerRel] at h
  obtain ⟨v, hall, _⟩ := h
  refine ⟨v.1, fun c hc => ?_⟩
  obtain ⟨pre, tail, he⟩ := List.append_of_mem hc
  have hr : tail.length < cs.length := by rw [he]; simp; omega
  have hc' : rows tail.length = c := indexed_rows cs pre c tail he
  by_contra hmiss
  have hh := (goal_rel rows cs.length n cs.length le_rfl origin v (hall origin rfl) tail.length hr
    (hc' ▸ hmiss)).1
  omega

/-- Postfix tokens for a Lambek type. -/
private def postfixTokens (A : LType) : List ℕ :=
  match A with
  | .prim k => [k + 3]
  | .mul X Y => postfixTokens X ++ postfixTokens Y ++ [0]
  | .over X Y => postfixTokens X ++ postfixTokens Y ++ [1]
  | .under X Y => postfixTokens X ++ postfixTokens Y ++ [2]

private theorem parse_postfix (A : LType) (rest : List ℕ) (stack : List LType) :
    parse (postfixTokens A ++ rest) stack = parse rest (A :: stack) := by
  induction A generalizing rest stack with
  | prim k => rfl
  | mul X Y hx hy =>
    simp only [postfixTokens, List.append_assoc, List.singleton_append, hx, hy, parse]
  | over X Y hx hy =>
    simp only [postfixTokens, List.append_assoc, List.singleton_append, hx, hy, parse]
  | under X Y hx hy =>
    simp only [postfixTokens, List.append_assoc, List.singleton_append, hx, hy, parse]

@[simp] private theorem parse_postfix_nil (A : LType) : parse (postfixTokens A) [] = some A := by
  simpa [parse] using parse_postfix A [] []

@[simp] private theorem parse_postfix_context (Γ : List LType) :
    (Γ.map postfixTokens).mapM (fun ts => parse ts []) = some Γ := by
  induction Γ <;> simp_all

private theorem decision_postfix (Γ : List LType) (A : LType) :
    lambekCalculusDerivabilityDec (bitEncode
      ((Γ.map postfixTokens, postfixTokens A) : LambekCalculusDerivabilityInstance)) = true ↔
    Derivable Γ A := by
  simp only [lambekCalculusDerivabilityDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨_, Δ, B, hΔ, hB, hd⟩
    have eΔ := Option.some.inj ((parse_postfix_context Γ).symm.trans hΔ)
    have eB := Option.some.inj ((parse_postfix_nil A).symm.trans hB)
    simpa [← eΔ, ← eB] using hd
  · intro hd
    exact ⟨by simp [WellFormed], Γ, A, parse_postfix_context Γ, parse_postfix_nil A, hd⟩

private def denseReduction (w : List Bool) : List Bool :=
  let cs := Cslib.Complexity.DenseSAT.decodeCNF w
  let n := w.length + 1
  bitEncode ((switches cs 0 n).map postfixTokens, postfixTokens (goalType n (cs.length + 1)))

private theorem denseReduction_complete {w : List Bool}
    (h : Cslib.Complexity.DenseSAT.SAT w) : lambekCalculusDerivabilityDec (denseReduction w) =
      true := by
  obtain ⟨bits, hbits⟩ := h
  apply (decision_postfix _ _).mpr
  apply switches_derivable (Nat.succ_ne_zero _) (fun i => bits[i]?.getD false)
  intro c hc
  obtain ⟨j, b, hslot, hbit⟩ := hbits c hc
  have hlen := Cslib.Complexity.DenseSAT.length_le_of_mem_decodeAux w [] c hc
  have hj := (List.getElem?_eq_some_iff.mp hslot).1
  refine ⟨j, by simp at hlen; omega, ?_⟩
  simp [hits, hbit, hslot]

private theorem denseReduction_sound {w : List Bool}
    (h : lambekCalculusDerivabilityDec (denseReduction w) = true) :
    Cslib.Complexity.DenseSAT.SAT w := by
  obtain ⟨a, ha⟩ := extract_assignment _ _ ((decision_postfix _ _).mp h)
  refine ⟨(List.range (w.length + 1)).map a, fun c hc => ?_⟩
  obtain ⟨j, hj, hhit⟩ := ha c hc
  refine ⟨j, a j, by simpa [hits] using hhit, ?_⟩
  simp [hj]

section Assembly

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory

private theorem polyReverse {α : Type} [BitstringEncoding α] :
    PolyRaw (List.reverse : List α → List α) := by
  have hfold (l c : List α) : l.foldl (fun acc a => a :: acc) c = l.reverse ++ c := by
    induction l generalizing c with
    | nil => rfl
    | cons a l ih => simp [ih, List.reverse_cons, List.append_assoc]
  have hlen (l : List α) : (bitEncode l.reverse).length = (bitEncode l).length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp [List.reverse_cons, PolyRaw.encode_append, PolyRaw.encode_cons, ih, PolyRaw.encode_nil]
      omega
  have hf := PolyRaw.cons (PolyRaw.snd (α := List α) (β := α)) PolyRaw.fst
  have h := PolyRaw.foldl hf Polynomial.X (by
    intro c l
    change (bitEncode (l.foldl (fun acc a => a :: acc) c)).length ≤ _
    rw [hfold, PolyRaw.encode_append, PolyRaw.encode_pair]
    simp [hlen]
    omega)
  exact ((PolyRaw.nil.pair PolyRaw.id).comp h).congr fun l => by
    simp [hfold]

private def atomToken (r i : ℕ) : ℕ := 2 * Nat.pair r i + 3

private theorem polyAtomToken {α : Type} [BitstringEncoding α] {r i : α → ℕ}
    (hr : PolyRaw r) (hi : PolyRaw i) : PolyRaw (fun x => atomToken (r x) (i x)) := by
  have hpair := PolyRaw.ite ((hr.pair hi).comp PolyRaw.natLt)
    ((hi.natMul hi).natAdd hr) (((hr.natMul hr).natAdd hr).natAdd hi)
  refine ((PolyRaw.const 2).natMul hpair |>.natAdd (PolyRaw.const 3)).congr fun x => ?_
  simp [atomToken, Nat.pair]

private theorem polySingletonSlot (b : Bool) :
    PolyRaw (fun c : Clause => c == [some b]) := by
  have hpair := StreamScan.polyPair polyId
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (bitEncode ([some b] : Clause)))
  have heq := hpair.comp MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP.polyListEq
  refine ⟨fun w => [decide (w = bitEncode ([some b] : Clause))], polyBit heq, fun c => ?_⟩
  have he : bitEncode c = bitEncode ([some b] : Clause) ↔ c = [some b] := by
    constructor
    · intro hh
      have := congrArg (bitDecode (α := Clause)) hh
      simpa using this
    · exact congrArg bitEncode
  simp only [he, PolyRaw.encode_bool, List.cons.injEq, and_true]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem polyHits {α : Type} [BitstringEncoding α] {c : α → Clause} {i : α → ℕ}
    (hc : PolyRaw c) (hi : PolyRaw i) (b : Bool) :
    PolyRaw (fun x => hits (c x) (i x) b) := by
  refine (((hc.pair hi).comp PolyRaw.dropTakeOne).comp (polySingletonSlot b)).congr fun x => ?_
  cases e : (c x)[i x]? with
  | none =>
    have hj : (c x).length ≤ i x := by
      by_contra! h
      simp [List.getElem?_eq_getElem h] at e
    simp [hits, e, List.drop_eq_nil_of_le hj]
  | some t =>
    obtain ⟨hj, he⟩ := List.getElem?_eq_some_iff.mp e
    rw [List.drop_eq_getElem_cons hj]
    simp [hits, e, he]

-- Each clause contributes two token lists surrounding the previously constructed type.
private abbrev Pieces := List ℕ × List ℕ

private def assemble (core : List ℕ) (pieces : List Pieces) : List ℕ :=
  pieces.foldl (fun acc p => p.1 ++ acc ++ p.2) core

private theorem assemble_length (core : List ℕ) (pieces : List Pieces) :
    (bitEncode (assemble core pieces)).length ≤
      (bitEncode core).length + (bitEncode pieces).length := by
  induction pieces generalizing core with
  | nil => simp [assemble]
  | cons p ps ih =>
    have h := ih (p.1 ++ core ++ p.2)
    simp only [PolyRaw.encode_append, PolyRaw.encode_cons, PolyRaw.encode_prod,
      List.length_append, length_delimit] at h ⊢
    change (bitEncode (assemble (p.1 ++ core ++ p.2) ps)).length ≤ _
    omega

private theorem polyAssemble : PolyRaw (fun p : List ℕ × List Pieces => assemble p.1 p.2) := by
  have hstep : PolyRaw (fun p : List ℕ × Pieces => (p.2.1 ++ p.1) ++ p.2.2) :=
    (PolyRaw.snd_fst.append PolyRaw.fst).append PolyRaw.snd_snd
  apply PolyRaw.foldl hstep Polynomial.X
  intro c ps
  have h := assemble_length c ps
  change (bitEncode (assemble c ps)).length ≤ Polynomial.eval _ Polynomial.X
  rw [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
  omega

private def baseTokens (i j : ℕ) : List ℕ := [atomToken 0 i, atomToken 0 j, 2]

private theorem polyBaseTokens {α : Type} [BitstringEncoding α] {i j : α → ℕ}
    (hi : PolyRaw i) (hj : PolyRaw j) : PolyRaw (fun x => baseTokens (i x) (j x)) :=
  PolyRaw.cons (polyAtomToken (PolyRaw.const 0) hi) <|
    PolyRaw.cons (polyAtomToken (PolyRaw.const 0) hj) (PolyRaw.const [2])

private def layerPieces (hit : Bool) (r i j : ℕ) : Pieces :=
  ([atomToken r i], if hit then [2, atomToken r j, 0] else [atomToken r j, 0, 2])

private theorem polyLayerPieces {α : Type} [BitstringEncoding α] {hit : α → Bool}
    {r i j : α → ℕ} (hh : PolyRaw hit) (hr : PolyRaw r) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => layerPieces (hit x) (r x) (i x) (j x)) := by
  have hlast := polyAtomToken hr hj
  exact (PolyRaw.singleton (polyAtomToken hr hi)).pair
    (PolyRaw.ite hh (PolyRaw.cons (PolyRaw.const 2) (PolyRaw.cons hlast (PolyRaw.const [0])))
      (PolyRaw.cons hlast (PolyRaw.const [0, 2])))

private theorem postfix_layer (hit : Bool) (r i j : ℕ) (A : LType) :
    postfixTokens (layer hit (marker r i) (marker r j) A) =
      (layerPieces hit r i j).1 ++ postfixTokens A ++ (layerPieces hit r i j).2 := by
  cases hit <;> simp [layerPieces, layer, postfixTokens, marker, atomToken, List.append_assoc]

private def choicePieces (b : Bool) (q : ℕ × CNF) : List Pieces :=
  q.2.reverse.zipIdx.map fun (c, k) => layerPieces (hits c q.1 b) (k + 1) q.1 (q.1 + 1)

private theorem polyChoicePieces (b : Bool) : PolyRaw (choicePieces b) := by
  let α := ℕ × CNF
  let δ := Clause × ℕ
  have hi : PolyRaw (fun q : α × δ => q.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have hc : PolyRaw (fun q : α × δ => q.2.1) := PolyRaw.snd_fst
  have hk : PolyRaw (fun q : α × δ => q.2.2) := PolyRaw.snd_snd
  exact PolyRaw.listMapIdx (PolyRaw.snd.comp polyReverse)
    (polyLayerPieces (polyHits hc hi b) (hk.comp PolyRaw.succ) hi (hi.comp PolyRaw.succ))

private theorem postfix_choice (i : ℕ) (b : Bool) (cs : CNF) :
    postfixTokens (choiceType i b cs) =
      assemble (baseTokens i (i + 1)) (choicePieces b (i, cs)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [choiceType, postfix_layer, choicePieces, List.reverse_cons, List.zipIdx_append,
      List.map_append, List.zipIdx_cons, List.zipIdx_nil, List.map_singleton, List.length_reverse,
      Nat.zero_add, assemble, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]

private theorem polyChoiceTokens (b : Bool) :
    PolyRaw (fun p : ℕ × CNF => postfixTokens (choiceType p.1 b p.2)) :=
  (((polyBaseTokens PolyRaw.fst (PolyRaw.fst.comp PolyRaw.succ)).pair (polyChoicePieces b)).comp
    polyAssemble).congr fun p => (postfix_choice p.1 b p.2).symm

private def compileRows (hit : Bool) (n : ℕ) (i j : ℕ) : List Pieces :=
  (List.range n).map fun k => layerPieces hit (k + 1) i j

private theorem polyCompileRows (hit : Bool) {α : Type} [BitstringEncoding α] {n i j : α → ℕ}
    (h : PolyRaw (fun x => List.range (n x))) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => compileRows hit (n x) (i x) (j x)) :=
  PolyRaw.listMap h (polyLayerPieces (PolyRaw.const hit) (PolyRaw.snd.comp PolyRaw.succ)
    (PolyRaw.fst.comp hi) (PolyRaw.fst.comp hj))

private theorem postfix_common (i n : ℕ) :
    postfixTokens (commonType i n) =
      assemble (baseTokens i (i + 1)) (compileRows false n i (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change postfixTokens (layer false _ _ (commonType i n)) = _
    rw [postfix_layer, ih]
    simp [compileRows, assemble, List.range_succ]

private theorem postfix_goal (n m : ℕ) :
    postfixTokens (goalType n m) = assemble (baseTokens 0 n) (compileRows true m 0 n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change postfixTokens (layer true _ _ (goalType n m)) = _
    rw [postfix_layer, ih]
    simp [compileRows, assemble, List.range_succ]

private theorem polyRangeLength {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} (hl : PolyRaw l) : PolyRaw (fun x => List.range (l x).length) :=
  hl.comp PolyRaw.rangeLength

private theorem polyCommonTokens :
    PolyRaw (fun p : ℕ × CNF => postfixTokens (commonType p.1 p.2.length)) :=
  (((polyBaseTokens PolyRaw.fst (PolyRaw.fst.comp PolyRaw.succ)).pair
    (polyCompileRows false (polyRangeLength PolyRaw.snd) PolyRaw.fst
      (PolyRaw.fst.comp PolyRaw.succ))).comp polyAssemble).congr fun p =>
    (postfix_common p.1 p.2.length).symm

private theorem polyGoalTokens {α : Type} [BitstringEncoding α] {m n : α → ℕ}
    (hm : PolyRaw (fun x => List.range (m x))) (hn : PolyRaw n) :
    PolyRaw (fun x => postfixTokens (goalType (n x) (m x))) :=
  (((polyBaseTokens (PolyRaw.const 0) hn).pair
    (polyCompileRows true hm (PolyRaw.const 0) hn)).comp polyAssemble).congr fun x =>
    (postfix_goal (n x) (m x)).symm

private theorem polySwitchTokens : PolyRaw (fun p : ℕ × CNF => postfixTokens (switch p.2 p.1)) := by
  have tag (b : Bool) : PolyRaw (fun p : ℕ × CNF => (p.1, tagged b p.2)) :=
    PolyRaw.fst.pair (PolyRaw.cons (PolyRaw.const [some b]) PolyRaw.snd)
  have A := (tag true).comp (polyChoiceTokens true)
  have B := (tag false).comp (polyChoiceTokens false)
  have H := (tag false).comp polyCommonTokens
  exact ((((((A.append H).append (PolyRaw.const [1])).append H).append
    (PolyRaw.const [0])).append (H.append B)).append (PolyRaw.const [2, 0])).congr fun p =>
    by simp [switch, selectType, postfixTokens, tagged, List.append_assoc]

private theorem switches_range {cs : CNF} (i n : ℕ) :
    switches cs i n = (List.range n).map (fun j => switch cs (i + j)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp [switches, ih, List.map_map, Function.comp_def, Nat.add_right_comm i 1, Nat.add_assoc]

private theorem polyDenseReduction : IsPolyTime denseReduction := by
  have hlen := PolyRaw.length (α := Bool)
  have hn := hlen.comp PolyRaw.succ
  have hnr : PolyRaw (fun w : List Bool => List.range (w.length + 1)) :=
    PolyRaw.range hn (Polynomial.X + 1) fun w => by
      simpa using Nat.succ_le_succ (PolyRaw.length_le_encode_list w)
  have hctx := PolyRaw.listMap hnr (f := fun w i =>
    postfixTokens (switch (Cslib.Complexity.DenseSAT.decodeCNF w) i))
    ((PolyRaw.snd.pair (PolyRaw.fst.comp polyDenseDecode)).comp polySwitchTokens)
  have htag : PolyRaw (fun w => tagged false (Cslib.Complexity.DenseSAT.decodeCNF w)) :=
    PolyRaw.cons (PolyRaw.const [some false]) polyDenseDecode
  have hgoal := polyGoalTokens (polyRangeLength htag) hn
  obtain ⟨F, hF, hFe⟩ := hctx.pair hgoal
  have he : ∀ w, F (bitEncode w) = denseReduction w := by
    intro w
    simpa [denseReduction, tagged, switches_range, List.map_map, Function.comp_def] using hFe w
  exact MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hF he

end Assembly

/-- **SAT reduces to LAMBEK CALCULUS DERIVABILITY.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Pentus (2006). -/
public theorem satDec_polyManyOneRed_lambekCalculusDerivability :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec lambekCalculusDerivabilityDec
    := by
  classical
  apply Cslib.Complexity.PolyManyOneRed.trans
    (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
  refine ⟨denseReduction, polyDenseReduction, fun w => ?_⟩
  rw [Bool.eq_iff_iff, Cslib.Complexity.DenseSAT.denseSatDec, decide_eq_true_eq]
  exact ⟨denseReduction_complete, denseReduction_sound⟩

end MetaMathlibExt.Complexity.NPComplete.LambekCalculusDerivability
