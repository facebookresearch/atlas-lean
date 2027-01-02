/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.TuringMachine.Composition
public import CSLibExt.Computability.Complexity.PolyTimeKit.RawFrames
public import CSLibExt.Logics.Propositional.CookReckhowProperties
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# A polynomial-time kit: decodable types and structural combinators

`MetaMathlibExt.ComplexityTheory.IsPolyTime f` says that a multi-stack Turing machine maps the
canonical bitstring encoding of each `a` to that of `f a` in polynomial time. This module and its
siblings under `Cslib.Complexity.PolyTimeKit` let an algorithm author prove `IsPolyTime` of a pure
Lean function compositionally, from closure lemmas for typed functions between types with
`MetaMathlibExt.BitstringEncoding` instances, without writing a machine.

The machines run on encodings only, so a typed polynomial-time function cannot be run on an
arbitrary bit string. A type is *polynomial-time decodable* (`Decodable`) when one can test in
polynomial time whether a bit string decodes, and rewrite every decodable bit string into the
canonical encoding of its value. For such a type every polynomial-time `f` has a polynomial-time
*raw representative* on all bit strings (`exists_raw`), so the raw closure lemmas of
`Cslib.Complexity.PolynomialEncoding` apply. `ℕ`, `Bool`, products and lists are decodable.

The identity, the constant maps and composition are `Cslib.Complexity.isPolyTime_id`,
`Cslib.Complexity.isPolyTime_const` and `MetaMathlibExt.ComplexityTheory.IsPolyTime.comp`; this
module re-exports the first two.

## Main declarations

* `Decodable`, with instances for `ℕ`, `Bool`, `α × β` and `List α`.
* `exists_raw`, `polyLengthBound`: raw representatives and output-length bounds.
* `polyProd`, `polyFst`, `polySnd`, `polyIf`, `polyNot`, `polyAnd`: structural combinators.
* `polyDecodeThen`, `mem_P_of_decode`: decoding a bit string and then running a polynomial-time
  function, with a default answer on bit strings that do not decode, is polynomial-time.

Polynomial time is in the sense of Turing machines; see M. Sipser, *Introduction to the Theory of
Computation*, 3rd ed., Cengage, 2013, §7.2.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeKit

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode polyFromRaw)

variable {α β γ δ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]
  [BitstringEncoding δ]

/-- **Polynomial-time decodable types.** A type $\alpha$ with a canonical bitstring encoding $e$
is polynomial-time decodable when $\alpha$ is nonempty, the test whether a bit string decodes as
an element of $\alpha$ is polynomial-time computable, and some polynomial-time computable map $c$
on bit strings rewrites each bit string $x$ that decodes as $a \in \alpha$ into $e(a)$. Here
bit strings carry their canonical encoding. -/
class Decodable (α : Type) [BitstringEncoding α] : Prop where
  nonempty : Nonempty α
  isSome : IsPolyTime fun x : List Bool => (bitDecode (α := α) x).isSome
  canon : ∃ c : List Bool → List Bool, IsPolyTime c ∧
    ∀ (x : List Bool) (a : α), bitDecode x = some a → c x = bitEncode a

/-- **Output length of a polynomial-time map.** If $f : \alpha \to \beta$ is polynomial-time
computable, then there is a polynomial $p$ with natural coefficients such that
$|e(f(a))| \le p(|e(a)|)$ for every $a \in \alpha$, where $e$ denotes the canonical bitstring
encodings and $|w|$ the length of a bit string $w$. -/
theorem polyLengthBound {f : α → β} (hf : IsPolyTime f) :
    ∃ p : Polynomial ℕ, ∀ a, (bitEncode (f a)).length ≤ p.eval (bitEncode a).length := by
  obtain ⟨h⟩ := hf
  exact ⟨_, fun a => Cslib.Complexity.Preimage.output_length_le h a⟩

/-! ### Raw representatives -/

-- The decoder of a decodable type, with a chosen default.
private theorem polyDecodeGetD [Decodable α] (d : α) :
    IsPolyTime fun x : List Bool => (bitDecode (α := α) x).getD d := by
  obtain ⟨c, hc, hce⟩ := Decodable.canon (α := α)
  apply polyDecode
  have h := polyIte (Decodable.isSome (α := α)) hc (polyConst (bitEncode d))
  convert h using 2 with x
  cases hx : bitDecode (α := α) x with
  | none => simp
  | some a => simp [hce x a hx]

/-- **Raw representatives of polynomial-time maps.** Let $\alpha$ be a polynomial-time decodable
type and $\beta$ a type with a canonical bitstring encoding, both encodings written $e$. If
$f : \alpha \to \beta$ is polynomial-time computable, then there is a polynomial-time computable
map $F$ on bit strings with $F(e(a)) = e(f(a))$ for every $a \in \alpha$. -/
theorem exists_raw [Decodable α] {f : α → β} (hf : IsPolyTime f) :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧ ∀ a, F (bitEncode a) = bitEncode (f a) := by
  obtain ⟨d⟩ := Decodable.nonempty (α := α)
  exact ⟨fun x => bitEncode (f ((bitDecode (α := α) x).getD d)),
    ((polyDecodeGetD d).comp hf).comp polyEncode, fun a => by simp⟩

/-! ### Products -/

/-- **Pairing polynomial-time maps.** Let $\alpha$ be a polynomial-time decodable type. If
$f : \alpha \to \beta$ and $g : \alpha \to \gamma$ are polynomial-time computable, then so is
$a \mapsto (f(a), g(a))$. -/
theorem polyProd [Decodable α] {f : α → β} {g : α → γ} (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun a => (f a, g a) := by
  obtain ⟨F, hF, hFe⟩ := exists_raw hf
  obtain ⟨G, hG, hGe⟩ := exists_raw hg
  refine polyEncoded (polyPack hF hG) fun a => ?_
  simp only [hFe, hGe]
  rfl

private theorem bitEncode_prod (p : β × γ) :
    bitEncode p = delimit (bitEncode p.1) ++ bitEncode p.2 := rfl

/-- **First projections are polynomial-time.** If $f : \alpha \to \beta \times \gamma$ is
polynomial-time computable, then so is $a \mapsto f(a)_1$. -/
theorem polyFst {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime fun a => (f a).1 :=
  IsPolyTime.comp (g := Prod.fst) hf
    (polyEncoded polyFirstFrame fun p => by rw [bitEncode_prod, firstFrame_delimit])

/-- **Second projections are polynomial-time.** If $f : \alpha \to \beta \times \gamma$ is
polynomial-time computable, then so is $a \mapsto f(a)_2$. -/
theorem polySnd {f : α → β × γ} (hf : IsPolyTime f) : IsPolyTime fun a => (f a).2 :=
  IsPolyTime.comp (g := Prod.snd) hf
    (polyEncoded polyAfterFrame fun p => by rw [bitEncode_prod, afterFrame_delimit])

/-! ### Booleans and branching -/

private theorem bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

/-- **Branching on a polynomial-time test is polynomial-time.** Let $\alpha$ be a polynomial-time
decodable type. If $c : \alpha \to \mathrm{Bool}$ and $f, g : \alpha \to \beta$ are
polynomial-time computable, then so is the map sending $a$ to $f(a)$ when $c(a)$ is true and to
$g(a)$ otherwise. -/
theorem polyIf [Decodable α] {c : α → Bool} {f g : α → β} (hc : IsPolyTime c)
    (hf : IsPolyTime f) (hg : IsPolyTime g) : IsPolyTime fun a => if c a then f a else g a := by
  obtain ⟨C, hC, hCe⟩ := exists_raw hc
  obtain ⟨F, hF, hFe⟩ := exists_raw hf
  obtain ⟨G, hG, hGe⟩ := exists_raw hg
  refine polyEncoded (polyIte (polyHead hC) hF hG) fun a => ?_
  simp only [hCe, hFe, hGe, bitEncode_bool, List.headD_cons]
  split <;> rfl

/-- **Negation is polynomial-time.** If $f : \alpha \to \mathrm{Bool}$ is polynomial-time
computable, then so is $a \mapsto \lnot f(a)$. -/
theorem polyNot {f : α → Bool} (hf : IsPolyTime f) : IsPolyTime fun a => !f a :=
  IsPolyTime.comp (g := fun b : Bool => !b) hf
    (polyEncoded (polyScan (fun (_ : Unit) (b : Bool) => ((), [!b])) (fun _ => []) ()) fun _ => rfl)

/-- **Conjunction is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If
$f, g : \alpha \to \mathrm{Bool}$ are polynomial-time computable, then so is
$a \mapsto f(a) \land g(a)$. -/
theorem polyAnd [Decodable α] {f g : α → Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a && g a := by
  convert polyIf hf hg (isPolyTime_const false) using 2 with a
  cases f a <;> rfl

/-! ### Instances -/

/-- **The natural numbers are polynomial-time decodable.** With their binary encoding, the natural
numbers form a polynomial-time decodable type. -/
instance instDecodableNat : Decodable ℕ where
  nonempty := ⟨0⟩
  isSome := polyDecodable_nat _ isPolyTime_id
  canon := ⟨Cslib.Complexity.FramedCNF.normalizeNat,
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat, fun x a h => by
      have h' : some (decodeNat x) = some a := h
      have ha : decodeNat x = a := Option.some.inj h'
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, ha]
      rfl⟩

/-- **The Booleans are polynomial-time decodable.** With their one-bit encoding, the Booleans form a
polynomial-time decodable type. -/
instance instDecodableBool : Decodable Bool where
  nonempty := ⟨false⟩
  isSome := polyDecodable_bool _ isPolyTime_id
  canon := ⟨fun x => x, isPolyTime_id, fun _ _ h => bool_eq_of_decode h⟩

private theorem polyDecodable_of [Decodable α] : PolyDecodable α :=
  fun _ hg => hg.comp (Decodable.isSome (α := α))

/-- **Products of polynomial-time decodable types are polynomial-time decodable.** If $\alpha$ and
$\beta$ are polynomial-time decodable types, then so is $\alpha \times \beta$. -/
instance instDecodableProd [Decodable α] [Decodable β] : Decodable (α × β) where
  nonempty := by
    obtain ⟨a⟩ := Decodable.nonempty (α := α)
    obtain ⟨b⟩ := Decodable.nonempty (α := β)
    exact ⟨(a, b)⟩
  isSome := polyDecodable_prod polyDecodable_of polyDecodable_of _ isPolyTime_id
  canon := by
    obtain ⟨c₁, h₁, e₁⟩ := Decodable.canon (α := α)
    obtain ⟨c₂, h₂, e₂⟩ := Decodable.canon (α := β)
    refine ⟨fun x => delimit (c₁ (firstFrame x)) ++ c₂ (afterFrame x),
      polyPack (polyFirstFrame.comp h₁) (polyAfterFrame.comp h₂), ?_⟩
    rintro x ⟨a, b⟩ h
    obtain ⟨ha, hb⟩ := decode_pair_fields h
    simp only [e₁ _ _ ha, e₂ _ _ hb]
    rfl

private theorem bitEncode_list (as : List α) :
    bitEncode as = as.flatMap fun a => delimit (bitEncode a) := by
  change ((as.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

/-- **Lists over a polynomial-time decodable type are polynomial-time decodable.** If $\alpha$ is a
polynomial-time decodable type, then so is the type of finite lists over $\alpha$. -/
instance instDecodableList [Decodable α] : Decodable (List α) where
  nonempty := ⟨[]⟩
  isSome := polyDecodable_list polyDecodable_of _ isPolyTime_id
  canon := by
    obtain ⟨c, hc, e⟩ := Decodable.canon (α := α)
    refine ⟨_, polyFlatMapFrames (c := fun _ => []) (xs := fun x => x)
      (F := fun _ p => delimit (c p)) (polyConst []) isPolyTime_id (polyAfterFrame.comp
        (hc.comp polyDelimit)), fun x as h => ?_⟩
    rw [bitEncode_list]
    exact flatMapFrames_eq (c := []) (F := fun _ p => delimit (c p))
      (G := fun a => delimit (bitEncode a)) h fun p a hp => by simp only [e p a hp]

/-! ### Decoding and then running -/

/-- **Decoding and then running a polynomial-time map is polynomial-time.** Let $\alpha$ be a
polynomial-time decodable type, $f : \alpha \to \beta$ polynomial-time computable and
$b \in \beta$. Then the map on bit strings that decodes a bit string $x$ and returns $f(a)$ when
$x$ decodes as $a \in \alpha$, and $b$ when $x$ does not decode, is polynomial-time computable. -/
theorem polyDecodeThen [Decodable α] {f : α → β} (hf : IsPolyTime f) (b : β) :
    IsPolyTime fun x : List Bool => (bitDecode (α := α) x).elim b f := by
  obtain ⟨d⟩ := Decodable.nonempty (α := α)
  have h := polyIf (Decodable.isSome (α := α)) ((polyDecodeGetD d).comp hf) (isPolyTime_const b)
  convert h using 2 with x
  cases hx : bitDecode (α := α) x <;> simp [hx]

-- For a language written with a `match` on `bitDecode x`, rewrite with its definition and close
-- the side goal by `cases bitDecode x <;> rfl`.
/-- **Decode-then-decide languages are in P.** Let $\alpha$ be a polynomial-time decodable type and
$f : \alpha \to \mathrm{Bool}$ polynomial-time computable. If a decision problem $L$ accepts exactly
the bit strings that decode as some $a \in \alpha$ with $f(a)$ true, rejecting the bit strings that
do not decode, then $L$ is in P. -/
theorem mem_P_of_decode [Decodable α] {L : DecisionProblem} {f : α → Bool} (hf : IsPolyTime f)
    (hL : ∀ x, L x = (bitDecode (α := α) x).elim false f) : L ∈ P := by
  have h := polyDecodeThen hf false
  rwa [← funext hL] at h

end Cslib.Complexity.PolyTimeKit
