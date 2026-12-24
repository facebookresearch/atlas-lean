/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Decoding a DNF instance in polynomial time
-/
module

public import CSLibExt.Complexity.KeyTheorems.KarpLuby.Estimator
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic

/-!
# Decoding a DNF instance in polynomial time

`isPolyTime_decodeInstance`: decoding a bit string as a pair of a bit string $u$ and a DNF
formula $\varphi$, and testing whether every variable of $\varphi$ is below the length of $u$,
is polynomial-time, with the result written in its canonical encoding.

The decoding test is polynomial-time by the closure of polynomial-time decodability under
products and lists (`Cslib.Complexity.PolynomialEncoding.FrameLoop.PolyDecodable`). The bit
string $u$ is copied frame by frame, and the formula is rewritten by a finite-state scan mapped
over two levels of frames (`Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap`): inside
each literal $(v, b)$ it completes a binary name of $v$ that ends in the bit $0$ with a final
bit $1$, which is its canonical binary encoding (`Cslib.Complexity.FramedCNF.normalizeNat`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.KarpLuby

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.ComplexityTheory.PolyTime (decodeNat_of_decode natBool_fields)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameStep frameMap_frames
  polyFrameMap)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

/-! ### Facts on decoded values -/

-- The variable of a raw literal `δ(v) b`.
private theorem lit_var {p : List Bool} {l : ℕ × Bool} (h : bitDecode p = some l) :
    decodeNat (firstFrame p) = l.1 :=
  (natBool_fields h).1

-- A raw list that decodes is the sequence of the frames of its decoded elements.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- A scan that writes the canonical encoding of every decodable payload, mapped over the frames
-- of a decodable list, writes the canonical encoding of the list.
private theorem frameMap_decode {α Q : Type} [BitstringEncoding α]
    {step : Q → Bool → Q × List Bool} {finish : Q → List Bool} {q : Q}
    (h : ∀ b a, bitDecode (α := α) b = some a → scan step finish q b = bitEncode a)
    {x : List Bool} {as : List α} (hx : bitDecode (α := List α) x = some as) :
    frameMap step finish q x = bitEncode as := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hx
  rw [frameMap_frames]
  change _ = ((as.map bitEncode).map delimit).flatten
  clear hx
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp only [List.map_cons, List.flatten_cons, h _ _ hba, ih]

/-! ### Canonical binary names inside literals -/

-- The scan on a raw literal `δ(p) b`. Inside the first frame the state is `some (e, f)`: `e`
-- records that the next bit is a payload bit, `f` that the last payload bit read is `0`. The
-- bit that closes the frame adds a payload bit `1` when `f` holds. After the frame (`none`)
-- bits are copied.
private def litStep : Option (Bool × Bool) → Bool → Option (Bool × Bool) × List Bool
  | none, b => (none, [b])
  | some (true, _), b => (some (false, !b), [b])
  | some (false, f), true => (some (true, f), [true])
  | some (false, f), false => (none, if f then [true, true, false] else [false])

private theorem scan_lit_none (r : List Bool) : scan litStep (fun _ => []) none r = r := by
  induction r with
  | nil => rfl
  | cons b r ih => simp [scan, litStep, ih]

private theorem scan_lit (p r : List Bool) (f : Bool) :
    scan litStep (fun _ => []) (some (false, f)) (delimit p ++ r) =
      delimit (if (p = [] ∧ f = true) ∨ p.getLast? = some false then p ++ [true] else p) ++
        r := by
  induction p generalizing f with
  | nil => cases f <;> simp [delimit, scan, litStep, scan_lit_none]
  | cons b p ih =>
    simp only [delimit, List.cons_append, scan, litStep, ih, List.nil_append]
    have hc : ((b :: p = [] ∧ f = true) ∨ (b :: p).getLast? = some false) ↔
        ((p = [] ∧ (!b) = true) ∨ p.getLast? = some false) := by
      cases p with
      | nil => cases b <;> simp
      | cons c cs => simp [List.getLast?_cons_cons]
    by_cases h : (p = [] ∧ (!b) = true) ∨ p.getLast? = some false
    · simp only [h, hc.mpr h, ↓reduceIte, List.cons_append, delimit]
    · simp only [h, mt hc.mp h, ↓reduceIte, List.cons_append, delimit]

private theorem scan_lit_decode {p : List Bool} {l : ℕ × Bool} (h : bitDecode p = some l) :
    scan litStep (fun _ => []) (some (false, false)) p = bitEncode l := by
  obtain ⟨v, b⟩ := l
  obtain ⟨q, r, rfl, hq, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have hn : delimit (if (q = [] ∧ false = true) ∨ q.getLast? = some false then q ++ [true]
      else q) = delimit (normalizeNat q) := by
    simp [normalizeNat]
  rw [scan_lit, hn, normalizeNat_eq_encode_decode, decodeNat_of_decode hq,
    bool_eq_of_decode hr]
  rfl

-- The formula rewritten with canonical binary names of its variables.
private def normPhi : List Bool → List Bool :=
  frameMap (frameStep litStep (fun _ => []) (some (false, false))) (fun _ => [])
    (false, some (false, false))

private theorem normPhi_decode {x : List Bool} {φ : List (List (ℕ × Bool))}
    (h : bitDecode x = some φ) : normPhi x = bitEncode φ :=
  frameMap_decode (fun _ _ hb => frameMap_decode (fun _ _ hp => scan_lit_decode hp) hb) h

-- The bit string copied frame by frame.
private def copyBits : List Bool → List Bool :=
  frameMap (fun (_ : Unit) b => ((), [b])) (fun _ => []) ()

private theorem copyBits_decode {x u : List Bool} (h : bitDecode (α := List Bool) x = some u) :
    copyBits x = bitEncode u :=
  frameMap_decode (fun b c hb => by rw [bool_eq_of_decode hb]; rfl) h

/-! ### The variable bound and the decoder on raw bit strings -/

private def belowRaw (ub l : List Bool) : Bool := frameLt (firstFrame l) ub

private def varsBelowRaw (ub phi : List Bool) : Bool :=
  allF (fun ub t => allF belowRaw ub t) ub phi

private theorem varsBelowRaw_eq {ub phi u : List Bool} {φ : List (List (ℕ × Bool))}
    (hu : bitDecode ub = some u) (hφ : bitDecode phi = some φ) :
    varsBelowRaw ub phi = varsBelow u.length φ := by
  unfold varsBelowRaw varsBelow
  exact allF_decode (P := fun ub t => allF belowRaw ub t)
    (Q := fun C => C.all fun l => decide (l.1 < u.length)) hφ
    (fun t C ht => allF_decode (P := belowRaw) (Q := fun l => decide (l.1 < u.length))
      (c := ub) ht
      (fun p l hp => by simp only [belowRaw, frameLt_decode hu, lit_var hp]))

private def decRaw (x : List Bool) : List Bool :=
  if (bitDecode (α := List Bool × List (List (ℕ × Bool))) x).isSome then
    delimit [varsBelowRaw (firstFrame x) (afterFrame x)] ++
      (delimit (copyBits (firstFrame x)) ++ normPhi (afterFrame x))
  else bitEncode (false, (([] : List Bool), ([] : List (List (ℕ × Bool)))))

private theorem decRaw_eq (x : List Bool) :
    decRaw x = bitEncode (KarpLuby.decodeInstance x) := by
  match h : bitDecode (α := List Bool × List (List (ℕ × Bool))) x with
  | none =>
    have hd : KarpLuby.decodeInstance x = (false, ([], [])) := by
      simp [KarpLuby.decodeInstance, h]
    rw [hd]
    simp only [decRaw, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  | some (u, φ) =>
    have hd : KarpLuby.decodeInstance x = (varsBelow u.length φ, (u, φ)) := by
      simp [KarpLuby.decodeInstance, h]
    obtain ⟨hu, hφ⟩ := decode_pair_fields h
    rw [hd]
    simp only [decRaw, h, Option.isSome_some, ↓reduceIte]
    rw [varsBelowRaw_eq hu hφ, copyBits_decode hu, normPhi_decode hφ]
    rfl

private theorem polyDecRaw : IsPolyTime decRaw := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hId : IsPolyTime (fun x : List Bool => x) := polyDecode polyEncode
  have hdec := polyDecodable_prod (polyDecodable_list polyDecodable_bool)
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_bool))) _ hId
  have hBelow : IsPolyTime fun s => belowRaw (firstFrame s) (afterFrame s) :=
    polyFrameLt (hA.comp hF) hF
  have hvb : IsPolyTime fun x => varsBelowRaw (firstFrame x) (afterFrame x) :=
    polyAllF (P := fun ub t => allF belowRaw ub t) (polyAllF hBelow hF hA) hF hA
  have hcopy : IsPolyTime fun x => copyBits (firstFrame x) := hF.comp (polyFrameMap _ _ _)
  have hnorm : IsPolyTime fun x => normPhi (afterFrame x) := hA.comp (polyFrameMap _ _ _)
  exact polyIte hdec (polyPack (hvb.comp isPolyTime_singleton) (polyPack hcopy hnorm))
    (polyConst _)

/-- **Decoding a DNF instance is polynomial-time.** A literal is a pair $(v, b)$ of a natural
number $v$ and a Boolean $b$, a term is a list of literals and a DNF formula is a list of terms.
For a bit string $x$: if $x$ decodes, under the canonical bitstring encoding, to a pair
$(u, \varphi)$ of a bit string $u$ of length $m$ and a DNF formula $\varphi$, let
$D(x) = (c, (u, \varphi))$, where $c$ is $\mathrm{true}$ exactly when every literal $(v, b)$ of
$\varphi$ has $v < m$; otherwise let $D(x) = (\mathrm{false}, ((), ()))$, with the empty bit
string and the empty formula. Then $D$ is polynomial-time computable with respect to the
canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_decodeInstance : IsPolyTime KarpLuby.decodeInstance := by
  have h := polyDecRaw
  have e : decRaw = fun x => bitEncode (KarpLuby.decodeInstance x) := funext decRaw_eq
  rw [e] at h
  exact polyDecode h

end MetaMathlibExt.Complexity.KeyTheorems.KarpLuby
