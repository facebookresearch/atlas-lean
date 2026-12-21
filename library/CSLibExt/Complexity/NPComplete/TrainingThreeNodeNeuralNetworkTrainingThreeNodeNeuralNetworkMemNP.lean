/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetworkDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# TRAINING A 3-NODE NEURAL NETWORK belongs to NP

This module proves `trainingThreeNodeNeuralNetwork_mem_NP`.

The certificate gives integer weights and an integer threshold for each hidden node, each integer
written as a pair of naturals (its positive and negative parts), and four naturals that encode
the truth table of the output node on the four pairs of hidden outputs. The verifier checks that
the instance and the certificate decode, that every example has `n` inputs, that the truth table
is neither XOR nor XNOR, and that on every example the truth table applied to the two hidden
outputs gives the label. Each hidden output compares two sums of naturals, computed with a binary
addition machine folded over the input bits.

Every truth table on two `±1` inputs other than XOR and XNOR is a linear threshold function, so
the checks are sound. Conversely, the labelling of the examples by a real hidden node is linearly
separable with margin one after shifting and scaling, and
`MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le` turns this separation
into a rational one with polynomially many bits; clearing denominators gives the integer weights.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork

open Cslib.MachineLearning.Perceptron (sign)

section Helpers

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)
open Cslib.Complexity.Karp.EmitSS
open IsPolyTime (combine)

private abbrev B := List Bool
private abbrev F := firstFrame
private abbrev R := afterFrame
private abbrev pack (a b : B) := delimit a ++ b

private lemma pid : IsPolyTime (fun s : B => s) :=
  polyFromRaw (f := unframeBits) (polyBlocks _ _ _) unframeBits_encode

private lemma pbit {g : B → Bool} (h : IsPolyTime g) :
    IsPolyTime fun s => [g s] := h.comp isPolyTime_singleton

private def runSteps (step : B → B) (s : B) := step^[(bitEncode s).length + 1] s

private lemma prun {step : B → B} (h : IsPolyTime step)
    (hl : ∀ s, (step s).length ≤ s.length + 20) : IsPolyTime (runSteps step) :=
  h.iterate 60 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := hl s
    omega

private def revStep (s : B) := if (F s).isEmpty then s else
  pack (F s).tail ((F s).headD false :: R s)

private lemma prev : IsPolyTime (List.reverse : B → B) := by
  have hp : IsPolyTime revStep :=
    polyIte (polyFirstFrame.comp polyIsEmpty) pid (polyPack (polyFirstFrame.comp polyTail)
      (polyAppend (pbit (polyHead polyFirstFrame)) polyAfterFrame))
  have hr := prun hp fun s => by
    unfold revStep
    split
    · omega
    · simp only [pack, List.length_append, length_delimit, List.length_tail, List.length_cons]
      have := length_frames s
      unfold F R
      omega
  have hi (x y : B) (k : ℕ) (hk : x.length ≤ k) :
      R (revStep^[k] (pack x y)) = x.reverse ++ y := by
    induction k generalizing x y with
    | zero =>
      have : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this, R, pack]
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      cases x with
      | nil => simpa [revStep, pack, F, R] using ih [] y (by simp)
      | cons b x =>
        simpa [revStep, pack, F, R] using ih x (b :: y) (by simpa using hk)
  have key : (List.reverse : B → B) = fun x => R (runSteps revStep (pack x [])) := by
    funext x
    simpa [runSteps, pack, R] using (hi x [] ((bitEncode (pack x [])).length + 1)
      (by simp [length_bitEncode_bits, pack]; omega)).symm
  rw [key]
  simpa only [Function.comp_def] using ((polyPack pid (polyConst [])).comp hr).comp polyAfterFrame

private lemma pcanon : IsPolyTime fun s : B => encodeNat (bitsVal s) := by
  let st (q b : Bool) := (q || b, if q || b then [b] else [])
  have he (s : B) (q : Bool) : scan st (fun _ => []) q s =
      if q then s else s.dropWhile (!·) := by
    induction s generalizing q with
    | nil => simp [scan]
    | cons b s ih => cases q <;> cases b <;> rw [scan, ih] <;> simp [st]
  convert (prev.comp (polyScan st (fun _ => []) false)).comp prev using 2 with x
  simp [he, encodeNat_bitsVal_rev]

private def bitSum (a b c : Bool) := xor (xor a b) c
private def carry (a b c : Bool) := (a && b) || ((a || b) && c)

private def plusState (x y : B) (c : Bool) (z : B) :=
  pack x (pack y (pack [c] z))

private def plusStep (s : B) :=
  let x := F s
  let y := F (R s)
  let a := x.headD false
  let b := y.headD false
  let c := (F (R (R s))).headD false
  plusState x.tail y.tail (carry a b c) (R (R (R s)) ++ [bitSum a b c])

private lemma pplusStep : IsPolyTime (runSteps plusStep) := by
  have a := polyHead polyFirstFrame
  have b := polyHead (polyAfterFrame.comp polyFirstFrame)
  have d := polyAfterFrame.comp polyAfterFrame
  have c := polyHead (d.comp polyFirstFrame)
  apply prun
  · exact polyPack (polyFirstFrame.comp polyTail)
      (polyPack ((polyAfterFrame.comp polyFirstFrame).comp polyTail)
        (polyPack (pbit (combine Bool.or (combine Bool.and a b)
          (combine Bool.and (combine Bool.or a b) c)))
          (polyAppend (d.comp polyAfterFrame) (pbit (combine xor (combine xor a b) c)))))
  · intro s
    simp only [plusStep, plusState, F, R, pack, List.length_append, length_delimit,
      List.length_cons, List.length_nil, List.length_tail]
    have := length_frames s
    have := length_frames (afterFrame s)
    have := length_frames (afterFrame (afterFrame s))
    omega

private lemma plusCorrect (x y z : B) (c : Bool) (k : ℕ) (hk : x.length + y.length < k) :
    bitsVal (R (R (R (plusStep^[k] (plusState x y c z))))) =
      bitsVal z + 2 ^ z.length * (bitsVal x + bitsVal y + c.toNat) := by
  induction k generalizing x y z c with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have he : plusStep (plusState x y c z) =
        plusState x.tail y.tail (carry (x.headD false) (y.headD false) c)
          (z ++ [bitSum (x.headD false) (y.headD false) c]) := by
      simp [plusStep, plusState, F, R, pack]
    rw [he]
    by_cases h : k = 0
    · subst k
      have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
      cases c <;> simp [hx, hy, plusState, pack, R, bitsVal_append, bitSum]
    · rw [ih _ _ _ _ (by simp only [List.length_tail]; omega), bitsVal_append]
      simp only [List.length_append, List.length_singleton, pow_succ, bitsVal_cons, bitsVal_nil,
        mul_zero, add_zero]
      have hv (u : B) : bitsVal u = (u.headD false).toNat + 2 * bitsVal u.tail := by
        cases u <;> simp
      rw [hv x, hv y]
      generalize x.headD false = a
      generalize y.headD false = b
      cases a <;> cases b <;> cases c <;> simp [bitSum, carry] <;> ring

private abbrev PN (f : B → ℕ) := IsPolyTime fun s => encodeNat (f s)

private lemma pn {f : B → B} (h : IsPolyTime f) : PN fun s => decodeNat (f s) := by
  simpa only [PN, Function.comp_def, normalizeNat_eq_encode_decode] using
    h.comp NormalizeMachine.isPolyTime_normalizeNat

private lemma padd {f g : B → ℕ} (hf : PN f) (hg : PN g) : PN fun s => f s + g s := by
  have h := ((((polyPack hf (polyPack hg (polyPack (polyConst [false]) (polyConst [])))).comp
    pplusStep).comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame |>.comp pcanon
  have h' : IsPolyTime fun s => encodeNat (bitsVal (R (R (R (runSteps plusStep
      (plusState (encodeNat (f s)) (encodeNat (g s)) false [])))))) := by
    simp only [Function.comp_def] at h
    exact h
  have key : ∀ s, encodeNat (f s + g s) = encodeNat (bitsVal (R (R (R (runSteps plusStep
      (plusState (encodeNat (f s)) (encodeNat (g s)) false [])))))) := by
    intro s
    have e := plusCorrect (encodeNat (f s)) (encodeNat (g s)) [] false
      ((bitEncode (plusState (encodeNat (f s)) (encodeNat (g s)) false [])).length + 1)
      (by simp only [length_bitEncode_bits, plusState, pack, List.length_append, length_delimit]
          omega)
    simp only [bitsVal_encodeNat, List.length_nil, pow_zero, one_mul, bitsVal_nil,
      Nat.zero_add, Bool.toNat_false, add_zero] at e
    unfold runSteps
    rw [e]
  unfold PN
  rw [show (fun s => encodeNat (f s + g s)) = _ from funext key]
  exact h'

private lemma plt {f g : B → ℕ} (hf : PN f) (hg : PN g) :
    IsPolyTime fun s => decide (f s < g s) := by
  simpa only [decode_encodeNat] using polyNatLt hf hg

private lemma pchoice {f g : B → ℕ} {p : B → Bool}
    (hp : IsPolyTime p) (hf : PN f) (hg : PN g) : PN fun s => if p s then f s else g s := by
  unfold PN
  convert polyIte hp hf hg using 2 with s
  by_cases h : p s <;> simp [h]

private lemma pc (n : ℕ) : PN fun _ => n := polyConst _

private lemma dsize (x : B) : (decodeNat x).size ≤ x.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat] using
    length_normalizeNat_le x

private lemma addSize (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have ha : a < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_left _ _)
  have hb : b < 2 ^ max a.size b.size := Nat.size_le.mp (le_max_right _ _)
  omega


private abbrev Z := ℕ × ℕ

private lemma decCons {α : Type} [BitstringEncoding α] {x : B} {a : α} {xs : List α}
    (h : bitDecode x = some (a :: xs)) :
    x.isEmpty = false ∧ bitDecode (F x) = some a ∧ bitDecode (R x) = some xs := by
  have hx : x ≠ [] := by
    intro he
    subst x
    change some ([] : List α) = some (a :: xs) at h
    simp at h
  refine ⟨by simpa, ?_⟩
  cases he : undelimit x with
  | none => rw [decode_list_none_of_undelimit_none hx he] at h; contradiction
  | some p =>
    obtain ⟨b, r⟩ := p
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff x b r).mp he
    rw [decode_list_delimit] at h
    obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.mp hv
    cases e
    simp [F, R, hu, hv]

private lemma decNil {α : Type} [BitstringEncoding α] {x : B}
    (h : bitDecode x = some ([] : List α)) : x = [] := by
  by_contra hx
  cases he : undelimit x with
  | none => rw [decode_list_none_of_undelimit_none hx he] at h; contradiction
  | some p =>
    obtain ⟨b, r⟩ := p
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff x b r).mp he
    rw [decode_list_delimit] at h
    simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h

private def sumStep (p : B → B → ℕ) (shift : B → B) (s : B) :=
  let x := F s
  let y := F (R s)
  if x.isEmpty then s else pack (R x) (pack (shift y)
    (encodeNat (decodeNat (R (R s)) + p (F x) y)))

private def total (p : B → B → ℕ) (shift : B → B) (x y : B) :=
  decodeNat (R (R (runSteps (sumStep p shift) (pack x (pack y (encodeNat 0))))))

private lemma ptotal {p : B → B → ℕ} {shift : B → B}
    (hp : ∀ {x y : B → B}, IsPolyTime x → IsPolyTime y → PN fun s => p (x s) (y s))
    (hs : IsPolyTime shift)
    (hl : ∀ x y, (p x y).size + 2 * (shift y).length ≤ x.length + 2 * y.length + 5)
    (hs' : ∀ y, (shift y).length ≤ y.length)
    {x y : B → B} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    PN fun s => total p shift (x s) (y s) := by
  have h : IsPolyTime (runSteps (sumStep p shift)) := by
    apply prun
    · exact polyIte (polyFirstFrame.comp polyIsEmpty) pid
        (polyPack (polyFirstFrame.comp polyAfterFrame)
          (polyPack ((polyAfterFrame.comp polyFirstFrame).comp hs)
            (padd (pn (polyAfterFrame.comp polyAfterFrame))
              (hp (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame)))))
    · intro s
      unfold sumStep
      dsimp only
      split
      · omega
      · simp only [pack, List.length_append, length_delimit, F, R,
          BinaryNatEncoding.length_encodeNat]
        have := length_frames s
        have := length_frames (firstFrame s)
        have := length_frames (afterFrame s)
        have := hl (firstFrame (firstFrame s)) (firstFrame (afterFrame s))
        have := hs' (firstFrame (afterFrame s))
        have := dsize (afterFrame (afterFrame s))
        have := addSize (decodeNat (afterFrame (afterFrame s)))
          (p (firstFrame (firstFrame s)) (firstFrame (afterFrame s)))
        omega
  exact pn ((((polyPack hx (polyPack hy (pc 0))).comp h).comp polyAfterFrame).comp polyAfterFrame)

private lemma totalCorrect {α : Type} [BitstringEncoding α] (p : B → B → ℕ) (shift : B → B)
    (q : α → B → ℕ) (hq : ∀ x a y, bitDecode x = some a → p x y = q a y)
    {x : B} {xs : List α} (hx : bitDecode x = some xs) (y : B) :
    total p shift x y = (xs.foldl (fun t a => (shift t.1, t.2 + q a t.1)) (y, 0)).2 := by
  suffices h : ∀ (k v : ℕ) (x y : B) (xs : List α), bitDecode x = some xs → xs.length ≤ k →
      decodeNat (R (R ((sumStep p shift)^[k] (pack x (pack y (encodeNat v)))))) =
        (xs.foldl (fun t a => (shift t.1, t.2 + q a t.1)) (y, v)).2 by
    exact h _ 0 x y xs hx (by
      rw [length_bitEncode_bits]
      have := decoded_list_length_le hx
      simp only [pack, List.length_append, length_delimit]
      omega)
  intro k
  induction k with
  | zero =>
    intro v x y xs _ h
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, pack, R]
  | succ k ih =>
    intro v x y xs hd h
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      have := decNil hd
      subst x
      simpa [sumStep, F, R, pack] using ih v [] y [] hd (by simp)
    | cons a xs =>
      obtain ⟨he, ha, ht⟩ := decCons hd
      have e : sumStep p shift (pack x (pack y (encodeNat v))) =
          pack (R x) (pack (shift y) (encodeNat (v + q a y))) := by
        simp [sumStep, F, R, pack, show x.isEmpty = false from he,
          show p (firstFrame x) y = q a y from hq _ _ _ ha]
      rw [e]
      exact ih _ _ _ _ ht (by simpa using h)

/-! ### Decoding facts -/

private lemma natDec {b : B} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a := by
  have e : bitDecode (α := ℕ) b = some (decodeNat b) := rfl
  rw [e] at h
  exact Option.some.inj h

private lemma pairDec {b : B} {u v : ℕ} (h : bitDecode b = some (u, v)) :
    decodeNat (F b) = u ∧ decodeNat (R b) = v := by
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  exact ⟨natDec h1, natDec h2⟩

private lemma F_nil : F [] = [] := rfl

private lemma R_nil : R [] = [] := rfl

private lemma decodeNat_nil : decodeNat [] = 0 := rfl

private lemma memShort {α : Type} [BitstringEncoding α] {x : B} {as : List α}
    (h : bitDecode x = some as) {a : α} (ha : a ∈ as) :
    ∃ b : B, bitDecode b = some a ∧ b.length ≤ x.length := by
  classical
  have ex : ∀ a : α, ∃ k, ∃ b : B, bitDecode b = some a ∧ b.length = k :=
    fun a => ⟨_, bitEncode a, bitDecode_bitEncode a, rfl⟩
  have hs := sum_le_of_decode (fun a => Nat.find (ex a))
    (fun b a hb => Nat.find_min' (ex a) ⟨b, hb, rfl⟩) h
  obtain ⟨b, hb, hl⟩ := Nat.find_spec (ex a)
  refine ⟨b, hb, ?_⟩
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun a => Nat.find (ex a)) ha)
  omega

private abbrev Row := List Bool × Bool
private abbrev Inst := TrainingThreeNodeNeuralNetworkInstance
private abbrev Node := List Z × Z
private abbrev Cert := Node × Node × ℕ × ℕ × ℕ × ℕ

/-- The integer `a - b` represented by a pair `(a, b)` of naturals. -/
private def intOf (p : Z) : ℤ := (p.1 : ℤ) - p.2

/-! ### Dot products with a bit vector -/

private def dotW (sel : Z → ℕ) : List Bool → List Z → ℕ
  | [], _ => 0
  | b :: bs, N => (if b then sel (N.headD (0, 0)) else 0) + dotW sel bs N.tail

private lemma dot_int (bs : List Bool) (N : List Z) :
    (dotW Prod.fst bs N : ℤ) - dotW Prod.snd bs N =
      ∑ j : Fin bs.length, if bs.getD j false then intOf (N.getD j (0, 0)) else 0 := by
  induction bs generalizing N with
  | nil => simp [dotW]
  | cons b bs ih =>
    have h1 : ∀ j : ℕ, N.getD (j + 1) (0, 0) = N.tail.getD j (0, 0) := by
      intro j
      cases N <;> simp
    have h2 : N.getD 0 (0, 0) = N.headD (0, 0) := by cases N <;> simp
    have hs := Fin.sum_univ_succ (n := bs.length) fun j : Fin (bs.length + 1) =>
      if (b :: bs).getD j false then intOf (N.getD j (0, 0)) else 0
    rw [show (∑ j : Fin (b :: bs).length,
      if (b :: bs).getD j false then intOf (N.getD j (0, 0)) else 0) = _ from hs]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, h1, h2]
    rw [← ih N.tail]
    cases b
    · simp [dotW]
    · simp [dotW, intOf]
      ring

private lemma dot_int' (n : ℕ) (bs : List Bool) (N : List Z) (hl : bs.length = n) :
    (dotW Prod.fst bs N : ℤ) - dotW Prod.snd bs N =
      ∑ j : Fin n, if bs.getD j false then intOf (N.getD j (0, 0)) else 0 := by
  subst hl
  exact dot_int bs N

/-- The hidden output of a node with integer weights `N` and threshold `T` on the bits `bs`. -/
private def hidSem (N : List Z) (T : Z) (bs : List Bool) : Bool :=
  decide (T.1 + dotW Prod.snd bs N < T.2 + dotW Prod.fst bs N)

private lemma hidSem_int (n : ℕ) (N : List Z) (T : Z) (bs : List Bool) (hl : bs.length = n) :
    hidSem N T bs = decide (intOf T <
      ∑ j : Fin n, if bs.getD j false then intOf (N.getD j (0, 0)) else 0) := by
  rw [← dot_int' n bs N hl]
  unfold hidSem intOf
  apply decide_eq_decide.mpr
  omega

private lemma hidSem_real (n : ℕ) (N : List Z) (T : Z) (bs : List Bool) (hl : bs.length = n) :
    hidSem N T bs = decide ((intOf T : ℝ) <
      (fun j : Fin n => (intOf (N.getD j (0, 0)) : ℝ)) ⬝ᵥ inputs n bs) := by
  rw [hidSem_int n N T bs hl]
  have e : (fun j : Fin n => (intOf (N.getD j (0, 0)) : ℝ)) ⬝ᵥ inputs n bs =
      ((∑ j : Fin n, if bs.getD j false then intOf (N.getD j (0, 0)) else 0 : ℤ) : ℝ) := by
    simp only [dotProduct, inputs]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [e]
  exact decide_eq_decide.mpr Int.cast_lt.symm

private lemma threshold_eq {m : ℕ} (a : Fin m → ℝ) (t : ℝ) (z : Fin m → ℝ) :
    threshold a t z = (sign (decide (t < a ⬝ᵥ z)) : ℝ) := by
  unfold threshold sign
  by_cases h : t < a ⬝ᵥ z <;> simp [h]

private lemma sign_inj {u v : Bool} (h : (sign u : ℝ) = sign v) : u = v := by
  cases u <;> cases v <;> first | rfl | (norm_num [sign] at h)

/-! ### The output node -/

/-- The truth table of XOR or of XNOR. -/
private def XorLike (g : Bool → Bool → Bool) : Prop :=
  g true true = g false false ∧ g true false = g false true ∧ g true true ≠ g true false

private def xorB (g : Bool → Bool → Bool) : Bool :=
  (g true true == g false false) && (g true false == g false true) &&
    !(g true true == g true false)

private lemma xorB_iff (g : Bool → Bool → Bool) : xorB g = true ↔ XorLike g := by
  unfold xorB XorLike
  generalize g true true = p
  generalize g true false = q
  generalize g false true = r
  generalize g false false = s
  cases p <;> cases q <;> cases r <;> cases s <;> decide

/-- Every truth table other than XOR and XNOR is computed by a threshold node on `±1` inputs. -/
private lemma realize (g : Bool → Bool → Bool) (hg : ¬ XorLike g) :
    ∃ c : Fin 2 → ℝ, ∃ c₀ : ℝ, ∀ u v : Bool,
      threshold c c₀ ![sign u, sign v] = (sign (g u v) : ℝ) := by
  refine ⟨![((sign (g true true) : ℝ) + sign (g true false) - sign (g false true) -
      sign (g false false)) / 4,
    ((sign (g true true) : ℝ) - sign (g true false) + sign (g false true) -
      sign (g false false)) / 4],
    -((sign (g true true) : ℝ) + sign (g true false) + sign (g false true) +
      sign (g false false)) / 4, fun u v => ?_⟩
  rw [threshold_eq]
  congr 1
  revert hg
  unfold XorLike
  cases u <;> cases v
  all_goals
    generalize g true true = p
    generalize g true false = q
    generalize g false true = r
    generalize g false false = s
    cases p <;> cases q <;> cases r <;> cases s <;> norm_num [sign, dotProduct, Fin.sum_univ_two]

/-- The truth table of a real threshold node on `±1` inputs. -/
private noncomputable def gOf (c : Fin 2 → ℝ) (c₀ : ℝ) (u v : Bool) : Bool :=
  decide (c₀ < c ⬝ᵥ ![sign u, sign v])

private lemma gOf_not_xor (c : Fin 2 → ℝ) (c₀ : ℝ) : ¬ XorLike (gOf c c₀) := by
  have k : ∀ u v : Bool, gOf c c₀ u v = true ↔
      c₀ < c 0 * (if u then 1 else -1) + c 1 * (if v then 1 else -1) := by
    intro u v
    simp [gOf, dotProduct, Fin.sum_univ_two, sign]
  have s11 := k true true
  have s10 := k true false
  have s01 := k false true
  have s00 := k false false
  rintro ⟨h1, h2, h3⟩
  rw [← h1] at s00
  rw [← h2] at s01
  cases hb : gOf c c₀ true true <;> cases hb' : gOf c c₀ true false <;>
    simp only [hb, hb'] at s11 s00 s10 s01 h3 <;> simp at s11 s00 s10 s01 h3 <;> linarith

/-! ### Short integer weights -/

private def featZ (n : ℕ) (bs : List Bool) (o : Option (Fin n)) : ℤ :=
  o.elim (-1) fun j => if bs.getD j false then 1 else 0

private lemma featZ_abs (n : ℕ) (bs : List Bool) (o : Option (Fin n)) :
    |featZ n bs o| ≤ 1 := by
  cases o with
  | none => simp [featZ]
  | some j =>
    simp only [featZ, Option.elim]
    split_ifs <;> simp

private lemma sum_feat_real (n : ℕ) (bs : List Bool) (v : Option (Fin n) → ℝ) :
    ∑ o, v o * (featZ n bs o : ℝ) = (fun j => v (some j)) ⬝ᵥ inputs n bs - v none := by
  rw [Fintype.sum_option]
  simp only [featZ, Option.elim, dotProduct, inputs]
  push_cast
  ring

private lemma sum_feat_int (n : ℕ) (bs : List Bool) (V : Option (Fin n) → ℤ) :
    ∑ o, V o * featZ n bs o =
      (∑ j : Fin n, if bs.getD j false then V (some j) else 0) - V none := by
  rw [Fintype.sum_option]
  simp only [featZ, Option.elim, mul_ite, mul_one, mul_zero, mul_neg]
  ring

private lemma exists_margin (rows : List Row) (f : Row → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e ∈ rows, 0 < f e → δ ≤ f e := by
  induction rows with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons e rows ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases he : 0 < f e
    · refine ⟨min δ (f e), lt_min hδ he, fun e' he' hp => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h e' he' hp)
    · refine ⟨δ, hδ, fun e' he' hp => ?_⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact absurd hp he
      · exact h e' he' hp

private lemma exists_real (n : ℕ) (rows : List Row) (a : Fin n → ℝ) (t : ℝ) :
    ∃ v : Option (Fin n) → ℝ, ∀ e ∈ rows,
      (t < a ⬝ᵥ inputs n e.1 → 1 ≤ ∑ o, v o * (featZ n e.1 o : ℝ)) ∧
      (¬ t < a ⬝ᵥ inputs n e.1 → ∑ o, v o * (featZ n e.1 o : ℝ) ≤ -1) := by
  obtain ⟨δ, hδ, hm⟩ := exists_margin rows fun e => a ⬝ᵥ inputs n e.1 - t
  refine ⟨fun o => o.elim (2 / δ * t + 1) fun j => 2 / δ * a j, fun e he => ?_⟩
  rw [sum_feat_real]
  simp only [Option.elim]
  have hsc : (fun j => 2 / δ * a j) ⬝ᵥ inputs n e.1 = 2 / δ * (a ⬝ᵥ inputs n e.1) := by
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  rw [hsc]
  have key : 2 / δ * (a ⬝ᵥ inputs n e.1) - (2 / δ * t + 1) =
      2 / δ * (a ⬝ᵥ inputs n e.1 - t) - 1 := by ring
  rw [key]
  constructor
  · intro h
    have h1 := hm e he (by linarith)
    have h2 : 2 ≤ 2 / δ * (a ⬝ᵥ inputs n e.1 - t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    linarith
  · intro h
    have h2 : 2 / δ * (a ⬝ᵥ inputs n e.1 - t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [not_lt.mp h])
    linarith

private def sgZ (b : Bool) : ℤ := if b then 1 else -1

private abbrev Idx (n m : ℕ) := (Option (Fin n) ⊕ Option (Fin n)) ⊕ Fin m

private theorem exists_rat (n : ℕ) (rows : List Row) (σ : Row → Bool)
    (v : Option (Fin n) → ℝ)
    (hv : ∀ e ∈ rows, (σ e = true → 1 ≤ ∑ o, v o * (featZ n e.1 o : ℝ)) ∧
      (σ e = false → ∑ o, v o * (featZ n e.1 o : ℝ) ≤ -1)) :
    ∃ q : Idx n rows.length → ℚ, (∀ e ∈ rows,
      (σ e = true →
        1 ≤ ∑ o, (q (.inl (.inl o)) - q (.inl (.inr o))) * (featZ n e.1 o : ℚ)) ∧
      (σ e = false →
        ∑ o, (q (.inl (.inl o)) - q (.inl (.inr o))) * (featZ n e.1 o : ℚ) ≤ -1)) ∧
      ∀ k, (q k).num.natAbs.size ≤ (2 * n + 2 * rows.length + 4) ^ 2 ∧
        (q k).den.size ≤ (2 * n + 2 * rows.length + 4) ^ 2 := by
  classical
  let A : Matrix (Fin rows.length) (Idx n rows.length) ℤ := fun k i =>
    Sum.elim (Sum.elim (fun o => featZ n (rows[k.1]'k.2).1 o)
      (fun o => -featZ n (rows[k.1]'k.2).1 o))
      (fun k' => if k' = k then -sgZ (σ (rows[k.1]'k.2)) else 0) i
  let b : Fin rows.length → ℤ := fun k => sgZ (σ (rows[k.1]'k.2))
  have hsg : ∀ c, |sgZ c| ≤ 1 := by intro c; cases c <;> simp [sgZ]
  have hA : ∀ k i, |A k i| ≤ 2 ^ 0 := by
    intro k i
    rcases i with (o | o) | k'
    · simpa [A] using featZ_abs n (rows[k.1]'k.2).1 o
    · simpa [A] using featZ_abs n (rows[k.1]'k.2).1 o
    · simp only [A, Sum.elim_inr]
      split_ifs
      · simpa using hsg (σ (rows[k.1]'k.2))
      · simp
  have hb : ∀ k, |b k| ≤ 2 ^ 0 := fun k => by simpa using hsg (σ (rows[k.1]'k.2))
  let xR : Idx n rows.length → ℝ :=
    Sum.elim (Sum.elim (fun o => max (v o) 0) (fun o => max (-v o) 0))
      (fun k => (sgZ (σ (rows[k.1]'k.2)) : ℝ) *
        ∑ o, v o * (featZ n (rows[k.1]'k.2).1 o : ℝ) - 1)
  have hx : 0 ≤ xR := by
    rintro ((o | o) | k)
    · exact le_max_right _ _
    · exact le_max_right _ _
    · change 0 ≤ (sgZ (σ (rows[k.1]'k.2)) : ℝ) *
        ∑ o, v o * (featZ n (rows[k.1]'k.2).1 o : ℝ) - 1
      have h := hv (rows[k.1]'k.2) (List.getElem_mem _)
      cases hc : σ (rows[k.1]'k.2)
      · have h2 := h.2 hc
        simp only [sgZ, Bool.false_eq_true, ↓reduceIte]
        push_cast
        linarith
      · have h2 := h.1 hc
        simp only [sgZ, ↓reduceIte]
        push_cast
        linarith
  have hAx : (A.map (Int.cast : ℤ → ℝ)).mulVec xR = fun k => (b k : ℝ) := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    simp only [Fintype.sum_sum_type, A, xR, b, Sum.elim_inl, Sum.elim_inr]
    rw [Fintype.sum_eq_single k (fun k' hk' => by simp [hk'])]
    have key : ∀ o, ((featZ n (rows[k.1]'k.2).1 o : ℤ) : ℝ) * max (v o) 0 +
        ((-featZ n (rows[k.1]'k.2).1 o : ℤ) : ℝ) * max (-v o) 0 =
        v o * featZ n (rows[k.1]'k.2).1 o := by
      intro o
      rcases le_total (v o) 0 with h | h
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
        push_cast
        ring
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
        push_cast
        ring
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun o _ => key o]
    cases σ (rows[k.1]'k.2) <;>
      simp only [sgZ, Bool.false_eq_true, ↓reduceIte] <;>
      push_cast <;> ring
  obtain ⟨q, hq0, hq, hqs⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le A b 0 hA hb hx hAx
  have hcard : Fintype.card (Idx n rows.length) + Fintype.card (Fin rows.length) + 0 + 2 =
      2 * n + 2 * rows.length + 4 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    ring
  refine ⟨q, fun e he => ?_, fun k => by rw [← hcard]; exact hqs k⟩
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he
  have hq' := congrFun hq ⟨r, hr⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hq'
  simp only [Fintype.sum_sum_type, A, b, Sum.elim_inl, Sum.elim_inr] at hq'
  rw [Fintype.sum_eq_single (⟨r, hr⟩ : Fin rows.length) (fun k' hk' => by simp [hk'])] at hq'
  have hslack : 0 ≤ q (.inr ⟨r, hr⟩) := hq0 _
  have hsum : ∑ o, (q (.inl (.inl o)) - q (.inl (.inr o))) * (featZ n rows[r].1 o : ℚ) =
      ∑ o, ((featZ n rows[r].1 o : ℤ) : ℚ) * q (.inl (.inl o)) +
        ∑ o, -((featZ n rows[r].1 o : ℤ) : ℚ) * q (.inl (.inr o)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    ring
  rw [hsum]
  cases hc : σ rows[r]
  · rw [hc] at hq'
    simp only [sgZ, Bool.false_eq_true, ↓reduceIte] at hq'
    push_cast at hq'
    exact ⟨fun h => absurd h (by simp), fun _ => by linarith⟩
  · rw [hc] at hq'
    simp only [sgZ, ↓reduceIte] at hq'
    push_cast at hq'
    exact ⟨fun _ => by linarith, fun h => absurd h (by simp)⟩

private theorem exists_int {ι : Type} [Fintype ι] (q : ι → ℚ) (L : ℕ)
    (hq : ∀ k, (q k).num.natAbs.size ≤ L ∧ (q k).den.size ≤ L) :
    ∃ D : ℕ, 0 < D ∧ ∃ z : ι → ℤ, ∀ k, (z k : ℚ) = q k * D ∧
      (z k).natAbs < 2 ^ (Fintype.card ι * L + L) := by
  let D : ℕ := ∏ k, (q k).den
  have hD : 0 < D := Finset.prod_pos fun k _ => (q k).den_pos
  have hdvd : ∀ k, (q k).den ∣ D := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have hden : ∀ k, (q k).den < 2 ^ L := fun k => Nat.size_le.mp (hq k).2
  have hnum : ∀ k, (q k).num.natAbs < 2 ^ L := fun k => Nat.size_le.mp (hq k).1
  have hDle : D ≤ 2 ^ (Fintype.card ι * L) := by
    calc D ≤ (2 ^ L) ^ (Finset.univ : Finset ι).card :=
          Finset.prod_le_pow_card _ _ _ fun k _ => (hden k).le
      _ = 2 ^ (Fintype.card ι * L) := by rw [Finset.card_univ, ← pow_mul, mul_comm]
  refine ⟨D, hD, fun k => (q k).num * ((D / (q k).den : ℕ) : ℤ), fun k => ⟨?_, ?_⟩⟩
  · have hd : ((q k).den : ℚ) ≠ 0 := by exact_mod_cast (q k).den_ne_zero
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div (hdvd k) hd]
    conv_rhs => rw [← Rat.num_div_den (q k)]
    ring
  · rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add, mul_comm (2 ^ (Fintype.card ι * L))]
    have h2 : (q k).num.natAbs * (D / (q k).den) ≤
        (q k).num.natAbs * 2 ^ (Fintype.card ι * L) :=
      Nat.mul_le_mul_left _ ((Nat.div_le_self D (q k).den).trans hDle)
    have h3 : (q k).num.natAbs * 2 ^ (Fintype.card ι * L) < 2 ^ L * 2 ^ (Fintype.card ι * L) :=
      Nat.mul_lt_mul_of_pos_right (hnum k) (by positivity)
    exact lt_of_le_of_lt h2 h3

private def toZ (z : ℤ) : Z := (z.toNat, (-z).toNat)

private lemma intOf_toZ (z : ℤ) : intOf (toZ z) = z := Int.toNat_sub_toNat_neg z

private lemma toZ_size (z : ℤ) (K : ℕ) (h : z.natAbs < 2 ^ K) :
    (toZ z).1.size ≤ K ∧ (toZ z).2.size ≤ K := by
  have t1 : z.toNat ≤ z.natAbs := by omega
  have t2 : (-z).toNat ≤ z.natAbs := by omega
  exact ⟨Nat.size_le.mpr (t1.trans_lt h), Nat.size_le.mpr (t2.trans_lt h)⟩

/-- The bit-size bound on the integers of a short node certificate. -/
private abbrev nodeBound (n m : ℕ) : ℕ :=
  (2 * n + 2 + m) * (2 * n + 2 * m + 4) ^ 2 + (2 * n + 2 * m + 4) ^ 2 + 1

private theorem exists_node (n : ℕ) (rows : List Row) (hlen : ∀ e ∈ rows, e.1.length = n)
    (a : Fin n → ℝ) (t : ℝ) :
    ∃ N : List Z, ∃ T : Z, N.length = n ∧
      (∀ z ∈ T :: N, z.1.size ≤ nodeBound n rows.length ∧ z.2.size ≤ nodeBound n rows.length) ∧
      ∀ e ∈ rows, hidSem N T e.1 = decide (t < a ⬝ᵥ inputs n e.1) := by
  obtain ⟨v, hv⟩ := exists_real n rows a t
  obtain ⟨q, hq, hqs⟩ := exists_rat n rows (fun e => decide (t < a ⬝ᵥ inputs n e.1)) v
    (fun e he => ⟨fun h => (hv e he).1 (of_decide_eq_true h),
      fun h => (hv e he).2 (of_decide_eq_false h)⟩)
  obtain ⟨D, hD, z, hz⟩ := exists_int q _ hqs
  have hcard : Fintype.card (Idx n rows.length) = 2 * n + 2 + rows.length := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    ring
  let V : Option (Fin n) → ℤ := fun o => z (.inl (.inl o)) - z (.inl (.inr o))
  have hV : ∀ o, (V o : ℚ) = (q (.inl (.inl o)) - q (.inl (.inr o))) * D := by
    intro o
    simp only [V]
    push_cast
    rw [(hz _).1, (hz _).1]
    ring
  have hVabs : ∀ o, (V o).natAbs < 2 ^ (nodeBound n rows.length) := by
    intro o
    have h1 := Int.natAbs_sub_le (z (.inl (.inl o))) (z (.inl (.inr o)))
    have h2 := (hz (.inl (.inl o))).2
    have h3 := (hz (.inl (.inr o))).2
    rw [hcard] at h2 h3
    have hK : 2 ^ (nodeBound n rows.length) = 2 ^ ((2 * n + 2 + rows.length) *
        (2 * n + 2 * rows.length + 4) ^ 2 + (2 * n + 2 * rows.length + 4) ^ 2) * 2 :=
      pow_succ _ _
    rw [hK]
    simp only [V]
    omega
  refine ⟨List.ofFn fun j => toZ (V (some j)), toZ (V none), by simp, ?_, fun e he => ?_⟩
  · intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact toZ_size _ _ (hVabs none)
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
      exact toZ_size _ _ (hVabs (some j))
  · have hl := hlen e he
    rw [hidSem_int n _ _ e.1 hl, intOf_toZ]
    have hget : ∀ j : Fin n,
        intOf ((List.ofFn fun j => toZ (V (some j))).getD j (0, 0)) = V (some j) := by
      intro j
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp [intOf_toZ]
    simp only [hget]
    have hsum := sum_feat_int n e.1 V
    have hq' := hq e he
    have hcast : ((∑ o, V o * featZ n e.1 o : ℤ) : ℚ) =
        D * ∑ o, (q (.inl (.inl o)) - q (.inl (.inr o))) * (featZ n e.1 o : ℚ) := by
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [hV]
      ring
    have hDq : (0 : ℚ) < D := by exact_mod_cast hD
    by_cases ht : t < a ⬝ᵥ inputs n e.1
    · have h1 := hq'.1 (decide_eq_true ht)
      have h4 : (0 : ℚ) < ((∑ o, V o * featZ n e.1 o : ℤ) : ℚ) := by
        rw [hcast]
        nlinarith
      have h5 : 0 < ∑ o, V o * featZ n e.1 o := by exact_mod_cast h4
      rw [decide_eq_true ht]
      apply decide_eq_true
      linarith
    · have h1 := hq'.2 (decide_eq_false ht)
      have h4 : ((∑ o, V o * featZ n e.1 o : ℤ) : ℚ) < 0 := by
        rw [hcast]
        nlinarith
      have h5 : ∑ o, V o * featZ n e.1 o < 0 := by exact_mod_cast h4
      rw [decide_eq_false ht]
      apply decide_eq_false
      linarith

/-! ### The verifier -/

private def posP (bb y : B) : ℕ := if bb.headD false then decodeNat (F (F y)) else 0

private def negP (bb y : B) : ℕ := if bb.headD false then decodeNat (R (F y)) else 0

private def posQ (b : Bool) (y : B) : ℕ := if b then decodeNat (F (F y)) else 0

private def negQ (b : Bool) (y : B) : ℕ := if b then decodeNat (R (F y)) else 0

private lemma posP_eq : ∀ x b y, bitDecode (α := Bool) x = some b → posP x y = posQ b y := by
  intro x b y h
  rw [bool_eq_of_decode h]
  rfl

private lemma negP_eq : ∀ x b y, bitDecode (α := Bool) x = some b → negP x y = negQ b y := by
  intro x b y h
  rw [bool_eq_of_decode h]
  rfl

private lemma foldQ (q : Bool → B → ℕ) (sel : Z → ℕ)
    (hq : ∀ b y z N, bitDecode (α := List Z) y = some (z :: N) →
      q b y = if b then sel z else 0)
    (hq0 : ∀ b, q b [] = if b then sel (0, 0) else 0) :
    ∀ (bs : List Bool) (y : B) (N : List Z) (v : ℕ), bitDecode y = some N →
      (bs.foldl (fun t a => (R t.1, t.2 + q a t.1)) (y, v)).2 = v + dotW sel bs N := by
  intro bs
  induction bs with
  | nil => intro y N v _; simp [dotW]
  | cons a bs ih =>
    intro y N v hy
    rw [List.foldl_cons]
    dsimp only
    cases N with
    | nil =>
      have := decNil hy
      subst this
      rw [R_nil, ih [] [] _ hy, hq0]
      simp only [dotW, List.headD_nil, List.tail_nil]
      omega
    | cons z N =>
      obtain ⟨-, -, ht⟩ := decCons hy
      rw [ih _ _ _ ht, hq a y z N hy]
      simp only [dotW, List.headD_cons, List.tail_cons]
      omega

private lemma hqpos : ∀ b y z N, bitDecode (α := List Z) y = some (z :: N) →
    posQ b y = if b then z.1 else 0 := by
  intro b y z N hy
  obtain ⟨-, hz, -⟩ := decCons hy
  obtain ⟨u, v⟩ := z
  obtain ⟨h1, -⟩ := pairDec hz
  simp only [posQ, h1]

private lemma hqneg : ∀ b y z N, bitDecode (α := List Z) y = some (z :: N) →
    negQ b y = if b then z.2 else 0 := by
  intro b y z N hy
  obtain ⟨-, hz, -⟩ := decCons hy
  obtain ⟨u, v⟩ := z
  obtain ⟨-, h2⟩ := pairDec hz
  simp only [negQ, h2]

private lemma hqpos0 (b : Bool) : posQ b [] = if b then (0, 0).1 else 0 := by
  simp only [posQ, F_nil, decodeNat_nil]

private lemma hqneg0 (b : Bool) : negQ b [] = if b then (0, 0).2 else 0 := by
  simp only [negQ, F_nil, R_nil, decodeNat_nil]

/-- The hidden output of the node `node` on the example `r`, computed from bit strings. -/
private def hid (r node : B) : Bool :=
  decide (decodeNat (F (R node)) + total negP R (F r) (F node) <
    decodeNat (R (R node)) + total posP R (F r) (F node))

private lemma hid_eq {r node : B} {e : Row} {N : List Z} {T : Z}
    (hr : bitDecode r = some e) (hn : bitDecode node = some (N, T)) :
    hid r node = hidSem N T e.1 := by
  obtain ⟨bs, lab⟩ := e
  obtain ⟨h1, -⟩ := decode_pair_fields hr
  obtain ⟨hN, hT⟩ := decode_pair_fields hn
  obtain ⟨T1, T2⟩ := T
  obtain ⟨hT1, hT2⟩ := pairDec hT
  have e1 := totalCorrect posP R posQ posP_eq h1 (F node)
  have e2 := totalCorrect negP R negQ negP_eq h1 (F node)
  rw [foldQ posQ Prod.fst hqpos hqpos0 bs (F node) N 0 hN] at e1
  rw [foldQ negQ Prod.snd hqneg hqneg0 bs (F node) N 0 hN] at e2
  simp only [hid, hidSem, e1, e2, hT1, hT2, Nat.zero_add]

/-- The truth table `k` of the output node: entry `(u, v)` is `true` when its natural is
positive. -/
private def gSem (k : ℕ × ℕ × ℕ × ℕ) (u v : Bool) : Bool :=
  if u then (if v then decide (0 < k.1) else decide (0 < k.2.1))
  else (if v then decide (0 < k.2.2.1) else decide (0 < k.2.2.2))

private def gv (gq : B) (u v : Bool) : Bool :=
  if u then (if v then decide (0 < decodeNat (F gq)) else decide (0 < decodeNat (F (R gq))))
  else (if v then decide (0 < decodeNat (F (R (R gq))))
    else decide (0 < decodeNat (R (R (R gq)))))

private lemma gv_eq {gq : B} {k : ℕ × ℕ × ℕ × ℕ} (h : bitDecode gq = some k) :
    gv gq = gSem k := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  obtain ⟨h1, h2⟩ := decode_pair_fields h
  obtain ⟨h3, h4⟩ := decode_pair_fields h2
  obtain ⟨h5, h6⟩ := decode_pair_fields h4
  funext u v
  simp only [gv, gSem, natDec h1, natDec h3, natDec h5, natDec h6]

private def rowOK (w r : B) : Bool :=
  gv (R (R w)) (hid r (F w)) (hid r (F (R w))) == (R r).headD false

private def verifyRaw (x w : B) : Bool :=
  (bitDecode (α := Inst) x).isSome && (bitDecode (α := Cert) w).isSome &&
    allF (fun nb row => frameCountEq nb (F row)) (F x) (R x) &&
    !xorB (gv (R (R w))) && allF rowOK w (R x)

private def verify (q : B × B) : Bool := verifyRaw q.1 q.2

/-! ### The verifier is polynomial-time -/

private lemma pposP {x y : B → B} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    PN fun s => posP (x s) (y s) :=
  pchoice (polyHead hx) (pn ((hy.comp polyFirstFrame).comp polyFirstFrame)) (pc 0)

private lemma pnegP {x y : B → B} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    PN fun s => negP (x s) (y s) :=
  pchoice (polyHead hx) (pn ((hy.comp polyFirstFrame).comp polyAfterFrame)) (pc 0)

private lemma sizePos (x y : B) :
    (posP x y).size + 2 * (R y).length ≤ x.length + 2 * y.length + 5 := by
  have h : posP x y ≤ decodeNat (F (F y)) := by unfold posP; split <;> omega
  have := Nat.size_le_size h
  have := dsize (F (F y))
  have := length_frames y
  have := length_frames (F y)
  simp only [F, R] at *
  omega

private lemma sizeNeg (x y : B) :
    (negP x y).size + 2 * (R y).length ≤ x.length + 2 * y.length + 5 := by
  have h : negP x y ≤ decodeNat (R (F y)) := by unfold negP; split <;> omega
  have := Nat.size_le_size h
  have := dsize (R (F y))
  have := length_frames y
  have := length_frames (F y)
  simp only [F, R] at *
  omega

private lemma phid {r node : B → B} (hr : IsPolyTime r) (hn : IsPolyTime node) :
    IsPolyTime fun s => hid (r s) (node s) :=
  plt (padd (pn ((hn.comp polyAfterFrame).comp polyFirstFrame))
      (ptotal (fun hx hy => pnegP hx hy) polyAfterFrame (fun a b => sizeNeg a b)
        length_afterFrame_le (hr.comp polyFirstFrame) (hn.comp polyFirstFrame)))
    (padd (pn ((hn.comp polyAfterFrame).comp polyAfterFrame))
      (ptotal (fun hx hy => pposP hx hy) polyAfterFrame (fun a b => sizePos a b)
        length_afterFrame_le (hr.comp polyFirstFrame) (hn.comp polyFirstFrame)))

private lemma pdpos {f : B → B} (hf : IsPolyTime f) :
    IsPolyTime fun s => decide (0 < decodeNat (f s)) :=
  plt (pc 0) (pn hf)

private lemma pgv {g : B → B} {u v : B → Bool} (hg : IsPolyTime g) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => gv (g s) (u s) (v s) :=
  polyIteB hu (polyIteB hv (pdpos (hg.comp polyFirstFrame))
      (pdpos ((hg.comp polyAfterFrame).comp polyFirstFrame)))
    (polyIteB hv (pdpos (((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame))
      (pdpos (((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame)))

private def xorRaw (gq : B) : Bool :=
  (decide (0 < decodeNat (F gq)) == decide (0 < decodeNat (R (R (R gq))))) &&
    (decide (0 < decodeNat (F (R gq))) == decide (0 < decodeNat (F (R (R gq))))) &&
    !(decide (0 < decodeNat (F gq)) == decide (0 < decodeNat (F (R gq))))

private lemma xorRaw_eq (gq : B) : xorB (gv gq) = xorRaw gq := rfl

private lemma pxor {g : B → B} (hg : IsPolyTime g) : IsPolyTime fun s => xorB (gv (g s)) := by
  simp only [xorRaw_eq]
  have a := pdpos (hg.comp polyFirstFrame)
  have b := pdpos ((hg.comp polyAfterFrame).comp polyFirstFrame)
  have c := pdpos (((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame)
  have d := pdpos (((hg.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame)
  exact combine Bool.and (combine Bool.and (combine (· == ·) a d) (combine (· == ·) b c))
    (polyNotB (combine (· == ·) a b))

private lemma prowOK {x y : B → B} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => rowOK (x s) (y s) :=
  combine (· == ·) (pgv ((hx.comp polyAfterFrame).comp polyAfterFrame)
      (phid hy (hx.comp polyFirstFrame)) (phid hy ((hx.comp polyAfterFrame).comp polyFirstFrame)))
    (polyHead (hy.comp polyAfterFrame))

private lemma pInst : PolyDecodable Inst :=
  polyDecodable_prod polyDecodable_nat (polyDecodable_list
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_bool))

private lemma pZ : PolyDecodable Z := polyDecodable_prod polyDecodable_nat polyDecodable_nat

private lemma pNode : PolyDecodable Node := polyDecodable_prod (polyDecodable_list pZ) pZ

private lemma pCert : PolyDecodable Cert :=
  polyDecodable_prod pNode (polyDecodable_prod pNode (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat))))

private lemma pverifyRaw {x w : B → B} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => verifyRaw (x s) (w s) := by
  have d1 := pInst x hx
  have d2 := pCert w hw
  have a1 : IsPolyTime fun s =>
      allF (fun nb row => frameCountEq nb (F row)) (F (x s)) (R (x s)) :=
    polyAllF (P := fun nb row => frameCountEq nb (F row))
      (polyFrameCountEq polyFirstFrame (polyAfterFrame.comp polyFirstFrame))
      (hx.comp polyFirstFrame) (hx.comp polyAfterFrame)
  have a2 : IsPolyTime fun s => xorB (gv (R (R (w s)))) :=
    pxor ((hw.comp polyAfterFrame).comp polyAfterFrame)
  have a3 : IsPolyTime fun s => allF rowOK (w s) (R (x s)) :=
    polyAllF (P := rowOK) (prowOK polyFirstFrame polyAfterFrame) hw (hx.comp polyAfterFrame)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and d1 d2) a1)
    (polyNotB a2)) a3

private lemma polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine polyFromRaw (pverifyRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) ?_
  rintro ⟨x, w⟩
  change verifyRaw (unframeBits (F (delimit (bitEncode x) ++ bitEncode w)))
    (unframeBits (R (delimit (bitEncode x) ++ bitEncode w))) = verifyRaw x w
  simp only [F, R, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

/-! ### Soundness -/

private lemma lengths {x : B} {n : ℕ} {rows : List Row} (hn : decodeNat (F x) = n)
    (hrows : bitDecode (α := List Row) (R x) = some rows) :
    allF (fun nb row => frameCountEq nb (F row)) (F x) (R x) =
      rows.all fun e => decide (e.1.length = n) := by
  rw [allF_decode (Q := fun e : Row => decide (e.1.length = n)) hrows]
  intro b a hb
  obtain ⟨cs, b1⟩ := a
  rw [frameCountEq_decode (decode_pair_fields hb).1, hn]

private lemma rowsOK {w x : B} {rows : List Row} {N1 N2 : List Z} {T1 T2 : Z}
    {k : ℕ × ℕ × ℕ × ℕ} (hrows : bitDecode (α := List Row) (R x) = some rows)
    (hw1 : bitDecode (F w) = some (N1, T1)) (hw3 : bitDecode (F (R w)) = some (N2, T2))
    (hw4 : bitDecode (R (R w)) = some k) :
    allF rowOK w (R x) =
      rows.all fun e => gSem k (hidSem N1 T1 e.1) (hidSem N2 T2 e.1) == e.2 := by
  rw [allF_decode (Q := fun e : Row => gSem k (hidSem N1 T1 e.1) (hidSem N2 T2 e.1) == e.2)
    hrows]
  intro b a hb
  obtain ⟨cs, b1⟩ := a
  simp only [rowOK, gv_eq hw4, hid_eq hb hw1, hid_eq hb hw3,
    bool_eq_of_decode (decode_pair_fields hb).2, List.headD_cons]

private lemma sound {x w : B} (h : verifyRaw x w = true) :
    trainingThreeNodeNeuralNetworkDec x = true := by
  simp only [verifyRaw, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩ := h
  obtain ⟨⟨n, rows⟩, hi⟩ := Option.isSome_iff_exists.mp c1
  obtain ⟨⟨⟨N1, T1⟩, ⟨N2, T2⟩, k⟩, hc⟩ := Option.isSome_iff_exists.mp c2
  obtain ⟨hn, hrows⟩ := decode_pair_fields hi
  obtain ⟨hw1, hw2⟩ := decode_pair_fields hc
  obtain ⟨hw3, hw4⟩ := decode_pair_fields hw2
  rw [lengths (natDec hn) hrows] at c3
  rw [rowsOK hrows hw1 hw3 hw4] at c5
  rw [gv_eq hw4] at c4
  have hlen : ∀ e ∈ rows, e.1.length = n := fun e he =>
    of_decide_eq_true (List.all_eq_true.mp c3 e he)
  have hrow : ∀ e ∈ rows, gSem k (hidSem N1 T1 e.1) (hidSem N2 T2 e.1) = e.2 := fun e he =>
    beq_iff_eq.mp (List.all_eq_true.mp c5 e he)
  have hx : ¬ XorLike (gSem k) := fun hx => by
    rw [(xorB_iff _).mpr hx] at c4
    exact absurd c4 (by decide)
  obtain ⟨c, c₀, hcc⟩ := realize (gSem k) hx
  unfold trainingThreeNodeNeuralNetworkDec
  rw [hi]
  simp only [decide_eq_true_eq]
  refine ⟨hlen, fun j => (intOf (N1.getD j (0, 0)) : ℝ), fun j => (intOf (N2.getD j (0, 0)) : ℝ),
    (intOf T1 : ℝ), (intOf T2 : ℝ), c, c₀, fun e he => ?_⟩
  dsimp only at he ⊢
  have e1 := threshold_eq (fun j : Fin n => (intOf (N1.getD j (0, 0)) : ℝ)) (intOf T1 : ℝ)
    (inputs n e.1)
  have e2 := threshold_eq (fun j : Fin n => (intOf (N2.getD j (0, 0)) : ℝ)) (intOf T2 : ℝ)
    (inputs n e.1)
  rw [← hidSem_real n N1 T1 e.1 (hlen e he)] at e1
  rw [← hidSem_real n N2 T2 e.1 (hlen e he)] at e2
  unfold output
  rw [e1, e2, hcc, hrow e he]

/-! ### Completeness -/

private lemma verify_of {x : B} {n : ℕ} {rows : List Row}
    (hi : bitDecode (α := Inst) x = some (n, rows)) (hlen : ∀ e ∈ rows, e.1.length = n)
    (N1 N2 : List Z) (T1 T2 : Z) (k : ℕ × ℕ × ℕ × ℕ) (hx : ¬ XorLike (gSem k))
    (hrow : ∀ e ∈ rows, gSem k (hidSem N1 T1 e.1) (hidSem N2 T2 e.1) = e.2) :
    verifyRaw x (bitEncode (((N1, T1), (N2, T2), k) : Cert)) = true := by
  have hw := bitDecode_bitEncode (((N1, T1), (N2, T2), k) : Cert)
  obtain ⟨hw1, hw2⟩ := decode_pair_fields hw
  obtain ⟨hw3, hw4⟩ := decode_pair_fields hw2
  obtain ⟨hn, hrows⟩ := decode_pair_fields hi
  have c1 : (bitDecode (α := Inst) x).isSome = true := by rw [hi]; rfl
  have c2 : (bitDecode (α := Cert) (bitEncode (((N1, T1), (N2, T2), k) : Cert))).isSome =
      true := by
    rw [hw]; rfl
  have c3 : allF (fun nb row => frameCountEq nb (F row)) (F x) (R x) = true := by
    rw [lengths (natDec hn) hrows]
    exact List.all_eq_true.mpr fun e he => decide_eq_true (hlen e he)
  have c4 : xorB (gv (R (R (bitEncode (((N1, T1), (N2, T2), k) : Cert))))) = false := by
    rw [gv_eq hw4]
    cases h : xorB (gSem k)
    · rfl
    · exact absurd ((xorB_iff _).mp h) hx
  have c5 : allF rowOK (bitEncode (((N1, T1), (N2, T2), k) : Cert)) (R x) = true := by
    rw [rowsOK hrows hw1 hw3 hw4]
    exact List.all_eq_true.mpr fun e he => beq_iff_eq.mpr (hrow e he)
  simp only [verifyRaw, c1, c2, c3, c4, c5, Bool.and_self, Bool.not_false]

private lemma listLen (N : List Z) (S : ℕ) (h : ∀ z ∈ N, z.1.size ≤ S ∧ z.2.size ≤ S) :
    (bitEncode N).length ≤ N.length * (6 * S + 3) := by
  induction N with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul]
    rfl
  | cons z N ih =>
    have hz := h z (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change (delimit (bitEncode z) ++ bitEncode N).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

private lemma nodeLen (N : List Z) (T : Z) (S : ℕ)
    (h : ∀ z ∈ T :: N, z.1.size ≤ S ∧ z.2.size ≤ S) :
    (bitEncode ((N, T) : Node)).length ≤ 2 * (N.length * (6 * S + 3)) + 3 * S + 2 := by
  change (delimit (bitEncode N) ++ bitEncode T).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
  have := listLen N S (fun z hz => h z (List.mem_cons_of_mem _ hz))
  have hT := h T List.mem_cons_self
  omega

private lemma certLen (N1 N2 : List Z) (T1 T2 : Z) (k : ℕ × ℕ × ℕ × ℕ) (S : ℕ)
    (h1 : ∀ z ∈ T1 :: N1, z.1.size ≤ S ∧ z.2.size ≤ S)
    (h2 : ∀ z ∈ T2 :: N2, z.1.size ≤ S ∧ z.2.size ≤ S)
    (hk : k.1 ≤ 1 ∧ k.2.1 ≤ 1 ∧ k.2.2.1 ≤ 1 ∧ k.2.2.2 ≤ 1) :
    (bitEncode (((N1, T1), (N2, T2), k) : Cert)).length ≤
      4 * (N1.length * (6 * S + 3)) + 4 * (N2.length * (6 * S + 3)) + 12 * S + 20 := by
  obtain ⟨k1, k2, k3, k4⟩ := k
  obtain ⟨hk1, hk2, hk3, hk4⟩ := hk
  change (delimit (bitEncode ((N1, T1) : Node)) ++ (delimit (bitEncode ((N2, T2) : Node)) ++
    (delimit (bitEncode k1) ++ (delimit (bitEncode k2) ++
      (delimit (bitEncode k3) ++ bitEncode k4))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := nodeLen N1 T1 S h1
  have := nodeLen N2 T2 S h2
  have s : ∀ a : ℕ, a ≤ 1 → a.size ≤ 1 := fun a ha => Nat.size_le.mpr (by omega)
  have := s k1 (by simpa using hk1)
  have := s k2 (by simpa using hk2)
  have := s k3 (by simpa using hk3)
  have := s k4 (by simpa using hk4)
  omega

private lemma b2n_pos (b : Bool) : decide (0 < (if b then 1 else 0 : ℕ)) = b := by
  cases b <;> rfl

private lemma complete {x : B} (h : trainingThreeNodeNeuralNetworkDec x = true) :
    ∃ w : B, w.length ≤ 10000 * (x.length + 1) ^ 4 ∧ verifyRaw x w = true := by
  unfold trainingThreeNodeNeuralNetworkDec at h
  rcases hi : bitDecode (α := Inst) x with _ | ⟨n, rows⟩
  · rw [hi] at h
    exact absurd h (by simp)
  rw [hi] at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hlen, a₁, a₂, t₁, t₂, c, c₀, hout⟩ := h
  have hlen' : ∀ e ∈ rows, e.1.length = n := hlen
  set X := x.length with hX
  have hT1 : 1 ≤ (X + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  by_cases hr : rows = []
  · subst hr
    refine ⟨bitEncode ((([], (0, 0)), ([], (0, 0)), (1, 1, 1, 1)) : Cert), ?_,
      verify_of hi hlen' [] [] (0, 0) (0, 0) (1, 1, 1, 1) (fun h => h.2.2 rfl) (by simp)⟩
    have := certLen [] [] (0, 0) (0, 0) (1, 1, 1, 1) 0 (by simp) (by simp) (by simp)
    simp only [List.length_nil, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at this
    omega
  obtain ⟨hn, hrows⟩ := decode_pair_fields hi
  have hRx : (afterFrame x).length ≤ X := length_afterFrame_le x
  have hm : rows.length ≤ X := (decoded_list_length_le hrows).trans hRx
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil rows hr
  have hnX : n ≤ X := by
    obtain ⟨b, hb, hbl⟩ := memShort hrows he₀
    have h1 := decoded_list_length_le (decode_pair_fields hb).1
    have h2 := length_frames b
    rw [hlen' e₀ he₀] at h1
    omega
  obtain ⟨N1, T1, hN1l, hN1s, hN1⟩ := exists_node n rows hlen' a₁ t₁
  obtain ⟨N2, T2, hN2l, hN2s, hN2⟩ := exists_node n rows hlen' a₂ t₂
  let g := gOf c c₀
  let b2n : Bool → ℕ := fun b => if b then 1 else 0
  let k : ℕ × ℕ × ℕ × ℕ := (b2n (g true true), b2n (g true false), b2n (g false true),
    b2n (g false false))
  have hgk : gSem k = g := by
    funext u v
    cases u <;> cases v <;> simp only [gSem, k, b2n, b2n_pos] <;> rfl
  have hk : k.1 ≤ 1 ∧ k.2.1 ≤ 1 ∧ k.2.2.1 ≤ 1 ∧ k.2.2.2 ≤ 1 := by
    simp only [k, b2n]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> split <;> omega
  have hx : ¬ XorLike (gSem k) := by
    rw [hgk]
    exact gOf_not_xor c c₀
  have hrow : ∀ e ∈ rows, gSem k (hidSem N1 T1 e.1) (hidSem N2 T2 e.1) = e.2 := by
    intro e he
    rw [hgk, hN1 e he, hN2 e he]
    have h := hout e he
    unfold output at h
    rw [threshold_eq a₁ t₁, threshold_eq a₂ t₂, threshold_eq c c₀] at h
    exact sign_inj h
  refine ⟨bitEncode (((N1, T1), (N2, T2), k) : Cert), ?_,
    verify_of hi hlen' N1 N2 T1 T2 k hx hrow⟩
  have hc := certLen N1 N2 T1 T2 k (nodeBound n rows.length) hN1s hN2s hk
  rw [hN1l, hN2l] at hc
  set S := nodeBound n rows.length with hS
  set T := X + 1 with hT
  have hT1' : 1 ≤ T := by omega
  have hL : (2 * n + 2 * rows.length + 4) ^ 2 ≤ 16 * T ^ 2 := by
    calc (2 * n + 2 * rows.length + 4) ^ 2 ≤ (4 * T) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 16 * T ^ 2 := by ring
  have hA : (2 * n + 2 + rows.length) * (2 * n + 2 * rows.length + 4) ^ 2 ≤
      (3 * T) * (16 * T ^ 2) := Nat.mul_le_mul (by omega) hL
  have hT2 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1' (by omega)
  have hT3 : T ^ 3 ≤ T ^ 4 := Nat.pow_le_pow_right hT1' (by omega)
  have hT4 : 1 ≤ T ^ 3 := Nat.one_le_pow _ _ hT1'
  have hSb : S ≤ 65 * T ^ 3 := by
    rw [hS]
    simp only [nodeBound]
    have : 3 * T * (16 * T ^ 2) = 48 * T ^ 3 := by ring
    linarith
  have hnS : n * (6 * S + 3) ≤ T * (6 * (65 * T ^ 3) + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have : T * (6 * (65 * T ^ 3) + 3) = 390 * T ^ 4 + 3 * T := by ring
  have hT5 : T ≤ T ^ 4 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 4 := Nat.pow_le_pow_right hT1' (by omega)
  linarith

end Helpers

/-- **TRAINING A 3-NODE NEURAL NETWORK belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem trainingThreeNodeNeuralNetwork_mem_NP :
    trainingThreeNodeNeuralNetworkDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 10000 * (Polynomial.X + 1) ^ 4, verify, polyVerify,
    fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨w, hl, hw⟩ := complete h
    refine ⟨w, ?_, hw⟩
    simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one] using hl
  · rintro ⟨w, -, hw⟩
    exact sound hw

end MetaMathlibExt.Complexity.NPComplete.TrainingThreeNodeNeuralNetwork
