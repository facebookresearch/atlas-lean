/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.QuantumGates.PathSumGap
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BQP is contained in PP

A language decided with error at most `1/3` by polynomial-time generated circuits of polynomially
many well-formed two-local Gaussian-rational gates and polynomially many ancillas belongs to `PP`.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*
  (§10.7, paragraph after Theorem 10.23)][arora2009complexity] state `BQP ⊆ PP`, citing
  [L. M. Adleman, J. DeMarrais and M.-D. A. Huang, *Quantum Computability*
  (pp. 1524–1540)][adleman1997quantum] (not read; unverified).
* [E. Bernstein and U. Vazirani, *Quantum Complexity Theory* (abstract)][bernstein1997quantum]
  give the oracle bound `BQP ⊆ P^#P`.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.BQPSubsetPP

open scoped BigOperators
open Cslib.Complexity.Classes MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode polyLengthLe polySize)
open MetaMathlibExt.Complexity.NPComplete.CardinalitySubsetSum (polyFramedLength)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks marksStep frameMarks_frames)
open MetaMathlibExt.BinaryNatEncoding (bitEncode_nat length_encodeNat)

-- A row with signed weight w accepts exactly M + w of the 2M tickets.
private def ticket {M : ℕ} (w : ℤ) (j : Fin (2 * M)) : Bool :=
  decide ((j.val : ℤ) < (M : ℤ) + w)

private theorem ticket_sum {M : ℕ} (w : ℤ) (hw : |w| ≤ M) :
    (∑ j : Fin (2 * M), if ticket w j then (1 : ℤ) else 0) = M + w := by
  obtain ⟨hl, hu⟩ := abs_le.mp hw
  let k := ((M : ℤ) + w).toNat
  have hk : (k : ℤ) = M + w := Int.toNat_of_nonneg (by omega)
  have he (j : Fin (2 * M)) : ticket w j = true ↔ j.val < k := by
    simp only [ticket, decide_eq_true_eq]; omega
  simp_rw [he]
  rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (by omega : k ≤ 2 * M), hk]

private abbrev Coin (n : ℕ) := Fin n → Bool

-- The two paths use disjoint blocks of basis-state indices; the last block is a ticket.
private def bitsIndex (n : ℕ) : Coin n ≃ Fin (2 ^ n) :=
  (Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv

private def bitsPath (N d : ℕ) : Coin (d * N) ≃ (Fin d → Fin (2 ^ N)) :=
  (finProdFinEquiv.arrowCongr (Equiv.refl Bool)).symm.trans <|
    (Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => bitsIndex N)

private def rowEquiv (N d k : ℕ) : Coin (d * N + d * N + (k + 1)) ≃
    ((Fin d → Fin (2 ^ N)) × (Fin d → Fin (2 ^ N))) × Fin (2 * 2 ^ k) :=
  (Fin.appendEquiv _ _).symm.trans <| Equiv.prodCongr
    ((Fin.appendEquiv _ _).symm.trans ((bitsPath N d).prodCongr (bitsPath N d)))
    ((bitsIndex (k + 1)).trans (finCongr (by rw [pow_succ, Nat.mul_comm])))

private def rowWeight {N : ℕ} (gs : List QGate) (t : Fin (2 ^ N))
    (u : (Fin gs.length → Fin (2 ^ N)) × (Fin gs.length → Fin (2 ^ N))) : ℤ :=
  if pathEnd N gs u.1 t = pathEnd N gs u.2 t then
    outSign (pathEnd N gs u.1 t) * (pathNum N gs u.1 t * star (pathNum N gs u.2 t)).re
  else 0

private theorem rowWeight_sum {N : ℕ} (gs : List QGate) (t : Fin (2 ^ N)) :
    ∑ u, rowWeight gs t u = pathPairGap N gs t := by
  rw [Fintype.sum_prod_type]; rfl

private def countBits {m : ℕ} (V : Coin m → Bool) : ℤ :=
  ∑ r, if V r then 1 else 0

private def gapBits {m : ℕ} (V : Coin m → Bool) : ℤ := 2 * countBits V - 2 ^ m

private def draw {N : ℕ} (gs : List QGate) (t : Fin (2 ^ N)) (k : ℕ)
    (r : Coin (gs.length * N + gs.length * N + (k + 1))) : Bool :=
  let u := rowEquiv N gs.length k r
  ticket (rowWeight gs t u.1) u.2

private theorem draw_gap {N : ℕ} (gs : List QGate) (t : Fin (2 ^ N)) (k : ℕ)
    (hw : ∀ u, |rowWeight gs t u| ≤ (2 : ℤ) ^ k) :
    gapBits (draw gs t k) = 2 * pathPairGap N gs t := by
  let A := Fin gs.length → Fin (2 ^ N)
  let e := rowEquiv N gs.length k
  let F (z : (A × A) × Fin (2 * 2 ^ k)) : ℤ := if ticket (rowWeight gs t z.1) z.2 then 1 else 0
  have h : countBits (draw gs t k) = ∑ z, F z := e.sum_comp F
  rw [Fintype.sum_prod_type] at h
  have hr (u : A × A) : (∑ j, F (u, j)) = (2 : ℤ) ^ k + rowWeight gs t u := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      ticket_sum (M := 2 ^ k) (rowWeight gs t u) (by simpa using hw u)
  simp_rw [hr] at h
  rw [Finset.sum_add_distrib, rowWeight_sum] at h
  have hsize : (2 : ℤ) ^ (gs.length * N + gs.length * N + (k + 1)) =
      Fintype.card (A × A) * (2 * (2 : ℤ) ^ k) := by
    have hc := Fintype.card_congr e
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_prod,
      A, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℤ) hc
  rw [gapBits, h, hsize]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

-- Unitarity bounds every path numerator by the product of the common denominators.
private theorem path_norm_le {N : ℕ} (gs : List QGate) (hgs : ∀ g ∈ gs, QGateWellFormed N g)
    (p : Fin gs.length → Fin (2 ^ N)) (t : Fin (2 ^ N)) :
    ‖(pathNum N gs p t : ℂ)‖ ≤ ((gs.map gateDenom).prod : ℕ) := by
  induction gs generalizing t with
  | nil => simp [pathNum, GaussianInt.toComplex_one]
  | cons g gs ih =>
    have hg := entry_norm_bound_of_unitary (gateMatrix_mem_unitaryGroup (hgs g (by simp))) (p 0) t
    have he : ‖(gateEntryNum N g (p 0) t : ℂ)‖ ≤ (gateDenom g : ℝ) := by
      rw [← gateMatrix_mul_gateDenom, norm_mul, Complex.norm_natCast]
      exact mul_le_of_le_one_left (by positivity) hg
    simpa only [pathNum, GaussianInt.toComplex_mul, norm_mul, List.map_cons, List.prod_cons,
      Nat.cast_mul, mul_comm (gateDenom g : ℝ)] using
      mul_le_mul (ih (fun _ h => hgs _ (.tail _ h)) (Fin.tail p) (p 0)) he
        (norm_nonneg _) (by positivity)

private theorem pathPair_re_bound {N : ℕ} (gs : List QGate)
    (hgs : ∀ g ∈ gs, QGateWellFormed N g) (p q : Fin gs.length → Fin (2 ^ N)) (t : Fin (2 ^ N)) :
    |(pathNum N gs p t * star (pathNum N gs q t)).re| ≤ ((gs.map gateDenom).prod : ℤ) ^ 2 := by
  have h := Complex.abs_re_le_norm ((pathNum N gs p t * star (pathNum N gs q t) : GaussianInt) : ℂ)
  rw [← GaussianInt.intCast_re, GaussianInt.toComplex_mul, GaussianInt.toComplex_star,
    norm_mul, Complex.norm_conj] at h
  have h' := h.trans (mul_le_mul (path_norm_le gs hgs p t) (path_norm_le gs hgs q t)
    (norm_nonneg _) (by positivity))
  rw [sq]
  apply (Int.cast_le (R := ℝ)).mp
  simpa only [Int.cast_abs, Int.cast_mul, Int.cast_natCast] using h'

-- Each element consumes one frame in the list encoding.
private theorem prod_bound {α : Type} [BitstringEncoding α] (v : α → ℕ)
    (hv : ∀ x, v x ≤ 2 ^ (delimit (bitEncode x)).length) (xs : List α) :
    (xs.map v).prod ≤ 2 ^ (bitEncode xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change v x * (xs.map v).prod ≤ 2 ^ (delimit (bitEncode x) ++ bitEncode xs).length
    rw [List.length_append, pow_add]
    exact Nat.mul_le_mul (hv _) ih

private theorem ratDen_size (e : RatEnc) : (ratDenom e).size ≤ (bitEncode e).length := by
  change (max e.2.2 1).size ≤
    (delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++ bitEncode e.2.2)).length
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  cases max_choice e.2.2 1 with
  | inl h => rw [h]; omega
  | inr h => rw [h]; change 1 ≤ _; omega

private abbrev denomPair (u : RatEnc × RatEnc) := ratDenom u.1 * ratDenom u.2

private theorem denomPair_bound (u : RatEnc × RatEnc) :
    denomPair u ≤ 2 ^ (delimit (bitEncode u)).length := by
  have hd (e : RatEnc) : ratDenom e ≤ 2 ^ (bitEncode e).length :=
    (Nat.lt_size_self _).le.trans (Nat.pow_le_pow_right (by decide) (ratDen_size e))
  apply le_trans (b := 2 ^ (bitEncode u).length) _
    (Nat.pow_le_pow_right (by decide) (by simp; omega))
  change ratDenom u.1 * ratDenom u.2 ≤ 2 ^ (delimit (bitEncode u.1) ++ bitEncode u.2).length
  rw [List.length_append, pow_add]
  exact Nat.mul_le_mul ((hd _).trans (Nat.pow_le_pow_right (by decide) (by simp; omega))) (hd _)

private theorem denominator_bits (gs : List QGate) :
    (gs.map gateDenom).prod ≤ 2 ^ (bitEncode gs).length := by
  apply prod_bound
  intro g
  refine (prod_bound denomPair denomPair_bound g.2.2).trans (Nat.pow_le_pow_right (by decide) ?_)
  change (bitEncode g.2.2).length ≤
    (delimit (delimit (bitEncode g.1) ++ (delimit (bitEncode g.2.1) ++ bitEncode g.2.2))).length
  simp only [length_delimit, List.length_append]; omega

private abbrev ticketWidth (gs : List QGate) := 2 * (bitEncode gs).length

private theorem rowWeight_le {N : ℕ} (gs : List QGate) (t : Fin (2 ^ N))
    (hwf : ∀ g ∈ gs, QGateWellFormed N g) (u) : |rowWeight gs t u| ≤ (2 : ℤ) ^ ticketWidth gs := by
  unfold rowWeight
  split
  · have hs (i : Fin (2 ^ N)) : |outSign i| = 1 := by unfold outSign; split <;> decide
    rw [abs_mul, hs, one_mul]
    refine (pathPair_re_bound gs hwf u.1 u.2 t).trans ?_
    have h := Nat.pow_le_pow_left (denominator_bits gs) 2
    rw [← pow_mul, Nat.mul_comm _ 2] at h
    exact_mod_cast h
  · simp

private theorem padded_gap {m : ℕ} (V : Coin m → Bool) (d : ℕ) :
    gapBits (fun r : Coin (m + d) => V (fun i => r (Fin.castAdd d i))) =
      (2 : ℤ) ^ d * gapBits V := by
  let e := (Fin.appendEquiv (α := Bool) m d).symm
  let F (z : Coin m × Coin d) : ℤ := if V z.1 then 1 else 0
  have h : countBits (fun r : Coin (m + d) => V (fun i => r (Fin.castAdd d i))) =
      ∑ z, F z := e.sum_comp F
  rw [Fintype.sum_prod_type] at h
  have row (r : Coin m) : (∑ s : Coin d, F (r, s)) =
      (2 : ℤ) ^ d * (if V r then 1 else 0) := by
    change (∑ _ : Coin d, (if V r then (1 : ℤ) else 0)) = _
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp [Coin]
  simp_rw [row] at h
  rw [← Finset.mul_sum] at h
  rw [gapBits, h, pow_add, gapBits, countBits]; ring

private abbrev bitsNeeded (N : ℕ) (gs : List QGate) :=
  gs.length * N + gs.length * N + (ticketWidth gs + 1)

private def verifier (a : Polynomial ℕ) (gates : List Bool → List QGate)
    (v : List Bool × List Bool) : Bool :=
  let x := v.1
  let gs := gates x
  draw gs (bqpInitIndex x (a.eval x.length)) (ticketWidth gs) (fun i => v.2.getD i.val false)

private theorem verifier_sign (a : Polynomial ℕ) (gates : List Bool → List QGate) (x : List Bool)
    (hwf : ∀ g ∈ gates x, QGateWellFormed (x.length + a.eval x.length) g)
    (m : ℕ) (hm : bitsNeeded (x.length + a.eval x.length) (gates x) ≤ m) :
    (0 < gapBits (fun r : Coin m => verifier a gates (x, List.ofFn r))) ↔
      0 < pathPairGap (x.length + a.eval x.length) (gates x)
        (bqpInitIndex x (a.eval x.length)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  let V := draw (gates x) (bqpInitIndex x (a.eval x.length)) (ticketWidth (gates x))
  have he (r : Coin (bitsNeeded (x.length + a.eval x.length) (gates x) + d)) :
      verifier a gates (x, List.ofFn r) = V (fun i => r (Fin.castAdd d i)) := by
    apply congrArg V
    funext i
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact (Fin.castAdd d i).isLt),
      List.getElem_ofFn]
    rfl
  simp_rw [he]
  rw [padded_gap, show gapBits V = _ from draw_gap _ _ _ (rowWeight_le _ _ hwf)]
  exact (mul_pos_iff_of_pos_left (by positivity)).trans (mul_pos_iff_of_pos_left (by decide))

private theorem count_eq_ncard {m : ℕ} (V : Coin m → Bool) :
    countBits V = (Set.ncard {r | V r = true} : ℤ) := by
  classical
  rw [countBits, Finset.sum_boole, Set.ncard_eq_toFinset_card]
  congr 2
  ext r
  simp

variable {X A B C : Type} [BitstringEncoding X] [BitstringEncoding A]
  [BitstringEncoding B] [BitstringEncoding C]

private abbrev Bits := List Bool

-- An implementation on raw words, specified on the canonical encodings.
private structure Code {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (f : A → B) where
  run : Bits → Bits
  poly : IsPolyTime run
  spec (x : A) : run (bitEncode x) = bitEncode (f x)

private def Code.id' : Code (fun x : A => x) :=
  ⟨id, ⟨Turing.idComputableInPolyTime _⟩, fun _ => rfl⟩

private def Code.comp'
    {f : A → B} {g : B → C} (hf : Code f) (hg : Code g) : Code (fun x => g (f x)) :=
  ⟨hg.run ∘ hf.run, hf.poly.comp hg.poly, fun x => by rw [Function.comp_apply, hf.spec, hg.spec]⟩

private def Code.const' (b : B) :
    Code (fun _ : A => b) := ⟨_, polyConst (bitEncode b), fun _ => rfl⟩

private def Code.fst' : Code (Prod.fst : A × B → A) :=
  ⟨_, polyFirstFrame, fun (a, b) => firstFrame_delimit (bitEncode a) (bitEncode b)⟩

private def Code.snd' : Code (Prod.snd : A × B → B) :=
  ⟨_, polyAfterFrame, fun (a, b) => afterFrame_delimit (bitEncode a) (bitEncode b)⟩

private def Code.pair'
    {f : X → A} {g : X → B} (a : Code f) (b : Code g) : Code (fun x => (f x, g x)) :=
  ⟨_, polyPack a.poly b.poly, fun x => by rw [a.spec, b.spec]; rfl⟩

private def Code.mul' {f g : X → ℕ} (a : Code f) (b : Code g) : Code (fun x => f x * g x) :=
  ⟨_, polyEncodeMul a.poly b.poly, fun x => by simp [a.spec, b.spec, bitEncode_nat]⟩

private def Code.add' {f g : X → ℕ} (a : Code f) (b : Code g) : Code (fun x => f x + g x) :=
  ⟨_, polyEncodeAdd a.poly b.poly, fun x => by simp [a.spec, b.spec, bitEncode_nat]⟩

private def Code.ite' {p : X → Bool} {f g : X → A} (c : Code p) (a : Code f) (b : Code g) :
    Code (fun x => if p x then f x else g x) :=
  ⟨_, polyIte (polyHead c.poly) a.poly b.poly, fun x => by
    rw [c.spec, a.spec, b.spec]
    cases p x <;> rfl⟩

private def Code.lt' {f g : X → ℕ} (a : Code f) (b : Code g) : Code (fun x => decide (f x < g x)) :=
  ⟨_, (polyNatLt a.poly b.poly).comp polyEncode, fun x => by
    simp [a.spec, b.spec, bitEncode_nat]⟩

private theorem code_poly {f : A → B} (c : Code f) : IsPolyTime f := polyEncoded c.poly c.spec

private def ratDenCode : Code ratDenom := by
  let d : Code (fun e : RatEnc => e.2.2) := Code.snd'.comp' Code.snd'
  let one : Code (fun _ : RatEnc => (1 : ℕ)) := Code.const' 1
  have he : ratDenom = (fun e : RatEnc => if decide (e.2.2 < 1) then 1 else e.2.2) := by
    funext e
    simp only [ratDenom, decide_eq_true_eq]
    split <;> omega
  rw [he]
  exact (d.lt' one).ite' one d


-- A bounded fold over canonical lists. The capacity word is unchanged throughout.
private def foldTick (f : Bits → Bits) (s : Bits) : Bits :=
  let cap := firstFrame s
  let body := afterFrame s
  let xs := firstFrame body
  let y := f (delimit (afterFrame body) ++ firstFrame xs)
  if xs.isEmpty then s else
    delimit cap ++ (delimit (afterFrame xs) ++ (if decide (y.length ≤ cap.length) then y else []))

private theorem foldTick_poly {f : Bits → Bits} (hf : IsPolyTime f) : IsPolyTime (foldTick f) := by
  have xs := polyAfterFrame.comp polyFirstFrame
  have hy := (polyPack (polyAfterFrame.comp polyAfterFrame) (xs.comp polyFirstFrame)).comp hf
  have ht := (polyPair polyFirstFrame hy).comp polyLengthLe
  exact polyIte (xs.comp polyIsEmpty) ⟨Turing.idComputableInPolyTime _⟩
    (polyPack polyFirstFrame (polyPack (xs.comp polyAfterFrame) (polyIte ht hy (polyConst []))))

private theorem foldTick_bounds (f : Bits → Bits) (s : Bits) (i : ℕ) : let t := (foldTick f)^[i] s
    (firstFrame t).length ≤ s.length ∧ (firstFrame (afterFrame t)).length ≤ s.length ∧
      t.length ≤ 5 * s.length + 2 := by
  induction i with
  | zero =>
    have := length_frames s
    have := length_frames (afterFrame s)
    simp only [Function.iterate_zero_apply]; omega
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize (foldTick f)^[i] s = t at *
    dsimp only at ih ⊢
    unfold foldTick
    dsimp only
    split
    · exact ih
    · simp only [firstFrame_delimit, afterFrame_delimit, List.length_append, length_delimit]
      have := length_afterFrame_le (firstFrame (afterFrame t))
      split <;> simp_all only [List.length_nil, decide_eq_true_eq, true_and] <;> omega

private def foldState (cap : Bits) (xs : List A) (b : B) :=
  delimit cap ++ (delimit (bitEncode xs) ++ bitEncode b)

private theorem fold_run
    {f : B × A → B} (c : Code f) (cap : Bits) (xs : List A) (b : B) (k : ℕ) (hk : xs.length ≤ k)
    (hcap : ∀ pre rest, xs = pre ++ rest →
      (bitEncode (pre.foldl (fun y x => f (y, x)) b)).length ≤ cap.length) :
    afterFrame (afterFrame ((foldTick c.run)^[k] (foldState cap xs b))) =
      bitEncode (xs.foldl (fun y x => f (y, x)) b) := by
  induction xs generalizing b k with
  | nil =>
    have hfix : foldTick c.run (foldState cap ([] : List A) b) = foldState cap ([] : List A) b := by
      simp [foldTick, foldState, show bitEncode ([] : List A) = [] from rfl]
    rw [Function.iterate_fixed hfix]; simp [foldState]
  | cons a xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have he : bitEncode (a :: xs) = delimit (bitEncode a) ++ bitEncode xs := rfl
      have hn : (delimit (bitEncode a) ++ bitEncode xs).isEmpty = false := by
        cases bitEncode a <;> rfl
      have hspec : c.run (delimit (bitEncode b) ++ bitEncode a) = bitEncode (f (b, a)) :=
        c.spec (b, a)
      have hb := hcap [a] xs rfl
      simp only [List.foldl_cons, List.foldl_nil] at hb
      have hstep : foldTick c.run (foldState cap (a :: xs) b) = foldState cap xs (f (b, a)) := by
        simp [foldTick, foldState, he, hn, hspec, hb]
      rw [Function.iterate_succ_apply, hstep]
      exact ih _ k (by simpa using hk) (fun pre rest h => hcap (a :: pre) rest (by simp [h]))

private def Code.fold' {f : B × A → B} (c : Code f) (z : B) (p : Polynomial ℕ)
    (hp : ∀ (pre rest : List A), (bitEncode (pre.foldl (fun y x => f (y, x)) z)).length ≤
      p.eval (bitEncode (pre ++ rest)).length) :
    Code (fun xs : List A => xs.foldl (fun y x => f (y, x)) z) := by
  have hf := (foldTick_poly c.poly).iterate_of_length_bound (Polynomial.C 5 * Polynomial.X + 6) (by
    intro s i _
    simp only [length_bitEncode_bits, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    have := (foldTick_bounds c.run s i).2.2
    omega)
  have hi := polyPack (polySize p)
    (polyPack (f := id) ⟨Turing.idComputableInPolyTime _⟩ (polyConst (bitEncode z)))
  refine ⟨_, ((hi.comp hf).comp polyAfterFrame).comp polyAfterFrame, fun xs => ?_⟩
  let cap := List.replicate (p.eval (bitEncode xs).length) false
  apply fold_run (cap := cap) (c := c)
  · have h := length_le_length_flatten_delimit (xs.map bitEncode)
    change (xs.map bitEncode).length ≤ (bitEncode xs).length at h
    rw [List.length_map] at h
    simp only [id_eq, length_bitEncode_bits, List.length_append, length_delimit]; omega
  · intro pre rest he
    simpa [cap, he] using hp pre rest

-- Polynomial-time operations on encoded finite products and lists.
private def Code.left {f : X → A × B} (h : Code f) : Code (fun x => (f x).1) := h.comp' Code.fst'
private def Code.right {f : X → A × B} (h : Code f) : Code (fun x => (f x).2) := h.comp' Code.snd'
private def Code.equalNat {f g : X → ℕ} (a : Code f) (b : Code g) :
    Code (fun x => decide (f x = g x)) :=
  ⟨_, (polyNatEq a.poly b.poly).comp polyEncode, fun x => by simp [a.spec, b.spec, bitEncode_nat]⟩
private def Code.cons' {f : X → A} {g : X → List A}
    (a : Code f) (b : Code g) : Code (fun x => f x :: g x) :=
  ⟨_, polyPack a.poly b.poly, fun x => by rw [a.spec, b.spec]; rfl⟩
private def Code.tail' : Code (List.tail : List A → List A) :=
  ⟨_, polyAfterFrame, fun x => by
    cases x with
    | nil => rfl
    | cons h t => exact afterFrame_delimit (bitEncode h) (bitEncode t)⟩
private def Code.get' {f : X → List A} {n : X → ℕ}
    (d : A) (a : Code f) (i : Code n) : Code (fun x => (f x).getD (n x) d) := by
  refine ⟨_, polyIte (polyFrameLt i.poly a.poly) (polyFrameAt i.poly a.poly)
    (polyConst (bitEncode d)), fun x => ?_⟩
  rw [a.spec, i.spec]; let xs := f x; let j := n x
  change (if frameLt (encodeNat j) (((xs.map bitEncode).map delimit).flatten) then
    frameAt (encodeNat j) (((xs.map bitEncode).map delimit).flatten) else _) = _
  simp only [frameAt, frameLt, undelimitBlocks_flatten_delimit, decode_encodeNat,
    List.length_map, decide_eq_true_eq]
  by_cases hj : j < xs.length
  · simp only [hj, ite_true]; rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
  · simp only [hj, ite_false]
    exact (congrArg bitEncode (List.getD_eq_default _ _ (Nat.le_of_not_gt hj))).symm

open Code (const' fst' snd' get')

private def Code.eraseConst (d : A) : (i : ℕ) → Code (fun xs : List A => xs.eraseIdx i)
  | 0 => by simpa only [List.eraseIdx_zero] using (Code.tail' (A := A))
  | i + 1 => by
    let h := (get' d Code.id' (const' 0)).cons' (Code.tail'.comp' (Code.eraseConst d i))
    let test : Code (List.isEmpty : List A → Bool) := ⟨_, polyIsEmpty.comp polyEncode, fun xs => by
      cases xs with
      | nil => rfl
      | cons x xs =>
        change bitEncode ((delimit (bitEncode x) ++ bitEncode xs).isEmpty) = _
        cases bitEncode x <;> rfl⟩
    convert test.ite' (const' []) h using 1
    funext xs
    cases xs <;> rfl

private theorem polyRawLen : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  convert polyFramedLength.comp polyFirstFrame using 2 with x
  exact (firstFrame_delimit (encodeNat x.length) []).symm.trans (by simp)

private def Code.marks : Code (fun xs : List A => List.replicate xs.length true) :=
  ⟨_, (polyScan marksStep (fun _ => []) false).comp polyEncode,
    fun xs => congrArg bitEncode (by
      change frameMarks (((xs.map bitEncode).map delimit).flatten) = _
      rw [frameMarks_frames, List.length_map])⟩

private def Code.len' : Code (List.length : List A → ℕ) :=
  ⟨_, (polyScan marksStep (fun _ => []) false).comp polyRawLen,
    fun xs => by
      change encodeNat (frameMarks (((xs.map bitEncode).map delimit).flatten)).length = _
      rw [frameMarks_frames, List.length_replicate, List.length_map]; rfl⟩

private def Code.tab {n : X → Bits} (hn : Code n) {f : X × ℕ → A} (c : Code f) :
    Code (fun x => (List.range (n x).length).map (fun j => f (x, j))) := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  let F (i s : Bits) := delimit (c.run (delimit s ++ encodeNat i.length))
  have hf : IsPolyTime fun s => F (firstFrame s) (afterFrame s) :=
    ((polyPack polyAfterFrame (polyFirstFrame.comp polyRawLen)).comp c.poly).comp polyDelimit
  have h := polyTabulate (hn.poly.comp hu) (c := id) ⟨Turing.idComputableInPolyTime _⟩ hf
  refine ⟨_, h, fun x => ?_⟩
  simp only [Function.comp_apply, hn.spec, unframeBits_encode, F, List.length_replicate, id_eq]
  change _ = ((((List.range _).map (fun j => f (x, j))).map bitEncode).map delimit).flatten
  simp only [List.flatMap_def, List.map_map, Function.comp_def]
  congr 2
  funext i
  rw [show (delimit (bitEncode x) ++ encodeNat i) = bitEncode (x, i) from rfl, c.spec]

-- Represent signed integers by differences of naturals, so multiplication needs no subtraction.
private abbrev ZP := ℕ × ℕ
private abbrev GP := ZP × ZP
private def zv (v : ZP) : ℤ := (v.1 : ℤ) - v.2
private def gv (v : GP) : GaussianInt := ⟨zv v.1, zv v.2⟩
private def za (v w : ZP) : ZP := (v.1 + w.1, v.2 + w.2)
private def zn (v : ZP) : ZP := (v.2, v.1)
private def zm (v w : ZP) : ZP := (v.1 * w.1 + v.2 * w.2, v.1 * w.2 + v.2 * w.1)
private def gm (v w : GP) : GP := (za (zm v.1 w.1) (zn (zm v.2 w.2)), za (zm v.1 w.2) (zm v.2 w.1))
private def gone : GP := ((1, 0), (0, 0))
private def gzero : GP := ((0, 0), (0, 0))
-- This mass is multiplicative even without cancelling positive against negative terms.
private def mass (v : GP) := v.1.1 + v.1.2 + v.2.1 + v.2.2
private theorem mass_gm (v w : GP) : mass (gm v w) = mass v * mass w := by
  simp only [mass, gm, za, zn, zm]; ring
private theorem gv_gm (v w : GP) : gv (gm v w) = gv v * gv w := by
  apply Zsqrtd.ext <;> simp [gv, gm, zv, za, zn, zm, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
private def Code.za' {f g : X → ZP} (a : Code f) (b : Code g) :
    Code (fun x => za (f x) (g x)) := (a.left.add' b.left).pair' (a.right.add' b.right)
private def Code.zn' {f : X → ZP} (a : Code f) : Code (fun x => zn (f x)) :=
  a.right.pair' a.left
private def Code.zm' {f g : X → ZP} (a : Code f) (b : Code g) : Code (fun x => zm (f x) (g x)) :=
  ((a.left.mul' b.left).add' (a.right.mul' b.right)).pair'
    ((a.left.mul' b.right).add' (a.right.mul' b.left))
private def Code.gm' {f g : X → GP} (a : Code f) (b : Code g) : Code (fun x => gm (f x) (g x)) :=
  ((a.left.zm' b.left).za' (a.right.zm' b.right).zn').pair'
    ((a.left.zm' b.right).za' (a.right.zm' b.left))

private theorem len_gp (v : GP) : (bitEncode v).length =
      4 * v.1.1.size + 2 * v.1.2.size + 2 * v.2.1.size + v.2.2.size + 4 := by
  change (delimit (delimit (bitEncode v.1.1) ++ bitEncode v.1.2) ++
    (delimit (bitEncode v.2.1) ++ bitEncode v.2.2)).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]; omega
private theorem mass_bound (v : GP) : mass v ≤ 2 ^ (2 * (bitEncode v).length + 1) := by
  let n := (bitEncode v).length
  have h (a : ℕ) (ha : a.size ≤ n) : a ≤ 2 ^ n :=
    (Nat.lt_size_self a).le.trans (Nat.pow_le_pow_right (by decide) ha)
  have hn : n = _ := len_gp v
  have hs : mass v ≤ 4 * 2 ^ n := by
    unfold mass
    have := h v.1.1 (by omega); have := h v.1.2 (by omega)
    have := h v.2.1 (by omega); have := h v.2.2 (by omega); omega
  calc mass v ≤ 4 * 2 ^ n := hs
       _ = 2 ^ (2 + n) := by rw [pow_add]; rfl
       _ ≤ _ := Nat.pow_le_pow_right (by decide) (by change 2 + n ≤ 2 * n + 1; omega)
private theorem mass_fold (xs : List GP) (v : GP) :
    mass (xs.foldl gm v) = mass v * (xs.map mass).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons h t ih => simp [ih, mass_gm, Nat.mul_assoc]
private def gpProd (xs : List GP) := xs.foldl gm gone
private noncomputable def gpProdCode : Code gpProd := by
  apply Code.fold' (fst'.gm' snd') gone (Polynomial.C 10 * (Polynomial.X + 1) + 10)
  intro pre rest
  let v := pre.foldl gm gone
  have h : mass v ≤ 2 ^ (bitEncode pre).length := by
    unfold v
    rw [mass_fold, show mass gone = 1 from rfl, one_mul]
    exact prod_bound mass (fun z => by simpa only [length_delimit] using mass_bound z) pre
  have hb (z : ℕ) (hz : z ≤ mass v) : z.size ≤ (bitEncode pre).length + 1 := Nat.size_le.mpr (by
    have hp : 0 < 2 ^ (bitEncode pre).length := by positivity
    rw [pow_succ]; omega)
  have := hb v.1.1 (by unfold mass; omega); have := hb v.1.2 (by unfold mass; omega)
  have := hb v.2.1 (by unfold mass; omega); have := hb v.2.2 (by unfold mass; omega)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  change (bitEncode v).length ≤
    10 * ((((pre ++ rest).map bitEncode).map delimit).flatten.length + 1) + 10
  simp only [len_gp, List.map_append, List.flatten_append, List.length_append]
  change _ ≤ 10 * ((bitEncode pre).length + (bitEncode rest).length + 1) + 10; omega
private theorem gv_prod (xs : List GP) (v : GP) : gv (xs.foldl gm v) = gv v * (xs.map gv).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons h t ih => simp [ih, gv_gm, mul_assoc]

private theorem fold_den (xs : List (RatEnc × RatEnc)) (a : ℕ) :
    xs.foldl (fun v t => v * denomPair t) a = a * (xs.map denomPair).prod := by
  induction xs generalizing a with
  | nil => simp
  | cons h t ih => simp [ih, Nat.mul_assoc]

private noncomputable def entryDenCode :
    Code (fun xs : List (RatEnc × RatEnc) => (xs.map denomPair).prod) := by
  let de : Code denomPair := (fst'.comp' ratDenCode).mul' (snd'.comp' ratDenCode)
  have c := (fst'.mul' (snd'.comp' de)).fold' 1 (Polynomial.X + 1) (by
    intro pre rest
    rw [fold_den, one_mul, BinaryNatEncoding.length_bitEncode, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    change _ ≤ ((((pre ++ rest).map bitEncode).map delimit).flatten).length + 1
    simp only [List.map_append, List.flatten_append, List.length_append]
    apply Nat.size_le.mpr
    calc _ ≤ 2 ^ (bitEncode pre).length := prod_bound denomPair denomPair_bound pre
         _ < 2 ^ ((bitEncode pre).length + (bitEncode rest).length + 1) :=
           Nat.pow_lt_pow_right (by decide) (by omega))
  simpa only [fold_den, one_mul] using c

private abbrev Entry := RatEnc × RatEnc
private abbrev emptyEntry : Entry := ((false, 0, 0), (false, 0, 0))
-- Missing entries and entries with stored denominator zero both contribute zero.
private def ratZ (e : RatEnc) : ZP :=
  if decide (e.2.2 = 0) then (0, 0) else if e.1 then (0, e.2.1) else (e.2.1, 0)
private def zscale (v : ZP) (m : ℕ) : ZP := (v.1 * m, v.2 * m)
private def eGP (es : List Entry) (k : ℕ) : GP :=
  let e := es.getD k emptyEntry
  let c := entryCofactor es k
  (zscale (ratZ e.1) (ratDenom e.2 * c), zscale (ratZ e.2) (ratDenom e.1 * c))
private theorem zv_ratZ (e : RatEnc) : zv (ratZ e) = ratNum e := by
  by_cases h : e.2.2 = 0 <;> cases hs : e.1 <;> simp [zv, ratZ, ratNum, h, hs]
private theorem zv_scale (v : ZP) (m : ℕ) : zv (zscale v m) = zv v * m := by
  simp [zv, zscale]; ring
private theorem gv_eGP (es : List Entry) (k : ℕ) : gv (eGP es k) = entryNumAt es k := by
  cases he : es[k]? with
  | none =>
    simp only [entryNumAt, he, eGP, List.getD_eq_getElem?_getD, Option.getD_none,
      gv, zv_scale, zv_ratZ]
    simp [ratNum]; rfl
  | some a =>
    simp only [entryNumAt, he, eGP, List.getD_eq_getElem?_getD, Option.getD_some,
      gv, zv_scale, zv_ratZ]

private def ratZCode : Code ratZ := by
  let d : Code (fun e : RatEnc => e.2.2) := snd'.right
  let n : Code (fun e : RatEnc => e.2.1) := snd'.left
  let z : Code (fun _ : RatEnc => (0 : ℕ)) := const' 0
  exact (d.equalNat z).ite' (z.pair' z) (fst'.ite' (z.pair' n) (n.pair' z))
private def Code.zscale' {f : X → ZP} {g : X → ℕ}
    (a : Code f) (b : Code g) : Code fun x => zscale (f x) (g x) :=
  (a.left.mul' b).pair' (a.right.mul' b)
private noncomputable def eGPCode (k : ℕ) : Code (fun es => eGP es k) := by
  let e : Code (fun es : List Entry => es.getD k emptyEntry) := get' _ Code.id' (const' k)
  let er := Code.eraseConst emptyEntry k
  let cf : Code (fun es => entryCofactor es k) :=
    er.comp' entryDenCode
  exact ((e.left.comp' ratZCode).zscale' ((e.right.comp' ratDenCode).mul' cf)).pair'
    ((e.right.comp' ratZCode).zscale' ((e.left.comp' ratDenCode).mul' cf))

-- A fixed finite choice, for the sixteen possible local matrix positions.
private def Code.switch' (d : A) {f : ℕ → X → A} (c : ∀ i, Code (f i)) {k : X → ℕ} (ck : Code k) :
    (n : ℕ) → Code (fun x => if k x < n then f (k x) x else d)
  | 0 => by simpa using (const' (A := X) d)
  | n + 1 => by
    let h := (ck.equalNat (const' n)).ite' (c n) (Code.switch' d c ck n)
    convert h using 1
    funext x
    by_cases heq : k x = n
    · simp [heq]
    · have hiff : k x < n + 1 ↔ k x < n := by omega
      simp only [heq, decide_false, Bool.false_eq_true, ite_false, hiff]

private def subIndex (g : QGate) (s t : Bits) :=
  8 * (s.getD g.1 false).toNat + 4 * (s.getD g.2.1 false).toNat +
    2 * (t.getD g.1 false).toNat + (t.getD g.2.1 false).toNat
private theorem subIndex_lt (g : QGate) (s t : Bits) : subIndex g s t < 16 := by
  unfold subIndex
  have bound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have := bound (s.getD g.1 false); have := bound (s.getD g.2.1 false)
  have := bound (t.getD g.1 false); have := bound (t.getD g.2.1 false); omega
private def Code.toNat' {f : X → Bool} (c : Code f) : Code (fun x => (f x).toNat) := by
  convert c.ite' (const' 1) (const' 0) using 1
  funext x; cases f x <;> rfl
private def Code.subIdx {g : X → QGate} {s t : X → Bits}
    (cg : Code g) (cs : Code s) (ct : Code t) : Code fun x => subIndex (g x) (s x) (t x) :=
  ((((const' 8).mul' (get' false cs cg.left).toNat').add'
    ((const' 4).mul' (get' false cs cg.right.left).toNat')).add'
    ((const' 2).mul' (get' false ct cg.left).toNat')).add' (get' false ct cg.right.left).toNat'

private noncomputable def Code.entry' {g : X → QGate} {s t : X → Bits}
    (cg : Code g) (cs : Code s) (ct : Code t) :
    Code (fun x => eGP (g x).2.2 (subIndex (g x) (s x) (t x))) := by
  simpa only [subIndex_lt, ite_true] using
    Code.switch' gzero (fun k => cg.right.right.comp' (eGPCode k)) (cg.subIdx cs ct) 16

private theorem qNumOf_eq_bitsVal (s : Bits) : qNumOf s = TM2Recursive.bitsVal s := by
  induction s with
  | nil => rfl
  | cons b s ih => rw [qNumOf, Cslib.Complexity.Karp.EmitSS.bitsVal_cons, ih]; cases b <;> rfl

private def valStep (v : ℕ × ℕ) (b : Bool) : ℕ × ℕ := (v.1 + v.2 * b.toNat, v.2 + v.2)

private theorem val_fold (s : Bits) (v : ℕ × ℕ) :
    s.foldl valStep v = (v.1 + v.2 * qNumOf s, v.2 * 2 ^ s.length) := by
  simp only [qNumOf_eq_bitsVal]
  induction s generalizing v with
  | nil => simp
  | cons b s ih =>
    rw [List.foldl_cons, ih, Cslib.Complexity.Karp.EmitSS.bitsVal_cons, List.length_cons, pow_succ]
    simp [valStep]; constructor <;> ring

private noncomputable def valCode : Code (fun s : Bits => (qNumOf s, 2 ^ s.length)) := by
  have c : Code (fun z : (ℕ × ℕ) × Bool => valStep z.1 z.2) :=
    (fst'.left.add' (fst'.right.mul' snd'.toNat')).pair' (fst'.right.add' fst'.right)
  have h := c.fold' (0, 1) (Polynomial.C 4 * (Polynomial.X + 1)) (by
    intro pre rest
    rw [val_fold]; simp only [zero_add, one_mul]
    change (delimit (bitEncode (qNumOf pre)) ++ bitEncode (2 ^ pre.length : ℕ)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      length_bitEncode_bits, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have hv : (qNumOf pre).size ≤ pre.length :=
      Nat.size_le.mpr (by simpa using qNumOf_lt_two_pow_add pre 0)
    rw [Nat.size_pow]
    omega)
  simpa only [val_fold, zero_add, one_mul] using h

private def chooseEntry (width : Bits) (g : QGate) (s t : Bits) : GP :=
  if ((List.range width.length).map (fun i =>
      decide (i = g.1 ∨ i = g.2.1 ∨ s.getD i false = t.getD i false))).all id then
    eGP g.2.2 (subIndex g s t)
  else gzero
private def Code.beq' {f g : X → Bool} (a : Code f) (b : Code g) :
    Code (fun x => decide (f x = g x)) := by
  convert a.ite' b (b.ite' (const' false) (const' true)) using 1
  funext x; cases f x <;> cases g x <;> rfl
private def Code.bor' {f g : X → Bool} (a : Code f) (b : Code g) : Code (fun x => f x || g x) := by
  convert a.ite' (const' true) b using 1
  funext x; cases f x <;> rfl
private def allCode : Code (fun s : Bits => s.all id) := by
  have h := polyAllF (P := fun _ z => z.headD false) (polyHead polyAfterFrame)
    (polyConst []) (show IsPolyTime (id : Bits → Bits) from ⟨Turing.idComputableInPolyTime _⟩)
  refine ⟨_, h.comp polyEncode, fun s => congrArg bitEncode ?_⟩
  change allF _ [] (((s.map bitEncode).map delimit).flatten) = s.all id
  simp only [allF, undelimitBlocks_flatten_delimit, List.all_map]; rfl

private noncomputable def Code.choose' {w : X → Bits} {g : X → QGate} {s t : X → Bits}
    (cw : Code w) (cg : Code g) (cs : Code s) (ct : Code t) :
    Code (fun x => chooseEntry (w x) (g x) (s x) (t x)) := by
  let cp : Code (fun v : X × ℕ => decide (v.2 = (g v.1).1 ∨ v.2 = (g v.1).2.1 ∨
      (s v.1).getD v.2 false = (t v.1).getD v.2 false)) := by
    convert (snd'.equalNat (fst'.comp' cg.left)).bor'
      ((snd'.equalNat (fst'.comp' cg.right.left)).bor'
        ((get' false (fst'.comp' cs) snd').beq' (get' false (fst'.comp' ct) snd'))) using 1
  exact ((cw.tab cp).comp' allCode).ite' (cg.entry' cs ct) (const' gzero)

private theorem qBit_list (s : Bits) (k : ℕ) :
    (qBit k (qNumOf s)).val = (s.getD k false).toNat := by
  induction s generalizing k with
  | nil => simp [qBit, qNumOf]
  | cons b s ih =>
    rw [qNumOf_eq_bitsVal, Cslib.Complexity.Karp.EmitSS.bitsVal_cons, ← qNumOf_eq_bitsVal]
    cases k with
    | zero => cases b <;> simp [qBit]
    | succ k =>
      rw [List.getD_cons_succ, ← ih k]
      change (_ / 2 ^ (k + 1))%2 = (_ / 2 ^ k)%2
      rw [pow_succ', ← Nat.div_div_eq_div_mul]
      congr 2
      cases b <;> simp; omega
private theorem chooseEntry_correct {N : ℕ} (w : Bits) (hw : w.length = N) (g : QGate) (s t : Bits)
    (i j : Fin (2 ^ N)) (hi : i.val = qNumOf s) (hj : j.val = qNumOf t) :
    gv (chooseEntry w g s t) = gateEntryNum N g i j := by
  have he (k : ℕ) : qBit k i.val = qBit k j.val ↔ s.getD k false = t.getD k false := by
    rw [Fin.ext_iff, hi, hj, qBit_list, qBit_list]
    cases s.getD k false <;> cases t.getD k false <;> decide
  have heq : ((List.range w.length).map (fun k =>
      decide (k = g.1 ∨ k = g.2.1 ∨ s.getD k false = t.getD k false))).all id = true ↔
      ∀ k : Fin N, k.val ≠ g.1 → k.val ≠ g.2.1 → qBit k.val i.val = qBit k.val j.val := by
    simp only [List.all_map, Function.comp_def, id_eq, List.all_eq_true, List.mem_range, hw,
      decide_eq_true_eq, he, Fin.forall_iff]
    constructor
    · intro H k hk ha hb; exact ((H k hk).resolve_left ha).resolve_left hb
    · intro H k hk
      by_cases ha : k = g.1
      · exact Or.inl ha
      by_cases hb : k = g.2.1
      · exact Or.inr (Or.inl hb)
      exact Or.inr (Or.inr (H k hk ha hb))
  have hidx : qIdx2 (qBit g.1 i.val, qBit g.2.1 i.val) * 4 +
      qIdx2 (qBit g.1 j.val, qBit g.2.1 j.val) = subIndex g s t := by
    simp only [qIdx2, hi, hj, qBit_list, subIndex]; omega
  unfold chooseEntry gateEntryNum
  simp only [heq, hidx]
  split
  · exact gv_eGP _ _
  · rfl

private def word (n off : ℕ) (r : Bits) : Bits := (List.range n).map fun i => r.getD (off + i) false
private def states (w : Bits) (k off : ℕ) (r : Bits) : List Bits :=
  (List.range k).map (fun j => word w.length (off + w.length * j) r)
private def factors (w : Bits) (gs : List QGate) (ss : List Bits) (x : Bits) : List GP :=
  (List.range gs.length).map fun i =>
    chooseEntry w (gs.getD i (0, 0, [])) (ss.getD i []) ((x :: ss).getD i [])
private def endpoint (gs : List QGate) (ss : List Bits) (x : Bits) := (x :: ss).getD gs.length []

private def Code.word' {w r : X → Bits} {off : X → ℕ}
    (cw : Code w) (co : Code off) (cr : Code r) : Code fun x => word (w x).length (off x) (r x) :=
  cw.tab (get' false (fst'.comp' cr) ((fst'.comp' co).add' snd'))
private def Code.states' {w r : X → Bits} {g : X → List QGate} {off : X → ℕ}
    (cw : Code w) (cg : Code g) (co : Code off) (cr : Code r) :
    Code fun x => states (w x) (g x).length (off x) (r x) := by
  simpa only [states, List.length_replicate] using (cg.comp' Code.marks).tab
    ((fst'.comp' cw).word'
    ((fst'.comp' co).add' ((fst'.comp' (cw.comp' Code.len')).mul' snd')) (fst'.comp' cr))
private noncomputable def Code.factors' {w x : X → Bits} {g : X → List QGate} {s : X → List Bits}
    (cw : Code w) (cg : Code g) (cs : Code s) (cx : Code x) :
    Code fun u => factors (w u) (g u) (s u) (x u) := by
  simpa only [factors, List.length_replicate] using (cg.comp' Code.marks).tab
    ((fst'.comp' cw).choose'
    (get' (0, 0, []) (fst'.comp' cg) snd') (get' [] (fst'.comp' cs) snd')
    (get' [] (fst'.comp' (cx.cons' cs)) snd'))
private def Code.endpoint' {g : X → List QGate} {s : X → List Bits}
    {x : X → Bits} (cg : Code g) (cs : Code s) (cx : Code x) :
    Code fun u => endpoint (g u) (s u) (x u) :=
  get' [] (cx.cons' cs) (cg.comp' Code.len')

private theorem factors_cons (w x y : Bits) (g : QGate) (gs : List QGate) (ss : List Bits) :
    factors w (g :: gs) (y :: ss) x = chooseEntry w g y x :: factors w gs ss y := by
  simp [factors, List.range_succ_eq_map, Function.comp_def]

private theorem walk_spec {N : ℕ} (w : Bits) (hw : w.length = N) (gs : List QGate)
    (p : Fin gs.length → Fin (2 ^ N)) (ss : List Bits) (t : Fin (2 ^ N)) (x : Bits)
    (hxs : ss.length = gs.length) (hx : qNumOf x = t.val)
    (hs : ∀ i, qNumOf (ss.getD i.val []) = (p i).val) :
    ((factors w gs ss x).map gv).prod = pathNum N gs p t ∧
    qNumOf (endpoint gs ss x) = (pathEnd N gs p t).val := by
  induction gs generalizing ss t x with
  | nil => simpa [factors, pathNum, pathEnd, endpoint] using hx
  | cons g gs ih =>
    cases ss with
    | nil => simp at hxs
    | cons y ys =>
      have hy : qNumOf y = (p 0).val := hs 0
      have htail := ih (Fin.tail p) ys (p 0) y (by simpa using hxs) hy (fun i => hs i.succ)
      rw [factors_cons, List.map_cons, List.prod_cons,
        chooseEntry_correct w hw g y x _ _ hy.symm hx.symm, htail.1, pathNum, mul_comm]
      exact ⟨rfl, htail.2⟩

private theorem bitsIndex_val {n : ℕ} (r : Coin n) :
    (bitsIndex n r).val = qNumOf (List.ofFn r) := by
  have hbit (b : Bool) : (finTwoEquiv.symm b).val = b.toNat := by
    cases b <;> rfl
  change (∑ i : Fin n, (finTwoEquiv.symm (r i)).val * 2 ^ i.val) = _
  simp_rw [hbit]
  induction n with
  | zero => simp [qNumOf]
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, qNumOf, ← ih]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    rw [Finset.mul_sum, show (if r 0 then 1 else 0) = (r 0).toNat from by cases r 0 <;> rfl]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
private theorem word_ofFn (n off : ℕ) (r : Bits) :
    word n off r = List.ofFn fun i : Fin n => r.getD (off + i.val) false := by
  apply List.ext_getElem
  · simp [word]
  · intro i hi hj; simp [word]
private theorem states_get (w : Bits) (k off : ℕ) (r : Bits) (i : Fin k) :
    (states w k off r).getD i.val [] = word w.length (off + w.length * i.val) r := by
  rw [List.getD_eq_getElem _ _ (by simp [states])]
  simp [states]

private def pathInfo (w : Bits) (gs : List QGate) (x r : Bits) (off : ℕ) : GP × Bits :=
  let ss := states w gs.length off r
  (gpProd (factors w gs ss x), endpoint gs ss x)
private noncomputable def Code.info' {w x r : X → Bits} {gs : X → List QGate} {off : X → ℕ}
    (cw : Code w) (cg : Code gs) (cx : Code x) (cr : Code r) (co : Code off) :
    Code fun u => pathInfo (w u) (gs u) (x u) (r u) (off u) :=
  let cs := cw.states' cg co cr
  ((cw.factors' cg cs cx).comp' gpProdCode).pair' (cg.endpoint' cs cx)

private def dotZ (z z' : GP) : ZP := za (zm z.1 z'.1) (zm z.2 z'.2)
private theorem dotZ_correct (z z' : GP) : zv (dotZ z z') = (gv z * star (gv z')).re := by
  simp [dotZ, zv, gv, za, zm, Zsqrtd.re_mul]; ring
private def rowZ (p q : GP × Bits) : ZP :=
  if decide (qNumOf p.2 = qNumOf q.2) then
    if p.2.headD false then dotZ p.1 q.1 else zn (dotZ p.1 q.1)
  else (0, 0)
private noncomputable def Code.row' {p q : X → GP × Bits}
    (a : Code p) (b : Code q) : Code fun x => rowZ (p x) (q x) := by
  let d := (a.left.left.zm' b.left.left).za' (a.left.right.zm' b.left.right)
  have hh : Code (fun x => (p x).2.headD false) := by
    convert get' false a.right (const' 0) using 1
    funext x; cases (p x).2 <;> rfl
  exact ((a.right.comp' valCode.left).equalNat (b.right.comp' valCode.left)).ite'
    (hh.ite' d d.zn') (const' (0, 0))
-- Read two paths and a ticket; compare using only addition and unsigned comparison.
private def simulate (w : Bits) (gs : List QGate) (x r : Bits) : Bool :=
  let d := gs.length * w.length
  let k := ticketWidth gs
  let p := pathInfo w gs x r 0
  let q := pathInfo w gs x r d
  let z := rowZ p q
  decide (qNumOf (word (k + 1) (d + d) r) + z.2 < 2 ^ k + z.1)

private def Code.encoded : Code (bitEncode (α := A)) :=
  ⟨_, polyEncode, fun _ => rfl⟩
private def Code.onBits {f : Bits → B} (h : IsPolyTime f) : Code f := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  exact ⟨_, (hu.comp h).comp polyEncode, fun x => by
    simp only [Function.comp_apply, unframeBits_encode]⟩
private noncomputable def Code.simulate' {w x r : X → Bits}
    {gs : X → List QGate} (cw : Code w) (cg : Code gs) (cx : Code x) (cr : Code r) :
    Code fun u => simulate (w u) (gs u) (x u) (r u) := by
  let d := (cg.comp' Code.len').mul' (cw.comp' Code.len')
  let z := (cw.info' cg cx cr (const' 0)).row' (cw.info' cg cx cr d)
  let bytes := cg.comp' Code.encoded
  let k := bytes.comp' (Code.onBits (polySize (Polynomial.C 2 * Polynomial.X)))
  let j := bytes.comp' (Code.onBits (polySize (Polynomial.C 2 * Polynomial.X + 1)))
  let t := (j.word' (d.add' d) cr).comp' valCode.left
  convert (t.add' z.right).lt' ((k.comp' valCode.right).add' z.left) using 1
  funext u
  simp [simulate, ticketWidth, List.length_replicate]

private theorem pathInfo_spec {N : ℕ} (w : Bits) (hw : w.length = N) (gs : List QGate)
    (t : Fin (2 ^ N)) (x r : Bits) (off : ℕ) (hx : qNumOf x = t.val)
    (p : Fin gs.length → Fin (2 ^ N))
    (hp : ∀ i, (p i).val = qNumOf (word N (off + N * i.val) r)) :
    gv (pathInfo w gs x r off).1 = pathNum N gs p t ∧
      qNumOf (pathInfo w gs x r off).2 = (pathEnd N gs p t).val := by
  let ss := states w gs.length off r
  obtain ⟨h1, h2⟩ := walk_spec w hw gs p ss t x (by simp [ss, states]) hx (by
    intro i; rw [states_get, hw, hp])
  change gv ((factors w gs ss x).foldl gm gone) = _ ∧ _
  rw [gv_prod, show gv gone = 1 from rfl, one_mul, h1]
  exact ⟨rfl, h2⟩

private theorem rowZ_spec {N : ℕ} (gs : List QGate) (t : Fin (2 ^ N))
    (u : (Fin gs.length → Fin (2 ^ N)) × (Fin gs.length → Fin (2 ^ N))) (p q : GP × Bits)
    (hp : gv p.1 = pathNum N gs u.1 t) (hq : gv q.1 = pathNum N gs u.2 t)
    (he : qNumOf p.2 = (pathEnd N gs u.1 t).val) (he' : qNumOf q.2 = (pathEnd N gs u.2 t).val) :
    zv (rowZ p q) = rowWeight gs t u := by
  have hbit : (qBit 0 (pathEnd N gs u.1 t).val).val = (p.2.headD false).toNat := by
    rw [← he, qBit_list]; cases p.2 <;> rfl
  have ho : outSign (pathEnd N gs u.1 t) = (if p.2.headD false then 1 else -1) := by
    unfold outSign
    simp only [Fin.ext_iff, hbit]; cases p.2.headD false <;> decide
  simp only [rowZ, rowWeight, decide_eq_true_eq, he, he', ← Fin.ext_iff, ho]
  split
  · rw [← hp, ← hq, ← dotZ_correct]
    split
    · rw [one_mul]
    · simp only [neg_one_mul, zv, zn]; ring
  · rfl

private def sample (N d k : ℕ) (r : Bits) := rowEquiv N d k (fun i => r.getD i.val false)
private theorem read_left (N d k : ℕ) (r : Bits) (i : Fin d) :
    ((sample N d k r).1.1 i).val = qNumOf (word N (0 + N * i.val) r) := by
  rw [word_ofFn, ← bitsIndex_val]
  change (bitsIndex N (fun l => r.getD (l.val + N * i.val) false)).val = _
  congr 2
  funext l
  rw [Nat.zero_add, Nat.add_comm]
private theorem read_right (N d k : ℕ) (r : Bits) (i : Fin d) :
    ((sample N d k r).1.2 i).val = qNumOf (word N (d * N + N * i.val) r) := by
  rw [word_ofFn, ← bitsIndex_val]
  change (bitsIndex N (fun l => r.getD (d * N + (l.val + N * i.val)) false)).val = _
  congr 2
  funext l; congr 1; omega
private theorem read_ticket (N d k : ℕ) (r : Bits) :
    (sample N d k r).2.val = qNumOf (word (k + 1) (d * N + d * N) r) := by
  rw [word_ofFn, ← bitsIndex_val]; rfl

private theorem simulate_eq (w : Bits) (gs : List QGate) (t : Fin (2 ^ w.length)) (x r : Bits)
    (hx : qNumOf x = t.val) :
    simulate w gs x r = draw gs t (ticketWidth gs) (fun i => r.getD i.val false) := by
  let N := w.length
  let d := gs.length * N
  let k := ticketWidth gs
  let z := sample N gs.length k r
  let p := pathInfo w gs x r 0
  let q := pathInfo w gs x r d
  obtain ⟨hp, he⟩ := pathInfo_spec w rfl gs t x r 0 hx z.1.1 (read_left N gs.length k r)
  obtain ⟨hq, he'⟩ := pathInfo_spec w rfl gs t x r d hx z.1.2 (read_right N gs.length k r)
  have hg := rowZ_spec gs t z.1 p q hp hq he he'
  have ht := read_ticket N gs.length k r
  change decide (qNumOf (word (k + 1) (d + d) r) + (rowZ p q).2 < 2 ^ k + (rowZ p q).1) =
    decide ((z.2.val : ℤ) < ((2 ^ k : ℕ) : ℤ) + rowWeight gs t z.1)
  rw [← hg, ← ht]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, zv]
  have cmp (j M a b : ℕ) : j + b < M + a ↔ (j : ℤ) < (M : ℤ) + ((a : ℤ) - b) := by omega
  exact (cmp z.2.val (2 ^ k) (rowZ p q).1 (rowZ p q).2).trans decide_eq_true_iff.symm

private theorem evaluator_poly (a : Polynomial ℕ) (g : Bits → List QGate) (hg : IsPolyTime g) :
    IsPolyTime (verifier a g) := by
  let w (x : Bits) := List.replicate (x.length + a.eval x.length) false
  have cw : Code w := by
    convert Code.onBits (polySize (Polynomial.X + a)) using 1
    funext x; simp [w]
  have h := code_poly ((fst'.comp' cw).simulate' (fst'.comp' (Code.onBits hg)) fst' snd')
  convert h using 1
  funext ⟨x, r⟩
  have hw : (w x).length = x.length + a.eval x.length := List.length_replicate ..
  have castEq {N : ℕ} (w' : Bits) (hw' : w'.length = N) (t' : Fin (2 ^ N))
      (h' : qNumOf x = t'.val) :
      simulate w' (g x) x r = draw (g x) t' (ticketWidth (g x)) (fun i => r.getD i.val false) := by
    subst N; exact simulate_eq w' (g x) t' x r h'
  exact (castEq (w x) hw (bqpInitIndex x _) rfl).symm

/-- **BQP is contained in PP.** Every decision problem in BQP lies in PP.

Source: E. Bernstein and U. Vazirani, "Quantum
complexity theory", SIAM Journal on Computing 26 (1997), 1411-1473 (BQP ⊆ PP);
L. Adleman, J. DeMarrais, and M.-D. Huang, "Quantum computability", SIAM
Journal on Computing 26 (1997), 1524-1540; S. Arora and B. Barak, Computational
Complexity: A Modern Approach, 2009, Theorem 10.2. -/
public theorem bqp_subset_pp :
    BQP ⊆ PP := by
  intro L h
  obtain ⟨a, s, gates, hg, hs, hwf, hL⟩ := exists_pathPairGap_of_mem_BQP h
  have hraw := hg.comp (polyEncode
    (α := List QGate))
  obtain ⟨q, hq⟩ := hraw.length_bound
  let p : Polynomial ℕ := (s + s) * (Polynomial.X + a) + (q + q + 1)
  refine ⟨p, verifier a gates, evaluator_poly a gates hg, fun x => ?_⟩
  have hq' : (bitEncode (gates x)).length ≤ q.eval x.length := hq x
  have hx := Nat.mul_le_mul_right (x.length + a.eval x.length) (hs x)
  have hm : bitsNeeded (x.length + a.eval x.length) (gates x) ≤ p.eval x.length := by
    simp only [bitsNeeded, ticketWidth, p, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Nat.add_mul]; omega
  have he := (verifier_sign a gates x (hwf x) _ hm).trans (hL x).symm
  rw [gapBits, count_eq_ncard, sub_pos] at he
  constructor <;> intro h
  · exact_mod_cast he.mpr h
  · exact_mod_cast le_of_not_gt (mt he.mp (by simp [h]))

end MetaMathlibExt.Complexity.KeyTheorems.BQPSubsetPP
