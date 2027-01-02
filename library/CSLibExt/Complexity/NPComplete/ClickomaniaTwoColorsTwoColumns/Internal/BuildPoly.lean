/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal.Build
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import Mathlib.Tactic.Ring

/-!
# The cut board is computed in polynomial time

Inputs carry a unary bound `u`; every run length is cut at `capOf` of the sizes of the input, a
polynomial in its encoding length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding

section Poly

variable {α : Type} [BitstringEncoding α]

theorem polyRaw_min {k m : α → ℕ} (hk : PolyRaw k) (hm : PolyRaw m) :
    PolyRaw fun a => min (k a) (m a) :=
  (PolyRaw.natSub hk (PolyRaw.natSub hk hm)).congr fun _ => Nat.sub_sub_eq_min _ _

theorem polyRaw_repC {P k : α → ℕ} (hP : PolyRaw P) (hk : PolyRaw k) (r : Polynomial ℕ)
    (hr : ∀ a, P a ≤ r.eval (bitEncode a).length) (c : ℕ) :
    PolyRaw fun a => repC (P a) (k a) c :=
  (PolyRaw.listMap (f := fun _ _ => c)
      (PolyRaw.range (polyRaw_min hk hP) r fun a => (min_le_right _ _).trans (hr a))
      (PolyRaw.const c)).congr
    fun a => by simp [repC, List.map_const']

theorem polyRaw_parity (x y : ℕ) : PolyRaw fun r : ℕ => if r % 2 = 0 then x else y := by
  have hmod : PolyRaw fun r : ℕ => r - 2 * (r / 2) :=
    PolyRaw.natSub PolyRaw.id (PolyRaw.natMul (PolyRaw.const 2)
      (PolyRaw.natDiv PolyRaw.id (PolyRaw.const 2)))
  refine (PolyRaw.ite ((PolyRaw.pair hmod (PolyRaw.const 0)).comp PolyRaw.natEq)
    (PolyRaw.const x) (PolyRaw.const y)).congr fun r => ?_
  have : r - 2 * (r / 2) = r % 2 := by omega
  simp [this]

theorem polyRaw_altC {P h : α → ℕ} (hP : PolyRaw P) (hh : PolyRaw h) (r : Polynomial ℕ)
    (hr : ∀ a, P a ≤ r.eval (bitEncode a).length) (x y : ℕ) :
    PolyRaw fun a => altC (P a) x y (h a) :=
  (PolyRaw.listMap (f := fun _ q => if q % 2 = 0 then x else y)
      (PolyRaw.range (polyRaw_min hh hP) r fun a => (min_le_right _ _).trans (hr a))
      (PolyRaw.snd.comp (polyRaw_parity x y))).congr
    fun a => by simp [altC, alt]

end Poly

/-! ### The board of a bounded input -/

/- A unary bound, the items and the target of a 3-PARTITION instance. -/
abbrev Inp := List Bool × (List ℕ × ℕ)

/- The size `K = 2|u| + n + 1` of an input; it is also the offset added to every item. -/
def sizeN (x : Inp) : ℕ := 2 * x.1.length + x.2.1.length + 1

/- The factor `K²` by which the shifted items and the target are multiplied. -/
def facOf (x : Inp) : ℕ := sizeN x * sizeN x

/- The cut applied to every run length. -/
def capOf (x : Inp) : ℕ := 1000 * (facOf x * facOf x)

/- The items, cut at the bound, shifted by the offset and multiplied by the factor. -/
def itemsOf (x : Inp) : List ℕ := x.2.1.map fun v => facOf x * (min v x.1.length + sizeN x)

/- The target: the cut bound plus three offsets, times the factor. -/
def tgtOf (x : Inp) : ℕ := facOf x * (min x.2.2 x.1.length + 3 * sizeN x)

/- The number of targets. -/
def mOf (x : Inp) : ℕ := x.2.1.length / 3

/- The instance has `3m` items and total `m` times the target. -/
def validOf (x : Inp) : Bool :=
  decide (x.2.1.length - 3 * (x.2.1.length / 3) = 0) && decide ((itemsOf x).sum = mOf x * tgtOf x)

/- The board of a bounded input: one column of two white tiles (a yes-instance) without items,
the empty board (not well formed) for an invalid input. -/
def buildBoard (x : Inp) : List (List ℕ) :=
  if x.2.1.length = 0 then [[0, 0]] else
    if validOf x then boardCap (capOf x) (itemsOf x) (tgtOf x) (mOf x) else []

theorem sizeN_le (x : Inp) : sizeN x ≤ 2 * (bitEncode x).length + 1 := by
  have h1 := PolyRaw.length_le_encode_list x.1
  have h2 := PolyRaw.length_le_encode_list x.2.1
  have : (bitEncode x).length = 2 * (bitEncode x.1).length + 1 + (2 * (bitEncode x.2.1).length + 1 +
      (bitEncode x.2.2).length) := by
    rw [PolyRaw.encode_prod, PolyRaw.encode_prod]
    simp only [List.length_append, length_delimit]
  unfold sizeN
  omega

/- The polynomial bounding the cut. -/
noncomputable def capPoly : Polynomial ℕ :=
  Polynomial.C 1000 * (((Polynomial.C 2 * Polynomial.X + 1) * (Polynomial.C 2 * Polynomial.X + 1)) *
    ((Polynomial.C 2 * Polynomial.X + 1) * (Polynomial.C 2 * Polynomial.X + 1)))

theorem capOf_le (x : Inp) : capOf x ≤ capPoly.eval (bitEncode x).length := by
  have h := sizeN_le x
  simp only [capOf, facOf, capPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h h) (Nat.mul_le_mul h h))

theorem capOf_le_pair {β : Type} [BitstringEncoding β] (p : Inp × β) :
    capOf p.1 ≤ capPoly.eval (bitEncode p).length := by
  have h := sizeN_le p.1
  have hp : (bitEncode p.1).length ≤ (bitEncode p).length := by
    rw [PolyRaw.encode_prod p, List.length_append, length_delimit]
    omega
  have h' : sizeN p.1 ≤ 2 * (bitEncode p).length + 1 := by omega
  simp only [capOf, facOf, capPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h' h') (Nat.mul_le_mul h' h'))

section BuildPoly

/- The length of the unary bound. -/
theorem pLenU : PolyRaw fun x : Inp => x.1.length :=
  PolyRaw.comp (f := fun x : Inp => x.1) PolyRaw.fst PolyRaw.length

theorem pLenL : PolyRaw fun x : Inp => x.2.1.length :=
  PolyRaw.comp (f := fun x : Inp => x.2.1) PolyRaw.snd_fst PolyRaw.length

theorem pSize : PolyRaw sizeN :=
  (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) pLenU) pLenL)
    (PolyRaw.const 1)).congr fun _ => rfl

theorem pFac : PolyRaw facOf := (PolyRaw.natMul pSize pSize).congr fun _ => rfl

theorem pCap : PolyRaw capOf :=
  (PolyRaw.natMul (PolyRaw.const 1000) (PolyRaw.natMul pFac pFac)).congr fun _ => rfl

theorem pItems : PolyRaw itemsOf := by
  have hin : PolyRaw fun p : Inp × ℕ => facOf p.1 * (min p.2 p.1.1.length + sizeN p.1) :=
    PolyRaw.natMul (PolyRaw.fst.comp pFac)
      (PolyRaw.natAdd (polyRaw_min PolyRaw.snd (PolyRaw.fst.comp pLenU)) (PolyRaw.fst.comp pSize))
  exact (PolyRaw.listMap (h := fun x : Inp => x.2.1)
    (f := fun x v => facOf x * (min v x.1.length + sizeN x)) PolyRaw.snd_fst hin).congr fun _ => rfl

theorem pTgt : PolyRaw tgtOf :=
  (PolyRaw.natMul pFac (PolyRaw.natAdd (polyRaw_min PolyRaw.snd_snd pLenU)
    (PolyRaw.natMul (PolyRaw.const 3) pSize))).congr fun _ => rfl

theorem pM : PolyRaw mOf :=
  (PolyRaw.natDiv pLenL (PolyRaw.const 3)).congr fun _ => rfl

theorem pSum : PolyRaw fun x : Inp => (itemsOf x).sum := pItems.comp PolyRaw.listSumNat

theorem pValid : PolyRaw validOf := by
  have h1 : PolyRaw fun x : Inp => decide (x.2.1.length - 3 * (x.2.1.length / 3) = 0) :=
    (PolyRaw.pair (PolyRaw.natSub pLenL (PolyRaw.natMul (PolyRaw.const 3)
      (PolyRaw.natDiv pLenL (PolyRaw.const 3)))) (PolyRaw.const 0)).comp PolyRaw.natEq
  have h2 : PolyRaw fun x : Inp => decide ((itemsOf x).sum = mOf x * tgtOf x) :=
    (PolyRaw.pair pSum (PolyRaw.natMul pM pTgt)).comp PolyRaw.natEq
  exact (PolyRaw.boolOp (· && ·) h1 h2).congr fun _ => rfl

theorem mOf_le (x : Inp) : mOf x ≤ Polynomial.X.eval (bitEncode x).length := by
  have := sizeN_le x
  simp only [mOf, sizeN, Polynomial.eval_X] at *
  omega

end BuildPoly

section Columns

theorem pMargin : PolyRaw fun x : Inp => margin (itemsOf x).sum (mOf x) :=
  (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 8) pSum)
    (PolyRaw.natMul pM (PolyRaw.natAdd pM (PolyRaw.const 6)))) (PolyRaw.const 16)).congr
    fun _ => rfl

/- Lifting a map on inputs to pairs (input, index). -/
theorem pFst {g : Inp → ℕ} (hg : PolyRaw g) : PolyRaw fun p : Inp × ℕ => g p.1 :=
  PolyRaw.fst.comp hg

theorem pGadgetLeft : PolyRaw fun p : Inp × ℕ =>
    gadgetLeftC (capOf p.1) ((p.2 + 1) * tgtOf p.1) (margin (itemsOf p.1).sum (mOf p.1))
      (mOf p.1) := by
  have hP := pFst pCap
  have ht : PolyRaw fun p : Inp × ℕ => (p.2 + 1) * tgtOf p.1 :=
    PolyRaw.natMul (PolyRaw.natAdd PolyRaw.snd (PolyRaw.const 1)) (pFst pTgt)
  have hΦ := pFst pMargin
  have hm := pFst pM
  have hb := capOf_le_pair (β := ℕ)
  have e0 := polyRaw_repC hP (PolyRaw.natAdd hm (PolyRaw.const 5)) capPoly hb 1
  have e1 := polyRaw_repC hP (PolyRaw.natAdd hΦ (PolyRaw.const 1)) capPoly hb 0
  have e2 := polyRaw_altC hP (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hΦ)
    (PolyRaw.const 1)) capPoly hb 1 0
  have e3 := polyRaw_repC hP (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hΦ)
    (PolyRaw.natMul (PolyRaw.const 2) hm)) (PolyRaw.const 6)) capPoly hb 0
  have e4 := polyRaw_repC hP (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) ht)
    hΦ) (PolyRaw.const 1)) capPoly hb 0
  exact ((((e0.append e1).append e2).append e3).append (PolyRaw.const [1]) |>.append e4).congr
    fun _ => rfl

theorem pGadgetRight : PolyRaw fun p : Inp × ℕ =>
    gadgetRightC (capOf p.1) (if p.2 + 1 < mOf p.1 then (p.2 + 2) * tgtOf p.1 else 0)
      (margin (itemsOf p.1).sum (mOf p.1)) (mOf p.1) := by
  have hP := pFst pCap
  have ht' : PolyRaw fun p : Inp × ℕ => if p.2 + 1 < mOf p.1 then (p.2 + 2) * tgtOf p.1 else 0 :=
    PolyRaw.ite ((PolyRaw.pair (PolyRaw.natAdd PolyRaw.snd (PolyRaw.const 1)) (pFst pM)).comp
      PolyRaw.natLt |>.congr fun _ => rfl)
      (PolyRaw.natMul (PolyRaw.natAdd PolyRaw.snd (PolyRaw.const 2)) (pFst pTgt)) (PolyRaw.const 0)
      |>.congr fun p => by simp
  have hΦ := pFst pMargin
  have hm := pFst pM
  have hb := capOf_le_pair (β := ℕ)
  have e0 := polyRaw_repC hP (PolyRaw.const 3) capPoly hb 1
  have e1 := polyRaw_repC hP (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hΦ)
    (PolyRaw.const 2)) capPoly hb 0
  have e2 := polyRaw_altC hP (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) hΦ)
    (PolyRaw.natMul (PolyRaw.const 2) hm)) (PolyRaw.const 5)) capPoly hb 1 0
  have e3 := polyRaw_repC hP (PolyRaw.natAdd (PolyRaw.natAdd hΦ hm) (PolyRaw.const 3)) capPoly hb 0
  have e4 := polyRaw_repC hP (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) ht')
    hΦ) (PolyRaw.const 1)) capPoly hb 0
  exact ((((e0.append e1).append e2).append e3).append (PolyRaw.const [1]) |>.append e4).congr
    fun _ => rfl

end Columns

section Board

theorem pLeft : PolyRaw fun x : Inp => leftColC (capOf x) (itemsOf x) (tgtOf x) (mOf x) := by
  have hb := capOf_le
  have e1 := polyRaw_altC pCap (PolyRaw.natMul (PolyRaw.const 2) pM) capPoly hb 0 1
  have e2 := polyRaw_altC pCap (PolyRaw.natMul (PolyRaw.const 8) pSum) capPoly hb 0 1
  have e3 := polyRaw_repC pCap (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul
    (PolyRaw.const 4) pSum) (pItems.comp PolyRaw.length)) pMargin) (PolyRaw.const 2)) capPoly hb 0
  have e4 := PolyRaw.listFlatMap (h := fun x : Inp => List.range (mOf x))
    (f := fun x j => gadgetLeftC (capOf x) ((j + 1) * tgtOf x) (margin (itemsOf x).sum (mOf x))
      (mOf x))
    (PolyRaw.range pM Polynomial.X mOf_le) pGadgetLeft
  exact (((e1.append e2).append e3).append e4).congr fun _ => rfl

theorem pRight : PolyRaw fun x : Inp => rightColC (capOf x) (itemsOf x) (tgtOf x) (mOf x) := by
  have hb := capOf_le
  have e1 := polyRaw_altC pCap (PolyRaw.natMul (PolyRaw.const 2) pM) capPoly hb 1 0
  have e2 := polyRaw_repC pCap (PolyRaw.natMul (PolyRaw.const 8) pSum) capPoly hb 0
  have hst : PolyRaw fun p : Inp × ℕ => repC (capOf p.1) (4 * p.2) 1 ++ [0] :=
    (polyRaw_repC (pFst pCap) (PolyRaw.natMul (PolyRaw.const 4) PolyRaw.snd) capPoly
      (capOf_le_pair (β := ℕ)) 1).append (PolyRaw.const [0])
  have e3 := PolyRaw.listFlatMap (h := itemsOf) (f := fun x v => repC (capOf x) (4 * v) 1 ++ [0])
    pItems hst
  have e4 := polyRaw_repC pCap (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4)
    pTgt) pMargin) (PolyRaw.const 1)) capPoly hb 0
  have e5 := PolyRaw.listFlatMap (h := fun x : Inp => List.range (mOf x))
    (f := fun x j => gadgetRightC (capOf x) (if j + 1 < mOf x then (j + 2) * tgtOf x else 0)
      (margin (itemsOf x).sum (mOf x)) (mOf x))
    (PolyRaw.range pM Polynomial.X mOf_le) pGadgetRight
  exact (((((e1.append e2).append (PolyRaw.const [0])).append e3).append e4).append e5).congr
    fun _ => rfl

/- **The board of a bounded input is computed in polynomial time.** -/
theorem pBuild : PolyRaw buildBoard :=
  (PolyRaw.ite ((PolyRaw.pair pLenL (PolyRaw.const 0)).comp PolyRaw.natEq) (PolyRaw.const [[0, 0]])
    (PolyRaw.ite pValid (PolyRaw.cons pLeft (PolyRaw.singleton pRight)) (PolyRaw.const []))).congr
    fun x => by simp only [buildBoard, decide_eq_true_eq, boardCap]

end Board

section Eq

theorem itemsOf_le (x : Inp) : ∀ v ∈ itemsOf x, v ≤ facOf x * (2 * sizeN x) := by
  intro v hv
  simp only [itemsOf, List.mem_map] at hv
  obtain ⟨w, -, rfl⟩ := hv
  have : min w x.1.length ≤ sizeN x := (min_le_right _ _).trans (by unfold sizeN; omega)
  exact Nat.mul_le_mul_left _ (by omega)

theorem sum_itemsOf_le (x : Inp) : (itemsOf x).sum ≤ 2 * (facOf x * facOf x) := by
  have h := List.sum_le_length_nsmul (itemsOf x) (facOf x * (2 * sizeN x)) (itemsOf_le x)
  have hl : (itemsOf x).length ≤ sizeN x := by simp [itemsOf, sizeN]; omega
  simp only [smul_eq_mul] at h
  calc (itemsOf x).sum ≤ (itemsOf x).length * (facOf x * (2 * sizeN x)) := h
    _ ≤ sizeN x * (facOf x * (2 * sizeN x)) := Nat.mul_le_mul_right _ hl
    _ = 2 * (facOf x * facOf x) := by simp only [facOf]; ring

/- **For a valid input the computed board is the board of the instance.** -/
theorem buildBoard_eq {x : Inp} (hn : x.2.1.length ≠ 0) (hv : validOf x = true) :
    buildBoard x = board (itemsOf x) (tgtOf x) (mOf x) := by
  simp only [buildBoard, hn, hv, ↓reduceIte]
  apply boardCap_eq
  have hN : 1 ≤ sizeN x := by unfold sizeN; omega
  have hF : sizeN x ≤ facOf x := by unfold facOf; exact Nat.le_mul_of_pos_left _ hN
  have hF1 : 1 ≤ facOf x := hN.trans hF
  have hFF : facOf x ≤ facOf x * facOf x := Nat.le_mul_of_pos_left _ hF1
  have hS := sum_itemsOf_le x
  have hT : tgtOf x ≤ facOf x * (4 * sizeN x) := by
    have : min x.2.2 x.1.length ≤ sizeN x := (min_le_right _ _).trans (by unfold sizeN; omega)
    unfold tgtOf; exact Nat.mul_le_mul_left _ (by omega)
  have hm : mOf x + 1 ≤ sizeN x := by unfold mOf sizeN; omega
  have hl : (itemsOf x).length ≤ sizeN x := by simp [itemsOf, sizeN]; omega
  have hmT : (mOf x + 1) * tgtOf x ≤ 4 * (facOf x * facOf x) := by
    calc (mOf x + 1) * tgtOf x ≤ sizeN x * (facOf x * (4 * sizeN x)) := Nat.mul_le_mul hm hT
      _ = 4 * (facOf x * facOf x) := by simp only [facOf]; ring
  have hmm : mOf x * (mOf x + 6) ≤ 7 * facOf x := by
    calc mOf x * (mOf x + 6) ≤ sizeN x * (7 * sizeN x) := Nat.mul_le_mul (by omega) (by omega)
      _ = 7 * facOf x := by simp only [facOf]; ring
  simp only [margin, capOf]
  omega

end Eq

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns.Internal
