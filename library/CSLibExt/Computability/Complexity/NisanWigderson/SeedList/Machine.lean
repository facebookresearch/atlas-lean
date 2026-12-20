/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Prims
public import CSLibExt.Computability.Complexity.NisanWigderson.SeedList.Spec
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# The loops of the seed-list machine

The four loops that compute the Nisan–Wigderson seed list on raw bit strings, each with its
polynomial-time bound and its value:

* `cntD`: the seed length, as the number of $j < M$ with $a j \le N$ (`length_cntD`).
* `capC`: the number of blocks kept, as the number of $j < p(n)$ with $(j + 1)^{10} \le 2^a$
  (`length_capC`).
* `greedyL`: the greedy search over the masks of $0, \dots, 2^d - 1$ (`greedyL_eq`).
* `outL`: the seed list itself, one row per seed, each row read off the table through the kept
  masks (`outL_eq`), with `rowL` computing one row.

## References

* [S. Vadhan, *Pseudorandomness* (§7.4.2, Construction 7.23)][vadhan2012pseudorandomness]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.SeedList

open MetaMathlibExt ComplexityTheory BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

set_option autoImplicit false

/-! ### The seed length -/

/-- **Step of the threshold count.** One step on the record `(counter, a * j, count, a, N)`. -/
def dStep (s : List Bool) : List Bool :=
  pk [(fld 0 s).tail, fld 1 s ++ fld 3 s,
    if (fld 1 s).length ≤ (fld 4 s).length then fld 2 s ++ [true] else fld 2 s, fld 3 s, fld 4 s]

/-- **Threshold count.** The number of $j < |M|$ with $|A| \cdot j \le |N|$, in unary. -/
def cntD (M A N : List Bool) : List Bool :=
  fld 2 (runLoop dStep (fld 0) sqB (pk [M, [], [], A, N]))

private theorem dStep_iter (M A N : List Bool) (hA : 0 < A.length) : ∀ i : ℕ,
    dStep^[i] (pk [M, [], [], A, N]) =
      pk [M.drop i, repU i A, List.replicate (min i (N.length / A.length + 1)) true, A, N] := by
  intro i
  induction i with
  | zero => simp [repU]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    have key : i * A.length ≤ N.length ↔ i < N.length / A.length + 1 := by
      rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hA]
    simp only [dStep, fld_pk, List.getD_cons_zero, List.getD_cons_succ, length_repU]
    by_cases h : i * A.length ≤ N.length
    · have h₁ := key.mp h
      simp only [h, ↓reduceIte]
      rw [min_eq_left h₁.le, min_eq_left (by omega)]
      simp [List.tail_drop, repU_succ', List.replicate_succ']
    · have hK : N.length / A.length + 1 ≤ i := by
        by_contra hc
        exact h (key.mpr (by omega))
      simp only [h, ↓reduceIte]
      rw [min_eq_right hK, min_eq_right (by omega)]
      simp [List.tail_drop, repU_succ']

private theorem polyDStep : IsPolyTime dStep :=
  polyPk5 ((polyFld 0).comp polyTail) (polyAppend (polyFld 1) (polyFld 3))
    (polyIteP (polyLenLe (polyFld 1) (polyFld 4)) (polyAppend (polyFld 2) (polyConst [true]))
      (polyFld 2)) (polyFld 3) (polyFld 4)

/-- **The threshold count is polynomial-time.** If $f$, $g$ and $h$ are polynomial-time, so is
$s \mapsto$ `cntD (f s) (g s) (h s)`. -/
theorem polyCntD {f g h : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g)
    (hh : IsPolyTime h) : IsPolyTime fun s => cntD (f s) (g s) (h s) :=
  (polyPk5 hf (polyConst []) (polyConst []) hg hh).comp
    ((polyRunLoop polyDStep (polyFld 0) polySqB).comp (polyFld 2))

/-- **Length of the threshold count.** For $|A| > 0$, `cntD M A N` has length
$\min(|M|, \lfloor |N| / |A| \rfloor + 1)$. -/
theorem length_cntD (M A N : List Bool) (hA : 0 < A.length) :
    (cntD M A N).length = min M.length (N.length / A.length + 1) := by
  unfold cntD
  rw [runLoop_eq_of_growth (c := fun s => 7 + 2 * (fld 3 s).length)]
  · simp only [fld_pk, List.getD_cons_zero]
    rw [dStep_iter M A N hA]
    simp
  · intro s; simp [dStep]
  · intro s
    refine (length_pk5_le s _ _ _ _ _).trans ?_
    split_ifs <;> simp only [List.length_tail, List.length_append, List.length_singleton] <;>
      omega
  · apply le_sqB
    · simp [length_pk]; omega
    · simp [length_pk]; omega

/-! ### The number of blocks kept -/

/-- **Step of the tenth-root count.** One step on the record `(counter, j, count, 2^a)`. -/
def capStep (s : List Bool) : List Bool :=
  pk [(fld 0 s).tail, fld 1 s ++ [true],
    if (powU 10 (fld 1 s ++ [true])).length ≤ (fld 3 s).length then fld 2 s ++ [true]
    else fld 2 s, fld 3 s]

/-- **Count below a tenth root.** The number of $j < |P|$ with $(j + 1)^{10} \le |A|$, in unary:
$\min(|P|, \lfloor |A|^{1/10} \rfloor)$. -/
def capC (P A : List Bool) : List Bool :=
  fld 2 (runLoop capStep (fld 0) sqB (pk [P, [], [], A]))

private theorem capStep_iter (P A : List Bool) : ∀ i : ℕ,
    capStep^[i] (pk [P, [], [], A]) = pk [P.drop i, List.replicate i true,
      List.replicate (min i (Nat.nthRoot 10 A.length)) true, A] := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    have key : (powU 10 (List.replicate i true ++ [true])).length ≤ A.length ↔
        i < Nat.nthRoot 10 A.length := by
      rw [length_powU, List.length_append, List.length_replicate, List.length_singleton,
        ← Nat.le_nthRoot_iff (by norm_num)]
      omega
    simp only [capStep, fld_pk, List.getD_cons_zero, List.getD_cons_succ]
    by_cases h : i < Nat.nthRoot 10 A.length
    · simp only [key.mpr h, ↓reduceIte]
      rw [min_eq_left h.le, min_eq_left (by omega)]
      simp [List.tail_drop, List.replicate_succ']
    · have h' : ¬ (powU 10 (List.replicate i true ++ [true])).length ≤ A.length :=
        fun h' => h (key.mp h')
      simp only [h', ↓reduceIte]
      rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp [List.tail_drop, List.replicate_succ']

private theorem polyCapStep : IsPolyTime capStep :=
  polyPk4 ((polyFld 0).comp polyTail) (polyAppend (polyFld 1) (polyConst [true]))
    (polyIteP (polyLenLe (polyPowU 10 (polyAppend (polyFld 1) (polyConst [true]))) (polyFld 3))
      (polyAppend (polyFld 2) (polyConst [true])) (polyFld 2)) (polyFld 3)

/-- **The tenth-root count is polynomial-time.** If $f$ and $g$ are polynomial-time, so is
$s \mapsto$ `capC (f s) (g s)`. -/
theorem polyCapC {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun s => capC (f s) (g s) :=
  (polyPk4 hf (polyConst []) (polyConst []) hg).comp
    ((polyRunLoop polyCapStep (polyFld 0) polySqB).comp (polyFld 2))

/-- **Length of the tenth-root count.** `capC P A` has length
$\min(|P|, \lfloor |A|^{1/10} \rfloor)$. -/
theorem length_capC (P A : List Bool) :
    (capC P A).length = min P.length (Nat.nthRoot 10 A.length) := by
  unfold capC
  rw [runLoop_eq_of_growth (c := fun _ => 8) (fun _ => le_rfl)]
  · simp only [fld_pk, List.getD_cons_zero]
    rw [capStep_iter]
    simp
  · intro s
    refine (length_pk4_le s _ _ _ _).trans ?_
    split_ifs <;> simp only [List.length_tail, List.length_append, List.length_singleton] <;>
      omega
  · apply le_sqB
    · simp [length_pk]; omega
    · simp [length_pk]; omega

/-! ### The greedy search -/

/-- **Conjunction as a bit string.** The bit string `[true]` when both bits are true, empty
otherwise. -/
def andOp (a b : Bool) : List Bool := if a && b then [true] else []

/-- **Selection as a bit string.** The bit string `[b]` when `a` is true, empty otherwise. -/
def selOp (a b : Bool) : List Bool := if a then [b] else []

private theorem length_flatten_zipWith_andOp : ∀ u v : List Bool,
    (List.zipWith andOp u v).flatten.length = andCount u v
  | [], _ => by simp [andCount]
  | _ :: _, [] => by simp [andCount]
  | a :: u, b :: v => by
    have := length_flatten_zipWith_andOp u v
    cases a <;> cases b <;> simp_all [andOp, andCount]

/-- **Overlap test against one mask.** The test of one accepted mask `m` against the record
`(mask, a)`. -/
def okP (c m : List Bool) : Bool := decide ((zipL andOp (fld 0 c) m).length ≤ (fld 1 c).length)

/-- **Greedy test on a record.** The greedy test on the record `(counter, mask, accepted, ℓ, a)`. -/
def accept (s : List Bool) : Bool :=
  decide ((countTrue (fld 1 s)).length = (fld 3 s).length) &&
    allF okP (pk [fld 1 s, fld 4 s]) (fld 2 s)

/-- **Greedy search step.** One greedy step on the record `(counter, mask, accepted, ℓ, a)`. -/
def gStep (s : List Bool) : List Bool :=
  pk [(fld 0 s).tail, inc (fld 1 s), if accept s then fld 2 s ++ delimit (fld 1 s) else fld 2 s,
    fld 3 s, fld 4 s]

/-- **Greedy search on masks.** Starting from the mask $k_0$, scan $|W|$ masks in increasing
order and keep those with $|\ell|$ true bits that share at most $|a|$ true bits with every mask kept
so far; the result is the record of the kept masks. -/
def greedyL (W k₀ ℓ a : List Bool) : List Bool :=
  fld 2 (runLoop gStep (fld 0) sqB (pk [W, k₀, [], ℓ, a]))

private theorem accept_eq (d : ℕ) (W ℓ a : List Bool) (acc : List (List Bool))
    (hacc : ∀ m ∈ acc, ∃ k, m = natBits d k) (i : ℕ) :
    accept (pk [W, natBits d i, pk acc, ℓ, a]) = maskOk d ℓ.length a.length acc i := by
  simp only [accept, fld_pk, List.getD_cons_zero, List.getD_cons_succ, length_countTrue, maskOk]
  congr 1
  unfold allF
  rw [show pk acc = (acc.map delimit).flatten from rfl, undelimitBlocks_flatten_delimit]
  simp only
  apply all_congr_mem
  intro m hm
  obtain ⟨k, rfl⟩ := hacc m hm
  simp only [okP, fld_pk, List.getD_cons_zero, List.getD_cons_succ]
  rw [zipL_eq andOp (fun a b => by unfold andOp; split_ifs <;> simp)
    _ _ (by simp [length_natBits]), length_flatten_zipWith_andOp]

private theorem gStep_iter (d : ℕ) (W ℓ a : List Bool) : ∀ i : ℕ,
    gStep^[i] (pk [W, natBits d 0, [], ℓ, a]) = pk [W.drop i, natBits d i,
      pk ((List.range i).foldl (maskStep d ℓ.length a.length) []), ℓ, a] := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    have hacc := mem_foldl_maskStep d ℓ.length a.length (List.range i)
    have ha := accept_eq d (W.drop i) ℓ a _ hacc i
    simp only [gStep] at ha ⊢
    simp only [fld_pk, List.getD_cons_zero, List.getD_cons_succ] at ha ⊢
    rw [ha, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, inc_natBits,
      List.tail_drop]
    unfold maskStep
    split_ifs <;> simp [pk_append, pk_cons]

private theorem polyAccept : IsPolyTime accept := by
  have hP : IsPolyTime fun s => okP (firstFrame s) (afterFrame s) :=
    polyLenLe (polyZipL andOp (polyFirstFrame.comp (polyFld 0)) polyAfterFrame)
      (polyFirstFrame.comp (polyFld 1))
  have heq : IsPolyTime fun s =>
      decide ((countTrue (fld 1 s)).length = (fld 3 s).length) := by
    have := combine Bool.and (polyLenLe ((polyFld 1).comp polyCountTrue) (polyFld 3))
      (polyLenLe (polyFld 3) ((polyFld 1).comp polyCountTrue))
    convert this using 2 with s
    simp only [Function.comp_apply]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    omega
  exact combine Bool.and heq (polyAllF hP (polyPk2 (polyFld 1) (polyFld 4)) (polyFld 2))

private theorem polyGStep : IsPolyTime gStep :=
  polyPk5 ((polyFld 0).comp polyTail) ((polyFld 1).comp polyInc)
    (polyIte polyAccept (polyAppend (polyFld 2) ((polyFld 1).comp polyDelimit)) (polyFld 2))
    (polyFld 3) (polyFld 4)

/-- **The greedy search on masks is polynomial-time.** If $f_0, \dots, f_3$ are polynomial-time, so
is $s \mapsto$ `greedyL (f₀ s) (f₁ s) (f₂ s) (f₃ s)`. -/
theorem polyGreedyL {f₀ f₁ f₂ f₃ : List Bool → List Bool} (h₀ : IsPolyTime f₀)
    (h₁ : IsPolyTime f₁) (h₂ : IsPolyTime f₂) (h₃ : IsPolyTime f₃) :
    IsPolyTime fun s => greedyL (f₀ s) (f₁ s) (f₂ s) (f₃ s) :=
  (polyPk5 h₀ h₁ (polyConst []) h₂ h₃).comp
    ((polyRunLoop polyGStep (polyFld 0) polySqB).comp (polyFld 2))

/-- **The greedy search on masks.** Started from the $d$ low bits of $0$, `greedyL W _ ℓ a` is the
record of the masks accepted by `maskStep d |ℓ| |a|` over $k = 0, \dots, |W| - 1$. -/
theorem greedyL_eq (d : ℕ) (W ℓ a : List Bool) :
    greedyL W (natBits d 0) ℓ a =
      pk ((List.range W.length).foldl (maskStep d ℓ.length a.length) []) := by
  unfold greedyL
  rw [runLoop_eq_of_growth (c := fun s => 7 + 4 * (fld 1 s).length)]
  · simp only [fld_pk, List.getD_cons_zero]
    rw [gStep_iter]
    simp
  · intro s; simp [gStep, length_inc]
  · intro s
    refine (length_pk5_le s _ _ _ _ _).trans ?_
    split_ifs <;> simp only [List.length_tail, List.length_append, length_inc, length_delimit] <;>
      omega
  · apply le_sqB
    · simp [length_pk]; omega
    · simp [length_pk, length_natBits]; omega

/-! ### One row of the seed list -/

/-- **Row step.** One step on the record `(remaining masks, row, seed, table)`. -/
def rStep (s : List Bool) : List Bool :=
  pk [afterFrame (fld 0 s),
    if (fld 0 s).isEmpty then fld 1 s
    else fld 1 s ++ [true, lookupB (zipL selOp (firstFrame (fld 0 s)) (fld 2 s)) (fld 3 s), false],
    fld 2 s, fld 3 s]

/-- **One row.** For the record $C$ of masks, a seed $z$ and a table $t$, the canonical encoding of
the bits read off $t$ at the indices formed by the bits of $z$ selected by each mask. -/
def rowL (C z t : List Bool) : List Bool :=
  fld 1 (runLoop rStep (fld 0) (fun s => repU 8 s) (pk [C, [], z, t]))

private theorem rStep_iter (z t : List Bool) : ∀ (k : ℕ) (ms : List (List Bool)) (acc : List Bool),
    rStep^[k] (pk [pk ms, acc, z, t]) = pk [pk (ms.drop k),
      acc ++ (ms.take k).flatMap (fun m => [true, lookupB (zipL selOp m z) t, false]), z, t]
  | 0, ms, acc => by simp
  | k + 1, [], acc => by
    have e : rStep (pk [pk [], acc, z, t]) = pk [pk [], acc, z, t] := by simp [rStep]
    rw [Function.iterate_succ_apply, e, rStep_iter z t k [] acc]
    simp
  | k + 1, m :: ms, acc => by
    have hm : delimit m ≠ [] := by cases m <;> simp [delimit]
    have e : rStep (pk [pk (m :: ms), acc, z, t]) =
        pk [pk ms, acc ++ [true, lookupB (zipL selOp m z) t, false], z, t] := by
      simp only [rStep, fld_pk, List.getD_cons_zero, List.getD_cons_succ]
      simp [pk_cons, hm]
    rw [Function.iterate_succ_apply, e, rStep_iter z t k ms]
    simp [List.append_assoc]

private theorem polyRStep : IsPolyTime rStep :=
  polyPk4 ((polyFld 0).comp polyAfterFrame)
    (polyIte (polyEmpty (polyFld 0)) (polyFld 1)
      (polyAppend (polyFld 1) (polyAppend (polyConst [true]) (polyAppend
        (polyBit (polyLookupB (polyZipL selOp ((polyFld 0).comp polyFirstFrame) (polyFld 2))
          (polyFld 3))) (polyConst [false])))))
    (polyFld 2) (polyFld 3)

private theorem polyRowL {f g h : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g)
    (hh : IsPolyTime h) : IsPolyTime fun s => rowL (f s) (g s) (h s) :=
  (polyPk4 hf (polyConst []) hg hh).comp
    ((polyRunLoop polyRStep (polyFld 0) (polyRepU 8 polyId)).comp (polyFld 1))

private theorem length_rowL_le (C z t : List Bool) :
    (rowL C z t).length ≤ 8 * (2 * C.length + 2 * z.length + 2 * t.length + 4) := by
  unfold rowL
  have h₁ := length_fld_le 1 (runLoop rStep (fld 0) (fun s => repU 8 s) (pk [C, [], z, t]))
  have h₂ := length_runLoop_le rStep (fld 0) (fun s => repU 8 s) (pk [C, [], z, t])
  simp only [length_repU, length_pk] at h₂
  simp at h₂
  omega

/-- **One row.** If every mask of $ms$ is at most as long as $z$, `rowL (pk ms) z t` is the
canonical encoding of the list of entries of $t$ indexed by the bits of $z$ selected by each mask,
an index outside $t$ reading as false. -/
theorem rowL_eq (ms : List (List Bool)) (z t : List Bool) (hms : ∀ m ∈ ms, m.length ≤ z.length) :
    rowL (pk ms) z t = bitEncode (ms.map fun m => t.getD (bitsToNat (selectBits m z)) false) := by
  have hlen : ms.length ≤ (pk ms).length := by
    rw [length_pk]
    induction ms with
    | nil => simp
    | cons m ms ih => simp; omega
  unfold rowL
  rw [runLoop_eq_of_growth (c := fun _ => 10) (fun _ => le_rfl)]
  · simp only [fld_pk, List.getD_cons_zero]
    rw [rStep_iter, List.drop_of_length_le hlen, List.take_of_length_le hlen]
    simp only [fld_pk, List.getD_cons_zero, List.getD_cons_succ, List.nil_append]
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_list,
      Cslib.Complexity.DenseSAT.Converter.encSnd, List.flatMap_map]
    apply List.flatMap_congr
    intro m hm
    rw [zipL_eq selOp (fun a b => by unfold selOp; split_ifs <;> simp) _ _ (hms m hm),
      lookupB_eq]
    rfl
  · intro s
    have := length_afterFrame_le (fld 0 s)
    refine (length_pk4_le s _ _ _ _).trans ?_
    split_ifs <;> (try simp only [List.length_append, List.length_cons, List.length_nil]) <;>
      omega
  · have e : (pk [pk ms, [], z, t]).length = 2 * (pk ms).length + 2 * z.length +
        2 * t.length + 4 := by
      rw [length_pk]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_nil]
      omega
    simp only [length_repU, fld_pk, List.getD_cons_zero, e]
    omega

/-! ### The seed list -/

/-- **Seed list step.** One step on the record `(counter, seed, output, masks, table)`. -/
def oStep (s : List Bool) : List Bool :=
  pk [(fld 0 s).tail, inc (fld 1 s), fld 2 s ++ delimit (rowL (fld 3 s) (fld 1 s) (fld 4 s)),
    fld 3 s, fld 4 s]

/-- **All rows.** For seeds $z = 0, 1, \dots, |W| - 1$ written with the width of $z_0$, the
record of the rows of `rowL`. -/
def outL (W z₀ C t : List Bool) : List Bool :=
  fld 2 (runLoop oStep (fld 0) (sqBk 200) (pk [W, z₀, [], C, t]))

private theorem oStep_iter (d : ℕ) (W C t : List Bool) : ∀ i : ℕ,
    oStep^[i] (pk [W, natBits d 0, [], C, t]) = pk [W.drop i, natBits d i,
      pk ((List.range i).map fun z => rowL C (natBits d z) t), C, t] := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [oStep, fld_pk, List.getD_cons_zero, List.getD_cons_succ]
    simp [inc_natBits, List.tail_drop, List.range_succ, pk_append, pk_cons]

private theorem polyOStep : IsPolyTime oStep :=
  polyPk5 ((polyFld 0).comp polyTail) ((polyFld 1).comp polyInc)
    (polyAppend (polyFld 2) ((polyRowL (polyFld 3) (polyFld 1) (polyFld 4)).comp polyDelimit))
    (polyFld 3) (polyFld 4)

/-- **All rows are polynomial-time.** If $f_0, \dots, f_3$ are polynomial-time, so is $s \mapsto$
`outL (f₀ s) (f₁ s) (f₂ s) (f₃ s)`. -/
theorem polyOutL {f₀ f₁ f₂ f₃ : List Bool → List Bool} (h₀ : IsPolyTime f₀)
    (h₁ : IsPolyTime f₁) (h₂ : IsPolyTime f₂) (h₃ : IsPolyTime f₃) :
    IsPolyTime fun s => outL (f₀ s) (f₁ s) (f₂ s) (f₃ s) :=
  (polyPk5 h₀ h₁ (polyConst []) h₂ h₃).comp
    ((polyRunLoop polyOStep (polyFld 0) (polySqBk 200)).comp (polyFld 2))

/-- **All rows.** Started from the $d$ low bits of $0$, `outL W _ C t` is the record of the rows
`rowL C (natBits d z) t` for $z = 0, \dots, |W| - 1$. -/
theorem outL_eq (d : ℕ) (W C t : List Bool) :
    outL W (natBits d 0) C t =
      pk ((List.range W.length).map fun z => rowL C (natBits d z) t) := by
  unfold outL
  rw [runLoop_eq_of_growth (c := fun s => 7 + 32 * (2 * (fld 3 s).length +
      2 * (fld 1 s).length + 2 * (fld 4 s).length + 4))]
  · simp only [fld_pk, List.getD_cons_zero]
    rw [oStep_iter]
    simp
  · intro s; simp [oStep, length_inc]
  · intro s
    have := length_rowL_le (fld 3 s) (fld 1 s) (fld 4 s)
    refine (length_pk5_le s _ _ _ _ _).trans ?_
    simp only [List.length_tail, List.length_append, length_inc, length_delimit]
    omega
  · apply le_sqBk
    · simp [length_pk]; omega
    · simp [length_pk, length_natBits]
      omega

end Cslib.Complexity.NisanWigderson.SeedList
