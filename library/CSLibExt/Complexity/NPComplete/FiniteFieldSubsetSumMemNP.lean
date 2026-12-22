/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FiniteFieldSubsetSumDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# FINITE-FIELD SUBSET SUM belongs to NP

For an instance `(rows, y, K)` with rows `r₁, …, rₙ` and a target `y` of `m` bits, a certificate
is a list of entries `(sᵢ, rᵢ', bᵢ)`, each a running sum, a row and a mask bit, and a slack `t`.
The check `check` asks that the instance is well formed (every row has `m` bits, `K > 0`, `m > 0`,
and the rows and the target are pairwise distinct), that the rows of the entries are
`r₁, …, rₙ` in order, that `t` plus the number of mask bits that hold is `K`, and that the entries
link (`chainOk`): with `s₀ = y`, each `sᵢ` is `sᵢ₋₁` when `bᵢ` is false and the bitwise exclusive
or of `sᵢ₋₁` and `rᵢ'` when `bᵢ` holds, and the bitwise exclusive or of `sₙ` and `y` is `y`. The
bitwise exclusive or of two bit lists is as long as the shorter one, so the last condition holds
exactly when `sₙ` has at least `m` bits and its first `m` bits are false.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  solution, and a well-formed instance with a solution `x` passes the certificate of `x`
  (`certificateOf`: the rows with the mask bits `xᵢ ≠ 0` and the running sums they give, and the
  slack `K` minus the number of nonzero entries of `x`). On any bit string of length `L` that
  decodes as the instance, that certificate has an encoding of at most `10 L + 2` bits
  (`length_certificateOf_le`).
* `checkRaw`: the check on raw bit strings, built from the loops over frames `allF` and `all2` of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`, the frame-multiplicity check `countCheck` of
  `Cslib.Complexity.PolynomialEncoding.FrameCount` (for the distinctness of the rows and the target,
  and for the equality of two bit strings), the scans `marks`, `blocks` and `unframeBits` of
  `Cslib.Complexity.PolynomialEncoding.StreamScan`, the bitwise exclusive or of
  `Cslib.Complexity.PolynomialEncoding.ZipXor`, and the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck`, which compares the slack plus the number of mask bits
  that hold with `K`. Bit lists decode only from their encodings (`Canonical`), so raw rows, sums
  and copies are compared bit for bit; `checkRaw_eq` says that `checkRaw` is `check` on decoded
  inputs.
* `finiteFieldSubsetSum_mem_NP`: FINITE-FIELD SUBSET SUM belongs to NP, with the verifier
  `verify`, which asks that both inputs decode and that `checkRaw` passes.

## Implementation notes

The layout (a check on decoded inputs with `check_sound` and `check_complete`, its raw form with
`checkRaw_eq`, the verifier `verify` with `polyVerify`, and the proof of the main theorem) follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`, whose private `verify` and
`polyVerify` are adapted here. The tests of the equality of two bit strings `a`, `b` as
`countCheck true (delimit a ++ delimit b) [true, true]` and of distinctness with `countCheck false`,
and the comparison of a count with a binary number through `ssCheck` and a slack, follow the
verifier of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FiniteFieldSubsetSum

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory Matrix
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameCount
open DecodingOfLinearCodes (DecodingOfLinearCodesInstance DecodingOfLinearCodesFeasible coeffMatrix
  target)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Running sums over `GF(2)` -/

/-- A bit read in `ZMod 2`: `1` for `true` and `0` for `false`. -/
private def zb (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem zb_xor (a b : Bool) : zb (a ^^ b) = zb a + zb b := by
  cases a <;> cases b <;> decide

private theorem zb_eq_zero {b : Bool} : zb b = 0 ↔ b = false := by
  cases b <;> decide

/-- The running sum `s` after a pair `(r, b)` of a row and its mask bit: the bitwise exclusive or of
`s` and `r` when `b` holds, and `s` otherwise. -/
private def addRow (s : List Bool) (p : List Bool × Bool) : List Bool :=
  if p.2 then List.zipWith xor s p.1 else s

private theorem addRow_true (s r : List Bool) : addRow s (r, true) = List.zipWith xor s r := rfl

/-- The running sum after the pairs of `l`, in order, from `s`. -/
private def sumRows (s : List Bool) (l : List (List Bool × Bool)) : List Bool :=
  l.foldl addRow s

private theorem getD_zipWith_xor {s r : List Bool} {c : ℕ} (hs : c < s.length)
    (hr : c < r.length) :
    (List.zipWith xor s r).getD c false = (s.getD c false ^^ r.getD c false) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ hr]

/-- Over `GF(2)`, coordinate by coordinate, the running sum is the start plus the rows whose mask
bit holds, when the start and the rows have at least `m` entries. -/
private theorem sumRows_spec (m : ℕ) :
    ∀ (l : List (List Bool × Bool)) (s : List Bool), m ≤ s.length →
      (∀ p ∈ l, m ≤ p.1.length) → m ≤ (sumRows s l).length ∧ ∀ c < m,
        zb ((sumRows s l).getD c false) =
          zb (s.getD c false) + (l.map fun p => zb p.2 * zb (p.1.getD c false)).sum
  | [], s, hs, _ => ⟨hs, fun c _ => by simp [sumRows]⟩
  | p :: l, s, hs, hl => by
    have hp : m ≤ p.1.length := hl p List.mem_cons_self
    have hs' : m ≤ (addRow s p).length := by
      unfold addRow
      split
      · rw [List.length_zipWith]; omega
      · exact hs
    obtain ⟨h₁, h₂⟩ := sumRows_spec m l _ hs' fun q hq => hl q (List.mem_cons_of_mem _ hq)
    refine ⟨h₁, fun c hc => ?_⟩
    have hrow : zb ((addRow s p).getD c false) =
        zb (s.getD c false) + zb p.2 * zb (p.1.getD c false) := by
      unfold addRow
      cases p.2
      · simp [zb]
      · change zb ((List.zipWith xor s p.1).getD c false) = _
        rw [getD_zipWith_xor (by omega) (by omega), zb_xor]
        simp [zb]
    change zb ((sumRows (addRow s p) l).getD c false) = _
    rw [h₂ c hc, hrow, List.map_cons, List.sum_cons, add_assoc]

/-! ### The check on decoded instances -/

/-- An entry of the certificate: a running sum, and a row with its mask bit. -/
private abbrev Entry := List Bool × List Bool × Bool

/-- The certificate: a list of entries and a slack. A passing certificate has one entry per row,
and its slack is `K` minus the number of mask bits that hold. -/
private abbrev Certificate := List Entry × ℕ

/-- Two consecutive entries: the running sum of `e'` is that of `e` after the row of `e'`. -/
private def link (e e' : Entry) : Bool := decide (e'.1 = addRow e.1 e'.2)

/-- The entries link, from `(y, y, false)` before the first to `(y, y, true)` after the last. -/
private def chainOk (y : List Bool) (es : List Entry) : Bool :=
  (((y, y, false) :: es).zip (es ++ [(y, y, true)])).all fun p => link p.1 p.2

/-- The check of a certificate `(es, t)` against a decoded instance `(rows, y, K)`. -/
private def check (i : DecodingOfLinearCodesInstance) (T : Certificate) : Bool :=
  (i.1.all fun r => decide (r.length = i.2.1.length)) && decide (0 < i.2.2) &&
    decide (0 < i.2.1.length) && decide (i.1 ++ [i.2.1]).Nodup &&
    decide (T.1.map (·.2.1) = i.1) && decide (T.2 + (T.1.map (·.2.2)).count true = i.2.2) &&
    chainOk i.2.1 T.1

/-- Links from `e` through `es` to `E` make the running sum of `E` the running sum from that of `e`
after the rows of `es` and of `E`. -/
private theorem sum_of_chain (E : Entry) :
    ∀ (e : Entry) (es : List Entry),
      (((e :: es).zip (es ++ [E])).all fun p => link p.1 p.2) = true →
        E.1 = sumRows e.1 ((es ++ [E]).map Prod.snd)
  | e, [], h => by simpa [link, sumRows] using h
  | e, f :: es, h => by
    simp only [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h
    have hf : f.1 = addRow e.1 f.2 := by simpa [link] using h.1
    rw [sum_of_chain E f es h.2, List.cons_append, List.map_cons, hf]
    rfl

/-- The entries for the pairs of `l`, with their running sums from `s`. -/
private def chainOf : List Bool → List (List Bool × Bool) → List Entry
  | _, [] => []
  | s, p :: l => (addRow s p, p) :: chainOf (addRow s p) l

private theorem chainOf_map :
    ∀ (s : List Bool) (l : List (List Bool × Bool)), (chainOf s l).map Prod.snd = l
  | _, [] => rfl
  | s, p :: l => congrArg (p :: ·) (chainOf_map (addRow s p) l)

/-- The entries for `l` link from any `e` whose running sum is the start, and on to `E` exactly
when the running sum after `l` links to `E`. -/
private theorem all_link_chainOf (E : Entry) :
    ∀ (e : Entry) (l : List (List Bool × Bool)),
      (((e :: chainOf e.1 l).zip (chainOf e.1 l ++ [E])).all fun p => link p.1 p.2) =
        decide (E.1 = addRow (sumRows e.1 l) E.2)
  | e, [] => by
    simp only [chainOf, List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.all_cons,
      List.all_nil, Bool.and_true]
    rfl
  | e, p :: l => by
    have ih := all_link_chainOf E (addRow e.1 p, p) l
    have hl : link e (addRow e.1 p, p) = true := by simp [link]
    simp only [chainOf, List.cons_append, List.zip_cons_cons, List.all_cons, hl, Bool.true_and]
    exact ih

/-- The combination of the rows of the matrix with coefficients `b`, at the coordinate `c`, as a
sum over the rows paired with their coefficients. -/
private theorem vecMul_coeffMatrix (rows : List (List Bool)) (y : List Bool) (K : ℕ)
    (b : Fin rows.length → Bool) (c : Fin y.length) :
    ((fun k => zb (b k)) ᵥ* coeffMatrix (rows, y, K)) c =
      ((List.ofFn fun k => (rows.get k, b k)).map fun p => zb p.2 * zb (p.1.getD c false)).sum := by
  rw [List.map_ofFn, List.sum_ofFn]
  simp only [Matrix.vecMul, dotProduct, Function.comp_apply, coeffMatrix]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [List.getD_eq_getElem _ _ k.2]
  rfl

private theorem hammingNorm_zb {n : ℕ} (b : Fin n → Bool) :
    hammingNorm (fun k => zb (b k)) = (List.ofFn b).count true := by
  rw [List.count_ofFn]
  unfold hammingNorm
  congr 1
  ext k
  simp [zb_eq_zero]

/-- **Soundness.** A passing certificate gives a well-formed instance with a solution. -/
private theorem check_sound {i : DecodingOfLinearCodesInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ DecodingOfLinearCodesFeasible i := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨es, t⟩ := T
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hlen, hK⟩, hy⟩, hnd⟩, hcopy⟩, hcount⟩, hchain⟩ := h
  refine ⟨⟨⟨hlen, hK⟩, hy, hnd⟩, ?_⟩
  have hend := sum_of_chain (y, y, true) (y, y, false) es hchain
  simp only [List.map_append, List.map_cons, List.map_nil, sumRows, List.foldl_append,
    List.foldl_cons, List.foldl_nil] at hend
  change y = addRow (sumRows y (es.map Prod.snd)) (y, true) at hend
  have hl : ∀ p ∈ es.map Prod.snd, y.length ≤ p.1.length := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact (hlen _ (hcopy ▸ List.mem_map_of_mem he)).ge
  obtain ⟨hF₁, hF₂⟩ := sumRows_spec y.length (es.map Prod.snd) y le_rfl hl
  have key : ∀ c < y.length, ((es.map Prod.snd).map fun p => zb p.2 * zb (p.1.getD c false)).sum =
      zb (y.getD c false) := by
    intro c hc
    have h₁ := hF₂ c hc
    have h₂ := congrArg (fun l : List Bool => l.getD c false) hend
    simp only [addRow_true] at h₂
    rw [getD_zipWith_xor (by omega) hc] at h₂
    have h₃ := congrArg zb h₂
    rw [zb_xor] at h₃
    generalize zb ((sumRows y (es.map Prod.snd)).getD c false) = a at h₁ h₃
    generalize zb (y.getD c false) = d at h₁ h₃ ⊢
    generalize ((es.map Prod.snd).map fun p => zb p.2 * zb (p.1.getD c false)).sum = u at h₁ ⊢
    revert a d u
    decide
  subst hcopy
  let b : Fin (es.map (·.2.1)).length → Bool := fun k => (es.map (·.2.2)).getD k false
  have hb : List.ofFn (fun k => ((es.map (·.2.1)).get k, b k)) = es.map Prod.snd := by
    apply List.ext_getElem (by simp)
    intro k h₁ h₂
    simp [b]
  refine ⟨fun k => zb (b k), ?_, funext fun c => ?_⟩
  · rw [hammingNorm_zb]
    have hm : List.ofFn b = es.map (·.2.2) := by
      apply List.ext_getElem (by simp)
      intro k h₁ h₂
      simp [b]
    rw [hm]
    change _ ≤ K
    omega
  · rw [vecMul_coeffMatrix, hb]
    exact key c c.2

/-- The rows, each paired with the bit `xₖ ≠ 0` of a vector `x` over `ZMod 2`. -/
private def pairsOf (rows : List (List Bool)) (x : Fin rows.length → ZMod 2) :
    List (List Bool × Bool) :=
  List.ofFn fun k => (rows.get k, decide (x k ≠ 0))

/-- The certificate of a solution `x`. -/
private def certificateOf (i : DecodingOfLinearCodesInstance) (x : Fin i.1.length → ZMod 2) :
    Certificate :=
  (chainOf i.2.1 (pairsOf i.1 x), i.2.2 - hammingNorm x)

/-- **Completeness.** A well-formed instance passes the certificate of any of its solutions. -/
private theorem check_complete {i : DecodingOfLinearCodesInstance} (hw : WellFormed i)
    {x : Fin i.1.length → ZMod 2} (hx : hammingNorm x ≤ i.2.2)
    (hv : x ᵥ* coeffMatrix i = target i) : check i (certificateOf i x) = true := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨⟨hlen, hK⟩, hy, hnd⟩ := hw
  dsimp only at hlen hK hy hnd hx x hv ⊢
  have hb : (fun k => zb (decide (x k ≠ 0))) = x := by
    funext k
    generalize x k = a
    revert a
    decide
  have hmap := chainOf_map y (pairsOf rows x)
  have hrows : (chainOf y (pairsOf rows x)).map (·.2.1) = rows := by
    have := congrArg (List.map Prod.fst) hmap
    simp only [List.map_map] at this
    rw [show ((·.2.1) : Entry → List Bool) = Prod.fst ∘ Prod.snd from rfl, this, pairsOf,
      List.map_ofFn]
    exact List.ofFn_get rows
  have hmask : (chainOf y (pairsOf rows x)).map (·.2.2) = List.ofFn fun k => decide (x k ≠ 0) := by
    have := congrArg (List.map Prod.snd) hmap
    simp only [List.map_map] at this
    rw [show ((·.2.2) : Entry → Bool) = Prod.snd ∘ Prod.snd from rfl, this, pairsOf,
      List.map_ofFn]
    rfl
  have hcount : (List.ofFn fun k => decide (x k ≠ 0)).count true = hammingNorm x := by
    rw [← hammingNorm_zb, hb]
  have hl : ∀ p ∈ pairsOf rows x, y.length ≤ p.1.length := by
    intro p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact (hlen _ (List.get_mem rows k)).ge
  obtain ⟨hF₁, hF₂⟩ := sumRows_spec y.length (pairsOf rows x) y le_rfl hl
  have hzero : ∀ c : Fin y.length, (sumRows y (pairsOf rows x)).getD c false = false := by
    intro c
    have hc := hF₂ c c.2
    have hs := congrFun hv c
    rw [← hb, vecMul_coeffMatrix] at hs
    change (List.map _ (pairsOf rows x)).sum = zb (y.getD c false) at hs
    rw [hs] at hc
    rw [← zb_eq_zero, hc]
    generalize zb (y.getD c false) = d
    revert d
    decide
  have hend : y = addRow (sumRows y (pairsOf rows x)) (y, true) := by
    rw [addRow_true]
    apply List.ext_getElem (by rw [List.length_zipWith]; omega)
    intro c h₁ h₂
    rw [List.getElem_zipWith]
    have := hzero ⟨c, h₁⟩
    rw [List.getD_eq_getElem _ _ (by omega)] at this
    simp [this]
  have h₁ : (rows.all fun r => decide (r.length = y.length)) = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (hlen r hr)
  have h₆ : K - hammingNorm x + ((chainOf y (pairsOf rows x)).map (·.2.2)).count true = K := by
    rw [hmask, hcount]
    omega
  have h₇ : chainOk y (chainOf y (pairsOf rows x)) = true := by
    rw [chainOk, all_link_chainOf (y, y, true) (y, y, false) (pairsOf rows x)]
    simpa using hend
  unfold check certificateOf
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨h₁, decide_eq_true hK⟩, decide_eq_true hy⟩, decide_eq_true hnd⟩,
    decide_eq_true hrows⟩, decide_eq_true h₆⟩, h₇⟩

/-! ### Bit lists decode only from their encodings -/

/-- Every bit string that decodes as some `a` is the encoding of `a`. -/
private def Canonical (α : Type) [BitstringEncoding α] : Prop :=
  ∀ (p : List Bool) (a : α), bitDecode p = some a → p = bitEncode a

private theorem canonical_bool : Canonical Bool := fun _ _ h => bool_eq_of_decode h

private theorem canonical_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (hα : Canonical α) (hβ : Canonical β) : Canonical (α × β) := by
  rintro p ⟨a, b⟩ h
  obtain ⟨q, r, rfl, hq, hr⟩ := decoded_pair_parts h
  rw [hα q a hq, hβ r b hr]
  rfl

private theorem canonical_list {α : Type} [BitstringEncoding α] (hα : Canonical α) :
    Canonical (List α) := by
  intro p l h
  change (undelimitBlocks p).bind (List.mapM bitDecode) = some l at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have hbs : bs = l.map bitEncode := by
    have hf := List.mapM_eq_some_iff_forall₂.mp hm
    clear hb hm h
    induction hf with
    | nil => rfl
    | cons hab _ ih => rw [List.map_cons, ← ih, hα _ _ hab]
  rw [blocks_decode_sound hb, hbs]
  rfl

private theorem canonical_entry : Canonical Entry :=
  canonical_prod (canonical_list canonical_bool)
    (canonical_prod (canonical_list canonical_bool) canonical_bool)

/-! ### The check on raw bit strings -/

/-- Equality of two bit strings, as two frames that each occur twice. -/
private def eqRaw (a b : List Bool) : Bool := countCheck true (delimit a ++ delimit b) [true, true]

private theorem eqRaw_eq (a b : List Bool) : eqRaw a b = decide (a = b) := by
  have h : delimit a ++ delimit b = ([a, b].map delimit).flatten := by simp
  rw [eqRaw, h]
  simp only [countCheck, undelimitBlocks_flatten_delimit]
  by_cases hab : a = b
  · subst hab
    simp
  · have hba : b ≠ a := Ne.symm hab
    simp [hab, hba, List.count_cons]

/-- The frames of `L` are pairwise distinct exactly when each occurs fewer than twice. -/
private theorem countCheck_nodup (L : List (List Bool)) :
    countCheck false (L.map delimit).flatten [true, true] = decide L.Nodup := by
  simp only [countCheck, undelimitBlocks_flatten_delimit]
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, beq_iff_eq, decide_eq_false_iff_not, decide_eq_true_eq,
    List.length_cons, List.length_nil, not_le, List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ L
    · have := h a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h s _
    have := h s
    omega

/-- A raw row `r` with as many frames as the raw target `Y`. -/
private def sameLengthRaw (Y r : List Bool) : Bool := all2 (fun _ _ _ => true) [] r Y

/-- A raw row `r` equal to the row of a raw entry `f = delimit s ++ delimit r' ++ [b]`. -/
private def copyOkRaw (_ r f : List Bool) : Bool := eqRaw r (firstFrame (afterFrame f))

/-- Raw entries `f` and `g` that link. -/
private def linkRaw (_ f g : List Bool) : Bool :=
  eqRaw (unframeBits (firstFrame g))
    (if (afterFrame (afterFrame g)).headD false then
      List.zipWith xor (unframeBits (firstFrame f)) (unframeBits (firstFrame (afterFrame g)))
    else unframeBits (firstFrame f))

/-- The raw entry `(Y, Y, b)`. -/
private def endRaw (b : Bool) (Y : List Bool) : List Bool := delimit Y ++ (delimit Y ++ [b])

/-- The SUBSET-SUM test that the slack `S` plus the number of mask bits of the raw entries `E` that
hold is `K`: the numbers `S, 1, …, 1`, one `1` per entry, with target `K`, chosen by `true`
followed by the mask bits. -/
private def countRaw (K S E : List Bool) : Bool :=
  Karp.SSVerify.ssCheck
    (delimit (FramedCNF.normalizeNat K) ++ (delimit (FramedCNF.normalizeNat S) ++
      marks (delimit [true]) E))
    (true :: blocks [] (fun _ => []) (fun o => [o.getD false]) E)

/-- The check on a raw instance `delimit R ++ delimit Y ++ K` and a raw certificate
`delimit E ++ S`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF sameLengthRaw (firstFrame (afterFrame x)) (firstFrame x) &&
    !(afterFrame (afterFrame x)).isEmpty && !(firstFrame (afterFrame x)).isEmpty &&
    countCheck false (firstFrame x ++ delimit (firstFrame (afterFrame x))) [true, true] &&
    all2 copyOkRaw [] (firstFrame x) (firstFrame w) &&
    countRaw (afterFrame (afterFrame x)) (afterFrame w) (firstFrame w) &&
    all2 linkRaw [] (delimit (endRaw false (firstFrame (afterFrame x))) ++ firstFrame w)
      (firstFrame w ++ delimit (endRaw true (firstFrame (afterFrame x))))

/-! ### The raw check reads the decoded instance -/

private theorem bitEncode_entry (e : Entry) :
    bitEncode e = delimit (bitEncode e.1) ++ (delimit (bitEncode e.2.1) ++ [e.2.2]) := rfl

private theorem linkRaw_encode (e e' : Entry) :
    linkRaw [] (bitEncode e) (bitEncode e') = link e e' := by
  rw [bitEncode_entry e, bitEncode_entry e']
  simp only [linkRaw, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    List.headD_cons, eqRaw_eq, link, addRow]
  exact decide_eq_decide.mpr Iff.rfl

private theorem copyOkRaw_encode (r : List Bool) (e : Entry) :
    copyOkRaw [] (bitEncode r) (bitEncode e) = decide (r = e.2.1) := by
  have hinj : Function.Injective (bitEncode (α := List Bool)) :=
    Computability.Encoding.encode_injective _
  rw [bitEncode_entry e]
  simp only [copyOkRaw, firstFrame_delimit, afterFrame_delimit, eqRaw_eq, hinj.eq_iff]

/-- The rows of the entries are `rows`, in order, read on the pairs of `rows` and entries. -/
private theorem all_zip_copy (rows : List (List Bool)) (es : List Entry) :
    (decide (rows.length = es.length) && (rows.zip es).all fun p => decide (p.1 = p.2.2.1)) =
      decide (es.map (·.2.1) = rows) := by
  have h : es.map (·.2.1) = rows ↔ List.Forall₂ (fun r (e : Entry) => r = e.2.1) rows es := by
    rw [← List.forall₂_map_right_iff, List.forall₂_eq_eq_eq, eq_comm]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, h, List.forall₂_iff_zip]
  simp

private theorem sum_pick_ones : ∀ (n : ℕ) (w : List Bool), w.length = n →
    (Karp.SSVerify.pick (List.replicate n 1) w).sum = w.count true
  | 0, [], _ => rfl
  | n + 1, b :: w, h => by
    have ih := sum_pick_ones n w (by simpa using h)
    rw [List.replicate_succ, Karp.SSVerify.sum_pick_cons, List.headD_cons, List.tail_cons, ih]
    cases b <;> simp
    omega

private theorem marks_entries (es : List Entry) :
    marks (delimit [true]) (bitEncode es) =
      (List.replicate es.length (delimit [true])).flatten := by
  have h := marks_frames (es.map bitEncode) (delimit [true])
  rw [List.length_map] at h
  exact h

private theorem masks_entries (es : List Entry) :
    blocks [] (fun _ => []) (fun o => [o.getD false]) (bitEncode es) = es.map (·.2.2) := by
  have hnil (q : List Bool) : q.flatMap (fun _ => ([] : List Bool)) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  induction es with
  | nil => exact blocks_nil _ _ _
  | cons e es ih =>
    change blocks _ _ _ (delimit (bitEncode e) ++ bitEncode es) = _
    rw [blocks_frame, ih, bitEncode_entry e]
    simp [hnil]

private theorem countRaw_eq {Kp Sp : List Bool} {K t : ℕ} (hK : decodeNat Kp = K)
    (hS : decodeNat Sp = t) (es : List Entry) :
    countRaw Kp Sp (bitEncode es) = decide (t + (es.map (·.2.2)).count true = K) := by
  have hss : delimit (FramedCNF.normalizeNat Kp) ++ (delimit (FramedCNF.normalizeNat Sp) ++
      marks (delimit [true]) (bitEncode es)) =
        Karp.encodeSS (t :: List.replicate (es.map (·.2.2)).length 1) K := by
    rw [FramedCNF.normalizeNat_eq_encode_decode, FramedCNF.normalizeNat_eq_encode_decode, hK, hS,
      marks_entries, Karp.encodeSS, List.length_map]
    simp only [List.flatMap_cons, List.append_cancel_left_eq]
    induction es.length with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]; rfl
  rw [countRaw, hss, masks_entries, Bool.eq_iff_iff, Karp.SSVerify.ssCheck_encode,
    decide_eq_true_eq, Karp.SSVerify.sum_pick_cons, List.headD_cons, List.tail_cons,
    sum_pick_ones _ _ rfl]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DecodingOfLinearCodesInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨es, t⟩ := T
  obtain ⟨Rp, x₁, rfl, hR, hx₁⟩ := decoded_pair_parts hx
  obtain ⟨Yp, Kp, rfl, hY, hK⟩ := decoded_pair_parts hx₁
  obtain ⟨Ep, Sp, rfl, hE, hS⟩ := decoded_pair_parts hw
  have cB : Canonical (List Bool) := canonical_list canonical_bool
  obtain rfl := canonical_list cB _ _ hR
  obtain rfl := cB _ _ hY
  obtain rfl := canonical_list canonical_entry _ _ hE
  have eK : decodeNat Kp = K := Option.some.inj hK
  have eS : decodeNat Sp = t := Option.some.inj hS
  have e₁ : allF sameLengthRaw (bitEncode y) (bitEncode rows) =
      rows.all fun r => decide (r.length = y.length) := by
    refine allF_decode (bitDecode_bitEncode rows) fun b a hb => ?_
    rw [sameLengthRaw, all2_decode hb (bitDecode_bitEncode y) (Q := fun _ _ => true)
      fun _ _ _ _ _ _ => rfl]
    simp
  have e₂ : (!Kp.isEmpty) = decide (0 < K) := by
    rw [← eK, Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq, decide_eq_true_eq,
      Nat.pos_iff_ne_zero, decodeNat_eq_zero_iff]
  have e₃ : (!(bitEncode y).isEmpty) = decide (0 < y.length) := by
    cases y with
    | nil => rfl
    | cons b y =>
      have h : bitEncode (b :: y) = true :: b :: false :: bitEncode y := rfl
      rw [h]
      simp
  have e₄ : countCheck false (bitEncode rows ++ delimit (bitEncode y)) [true, true] =
      decide (rows ++ [y]).Nodup := by
    have h : bitEncode rows ++ delimit (bitEncode y) =
        (((rows ++ [y]).map bitEncode).map delimit).flatten := by
      simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil]
      rfl
    rw [h, countCheck_nodup]
    exact decide_eq_decide.mpr (List.nodup_map_iff (Computability.Encoding.encode_injective _))
  have e₅ : all2 copyOkRaw [] (bitEncode rows) (bitEncode es) = decide (es.map (·.2.1) = rows) := by
    rw [all2_decode (bitDecode_bitEncode rows) (bitDecode_bitEncode es)
      (Q := fun r e => decide (r = e.2.1)) fun p f r e hp hf => ?_]
    · exact all_zip_copy rows es
    · obtain rfl := cB _ _ hp
      obtain rfl := canonical_entry _ _ hf
      exact copyOkRaw_encode r e
  have e₇ : all2 linkRaw [] (delimit (endRaw false (bitEncode y)) ++ bitEncode es)
      (bitEncode es ++ delimit (endRaw true (bitEncode y))) = chainOk y es := by
    have h₁ : delimit (endRaw false (bitEncode y)) ++ bitEncode es =
        bitEncode (((y, y, false) : Entry) :: es) := rfl
    have h₂ : bitEncode es ++ delimit (endRaw true (bitEncode y)) =
        bitEncode (es ++ [((y, y, true) : Entry)]) := by
      change _ = (((es ++ [((y, y, true) : Entry)]).map bitEncode).map delimit).flatten
      simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil]
      rfl
    rw [h₁, h₂, all2_decode (bitDecode_bitEncode _) (bitDecode_bitEncode _) (Q := link)
      fun f g e e' hf hg => ?_]
    · simp [chainOk]
    · obtain rfl := canonical_entry _ _ hf
      obtain rfl := canonical_entry _ _ hg
      exact linkRaw_encode e e'
  simp only [checkRaw, firstFrame_delimit, afterFrame_delimit]
  rw [e₁, e₂, e₃, e₄, e₅, countRaw_eq eK eS es, e₇]
  rfl

/-! ### The verifier is polynomial-time -/

private theorem polyEqRaw {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun z => eqRaw (f z) (g z) :=
  (polyPair (polyAppend (hf.comp polyDelimit) (hg.comp polyDelimit))
    (isPolyTime_const [true, true])).comp (isPolyTime_countCheck true)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun z => checkRaw (X z) (W z) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hnil := isPolyTime_const (α := List Bool) ([] : List Bool)
  have hR := hX.comp hF
  have hY := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hE := hW.comp hF
  have hS := hW.comp hA
  have hSame : IsPolyTime fun s => sameLengthRaw (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun _ _ _ => true) (isPolyTime_const true) hnil hA hF
  have hCopy : IsPolyTime fun s => copyOkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyEqRaw (hA.comp hF) (((hA.comp hA).comp hA).comp hF)
  have hLink : IsPolyTime fun s => linkRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) := by
    have hf := hA.comp hF
    have hg := hA.comp hA
    exact polyEqRaw ((hg.comp hF).comp hu)
      (polyIte (polyHead ((hg.comp hA).comp hA))
        ((polyPair ((hf.comp hF).comp hu) (((hg.comp hA).comp hF).comp hu)).comp
          ZipXor.isPolyTime_zipWith_xor)
        ((hf.comp hF).comp hu))
  have hEnd (b : Bool) : IsPolyTime fun z => endRaw b (firstFrame (afterFrame (X z))) :=
    polyPack hY (polyPack hY (isPolyTime_const [b]))
  have hn := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hCount : IsPolyTime fun z =>
      countRaw (afterFrame (afterFrame (X z))) (afterFrame (W z)) (firstFrame (W z)) :=
    (polyPair (polyPack (hK.comp hn) (polyPack (hS.comp hn)
      (hE.comp (polyBlocks [] (fun _ => []) (fun _ => delimit [true])))))
      (polyAppend (isPolyTime_const [true])
        (hE.comp (polyBlocks [] (fun _ => []) (fun o => [o.getD false]))))).comp
      Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF hSame hY hR) (polyNotB (hK.comp polyIsEmpty)))
    (polyNotB (hY.comp polyIsEmpty)))
    ((polyPair (polyAppend hR (hY.comp polyDelimit)) (isPolyTime_const [true, true])).comp
      (isPolyTime_countCheck false)))
    (polyAll2 hCopy hnil hR hE)) hCount)
    (polyAll2 hLink hnil (polyPack (hEnd false) hE) (polyAppend hE ((hEnd true).comp polyDelimit)))

/-! ### Copied helpers (to be replaced by the shared module) -/

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DecodingOfLinearCodesInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hB := polyDecodable_list polyDecodable_bool
  have hinst : PolyDecodable DecodingOfLinearCodesInstance :=
    polyDecodable_prod (polyDecodable_list hB) (polyDecodable_prod hB polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_prod hB
      (polyDecodable_prod hB polyDecodable_bool))) polyDecodable_nat
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verify]

/-! ### The certificate is short -/

/-- Entries with rows of `m` bits and running sums of at most `m` bits are at most nine times as
long, encoded, as the rows. -/
private theorem length_bitEncode_chainOf (m : ℕ) :
    ∀ (s : List Bool) (l : List (List Bool × Bool)), s.length ≤ m → (∀ p ∈ l, p.1.length = m) →
      (bitEncode (chainOf s l)).length ≤ 9 * (bitEncode (l.map Prod.fst)).length
  | _, [], _, _ => Nat.zero_le _
  | s, p :: l, hs, hl => by
    have hp := hl p List.mem_cons_self
    have hq : (addRow s p).length ≤ m := by
      unfold addRow
      split
      · rw [List.length_zipWith]
        omega
      · exact hs
    have ih := length_bitEncode_chainOf m (addRow s p) l hq fun q hq' =>
      hl q (List.mem_cons_of_mem _ hq')
    have e₁ : bitEncode (chainOf s (p :: l)) =
        delimit (bitEncode ((addRow s p, p) : Entry)) ++ bitEncode (chainOf (addRow s p) l) := rfl
    have e₂ : bitEncode ((p :: l).map Prod.fst) =
        delimit (bitEncode p.1) ++ bitEncode (l.map Prod.fst) := rfl
    rw [e₁, e₂, bitEncode_entry]
    simp only [List.length_append, length_delimit, length_bitEncode_bits, List.length_singleton]
    omega

/-- **The certificate is short.** For a well-formed instance and any vector `x`, the certificate of
`x` has an encoding of at most `10 L + 2` bits, where `L` is the length of a bit string that decodes
as the instance. -/
private theorem length_certificateOf_le {xr : List Bool} {i : DecodingOfLinearCodesInstance}
    (hx : bitDecode xr = some i) (hw : WellFormed i) (x : Fin i.1.length → ZMod 2) :
    (bitEncode (certificateOf i x)).length ≤ 10 * xr.length + 2 := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨Rp, x₁, rfl, hR, hx₁⟩ := decoded_pair_parts hx
  obtain ⟨Yp, Kp, rfl, hY, hK⟩ := decoded_pair_parts hx₁
  obtain rfl := canonical_list (canonical_list canonical_bool) _ _ hR
  have eK : decodeNat Kp = K := Option.some.inj hK
  have hl : ∀ p ∈ pairsOf rows x, p.1.length = y.length := by
    intro p hp
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hp
    exact hw.1.1 _ (List.get_mem rows k)
  have h₁ := length_bitEncode_chainOf y.length y (pairsOf rows x) le_rfl hl
  have hfst : (pairsOf rows x).map Prod.fst = rows := by
    rw [pairsOf, List.map_ofFn]
    exact List.ofFn_get rows
  rw [hfst] at h₁
  have h₂ : (encodeNat (K - hammingNorm x)).length ≤ Kp.length + 1 := by
    rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
    calc (K - hammingNorm x).size ≤ K.size := Nat.size_le_size (Nat.sub_le _ _)
      _ = (FramedCNF.normalizeNat Kp).length := by
        rw [FramedCNF.normalizeNat_eq_encode_decode, eK,
          MetaMathlibExt.BinaryNatEncoding.length_encodeNat]
      _ ≤ Kp.length + 1 := FramedCNF.length_normalizeNat_le Kp
  have e : bitEncode (certificateOf (rows, y, K) x) =
      delimit (bitEncode (chainOf y (pairsOf rows x))) ++ encodeNat (K - hammingNorm x) := rfl
  rw [e]
  simp only [List.length_append, length_delimit]
  omega

/-- **FINITE-FIELD SUBSET SUM belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem finiteFieldSubsetSum_mem_NP :
    finiteFieldSubsetSumDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * Polynomial.X + Polynomial.C 2, verify, polyVerify, fun x => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  cases hx : bitDecode (α := DecodingOfLinearCodesInstance) x with
  | none => simp [finiteFieldSubsetSumDec, verify, hx]
  | some i =>
    simp only [finiteFieldSubsetSumDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, v, hv, he⟩
      refine ⟨bitEncode (certificateOf i v), length_certificateOf_le hx hw v, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
        checkRaw_eq hx (bitDecode_bitEncode _)]
      exact check_complete hw hv he
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some T =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.FiniteFieldSubsetSum
