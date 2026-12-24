/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MAXIMUM SUBGRAPH MATCHING belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT50] MAXIMUM
SUBGRAPH MATCHING (attributed there to Garey and Johnson, unpublished;
transformation from CLIQUE).
-/
module

public import CSLibExt.Complexity.NPComplete.MaximumSubgraphMatchingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# MAXIMUM SUBGRAPH MATCHING belongs to NP

The vertex counts `n₁`, `n₂` and the bound `K` are written in binary, so a relation with at least
`K` pairs can be exponentially longer than the input: with no arcs and `K = n₁ n₂`, the only such
relation is `V₁ × V₂`. A certificate therefore describes a relation `S ∪ X₁ × X₂`, where `S` is a
list of pairs and `X₁` and `X₂` are the vertices of `G` and `H` outside lists `M₁` and `M₂`.

The certificate is `(M₁, M₂, S, x₁, D, x₂, T)`. The check `check i c` asks that the instance is
well formed and that
* every arc of `G` has an endpoint in `M₁` and every arc of `H` has an endpoint in `M₂`, so that no
  arc joins two vertices of `X₁` or two vertices of `X₂`;
* `S` has no repeated pair, and each pair `(u, u')` of `S` has `u < n₁`, `u' < n₂`, `u ∈ M₁` or
  `u' ∈ M₂` (so `S` and `X₁ × X₂` are disjoint), every arc of `G` from or into `u` has its other
  endpoint in `M₁`, every arc of `H` from or into `u'` has its other endpoint in `M₂`, and for each
  pair `(v, v')` of `S`, `(u, v)` is an arc of `G` exactly when `(u', v')` is an arc of `H`;
* `|M₁| + x₁ = n₁` and `|M₂| + x₂ = n₂`, so that `X₁` has at least `x₁` vertices and `X₂` at least
  `x₂`;
* each entry of `D` is at most twice the entry before it in `x₁ :: D`, `|S|` plus the sum of the
  entries of `x₁ :: D` picked by the binary digits of `x₂` is `T`, and `K ≤ T`.

* `check_sound`: on a passing certificate, the picked entries sum to at most `x₁ x₂`
  (`sum_pick_le`), so `S ∪ X₁ × X₂` has at least `T` pairs. It satisfies the condition of the
  problem: on two pairs of `S` by the check, and on any other two pairs `p`, `q` because neither
  `(p.1, q.1)` is an arc of `G` nor `(p.2, q.2)` an arc of `H`.
* `check_complete`: for a well-formed instance and a relation `R` with at least `K` pairs that
  satisfies the condition, let `X₁` be the vertices of `G` on no arc or paired in `R` with a vertex
  of `H` on no arc, `X₂` likewise, `S = R \ X₁ × X₂`, and `M₁`, `M₂` the vertices outside `X₁`,
  `X₂`. Then `R` is contained in `S ∪ X₁ × X₂`, and the certificate with `x₁ = |X₁|`,
  `x₂ = |X₂|`, the doubles `2 x₁, 4 x₁, …` (one per binary digit of `x₂`) as `D`, and
  `T = |S| + x₁ x₂` passes. Its lists use only vertices on arcs, so it has at most
  `100 (|x| + 1)³` bits on an encoding `x` of the instance (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`, `polyCheckRaw`);
  `checkRaw_eq` relates it to `check`. A repeated arc or a repeated pair of `S` is found by the
  frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on canonical
  codes, which a finite-state scan built from
  `Cslib.Complexity.PolynomialEncoding.FrameMap.frameStep` writes (`countCheck_pairCodes`), since
  the input may write one number in several ways. The equations of the last two items are decided
  by the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` (`countSumRaw`).
* `maximumSubgraphMatching_mem_NP`: MAXIMUM SUBGRAPH MATCHING belongs to NP.

The helpers copied or adapted from other modules sit in the section "Copied helpers", each with a
comment naming its source.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumSubgraphMatching

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameStep frameMap_frames polyFrameMap
  delimit_append)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open Cslib.Complexity.Karp.SSVerify (pick sum_pick_cons headD_encodeNat tail_encodeNat ssCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-- The certificate `(M₁, M₂, S, x₁, D, x₂, T)`: lists `M₁` and `M₂` of vertices of `G` and `H`,
a list `S` of pairs of vertices, numbers `x₁` and `x₂`, a list `D` of numbers, and a number `T`.
In a passing certificate, `|M₁| + x₁ = n₁`, `|M₂| + x₂ = n₂`, the entries of `D` are at most the
doubles `2 x₁, 4 x₁, …`, and `K ≤ T`. -/
private abbrev Certificate := List ℕ × List ℕ × List (ℕ × ℕ) × ℕ × List ℕ × ℕ × ℕ

/-! ### Copied helpers

The helpers of this section are copied from, or adapted from, private helpers of other modules,
as each comment says. They sit together so that one change can replace them by shared public
lemmas. -/

-- Copy of the private `natStep` of `KAnonymityMemNP.lean`.
/-- One step of the scan that writes a binary payload in canonical form: it copies the bit and
remembers it. -/
private def natStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

-- Copy of the private `natFinish` of `KAnonymityMemNP.lean`.
/-- The end of the scan of `natStep`: it appends `true` after a final `false`. -/
private def natFinish (q : Option Bool) : List Bool := if q = some false then [true] else []

-- Copy of the private `scan_nat_aux` of `KAnonymityMemNP.lean`.
private theorem scan_nat_aux (p : List Bool) (q : Option Bool) :
    scan natStep natFinish q p = p ++ natFinish (p.getLast?.or q) := by
  induction p generalizing q with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append]
    cases p <;> simp [List.getLast?_cons]

-- Copy of the private `scan_nat` of `KAnonymityMemNP.lean`.
private theorem scan_nat (p : List Bool) : scan natStep natFinish none p = normalizeNat p := by
  rw [scan_nat_aux, normalizeNat]
  cases h : p.getLast? with
  | none => simp [natFinish]
  | some b => cases b <;> simp [natFinish]

-- Copy of the private `pairEqRaw` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- A raw pair `p` of numbers whose components have the values of those of the raw pair `k`, read
on `delimit k ++ p`. -/
private def pairEqRaw (k p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame k)) &&
    decide (decodeNat (afterFrame p) = decodeNat (afterFrame k))

-- Copy of the private `size_decodeNat_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Copy of the private `length_encode_pairs_le` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem length_encode_pairs_le (T : List (ℕ × ℕ)) (a b : ℕ)
    (h : ∀ p ∈ T, p.1.size ≤ a ∧ p.2.size ≤ b) :
    (bitEncode T).length ≤ T.length * (4 * a + 2 * b + 3) := by
  induction T with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons p T ih =>
    have hp := h p (by simp)
    have hT := ih fun q hq => h q (by simp [hq])
    change (delimit (bitEncode p) ++ bitEncode T).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      List.length_cons, Nat.add_mul]
    omega

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`, with the raw check
-- `R` as a parameter.
/-- **The verifier.** The instance and the certificate decode, and the raw check `R` passes. -/
private def verify (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumSubgraphMatchingInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && R q.1 q.2

-- Adapted from the private `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode (R : List Bool → List Bool → Bool) {x w : List Bool}
    {i : MaximumSubgraphMatchingInstance} {c : Certificate} (hx : bitDecode x = some i)
    (hw : bitDecode w = some c) : verify R (x, w) = R x w := by
  simp [verify, hx, hw]

-- Adapted from the private `verify_of_decode_none_left` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode_none_left (R : List Bool → List Bool → Bool) {x : List Bool}
    (hx : bitDecode (α := MaximumSubgraphMatchingInstance) x = none) (w : List Bool) :
    verify R (x, w) = false := by
  simp [verify, hx]

-- Adapted from the private `verify_of_decode_none_right` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode_none_right (R : List Bool → List Bool → Bool) {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify R (x, w) = false := by
  simp [verify, hw]

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify {R : List Bool → List Bool → Bool}
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) : IsPolyTime (verify R) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable MaximumSubgraphMatchingInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
        (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
          (polyDecodable_list polyDecodable_nat)
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (hR hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### The check on decoded instances -/

/-- An arc `e` with distinct endpoints below `n`, at least one of them in `M`. -/
private def arcOk (n : ℕ) (M : List ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2) &&
    (M.contains e.1 || M.contains e.2)

/-- Every arc of `A` from `v` ends in `M`, and every arc of `A` into `v` starts in `M`. -/
private def sepOk (A : List (ℕ × ℕ)) (M : List ℕ) (v : ℕ) : Bool :=
  A.all fun e => (!decide (e.1 = v) || M.contains e.2) && (!decide (e.2 = v) || M.contains e.1)

/-- The conditions on a pair `p = (u, u')` of the list `S` of a certificate for the instance
`i = (n₁, A₁, n₂, A₂, K)`: `u < n₁` and `u' < n₂`; `u ∈ M₁` or `u' ∈ M₂`; `sepOk A₁ M₁ u` and
`sepOk A₂ M₂ u'`; and for each pair `(v, v')` of `S`, `(u, v) ∈ A₁` exactly when `(u', v') ∈ A₂`. -/
private def pairOk (i : MaximumSubgraphMatchingInstance) (M₁ M₂ : List ℕ) (S : List (ℕ × ℕ))
    (p : ℕ × ℕ) : Bool :=
  decide (p.1 < i.1) && decide (p.2 < i.2.2.1) && (M₁.contains p.1 || M₂.contains p.2) &&
    sepOk i.2.1 M₁ p.1 && sepOk i.2.2.2.1 M₂ p.2 &&
    S.all fun q => i.2.1.contains (p.1, q.1) == i.2.2.2.1.contains (p.2, q.2)

/-- Each entry of `D` is at most twice the entry before it in `x₁ :: D`. -/
private def chainOk (x₁ : ℕ) (D : List ℕ) : Bool :=
  ((x₁ :: D).zip (D ++ [0])).all fun p => !decide (2 * p.1 < p.2)

/-- The check of a certificate `(M₁, M₂, S, x₁, D, x₂, T)` against a decoded instance
`(n₁, A₁, n₂, A₂, K)`: `A₁` and `A₂` have no repeated arc, the arcs of `A₁` pass `arcOk n₁ M₁` and
those of `A₂` pass `arcOk n₂ M₂`, `0 < K`, `S` has no repeated pair and its pairs pass `pairOk`,
`|M₁| + x₁ = n₁`, `|M₂| + x₂ = n₂`, `chainOk x₁ D`, `|S|` plus the sum of the entries of
`x₁ :: D` picked by the binary digits of `x₂` is `T`, and `K ≤ T`. -/
private def check (i : MaximumSubgraphMatchingInstance) (c : Certificate) : Bool :=
  decide i.2.1.Nodup && i.2.1.all (arcOk i.1 c.1) && decide i.2.2.2.1.Nodup &&
    i.2.2.2.1.all (arcOk i.2.2.1 c.2.1) && decide (0 < i.2.2.2.2) && decide c.2.2.1.Nodup &&
    c.2.2.1.all (pairOk i c.1 c.2.1 c.2.2.1) && decide (c.1.length + c.2.2.2.1 = i.1) &&
    decide (c.2.1.length + c.2.2.2.2.2.1 = i.2.2.1) && chainOk c.2.2.2.1 c.2.2.2.2.1 &&
    decide (c.2.2.1.length + (pick (c.2.2.2.1 :: c.2.2.2.2.1)
      (encodeNat c.2.2.2.2.2.1)).sum = c.2.2.2.2.2.2) &&
    !decide (c.2.2.2.2.2.2 < i.2.2.2.2)

/-! ### Products through doubling -/

/-- If each entry of `D` is at most twice the entry before it in `a :: D`, the entries of `a :: D`
picked by the binary digits of `b` sum to at most `a b`. -/
private theorem sum_pick_le : ∀ (a : ℕ) (D : List ℕ) (b : ℕ), chainOk a D = true →
    (pick (a :: D) (encodeNat b)).sum ≤ a * b := by
  intro a D
  induction D generalizing a with
  | nil =>
    intro b _
    rw [sum_pick_cons, headD_encodeNat]
    simp only [pick, List.sum_nil, Nat.add_zero]
    split_ifs with h
    · have : 1 ≤ b := by simp only [decide_eq_true_eq] at h; omega
      nlinarith
    · exact Nat.zero_le _
  | cons d D ih =>
    intro b h
    simp only [chainOk, List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h
    have h2 := ih d (b / 2) h.2
    rw [sum_pick_cons, headD_encodeNat, tail_encodeNat]
    have hb := Nat.div_add_mod b 2
    have : d * (b / 2) ≤ 2 * a * (b / 2) := Nat.mul_le_mul_right _ (by omega)
    split_ifs with hodd
    · simp only [decide_eq_true_eq] at hodd
      rw [hodd] at hb
      nlinarith
    · simp only [decide_eq_true_eq] at hodd
      have h0 : b % 2 = 0 := by omega
      rw [h0] at hb
      nlinarith

/-- The doubles `2 a, 4 a, …, 2ᵏ a` of `a`. -/
private def doubles (a k : ℕ) : List ℕ := (List.range k).map fun j => a * 2 ^ (j + 1)

private theorem doubles_succ (a k : ℕ) : doubles a (k + 1) = 2 * a :: doubles (2 * a) k := by
  rw [doubles, doubles, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  · ring
  · apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    ring

/-- The doubles of `a` pass `chainOk a`: each is at most twice the entry before it in
`a :: doubles a k`. -/
private theorem chainOk_doubles (a k : ℕ) : chainOk a (doubles a k) = true := by
  induction k generalizing a with
  | zero => simp [chainOk, doubles]
  | succ k ih =>
    rw [doubles_succ]
    have := ih (2 * a)
    simp only [chainOk, List.cons_append, List.zip_cons_cons, List.all_cons] at this ⊢
    simp [this]

/-- With at least as many entries in `a :: doubles a k` as `b` has binary digits, the entries
picked by the binary digits of `b` sum to `a b`. -/
private theorem sum_pick_doubles (a k b : ℕ) (hk : (encodeNat b).length ≤ k + 1) :
    (pick (a :: doubles a k) (encodeNat b)).sum = a * b := by
  induction k generalizing a b with
  | zero =>
    have hs : b.size ≤ 1 := by
      rw [← BinaryNatEncoding.length_encodeNat]
      simpa using hk
    have hb : b < 2 := by simpa using Nat.size_le.mp hs
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · simp [pick, doubles, show encodeNat 0 = [] from rfl]
    · simp [pick, doubles, show encodeNat 1 = [true] from rfl]
  | succ k ih =>
    rw [doubles_succ, sum_pick_cons, headD_encodeNat, tail_encodeNat]
    have hk' : (encodeNat (b / 2)).length ≤ k + 1 := by
      rw [← tail_encodeNat, List.length_tail]
      omega
    rw [ih (2 * a) (b / 2) hk']
    have hb := Nat.div_add_mod b 2
    split_ifs with hodd
    · simp only [decide_eq_true_eq] at hodd
      rw [hodd] at hb
      nlinarith
    · simp only [decide_eq_true_eq] at hodd
      have : b % 2 = 0 := by omega
      rw [this] at hb
      nlinarith

/-! ### Soundness and completeness of the check -/

private theorem arcOk_iff {n : ℕ} {M : List ℕ} {e : ℕ × ℕ} :
    arcOk n M e = true ↔ e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.1 ∈ M ∨ e.2 ∈ M) := by
  simp [arcOk, and_assoc]

private theorem sepOk_iff {A : List (ℕ × ℕ)} {M : List ℕ} {v : ℕ} :
    sepOk A M v = true ↔ ∀ e ∈ A, (e.1 = v → e.2 ∈ M) ∧ (e.2 = v → e.1 ∈ M) := by
  simp [sepOk, imp_iff_not_or]

private theorem contains_eq_contains_iff {A B : List (ℕ × ℕ)} {a b : ℕ × ℕ} :
    A.contains a = B.contains b ↔ (a ∈ A ↔ b ∈ B) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]

private theorem pairOk_iff {i : MaximumSubgraphMatchingInstance} {M₁ M₂ : List ℕ}
    {S : List (ℕ × ℕ)} {p : ℕ × ℕ} :
    pairOk i M₁ M₂ S p = true ↔ p.1 < i.1 ∧ p.2 < i.2.2.1 ∧ (p.1 ∈ M₁ ∨ p.2 ∈ M₂) ∧
      (∀ e ∈ i.2.1, (e.1 = p.1 → e.2 ∈ M₁) ∧ (e.2 = p.1 → e.1 ∈ M₁)) ∧
      (∀ e ∈ i.2.2.2.1, (e.1 = p.2 → e.2 ∈ M₂) ∧ (e.2 = p.2 → e.1 ∈ M₂)) ∧
      ∀ q ∈ S, ((p.1, q.1) ∈ i.2.1 ↔ (p.2, q.2) ∈ i.2.2.2.1) := by
  simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    List.contains_iff_mem, sepOk_iff, List.all_eq_true, beq_iff_eq, contains_eq_contains_iff,
    and_assoc]

/-- At most `|M|` vertices of `Fin n` have their value in `M`. -/
private theorem card_filter_mem_le (n : ℕ) (M : List ℕ) :
    (Finset.univ.filter fun v : Fin n => (v : ℕ) ∈ M).card ≤ M.length := by
  classical
  calc (Finset.univ.filter fun v : Fin n => (v : ℕ) ∈ M).card
      = ((Finset.univ.filter fun v : Fin n => (v : ℕ) ∈ M).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ M.toFinset.card := Finset.card_le_card fun x hx => by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact List.mem_toFinset.mpr ha
    _ ≤ M.length := List.toFinset_card_le M

/-- At least `n - |M|` vertices of `Fin n` have their value outside `M`. -/
private theorem le_card_filter_not_mem (n : ℕ) (M : List ℕ) :
    n - M.length ≤ (Finset.univ.filter fun v : Fin n => (v : ℕ) ∉ M).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun v : Fin n => (v : ℕ) ∈ M)
  have h2 := card_filter_mem_le n M
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The pairs of `Fin n₁ × Fin n₂` whose values are in a list `S` without repetition and with
entries in range are as many as the entries of `S`. -/
private theorem card_filter_pairs {n₁ n₂ : ℕ} {S : List (ℕ × ℕ)} (hS : S.Nodup)
    (hr : ∀ p ∈ S, p.1 < n₁ ∧ p.2 < n₂) :
    (Finset.univ.filter fun p : Fin n₁ × Fin n₂ => ((p.1 : ℕ), (p.2 : ℕ)) ∈ S).card =
      S.length := by
  classical
  rw [← List.toFinset_card_of_nodup hS]
  have hf : Function.Injective fun p : Fin n₁ × Fin n₂ => ((p.1 : ℕ), (p.2 : ℕ)) := by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  rw [← Finset.card_image_of_injective _ hf]
  congr 1
  ext ⟨a, b⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨p, hp, he⟩
    rw [← he]
    exact hp
  · intro h
    obtain ⟨ha, hb⟩ := hr _ h
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), h, rfl⟩

/-- **Soundness.** A passing certificate gives a well-formed instance with a relation of at
least `K` pairs that satisfies the condition of the problem: the pairs of `S` together with all
pairs of vertices outside `M₁` and `M₂`. -/
private theorem check_sound {i : MaximumSubgraphMatchingInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MaximumSubgraphMatchingFeasible i := by
  classical
  obtain ⟨n₁, A₁, n₂, A₂, K⟩ := i
  obtain ⟨M₁, M₂, S, x₁, D, x₂, T⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA₁, harc₁⟩, hA₂⟩, harc₂⟩, hK⟩, hS⟩, hpair⟩, hx₁⟩, hx₂⟩, hchain⟩, hT⟩,
    hKT⟩ := h
  simp only [arcOk_iff] at harc₁ harc₂
  simp only [pairOk_iff] at hpair
  refine ⟨⟨⟨hA₁, fun e he => ⟨(harc₁ e he).1, (harc₁ e he).2.1, (harc₁ e he).2.2.1⟩⟩,
    ⟨hA₂, fun e he => ⟨(harc₂ e he).1, (harc₂ e he).2.1, (harc₂ e he).2.2.1⟩⟩, hK⟩, ?_⟩
  let X₁ : Finset (Fin n₁) := Finset.univ.filter fun v => (v : ℕ) ∉ M₁
  let X₂ : Finset (Fin n₂) := Finset.univ.filter fun v => (v : ℕ) ∉ M₂
  let SF : Finset (Fin n₁ × Fin n₂) :=
    Finset.univ.filter fun p => ((p.1 : ℕ), (p.2 : ℕ)) ∈ S
  have hdisj : Disjoint SF (X₁ ×ˢ X₂) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [SF, X₁, X₂, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at hp hp'
    rcases (hpair _ hp).2.2.1 with h | h
    · exact hp'.1 h
    · exact hp'.2 h
  refine ⟨SF ∪ X₁ ×ˢ X₂, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_product,
      card_filter_pairs hS fun p hp => ⟨(hpair p hp).1, (hpair p hp).2.1⟩]
    have h1 : n₁ - M₁.length ≤ X₁.card := le_card_filter_not_mem n₁ M₁
    have h2 : n₂ - M₂.length ≤ X₂.card := le_card_filter_not_mem n₂ M₂
    have h3 := sum_pick_le x₁ D x₂ hchain
    have h4 : x₁ * x₂ ≤ X₁.card * X₂.card := Nat.mul_le_mul (by omega) (by omega)
    dsimp only at hT hKT ⊢
    omega
  · intro p hp q hq
    change ((p.1 : ℕ), (q.1 : ℕ)) ∈ A₁ ↔ ((p.2 : ℕ), (q.2 : ℕ)) ∈ A₂
    simp only [SF, X₁, X₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product] at hp hq
    rcases hp with hp | ⟨hp₁, hp₂⟩ <;> rcases hq with hq | ⟨hq₁, hq₂⟩
    · exact (hpair _ hp).2.2.2.2.2 _ hq
    · exact iff_of_false (fun h => hq₁ (((hpair _ hp).2.2.2.1 _ h).1 rfl))
        (fun h => hq₂ (((hpair _ hp).2.2.2.2.1 _ h).1 rfl))
    · exact iff_of_false (fun h => hp₁ (((hpair _ hq).2.2.2.1 _ h).2 rfl))
        (fun h => hp₂ (((hpair _ hq).2.2.2.2.1 _ h).2 rfl))
    · exact iff_of_false (fun h => ((harc₁ _ h).2.2.2).elim hp₁ hq₁)
        (fun h => ((harc₂ _ h).2.2.2).elim hp₂ hq₂)

/-- **Completeness.** A well-formed instance with a relation of at least `K` pairs that satisfies
the condition of the problem passes a certificate whose lists `M₁`, `M₂` and `S` have no repeated
entry and use only vertices on arcs, with `x₁ ≤ n₁`, `x₂ ≤ n₂`, `D` the doubles `2 x₁, …, 2ᵏ x₁`
for the number `k` of binary digits of `x₂`, and `T = |S| + x₁ x₂`. -/
private theorem check_complete {i : MaximumSubgraphMatchingInstance} (hw : WellFormed i)
    (hf : MaximumSubgraphMatchingFeasible i) :
    ∃ c : Certificate, check i c = true ∧
      (c.1.Nodup ∧ ∀ v ∈ c.1, ∃ e ∈ i.2.1, e.1 = v ∨ e.2 = v) ∧
      (c.2.1.Nodup ∧ ∀ v ∈ c.2.1, ∃ e ∈ i.2.2.2.1, e.1 = v ∨ e.2 = v) ∧
      (c.2.2.1.Nodup ∧ ∀ p ∈ c.2.2.1,
        (∃ e ∈ i.2.1, e.1 = p.1 ∨ e.2 = p.1) ∧ ∃ e ∈ i.2.2.2.1, e.1 = p.2 ∨ e.2 = p.2) ∧
      c.2.2.2.1 ≤ i.1 ∧ c.2.2.2.2.2.1 ≤ i.2.2.1 ∧
      c.2.2.2.2.1 = doubles c.2.2.2.1 (encodeNat c.2.2.2.2.2.1).length ∧
      c.2.2.2.2.2.2 = c.2.2.1.length + c.2.2.2.1 * c.2.2.2.2.2.1 := by
  classical
  obtain ⟨n₁, A₁, n₂, A₂, K⟩ := i
  obtain ⟨⟨hA₁, harc₁⟩, ⟨hA₂, harc₂⟩, hK⟩ := hw
  obtain ⟨R, hRK, hR⟩ := hf
  have hR' : ∀ p ∈ R, ∀ q ∈ R,
      (((p.1 : ℕ), (q.1 : ℕ)) ∈ A₁ ↔ ((p.2 : ℕ), (q.2 : ℕ)) ∈ A₂) := hR
  dsimp only at harc₁ harc₂ hK hRK
  -- `I₁ v`: no arc of `G` has the endpoint `v`; `I₂ v` likewise for `H`.
  let I₁ : ℕ → Prop := fun v => ∀ e ∈ A₁, e.1 ≠ v ∧ e.2 ≠ v
  let I₂ : ℕ → Prop := fun v => ∀ e ∈ A₂, e.1 ≠ v ∧ e.2 ≠ v
  let X₁ : Finset (Fin n₁) :=
    Finset.univ.filter fun u => I₁ u ∨ ∃ w : Fin n₂, I₂ w ∧ (u, w) ∈ R
  let X₂ : Finset (Fin n₂) :=
    Finset.univ.filter fun u => I₂ u ∨ ∃ w : Fin n₁, I₁ w ∧ (w, u) ∈ R
  let M₁ : List ℕ := (Finset.univ.filter fun u => u ∉ X₁).toList.map Fin.val
  let M₂ : List ℕ := (Finset.univ.filter fun u => u ∉ X₂).toList.map Fin.val
  let S : List (ℕ × ℕ) := (R \ X₁ ×ˢ X₂).toList.map fun p => ((p.1 : ℕ), (p.2 : ℕ))
  have hmem₁ : ∀ u : Fin n₁, (u : ℕ) ∈ M₁ ↔ u ∉ X₁ := by
    intro u
    simp only [M₁, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨v, hv, he⟩ => (Fin.ext he : v = u) ▸ hv, fun h => ⟨u, h, rfl⟩⟩
  have hmem₂ : ∀ u : Fin n₂, (u : ℕ) ∈ M₂ ↔ u ∉ X₂ := by
    intro u
    simp only [M₂, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨v, hv, he⟩ => (Fin.ext he : v = u) ▸ hv, fun h => ⟨u, h, rfl⟩⟩
  have hX₁ : ∀ u : Fin n₁, u ∈ X₁ ↔ I₁ u ∨ ∃ w : Fin n₂, I₂ w ∧ (u, w) ∈ R := by
    intro u
    simp [X₁]
  have hX₂ : ∀ u : Fin n₂, u ∈ X₂ ↔ I₂ u ∨ ∃ w : Fin n₁, I₁ w ∧ (w, u) ∈ R := by
    intro u
    simp [X₂]
  -- An endpoint of an arc of `G` in `X₁` is paired in `R` with an isolated vertex of `H`.
  have hpart₁ : ∀ e ∈ A₁, ∀ u : Fin n₁, ((u : ℕ) = e.1 ∨ (u : ℕ) = e.2) → u ∈ X₁ →
      ∃ w : Fin n₂, I₂ w ∧ (u, w) ∈ R := by
    intro e he u hu hX
    rcases (hX₁ u).1 hX with hI | hw
    · rcases hu with hu | hu
      · exact absurd hu.symm (hI e he).1
      · exact absurd hu.symm (hI e he).2
    · exact hw
  have hpart₂ : ∀ e ∈ A₂, ∀ u : Fin n₂, ((u : ℕ) = e.1 ∨ (u : ℕ) = e.2) → u ∈ X₂ →
      ∃ w : Fin n₁, I₁ w ∧ (w, u) ∈ R := by
    intro e he u hu hX
    rcases (hX₂ u).1 hX with hI | hw
    · rcases hu with hu | hu
      · exact absurd hu.symm (hI e he).1
      · exact absurd hu.symm (hI e he).2
    · exact hw
  have hnot₂ : ∀ w : Fin n₂, I₂ w → ∀ v : ℕ, (v, (w : ℕ)) ∉ A₂ ∧ ((w : ℕ), v) ∉ A₂ :=
    fun w hw v => ⟨fun h => (hw _ h).2 rfl, fun h => (hw _ h).1 rfl⟩
  have hnot₁ : ∀ w : Fin n₁, I₁ w → ∀ v : ℕ, (v, (w : ℕ)) ∉ A₁ ∧ ((w : ℕ), v) ∉ A₁ :=
    fun w hw v => ⟨fun h => (hw _ h).2 rfl, fun h => (hw _ h).1 rfl⟩
  have hmemS : ∀ p : ℕ × ℕ, p ∈ S ↔ ∃ q ∈ R, q ∉ X₁ ×ˢ X₂ ∧ ((q.1 : ℕ), (q.2 : ℕ)) = p := by
    intro p
    simp only [S, List.mem_map, Finset.mem_toList, Finset.mem_sdiff]
    exact ⟨fun ⟨q, ⟨h₁, h₂⟩, he⟩ => ⟨q, h₁, h₂, he⟩, fun ⟨q, h₁, h₂, he⟩ => ⟨q, ⟨h₁, h₂⟩, he⟩⟩
  have hX₁le : X₁.card ≤ n₁ := by
    simpa using Finset.card_le_univ X₁
  have hX₂le : X₂.card ≤ n₂ := by
    simpa using Finset.card_le_univ X₂
  have hlen₁ : M₁.length + X₁.card = n₁ := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n₁)))
      (fun u => u ∉ X₁)
    simp only [Finset.card_univ, Fintype.card_fin, not_not, Finset.filter_mem_eq_inter,
      Finset.univ_inter] at h
    simpa [M₁] using h
  have hlen₂ : M₂.length + X₂.card = n₂ := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n₂)))
      (fun u => u ∉ X₂)
    simp only [Finset.card_univ, Fintype.card_fin, not_not, Finset.filter_mem_eq_inter,
      Finset.univ_inter] at h
    simpa [M₂] using h
  have hlenS : S.length = (R \ X₁ ×ˢ X₂).card := by simp [S]
  have hSnd : S.Nodup := by
    refine (Finset.nodup_toList _).map ?_
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hK' : K ≤ S.length + X₁.card * X₂.card := by
    rw [hlenS, ← Finset.card_product]
    calc K ≤ R.card := hRK
      _ ≤ ((R \ X₁ ×ˢ X₂) ∪ X₁ ×ˢ X₂).card := Finset.card_le_card (by
          intro p hp
          by_cases h : p ∈ X₁ ×ˢ X₂
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩))
      _ ≤ (R \ X₁ ×ˢ X₂).card + (X₁ ×ˢ X₂).card := Finset.card_union_le _ _
  refine ⟨(M₁, M₂, S, X₁.card, doubles X₁.card (encodeNat X₂.card).length, X₂.card,
    S.length + X₁.card * X₂.card), ?_, ?_, ?_, ?_, hX₁le, hX₂le, rfl, rfl⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, arcOk_iff, pairOk_iff]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA₁, fun e he => ⟨(harc₁ e he).1, (harc₁ e he).2.1, (harc₁ e he).2.2,
      ?_⟩⟩, hA₂⟩, fun e he => ⟨(harc₂ e he).1, (harc₂ e he).2.1, (harc₂ e he).2.2, ?_⟩⟩,
      hK⟩, hSnd⟩, ?_⟩, hlen₁⟩, hlen₂⟩, chainOk_doubles _ _⟩, ?_⟩, hK'⟩
    · -- An arc of `G` has an endpoint in `M₁`.
      by_contra hne
      push Not at hne
      obtain ⟨hn₁, hn₂⟩ := hne
      have h1 : (⟨e.1, (harc₁ e he).1⟩ : Fin n₁) ∈ X₁ := by
        by_contra h; exact hn₁ ((hmem₁ ⟨e.1, (harc₁ e he).1⟩).2 h)
      have h2 : (⟨e.2, (harc₁ e he).2.1⟩ : Fin n₁) ∈ X₁ := by
        by_contra h; exact hn₂ ((hmem₁ ⟨e.2, (harc₁ e he).2.1⟩).2 h)
      obtain ⟨w, hw, hwR⟩ := hpart₁ e he _ (Or.inl rfl) h1
      obtain ⟨w', -, hw'R⟩ := hpart₁ e he _ (Or.inr rfl) h2
      have := (hR' _ hwR _ hw'R).1 he
      exact (hnot₂ w hw _).2 this
    · -- An arc of `H` has an endpoint in `M₂`.
      by_contra hne
      push Not at hne
      obtain ⟨hn₁, hn₂⟩ := hne
      have h1 : (⟨e.1, (harc₂ e he).1⟩ : Fin n₂) ∈ X₂ := by
        by_contra h; exact hn₁ ((hmem₂ ⟨e.1, (harc₂ e he).1⟩).2 h)
      have h2 : (⟨e.2, (harc₂ e he).2.1⟩ : Fin n₂) ∈ X₂ := by
        by_contra h; exact hn₂ ((hmem₂ ⟨e.2, (harc₂ e he).2.1⟩).2 h)
      obtain ⟨w, hw, hwR⟩ := hpart₂ e he _ (Or.inl rfl) h1
      obtain ⟨w', -, hw'R⟩ := hpart₂ e he _ (Or.inr rfl) h2
      have := (hR' _ hwR _ hw'R).2 he
      exact (hnot₁ w hw _).2 this
    · -- The pairs of `S`.
      intro p hp
      obtain ⟨⟨a, b⟩, hab, hX, rfl⟩ := (hmemS p).1 hp
      simp only [Finset.mem_product, not_and_or] at hX
      dsimp only
      refine ⟨a.2, b.2, ?_, ?_, ?_, ?_⟩
      · rcases hX with h | h
        · exact Or.inl ((hmem₁ a).2 h)
        · exact Or.inr ((hmem₂ b).2 h)
      · intro e he
        refine ⟨fun h1 => ?_, fun h2 => ?_⟩
        · by_contra hn
          have hc : (⟨e.2, (harc₁ e he).2.1⟩ : Fin n₁) ∈ X₁ := by
            by_contra h; exact hn ((hmem₁ ⟨e.2, (harc₁ e he).2.1⟩).2 h)
          obtain ⟨w, hw, hwR⟩ := hpart₁ e he _ (Or.inr rfl) hc
          have := (hR' _ hab _ hwR).1 (by rw [← h1]; exact he)
          exact (hnot₂ w hw _).1 this
        · by_contra hn
          have hc : (⟨e.1, (harc₁ e he).1⟩ : Fin n₁) ∈ X₁ := by
            by_contra h; exact hn ((hmem₁ ⟨e.1, (harc₁ e he).1⟩).2 h)
          obtain ⟨w, hw, hwR⟩ := hpart₁ e he _ (Or.inl rfl) hc
          have := (hR' _ hwR _ hab).1 (by rw [← h2]; exact he)
          exact (hnot₂ w hw _).2 this
      · intro e he
        refine ⟨fun h1 => ?_, fun h2 => ?_⟩
        · by_contra hn
          have hc : (⟨e.2, (harc₂ e he).2.1⟩ : Fin n₂) ∈ X₂ := by
            by_contra h; exact hn ((hmem₂ ⟨e.2, (harc₂ e he).2.1⟩).2 h)
          obtain ⟨w, hw, hwR⟩ := hpart₂ e he _ (Or.inr rfl) hc
          have := (hR' _ hab _ hwR).2 (by rw [← h1]; exact he)
          exact (hnot₁ w hw _).1 this
        · by_contra hn
          have hc : (⟨e.1, (harc₂ e he).1⟩ : Fin n₂) ∈ X₂ := by
            by_contra h; exact hn ((hmem₂ ⟨e.1, (harc₂ e he).1⟩).2 h)
          obtain ⟨w, hw, hwR⟩ := hpart₂ e he _ (Or.inl rfl) hc
          have := (hR' _ hwR _ hab).2 (by rw [← h2]; exact he)
          exact (hnot₁ w hw _).2 this
      · intro q hq
        obtain ⟨⟨c, d⟩, hcd, -, rfl⟩ := (hmemS q).1 hq
        exact hR' _ hab _ hcd
    · rw [sum_pick_doubles _ _ _ (by omega)]
  · -- `M₁`.
    refine ⟨(Finset.nodup_toList _).map Fin.val_injective, fun v hv => ?_⟩
    simp only [M₁, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    have hI : ¬ I₁ u := fun h => hu ((hX₁ u).2 (Or.inl h))
    simp only [I₁, not_forall, not_and_or, not_not] at hI
    obtain ⟨e, he, h⟩ := hI
    exact ⟨e, he, h⟩
  · -- `M₂`.
    refine ⟨(Finset.nodup_toList _).map Fin.val_injective, fun v hv => ?_⟩
    simp only [M₂, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    have hI : ¬ I₂ u := fun h => hu ((hX₂ u).2 (Or.inl h))
    simp only [I₂, not_forall, not_and_or, not_not] at hI
    obtain ⟨e, he, h⟩ := hI
    exact ⟨e, he, h⟩
  · -- `S`.
    refine ⟨hSnd, fun p hp => ?_⟩
    obtain ⟨⟨a, b⟩, hab, hX, rfl⟩ := (hmemS p).1 hp
    simp only [Finset.mem_product, not_and_or] at hX
    have ha : ¬ I₁ a := by
      intro h
      rcases hX with hX | hX
      · exact hX ((hX₁ a).2 (Or.inl h))
      · exact hX ((hX₂ b).2 (Or.inr ⟨a, h, hab⟩))
    have hb : ¬ I₂ b := by
      intro h
      rcases hX with hX | hX
      · exact hX ((hX₁ a).2 (Or.inr ⟨b, h, hab⟩))
      · exact hX ((hX₂ b).2 (Or.inl h))
    simp only [I₁, I₂, not_forall, not_and_or, not_not] at ha hb
    obtain ⟨e, he, h⟩ := ha
    obtain ⟨e', he', h'⟩ := hb
    exact ⟨⟨e, he, h⟩, e', he', h'⟩

/-! ### Canonical codes -/

/-- The step map of the scan that, from the state `.inl (false, none)`, writes a raw pair
`δ(p) ++ q` of numbers in canonical form. Before the bit that closes the frame `δ(p)` it acts as
`frameStep natStep natFinish none`; on that bit it writes the end of the frame of the canonical
form of `p` and switches to `natStep` for `q`. -/
private def pairStep : (Bool × Option Bool) ⊕ Option Bool → Bool →
    ((Bool × Option Bool) ⊕ Option Bool) × List Bool
  | .inl (false, l), false => (.inr none, delimit (natFinish l))
  | .inl s, b => (.inl (frameStep natStep natFinish none s b).1,
      (frameStep natStep natFinish none s b).2)
  | .inr l, b => (.inr (natStep l b).1, (natStep l b).2)

/-- The end of the scan of `pairStep`: the end of the scan of `natStep` on the second number. -/
private def pairFinish : (Bool × Option Bool) ⊕ Option Bool → List Bool
  | .inl _ => []
  | .inr l => natFinish l

private theorem scan_pairStep_inr (q : List Bool) (l : Option Bool) :
    scan pairStep pairFinish (.inr l) q = scan natStep natFinish l q := by
  induction q generalizing l with
  | nil => rfl
  | cons b q ih => simp only [scan, pairStep, ih]

private theorem scan_pairStep_inl (p r : List Bool) (l : Option Bool) :
    scan pairStep pairFinish (.inl (false, l)) (delimit p ++ r) =
      delimit (p ++ natFinish (p.getLast?.or l)) ++ scan natStep natFinish none r := by
  induction p generalizing l with
  | nil => simp [delimit, scan, pairStep, scan_pairStep_inr]
  | cons b p ih =>
    simp only [delimit, List.cons_append, scan, pairStep, frameStep, natStep, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, ih, List.getLast?_cons,
      Option.some_or, Option.or_some]

/-- On a raw pair of numbers, the scan of `pairStep` writes the canonical encoding of the decoded
pair. -/
private theorem scan_pairStep {r : List Bool} {e : ℕ × ℕ} (h : bitDecode r = some e) :
    scan pairStep pairFinish (.inl (false, none)) r = bitEncode e := by
  obtain ⟨a, b⟩ := e
  obtain ⟨p, q, rfl, hp, hq⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts h
  have hn := scan_nat_aux p none
  rw [Option.or_none] at hn
  rw [scan_pairStep_inl, Option.or_none, ← hn, scan_nat, scan_nat,
    normalizeNat_eq_encode_decode, normalizeNat_eq_encode_decode, Option.some.inj hp,
    Option.some.inj hq]
  rfl

/-- A finite-state scan that writes the canonical encoding of every decoded element, mapped over
the frames of a raw list, writes the canonical encoding of the decoded list. -/
private theorem frameMap_eq_bitEncode {α Q : Type} [BitstringEncoding α]
    {step : Q → Bool → Q × List Bool} {finish : Q → List Bool} {q₀ : Q}
    (hs : ∀ p a, bitDecode (α := α) p = some a → scan step finish q₀ p = bitEncode a)
    {r : List Bool} {as : List α} (h : bitDecode r = some as) :
    frameMap step finish q₀ r = bitEncode as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps, frameMap_frames]
  change _ = ((as.map bitEncode).map delimit).flatten
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hps hm
  induction hf with
  | nil => rfl
  | cons ha _ ih => simp [hs _ _ ha, ih]

/-- The frame-multiplicity check on the canonical encoding of a list accepts exactly when the
list has no repeated entry. -/
private theorem countCheck_bitEncode {α : Type} [BitstringEncoding α] [DecidableEq α]
    (as : List α) : countCheck false (bitEncode as) [true, true] = decide as.Nodup := by
  have hinj : Function.Injective (bitEncode (α := α)) := fun a b hab => by
    simpa using congrArg (bitDecode (α := α)) hab
  change countCheck false ((as.map bitEncode).map delimit).flatten [true, true] = _
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_map, Function.comp_def,
    List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  simp only [List.length_cons, List.length_nil, beq_iff_eq, decide_eq_false_iff_not, not_le]
  constructor
  · intro hall a
    by_cases ha : a ∈ as
    · have := hall a ha
      omega
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro hle a _
    have := hle a
    omega

/-- The canonical codes of the pairs of a raw list of pairs of numbers, one frame each. -/
private def pairCodes : List Bool → List Bool := frameMap pairStep pairFinish (.inl (false, none))

/-- On a raw list of pairs of numbers, the multiplicity check on the canonical codes accepts
exactly when the decoded list has no repeated pair. -/
private theorem countCheck_pairCodes {r : List Bool} {E : List (ℕ × ℕ)}
    (h : bitDecode r = some E) : countCheck false (pairCodes r) [true, true] = decide E.Nodup := by
  rw [pairCodes, frameMap_eq_bitEncode (fun p e hp => scan_pairStep hp) h, countCheck_bitEncode]

/-- The canonical forms of the numbers of a raw list of numbers, one frame each. -/
private def natCodes : List Bool → List Bool := frameMap natStep natFinish none

/-- On a raw list of numbers, `natCodes` writes the canonical encoding of the decoded list. -/
private theorem natCodes_eq {r : List Bool} {as : List ℕ} (h : bitDecode r = some as) :
    natCodes r = bitEncode as :=
  frameMap_eq_bitEncode (fun p a hp => by
    rw [scan_nat, normalizeNat_eq_encode_decode, ← Option.some.inj hp]
    rfl) h

/-! ### Sums and doubles -/

/-- On a raw list `L` that decodes, `marks m L` writes one copy of `m` per entry. -/
private theorem marks_of_decode {α : Type} [BitstringEncoding α] {L : List Bool} {Ls : List α}
    (h : bitDecode L = some Ls) (m : List Bool) :
    marks m L = (List.replicate Ls.length m).flatten := by
  change (undelimitBlocks L).bind (List.mapM bitDecode) = some Ls at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps, marks_frames,
    (List.mapM_eq_some_iff_forall₂.mp hm).length_eq]

private theorem pick_replicate_append (n : ℕ) (R : List ℕ) (m : List Bool) :
    pick (List.replicate n 1 ++ R) (List.replicate n true ++ m) =
      List.replicate n 1 ++ pick R m := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pick, ih]

/-- The SUBSET-SUM verifier on the target `t`, the items `1` (one per frame of `L`) followed by the
canonical entries of `R`, and the mask that chooses every `1` and then follows `m`. On raw lists
`L` and `R` that decode, it tells whether `|L|` plus the sum of the entries of `R` chosen by `m` is
the value of `t` (`countSumRaw_eq`). -/
private def countSumRaw (t L R m : List Bool) : Bool :=
  ssCheck (delimit (normalizeNat t) ++ (marks (delimit [true]) L ++ natCodes R))
    (marks [true] L ++ m)

private theorem countSumRaw_eq {α : Type} [BitstringEncoding α] {t L R : List Bool}
    {Ls : List α} {Rs : List ℕ} (hL : bitDecode L = some Ls) (hR : bitDecode R = some Rs)
    (m : List Bool) :
    countSumRaw t L R m = decide (Ls.length + (pick Rs m).sum = decodeNat t) := by
  have he : delimit (normalizeNat t) ++ (marks (delimit [true]) L ++ natCodes R) =
      Cslib.Complexity.Karp.encodeSS (List.replicate Ls.length 1 ++ Rs) (decodeNat t) := by
    rw [marks_of_decode hL, natCodes_eq hR, Cslib.Complexity.Karp.encodeSS,
      normalizeNat_eq_encode_decode, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      List.flatMap_append]
    congr 2
    induction Ls.length with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]; rfl
  have hm : marks [true] L = List.replicate Ls.length true := by
    rw [marks_of_decode hL]
    simp
  rw [countSumRaw, he, hm, Bool.eq_iff_iff, Cslib.Complexity.Karp.SSVerify.ssCheck_encode,
    pick_replicate_append, decide_eq_true_iff]
  simp

/-- One step of the scan that doubles a binary payload: it writes `false` before the first bit
and then copies. -/
private def dblStep (started b : Bool) : Bool × List Bool :=
  (true, if started then [b] else [false, b])

private theorem decodeNat_scan_dblStep (a : List Bool) :
    decodeNat (scan dblStep (fun _ => []) false a) = 2 * decodeNat a := by
  have hcopy : ∀ l : List Bool, scan dblStep (fun _ => []) true l = l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, dblStep, ih]
  cases a with
  | nil => rfl
  | cons b l =>
    simp only [scan, dblStep, Bool.false_eq_true, ite_false, hcopy, List.cons_append,
      List.nil_append]
    simp [decodeNat, decodeNum, decodePosNum, PosNum.cast_bit0]
    omega

/-! ### The check on raw bit strings -/

/-- An arc `e` with distinct endpoints below the number `N`, at least one of them in the list `M`,
read on `delimit N ++ M`. -/
private def arcOkRaw (c e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat (firstFrame c)) &&
    decide (decodeNat (afterFrame e) < decodeNat (firstFrame c)) &&
    !decide (decodeNat (firstFrame e) = decodeNat (afterFrame e)) &&
    (anyF (fun v m => decide (decodeNat m = decodeNat v)) (firstFrame e) (afterFrame c) ||
      anyF (fun v m => decide (decodeNat m = decodeNat v)) (afterFrame e) (afterFrame c))

/-- If the arc `e` leaves the vertex `v`, it ends in the list `M`, and if it enters `v`, it starts
in `M`, read on `delimit M ++ v`. -/
private def sepRaw (c e : List Bool) : Bool :=
  (!decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) ||
      anyF (fun v m => decide (decodeNat m = decodeNat v)) (afterFrame e) (firstFrame c)) &&
    (!decide (decodeNat (afterFrame e) = decodeNat (afterFrame c)) ||
      anyF (fun v m => decide (decodeNat m = decodeNat v)) (firstFrame e) (firstFrame c))

/-- For pairs `p` and `q`, `(p.1, q.1)` is an arc of `A₁` exactly when `(p.2, q.2)` is an arc of
`A₂`, read on `delimit A₁ ++ (delimit A₂ ++ p)` and `q`. -/
private def validRaw (c q : List Bool) : Bool :=
  anyF pairEqRaw (delimit (firstFrame (afterFrame (afterFrame c))) ++ firstFrame q)
      (firstFrame c) ==
    anyF pairEqRaw (delimit (afterFrame (afterFrame (afterFrame c))) ++ afterFrame q)
      (firstFrame (afterFrame c))

/-- The conditions of `pairOk` on a pair `p` of the certificate, read on `delimit x ++ w` for the
raw instance `x` and the raw certificate `w`. -/
private def pairOkRaw (c p : List Bool) : Bool :=
  decide (decodeNat (firstFrame p) < decodeNat (firstFrame (firstFrame c))) &&
    decide (decodeNat (afterFrame p) <
      decodeNat (firstFrame (afterFrame (afterFrame (firstFrame c))))) &&
    (anyF (fun v m => decide (decodeNat m = decodeNat v)) (firstFrame p)
        (firstFrame (afterFrame c)) ||
      anyF (fun v m => decide (decodeNat m = decodeNat v)) (afterFrame p)
        (firstFrame (afterFrame (afterFrame c)))) &&
    allF sepRaw (delimit (firstFrame (afterFrame c)) ++ firstFrame p)
      (firstFrame (afterFrame (firstFrame c))) &&
    allF sepRaw (delimit (firstFrame (afterFrame (afterFrame c))) ++ afterFrame p)
      (firstFrame (afterFrame (afterFrame (afterFrame (firstFrame c))))) &&
    allF validRaw (delimit (firstFrame (afterFrame (firstFrame c))) ++
        (delimit (firstFrame (afterFrame (afterFrame (afterFrame (firstFrame c))))) ++ p))
      (firstFrame (afterFrame (afterFrame (afterFrame c))))

/-- The check on a raw instance `x = δ(n₁) δ(A₁) δ(n₂) δ(A₂) K` and a raw certificate
`w = δ(M₁) δ(M₂) δ(S) δ(x₁) δ(D) δ(x₂) T`, with `δ` for `delimit`. -/
private def checkRaw (x w : List Bool) : Bool :=
  countCheck false (pairCodes (firstFrame (afterFrame x))) [true, true] &&
    allF arcOkRaw (delimit (firstFrame x) ++ firstFrame w) (firstFrame (afterFrame x)) &&
    countCheck false (pairCodes (firstFrame (afterFrame (afterFrame (afterFrame x)))))
      [true, true] &&
    allF arcOkRaw (delimit (firstFrame (afterFrame (afterFrame x))) ++ firstFrame (afterFrame w))
      (firstFrame (afterFrame (afterFrame (afterFrame x)))) &&
    !(afterFrame (afterFrame (afterFrame (afterFrame x)))).isEmpty &&
    countCheck false (pairCodes (firstFrame (afterFrame (afterFrame w)))) [true, true] &&
    allF pairOkRaw (delimit x ++ w) (firstFrame (afterFrame (afterFrame w))) &&
    countSumRaw (firstFrame x) (firstFrame w)
      (delimit (firstFrame (afterFrame (afterFrame (afterFrame w))))) [true] &&
    countSumRaw (firstFrame (afterFrame (afterFrame x))) (firstFrame (afterFrame w))
      (delimit (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))))
      [true] &&
    all2 (fun _ a b => !decide (decodeNat (scan dblStep (fun _ => []) false a) < decodeNat b)) []
      (delimit (firstFrame (afterFrame (afterFrame (afterFrame w)))) ++
        firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))
      (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))) ++ delimit []) &&
    countSumRaw (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))))
      (firstFrame (afterFrame (afterFrame w)))
      (delimit (firstFrame (afterFrame (afterFrame (afterFrame w)))) ++
        firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w)))))
      (normalizeNat
        (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))))) &&
    !decide (decodeNat (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame
      (afterFrame w)))))) < decodeNat (afterFrame (afterFrame (afterFrame (afterFrame x)))))

/-! ### The raw check reads the decoded instance -/

private theorem anyF_natEq {Mw : List Bool} {M : List ℕ} (h : bitDecode Mw = some M)
    (v : List Bool) :
    anyF (fun v m => decide (decodeNat m = decodeNat v)) v Mw = M.contains (decodeNat v) := by
  rw [anyF_decode h (Q := fun m => decide (m = decodeNat v))
    (fun b a hb => by rw [Option.some.inj hb]), Bool.eq_iff_iff, List.any_eq_true,
    List.contains_iff_mem]
  simp

private theorem anyF_pairEqRaw {Aw : List Bool} {A : List (ℕ × ℕ)} (h : bitDecode Aw = some A)
    (a b : List Bool) :
    anyF pairEqRaw (delimit a ++ b) Aw = A.contains (decodeNat a, decodeNat b) := by
  rw [anyF_decode h (Q := fun e => decide (e = (decodeNat a, decodeNat b))) (fun r e hr => by
    obtain ⟨hr₁, hr₂⟩ := decode_pair_fields hr
    simp only [pairEqRaw, firstFrame_delimit, afterFrame_delimit, Option.some.inj hr₁,
      Option.some.inj hr₂]
    obtain ⟨e₁, e₂⟩ := e
    simp only [Prod.mk.injEq, Bool.decide_and]), Bool.eq_iff_iff, List.any_eq_true,
    List.contains_iff_mem]
  simp

private theorem arcOkRaw_eq (N : List Bool) {Mw e : List Bool} {M : List ℕ} {a : ℕ × ℕ}
    (hM : bitDecode Mw = some M) (he : bitDecode e = some a) :
    arcOkRaw (delimit N ++ Mw) e = arcOk (decodeNat N) M a := by
  obtain ⟨he₁, he₂⟩ := decode_pair_fields he
  simp only [arcOkRaw, arcOk, firstFrame_delimit, afterFrame_delimit, anyF_natEq hM,
    Option.some.inj he₁, Option.some.inj he₂]

private theorem allF_sepRaw {Mw Aw : List Bool} {M : List ℕ} {A : List (ℕ × ℕ)}
    (hM : bitDecode Mw = some M) (hA : bitDecode Aw = some A) (v : List Bool) :
    allF sepRaw (delimit Mw ++ v) Aw = sepOk A M (decodeNat v) := by
  rw [allF_decode hA (Q := fun e => (!decide (e.1 = decodeNat v) || M.contains e.2) &&
    (!decide (e.2 = decodeNat v) || M.contains e.1)) (fun e a he => by
    obtain ⟨he₁, he₂⟩ := decode_pair_fields he
    simp only [sepRaw, firstFrame_delimit, afterFrame_delimit, anyF_natEq hM,
      Option.some.inj he₁, Option.some.inj he₂]), sepOk]

private theorem allF_validRaw {A₁w A₂w Sw p : List Bool} {A₁ A₂ : List (ℕ × ℕ)}
    {S : List (ℕ × ℕ)} {a : ℕ × ℕ} (hA₁ : bitDecode A₁w = some A₁)
    (hA₂ : bitDecode A₂w = some A₂) (hS : bitDecode Sw = some S) (hp : bitDecode p = some a) :
    allF validRaw (delimit A₁w ++ (delimit A₂w ++ p)) Sw =
      S.all fun q => A₁.contains (a.1, q.1) == A₂.contains (a.2, q.2) := by
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  refine allF_decode hS fun q b hq => ?_
  obtain ⟨hq₁, hq₂⟩ := decode_pair_fields hq
  simp only [validRaw, firstFrame_delimit, afterFrame_delimit, anyF_pairEqRaw hA₁,
    anyF_pairEqRaw hA₂, Option.some.inj hp₁, Option.some.inj hp₂, Option.some.inj hq₁,
    Option.some.inj hq₂]

private theorem pairOkRaw_eq {x w p : List Bool} {i : MaximumSubgraphMatchingInstance}
    {c : Certificate} {a : ℕ × ℕ} (hx : bitDecode x = some i) (hw : bitDecode w = some c)
    (hp : bitDecode p = some a) :
    pairOkRaw (delimit x ++ w) p = pairOk i c.1 c.2.1 c.2.2.1 a := by
  obtain ⟨n₁, A₁, n₂, A₂, K⟩ := i
  obtain ⟨M₁, M₂, S, x₁, D, x₂, T⟩ := c
  obtain ⟨hN₁, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA₁, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hN₂, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hA₂, -⟩ := decode_pair_fields hx₃
  obtain ⟨hM₁, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hM₂, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hS, -⟩ := decode_pair_fields hw₂
  obtain ⟨hp₁, hp₂⟩ := decode_pair_fields hp
  simp only [pairOkRaw, pairOk, firstFrame_delimit, afterFrame_delimit, anyF_natEq hM₁,
    anyF_natEq hM₂, allF_sepRaw hM₁ hA₁, allF_sepRaw hM₂ hA₂, allF_validRaw hA₁ hA₂ hS hp,
    Option.some.inj hN₁, Option.some.inj hN₂, Option.some.inj hp₁, Option.some.inj hp₂]

/-- Appending the frame of the empty payload to a raw list of numbers appends `0`. -/
private theorem decode_append_zero {D : List Bool} {Ds : List ℕ} (h : bitDecode D = some Ds) :
    bitDecode (D ++ delimit []) = some (Ds ++ [0]) := by
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at h ⊢
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps]
  have he : (ps.map delimit).flatten ++ delimit [] = ((ps ++ [[]]).map delimit).flatten := by
    simp
  rw [he, undelimitBlocks_flatten_delimit]
  simp
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : MaximumSubgraphMatchingInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  have hpair := fun (p : List Bool) (a : ℕ × ℕ) (hp : bitDecode p = some a) =>
    pairOkRaw_eq hx hw hp
  obtain ⟨n₁, A₁, n₂, A₂, K⟩ := i
  obtain ⟨M₁, M₂, S, x₁, D, x₂, T⟩ := c
  obtain ⟨hN₁, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hA₁, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hN₂, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hA₂, hK⟩ := decode_pair_fields hx₃
  obtain ⟨hM₁, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hM₂, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hS, hw₃⟩ := decode_pair_fields hw₂
  obtain ⟨hX₁, hw₄⟩ := decode_pair_fields hw₃
  obtain ⟨hD, hw₅⟩ := decode_pair_fields hw₄
  obtain ⟨hX₂, hT⟩ := decode_pair_fields hw₅
  have hX₁l : bitDecode (α := List ℕ) (delimit (firstFrame (afterFrame (afterFrame
      (afterFrame w))))) = some [x₁] := by
    rw [← List.append_nil (delimit _), Cslib.Complexity.PolynomialEncoding.decode_list_delimit,
      hX₁]
    rfl
  have hX₂l : bitDecode (α := List ℕ) (delimit (firstFrame (afterFrame (afterFrame (afterFrame
      (afterFrame (afterFrame w))))))) = some [x₂] := by
    rw [← List.append_nil (delimit _), Cslib.Complexity.PolynomialEncoding.decode_list_delimit,
      hX₂]
    rfl
  have hXD : bitDecode (α := List ℕ) (delimit (firstFrame (afterFrame (afterFrame
      (afterFrame w)))) ++ firstFrame (afterFrame (afterFrame (afterFrame (afterFrame w))))) =
      some (x₁ :: D) := by
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_delimit, hX₁, hD]
    rfl
  have hK' : (!(afterFrame (afterFrame (afterFrame (afterFrame x)))).isEmpty) =
      decide (0 < K) := by
    rw [← Option.some.inj hK, Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_iff, Nat.pos_iff_ne_zero, ne_eq, ne_eq, decodeNat_eq_zero_iff]
  rw [checkRaw, check, countCheck_pairCodes hA₁, countCheck_pairCodes hA₂, countCheck_pairCodes hS,
    allF_decode hA₁ (fun e a he => arcOkRaw_eq _ hM₁ he),
    allF_decode hA₂ (fun e a he => arcOkRaw_eq _ hM₂ he), hK',
    allF_decode hS (fun p a hp => hpair p a hp), countSumRaw_eq hM₁ hX₁l,
    countSumRaw_eq hM₂ hX₂l,
    all2_decode hXD (decode_append_zero hD) (fun a b u v ha hb => by
      rw [decodeNat_scan_dblStep, Option.some.inj ha, Option.some.inj hb]),
    countSumRaw_eq hS hXD, normalizeNat_eq_encode_decode, Option.some.inj hN₁,
    Option.some.inj hN₂, Option.some.inj hX₂, Option.some.inj hT, Option.some.inj hK]
  simp [chainOk, pick]

/-! ### The raw check is polynomial-time -/

private theorem polyCountSumRaw {t L R m : List Bool → List Bool} (ht : IsPolyTime t)
    (hL : IsPolyTime L) (hR : IsPolyTime R) (hm : IsPolyTime m) :
    IsPolyTime fun s => countSumRaw (t s) (L s) (R s) (m s) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinst : IsPolyTime fun s =>
      delimit (normalizeNat (t s)) ++ (marks (delimit [true]) (L s) ++ natCodes (R s)) :=
    polyPack (ht.comp hn) (polyAppend (hL.comp (polyBlocks _ _ _)) (hR.comp (polyFrameMap _ _ _)))
  have hmask : IsPolyTime fun s => marks [true] (L s) ++ m s :=
    polyAppend (hL.comp (polyBlocks _ _ _)) hm
  exact (polyPair hinst hmask).comp Cslib.Complexity.Karp.isPolyTime_ssCheck

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hEq : IsPolyTime fun s => decide (decodeNat (afterFrame s) = decodeNat (firstFrame s)) :=
    polyNatEq hA hF
  have hPair : IsPolyTime fun s => pairEqRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA))
  have hArc : IsPolyTime fun s => arcOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (hA.comp hF) (hF.comp hF)) (polyNatLt (hA.comp hA) (hF.comp hF)))
      (polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))))
      (combine Bool.or (polyAnyF hEq (hA.comp hF) (hF.comp hA))
        (polyAnyF hEq (hA.comp hA) (hF.comp hA)))
  have hSep : IsPolyTime fun s => sepRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and
      (combine Bool.or (polyNotB (polyNatEq (hA.comp hF) (hF.comp hA)))
        (polyAnyF hEq (hA.comp hA) (hF.comp hF)))
      (combine Bool.or (polyNotB (polyNatEq (hA.comp hA) (hF.comp hA)))
        (polyAnyF hEq (hA.comp hF) (hF.comp hF)))
  have hValid : IsPolyTime fun s => validRaw (firstFrame s) (afterFrame s) :=
    combine (· == ·)
      (polyAnyF hPair (polyPack (((hF.comp hA).comp hA).comp hF) (hA.comp hF)) (hF.comp hF))
      (polyAnyF hPair (polyPack (((hF.comp hA).comp hA).comp hA) (hA.comp hA))
        ((hF.comp hA).comp hF))
  -- In `pairOkRaw c p`, `c = firstFrame s` holds the instance and the certificate.
  have hx := hF.comp hF
  have hw := hF.comp hA
  have hPairOk : IsPolyTime fun s => pairOkRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt (hA.comp hF) (hx.comp hF))
      (polyNatLt (hA.comp hA) (((hx.comp hA).comp hA).comp hF)))
      (combine Bool.or (polyAnyF hEq (hA.comp hF) (hw.comp hF))
        (polyAnyF hEq (hA.comp hA) ((hw.comp hA).comp hF))))
      (polyAllF hSep (polyPack (hw.comp hF) (hA.comp hF)) ((hx.comp hA).comp hF)))
      (polyAllF hSep (polyPack ((hw.comp hA).comp hF) (hA.comp hA))
        ((((hx.comp hA).comp hA).comp hA).comp hF)))
      (polyAllF hValid (polyPack ((hx.comp hA).comp hF)
        (polyPack ((((hx.comp hA).comp hA).comp hA).comp hF) hA))
        (((hw.comp hA).comp hA).comp hF))
  have hDbl : IsPolyTime fun s =>
      (fun (_ a b : List Bool) =>
        !decide (decodeNat (scan dblStep (fun _ => []) false a) < decodeNat b))
        (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNotB (polyNatLt ((hA.comp hF).comp (polyScan _ _ _)) (hA.comp hA))
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hConst := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hCount {f : List Bool → List Bool} (hf : IsPolyTime f) :
      IsPolyTime fun s => countCheck false (pairCodes (f s)) [true, true] :=
    (polyPair (hf.comp (polyFrameMap _ _ _)) (hConst [true, true])).comp
      (isPolyTime_countCheck false)
  -- The fields of the instance and of the certificate.
  have hN₁ := hX.comp hF
  have hA₁ := (hX.comp hA).comp hF
  have hN₂ := ((hX.comp hA).comp hA).comp hF
  have hA₂ := (((hX.comp hA).comp hA).comp hA).comp hF
  have hK := (((hX.comp hA).comp hA).comp hA).comp hA
  have hM₁ := hW.comp hF
  have hM₂ := (hW.comp hA).comp hF
  have hS := ((hW.comp hA).comp hA).comp hF
  have hx₁ := (((hW.comp hA).comp hA).comp hA).comp hF
  have hD := ((((hW.comp hA).comp hA).comp hA).comp hA).comp hF
  have hx₂ := (((((hW.comp hA).comp hA).comp hA).comp hA).comp hA).comp hF
  have hT := (((((hW.comp hA).comp hA).comp hA).comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hCount hA₁) (polyAllF hArc (polyPack hN₁ hM₁) hA₁)) (hCount hA₂))
    (polyAllF hArc (polyPack hN₂ hM₂) hA₂)) (polyNotB (hK.comp polyIsEmpty))) (hCount hS))
    (polyAllF hPairOk (polyPack hX hW) hS))
    (polyCountSumRaw hN₁ hM₁ (hx₁.comp polyDelimit) (hConst [true])))
    (polyCountSumRaw hN₂ hM₂ (hx₂.comp polyDelimit) (hConst [true])))
    (polyAll2 hDbl (hConst []) (polyPack hx₁ hD) (polyAppend hD (hConst (delimit [])))))
    (polyCountSumRaw hT hS (polyPack hx₁ hD) (hx₂.comp hn))) (polyNotB (polyNatLt hT hK))

/-! ### The certificate is short -/

/-- A list without repeated entries whose entries are endpoints of arcs of `A` has at most `2 |A|`
entries. -/
private theorem length_le_of_endpoints {A : List (ℕ × ℕ)} {M : List ℕ} (hM : M.Nodup)
    (h : ∀ v ∈ M, ∃ e ∈ A, e.1 = v ∨ e.2 = v) : M.length ≤ 2 * A.length := by
  have hsub : M ⊆ A.map Prod.fst ++ A.map Prod.snd := by
    intro v hv
    obtain ⟨e, he, h | h⟩ := h v hv
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, h⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, h⟩)
  have := (hM.subperm hsub).length_le
  simp only [List.length_append, List.length_map] at this
  omega

/-- A list of pairs without repeated entries whose components are endpoints of arcs of `A₁` and
`A₂` has at most `4 |A₁| |A₂|` entries. -/
private theorem length_le_of_endpoint_pairs {A₁ A₂ : List (ℕ × ℕ)} {S : List (ℕ × ℕ)}
    (hS : S.Nodup)
    (h : ∀ p ∈ S, (∃ e ∈ A₁, e.1 = p.1 ∨ e.2 = p.1) ∧ ∃ e ∈ A₂, e.1 = p.2 ∨ e.2 = p.2) :
    S.length ≤ 4 * (A₁.length * A₂.length) := by
  classical
  let E₁ := A₁.map Prod.fst ++ A₁.map Prod.snd
  let E₂ := A₂.map Prod.fst ++ A₂.map Prod.snd
  have hsub : S.toFinset ⊆ E₁.toFinset ×ˢ E₂.toFinset := by
    intro p hp
    obtain ⟨⟨e, he, h₁⟩, e', he', h₂⟩ := h p (List.mem_toFinset.mp hp)
    simp only [Finset.mem_product, List.mem_toFinset, E₁, E₂, List.mem_append, List.mem_map]
    exact ⟨h₁.elim (fun h => Or.inl ⟨e, he, h⟩) (fun h => Or.inr ⟨e, he, h⟩),
      h₂.elim (fun h => Or.inl ⟨e', he', h⟩) (fun h => Or.inr ⟨e', he', h⟩)⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_product, List.toFinset_card_of_nodup hS] at h1
  have h2 := List.toFinset_card_le E₁
  have h3 := List.toFinset_card_le E₂
  simp only [E₁, E₂, List.length_append, List.length_map] at h2 h3
  calc S.length ≤ E₁.toFinset.card * E₂.toFinset.card := h1
    _ ≤ (A₁.length + A₁.length) * (A₂.length + A₂.length) := Nat.mul_le_mul h2 h3
    _ = 4 * (A₁.length * A₂.length) := by ring

/-- **The certificate is short.** On an encoding `x` of a well-formed instance, a certificate of
the shape that `check_complete` gives has at most `100 (|x| + 1)³` bits. -/
private theorem length_certificate_le {x : List Bool} {i : MaximumSubgraphMatchingInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : WellFormed i)
    (hM₁ : c.1.Nodup ∧ ∀ v ∈ c.1, ∃ e ∈ i.2.1, e.1 = v ∨ e.2 = v)
    (hM₂ : c.2.1.Nodup ∧ ∀ v ∈ c.2.1, ∃ e ∈ i.2.2.2.1, e.1 = v ∨ e.2 = v)
    (hS : c.2.2.1.Nodup ∧ ∀ p ∈ c.2.2.1,
      (∃ e ∈ i.2.1, e.1 = p.1 ∨ e.2 = p.1) ∧ ∃ e ∈ i.2.2.2.1, e.1 = p.2 ∨ e.2 = p.2)
    (hx₁ : c.2.2.2.1 ≤ i.1) (hx₂ : c.2.2.2.2.2.1 ≤ i.2.2.1)
    (hD : c.2.2.2.2.1 = doubles c.2.2.2.1 (encodeNat c.2.2.2.2.2.1).length)
    (hT : c.2.2.2.2.2.2 = c.2.2.1.length + c.2.2.2.1 * c.2.2.2.2.2.1) :
    (bitEncode c).length ≤ 100 * (x.length + 1) ^ 3 := by
  obtain ⟨n₁, A₁, n₂, A₂, K⟩ := i
  obtain ⟨M₁, M₂, S, x₁, D, x₂, T⟩ := c
  obtain ⟨⟨-, harc₁⟩, ⟨-, harc₂⟩, -⟩ := hw
  dsimp only at hM₁ hM₂ hS hx₁ hx₂ hD hT harc₁ harc₂
  obtain ⟨Np, r₁, rfl, hNp, hr₁⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨Ap, r₂, rfl, hAp, hr₂⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₁
  obtain ⟨Np', r₃, rfl, hNp', hr₃⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₂
  obtain ⟨Ap', Kp, rfl, hAp', -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr₃
  -- Sizes in terms of `L = |x|`.
  set L := (delimit Np ++ (delimit Ap ++ (delimit Np' ++ (delimit Ap' ++ Kp)))).length with hL
  have hLx : 2 * Np.length + 2 * Ap.length + 2 * Np'.length + 2 * Ap'.length + 4 ≤ L := by
    simp only [hL, List.length_append, length_delimit]
    omega
  have hs₁ : n₁.size ≤ L + 1 := by
    have := size_decodeNat_le Np
    rw [Option.some.inj hNp] at this
    omega
  have hs₂ : n₂.size ≤ L + 1 := by
    have := size_decodeNat_le Np'
    rw [Option.some.inj hNp'] at this
    omega
  have ha₁ : A₁.length ≤ L := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hAp
    omega
  have ha₂ : A₂.length ≤ L := by
    have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hAp'
    omega
  -- The vertices of the certificate.
  have hm₁ : M₁.length ≤ 2 * L := (length_le_of_endpoints hM₁.1 hM₁.2).trans (by omega)
  have hm₂ : M₂.length ≤ 2 * L := (length_le_of_endpoints hM₂.1 hM₂.2).trans (by omega)
  have hsl : S.length ≤ 4 * (L * L) :=
    (length_le_of_endpoint_pairs hS.1 hS.2).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha₁ ha₂))
  have hv₁ : ∀ v ∈ M₁, v.size ≤ L + 1 := by
    intro v hv
    obtain ⟨e, he, h | h⟩ := hM₁.2 v hv
    · exact (Nat.size_le_size (h ▸ (harc₁ e he).1).le).trans hs₁
    · exact (Nat.size_le_size (h ▸ (harc₁ e he).2.1).le).trans hs₁
  have hv₂ : ∀ v ∈ M₂, v.size ≤ L + 1 := by
    intro v hv
    obtain ⟨e, he, h | h⟩ := hM₂.2 v hv
    · exact (Nat.size_le_size (h ▸ (harc₂ e he).1).le).trans hs₂
    · exact (Nat.size_le_size (h ▸ (harc₂ e he).2.1).le).trans hs₂
  have hvS : ∀ p ∈ S, p.1.size ≤ L + 1 ∧ p.2.size ≤ L + 1 := by
    intro p hp
    obtain ⟨⟨e, he, h₁⟩, e', he', h₂⟩ := hS.2 p hp
    refine ⟨?_, ?_⟩
    · rcases h₁ with h | h
      · exact (Nat.size_le_size (h ▸ (harc₁ e he).1).le).trans hs₁
      · exact (Nat.size_le_size (h ▸ (harc₁ e he).2.1).le).trans hs₁
    · rcases h₂ with h | h
      · exact (Nat.size_le_size (h ▸ (harc₂ e' he').1).le).trans hs₂
      · exact (Nat.size_le_size (h ▸ (harc₂ e' he').2.1).le).trans hs₂
  have hk : (encodeNat x₂).length ≤ L + 1 := by
    rw [BinaryNatEncoding.length_encodeNat]
    exact (Nat.size_le_size hx₂).trans hs₂
  have hvD : ∀ d ∈ D, d.size ≤ 2 * L + 2 := by
    intro d hd
    rw [hD, doubles] at hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hd
    have hj' := List.mem_range.mp hj
    rw [Nat.size_le]
    have h1 : x₁ < 2 ^ (L + 1) :=
      (Nat.lt_size_self x₁).trans_le (Nat.pow_le_pow_right (by norm_num)
        ((Nat.size_le_size hx₁).trans hs₁))
    have h2 : 2 ^ (j + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc x₁ * 2 ^ (j + 1) < 2 ^ (L + 1) * 2 ^ (L + 1) :=
          Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
      _ = 2 ^ (2 * L + 2) := by rw [← pow_add]; ring_nf
  have hdl : D.length ≤ L + 1 := by
    rw [hD, doubles, List.length_map, List.length_range]
    exact hk
  have hT' : T.size ≤ 4 * L + 5 := by
    rw [Nat.size_le, hT]
    have h1 : x₁ < 2 ^ (L + 1) :=
      (Nat.lt_size_self x₁).trans_le (Nat.pow_le_pow_right (by norm_num)
        ((Nat.size_le_size hx₁).trans hs₁))
    have h2 : x₂ < 2 ^ (L + 1) :=
      (Nat.lt_size_self x₂).trans_le (Nat.pow_le_pow_right (by norm_num)
        ((Nat.size_le_size hx₂).trans hs₂))
    have h3 : L < 2 ^ L := Nat.lt_two_pow_self
    have h4 : x₁ * x₂ < 2 ^ (2 * L + 2) := by
      calc x₁ * x₂ < 2 ^ (L + 1) * 2 ^ (L + 1) := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (2 * L + 2) := by rw [← pow_add]; ring_nf
    have h5 : 4 * (L * L) < 2 ^ (2 * L + 2) := by
      have : L * L < 2 ^ L * 2 ^ L := Nat.mul_lt_mul'' h3 h3
      calc 4 * (L * L) < 4 * (2 ^ L * 2 ^ L) := by omega
        _ = 2 ^ (2 * L + 2) := by rw [← pow_add]; ring
    have h6 : 2 ^ (2 * L + 2) + 2 ^ (2 * L + 2) ≤ 2 ^ (4 * L + 5) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- The encodings of the components.
  have e₁ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le M₁ (L + 1) hv₁
  have e₂ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le M₂ (L + 1) hv₂
  have e₃ := length_encode_pairs_le S (L + 1) (L + 1) hvS
  have e₄ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le D (2 * L + 2) hvD
  have e₅ : (bitEncode x₁).length ≤ L + 1 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size hx₁).trans hs₁
  have e₆ : (bitEncode x₂).length ≤ L + 1 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size hx₂).trans hs₂
  have e₇ : (bitEncode T).length ≤ 4 * L + 5 := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact hT'
  have he : bitEncode (M₁, M₂, S, x₁, D, x₂, T) = delimit (bitEncode M₁) ++ (delimit
      (bitEncode M₂) ++ (delimit (bitEncode S) ++ (delimit (bitEncode x₁) ++ (delimit
      (bitEncode D) ++ (delimit (bitEncode x₂) ++ bitEncode T))))) := rfl
  rw [he]
  simp only [List.length_append, length_delimit]
  have f₁ : M₁.length * (2 * (L + 1) + 1) ≤ 2 * L * (2 * L + 3) :=
    (Nat.mul_le_mul_right _ hm₁).trans (by ring_nf; omega)
  have f₂ : M₂.length * (2 * (L + 1) + 1) ≤ 2 * L * (2 * L + 3) :=
    (Nat.mul_le_mul_right _ hm₂).trans (by ring_nf; omega)
  have f₃ : S.length * (4 * (L + 1) + 2 * (L + 1) + 3) ≤ 4 * (L * L) * (6 * L + 9) :=
    (Nat.mul_le_mul_right _ hsl).trans (by ring_nf; omega)
  have f₄ : D.length * (2 * (2 * L + 2) + 1) ≤ (L + 1) * (4 * L + 5) :=
    (Nat.mul_le_mul_right _ hdl).trans (by ring_nf; omega)
  nlinarith [f₁, f₂, f₃, f₄, e₁, e₂, e₃, e₄, e₅, e₆, e₇]

/-- **MAXIMUM SUBGRAPH MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumSubgraphMatching_mem_NP :
    maximumSubgraphMatchingDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 3, verify checkRaw, polyVerify polyCheckRaw,
    fun x => ?_⟩
  cases hx : bitDecode (α := MaximumSubgraphMatchingInstance) x with
  | none =>
    simp [maximumSubgraphMatchingDec, hx, verify_of_decode_none_left checkRaw hx]
  | some i =>
    simp only [maximumSubgraphMatchingDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hM₁, hM₂, hS, hx₁, hx₂, hD, hT⟩ := check_complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using length_certificate_le hx hw hM₁ hM₂ hS hx₁ hx₂ hD hT
      · rw [verify_of_decode checkRaw hx (bitDecode_bitEncode _), checkRaw_eq hx
          (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right checkRaw hw] at hv
      | some c =>
        rw [verify_of_decode checkRaw hx hw, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MaximumSubgraphMatching
