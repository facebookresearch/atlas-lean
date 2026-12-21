/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IntersectionPatternDiagonalThreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# INTERSECTION PATTERN with all diagonal entries 3 belongs to NP

A certificate for an `n × n` matrix `A` is a list `S` of triples of natural numbers, one for each
row: the triple `(x, y, z)` of row `i` lists the set `Cᵢ = {x, y, z}`. The check `check A S` asks
that the entries of each triple are pairwise distinct, that `A` has one row for each triple and
each row one entry for each triple, and that every entry `a_ij` is the number of entries of the
`i`-th triple that are entries of the `j`-th triple. Since the entries of the `i`-th triple are
distinct, that number is `|Cᵢ ∩ Cⱼ|`; for `j = i` it is `3`, so the check also gives `a_ii = 3`.
The number counts three membership tests, and the raw check compares it with `a_ij` by a case
analysis on their outcomes. The last section adapts the verifier, its decoding lemma and its
polynomial-time proof from `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.

* `check_sound`, `exists_certificate`: a passing certificate gives a well-formed instance whose
  pattern the sets of the triples realize, and a well-formed instance with a realizing family
  passes a certificate. That certificate lists each set of the family after relabelling the union
  of the sets by the positions of its elements in a list, so its numbers are below `3n`, and it has
  at most `|x| (30 |x| + 5)` bits on an encoding `x` (`length_encode_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `intersectionPatternDiagonalThree_mem_NP`: INTERSECTION PATTERN with all diagonal entries 3
  belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntersectionPatternDiagonalThree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.IntersectionPattern
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate: for each row of the matrix, a triple listing the set of that row. -/
private abbrev Certificate := List (ℕ × ℕ × ℕ)

/-- The set `{x, y, z}` of the entries of a triple `(x, y, z)`. -/
private def tripleSet (t : ℕ × ℕ × ℕ) : Finset ℕ := {t.1, t.2.1, t.2.2}

/-- The entries of a triple are pairwise distinct. -/
private def tripleOk (t : ℕ × ℕ × ℕ) : Bool :=
  !decide (t.1 = t.2.1) && !decide (t.1 = t.2.2) && !decide (t.2.1 = t.2.2)

/-- The number of entries of the triple `t` that are entries of the triple `u`, counted with
multiplicity in `t`. -/
private def commonCount (t u : ℕ × ℕ × ℕ) : ℕ :=
  (decide (t.1 ∈ tripleSet u)).toNat + (decide (t.2.1 ∈ tripleSet u)).toNat +
    (decide (t.2.2 ∈ tripleSet u)).toNat

/-- An entry `a` of the row with triple `t`, in the column with triple `u`. -/
private def entryOk (t : ℕ × ℕ × ℕ) (a : ℕ) (u : ℕ × ℕ × ℕ) : Bool :=
  decide (a = commonCount t u)

/-- A row `r` with triple `t`: it has one entry for each triple of `S`, and each entry passes
`entryOk` with the triple of its column. -/
private def rowOk (S : Certificate) (r : List ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (r.length = S.length) && (r.zip S).all fun q => entryOk t q.1 q.2

/-- The check of a certificate against a decoded instance. -/
private def check (A : IntersectionPatternInstance) (S : Certificate) : Bool :=
  S.all tripleOk && (decide (A.length = S.length) && (A.zip S).all fun p => rowOk S p.1 p.2)

/-- For a triple `t` of pairwise distinct numbers, `commonCount t u` is the number of common
elements of the two sets. -/
private theorem card_inter_tripleSet {t : ℕ × ℕ × ℕ} (ht : tripleOk t = true)
    (u : ℕ × ℕ × ℕ) : (tripleSet t ∩ tripleSet u).card = commonCount t u := by
  obtain ⟨x, y, z⟩ := t
  simp only [tripleOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
  obtain ⟨⟨hxy, hxz⟩, hyz⟩ := ht
  have key (T : Finset ℕ) : (({x, y, z} : Finset ℕ) ∩ T).card =
      (decide (x ∈ T)).toNat + (decide (y ∈ T)).toNat + (decide (z ∈ T)).toNat := by
    rw [← Finset.filter_mem_eq_inter, Finset.card_filter, Finset.sum_insert (by simp [hxy, hxz]),
      Finset.sum_pair hyz]
    by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> by_cases hz : z ∈ T <;> simp [hx, hy, hz]
  exact key _

/-- **Soundness.** A passing certificate gives a well-formed instance whose pattern the sets of the
triples realize. -/
private theorem check_sound {A : IntersectionPatternInstance} {S : Certificate}
    (h : check A S = true) : WellFormed A ∧ IntersectionPatternFeasible A := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hS, hlen, hrows⟩ := h
  have hrow : List.Forall₂ (fun r t => rowOk S r t = true) A S :=
    List.forall₂_iff_zip.mpr ⟨hlen, fun hp => hrows _ hp⟩
  -- Row `i` has one entry for each row, and its entry in column `j` is `commonCount` of the
  -- triples of rows `i` and `j`.
  have hentry : ∀ (i : ℕ) (hi : i < A.length), A[i].length = A.length ∧
      ∀ (j : ℕ) (hj : j < A.length), (A[i].getD j 0) =
        commonCount (S[i]'(hlen ▸ hi)) (S[j]'(hlen ▸ hj)) := by
    intro i hi
    have hi' : i < S.length := hlen ▸ hi
    have hr := hrow.get hi hi'
    simp only [List.get_eq_getElem, rowOk, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true] at hr
    obtain ⟨hrl, hes⟩ := hr
    have he : List.Forall₂ (fun a u => entryOk S[i] a u = true) A[i] S :=
      List.forall₂_iff_zip.mpr ⟨hrl, fun hq => hes _ hq⟩
    refine ⟨hrl.trans hlen.symm, fun j hj => ?_⟩
    have hj' : j < A[i].length := by omega
    have hq := he.get hj' (hlen ▸ hj)
    simp only [List.get_eq_getElem, entryOk, decide_eq_true_eq] at hq
    rw [List.getD_eq_getElem _ _ hj']
    exact hq
  have htrip : ∀ (i : ℕ) (hi : i < S.length), tripleOk S[i] = true :=
    fun i hi => hS _ (List.getElem_mem hi)
  refine ⟨⟨fun r hr => ?_, fun i => ?_⟩, fun i => tripleSet (S[i.1]'(hlen ▸ i.2)), fun i j => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    exact (hentry i hi).1
  · rw [List.getD_eq_getElem _ _ i.2, (hentry i i.2).2 i i.2, ← card_inter_tripleSet (htrip _ _),
      Finset.inter_self]
    have ht := htrip i (hlen ▸ i.2)
    generalize S[i.1]'(hlen ▸ i.2) = t at ht ⊢
    obtain ⟨x, y, z⟩ := t
    simp only [tripleOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ht
    exact Finset.card_eq_three.mpr ⟨x, y, z, ht.1.1, ht.1.2, ht.2, rfl⟩
  · rw [List.getD_eq_getElem _ _ i.2, (hentry i i.2).2 j j.2, card_inter_tripleSet (htrip _ _)]

/-- **Completeness.** A well-formed instance with a realizing family passes a certificate with one
triple for each row, whose numbers are below three times the number of rows. -/
private theorem exists_certificate {A : IntersectionPatternInstance} (hw : WellFormed A)
    (hf : IntersectionPatternFeasible A) :
    ∃ S : Certificate, check A S = true ∧ S.length = A.length ∧
      ∀ t ∈ S, t.1 < 3 * A.length ∧ t.2.1 < 3 * A.length ∧ t.2.2 < 3 * A.length := by
  obtain ⟨hsq, hdiag⟩ := hw
  obtain ⟨C, hC⟩ := hf
  -- Every set of the family has three elements.
  have hC3 (i : Fin A.length) : (C i).card = 3 := by
    rw [← Finset.inter_self (C i), hC i i, hdiag i]
  -- Relabel the union `U` of the sets by the positions of its elements in a list.
  let U := Finset.univ.biUnion C
  have hsub (i : Fin A.length) : C i ⊆ U := Finset.subset_biUnion_of_mem C (Finset.mem_univ i)
  have hUcard : U.card ≤ 3 * A.length :=
    Finset.card_biUnion_le.trans (by simp [hC3, mul_comm])
  let f : ℕ → ℕ := fun v => U.toList.idxOf v
  have hinj : Set.InjOn f U := fun v hv _ _ hvw =>
    (List.idxOf_inj (Finset.mem_toList.mpr hv)).mp hvw
  have hlt (v : ℕ) (hv : v ∈ U) : f v < U.card := by
    rw [← Finset.length_toList]
    exact List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hv)
  have hinjOn (s : Finset ℕ) (hs : s ⊆ U) : Set.InjOn f s := hinj.mono (Finset.coe_subset.mpr hs)
  -- One triple for each relabelled set.
  have htrip (i : Fin A.length) :
      ∃ t : ℕ × ℕ × ℕ, tripleOk t = true ∧ tripleSet t = (C i).image f := by
    obtain ⟨a, b, c, hab, hac, hbc, he⟩ := Finset.card_eq_three.mp
      ((Finset.card_image_of_injOn (hinjOn _ (hsub i))).trans (hC3 i))
    exact ⟨(a, b, c), by simp [tripleOk, hab, hac, hbc], by simp [tripleSet, he]⟩
  choose T hT using htrip
  have hcount (i j : Fin A.length) : commonCount (T i) (T j) = (C i ∩ C j).card := by
    rw [← card_inter_tripleSet (hT i).1, (hT i).2, (hT j).2,
      ← Finset.image_inter_of_injOn _ _ (hinj.mono (Set.union_subset
        (Finset.coe_subset.mpr (hsub i)) (Finset.coe_subset.mpr (hsub j)))),
      Finset.card_image_of_injOn (hinjOn _ (Finset.inter_subset_left.trans (hsub i)))]
  refine ⟨List.ofFn T, ?_, List.length_ofFn, fun t ht => ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨fun t ht => ?_, List.length_ofFn.symm, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact (hT i).1
    · have hrow : List.Forall₂ (fun r t => rowOk (List.ofFn T) r t = true) A (List.ofFn T) := by
        refine List.forall₂_iff_get.mpr ⟨List.length_ofFn.symm, fun i hi hi' => ?_⟩
        simp only [List.get_eq_getElem, List.getElem_ofFn, rowOk, Bool.and_eq_true,
          decide_eq_true_eq, List.all_eq_true, List.length_ofFn]
        have hl : A[i].length = A.length := hsq _ (List.getElem_mem hi)
        have he : List.Forall₂ (fun a u => entryOk (T ⟨i, hi⟩) a u = true) A[i]
            (List.ofFn T) := by
          refine List.forall₂_iff_get.mpr ⟨by rw [hl, List.length_ofFn], fun j hj hj' => ?_⟩
          have hj'' : j < A.length := hl ▸ hj
          simp only [List.get_eq_getElem, List.getElem_ofFn, entryOk, decide_eq_true_eq]
          rw [hcount, hC ⟨i, hi⟩ ⟨j, hj''⟩, List.getD_eq_getElem _ _ hi,
            List.getD_eq_getElem _ _ hj]
        exact ⟨hl, fun q hq => (List.forall₂_iff_zip.mp he).2 hq⟩
      exact fun p hp => (List.forall₂_iff_zip.mp hrow).2 hp
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    have hmem (v : ℕ) (hv : v ∈ tripleSet (T i)) : v < 3 * A.length := by
      rw [(hT i).2, Finset.mem_image] at hv
      obtain ⟨w, hw, rfl⟩ := hv
      exact (hlt w (hsub i hw)).trans_le hUcard
    exact ⟨hmem _ (by simp [tripleSet]), hmem _ (by simp [tripleSet]),
      hmem _ (by simp [tripleSet])⟩

/-! ### The check on raw bit strings -/

/-- A triple of pairwise distinct numbers, read on its raw encoding `t`. -/
private def tripleOkRaw (t : List Bool) : Bool :=
  !decide (decodeNat (firstFrame t) = decodeNat (firstFrame (afterFrame t))) &&
    !decide (decodeNat (firstFrame t) = decodeNat (afterFrame (afterFrame t))) &&
    !decide (decodeNat (firstFrame (afterFrame t)) = decodeNat (afterFrame (afterFrame t)))

/-- The number `decodeNat p` is an entry of the triple with raw encoding `u`. -/
private def memRaw (p u : List Bool) : Bool :=
  decide (decodeNat p = decodeNat (firstFrame u)) ||
    decide (decodeNat p = decodeNat (firstFrame (afterFrame u))) ||
    decide (decodeNat p = decodeNat (afterFrame (afterFrame u)))

/-- The number `decodeNat a` is the number of `true` values among `b₁`, `b₂` and `b₃`. -/
private def countIs (b₁ b₂ b₃ : Bool) (a : List Bool) : Bool :=
  decide (decodeNat a = b₁.toNat + b₂.toNat + b₃.toNat)

/-- An entry `a` of the row with raw triple `t`, in the column with raw triple `u`, read on
`delimit t ++ delimit a ++ u`. -/
private def entryOkRaw (t a u : List Bool) : Bool :=
  countIs (memRaw (firstFrame t) u) (memRaw (firstFrame (afterFrame t)) u)
    (memRaw (afterFrame (afterFrame t)) u) a

/-- A row `r` with raw triple `t`, against the raw certificate `w`, read on
`delimit w ++ delimit r ++ t`. -/
private def rowOkRaw (w r t : List Bool) : Bool :=
  all2 entryOkRaw t r w

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF (fun _ t => tripleOkRaw t) [] w && all2 rowOkRaw w x w

/-! ### The raw check reads the decoded instance -/

private theorem tripleOkRaw_eq {t : List Bool} {tr : ℕ × ℕ × ℕ} (ht : bitDecode t = some tr) :
    tripleOkRaw t = tripleOk tr := by
  obtain ⟨a, b, c⟩ := tr
  obtain ⟨ha, hbc⟩ := decode_pair_fields ht
  obtain ⟨hb, hc⟩ := decode_pair_fields hbc
  have ea : decodeNat (firstFrame t) = a := Option.some.inj ha
  have eb : decodeNat (firstFrame (afterFrame t)) = b := Option.some.inj hb
  have ec : decodeNat (afterFrame (afterFrame t)) = c := Option.some.inj hc
  simp only [tripleOkRaw, tripleOk, ea, eb, ec]

private theorem memRaw_eq {p u : List Bool} {v : ℕ} {tu : ℕ × ℕ × ℕ}
    (hp : bitDecode (α := ℕ) p = some v) (hu : bitDecode u = some tu) :
    memRaw p u = decide (v ∈ tripleSet tu) := by
  obtain ⟨a, b, c⟩ := tu
  obtain ⟨ha, hbc⟩ := decode_pair_fields hu
  obtain ⟨hb, hc⟩ := decode_pair_fields hbc
  have ev : decodeNat p = v := Option.some.inj hp
  have ea : decodeNat (firstFrame u) = a := Option.some.inj ha
  have eb : decodeNat (firstFrame (afterFrame u)) = b := Option.some.inj hb
  have ec : decodeNat (afterFrame (afterFrame u)) = c := Option.some.inj hc
  simp [memRaw, tripleSet, ev, ea, eb, ec, Bool.or_assoc]

private theorem entryOkRaw_eq {t a u : List Bool} {tt tu : ℕ × ℕ × ℕ} {v : ℕ}
    (ht : bitDecode t = some tt) (ha : bitDecode (α := ℕ) a = some v)
    (hu : bitDecode u = some tu) : entryOkRaw t a u = entryOk tt v tu := by
  obtain ⟨x, y, z⟩ := tt
  obtain ⟨hx, hyz⟩ := decode_pair_fields ht
  obtain ⟨hy, hz⟩ := decode_pair_fields hyz
  have ev : decodeNat a = v := Option.some.inj ha
  simp only [entryOkRaw, countIs, memRaw_eq hx hu, memRaw_eq hy hu, memRaw_eq hz hu, ev]
  rfl

private theorem rowOkRaw_eq {w r t : List Bool} {S : Certificate} {rr : List ℕ}
    {tt : ℕ × ℕ × ℕ} (hw : bitDecode w = some S) (hr : bitDecode r = some rr)
    (ht : bitDecode t = some tt) : rowOkRaw w r t = rowOk S rr tt :=
  all2_decode hr hw fun _ _ _ _ ha hu => entryOkRaw_eq ht ha hu

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {A : IntersectionPatternInstance}
    {S : Certificate} (hx : bitDecode x = some A) (hw : bitDecode w = some S) :
    checkRaw x w = check A S := by
  simp only [checkRaw, check]
  rw [allF_decode (P := fun _ t => tripleOkRaw t) hw fun _ _ ht => tripleOkRaw_eq ht,
    all2_decode hx hw fun _ _ _ _ hr ht => rowOkRaw_eq hw hr ht]

/-! ### The raw check is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- The three entries of a raw triple.
  have hMem {P U : List Bool → List Bool} (hP : IsPolyTime P) (hU : IsPolyTime U) :
      IsPolyTime fun s => memRaw (P s) (U s) :=
    combine Bool.or (combine Bool.or (polyNatEq hP (hU.comp hF))
      (polyNatEq hP ((hU.comp hA).comp hF))) (polyNatEq hP ((hU.comp hA).comp hA))
  -- The comparison of a number with the count of three tests is a finite case analysis on the
  -- tests, which compares the number with `0`, `1`, `2` or `3`.
  have hCount {g₁ g₂ g₃ : List Bool → Bool} {a : List Bool → List Bool} (h₁ : IsPolyTime g₁)
      (h₂ : IsPolyTime g₂) (h₃ : IsPolyTime g₃) (ha : IsPolyTime a) :
      IsPolyTime fun s => countIs (g₁ s) (g₂ s) (g₃ s) (a s) := by
    have hE (k : ℕ) : IsPolyTime fun s => decide (decodeNat (a s) = k) := by
      simpa only [decode_encodeNat] using
        polyNatEq ha (Cslib.Complexity.isPolyTime_const (α := List Bool) (encodeNat k))
    have h := polyIteB h₁ (polyIteB h₂ (polyIteB h₃ (hE 3) (hE 2)) (polyIteB h₃ (hE 2) (hE 1)))
      (polyIteB h₂ (polyIteB h₃ (hE 2) (hE 1)) (polyIteB h₃ (hE 1) (hE 0)))
    convert h using 2 with s
    cases g₁ s <;> cases g₂ s <;> cases g₃ s <;> simp [countIs]
  have hTriple : IsPolyTime fun s => tripleOkRaw (afterFrame s) :=
    combine Bool.and (combine Bool.and
      (polyNotB (polyNatEq (hA.comp hF) ((hA.comp hA).comp hF)))
      (polyNotB (polyNatEq (hA.comp hF) ((hA.comp hA).comp hA))))
      (polyNotB (polyNatEq ((hA.comp hA).comp hF) ((hA.comp hA).comp hA)))
  have hEntry : IsPolyTime fun s =>
      entryOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    hCount (hMem (hF.comp hF) (hA.comp hA)) (hMem ((hF.comp hA).comp hF) (hA.comp hA))
      (hMem ((hF.comp hA).comp hA) (hA.comp hA)) (hA.comp hF)
  have hRow : IsPolyTime fun s =>
      rowOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyAll2 hEntry (hA.comp hA) (hA.comp hF) hF
  exact combine Bool.and
    (polyAllF (P := fun _ t => tripleOkRaw t) hTriple
      (Cslib.Complexity.isPolyTime_const (α := List Bool) ([] : List Bool)) hW)
    (polyAll2 hRow hW hX hW)

/-! ### The certificate is short -/

/-- A certificate whose numbers are below `m` has at most `10 m + 5` bits for each triple. -/
private theorem length_encode_le (S : Certificate) (m : ℕ)
    (h : ∀ t ∈ S, t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m) :
    (bitEncode S).length ≤ S.length * (10 * m + 5) := by
  have hsize (v : ℕ) (hv : v < m) : v.size ≤ m := Nat.size_le.mpr (hv.trans Nat.lt_two_pow_self)
  -- The frame of one triple.
  have hframe (t : ℕ × ℕ × ℕ) (hm : t.1 < m ∧ t.2.1 < m ∧ t.2.2 < m) :
      (delimit (bitEncode t)).length ≤ 10 * m + 5 := by
    have := hsize _ hm.1
    have := hsize _ hm.2.1
    have := hsize _ hm.2.2
    change (delimit (delimit (bitEncode t.1) ++ (delimit (bitEncode t.2.1) ++
      bitEncode t.2.2))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hsum := List.sum_le_length_nsmul (((S.map bitEncode).map delimit).map List.length)
    (10 * m + 5) (by
      simp only [List.map_map, List.mem_map]
      rintro _ ⟨t, ht, rfl⟩
      exact hframe t (h t ht))
  change ((S.map bitEncode).map delimit).flatten.length ≤ _
  simpa [List.length_flatten] using hsum

/-! ### Helpers adapted from `ConjunctiveBooleanQueryMemNP`

`verify`, `verify_of_decode` and `polyVerify` adapt the private declarations of the same names in
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` to this instance and certificate. -/

-- Adapted from `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := IntersectionPatternInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- Adapted from `verify_of_decode` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem verify_of_decode {x w : List Bool} {A : IntersectionPatternInstance}
    {S : Certificate} (hx : bitDecode x = some A) (hw : bitDecode w = some S) :
    verify (x, w) = check A S := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

-- Adapted from `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable IntersectionPatternInstance :=
    polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-- **INTERSECTION PATTERN with all diagonal entries 3 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem intersectionPatternDiagonalThree_mem_NP :
    intersectionPatternDiagonalThreeDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.X * (Polynomial.C 30 * Polynomial.X + Polynomial.C 5), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := IntersectionPatternInstance) x with
  | none =>
    simp [intersectionPatternDiagonalThreeDec, hx, verify]
  | some A =>
    simp only [intersectionPatternDiagonalThreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨S, hc, hlen, hS⟩ := exists_certificate hw hf
      refine ⟨bitEncode S, ?_, ?_⟩
      · have hb := length_encode_le S _ hS
        have hn := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hx
        rw [hlen] at hb
        simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X]
        exact hb.trans (Nat.mul_le_mul hn (by omega))
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some S =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.IntersectionPatternDiagonalThree
