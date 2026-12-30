/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaxNTimesCoverageDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MAXIMUM n-TIMES COVERAGE belongs to NP

A certificate for an instance `(n, R, w, k, τ)` is a tuple `(M, C, J, Cols, Ts, V, W)`: a mask
`M` over the rows and the number `C` of rows it chooses; a list `J` of elements; for each element
`j` of `J` its column `R[·][j]` in `Cols`, the number of times the chosen rows cover it in `Ts`,
and its weight `w[j]` in `V`; and the total `W` of `V`. `check` asks that every row has one entry
per weight, that the mask has one bit per row and chooses `C ≤ k` rows, that the elements of `J`
are distinct and below the number of weights, that `Cols`, `Ts` and `V` hold what they should for
each of them, that each is covered at least `n` times, and that `τ ≤ W`.

* `check_sound`: if `check` accepts, the rows chosen by the mask form a sublist of at most `k`
  rows. They cover every element of `J` at least `n` times. Since these elements are distinct,
  the total weight covered at least `n` times is at least `W ≥ τ`.
* `check_complete`: for a well-formed instance and a mask with one bit per row choosing at most
  `k` rows that cover weight at least `τ` at least `n` times, `certOf` passes with `J` the list
  of all elements covered at least `n` times in increasing order. Every sublist can be selected
  by a mask with one bit per row (`exists_select`).
* `maxNTimesCoverage_mem_NP`: both `check` and the construction of this witness from the instance
  and mask are polynomial-time. The mask used in completeness encodes to three bits per row, so
  a yes-instance has an accepted certificate of polynomial encoded length.

The mask construction in `exists_select` is adapted from
`Cslib.Complexity.Karp.SSVerify.exists_pick`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaxNTimesCoverage

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Rows chosen by a mask -/

/-- The entries of `l` whose bit in `w` is true, in order; missing bits count as false. -/
private def select {α : Type} (l : List α) (w : List Bool) : List α :=
  ((l.zip w).filter (·.2)).map Prod.fst

private theorem select_sublist {α : Type} {l : List α} {w : List Bool} (h : w.length = l.length) :
    (select l w).Sublist l := by
  have hs := (List.filter_sublist (l := l.zip w) (p := Prod.snd)).map Prod.fst
  rwa [List.map_fst_zip h.ge] at hs

-- Every sublist is chosen by a mask as long as the list.
private theorem exists_select {α : Type} {s l : List α} (h : s.Sublist l) :
    ∃ w : List Bool, w.length = l.length ∧ select l w = s := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl⟩
  | cons a _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    exact ⟨false :: w, by simp [hw], hs⟩
  | cons_cons a _ ih =>
    obtain ⟨w, hw, hs⟩ := ih
    exact ⟨true :: w, by simp [hw], congrArg (a :: ·) hs⟩

/-! ### The check on decoded instances -/

/-- A certificate: the mask `M` of the chosen rows and their number `C`; distinct elements `J`
covered at least `n` times; for each of them its column `Cols` in the rows, the number `Ts` of
times the chosen rows cover it and its weight `V`; and the total weight `W` of `J`. -/
private abbrev Certificate :=
  List Bool × ℕ × List ℕ × List (List ℕ) × List ℕ × List ℕ × ℕ

private def coveredIndices (i : Instance) (M : List Bool) : List ℕ :=
  let sub := select i.2.1 M
  (List.range i.2.2.1.length).filter fun e => i.1 ≤ (sub.map fun row => row.getD e 0).sum

private theorem coveredWeight_eq (i : Instance) (M : List Bool) :
    coveredWeight i.1 (select i.2.1 M) i.2.2.1 =
      ((coveredIndices i M).map fun e => i.2.2.1.getD e 0).sum := by
  rw [List.sum_eq_foldr, List.foldr_map]
  rfl

-- Recompute the auxiliary fields from the proposed mask and list of elements.
private def certOf (i : Instance) (M : List Bool) (J : List ℕ) : Certificate :=
  let sub := select i.2.1 M
  let V := J.map fun j => i.2.2.1.getD j 0
  (M, sub.length, J, J.map (fun j => i.2.1.map fun row => row.getD j 0),
    J.map (fun j => (sub.map fun row => row.getD j 0).sum), V, V.sum)

private def check (i : Instance) (c : Certificate) : Bool :=
  let J := c.2.2.1
  let covered := coveredIndices i c.1
  i.2.1.all (fun row => decide (row.length = i.2.2.1.length)) &&
    decide (c.1.length = i.2.1.length) &&
    (c == certOf i c.1 J) &&
    decide (c.2.1 ≤ i.2.2.2.1) &&
    decide J.Nodup &&
    J.all (fun j => decide (j ∈ covered)) &&
    decide (i.2.2.2.2 ≤ c.2.2.2.2.2.2)

/-- **Soundness.** A passing certificate gives a well-formed instance with at most `k` rows that
cover weight at least `τ` at least `n` times. -/
private theorem check_sound {i : Instance} {c : Certificate} (h : check i c = true) :
    WellFormed i ∧ Feasible i := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hwf, hM⟩, hc⟩, hk⟩, hnd⟩, hsub⟩, hτ⟩ := h
  rw [hc] at hk hτ
  refine ⟨hwf, select i.2.1 c.1, select_sublist hM, hk, ?_⟩
  obtain ⟨l, hperm, hsl⟩ := hnd.subperm (show c.2.2.1 ⊆ coveredIndices i c.1 from hsub)
  rw [coveredWeight_eq]
  calc i.2.2.2.2 ≤ (c.2.2.1.map fun j => i.2.2.1.getD j 0).sum := hτ
    _ = (l.map fun j => i.2.2.1.getD j 0).sum := (hperm.map _).sum_eq.symm
    _ ≤ _ := (hsl.map _).sum_le_sum fun _ _ => Nat.zero_le _

/-- **Completeness.** For a well-formed instance, a mask with one bit per row choosing at most `k`
rows that cover weight at least `τ` at least `n` times gives a passing certificate. -/
private theorem check_complete {i : Instance} (hw : WellFormed i) {M : List Bool}
    (hM : M.length = i.2.1.length) (hk : (select i.2.1 M).length ≤ i.2.2.2.1)
    (hτ : i.2.2.2.2 ≤ coveredWeight i.1 (select i.2.1 M) i.2.2.1) :
    check i (certOf i M (coveredIndices i M)) = true := by
  rw [coveredWeight_eq] at hτ
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨hw, hM⟩, rfl⟩, hk⟩, List.nodup_range.filter _⟩, fun _ hj => hj⟩, hτ⟩

/-! ### Polynomial time and membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem polyCheck : PolyRaw (fun z : Instance × Certificate => check z.1 z.2) := by
  classical
  simp only [check, certOf, coveredIndices, select, ← List.dedup_eq_self, beq_eq_decide]
  fun_prop

private theorem polyCertOf : PolyRaw (fun z : Instance × List Bool =>
    certOf z.1 z.2 (coveredIndices z.1 z.2)) := by
  simp only [certOf, coveredIndices, select]
  fun_prop

/-- **MAXIMUM n-TIMES COVERAGE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maxNTimesCoverage_mem_NP :
    maxNTimesCoverageDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  have hI : PolyCanonical Instance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hc)
      (polyCanonical_prod hc (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
  have hI' : PolyDecodable Instance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hd)
      (polyDecodable_prod hd (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hC : PolyCanonical Certificate :=
    polyCanonical_prod (polyCanonical_list polyCanonical_bool) (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod hc (polyCanonical_prod (polyCanonical_list hc)
        (polyCanonical_prod hc (polyCanonical_prod hc polyCanonical_nat)))))
  have hC' : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool) (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hd (polyDecodable_prod (polyDecodable_list hd)
        (polyDecodable_prod hd (polyDecodable_prod hd polyDecodable_nat)))))
  -- The input to the witness construction is the instance paired with a row-length mask.
  obtain ⟨q, hq⟩ := polyCertOf.length_bound
  refine mem_NP_of_polyRaw hI hI' hC hC' (P := fun i => WellFormed i ∧ Feasible i)
    ?_ polyCheck (fun _ _ => check_sound) (q.comp (Polynomial.C 4 * Polynomial.X)) ?_
  · intro x
    cases hx : bitDecode (α := Instance) x <;> simp [maxNTimesCoverageDec, hx]
  · rintro i ⟨hw, sub, hsub, hk, hτ⟩
    obtain ⟨M, hM, rfl⟩ := exists_select hsub
    refine ⟨_, check_complete hw hM hk hτ, (hq (i, M)).trans ?_⟩
    rw [Polynomial.eval_comp]
    apply TM2Composition.eval_mono
    have hrows := PolyRaw.length_le_encode_list i.2.1
    simp only [PolyRaw.length_encode_prod, length_bitEncode_bits, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega

end MetaMathlibExt.Complexity.NPComplete.MaxNTimesCoverage
