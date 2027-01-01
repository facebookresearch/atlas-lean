/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumExactCoverDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM EXACT COVER belongs to NP

An instance `(n, C, K)` lists the members of `C` as lists of numbers. The certificate of a set `C'`
of positions in `C` is its mask: one bit per member of `C`, telling whether its position is in
`C'`. The check concatenates the members whose bit is true (`chosen`). It asks that every member of
`C` repeat no number and have its entries below `n`, that the concatenation have exactly `n`
distinct entries, and that its length be at most `K`. As the entries are below `n`, the second
condition says that the members at the positions in `C'` cover `0, …, n - 1`; the length of the
concatenation is the total length of these members.

* `check_iff`: the check accepts a mask exactly when the instance is well-formed and the positions
  whose bit in the mask is true satisfy the two conditions of `MinimumExactCoverFeasible`.
* `polyRaw_check`: the check is polynomial-time on canonical encodings.
* `minimumExactCover_mem_NP`: MINIMUM EXACT COVER belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumExactCover

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (length_bitEncode_bits polyDecodable_bool polyDecodable_list polyDecodable_nat
  polyDecodable_prod)

attribute [local fun_prop] PolyRaw.le

/-- The concatenation of the members of `C` whose bit in the mask `M` is true; a position past the
end of `M` has the bit `false`. -/
private def chosen (C : List (List ℕ)) (M : List Bool) : List ℕ :=
  ((List.range C.length).filter fun j => M.getD j false).flatMap fun j => C.getD j []

/-- The check of a mask `M` against a decoded instance `(n, C, K)`: every member of `C` repeats no
number and has its entries below `n`, and `chosen C M` has `n` distinct entries and length at most
`K`. -/
private def check (z : MinimumExactCoverInstance × List Bool) : Bool :=
  z.1.2.1.all (fun c => decide (c.dedup = c) && c.all fun e => decide (e < z.1.1)) &&
    decide ((chosen z.1.2.1 z.2).dedup.length = z.1.1) &&
    decide ((chosen z.1.2.1 z.2).length ≤ z.1.2.2)

private theorem polyRaw_check : PolyRaw check := by
  unfold check chosen
  fun_prop

/-- The set of the positions in `C` whose bit in the mask `M` is true. -/
private def positions (C : List (List ℕ)) (M : List Bool) : Finset (Fin C.length) :=
  Finset.univ.filter fun j => M.getD j false = true

private theorem mem_chosen {C : List (List ℕ)} {M : List Bool} {x : ℕ} :
    x ∈ chosen C M ↔ ∃ j ∈ positions C M, x ∈ C.get j := by
  simp only [chosen, positions, List.mem_flatMap, List.mem_filter, List.mem_range,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨hj, hM⟩, hx⟩
    exact ⟨⟨j, hj⟩, hM, by simpa [hj] using hx⟩
  · rintro ⟨j, hM, hx⟩
    exact ⟨j, ⟨j.isLt, hM⟩, by simpa using hx⟩

private theorem length_chosen (C : List (List ℕ)) (M : List Bool) :
    (chosen C M).length = ∑ j ∈ positions C M, (C.get j).length := by
  have h : ∑ j ∈ positions C M, (C.get j).length =
      ∑ j ∈ Finset.range C.length, if M.getD j false = true then (C.getD j []).length else 0 := by
    rw [positions, Finset.sum_filter, Finset.sum_range]
    simp
  rw [h, ← Finset.sum_filter, chosen, List.length_flatMap]
  rfl

/-- When every entry of `l` is below `n`, the list `l` has `n` distinct entries exactly when it
contains every number below `n`. -/
private theorem length_dedup_eq_iff {l : List ℕ} {n : ℕ} (hl : ∀ x ∈ l, x < n) :
    l.dedup.length = n ↔ ∀ x < n, x ∈ l := by
  have hs : l.toFinset ⊆ Finset.range n := fun x hx => by simpa using hl x (by simpa using hx)
  rw [← List.card_toFinset]
  constructor
  · intro h x hx
    rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hs (by simp [h])]
    exact Finset.mem_range.2 hx
  · intro h
    rw [hs.antisymm fun x hx => by simpa using h x (by simpa using hx), Finset.card_range]

/-- The check accepts a mask `M` for an instance `i` exactly when `i` is well-formed, the members
at the positions whose bit in `M` is true cover the numbers below the size `i.1`, and their total
length is at most the bound `i.2.2`. -/
private theorem check_iff (i : MinimumExactCoverInstance) (M : List Bool) :
    check (i, M) = true ↔ WellFormed i ∧
      (∀ x < i.1, ∃ j ∈ positions i.2.1 M, x ∈ i.2.1.get j) ∧
        ∑ j ∈ positions i.2.1 M, (i.2.1.get j).length ≤ i.2.2 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.dedup_eq_self,
    and_assoc, ← length_chosen, ← mem_chosen]
  refine and_congr_right fun hw => and_congr_left fun _ => length_dedup_eq_iff fun x hx => ?_
  obtain ⟨j, -, hj⟩ := mem_chosen.1 hx
  exact (hw _ (List.get_mem _ j)).2 x hj

/-- **MINIMUM EXACT COVER belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem minimumExactCover_mem_NP :
    minimumExactCoverDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_nat)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_nat)) polyDecodable_nat))
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    (P := fun i => WellFormed i ∧ MinimumExactCoverFeasible i) (fun x => ?_) polyRaw_check
    (fun i M h => ?_) (3 * Polynomial.X) fun i ⟨hw, C', hC'⟩ => ?_
  · rw [minimumExactCoverDec]
    cases bitDecode (α := MinimumExactCoverInstance) x <;> simp
  · obtain ⟨hw, h⟩ := (check_iff i M).1 h
    exact ⟨hw, _, h⟩
  · have hM : positions i.2.1 (List.ofFn fun j => decide (j ∈ C')) = C' := by
      ext j
      simp [positions]
    refine ⟨List.ofFn fun j => decide (j ∈ C'), (check_iff i _).2 ⟨hw, by rwa [hM]⟩, ?_⟩
    have h₁ := PolyRaw.length_encode_snd_le i
    have h₂ := PolyRaw.length_encode_fst_le i.2
    have h₃ := PolyRaw.length_le_encode_list i.2.1
    simp only [length_bitEncode_bits, List.length_ofFn, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    omega

end MetaMathlibExt.Complexity.NPComplete.MinimumExactCover
