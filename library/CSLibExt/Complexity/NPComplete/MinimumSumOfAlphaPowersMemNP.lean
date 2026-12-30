/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumSumOfAlphaPowersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# MINIMUM SUM OF `α`-TH POWERS belongs to NP for every fixed integer `α ≥ 2`

For a fixed integer `α ≥ 2`, the verifier checks that the sizes `a` and bound `J` are positive,
that `0 < K ≤ a.length`, and that the certificate assigns each item a bin index below `K`.
It sums the sizes in each bin, raises each sum to the fixed power `α` by repeated multiplication
and checks that the total is at most `J`. A yes-instance with canonical encoding of length `n`
has an accepted assignment of encoded length at most `n * (2 * n + 1)`.

Source: derived here (the certificate format and verifier are derived directly from the bitstring
definition in `MinimumSumOfAlphaPowersDefs`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumSumOfAlphaPowers

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- Loop over the number of items rather than the binary input K, even on malformed inputs.
private def cost (α : ℕ) (a g : List ℕ) : ℕ :=
  ((List.range a.length).map fun j =>
    ((a.zip g).map fun p => if p.2 = j then p.1 else 0).sum ^ α).sum

private def check (α : ℕ) (i : MinimumSumOfAlphaPowersInstance) (g : List ℕ) : Bool :=
  i.1.all (fun s => decide (0 < s)) &&
    decide (0 < i.2.1 ∧ i.2.1 ≤ i.1.length ∧ 0 < i.2.2) &&
    decide (g.length = i.1.length) && g.all (fun j => decide (j < i.2.1)) &&
    decide (cost α i.1 g ≤ i.2.2)

private theorem check_iff (α : ℕ) (i : MinimumSumOfAlphaPowersInstance) (g : List ℕ) :
    check α i g = true ↔ WellFormed i ∧ g.length = i.1.length ∧
      (∀ j ∈ g, j < i.2.1) ∧ cost α i.1 g ≤ i.2.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, and_assoc]

-- For a partition into K bins, indices at least K contribute zero since α is positive.
private theorem cost_eq {α K : ℕ} {a : List ℕ} (hα : 2 ≤ α) (hK : K ≤ a.length)
    (f : Fin a.length → Fin K) :
    cost α a (List.ofFn fun i => (f i).val) =
      ∑ j : Fin K, ((Finset.univ.filter fun i => f i = j).sum fun i => a.get i) ^ α := by
  have hz : a.zip (List.ofFn fun i => (f i).val) =
      List.ofFn fun i => (a.get i, (f i).val) := by
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp [List.getElem_zip]
  rw [cost, hz, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  rw [← Finset.sum_subset (Finset.range_mono hK) ?_, ← Fin.sum_univ_eq_sum_range]
  · simp only [Finset.sum_filter, Fin.val_inj]
  · intro j _ hj
    have hKj := le_of_not_gt (mt Finset.mem_range.mpr hj)
    have hne (i : Fin a.length) : (f i).val ≠ j := ne_of_lt ((f i).isLt.trans_le hKj)
    simp [hne, zero_pow (by omega : α ≠ 0)]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip

private theorem checkPoly (α : ℕ) :
    PolyRaw (fun z : MinimumSumOfAlphaPowersInstance × List ℕ => check α z.1 z.2) := by
  have hp : PolyRaw (fun n : ℕ => n ^ α) := by
    induction α with
    | zero => simp only [pow_zero]; exact PolyRaw.const 1
    | succ α ih => simp only [pow_succ]; exact ih.natMul PolyRaw.id
  unfold check cost
  fun_prop

/-- **MINIMUM SUM OF `α`-TH POWERS belongs to NP for every fixed integer `α ≥ 2`.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumSumOfAlphaPowers_mem_NP (α : ℕ) (hα : 2 ≤ α) :
    minimumSumOfAlphaPowersDec α ∈ Cslib.Complexity.NP := by
  classical
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumSumOfAlphaPowersFeasible α i)
    (polyCanonical_prod hc (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_prod hd (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    hc hd (fun x => ?_) (checkPoly α) ?_ (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · cases hx : bitDecode (α := MinimumSumOfAlphaPowersInstance) x <;>
      simp [minimumSumOfAlphaPowersDec, hx]
  · intro i g h
    obtain ⟨hw, hlen, hg, hcost⟩ := (check_iff α i g).mp h
    let f : Fin i.1.length → Fin i.2.1 := fun k =>
      ⟨g[k.val]'(by omega), hg _ (List.getElem_mem _)⟩
    have he : (List.ofFn fun k => (f k).val) = g := by
      apply List.ext_getElem (by simp [hlen])
      intro j hj hj'
      simp [f]
    refine ⟨hw, f, ?_⟩
    rwa [← cost_eq hα hw.2.2.1 f, he]
  · rintro i ⟨hw, f, hf⟩
    let g := List.ofFn fun k => (f k).val
    have hg : ∀ j ∈ g, j < i.2.1 := by
      intro j hj
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      exact (f k).isLt
    refine ⟨g, (check_iff α i g).mpr ⟨hw, by simp [g], hg, ?_⟩, ?_⟩
    · rwa [cost_eq hα hw.2.2.1 f]
    · have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
      simpa using bounded_nat_list_encode_length_le g (bitEncode i).length
        (by simpa [g] using hn) (fun j hj => (hg j hj).trans_le (hw.2.2.1.trans hn))

end MetaMathlibExt.Complexity.NPComplete.MinimumSumOfAlphaPowers
