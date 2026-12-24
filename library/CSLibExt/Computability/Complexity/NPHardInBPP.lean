/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Polynomial many-one reductions preserve bounded-error randomized polynomial time
-/

@[expose] public section

namespace Cslib.Complexity

open Classes MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open PolynomialEncoding.StreamScan MetaMathlibExt.Complexity.KeyTheorems.PHCollapse

private theorem polyTrimCoins (p : Polynomial ℕ) (V : List Bool × List Bool → Bool)
    (hV : IsPolyTime V) :
    IsPolyTime fun t : List Bool × List Bool => V (t.1, t.2.take (p.eval t.1.length)) := by
  let left s := unframeBits (field true false s)
  let right s := unframeBits (field false true s)
  have hl : IsPolyTime left := (polyField _ _).comp (polyBlocks _ _ _)
  have hr : IsPolyTime right := (polyField _ _).comp (polyBlocks _ _ _)
  have pair {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun s => (f s, g s)) :=
    ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst
  -- Zipping the coins with a polynomial-length word of zeros copies just their prefix.
  have hz := (pair (hl.comp (polySize p)) hr).comp PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor
  have copy (m : ℕ) (r : List Bool) : List.zipWith xor (List.replicate m false) r = r.take m := by
    induction m generalizing r with
    | zero => simp
    | succ m ih => cases r <;> simp [List.replicate_succ, ih]
  apply polyFromRaw ((pair hl hz).comp hV)
  rintro ⟨x, r⟩
  change V (left (bitEncode (x, r)), List.zipWith xor
    (List.replicate (p.eval (left (bitEncode (x, r))).length) false) (right (bitEncode (x, r)))) = _
  have enc : bitEncode (x, r) = delimit (bitEncode x) ++ bitEncode r := rfl
  simp [enc, left, right, field_delimit, unframeBits_encode, copy]

-- Appending d unused fair bits multiplies every prefix's multiplicity by exactly 2^d.
private theorem count_prefix (V : List Bool → Bool) (m d : ℕ) :
    {r : Fin (m + d) → Bool | V ((List.ofFn r).take m) = true}.ncard =
      {r : Fin m → Bool | V (List.ofFn r) = true}.ncard * 2 ^ d := by
  let e := Fin.appendEquiv (α := Bool) m d
  let S := {r : Fin (m + d) → Bool | V ((List.ofFn r).take m) = true}
  have he : e ⁻¹' S =
      {r : Fin m → Bool | V (List.ofFn r) = true} ×ˢ (Set.univ : Set (Fin d → Bool)) := by
    ext ⟨a, b⟩
    simp [e, S, Fin.appendEquiv, List.ofFn_fin_append]
  change S.ncard = _
  rw [← Set.ncard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq]),
    he, Set.ncard_prod]
  simp

/-- **BPP is closed under polynomial-time many-one reductions.** If a polynomial-time map
reduces a binary language $L$ to a language $K$ decidable in randomized polynomial time with
error at most $1/3$ on every input, then $L$ has the same error guarantee.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
S. Arora and B. Barak, *Computational
Complexity: A Modern Approach* (8 January 2007 web draft), §7.9, paragraph following Definition
7.19, p. 129, <https://theory.cs.princeton.edu/complexity/book.pdf>. The authors note closure of
BPP under randomized polynomial-time reductions. The deterministic many-one case, with the
target decider's error bound unchanged by the reduction, is proved here. -/
theorem PolyManyOneRed.mem_bpp {L K : DecisionProblem} (h : PolyManyOneRed L K) (hK : K ∈ BPP) :
    L ∈ BPP := by
  obtain ⟨f, hf, hLK⟩ := h
  obtain ⟨p, V, hV, hok⟩ := hK
  obtain ⟨q, hq⟩ := hf.length_bound
  refine ⟨p.comp q, fun t => V (f t.1, t.2.take (p.eval (f t.1).length)),
    hf.map_fst.comp (polyTrimCoins p V hV), ?_⟩
  intro x
  let m := p.eval (f x).length
  have hmn : m ≤ (p.comp q).eval x.length := by
    rw [Polynomial.eval_comp]; exact MetaMathlibExt.TM2Composition.eval_mono p (hq x)
  obtain ⟨d, hd⟩ : ∃ d, (p.comp q).eval x.length = m + d := ⟨_, (Nat.add_sub_of_le hmn).symm⟩
  rw [hd, hLK]
  change (K (f x) = true →
      3 * {r : Fin (m + d) → Bool | V (f x, (List.ofFn r).take m) = true}.ncard ≥
      2 * 2 ^ (m + d)) ∧ (K (f x) = false → 3 * {r : Fin (m + d) → Bool |
      V (f x, (List.ofFn r).take m) = true}.ncard ≤ 2 ^ (m + d))
  rw [count_prefix (fun r => V (f x, r)) m d, pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact ⟨fun hx => Nat.mul_le_mul_right _ ((hok (f x)).1 hx),
    fun hx => Nat.mul_le_mul_right _ ((hok (f x)).2 hx)⟩

/-- **An NP-hard language in BPP puts NP in BPP.** If a binary language is NP-hard under
polynomial-time many-one reductions and has a bounded-error randomized polynomial-time
decider, then every language in NP has such a decider. No membership of the hard language
in NP is required.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The inclusion of NP in BPP under this
deterministic many-one hardness hypothesis is proved here; the hard language need not belong to
NP. -/
theorem NPHard.np_subset_bpp {K : DecisionProblem} (hK : NPHard K) (hb : K ∈ BPP) : NP ⊆ BPP :=
  fun L hL => (hK L hL).mem_bpp hb

end Cslib.Complexity
