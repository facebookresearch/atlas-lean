/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DIRECTED DISJOINT CONNECTING PATHS with `k = 2` belongs to NP

A certificate for an instance `(n, A, s₁, t₁, s₂, t₂)` is a pair `(p, q)` of vertex lists. The
check `check` asks that the instance is well-formed, that `p` is a directed path from `s₁` to `t₁`
and `q` a directed path from `s₂` to `t₂` along the arcs `A` (`pathOk`), and that `p` and `q` have
no common vertex. It never lists all of `0, …, n - 1`, a list that can be exponentially long in the
size of the input.

* `check_iff`: the check accepts exactly the pairs of vertex-disjoint paths of a well-formed
  instance.
* `length_path_le`: on a well-formed instance whose encoding has `x` bits, a directed path from a
  vertex below `n` is encoded by at most `(x + 1) (2 x + 1)` bits, since each of its vertices after
  the first is the second endpoint of a different arc. So a yes-instance has an accepted
  certificate of encoded length at most `3 (x + 1) (2 x + 1) + 1`.
* `mem_NP_of_check`: membership in NP from a polynomial-time check on bit strings that agrees, on
  instances and certificates decodable in polynomial time, with a check on decoded values; that
  check is sound and accepts a polynomially short certificate for every yes-instance.
* `directedTwoDisjointConnectingPaths_mem_NP`: DIRECTED DISJOINT CONNECTING PATHS with `k = 2`
  belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

-- Adapted from the private `verify`, `verify_of_decode`, `verify_of_decode_none_left`,
-- `verify_of_decode_none_right` and `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`, and from
-- the proof of its `conjunctiveBooleanQuery_mem_NP`.
/-- Membership in NP from a polynomial-time raw check that reads a check on decoded values, with
soundness and completeness for certificates of polynomial size. -/
theorem mem_NP_of_check {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {L : DecisionProblem} {P : α → Prop}
    (hL : ∀ x, L x = true ↔ ∃ i, bitDecode (α := α) x = some i ∧ P i)
    {check : α → β → Bool} {R : List Bool → List Bool → Bool}
    (hR : ∀ {x w : List Bool} {i : α} {c : β}, bitDecode x = some i → bitDecode w = some c →
      R x w = check i c)
    (hα : PolyDecodable α) (hβ : PolyDecodable β)
    (hpoly : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s))
    (q : Polynomial ℕ) (hsound : ∀ i c, check i c = true → P i)
    (hcomplete : ∀ x i, bitDecode x = some i → P i →
      ∃ c : β, check i c = true ∧ (bitEncode c).length ≤ q.eval x.length) :
    L ∈ Cslib.Complexity.NP := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hV := combine Bool.and (combine Bool.and (hα _ hX) (hβ _ hW)) (hpoly hX hW)
  refine ⟨q, fun z => (bitDecode (α := α) z.1).isSome && (bitDecode (α := β) z.2).isSome &&
    R z.1 z.2, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw hV fun z => ?_,
    fun x => ?_⟩
  · obtain ⟨x, w⟩ := z
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]
  · rw [hL]
    constructor
    · rintro ⟨i, hx, hP⟩
      obtain ⟨c, hc, hlen⟩ := hcomplete x i hx hP
      exact ⟨bitEncode c, hlen, by simp [hx, hR hx (bitDecode_bitEncode c), hc]⟩
    · rintro ⟨w, -, hv⟩
      cases hx : bitDecode (α := α) x with
      | none => simp [hx] at hv
      | some i =>
        cases hw : bitDecode (α := β) w with
        | none => simp [hw] at hv
        | some c =>
          simp only [hx, hw, Option.isSome_some, Bool.true_and, hR hx hw] at hv
          exact ⟨i, rfl, hsound i c hv⟩

/-! ## The check on decoded instances -/

/-- The certificate: the vertices of a path from `s₁` to `t₁` and those of a path from `s₂` to
`t₂`. -/
private abbrev Certificate := List ℕ × List ℕ

/-- The test whether `p` is a directed path from `s` to `t` along the arcs `A`. -/
private def pathOk (A : List (ℕ × ℕ)) (s t : ℕ) (p : List ℕ) : Bool :=
  decide (p.take 1 = [s]) && decide (p.reverse.take 1 = [t]) && decide (p.dedup = p) &&
    (p.zip p.tail).all fun e => decide (e ∈ A)

/-- The check: the instance `z.1` is well-formed, and the certificate `z.2` consists of two
vertex-disjoint directed paths that connect its two pairs of terminals. -/
private def check (z : DirectedTwoDisjointConnectingPathsInstance × Certificate) : Bool :=
  let (n, A, s₁, t₁, s₂, t₂) := z.1
  decide (A.dedup = A) &&
    A.all (fun e => decide (e.1 < n) && decide (e.2 < n) && !decide (e.1 = e.2)) &&
    [s₁, t₁, s₂, t₂].all (fun v => decide (v < n)) &&
    decide ([s₁, t₁, s₂, t₂].dedup = [s₁, t₁, s₂, t₂]) &&
    pathOk A s₁ t₁ z.2.1 && pathOk A s₂ t₂ z.2.2 && z.2.1.all fun v => !decide (v ∈ z.2.2)

attribute [local fun_prop] PolyRaw.reverse PolyRaw.tail PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check pathOk
  fun_prop

/-- A list of vertices is a chain along the arcs `A` exactly when every pair of consecutive
vertices, that is, every entry of the zip of the list with its tail, is an arc of `A`. -/
private theorem isChain_iff_zip (A : List (ℕ × ℕ)) : ∀ p : List ℕ,
    (p.IsChain fun u v => (u, v) ∈ A) ↔ ∀ e ∈ p.zip p.tail, e ∈ A
  | [] | [_] => by simp
  | u :: v :: p => by simp [isChain_iff_zip A (v :: p)]

private theorem pathOk_iff {A : List (ℕ × ℕ)} {s t : ℕ} {p : List ℕ} :
    pathOk A s t p = true ↔ IsDirectedPath A s t p := by
  have h (l : List ℕ) (a : ℕ) : l.take 1 = [a] ↔ l.head? = some a := by cases l <;> simp
  simp [pathOk, IsDirectedPath, h, isChain_iff_zip, List.dedup_eq_self, and_assoc]

/-- The check accepts exactly the pairs of vertex-disjoint paths of a well-formed instance. -/
private theorem check_iff {i : DirectedTwoDisjointConnectingPathsInstance} {c : Certificate} :
    check (i, c) = true ↔ WellFormed i ∧ IsDirectedPath i.2.1 i.2.2.1 i.2.2.2.1 c.1 ∧
      IsDirectedPath i.2.1 i.2.2.2.2.1 i.2.2.2.2.2 c.2 ∧ c.1.Disjoint c.2 := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.dedup_eq_self, pathOk_iff, List.Disjoint,
    and_assoc, ne_eq]

/-- On a well-formed instance `i` whose encoding has `x` bits, a directed path along its arcs from
a vertex `s` below its vertex count is encoded by at most `(x + 1) (2 x + 1)` bits. -/
private theorem length_path_le {i : DirectedTwoDisjointConnectingPathsInstance}
    (hi : WellFormed i) {s t : ℕ} (hs : s < i.1) {p : List ℕ} (h : IsDirectedPath i.2.1 s t p) :
    (bitEncode p).length ≤
      ((bitEncode i).length + 1) * (2 * (bitEncode i).length + 1) := by
  obtain ⟨h₁, -, hnd, hc⟩ := h
  obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.1 h₁
  have hsub : p ⊆ i.2.1.map Prod.snd := by
    have := List.map_subset Prod.snd ((isChain_iff_zip _ _).1 hc)
    rwa [List.map_snd_zip (by simp)] at this
  have hlen := (hnd.of_cons.subperm hsub).length_le
  have hA := (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  refine (PolyRaw.length_encode_list_le _ _ fun v hv => ?_).trans
    (Nat.mul_le_mul_right _ (by simp at hlen ⊢; omega))
  refine (PolyRaw.length_encode_nat_mono (le_of_lt ?_)).trans (PolyRaw.length_encode_fst_le i)
  obtain rfl | hv := List.mem_cons.1 hv
  · exact hs
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (hsub hv)
    exact (hi.1.2 e he).2.1

/-! ## Membership in NP -/

/-- **DIRECTED DISJOINT CONNECTING PATHS with `k = 2` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem directedTwoDisjointConnectingPaths_mem_NP :
    directedTwoDisjointConnectingPathsDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hn' := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ DirectedTwoDisjointConnectingPathsFeasible i)
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn hn))
      (polyCanonical_prod hn (polyCanonical_prod hn (polyCanonical_prod hn hn)))))
    (polyDecodable_prod hn' (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hn' hn'))
      (polyDecodable_prod hn' (polyDecodable_prod hn' (polyDecodable_prod hn' hn')))))
    (polyCanonical_prod (polyCanonical_list hn) (polyCanonical_list hn))
    (polyDecodable_prod (polyDecodable_list hn') (polyDecodable_list hn'))
    (fun x => ?_) polyRaw_check (fun i c h => ?_)
    (Polynomial.C 3 * ((Polynomial.X + 1) * (Polynomial.C 2 * Polynomial.X + 1)) + 1) ?_
  · cases hx : bitDecode (α := DirectedTwoDisjointConnectingPathsInstance) x <;>
      simp [directedTwoDisjointConnectingPathsDec, hx]
  · obtain ⟨hw, hp⟩ := check_iff.1 h
    exact ⟨hw, c.1, c.2, hp⟩
  · rintro i ⟨hw, p, q, hp, hq, hpq⟩
    refine ⟨(p, q), check_iff.2 ⟨hw, hp, hq, hpq⟩, ?_⟩
    have h₁ := length_path_le hw (hw.2.1 _ (by simp)) hp
    have h₂ := length_path_le hw (hw.2.1 _ (by simp)) hq
    rw [PolyRaw.length_encode_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    omega

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPaths
