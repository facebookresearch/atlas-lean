/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumTestSetSizeTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.Linarith

/-!
# MINIMUM TEST SET with tests of size at most 2 belongs to NP

A certificate is a tuple `(U, m, J, k)`: the index list `U = [0, ..., n - 1]`, the number `m` of
tests, the increasing list `J` of the indices of the chosen tests and its length `k`. The check
`check i c` asks that the instance is well formed: every test has at most two entries, the first
below the second when there are two, and all below `n`; no test occurs twice; and `0 < K ≤ |C|`.
It asks that `U` has `n` entries, each below the next and the last below `n`, so that `U` is the
index list; that `m` is the number of tests and the entries of `J` increase below `m`; that
`k = |J| ≤ K`; and that for all `a` and `b` of `U`, `a = b` or a chosen test contains exactly one
of them.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and the
  chosen tests, a sublist of at most `K` tests that separates every pair of distinct elements. A
  well-formed instance with such a sublist passes the certificate of its indices; since tests have
  at most two elements, all elements but one lie in a chosen test, so `n ≤ 2 |C| + 1` and the
  certificate has at most `64 (|x| + 1)²` bits on an encoding `x` of the instance
  (`le_of_separating`, `length_certificateOf_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); distinct tests are
  checked with `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck` on the canonical codes
  of the tests. `checkRaw_eq` relates it to `check`.
* `minimumTestSetSizeTwo_mem_NP`: MINIMUM TEST SET with tests of size at most 2 belongs to NP.

The bit-string wrappers `verify`, `verify_of_decode`, `verify_of_decode_none_left` and
`verify_of_decode_none_right`, `decodeNat_eq_of_decode`, `polyVerify` and the proof of
`minimumTestSetSizeTwo_mem_NP` are adapted from the private declarations of the same names
(`conjunctiveBooleanQuery_mem_NP` for the last) in
`CSLibExt/Complexity/NPComplete/ConjunctiveBooleanQueryMemNP.lean`; `blocks_of_decode'` is adapted
from the private `blocks_of_decode` of
`CSLibExt/Computability/Complexity/PolynomialEncoding/FrameLoop.lean`; and the normalizing scan
`normStep`, `normFinish` with `scan_norm` is the scan of the private `natStep` and `natFinish` of
`CSLibExt/Complexity/NPComplete/KAnonymityMemNP.lean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumTestSetSizeTwo

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumTestSet
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyAppend polyDelimit unframeBits)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameStep)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### The check on decoded instances -/

/-- The certificate: the index list `[0, ..., n - 1]`, the number of tests, the increasing list of
the indices of the chosen tests, and its length. -/
private abbrev Certificate := List ℕ × ℕ × List ℕ × ℕ

/-- A test has at most two entries, the first below the second when there are two, and every entry
is below `n`. -/
private def testOk (n : ℕ) (t : List ℕ) : Bool :=
  decide (t.length ≤ 2) && (decide (t.length ≤ 1) || decide (t.getD 0 0 < t.getD 1 0)) &&
    t.all fun x => decide (x < n)

/-- Every entry of `L` is below the next, and the last is below `m`. -/
private def chainOk (m : ℕ) (L : List ℕ) : Bool := decide ((L ++ [m]).IsChain (· < ·))

/-- `a = b`, or a chosen test contains exactly one of them. -/
private def sepOk (C : List (List ℕ)) (J : List ℕ) (a b : ℕ) : Bool :=
  decide (a = b) || J.any fun j => decide (a ∈ C.getD j []) != decide (b ∈ C.getD j [])

/-- The check of a certificate against a decoded instance. -/
private def check (i : MinimumTestSetInstance) (c : Certificate) : Bool :=
  i.2.1.all (testOk i.1) && decide i.2.1.Nodup && decide (0 < i.2.2) &&
    decide (i.2.2 ≤ i.2.1.length) && decide (c.1.length = i.1) && chainOk i.1 c.1 &&
    decide (i.2.1.length = c.2.1) && chainOk c.2.1 c.2.2.1 &&
    decide (c.2.2.1.length = c.2.2.2) && decide (c.2.2.2 ≤ i.2.2) &&
    c.1.all fun a => c.1.all fun b => sepOk i.2.1 c.2.2.1 a b

/-! ### Lists and chains -/

private theorem testOk_iff (n : ℕ) (t : List ℕ) :
    testOk n t = true ↔ (t.Pairwise (· < ·) ∧ t.length ≤ 2) ∧ ∀ x ∈ t, x < n := by
  simp only [testOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  match t with
  | [] => simp
  | [x] => simp
  | [x, y] => simp
  | _ :: _ :: _ :: _ => simp

private theorem chainOk_spec {m : ℕ} {L : List ℕ} (h : chainOk m L = true) :
    L.Pairwise (· < ·) ∧ ∀ u ∈ L, u < m := by
  simp only [chainOk, decide_eq_true_eq] at h
  have hp : (L ++ [m]).Pairwise (· < ·) := List.isChain_iff_pairwise.mp h
  obtain ⟨hL, -, hlt⟩ := List.pairwise_append.mp hp
  exact ⟨hL, fun u hu => hlt u hu m (by simp)⟩

private theorem chainOk_of_pairwise {m : ℕ} {L : List ℕ} (hL : L.Pairwise (· < ·))
    (hlt : ∀ u ∈ L, u < m) : chainOk m L = true := by
  refine decide_eq_true (List.Pairwise.isChain ?_)
  exact List.pairwise_append.mpr ⟨hL, List.pairwise_singleton _ _, fun a ha b hb => by
    rw [List.mem_singleton.mp hb]; exact hlt a ha⟩

private theorem chainOk_eq {n : ℕ} {U : List ℕ} (h : chainOk n U = true) (hn : U.length = n) :
    U = List.range n := by
  obtain ⟨hU, hlt⟩ := chainOk_spec h
  have hnd : U.Nodup := hU.imp ne_of_lt
  have hsub : U.Subperm (List.range n) :=
    hnd.subperm fun u hu => List.mem_range.mpr (hlt u hu)
  exact List.Perm.eq_of_pairwise (fun a _ _ _ h₁ h₂ => absurd (h₁.trans h₂) (lt_irrefl a)) hU
    List.pairwise_lt_range (hsub.perm_of_length_le (by simp [hn]))

/-- The tests at an increasing list of indices form a sublist. -/
private theorem sublist_of_indices {C : List (List ℕ)} {J : List ℕ} (hJ : J.Pairwise (· < ·))
    (hlt : ∀ j ∈ J, j < C.length) : (J.map fun j => C.getD j []).Sublist C := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  have hl : ∀ i : Fin (J.map fun j => C.getD j []).length, J[i.1]'(by simpa using i.2) < C.length :=
    fun i => hlt _ (List.getElem_mem _)
  refine ⟨OrderEmbedding.ofStrictMono (fun i => ⟨J[i.1]'(by simpa using i.2), hl i⟩)
    (fun i j hij => ?_), fun i => ?_⟩
  · exact List.pairwise_iff_getElem.mp hJ _ _ _ _ hij
  · simp only [List.get_eq_getElem, List.getElem_map]
    rw [List.getD_eq_getElem _ _ (hl i)]
    rfl

/-- A sublist is the list of the entries at an increasing list of indices. -/
private theorem indices_of_sublist {C T : List (List ℕ)} (h : T.Sublist C) :
    ∃ J : List ℕ, J.Pairwise (· < ·) ∧ (∀ j ∈ J, j < C.length) ∧ J.length = T.length ∧
      J.map (fun j => C.getD j []) = T := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  refine ⟨List.ofFn fun i => (f i : ℕ), ?_, ?_, by simp, ?_⟩
  · exact List.pairwise_ofFn.mpr fun i j hij => f.strictMono hij
  · intro j hj
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
    exact (f i).2
  · apply List.ext_getElem (by simp)
    intro k hk₁ hk₂
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (f ⟨k, by simpa using hk₂⟩).2]
    exact (hf ⟨k, hk₂⟩).symm

/-- A list of tests separating every pair of distinct elements below `n`, each test of at most two
elements, covers all of them but one, so `n` is at most twice the number of tests plus one. -/
private theorem le_of_separating {n : ℕ} {T : List (List ℕ)} (hT : ∀ s ∈ T, s.length ≤ 2)
    (hsep : ∀ a < n, ∀ b < n, a ≠ b → ∃ s ∈ T, (a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s)) :
    n ≤ 2 * T.length + 1 := by
  classical
  have hout : ((Finset.range n).filter fun a => a ∉ T.flatten).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    by_contra hab
    obtain ⟨s, hs, h⟩ := hsep a ha.1 b hb.1 hab
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact ha.2 (List.mem_flatten.mpr ⟨s, hs, h⟩)
    · exact hb.2 (List.mem_flatten.mpr ⟨s, hs, h⟩)
  have hin : ((Finset.range n).filter fun a => a ∈ T.flatten).card ≤ 2 * T.length := by
    calc ((Finset.range n).filter fun a => a ∈ T.flatten).card
        ≤ T.flatten.toFinset.card := Finset.card_le_card fun a ha => by
          simp only [Finset.mem_filter] at ha
          exact List.mem_toFinset.mpr ha.2
      _ ≤ T.flatten.length := List.toFinset_card_le _
      _ ≤ 2 * T.length := by
        rw [List.length_flatten]
        have := List.sum_le_length_nsmul (T.map List.length) 2 (fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
          exact hT s hs)
        simpa [mul_comm] using this
  have := Finset.card_filter_add_card_filter_not (s := Finset.range n) (fun a => a ∈ T.flatten)
  simp only [Finset.card_range] at this
  omega

/-! ### Soundness and completeness -/

/-- **Soundness.** A passing certificate gives a well-formed instance and the chosen tests, a
sublist of at most `K` tests separating every pair of distinct elements. -/
private theorem check_sound {i : MinimumTestSetInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ MinimumTestSetFeasible i := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨U, cl, J, kz⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hT, hnd⟩, hK⟩, hKC⟩, hUl⟩, hU⟩, hcl⟩, hJ⟩, hkz⟩, hkK⟩, hsep⟩ := h
  have hU' : U = List.range n := chainOk_eq hU hUl
  subst hU'
  subst hcl
  have hT' : ∀ t ∈ C, (t.Pairwise (· < ·) ∧ t.length ≤ 2) ∧ ∀ x ∈ t, x < n :=
    fun t ht => (testOk_iff n t).mp (List.all_eq_true.mp hT t ht)
  obtain ⟨hJp, hJlt⟩ := chainOk_spec hJ
  refine ⟨⟨fun s hs => ⟨((hT' s hs).1.1).imp ne_of_lt, (hT' s hs).2⟩,
    fun s hs => (hT' s hs).1, hnd, hK, hKC⟩,
    J.map (fun j => C.getD j []), sublist_of_indices hJp hJlt, by simpa [hkz] using hkK,
    fun a ha b hb hab => ?_⟩
  have := List.all_eq_true.mp (List.all_eq_true.mp hsep a (List.mem_range.mpr ha)) b
    (List.mem_range.mpr hb)
  simp only [sepOk, hab, decide_false, Bool.false_or, List.any_eq_true, bne_iff_ne, ne_eq,
    decide_eq_decide] at this
  obtain ⟨j, hj, hx⟩ := this
  refine ⟨C.getD j [], List.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩
  by_cases h1 : a ∈ C.getD j []
  · exact Or.inl ⟨h1, fun h2 => hx ⟨fun _ => h2, fun _ => h1⟩⟩
  · exact Or.inr ⟨h1, by by_contra h2; exact hx ⟨fun h => absurd h h1, fun h => absurd h h2⟩⟩

/-- The certificate of a separating sublist `T` of the tests: the index list, the number of
tests, the indices of `T` and their number. -/
private noncomputable def certificateOf (i : MinimumTestSetInstance) (T : List (List ℕ)) :
    Certificate :=
  open Classical in
  if h : T.Sublist i.2.1 then
    let J := Classical.choose (indices_of_sublist h)
    (List.range i.1, i.2.1.length, J, J.length)
  else (List.range i.1, i.2.1.length, [], 0)

/-- **Completeness.** A well-formed instance with a separating sublist of at most `K` tests passes
the certificate of that sublist. -/
private theorem check_complete {i : MinimumTestSetInstance} (hw : WellFormed i)
    {T : List (List ℕ)} (hT : T.Sublist i.2.1) (hK : T.length ≤ i.2.2)
    (hsep : ∀ a < i.1, ∀ b < i.1, a ≠ b → ∃ s ∈ T, (a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s)) :
    check i (certificateOf i T) = true := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨hpar, htests, hnd, hKpos, hKC⟩ := hw
  dsimp only at hpar htests hnd hKpos hKC hT hK hsep ⊢
  have hspec := Classical.choose_spec (indices_of_sublist hT)
  obtain ⟨hJp, hJlt, hJl, hJT⟩ := hspec
  have hc : certificateOf (n, C, K) T = (List.range n, C.length,
      Classical.choose (indices_of_sublist hT),
      (Classical.choose (indices_of_sublist hT)).length) := by
    simp [certificateOf, hT]
  rw [hc]
  generalize Classical.choose (indices_of_sublist hT) = J at hJp hJlt hJl hJT
  subst hJT
  have hTok : C.all (testOk n) = true := List.all_eq_true.mpr fun t ht =>
    (testOk_iff n t).mpr ⟨htests t ht, (hpar t ht).2⟩
  have hU : chainOk n (List.range n) = true :=
    chainOk_of_pairwise List.pairwise_lt_range fun u hu => List.mem_range.mp hu
  have hsep' : ((List.range n).all fun a => (List.range n).all fun b => sepOk C J a b) = true := by
    refine List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => ?_
    rw [List.mem_range] at ha hb
    by_cases hab : a = b
    · simp [sepOk, hab]
    obtain ⟨s, hs, hx⟩ := hsep a ha b hb hab
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
    simp only [sepOk, hab, decide_false, Bool.false_or, List.any_eq_true]
    refine ⟨j, hj, ?_⟩
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [h1, h2, decide_true, decide_false] <;> rfl
  simp only [check, hTok, hU, hsep', chainOk_of_pairwise hJp hJlt, List.length_range,
    List.length_map] at hK ⊢
  simp [hnd, hKpos, hKC, hK]

/-! ### The check on raw bit strings -/

/-- One binary number is below another. -/
private def ltR (a b : List Bool) : Bool := decide (decodeNat a < decodeNat b)

/-- Two binary numbers are equal. -/
private def eqR (a b : List Bool) : Bool := decide (decodeNat a = decodeNat b)

/-- The entry `p` occurs in the test `t`. -/
private def occR (p t : List Bool) : Bool := anyF (fun c b => eqR b c) p t

/-- The test `t` has at most two entries, the first below the second when there are two, and
every entry is below `n`. -/
private def testOkR (n t : List Bool) : Bool :=
  !(frameLt [false, true] t) && (!(frameLt [true] t) || ltR (frameAt [] t) (frameAt [true] t)) &&
    allF (fun c b => ltR b c) n t

/-- The step of the normalizing scan; the state is the last bit read. -/
private def normStep (_ : Option Bool) (b : Bool) : Option Bool × List Bool := (some b, [b])

/-- The end of the normalizing scan. -/
private def normFinish (l : Option Bool) : List Bool := if l = some false then [true] else []

/-- No test occurs twice: the canonical codes of the tests, with every entry normalized, are
distinct. -/
private def nodupR (C : List Bool) : Bool :=
  countCheck false (frameMap (frameStep normStep normFinish none) (fun _ => []) (false, none) C)
    [true, true]

/-- A consecutive pair of entries increases. -/
private def ltR3 (_ x y : List Bool) : Bool := ltR x y

/-- Every entry of `L` is below the next, and the last is below `m`. -/
private def chainR (m L : List Bool) : Bool :=
  L.isEmpty || all2 ltR3 [] L (afterFrame L ++ delimit m)

/-- A chosen test `j` contains exactly one of `a` and `b`, read on
`delimit a ++ (delimit b ++ C)`. -/
private def sepPtR (c j : List Bool) : Bool :=
  occR (firstFrame c) (frameAt j (afterFrame (afterFrame c))) !=
    occR (firstFrame (afterFrame c)) (frameAt j (afterFrame (afterFrame c)))

/-- `a = b`, or a chosen test separates them, read on `delimit a ++ (delimit C ++ (delimit J ++ U))`
with `b` the frame. -/
private def sepR (c b : List Bool) : Bool :=
  eqR (firstFrame c) b ||
    anyF sepPtR (delimit (firstFrame c) ++ (delimit b ++ firstFrame (afterFrame c)))
      (firstFrame (afterFrame (afterFrame c)))

/-- Every `b` of the index list is equal to `a` or separated from it, read on
`delimit C ++ (delimit J ++ U)` with `a` the frame. -/
private def rowR (c a : List Bool) : Bool := allF sepR (delimit a ++ c) (afterFrame (afterFrame c))

/-- **The check on raw bit strings.** The instance is `x`, the certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF testOkR (firstFrame x) (firstFrame (afterFrame x)) && nodupR (firstFrame (afterFrame x)) &&
    ltR [] (afterFrame (afterFrame x)) &&
    (frameLt (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) ||
      frameCountEq (afterFrame (afterFrame x)) (firstFrame (afterFrame x))) &&
    frameCountEq (firstFrame x) (firstFrame w) && chainR (firstFrame x) (firstFrame w) &&
    frameCountEq (firstFrame (afterFrame w)) (firstFrame (afterFrame x)) &&
    chainR (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w))) &&
    frameCountEq (afterFrame (afterFrame (afterFrame w)))
      (firstFrame (afterFrame (afterFrame w))) &&
    !(ltR (afterFrame (afterFrame x)) (afterFrame (afterFrame (afterFrame w)))) &&
    allF rowR (delimit (firstFrame (afterFrame x)) ++
      (delimit (firstFrame (afterFrame (afterFrame w))) ++ firstFrame w)) (firstFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MinimumTestSetInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem blocks_of_decode' {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, x = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

/-- Past the last frame, `frameAt` is empty. -/
private theorem frameAt_out {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as) {j : List Bool} (hj : as.length ≤ decodeNat j) :
    frameAt j x = [] := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode' h
  rw [frameAt, undelimitBlocks_flatten_delimit]
  exact List.getD_eq_default _ _ (hf.length_eq ▸ hj)

private theorem frameAt_list {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List (List α)} (h : bitDecode (α := List (List α)) x = some as) (j : List Bool) :
    bitDecode (α := List α) (frameAt j x) = some (as.getD (decodeNat j) []) := by
  by_cases hj : decodeNat j < as.length
  · rw [frameAt_decode h hj, List.getD_eq_getElem _ _ hj]
  · rw [frameAt_out h (not_lt.mp hj), List.getD_eq_default _ _ (not_lt.mp hj)]
    rfl

private theorem frameAt_nat {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) (j : List Bool) :
    decodeNat (frameAt j x) = as.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < as.length
  · rw [decodeNat_eq_of_decode (frameAt_decode h hj), List.getD_eq_getElem _ _ hj]
  · rw [frameAt_out h (not_lt.mp hj), List.getD_eq_default _ _ (not_lt.mp hj)]
    rfl

private theorem occR_eq {pR tR : List Bool} {p : ℕ} {t : List ℕ}
    (hp : bitDecode pR = some p) (ht : bitDecode tR = some t) : occR pR tR = decide (p ∈ t) := by
  rw [occR, anyF_decode ht (Q := fun a => decide (a = p)) fun b a hb => by
    simp [eqR, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hp]]
  cases h : decide (p ∈ t) with
  | true => exact List.any_eq_true.mpr ⟨p, of_decide_eq_true h, by simp⟩
  | false =>
    refine List.any_eq_false.mpr fun a ha hap => ?_
    rw [of_decide_eq_true hap] at ha
    simp [ha] at h

private theorem testOkR_eq {nR tR : List Bool} {n : ℕ} {t : List ℕ}
    (hn : bitDecode nR = some n) (ht : bitDecode tR = some t) : testOkR nR tR = testOk n t := by
  have h2 : decodeNat [false, true] = 2 := rfl
  have h1 : decodeNat [true] = 1 := rfl
  have h0 : decodeNat [] = 0 := rfl
  rw [testOkR, testOk, frameLt_decode ht, frameLt_decode ht, ltR, frameAt_nat ht, frameAt_nat ht,
    h2, h1, h0, allF_decode ht (Q := fun x => decide (x < n)) fun b a hb => by
      simp [ltR, decodeNat_eq_of_decode hb, decodeNat_eq_of_decode hn]]
  simp only [← decide_not, not_lt]

private theorem scan_norm (p : List Bool) (l : Option Bool) :
    scan normStep normFinish l p =
      p ++ if (p.getLast?.or l) = some false then [true] else [] := by
  induction p generalizing l with
  | nil => rfl
  | cons b p ih =>
    simp only [scan, normStep, ih, List.cons_append, List.nil_append, List.getLast?_cons,
      Option.or_some]
    cases p.getLast? <;> rfl

private theorem scan_norm_none (p : List Bool) :
    scan normStep normFinish none p = encodeNat (decodeNat p) := by
  rw [scan_norm, ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.FramedCNF.normalizeNat, Option.or_none]
  split_ifs <;> simp

private theorem bitEncode_list_nat (t : List ℕ) :
    bitEncode t = (t.map fun a => delimit (encodeNat a)).flatten := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    change delimit (bitEncode a) ++ bitEncode t = _
    rw [ih]
    rfl

/-- The normalizing map of a decoded test is the canonical code of the test. -/
private theorem frameMap_norm {tR : List Bool} {t : List ℕ} (ht : bitDecode tR = some t) :
    frameMap normStep normFinish none tR = bitEncode t := by
  obtain ⟨qs, rfl, hq⟩ := blocks_of_decode' ht
  have hmap : qs.map decodeNat = t := Option.some.inj
    ((Cslib.Complexity.PolynomialEncoding.mapM_decode_nat qs).symm.trans
      (List.mapM_eq_some_iff_forall₂.mpr hq))
  rw [Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames, bitEncode_list_nat, ← hmap]
  simp only [scan_norm_none, List.map_map]
  rfl

private theorem nodupR_eq {CR : List Bool} {C : List (List ℕ)}
    (h : bitDecode (α := List (List ℕ)) CR = some C) : nodupR CR = decide C.Nodup := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode' h
  have hmap : (bs.map fun p => delimit (scan (frameStep normStep normFinish none) (fun _ => [])
      (false, none) p)) = (C.map bitEncode).map delimit := by
    clear h
    induction hf with
    | nil => rfl
    | cons hbt _ ih =>
      simp only [List.map_cons, ih]
      congr 1
      exact congrArg delimit (frameMap_norm hbt)
  have hinj : Function.Injective (bitEncode (α := List ℕ)) :=
    Computability.Encoding.encode_injective _
  rw [nodupR, Cslib.Complexity.PolynomialEncoding.FrameMap.frameMap_frames, hmap, countCheck,
    undelimitBlocks_flatten_delimit]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_count_le_one]
  simp only [beq_iff_eq, decide_eq_false_iff_not, not_le, List.length_cons, List.length_nil]
  constructor
  · intro hc a
    by_cases ha : a ∈ C.map bitEncode
    · have := hc a ha; omega
    · rw [List.count_eq_zero_of_not_mem ha]; omega
  · intro hc a _
    have := hc a; omega

private theorem zip_tail_all {α : Type} (f : α → α → Bool) (c : α) : ∀ l : List α, l ≠ [] →
    ((l.zip (l.tail ++ [c])).all fun p => f p.1 p.2) =
      decide ((l ++ [c]).IsChain fun a b => f a b = true)
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: l, _ => by
    have ih := zip_tail_all f c (b :: l) (List.cons_ne_nil _ _)
    have hz : (a :: b :: l).zip ((a :: b :: l).tail ++ [c]) =
        (a, b) :: (b :: l).zip ((b :: l).tail ++ [c]) := by simp
    rw [hz, List.all_cons, ih]
    simp only [List.cons_append, List.isChain_cons_cons, Bool.decide_and, Bool.decide_eq_true]

private theorem chainR_eq {mR LR : List Bool} {m : ℕ} {L : List ℕ}
    (hm : bitDecode mR = some m) (hL : bitDecode LR = some L) : chainR mR LR = chainOk m L := by
  obtain ⟨bs, rfl, hf⟩ := blocks_of_decode' hL
  have hmap : bs.map decodeNat = L := Option.some.inj
    ((Cslib.Complexity.PolynomialEncoding.mapM_decode_nat bs).symm.trans
      (List.mapM_eq_some_iff_forall₂.mpr hf))
  by_cases hne : bs = []
  · subst hne
    cases hf
    simp [chainR, chainOk]
  have hisE : ((bs.map delimit).flatten).isEmpty = false := by
    obtain ⟨b, bs', rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.map_cons, List.flatten_cons]
    cases b <;> rfl
  have hafter : afterFrame (bs.map delimit).flatten = (bs.tail.map delimit).flatten := by
    cases bs <;> simp
  have hys : (bs.tail.map delimit).flatten ++ delimit mR =
      ((bs.tail ++ [mR]).map delimit).flatten := by simp
  rw [chainR, hisE, Bool.false_or, hafter, hys, all2_frames, chainOk, ← hmap]
  have hlen : decide (bs.length = (bs.tail ++ [mR]).length) = true := by
    have := List.length_pos_of_ne_nil hne
    simp; omega
  rw [hlen, Bool.true_and, zip_tail_all (fun a b => ltR3 [] a b) mR bs hne]
  have hn : [m] = [mR].map decodeNat := by simp [decodeNat_eq_of_decode hm]
  rw [hn, ← List.map_append]
  refine decide_eq_decide.mpr ?_
  rw [List.isChain_map]
  exact List.IsChain.iff fun a b => by simp [ltR3, ltR]

private theorem sepR_eq {aR CR JR UR bR : List Bool} {a b : ℕ} {C : List (List ℕ)}
    {J : List ℕ} (ha : bitDecode aR = some a) (hC : bitDecode CR = some C)
    (hJ : bitDecode JR = some J) (hb : bitDecode bR = some b) :
    sepR (delimit aR ++ (delimit CR ++ (delimit JR ++ UR))) bR = sepOk C J a b := by
  simp only [sepR, sepOk, firstFrame_delimit, afterFrame_delimit, eqR,
    decodeNat_eq_of_decode ha, decodeNat_eq_of_decode hb]
  congr 1
  refine anyF_decode hJ fun j k hj => ?_
  simp only [sepPtR, firstFrame_delimit, afterFrame_delimit]
  have hd := frameAt_list hC j
  rw [occR_eq ha hd, occR_eq hb hd, decodeNat_eq_of_decode hj]

private theorem rowR_eq {CR JR UR aR : List Bool} {a : ℕ} {C : List (List ℕ)}
    {J U : List ℕ} (hC : bitDecode CR = some C) (hJ : bitDecode JR = some J)
    (hU : bitDecode UR = some U) (ha : bitDecode aR = some a) :
    rowR (delimit CR ++ (delimit JR ++ UR)) aR = U.all fun b => sepOk C J a b := by
  simp only [rowR, afterFrame_delimit]
  exact allF_decode hU fun bR b hb => sepR_eq ha hC hJ hb

private theorem checkRaw_eq {x w : List Bool} {i : MinimumTestSetInstance} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : checkRaw x w = check i c := by
  obtain ⟨n, C, K⟩ := i
  obtain ⟨U, cl, J, kz⟩ := c
  obtain ⟨hn, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hC, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hU, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hcl, hw₂⟩ := decode_pair_fields hw₁
  obtain ⟨hJ, hkz⟩ := decode_pair_fields hw₂
  have hnn := decodeNat_eq_of_decode hn
  have hKn := decodeNat_eq_of_decode hK
  have hkzn := decodeNat_eq_of_decode hkz
  have h0 : decodeNat [] = 0 := rfl
  have hKC : (frameLt (afterFrame (afterFrame x)) (firstFrame (afterFrame x)) ||
      frameCountEq (afterFrame (afterFrame x)) (firstFrame (afterFrame x))) =
        decide (K ≤ C.length) := by
    rw [frameLt_decode hC, frameCountEq_decode hC, hKn]
    by_cases h : K < C.length
    · simp [h, h.le]
    · by_cases h' : C.length = K
      · simp [h']
      · simp only [h, decide_false, h', Bool.false_or]
        exact (decide_eq_false fun hle => h' (le_antisymm hle (not_lt.mp h)).symm).symm
  have hlast : (!ltR (afterFrame (afterFrame x)) (afterFrame (afterFrame (afterFrame w)))) =
      decide (kz ≤ K) := by
    simp only [ltR, hKn, hkzn]
    by_cases h : kz ≤ K
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_le h]
  rw [checkRaw, hKC, hlast, allF_decode hC (fun b a hb => testOkR_eq hn hb), nodupR_eq hC, ltR, h0,
    hKn, frameCountEq_decode hU, hnn, chainR_eq hn hU, frameCountEq_decode hC,
    decodeNat_eq_of_decode hcl, chainR_eq hcl hJ, frameCountEq_decode hJ, hkzn,
    allF_decode hU (fun aR a ha => rowR_eq hC hJ hU ha)]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : MinimumTestSetInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := MinimumTestSetInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyLtR {A B : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B) :
    IsPolyTime fun s => ltR (A s) (B s) := polyNatLt hA hB

private theorem polyEqR {A B : List Bool → List Bool} (hA : IsPolyTime A) (hB : IsPolyTime B) :
    IsPolyTime fun s => eqR (A s) (B s) := polyNatEq hA hB

private theorem polyOccR {P T : List Bool → List Bool} (hP : IsPolyTime P) (hT : IsPolyTime T) :
    IsPolyTime fun s => occR (P s) (T s) :=
  polyAnyF (P := fun c b => eqR b c) (polyEqR polyAfterFrame polyFirstFrame) hP hT

private theorem polyTestOkR : IsPolyTime fun s => testOkR (firstFrame s) (afterFrame s) := by
  have hn := polyFirstFrame
  have ht := polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyNotB (polyFrameLt (polyConst [false, true]) ht))
      (combine Bool.or (polyNotB (polyFrameLt (polyConst [true]) ht))
        (polyLtR (polyFrameAt (polyConst []) ht) (polyFrameAt (polyConst [true]) ht))))
    (polyAllF (P := fun c b => ltR b c) (polyLtR polyAfterFrame polyFirstFrame) hn ht)

private theorem polyNodupR {G : List Bool → List Bool} (hG : IsPolyTime G) :
    IsPolyTime fun s => nodupR (G s) := by
  have hm := hG.comp (Cslib.Complexity.PolynomialEncoding.FrameMap.polyFrameMap
    (frameStep normStep normFinish none) (fun _ => []) (false, none))
  exact (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hm (polyConst [true, true])).comp
    (Cslib.Complexity.PolynomialEncoding.FrameCount.isPolyTime_countCheck false)

private theorem polyChainR {M L : List Bool → List Bool} (hM : IsPolyTime M) (hL : IsPolyTime L) :
    IsPolyTime fun s => chainR (M s) (L s) := by
  have hLt3 : IsPolyTime fun s =>
      ltR3 (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyLtR (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  exact combine Bool.or (hL.comp polyIsEmpty) (polyAll2 hLt3 (polyConst []) hL
    (polyAppend (hL.comp polyAfterFrame) (hM.comp polyDelimit)))

private theorem polyRowR : IsPolyTime fun s => rowR (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hPt : IsPolyTime fun s => sepPtR (firstFrame s) (afterFrame s) := by
    have hC := (hF.comp hA).comp hA
    have hT := polyFrameAt hA hC
    exact combine (fun a b => a != b) (polyOccR (hF.comp hF) hT)
      (polyOccR ((hF.comp hA).comp hF) hT)
  have hSep : IsPolyTime fun s => sepR (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyEqR (hF.comp hF) hA)
      (polyAnyF hPt (polyPack (hF.comp hF) (polyPack hA ((hF.comp hA).comp hF)))
        (((hF.comp hA).comp hA).comp hF))
  exact polyAllF hSep (polyPack hA hF) ((hF.comp hA).comp hA)

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn := hX.comp hF
  have hC := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hU := hW.comp hF
  have hcl := (hW.comp hA).comp hF
  have hJ := ((hW.comp hA).comp hA).comp hF
  have hkz := ((hW.comp hA).comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (combine Bool.and (combine Bool.and (polyAllF polyTestOkR hn hC) (polyNodupR hC))
        (polyLtR (polyConst []) hK))
        (combine Bool.or (polyFrameLt hK hC) (polyFrameCountEq hK hC)))
        (polyFrameCountEq hn hU)) (polyChainR hn hU)) (polyFrameCountEq hcl hC))
        (polyChainR hcl hJ)) (polyFrameCountEq hkz hJ)) (polyNotB (polyLtR hK hkz)))
    (polyAllF polyRowR (polyPack hC (polyPack hJ hU)) hU)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hLN := polyDecodable_list polyDecodable_nat
  have hinst : PolyDecodable MinimumTestSetInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hLN) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod hLN (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hLN polyDecodable_nat))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

/-- **The certificate is short.** On an encoding `x` of an instance whose tests have at most two
elements, the certificate of a separating sublist of the tests is at most `64 (|x| + 1)²` bits
long. -/
private theorem length_certificateOf_le {x : List Bool} {i : MinimumTestSetInstance}
    (hx : bitDecode x = some i) {T : List (List ℕ)} (hT : T.Sublist i.2.1)
    (htests : ∀ c ∈ i.2.1, c.length ≤ 2)
    (hsep : ∀ a < i.1, ∀ b < i.1, a ≠ b → ∃ s ∈ T, (a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s)) :
    (bitEncode (certificateOf i T)).length ≤ 64 * (x.length + 1) ^ 2 := by
  obtain ⟨n, C, K⟩ := i
  dsimp only at hT htests hsep ⊢
  have hCx : C.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hn : n ≤ 2 * C.length + 1 :=
    (le_of_separating (fun s hs => htests s (hT.subset hs)) hsep).trans
      (by have := hT.length_le; omega)
  have hspec := Classical.choose_spec (indices_of_sublist hT)
  obtain ⟨-, hJlt, hJl, -⟩ := hspec
  have hc : certificateOf (n, C, K) T = (List.range n, C.length,
      Classical.choose (indices_of_sublist hT),
      (Classical.choose (indices_of_sublist hT)).length) := by
    simp [certificateOf, hT]
  rw [hc]
  generalize Classical.choose (indices_of_sublist hT) = J at hJlt hJl
  have hTl := hT.length_le
  generalize x.length = X at hCx
  have hU := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    (List.range n) (2 * X + 2) (by simp; omega) (fun a ha => by
      have := List.mem_range.mp ha; omega)
  have hJe := Cslib.Complexity.PolynomialEncoding.bounded_nat_list_encode_length_le
    J (X + 1) (by omega) (fun a ha => by have := hJlt a ha; omega)
  change (delimit (bitEncode (List.range n)) ++ (delimit (bitEncode C.length) ++
    (delimit (bitEncode J) ++ bitEncode J.length))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have h1 : C.length.size ≤ C.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have h2 : J.length.size ≤ J.length := Nat.size_le.mpr Nat.lt_two_pow_self
  nlinarith

/-- **MINIMUM TEST SET with tests of size at most 2 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumTestSetSizeTwo_mem_NP :
    minimumTestSetSizeTwoDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MinimumTestSetInstance) x with
  | none =>
    simp [minimumTestSetSizeTwoDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [minimumTestSetSizeTwoDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, T, hT, hK, hsep⟩
      refine ⟨bitEncode (certificateOf i T), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hT (fun c hc => (hw.2.1 c hc).2) hsep
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact check_complete hw hT hK hsep
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.MinimumTestSetSizeTwo
