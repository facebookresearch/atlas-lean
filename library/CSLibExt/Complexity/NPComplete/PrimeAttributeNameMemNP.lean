/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrimeAttributeNameDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Databases.ClosureCertificates
import Mathlib.Data.Bool.AllAny

/-!
# PRIME ATTRIBUTE NAME belongs to NP

An instance `(n, F, x)` asks whether the name `x` lies in some candidate key for the dependencies
`F` on the attributes `Fin n` (`CSLibExt.Complexity.NPComplete.PrimeAttributeNameDefs`).

A certificate is a triple `(X, C, B)` of a list `X` of names, a list `C` of pairs `(c, r)` of a name
`c` and a rank `r`, and a list `B` of pairs `(b, W)` of a name `b` and a list `W` of names. The
check `check` asks that the instance is well formed, that neither `x` nor any name of `X` is the
first entry of a pair of `C`, and that:

* for every pair `(c, r)` of `C`, some dependency `(L, R)` of `F` has `c ∈ R` and every name of `L`
  in `X` or the first entry of a pair of `C` whose rank is below `r`;
* every name on the right side of a dependency of `F` is the first entry of a pair of `C` or of a
  pair of `B`;
* for every pair `(b, W)` of `B`, `b ∈ W`, every name of `W` is `b` or the first entry of a pair of
  `C`, and every dependency `(L, R)` of `F` has a name of `L` in `W` or no name of `R` in `W`.

* `check_sound`: a passing certificate gives a well-formed instance with a candidate key that
  contains `x`.
* `check_complete`: every well-formed instance with a candidate key containing `x` has an accepted
  certificate `(X, C, B)` in which `X` has at most as many entries as the left sides of `F` have
  together, `C`, `B` and each list in `B` have at most as many entries as the right sides have
  together, all names are below `n` and all ranks are at most `n`. The certificate constructed by
  `check_complete` encodes in at most `8 (|s| + 1)³` bits for the canonical encoding `s` of the
  instance (`length_certificate_le`).
* `primeAttributeName_mem_NP`: PRIME ATTRIBUTE NAME belongs to NP by `mem_NP_of_polyRaw`, which
  handles decoding and canonicalization for the polynomial-time check on typed values.

The ranked condition follows `rankedStep` of
`CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw`. The facts about attribute closures are in
`CSLibExt.Databases.ClosureCertificates`. The layout of the proof is adapted from
`CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolationMemNP`, which follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. The original bit-string verifier
and its time bound followed `ConjunctiveBooleanQueryMemNP.verify` and
`ConjunctiveBooleanQueryMemNP.polyVerify`, respectively.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Cslib.Complexity.PolyTimeKit
open Cslib.Databases

/-! ### The check on decoded instances -/

/-- The certificate `(X, C, B)`: a list `X` of names, a list `C` of pairs `(c, r)` of a name and a
rank, and a list `B` of pairs `(b, W)` of a name and a list of names. -/
private abbrev Certificate := List ℕ × List (ℕ × ℕ) × List (ℕ × List ℕ)

/-- The name `a` is the first entry of a pair of `C`. -/
private def named (C : List (ℕ × ℕ)) (a : ℕ) : Bool := C.any fun q => decide (q.1 = a)

/-- Every name on the right side of the dependency `p` is the first entry of a pair of `C` or of a
pair of `B`. -/
private def coveredOk (C : List (ℕ × ℕ)) (B : List (ℕ × List ℕ)) (p : List ℕ × List ℕ) : Bool :=
  p.2.all fun r => named C r || B.any fun e => decide (e.1 = r)

/-- The pair `e = (b, W)` has `b ∈ W`, every name of `W` equal to `b` or the first entry of a pair
of `C`, and every dependency `(L, R)` of `F` with a name of `L` in `W` or no name of `R` in `W`. -/
private def witnessOk (F : List (List ℕ × List ℕ)) (C : List (ℕ × ℕ)) (e : ℕ × List ℕ) : Bool :=
  e.2.contains e.1 && e.2.all (fun w => decide (w = e.1) || named C w) &&
    F.all fun p => p.1.any (fun l => e.2.contains l) || p.2.all fun r => !e.2.contains r

/-- The check of a certificate `(X, C, B)` against a decoded instance `(n, F, x)`. -/
private def check : PrimeAttributeNameInstance → Certificate → Bool
  | (n, F, x), (X, C, B) =>
    (F.all fun p => p.1.all (fun a => decide (a < n)) && p.2.all fun a => decide (a < n)) &&
      decide (x < n) && !named C x && X.all (fun a => !named C a) &&
      (C.all fun q => F.any fun p => decide (q.1 ∈ p.2) && p.1.all fun l =>
        decide (l ∈ X) || C.any fun t => decide (t.1 = l ∧ t.2 < q.2)) &&
      F.all (fun p => coveredOk C B p) && B.all (fun e => witnessOk F C e)

private theorem coveredOk_eq_true {C : List (ℕ × ℕ)} {B : List (ℕ × List ℕ)}
    {p : List ℕ × List ℕ} :
    coveredOk C B p = true ↔ ∀ r ∈ p.2, named C r = true ∨ ∃ e ∈ B, e.1 = r := by
  simp only [coveredOk, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]

private theorem witnessOk_eq_true {F : List (List ℕ × List ℕ)} {C : List (ℕ × ℕ)}
    {e : ℕ × List ℕ} :
    witnessOk F C e = true ↔ e.1 ∈ e.2 ∧ (∀ w ∈ e.2, w = e.1 ∨ named C w = true) ∧
      ∀ p ∈ F, (∃ l ∈ p.1, l ∈ e.2) ∨ ∀ r ∈ p.2, r ∉ e.2 := by
  simp only [witnessOk, Bool.and_eq_true, List.contains_eq_mem, List.all_eq_true,
    Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, and_assoc]

private theorem check_eq_true {n : ℕ} {F : List (List ℕ × List ℕ)} {x : ℕ} {X : List ℕ}
    {C : List (ℕ × ℕ)} {B : List (ℕ × List ℕ)} :
    check (n, F, x) (X, C, B) = true ↔
      WellFormed (n, F, x) ∧ named C x = false ∧ (∀ a ∈ X, named C a = false) ∧
        (∀ q ∈ C, ∃ p ∈ F, q.1 ∈ p.2 ∧ ∀ l ∈ p.1, l ∈ X ∨ ∃ t ∈ C, t.1 = l ∧ t.2 < q.2) ∧
        (∀ p ∈ F, coveredOk C B p = true) ∧ ∀ e ∈ B, witnessOk F C e = true := by
  simp only [check, WellFormed, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc]

/-- **Soundness.** A passing certificate gives a well-formed instance with a candidate key that
contains `x`. -/
private theorem check_sound {n : ℕ} {F : List (List ℕ × List ℕ)} {x : ℕ} {w : Certificate}
    (h : check (n, F, x) w = true) :
    WellFormed (n, F, x) ∧ PrimeAttributeNameFeasible (n, F, x) := by
  obtain ⟨X, C, B⟩ := w
  obtain ⟨hwf, hxC, hXC, hrank, hcov, hwit⟩ := check_eq_true.mp h
  refine ⟨hwf, ?_⟩
  obtain ⟨hFn, hxn⟩ := hwf
  -- the key: the attributes named by no pair of `C`
  let K : Finset (Fin n) := Finset.univ.filter fun a => named C a = false
  have hK : ∀ a : Fin n, a ∈ K ↔ named C a = false := fun a => by simp [K]
  -- the pairs of `C` form a ranked derivation from `K`
  have hR : ∀ (a : Fin n) (k : ℕ), (∃ q ∈ C, q.1 = a ∧ q.2 = k) →
      ∃ g ∈ deps n F, a ∈ g.rhs ∧
        ∀ b ∈ g.lhs, b ∈ K ∨ ∃ k' < k, ∃ q ∈ C, q.1 = b ∧ q.2 = k' := by
    rintro a k ⟨q, hq, hqa, rfl⟩
    obtain ⟨p, hp, hq1, hlhs⟩ := hrank q hq
    rw [hqa] at hq1
    refine ⟨⟨attrs n p.1, attrs n p.2⟩, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩),
      by simpa [attrs] using hq1, fun b hb => ?_⟩
    rcases hlhs b (by simpa [attrs] using hb) with hbX | ⟨q', hq', hq'b, hlt⟩
    · exact Or.inl ((hK b).mpr (hXC _ hbX))
    · exact Or.inr ⟨q'.2, hlt, q', hq', hq'b, rfl⟩
  have hsk : IsSuperkey (deps n F) K := by
    refine isSuperkey_iff_attrClosure.mpr (Finset.eq_univ_iff_forall.mpr fun a => ?_)
    cases haC : named C a with
    | false => exact subset_attrClosure _ _ ((hK a).mpr haC)
    | true =>
      obtain ⟨q, hq, hqa⟩ := List.any_iff_exists_prop.mp haC
      exact mem_attrClosure_of_ranked hR ⟨q, hq, hqa, rfl⟩
  refine ⟨K, isCandidateKey_iff.mpr ⟨hsk, fun b hb hsk' => ?_⟩, ⟨x, hxn⟩, (hK _).mpr hxC, rfl⟩
  have hbcl : b ∈ attrClosure (deps n F) (K.erase b) := by
    rw [isSuperkey_iff_attrClosure.mp hsk']
    exact Finset.mem_univ b
  by_cases hbR : ∃ p ∈ F, (b : ℕ) ∈ p.2
  · -- a pair `(b, W)` of `B`: the attributes outside `W` form a closed set without `b`
    obtain ⟨p, hp, hbp⟩ := hbR
    obtain ⟨e, he, heb⟩ : ∃ e ∈ B, e.1 = b := by
      rcases coveredOk_eq_true.mp (hcov p hp) b hbp with h' | h'
      · rw [(hK b).mp hb] at h'
        exact absurd h' Bool.false_ne_true
      · exact h'
    obtain ⟨hbW, hWC, hcl⟩ := witnessOk_eq_true.mp (hwit e he)
    let Z : Finset (Fin n) := Finset.univ.filter fun a => (a : ℕ) ∉ e.2
    have hZ : ∀ a : Fin n, a ∈ Z ↔ (a : ℕ) ∉ e.2 := fun a => by simp [Z]
    have hKZ : K.erase b ⊆ Z := by
      intro a ha
      obtain ⟨hab, haK⟩ := Finset.mem_erase.mp ha
      refine (hZ a).mpr fun haW => ?_
      rcases hWC _ haW with h' | h'
      · exact hab (Fin.ext (h'.trans heb))
      · rw [(hK a).mp haK] at h'
        exact Bool.false_ne_true h'
    have hclosed : ∀ g ∈ deps n F, g.lhs ⊆ Z → g.rhs ⊆ Z := by
      intro g hg hl
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
      rcases hcl p' hp' with ⟨l, hl', hlW⟩ | hall
      · have hln : l < n := (hFn p' hp').1 l hl'
        exact absurd hlW ((hZ ⟨l, hln⟩).mp (hl (by simpa [attrs] using hl')))
      · intro a ha
        exact (hZ a).mpr (hall _ (by simpa [attrs] using ha))
    exact (hZ b).mp (attrClosure_subset_of_closed hKZ hclosed hbcl) (heb ▸ hbW)
  · -- `b` lies on no right side: the attributes other than `b` form a closed set
    have hclosed : ∀ g ∈ deps n F, g.lhs ⊆ Finset.univ.erase b →
        g.rhs ⊆ Finset.univ.erase b := by
      intro g hg _ a ha
      obtain ⟨p', hp', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
      refine Finset.mem_erase.mpr ⟨fun hab => hbR ⟨p', hp', ?_⟩, Finset.mem_univ a⟩
      rw [← hab]
      simpa [attrs] using ha
    exact Finset.notMem_erase b _ (attrClosure_subset_of_closed
      (Finset.erase_subset_erase b (Finset.subset_univ K)) hclosed hbcl)

/-- **Completeness.** A well-formed instance `(n, F, x)` with a candidate key that contains `x`
passes a certificate `(X, C, B)` in which `X` has at most as many entries as the left sides of the
dependencies of `F` have together, `C`, `B` and the list of every pair of `B` have at most as many
entries as the right sides have together, every name is below `n`, and every rank is at most
`n`. -/
private theorem check_complete {n : ℕ} {F : List (List ℕ × List ℕ)} {x : ℕ}
    (hwf : WellFormed (n, F, x)) (hfeas : PrimeAttributeNameFeasible (n, F, x)) :
    ∃ w : Certificate, check (n, F, x) w = true ∧
      w.1.length ≤ (F.map fun p => p.1.length).sum ∧ (∀ a ∈ w.1, a < n) ∧
      w.2.1.length ≤ (F.map fun p => p.2.length).sum ∧ (∀ q ∈ w.2.1, q.1 < n ∧ q.2 ≤ n) ∧
      w.2.2.length ≤ (F.map fun p => p.2.length).sum ∧
      ∀ e ∈ w.2.2, e.1 < n ∧ e.2.length ≤ (F.map fun p => p.2.length).sum ∧ ∀ a ∈ e.2, a < n := by
  classical
  obtain ⟨hFn, hxn⟩ := hwf
  obtain ⟨K, hK, a₀, ha₀K, ha₀x⟩ := hfeas
  obtain ⟨hsk, hmin⟩ := isCandidateKey_iff.mp hK
  set G := deps n F with hG
  have hcl : attrClosure G K = Finset.univ := isSuperkey_iff_attrClosure.mp hsk
  obtain ⟨r, hr_le, hr⟩ := exists_attrClosure_rank G K
  -- the names on left sides and on right sides
  set Ls := F.flatMap Prod.fst with hLs
  set Rs := F.flatMap Prod.snd with hRs
  have hLs_len : Ls.length = (F.map fun p => p.1.length).sum := by
    rw [hLs, List.length_flatMap]
  have hRs_len : Rs.length = (F.map fun p => p.2.length).sum := by
    rw [hRs, List.length_flatMap]
  -- every attribute outside `K` lies on a right side
  have hout : ∀ a : Fin n, a ∉ K → (a : ℕ) ∈ Rs := by
    intro a haK
    obtain ⟨g, hg, hag, -⟩ := hr a (hcl ▸ Finset.mem_univ a) haK
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    exact List.mem_flatMap.mpr ⟨p, hp, by simpa [attrs] using hag⟩
  let rk : ℕ → ℕ := fun a => if h : a < n then r ⟨a, h⟩ else 0
  let Xl : List ℕ := Ls.filter fun a => decide (∃ h : a < n, (⟨a, h⟩ : Fin n) ∈ K)
  let Cl : List (ℕ × ℕ) :=
    (Rs.filter fun a => decide (∃ h : a < n, (⟨a, h⟩ : Fin n) ∉ K)).map fun a => (a, rk a)
  let Wl : ℕ → List ℕ := fun b => if hb : b < n then
    Rs.filter fun a => decide (∃ h : a < n, (⟨a, h⟩ : Fin n) ∉ attrClosure G (K.erase ⟨b, hb⟩))
    else []
  let Bl : List (ℕ × List ℕ) :=
    (Rs.filter fun b => decide (∃ h : b < n, (⟨b, h⟩ : Fin n) ∈ K)).map fun b => (b, Wl b)
  have hXl : ∀ a ∈ Xl, ∃ h : a < n, (⟨a, h⟩ : Fin n) ∈ K := by
    intro a ha
    simp only [Xl, List.mem_filter, decide_eq_true_eq] at ha
    exact ha.2
  have hCl : ∀ q ∈ Cl, ∃ h : q.1 < n, (⟨q.1, h⟩ : Fin n) ∉ K ∧ q.2 = r ⟨q.1, h⟩ := by
    intro q hq
    simp only [Cl, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
    obtain ⟨a, ⟨-, h, haK⟩, rfl⟩ := hq
    exact ⟨h, haK, by simp [rk, h]⟩
  have hnamed : ∀ a (h : a < n), named Cl a = true ↔ (⟨a, h⟩ : Fin n) ∉ K := by
    intro a h
    rw [named, List.any_iff_exists_prop]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h', hqK, -⟩ := hCl q hq
      exact hqK
    · intro haK
      exact ⟨(a, rk a), List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨hout _ haK,
        decide_eq_true ⟨h, haK⟩⟩, rfl⟩, rfl⟩
  have hWl : ∀ b (hb : b < n) a, a ∈ Wl b ↔
      a ∈ Rs ∧ ∃ h : a < n, (⟨a, h⟩ : Fin n) ∉ attrClosure G (K.erase ⟨b, hb⟩) := by
    intro b hb a
    simp only [Wl, hb, dite_true, List.mem_filter, decide_eq_true_eq]
  have hBl : ∀ e ∈ Bl, ∃ hb : e.1 < n, e.1 ∈ Rs ∧ (⟨e.1, hb⟩ : Fin n) ∈ K ∧ e.2 = Wl e.1 := by
    intro e he
    simp only [Bl, List.mem_map, List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨b, ⟨hbRs, hb, hbK⟩, rfl⟩ := he
    exact ⟨hb, hbRs, hbK, rfl⟩
  refine ⟨(Xl, Cl, Bl), check_eq_true.mpr ⟨⟨hFn, hxn⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · -- `x` is in `K`
    have hx : (⟨x, hxn⟩ : Fin n) ∈ K := by
      have he : a₀ = ⟨x, hxn⟩ := Fin.ext ha₀x
      exact he ▸ ha₀K
    exact Bool.eq_false_iff.mpr fun h' => (hnamed x hxn).mp h' hx
  · -- the names of `Xl` are in `K`
    intro a ha
    obtain ⟨h, haK⟩ := hXl a ha
    exact Bool.eq_false_iff.mpr fun h' => (hnamed a h).mp h' haK
  · -- the ranked steps
    intro q hq
    obtain ⟨hqn, hqK, hq2⟩ := hCl q hq
    obtain ⟨g, hg, hqg, hlhs⟩ := hr _ (hcl ▸ Finset.mem_univ _) hqK
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    refine ⟨p, hp, by simpa [attrs] using hqg, fun l hl => ?_⟩
    have hln : l < n := (hFn p hp).1 l hl
    by_cases hlK : (⟨l, hln⟩ : Fin n) ∈ K
    · exact Or.inl (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨p, hp, hl⟩,
        decide_eq_true ⟨hln, hlK⟩⟩)
    · refine Or.inr ⟨(l, rk l), List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hout _ hlK,
        decide_eq_true ⟨hln, hlK⟩⟩, rfl⟩, rfl, ?_⟩
      rw [hq2]
      simpa [rk, hln] using (hlhs ⟨l, hln⟩ (by simpa [attrs] using hl)).2
  · -- every right-side name is named by `Cl` or by `Bl`
    intro p hp
    refine coveredOk_eq_true.mpr fun a ha => ?_
    have han : a < n := (hFn p hp).2 a ha
    by_cases haK : (⟨a, han⟩ : Fin n) ∈ K
    · exact Or.inr ⟨(a, Wl a), List.mem_map.mpr ⟨a, List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨p, hp, ha⟩, decide_eq_true ⟨han, haK⟩⟩, rfl⟩, rfl⟩
    · exact Or.inl ((hnamed a han).mpr haK)
  · -- the pairs of `Bl`
    intro e he
    obtain ⟨hb, hbRs, hbK, he2⟩ := hBl e he
    obtain ⟨b, W⟩ := e
    dsimp only at hb hbRs hbK he2 ⊢
    subst he2
    set Kb := K.erase ⟨b, hb⟩ with hKb
    -- `b` lies outside the closure of `K \ {b}`, since `K` is a candidate key
    have hbcl : (⟨b, hb⟩ : Fin n) ∉ attrClosure G Kb := by
      intro hbin
      have hKsub : K ⊆ attrClosure G Kb := by
        intro a haK
        by_cases hab : a = ⟨b, hb⟩
        · exact hab ▸ hbin
        · exact subset_attrClosure G Kb (Finset.mem_erase.mpr ⟨hab, haK⟩)
      exact hmin _ hbK (((derives_attrClosure G Kb).trans (Derives.refl hKsub)).trans hsk)
    refine witnessOk_eq_true.mpr ⟨(hWl b hb b).mpr ⟨hbRs, hb, hbcl⟩, fun a ha => ?_,
      fun p hp => ?_⟩
    · obtain ⟨-, han, hacl⟩ := (hWl b hb a).mp ha
      by_cases hab : a = b
      · exact Or.inl hab
      · refine Or.inr ((hnamed a han).mpr fun haK => hacl (subset_attrClosure G Kb ?_))
        exact Finset.mem_erase.mpr ⟨fun h' => hab (congrArg Fin.val h'), haK⟩
    · by_cases hsub : attrs n p.1 ⊆ attrClosure G Kb
      · refine Or.inr fun a ha haW => ?_
        obtain ⟨-, han, hacl⟩ := (hWl b hb a).mp haW
        exact hacl (rhs_subset_attrClosure (g := ⟨attrs n p.1, attrs n p.2⟩)
          (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)) hsub (by simpa [attrs] using ha))
      · obtain ⟨a, ha, hacl⟩ := Finset.not_subset.mp hsub
        refine Or.inl ⟨a, by simpa [attrs] using ha, (hWl b hb a).mpr ⟨?_, a.isLt, hacl⟩⟩
        -- an attribute outside the closure of `K \ {b}` is `b` or outside `K`
        by_cases hab : a = ⟨b, hb⟩
        · rw [hab]
          exact hbRs
        · exact hout a fun haK =>
            hacl (subset_attrClosure G Kb (Finset.mem_erase.mpr ⟨hab, haK⟩))
  · -- the length of `Xl`
    exact (List.length_filter_le _ _).trans hLs_len.le
  · intro a ha
    obtain ⟨h, -⟩ := hXl a ha
    exact h
  · -- the length of `Cl`
    simp only [Cl, List.length_map]
    exact (List.length_filter_le _ _).trans hRs_len.le
  · intro q hq
    obtain ⟨h, -, hq2⟩ := hCl q hq
    refine ⟨h, ?_⟩
    rw [hq2]
    simpa using hr_le ⟨q.1, h⟩
  · -- the length of `Bl`
    simp only [Bl, List.length_map]
    exact (List.length_filter_le _ _).trans hRs_len.le
  · intro e he
    obtain ⟨hb, -, -, he2⟩ := hBl e he
    refine ⟨hb, ?_, fun a ha => ?_⟩
    · rw [he2]
      simp only [Wl, hb, dite_true]
      exact (List.length_filter_le _ _).trans hRs_len.le
    · rw [he2] at ha
      obtain ⟨-, han, -⟩ := (hWl e.1 hb a).mp ha
      exact han

/-! ### Encoding length of the witness constructed by `check_complete` -/

/-- For the instance `(n, F, x)`, let `s` be its canonical encoding. Suppose `X` has at most as
many entries as the left sides of `F` have together, `C`, `B` and each list in `B` have at most as
many entries as the right sides have together, every name in `(X, C, B)` is below `n` and every
rank is at most `n`. Then `(X, C, B)` encodes in at most `8 (|s| + 1)³` bits. -/
private theorem length_certificate_le {n : ℕ} {F : List (List ℕ × List ℕ)} (x : ℕ) {w : Certificate}
    (hX : w.1.length ≤ (F.map fun p => p.1.length).sum) (hXn : ∀ a ∈ w.1, a < n)
    (hC : w.2.1.length ≤ (F.map fun p => p.2.length).sum) (hCn : ∀ q ∈ w.2.1, q.1 < n ∧ q.2 ≤ n)
    (hB : w.2.2.length ≤ (F.map fun p => p.2.length).sum)
    (hBn : ∀ e ∈ w.2.2, e.1 < n ∧ e.2.length ≤ (F.map fun p => p.2.length).sum ∧
      ∀ a ∈ e.2, a < n) :
    (bitEncode w).length ≤ 8 * ((bitEncode (n, F, x)).length + 1) ^ 3 := by
  obtain ⟨X, C, B⟩ := w
  dsimp only at hX hXn hC hCn hB hBn
  set L := (bitEncode (n, F, x)).length with hL
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hL
  have hn : n.size ≤ L := by omega
  have hF : (bitEncode F).length ≤ L := by omega
  have hl : (F.map fun p => p.1.length).sum ≤ L :=
    (sum_le_of_decode (fun p => p.1.length) (fun _ _ h => decoded_fst_list_length_le h)
      (bitDecode_bitEncode F)).trans hF
  have hr : (F.map fun p => p.2.length).sum ≤ L :=
    (sum_le_of_decode (fun p => p.2.length) (fun _ _ h => decoded_snd_list_length_le h)
      (bitDecode_bitEncode F)).trans hF
  have hXe := (list_nat_encode_length_le X L fun a ha =>
    (Nat.size_le_size (hXn a ha).le).trans hn).trans (Nat.mul_le_mul_right _ (hX.trans hl))
  have hCe := (length_bitEncode_list_le (l := C) (m := 3 * L + 1) fun q hq => by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₁ := Nat.size_le_size (hCn q hq).1.le
    have h₂ := Nat.size_le_size (hCn q hq).2
    omega).trans (Nat.mul_le_mul_right _ (hC.trans hr))
  have hBe := (length_bitEncode_list_le (l := B) (m := (L + 1) * (2 * L + 1)) fun e he => by
    obtain ⟨hb, hlen, hW⟩ := hBn e he
    have hWe := (list_nat_encode_length_le e.2 L fun a ha =>
      (Nat.size_le_size (hW a ha).le).trans hn).trans (Nat.mul_le_mul_right _ (hlen.trans hr))
    have h₁ := Nat.size_le_size hb.le
    rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode, Nat.add_mul, Nat.one_mul]
    omega).trans (Nat.mul_le_mul_right _ (hB.trans hr))
  simp only [length_bitEncode_prod]
  nlinarith only [hXe, hCe, hBe, Nat.zero_le (L * L * L), Nat.zero_le (L * L), Nat.zero_le L]

/-! ### Membership in NP -/

/-- **PRIME ATTRIBUTE NAME belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem primeAttributeName_mem_NP :
    primeAttributeNameDec ∈ Cslib.Complexity.NP := by
  classical
  have hV : PolyRaw (fun z : PrimeAttributeNameInstance × Certificate => check z.1 z.2) := by
    simp only [check, coveredOk, witnessOk, named, List.contains_eq_mem]
    fun_prop
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ PrimeAttributeNameFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) polyDecodable_nat))
    (polyCanonical_prod hc (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat hc))))
    (polyDecodable_prod hd (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat hd))))
    ?_ hV (fun ⟨_, _, _⟩ _ h => check_sound h) (Polynomial.C 8 * (Polynomial.X + 1) ^ 3) ?_
  · intro s
    cases hs : bitDecode (α := PrimeAttributeNameInstance) s <;> simp [primeAttributeNameDec, hs]
  · rintro ⟨n, F, x⟩ ⟨hwf, hfeas⟩
    obtain ⟨w, hcheck, hX, hXn, hC, hCn, hB, hBn⟩ := check_complete hwf hfeas
    exact ⟨w, hcheck, by simpa using length_certificate_le x hX hXn hC hCn hB hBn⟩

end MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName
