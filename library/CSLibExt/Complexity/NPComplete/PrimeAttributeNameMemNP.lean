/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PrimeAttributeNameDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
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

* every pair `(c, r)` of `C` passes `ClosureCertificatesRaw.rankedStep`: some dependency `(L, R)` of
  `F` has `c ∈ R` and every name of `L` in `X` or the first entry of a pair of `C` whose rank is
  below `r`;
* every name on the right side of a dependency of `F` is the first entry of a pair of `C` or of a
  pair of `B`;
* for every pair `(b, W)` of `B`, `b ∈ W`, every name of `W` is `b` or the first entry of a pair of
  `C`, and every dependency `(L, R)` of `F` has a name of `L` in `W` or no name of `R` in `W`.

* `check_sound`: a passing certificate gives a well-formed instance with a candidate key that
  contains `x`.
* `check_complete`: a well-formed instance with a candidate key that contains `x` passes a
  certificate whose list `X` has at most as many entries as the left sides of the dependencies of
  `F` have together, whose list `C`, list `B` and list of every pair of `B` have at most as many
  entries as the right sides have together, whose names are below `n` and whose ranks are at most
  `n`. Such a certificate has at most `8 (|s| + 1)³` bits on an encoding `s` of the instance
  (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyVerify`); `checkRaw_eq` relates
  it to `check`.
* `primeAttributeName_mem_NP`: PRIME ATTRIBUTE NAME belongs to NP.

The ranked steps and their raw forms are `rankedStep` and `rankedStepRaw` of
`CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw`, and the facts about attribute closures that
the proofs use are in `CSLibExt.Databases.ClosureCertificates`. The layout of the proof (a check on
decoded instances, its raw form built from the loops of `FrameLoop`, `checkRaw_eq`, `verify`,
`polyVerify`, the certificate bound and the proof of membership) is adapted from
`CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolationMemNP`, which follows
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Databases MetaMathlibExt.Complexity.NPComplete.ClosureCertificatesRaw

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
    F.all fun p => p.1.any e.2.contains || p.2.all fun r => !e.2.contains r

/-- The check of a certificate `(X, C, B)` against a decoded instance `(n, F, x)`. -/
private def check : PrimeAttributeNameInstance → Certificate → Bool
  | (n, F, x), (X, C, B) =>
    (F.all fun p => p.1.all (fun a => decide (a < n)) && p.2.all fun a => decide (a < n)) &&
      decide (x < n) && !named C x && X.all (fun a => !named C a) && C.all (rankedStep F X C) &&
      F.all (coveredOk C B) && B.all (witnessOk F C)

private theorem coveredOk_eq_true {C : List (ℕ × ℕ)} {B : List (ℕ × List ℕ)}
    {p : List ℕ × List ℕ} :
    coveredOk C B p = true ↔ ∀ r ∈ p.2, named C r = true ∨ ∃ e ∈ B, e.1 = r := by
  simp only [coveredOk, List.all_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]

private theorem witnessOk_eq_true {F : List (List ℕ × List ℕ)} {C : List (ℕ × ℕ)}
    {e : ℕ × List ℕ} :
    witnessOk F C e = true ↔ e.1 ∈ e.2 ∧ (∀ w ∈ e.2, w = e.1 ∨ named C w = true) ∧
      ∀ p ∈ F, (∃ l ∈ p.1, l ∈ e.2) ∨ ∀ r ∈ p.2, r ∉ e.2 := by
  have hn : ∀ r, (!e.2.contains r) = true ↔ r ∉ e.2 := fun r => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
  simp only [witnessOk, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, hn, and_assoc]

private theorem check_eq_true {n : ℕ} {F : List (List ℕ × List ℕ)} {x : ℕ} {X : List ℕ}
    {C : List (ℕ × ℕ)} {B : List (ℕ × List ℕ)} :
    check (n, F, x) (X, C, B) = true ↔
      WellFormed (n, F, x) ∧ named C x = false ∧ (∀ a ∈ X, named C a = false) ∧
        (∀ q ∈ C, rankedStep F X C q = true) ∧ (∀ p ∈ F, coveredOk C B p = true) ∧
        ∀ e ∈ B, witnessOk F C e = true := by
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', and_assoc]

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
    obtain ⟨p, hp, hq1, hlhs⟩ := rankedStep_eq_true.mp (hrank q hq)
    refine ⟨_, mem_deps.mpr ⟨p, hp, rfl⟩, mem_attrs.mpr (hqa ▸ hq1), fun b hb => ?_⟩
    rcases hlhs b (mem_attrs.mp hb) with hbX | ⟨q', hq', hq'b, hlt⟩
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
      obtain ⟨p', hp', rfl⟩ := mem_deps.mp hg
      rcases hcl p' hp' with ⟨l, hl', hlW⟩ | hall
      · have hln : l < n := (hFn p' hp').1 l hl'
        exact absurd hlW ((hZ ⟨l, hln⟩).mp (hl (mem_attrs.mpr hl')))
      · intro a ha
        exact (hZ a).mpr (hall _ (mem_attrs.mp ha))
    exact (hZ b).mp (attrClosure_subset_of_closed hKZ hclosed hbcl) (heb ▸ hbW)
  · -- `b` lies on no right side: the attributes other than `b` form a closed set
    have hclosed : ∀ g ∈ deps n F, g.lhs ⊆ Finset.univ.erase b →
        g.rhs ⊆ Finset.univ.erase b := by
      intro g hg _ a ha
      obtain ⟨p', hp', rfl⟩ := mem_deps.mp hg
      refine Finset.mem_erase.mpr ⟨fun hab => hbR ⟨p', hp', ?_⟩, Finset.mem_univ a⟩
      rw [← hab]
      exact mem_attrs.mp ha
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
    obtain ⟨p, hp, rfl⟩ := mem_deps.mp hg
    exact List.mem_flatMap.mpr ⟨p, hp, mem_attrs.mp hag⟩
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
    obtain ⟨p, hp, rfl⟩ := mem_deps.mp hg
    refine rankedStep_eq_true.mpr ⟨p, hp, mem_attrs.mp hqg, fun l hl => ?_⟩
    have hln : l < n := (hFn p hp).1 l hl
    by_cases hlK : (⟨l, hln⟩ : Fin n) ∈ K
    · exact Or.inl (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨p, hp, hl⟩,
        decide_eq_true ⟨hln, hlK⟩⟩)
    · refine Or.inr ⟨(l, rk l), List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hout _ hlK,
        decide_eq_true ⟨hln, hlK⟩⟩, rfl⟩, rfl, ?_⟩
      rw [hq2]
      simpa [rk, hln] using (hlhs ⟨l, hln⟩ (mem_attrs.mpr hl)).2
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
          (mem_deps.mpr ⟨p, hp, rfl⟩) hsub (mem_attrs.mpr ha))
      · obtain ⟨a, ha, hacl⟩ := Finset.not_subset.mp hsub
        refine Or.inl ⟨a, mem_attrs.mp ha, (hWl b hb a).mpr ⟨?_, a.isLt, hacl⟩⟩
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

/-! ### The certificate is short -/

/-- **The certificate is short.** Let `s` be a bit string that decodes as `(n, F, x)`. A
certificate `(X, C, B)` in which `X` has at most as many entries as the left sides of the
dependencies of `F` have together, `C`, `B` and the list of every pair of `B` have at most as many
entries as the right sides have together, every name is below `n`, and every rank is at most `n` has
an encoding of at most `8 (|s| + 1)³` bits. -/
private theorem length_certificate_le {s : List Bool} {n : ℕ} {F : List (List ℕ × List ℕ)}
    {x : ℕ} (hs : bitDecode s = some (n, F, x)) {w : Certificate}
    (hX : w.1.length ≤ (F.map fun p => p.1.length).sum) (hXn : ∀ a ∈ w.1, a < n)
    (hC : w.2.1.length ≤ (F.map fun p => p.2.length).sum) (hCn : ∀ q ∈ w.2.1, q.1 < n ∧ q.2 ≤ n)
    (hB : w.2.2.length ≤ (F.map fun p => p.2.length).sum)
    (hBn : ∀ e ∈ w.2.2, e.1 < n ∧ e.2.length ≤ (F.map fun p => p.2.length).sum ∧
      ∀ a ∈ e.2, a < n) :
    (bitEncode w).length ≤ 8 * (s.length + 1) ^ 3 := by
  obtain ⟨X, C, B⟩ := w
  obtain ⟨Np, r, rfl, hNp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hs
  obtain ⟨Fp, Xp, rfl, hFp, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  dsimp only at hX hXn hC hCn hB hBn
  have hsn : n.size ≤ Np.length + 1 := by
    have h := MinimumEquivalentDigraph.size_decodeNat_le Np
    rwa [(Option.some.inj hNp : decodeNat Np = n)] at h
  have hLsum : (F.map fun p => p.1.length).sum ≤ Fp.length :=
    sum_le_of_decode (fun p => p.1.length)
      (fun _ _ hb => Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hb) hFp
  have hRsum : (F.map fun p => p.2.length).sum ≤ Fp.length :=
    sum_le_of_decode (fun p => p.2.length)
      (fun _ _ hb => Cslib.Complexity.PolynomialEncoding.decoded_snd_list_length_le hb) hFp
  set P := (F.map fun p => p.1.length).sum with hPdef
  set R := (F.map fun p => p.2.length).sum with hRdef
  set m := n.size with hm
  have hXe := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le X m
    fun a ha => Nat.size_le_size (hXn a ha).le
  have hCe := MinimumEquivalentDigraph.length_encode_list_le C (3 * m + 1) fun q hq => by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₁ := Nat.size_le_size (hCn q hq).1.le
    have h₂ := Nat.size_le_size (hCn q hq).2
    omega
  have hBe := MinimumEquivalentDigraph.length_encode_list_le B ((R + 1) * (2 * m + 1))
    fun e he => by
      obtain ⟨hb, hlen, hW⟩ := hBn e he
      have hWe := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le e.2 m
        fun a ha => Nat.size_le_size (hW a ha).le
      change (delimit (bitEncode e.1) ++ bitEncode e.2).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      have h₁ := Nat.size_le_size hb.le
      have h₂ : e.2.length * (2 * m + 1) ≤ R * (2 * m + 1) := Nat.mul_le_mul_right _ hlen
      nlinarith
  have hlen : (bitEncode (X, C, B)).length =
      2 * (bitEncode X).length + 1 + (2 * (bitEncode C).length + 1 + (bitEncode B).length) := by
    change (delimit (bitEncode X) ++ (delimit (bitEncode C) ++ bitEncode B)).length = _
    simp only [List.length_append, length_delimit]
  rw [hlen]
  set L := (delimit Np ++ (delimit Fp ++ Xp)).length with hL
  have hLe : L = 2 * Np.length + 1 + (2 * Fp.length + 1 + Xp.length) := by
    simp only [hL, List.length_append, length_delimit]
  have hmL : m ≤ L := by omega
  have hPL : P ≤ L := by omega
  have hRL : R ≤ L := by omega
  have h₀ : X.length * (2 * m + 1) ≤ L * (2 * L + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h₁ : C.length * (2 * (3 * m + 1) + 1) ≤ L * (6 * L + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : B.length * (2 * ((R + 1) * (2 * m + 1)) + 1) ≤
      L * (2 * ((L + 1) * (2 * L + 1)) + 1) :=
    Nat.mul_le_mul (by omega) (by nlinarith)
  calc 2 * (bitEncode X).length + 1 + (2 * (bitEncode C).length + 1 + (bitEncode B).length)
      ≤ 2 * (L * (2 * L + 1)) + 1 + (2 * (L * (6 * L + 3)) + 1 +
          L * (2 * ((L + 1) * (2 * L + 1)) + 1)) := by linarith
    _ ≤ 8 * (L + 1) ^ 3 := by nlinarith [Nat.zero_le (L * L * L), Nat.zero_le (L * L)]

/-! ### The check on raw bit strings -/

/-- The name `r` is the first entry of a pair of `C` or of a pair of `B`, read on
`delimit (delimit C ++ B) ++ r`. -/
private def coverRaw (c r : List Bool) : Bool :=
  anyF fstEqRaw r (firstFrame c) || anyF fstEqRaw r (afterFrame c)

/-- `coveredOk`, read on `delimit (delimit C ++ B) ++ p`. -/
private def coveredRaw (c p : List Bool) : Bool := allF coverRaw c (afterFrame p)

/-- The name `w` is `b` or the first entry of a pair of `C`, read on
`delimit (delimit b ++ C) ++ w`. -/
private def inWRaw (c w : List Bool) : Bool :=
  decide (decodeNat w = decodeNat (firstFrame c)) || anyF fstEqRaw w (afterFrame c)

/-- The dependency `p` has a name of its left side listed in `W` or no name of its right side
listed in `W`, read on `delimit W ++ p`. -/
private def avoidsRaw (W p : List Bool) : Bool :=
  anyF natMemRaw W (firstFrame p) || allF (fun W r => !natMemRaw W r) W (afterFrame p)

/-- `witnessOk`, read on `delimit (delimit F ++ C) ++ e`. -/
private def witnessRaw (c e : List Bool) : Bool :=
  natMemRaw (afterFrame e) (firstFrame e) &&
    allF inWRaw (delimit (firstFrame e) ++ afterFrame c) (afterFrame e) &&
    allF avoidsRaw (afterFrame e) (firstFrame c)

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF fdBelowRaw (firstFrame x) (firstFrame (afterFrame x)) &&
    decide (decodeNat (afterFrame (afterFrame x)) < decodeNat (firstFrame x)) &&
    !anyF fstEqRaw (afterFrame (afterFrame x)) (firstFrame (afterFrame w)) &&
    allF (fun Cr a => !anyF fstEqRaw a Cr) (firstFrame (afterFrame w)) (firstFrame w) &&
    allF rankedStepRaw (delimit (firstFrame (afterFrame x)) ++
      (delimit (firstFrame w) ++ firstFrame (afterFrame w))) (firstFrame (afterFrame w)) &&
    allF coveredRaw (delimit (firstFrame (afterFrame w)) ++ afterFrame (afterFrame w))
      (firstFrame (afterFrame x)) &&
    allF witnessRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame (afterFrame w))
      (afterFrame (afterFrame w))

/-! ### The raw check reads the decoded instance -/

private theorem coveredRaw_eq {Cr Br : List Bool} {C : List (ℕ × ℕ)} {B : List (ℕ × List ℕ)}
    (hC : bitDecode Cr = some C) (hB : bitDecode Br = some B) {p : List Bool}
    {d : List ℕ × List ℕ} (hp : bitDecode p = some d) :
    coveredRaw (delimit Cr ++ Br) p = coveredOk C B d := by
  obtain ⟨L, R⟩ := d
  obtain ⟨-, hR⟩ := decode_pair_fields hp
  rw [coveredRaw, coveredOk, allF_decode hR]
  intro b a hb
  have ea : decodeNat b = a := Option.some.inj hb
  simp only [coverRaw, firstFrame_delimit, afterFrame_delimit, named]
  rw [anyF_fstEqRaw_eq b hC, ea, anyF_decode hB (Q := fun e => decide (e.1 = a))]
  intro q v hq
  obtain ⟨v₁, v₂⟩ := v
  rw [fstEqRaw, (Option.some.inj (decode_pair_fields hq).1 : decodeNat (firstFrame q) = v₁), ea]

private theorem witnessRaw_eq {Fr Cr : List Bool} {F : List (List ℕ × List ℕ)}
    {C : List (ℕ × ℕ)} (hF : bitDecode Fr = some F) (hC : bitDecode Cr = some C)
    {e : List Bool} {v : ℕ × List ℕ} (he : bitDecode e = some v) :
    witnessRaw (delimit Fr ++ Cr) e = witnessOk F C v := by
  obtain ⟨b, W⟩ := v
  obtain ⟨hb, hW⟩ := decode_pair_fields he
  have eb : decodeNat (firstFrame e) = b := Option.some.inj hb
  simp only [witnessRaw, firstFrame_delimit, afterFrame_delimit]
  rw [natMemRaw_eq hW, eb, witnessOk,
    allF_decode hW (Q := fun w => decide (w = b) || named C w),
    allF_decode hF (Q := fun p => p.1.any W.contains || p.2.all fun r => !W.contains r)]
  · intro p d hp
    obtain ⟨L, R⟩ := d
    obtain ⟨hL, hR⟩ := decode_pair_fields hp
    rw [avoidsRaw, anyF_decode hL (Q := W.contains), allF_decode hR (Q := fun r => !W.contains r)]
    · intro c r hc
      rw [natMemRaw_eq hW, (Option.some.inj hc : decodeNat c = r)]
    · intro c l hc
      rw [natMemRaw_eq hW, (Option.some.inj hc : decodeNat c = l)]
  · intro c w hc
    simp only [inWRaw, firstFrame_delimit, afterFrame_delimit, named]
    rw [anyF_fstEqRaw_eq c hC, (Option.some.inj hc : decodeNat c = w), eb]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : PrimeAttributeNameInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨n, F, a⟩ := i
  obtain ⟨X, C, B⟩ := c
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hF, hA⟩ := decode_pair_fields hx₁
  obtain ⟨hX, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hC, hB⟩ := decode_pair_fields hw₁
  have en : decodeNat (firstFrame x) = n := Option.some.inj hN
  have ea : decodeNat (afterFrame (afterFrame x)) = a := Option.some.inj hA
  rw [checkRaw, check, allF_decode hF (fun p d hp => fdBelowRaw_eq _ hp), anyF_fstEqRaw_eq _ hC,
    allF_decode hX (Q := fun a => !named C a) (fun b v hb => by
      rw [anyF_fstEqRaw_eq _ hC, (Option.some.inj hb : decodeNat b = v), named]),
    allF_decode hC (fun q e hq => rankedStepRaw_eq hF hX hC hq),
    allF_decode hF (fun p d hp => coveredRaw_eq hC hB hp),
    allF_decode hB (fun v e hv => witnessRaw_eq hF hC hv), en, ea, named]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hFst := polyFstEqRaw hF hA
  have hCover : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF hFst hA (hF.comp hF)) (polyAnyF hFst hA (hF.comp hA))
  have hCovered : IsPolyTime fun s => coveredRaw (firstFrame s) (afterFrame s) :=
    polyAllF hCover hF (hA.comp hA)
  have hInW : IsPolyTime fun s => inWRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq hA (hF.comp hF)) (polyAnyF hFst hA (hF.comp hA))
  have hAvoids : IsPolyTime fun s => avoidsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF (polyNatMemRaw hF hA) hF (hA.comp hF))
      (polyAllF (P := fun W r => !natMemRaw W r) (polyNotB (polyNatMemRaw hF hA)) hF
        (hA.comp hA))
  have hWitness : IsPolyTime fun s => witnessRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatMemRaw (hA.comp hA) (hA.comp hF))
      (polyAllF hInW (polyPack (hA.comp hF) (hF.comp hA)) (hA.comp hA)))
      (polyAllF hAvoids (hA.comp hA) (hF.comp hF))
  have hN := hX.comp hF
  have hFr := (hX.comp hA).comp hF
  have hXr := (hX.comp hA).comp hA
  have hX' := hW.comp hF
  have hCr := (hW.comp hA).comp hF
  have hBr := (hW.comp hA).comp hA
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (polyAllF (polyFdBelowRaw hF hA) hN hFr) (polyNatLt hXr hN))
    (polyNotB (polyAnyF hFst hXr hCr)))
    (polyAllF (P := fun Cr a => !anyF fstEqRaw a Cr) (polyNotB (polyAnyF hFst hA hF)) hCr hX'))
    (polyAllF (polyRankedStepRaw hF hA) (polyPack hFr (polyPack hX' hCr)) hCr))
    (polyAllF hCovered (polyPack hCr hBr) hFr)) (polyAllF hWitness (polyPack hFr hCr) hBr)

/-! ### Helpers adapted from `ConjunctiveBooleanQueryMemNP`

Both helpers of this section follow the private declarations of the same names in
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

/-- **The verifier.** The instance and the certificate decode, and the check passes. Adapted from
`ConjunctiveBooleanQueryMemNP.verify`. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PrimeAttributeNameInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-- The verifier is polynomial-time. Adapted from `ConjunctiveBooleanQueryMemNP.polyVerify`. -/
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable PrimeAttributeNameInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_list polyDecodable_nat))) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list polyDecodable_nat))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **PRIME ATTRIBUTE NAME belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem primeAttributeName_mem_NP :
    primeAttributeNameDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun s => ?_⟩
  cases hs : bitDecode (α := PrimeAttributeNameInstance) s with
  | none => simp [primeAttributeNameDec, verify, hs]
  | some i =>
    obtain ⟨n, F, x⟩ := i
    simp only [primeAttributeNameDec, hs, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hfeas⟩
      obtain ⟨w, hcheck, hX, hXn, hC, hCn, hB, hBn⟩ := check_complete hwf hfeas
      refine ⟨bitEncode w, ?_, ?_⟩
      · simpa using length_certificate_le hs hX hXn hC hCn hB hBn
      · simpa [verify, hs, checkRaw_eq hs (bitDecode_bitEncode w)] using hcheck
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        simp only [verify, hs, hw, checkRaw_eq hs hw, Option.isSome_some, Bool.true_and] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.PrimeAttributeName
