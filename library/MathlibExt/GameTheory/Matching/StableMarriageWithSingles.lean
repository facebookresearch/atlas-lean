/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.RuralHospitals
import Mathlib.Data.Fintype.Option
public import Mathlib.Order.FixedPoints
public import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Order.WellFoundedSet

/-! # Existence of stable marriage matchings with singles

Use the least fixed point of cumulative proposals: a man reaches an acceptable woman once
all women he prefers have rejected him. A woman rejects unacceptable men and men worse than
some proposer. At a fixed point the men's best unrejected choices and the women's best offers
are partial inverses. The outside option is available to both sides.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.RuralHospitals

open MathlibExt.Order

/-- Let `α` be a finite type, so that `Option α` is finite, and let `T` be a strict total
order on `Option α`. A set of options containing `none` has a most preferred element. -/
public theorem exists_favorite {α : Type*} [Finite α] (T : StrictTotalOrder (Option α))
    (A : Set (Option α)) (h : none ∈ A) : ∃ p ∈ A, ∀ q ∈ A, ¬ T.lt q p := by
  have hw : A.WellFoundedOn T.lt := Set.Finite.wellFoundedOn (r := T.lt) (Set.toFinite A)
  obtain ⟨a, -, ha⟩ := hw.has_min Set.univ ⟨⟨none, h⟩, Set.mem_univ _⟩
  exact ⟨a.1, a.2, fun q hq hlt => ha ⟨q, hq⟩ (Set.mem_univ _) hlt⟩

/-- A most preferred element of a set under a strict total order `T` is unique. -/
public theorem favorite_unique {α : Type*} (T : StrictTotalOrder α) {A : Set α} {p q : α}
    (hp : p ∈ A) (hq : q ∈ A) (h₁ : ∀ r ∈ A, ¬ T.lt r p) (h₂ : ∀ r ∈ A, ¬ T.lt r q) : p = q := by
  by_contra hne
  rcases T.total hne with h | h
  · exact h₂ p hp h
  · exact h₁ q hq h

/-- Whether receiver `w` rejects proposer `m` given the cumulative proposals `P`:
`m` is not preferred to being single, or some proposer in `P` whom `w` prefers to
`m` has proposed to `w`. -/
public def rejects {M W : Type*} (wp : WPrefsSingle M W) (P : Set (M × W))
    (m : M) (w : W) : Prop :=
  ¬ (wp w).lt (some m) none ∨ ∃ t, (t, w) ∈ P ∧ (wp w).lt (some t) (some m)

/-- One round of cumulative proposals, as a monotone operator: `(m, w)` is in the
image when `m` finds `w` acceptable and has been rejected by every receiver `m`
prefers to `w`. -/
public def proposalStep {M W : Type*} (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) :
    Set (M × W) →o Set (M × W) where
  toFun P := {x | (mp x.1).lt (some x.2) none ∧
    ∀ v, (mp x.1).lt (some v) (some x.2) → rejects wp P x.1 v}
  monotone' := by
    rintro P Q h ⟨m, w⟩ ⟨ha, hb⟩
    exact ⟨ha, fun v hv => (hb v hv).imp_right fun ⟨t, ht, hlt⟩ => ⟨t, h ht, hlt⟩⟩

/-- The cumulative proposals of the market: the least fixed point of
`proposalStep`. -/
public def proposals {M W : Type*} (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) :
    Set (M × W) :=
  (proposalStep mp wp).lfp

/-- The options still available to proposer `m` after the cumulative proposals `P`:
being single, or a receiver who has not rejected `m`. -/
public def available {M W : Type*} (wp : WPrefsSingle M W) (P : Set (M × W))
    (m : M) : Set (Option W) := {p | match p with
  | none => True
  | some w => ¬ rejects wp P m w}

/-- The offers receiver `w` holds in `P`: being single, or a proposer in `P`. -/
public def offers {M W : Type*} (P : Set (M × W)) (w : W) : Set (Option M) :=
  {p | match p with
    | none => True
    | some m => (m, w) ∈ P}

/-- At a fixed point of `proposalStep`, a proposer's most preferred available
option is `some w` if and only if `(m, w)` is a proposal that `w` has not rejected. -/
public theorem man_favorite_iff {M W : Type*} (mp : MPrefsSingle M W) (wp : WPrefsSingle M W)
    {P : Set (M × W)} (hP : proposalStep mp wp P = P) {m : M} {w : W} {p : Option W}
    (hp : p ∈ available wp P m) (hbest : ∀ q ∈ available wp P m, ¬ (mp m).lt q p) :
    p = some w ↔ (m, w) ∈ P ∧ ¬ rejects wp P m w := by
  constructor
  · rintro rfl
    have hre : ¬ rejects wp P m w := hp
    refine ⟨?_, hre⟩
    rw [← hP]
    refine ⟨?_, ?_⟩
    · have hnone : (none : Option W) ∈ available wp P m := trivial
      have h1 := hbest none hnone
      rcases (mp m).total (Option.some_ne_none w) with h2 | h2
      · exact h2
      · exact absurd h2 h1
    · intro v hv
      by_contra hnr
      have hvmem : (some v : Option W) ∈ available wp P m := hnr
      exact hbest (some v) hvmem hv
  · rintro ⟨hmem, hre⟩
    have hmem' : (m, w) ∈ proposalStep mp wp P := by
      rw [hP]
      exact hmem
    obtain ⟨hacc, hrej⟩ := hmem'
    have hsmem : (some w : Option W) ∈ available wp P m := hre
    have hopt : ∀ q ∈ available wp P m, ¬ (mp m).lt q (some w) := by
      rintro (_ | v) hq hlt
      · exact (mp m).irrefl none ((mp m).trans hlt hacc)
      · exact hq (hrej v hlt)
    exact favorite_unique (mp m) hp hsmem hbest hopt

/-- Let `wp` give each receiver a strict total order on `Option M`. Given a set of proposals
`P`, receiver `w` does not reject proposer `m` if and only if `w` strictly prefers no option
in `offers P w` to `some m`. Those options are `none` (remaining single) and `some t` for
each proposal `(t, w) ∈ P`. -/
private theorem not_rejects_iff {M W : Type*} (wp : WPrefsSingle M W) {P : Set (M × W)}
    {m : M} {w : W} : ¬ rejects wp P m w ↔ ∀ q ∈ offers P w, ¬ (wp w).lt q (some m) := by
  constructor
  · rintro hre (_ | t) hq hlt
    · exact hre (Or.inl fun h => (wp w).irrefl none ((wp w).trans hlt h))
    · exact hre (Or.inr ⟨t, hq, hlt⟩)
  · rintro h (hacc | ⟨t, ht, hlt⟩)
    · rcases (wp w).total (Option.some_ne_none m) with h2 | h2
      · exact hacc h2
      · exact h none trivial h2
    · exact h (some t) ht hlt

/-- A receiver's most preferred offer is `some m` if and only if `(m, w)` is a
proposal that `w` has not rejected. -/
public theorem woman_favorite_iff {M W : Type*} (wp : WPrefsSingle M W) {P : Set (M × W)}
    {m : M} {w : W} {p : Option M} (hp : p ∈ offers P w)
    (hbest : ∀ q ∈ offers P w, ¬ (wp w).lt q p) :
    p = some m ↔ (m, w) ∈ P ∧ ¬ rejects wp P m w := by
  constructor
  · rintro rfl
    have hmem : (m, w) ∈ P := hp
    exact ⟨hmem, (not_rejects_iff wp).2 hbest⟩
  · rintro ⟨hmem, hre⟩
    have hsmem : (some m : Option M) ∈ offers P w := hmem
    exact favorite_unique (wp w) hp hsmem hbest ((not_rejects_iff wp).1 hre)

/-- Every finite strict marriage market, with possibly unequal sides and unacceptable
partners, has an individually rational and unblocked partial matching. This is the strict
preference case of Roth (2008), *Deferred acceptance algorithms*, §1, Theorem 1. -/
public theorem exists_isStableSingle {M W : Type*} [Finite M] [Finite W]
    (mp : MPrefsSingle M W) (wp : WPrefsSingle M W) : ∃ μ : M ≃. W, IsStableSingle mp wp μ := by
  set P : Set (M × W) := (proposalStep mp wp).lfp
  have hP : proposalStep mp wp P = P := (proposalStep mp wp).map_lfp
  have hexM : ∀ m : M, ∃ p ∈ available wp P m, ∀ q ∈ available wp P m, ¬ (mp m).lt q p :=
    fun m => exists_favorite (mp m) _ trivial
  have hexW : ∀ w : W, ∃ p ∈ offers P w, ∀ q ∈ offers P w, ¬ (wp w).lt q p :=
    fun w => exists_favorite (wp w) _ trivial
  choose fM hfM using hexM
  choose fW hfW using hexW
  have hagree : ∀ (m : M) (w : W), fM m = some w ↔ fW w = some m := by
    intro m w
    rw [man_favorite_iff mp wp hP (hfM m).1 (hfM m).2,
      woman_favorite_iff wp (hfW w).1 (hfW w).2]
  refine ⟨PEquiv.mk fM fW (fun m w => (hagree m w).symm), ?_, ?_, ?_⟩
  · intro m
    exact (hfM m).2 none trivial
  · intro w
    exact (hfW w).2 none trivial
  · intro m w hblock
    obtain ⟨hm, hw⟩ := hblock
    have hrej : ¬ rejects wp P m w := (not_rejects_iff wp).2 fun q hq hlt =>
      (hfW w).2 q hq ((wp w).trans hlt hw)
    exact (hfM m).2 (some w) hrej hm

end MathlibExt.GameTheory.Matching.RuralHospitals
