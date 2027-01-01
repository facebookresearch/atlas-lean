/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Absolute simplicity of locally finite simple groups (Kourovka Notebook Problem 11.108)

Kourovka Notebook, Archive of Solved Problems, Problem 11.108 (R. Phillips): is every locally finite
simple group absolutely simple? A group `G` is absolutely simple if the only composition series of
`G` is `{1, G}`.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Order.CompletePartialOrder
public import MathlibExt.GroupTheory.GroupClassesShared
import Mathlib.Order.Int.LeastGreatest
import MathlibExt.GroupTheory.LocallyFiniteSeries.Union

/-!
# A counterexample to absolute simplicity

Use the integer series in a union of finite perfect groups. Adjoining the endpoints
makes the series complete, and every jump comes from a strict step of the series.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocallyFiniteSimpleAbsolutelySimpleKourovka11Problem108Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 11.108 (R.
Phillips). UnsolvedMath record UM-00700800 (`KOU-11.108`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Composition series are taken in Kurosh's sense: a chain of subgroups containing `1` and `G`, closed
under arbitrary unions and intersections, in which for every jump `A < B` (no member strictly
between) `A` is normal in `B` and `B / A` is simple. Every `g ≠ 1` determines a jump (the union of
the members not containing `g` below the intersection of those containing it), so the jump condition
is never vacuous.
-/

open MathlibExt.GroupTheory.GroupClassesShared (IsLocallyFinite)

/-- **Composition series in Kurosh's sense.** A set $S$ of subgroups of a group $G$ is a
composition series of $G$ when it contains the trivial subgroup and $G$, it is totally ordered by
inclusion, it contains the join and the intersection of every subset of $S$, and for every jump
$A < B$ of $S$ (members $A \subsetneq B$ of $S$ with no member of $S$ strictly between them) $A$
is normal in $B$ and the quotient $B / A$ is a simple group. -/
def IsCompositionSeries {G : Type*} [Group G] (S : Set (Subgroup G)) : Prop :=
  ⊥ ∈ S ∧ ⊤ ∈ S ∧ IsChain (· ≤ ·) S ∧ (∀ T ⊆ S, sSup T ∈ S) ∧ (∀ T ⊆ S, sInf T ∈ S) ∧
    ∀ A ∈ S, ∀ B ∈ S, A < B → (∀ C ∈ S, ¬ (A < C ∧ C < B)) →
      ∃ _ : (A.subgroupOf B).Normal, IsSimpleGroup (B ⧸ A.subgroupOf B)

/-- **Absolute simplicity of locally finite simple groups (Kourovka 11.108).** The statement,
asked by R. Phillips, that every locally finite simple group $G$ is absolutely simple: every
composition series of $G$ in Kurosh's sense consists of the trivial subgroup and $G$ alone. -/
def locallyFiniteSimpleIsAbsolutelySimple : Prop :=
  ∀ (G : Type) [Group G], IsLocallyFinite G → IsSimpleGroup G →
    ∀ S : Set (Subgroup G), IsCompositionSeries S → S = {⊥, ⊤}

section

variable {G : Type} [Group G] (H : ℤ → Subgroup G)

private def completed : Set (Subgroup G) := {A | A = ⊥ ∨ A = ⊤ ∨ ∃ k, H k = A}

private theorem sup_mem (hm : Monotone H) (hu : ∀ x, ∃ k, x ∈ H k)
    (T : Set (Subgroup G)) (hT : T ⊆ completed H) : sSup T ∈ completed H := by
  by_cases hb : sSup T = ⊥
  · exact Or.inl hb
  by_cases ht : sSup T = ⊤
  · exact Or.inr (Or.inl ht)
  have nt (A) (ha : A ∈ T) : A ≠ ⊤ := fun he ↦ ht (top_unique (he ▸ le_sSup ha))
  have hex : ∃ k, H k ∈ T := by
    by_contra hn
    apply hb
    apply bot_unique
    refine sSup_le fun A ha ↦ ?_
    rcases hT ha with rfl | he | ⟨k, rfl⟩
    · exact le_rfl
    · exact (nt A ha he).elim
    · exact (hn ⟨k, ha⟩).elim
  obtain ⟨x, _, hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ht)
  obtain ⟨k, hk⟩ := hu x
  obtain ⟨m, hm', hmax⟩ := Int.exists_greatest_of_bdd (P := fun j ↦ H j ∈ T)
    ⟨k, fun j hj ↦ le_of_not_gt fun h ↦ hx (le_sSup hj (hm h.le hk))⟩ hex
  refine Or.inr (Or.inr ⟨m, le_antisymm (le_sSup hm') (sSup_le ?_)⟩)
  intro A ha
  rcases hT ha with rfl | he | ⟨j, rfl⟩
  · exact bot_le
  · exact (nt A ha he).elim
  · exact hm (hmax j ha)

private theorem inf_mem (hm : Monotone H) (hi : ∀ x, (∀ k, x ∈ H k) → x = 1)
    (T : Set (Subgroup G)) (hT : T ⊆ completed H) : sInf T ∈ completed H := by
  by_cases hb : sInf T = ⊥
  · exact Or.inl hb
  by_cases ht : sInf T = ⊤
  · exact Or.inr (Or.inl ht)
  have nb (A) (ha : A ∈ T) : A ≠ ⊥ := fun he ↦ hb (bot_unique (he ▸ sInf_le ha))
  have hex : ∃ k, H k ∈ T := by
    by_contra hn
    apply ht
    apply top_unique
    refine le_sInf fun A ha ↦ ?_
    rcases hT ha with he | rfl | ⟨k, rfl⟩
    · exact (nb A ha he).elim
    · exact le_rfl
    · exact (hn ⟨k, ha⟩).elim
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hb)
  rw [Subgroup.mem_bot] at hx'
  obtain ⟨k, hk⟩ := not_forall.mp (mt (hi x) hx')
  obtain ⟨m, hm', hmin⟩ := Int.exists_least_of_bdd (P := fun j ↦ H j ∈ T)
    ⟨k, fun j hj ↦ le_of_not_gt fun h ↦ hk (hm h.le (sInf_le hj hx))⟩ hex
  refine Or.inr (Or.inr ⟨m, le_antisymm (le_sInf ?_) (sInf_le hm')⟩)
  intro A ha
  rcases hT ha with he | rfl | ⟨j, rfl⟩
  · exact (nb A ha he).elim
  · exact le_top
  · exact hm (hmin j ha)

private theorem composition (hm : Monotone H) (hu : ∀ x, ∃ k, x ∈ H k)
    (hi : ∀ x, (∀ k, x ∈ H k) → x = 1)
    (hs : ∀ k, H k < H (k + 1) → LocallyFiniteSeries.SimpleStep (H k) (H (k + 1))) :
    IsCompositionSeries (completed H) := by
  refine ⟨Or.inl rfl, Or.inr (Or.inl rfl), ?_, sup_mem H hm hu, inf_mem H hm hi, ?_⟩
  · intro A ha B hb _
    rcases ha with rfl | rfl | ⟨i, rfl⟩
    · exact Or.inl bot_le
    · exact Or.inr le_top
    rcases hb with rfl | rfl | ⟨j, rfl⟩
    · exact Or.inr bot_le
    · exact Or.inl le_top
    · exact (le_total i j).imp (fun h ↦ hm h) (fun h ↦ hm h)
  intro A ha B hb h hj
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.exists_of_lt h
  have hne : x ≠ 1 := fun he ↦ hx' (he.symm ▸ A.one_mem)
  obtain ⟨k, hk⟩ := not_forall.mp (mt (hi x) hne)
  obtain ⟨m, hx₁, hmin⟩ := Int.exists_least_of_bdd (P := fun j ↦ x ∈ H j)
    ⟨k, fun j h' ↦ le_of_not_gt fun h'' ↦ hk (hm h''.le h')⟩ (hu x)
  have hx₀ : x ∉ H (m - 1) := fun h' ↦ (show ¬ m ≤ m - 1 by omega) (hmin _ h')
  have ha' : A ≤ H (m - 1) := by
    rcases ha with rfl | rfl | ⟨j, rfl⟩
    · exact bot_le
    · exact (hx' (Subgroup.mem_top _)).elim
    · have : ¬ m ≤ j := fun he ↦ hx' (hm he hx₁)
      exact hm (by omega)
  have hb' : H m ≤ B := by
    rcases hb with rfl | rfl | ⟨j, rfl⟩
    · exact (hne (Subgroup.mem_bot.mp hx)).elim
    · exact le_top
    · exact hm (hmin j hx)
  have hl : H (m - 1) < H m := lt_of_le_not_ge (hm (by omega)) (fun he ↦ hx₀ (he hx₁))
  have mem (j : ℤ) : H j ∈ completed H := Or.inr (Or.inr ⟨j, rfl⟩)
  have ea := eq_of_le_of_not_lt ha' fun h' ↦ hj _ (mem _) ⟨h', hl.trans_le hb'⟩
  have eb := eq_of_le_of_not_lt hb' fun h' ↦ hj _ (mem _) ⟨ha'.trans_lt hl, h'⟩
  rw [ea, ← eb]
  have step := hs (m - 1)
  rw [sub_add_cancel] at step
  exact (step hl).2

end

/--
**Locally finite simple groups need not be absolutely simple.** There is a locally finite simple
group $G$ with a composition series, in Kurosh's sense, other than the series consisting of the
trivial subgroup and $G$ alone. That is, the statement of Kourovka Problem 11.108, that every
locally finite simple group is absolutely simple, is false.

The Kourovka Archive answers 11.108 "No, not every", citing Meierfrankenfeld (1995), whose
Section 6 constructs countable locally finite simple groups $G$ that are not absolutely simple,
with an ascending series $M_1 \trianglelefteq M_2 \trianglelefteq \cdots$ of proper subgroups
whose union is $G$.

Source: E. I. Khukhro and V. D.
Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 11.108 (R. Phillips); resolution: U.
Meierfrankenfeld, Non-finitary locally finite simple groups, in: Proc. Int. Conf. Finite and Locally
Finite Groups, Istanbul, 1994, Kluwer, 1995, 189-212, Section 6, countable locally finite simple
groups that are not absolutely simple; Kourovka Archive, Problem 11.108 ("No, not every"),
https://users.math.msu.edu/users/meierfra/Preprints/Nflfsg/nflfsg.pdf.
-/
public theorem locallyFiniteSimpleIsAbsolutelySimple_refuted :
    ¬ locallyFiniteSimpleIsAbsolutelySimple := by
  intro h
  obtain ⟨G, gG, hf, hg, H, hm, hu, hi, ⟨h₀, h₁⟩, hs⟩ := LocallyFiniteSeries.exists_simple_union
  have he := h G hf hg (completed H) (composition H hm hu hi hs)
  have hz : H 0 ∈ completed H := Or.inr (Or.inr ⟨0, rfl⟩)
  rw [he, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  exact hz.elim h₀ h₁

end MathlibExt.GroupTheory.LocallyFiniteSimpleAbsolutelySimpleKourovka11Problem108Wanted
