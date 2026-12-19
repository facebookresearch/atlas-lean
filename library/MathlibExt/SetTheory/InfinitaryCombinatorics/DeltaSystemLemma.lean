/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.InfinitaryCombinatorics.DeltaSystem
public import Mathlib.Data.Set.Countable
import Mathlib.Order.Zorn

/-!
# The uncountable Δ-system lemma

Every uncountable family of finsets has an uncountable subfamily whose distinct
members intersect in the same root. For an indexed family, this holds on
distinct indices even when some finsets repeat.

The proofs are adapted from the Lean development for Theorem 5.5 of Balcar,
Jech and Zapletal, *Semi-Cohen Boolean algebras* (arXiv:math/9506208).
That development uses the indexed lemma for finite patterns on Boolean cubes.
-/

open MetaMathlibExt

namespace Set

private theorem exists_maximal_pairwise_subset {X : Type*} (S : Set X)
    (r : X → X → Prop) : ∃ M : Set X, M ⊆ S ∧ M.Pairwise r ∧
      ∀ N : Set X, N ⊆ S → N.Pairwise r → M ⊆ N → N ⊆ M := by
  classical
  obtain ⟨M, hM⟩ := zorn_subset {M : Set X | M ⊆ S ∧ M.Pairwise r} (by
    intro C hC hchain
    refine ⟨⋃₀ C, ⟨?_, ?_⟩, fun A hA => Set.subset_sUnion_of_mem hA⟩
    · rintro x ⟨A, hA, hx⟩
      exact (hC hA).1 hx
    · rintro x ⟨A, hA, hx⟩ y ⟨B, hB, hy⟩ hne
      by_cases heq : A = B
      · exact (hC hA).2 hx (heq ▸ hy) hne
      · rcases hchain hA hB heq with h | h
        · exact (hC hB).2 (h hx) hy hne
        · exact (hC hA).2 hx (h hy) hne)
  exact ⟨M, hM.1.1, hM.1.2, fun N hNS hNr hMN => hM.2 ⟨hNS, hNr⟩ hMN⟩

private theorem uncountable_delta_system_bounded {X : Type*} [DecidableEq X] (n : ℕ)
    (S : Set (Finset X)) (hS : ¬ S.Countable) (hcard : ∀ s ∈ S, s.card ≤ n) :
    ∃ T : Set (Finset X), T ⊆ S ∧ ¬ T.Countable ∧
      ∃ r : Finset X, T.Pairwise (fun s t => s ∩ t = r) := by
  classical
  induction n generalizing S with
  | zero =>
    have hsub : S ⊆ {∅} := by
      intro s hs
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hcard s hs))
    exact False.elim (hS (Set.countable_singleton ∅ |>.mono hsub))
  | succ n ih =>
    by_cases hex : ∃ x : X, ¬ {s ∈ S | x ∈ s}.Countable
    · obtain ⟨x, hx⟩ := hex
      let U : Set (Finset X) := {s ∈ S | x ∈ s}
      have hinj : Set.InjOn (fun s : Finset X => s.erase x) U := by
        intro s hs t ht heq
        have h := congrArg (fun s : Finset X => insert x s) heq
        simpa only [Finset.insert_erase hs.2, Finset.insert_erase ht.2] using h
      have hunc : ¬ ((fun s : Finset X => s.erase x) '' U).Countable := by
        intro hc
        exact hx (Set.countable_of_injective_of_countable_image hinj hc)
      have hbound : ∀ s ∈ (fun s : Finset X => s.erase x) '' U, s.card ≤ n := by
        rintro _ ⟨s, hs, rfl⟩
        have hc := hcard s hs.1
        rw [← Finset.card_erase_add_one hs.2] at hc
        exact Nat.le_of_succ_le_succ hc
      obtain ⟨T, hTU, hTunc, r, hr⟩ := ih _ hunc hbound
      let V : Set (Finset X) := {s ∈ U | s.erase x ∈ T}
      have hVU : V ⊆ S := fun _ h => h.1.1
      have hVunc : ¬ V.Countable := by
        intro hc
        apply hTunc
        apply (hc.image (fun s : Finset X => s.erase x)).mono
        intro t ht
        obtain ⟨s, hs, rfl⟩ := hTU ht
        exact ⟨s, ⟨hs, ht⟩, rfl⟩
      refine ⟨V, hVU, hVunc, insert x r, ?_⟩
      intro s hs t ht hne
      have hst : s.erase x ≠ t.erase x := fun heq => hne (hinj hs.1 ht.1 heq)
      have heq := congrArg (fun s : Finset X => insert x s) (hr hs.2 ht.2 hst)
      simpa only [Finset.insert_inter_distrib, Finset.insert_erase hs.1.2,
        Finset.insert_erase ht.1.2] using heq
    · have hfib : ∀ x : X, {s ∈ S | x ∈ s}.Countable := by
        intro x
        by_contra h
        exact hex ⟨x, h⟩
      obtain ⟨M, hMS, hMpair, hmax⟩ :=
        exists_maximal_pairwise_subset S (fun s t => Disjoint s t)
      have hMunc : ¬ M.Countable := by
        intro hmc
        let D : Set X := ⋃ s ∈ M, (s : Set X)
        have hDc : D.Countable := hmc.biUnion (fun s _ => s.countable_toSet)
        have hcover : S ⊆ insert ∅ (⋃ x ∈ D, {s ∈ S | x ∈ s}) := by
          intro s hs
          by_cases hempty : s = ∅
          · exact Or.inl hempty
          · have hi : ∃ m ∈ M, ¬ Disjoint s m := by
              by_contra hn
              have hall : ∀ m ∈ M, Disjoint s m := by
                intro m hm
                by_contra hd
                exact hn ⟨m, hm, hd⟩
              have hp : (insert s M).Pairwise (fun s t => Disjoint s t) :=
                hMpair.insert (fun m hm _ => ⟨hall m hm, (hall m hm).symm⟩)
              have hsm := hmax _ (Set.insert_subset hs hMS) hp
                (Set.subset_insert _ _) (Set.mem_insert _ _)
              exact hempty (disjoint_self.mp (hall s hsm))
            obtain ⟨m, hm, hdm⟩ := hi
            have hi' : (s ∩ m).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              exact fun heq => hdm (Finset.disjoint_iff_inter_eq_empty.mpr heq)
            obtain ⟨x, hx⟩ := hi'
            have hx' := Finset.mem_inter.mp hx
            refine Or.inr (Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨?_, hs, hx'.1⟩⟩)
            exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, hx'.2⟩⟩
        exact hS (((hDc.biUnion (fun x _ => hfib x)).insert ∅).mono hcover)
      exact ⟨M, hMS, hMunc, ∅,
        fun _ hs _ ht hne => Finset.disjoint_iff_inter_eq_empty.mp (hMpair hs ht hne)⟩

/-- An uncountable family of finsets with a common cardinality bound has an uncountable
Δ-system subfamily with a finite root. -/
public theorem exists_uncountable_isDeltaSystem_of_card_le {X : Type*} {n : ℕ}
    {S : Set (Finset X)} (hS : ¬ S.Countable) (hcard : ∀ s ∈ S, s.card ≤ n) :
    ∃ T ⊆ S, ¬ T.Countable ∧
      ∃ r : Finset X, IsDeltaSystem ((fun s : Finset X => (s : Set X)) '' T) r := by
  classical
  obtain ⟨T, hTS, hT, r, hr⟩ := uncountable_delta_system_bounded n S hS hcard
  refine ⟨T, hTS, hT, r, ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
  rw [← Finset.coe_inter]
  exact congrArg (fun a : Finset X => (a : Set X)) (hr hs ht (fun hst => hne (by rw [hst])))

/-- The uncountable Δ-system lemma: every uncountable family of finite sets contains an
uncountable subfamily such that the intersection of any two distinct members is the same
finite root. -/
public theorem exists_uncountable_isDeltaSystem {X : Type*} {S : Set (Finset X)}
    (hS : ¬ S.Countable) :
    ∃ T ⊆ S, ¬ T.Countable ∧
      ∃ r : Finset X, IsDeltaSystem ((fun s : Finset X => (s : Set X)) '' T) r := by
  classical
  have hex : ∃ n : ℕ, ¬ {s ∈ S | s.card = n}.Countable := by
    by_contra h
    have hc : ∀ n : ℕ, {s ∈ S | s.card = n}.Countable := by
      intro n
      by_contra hn
      exact h ⟨n, hn⟩
    apply hS
    apply (Set.countable_iUnion hc).mono
    intro s hs
    exact Set.mem_iUnion.mpr ⟨s.card, hs, rfl⟩
  obtain ⟨n, hn⟩ := hex
  obtain ⟨T, hT, hTu, r, hr⟩ := exists_uncountable_isDeltaSystem_of_card_le hn
    (fun _ hs => hs.2.le)
  exact ⟨T, fun _ ht => (hT ht).1, hTu, r, hr⟩

/-- An uncountable indexed family of finsets has an uncountable set of indices on which
the finsets at distinct indices intersect in a common finite root. Repeated values are allowed. -/
public theorem exists_uncountable_isDeltaSystem_indexed {X : Type*} {I : Type*}
    (f : X → Finset I) {S : Set X} (hS : ¬ S.Countable) :
    ∃ T ⊆ S, ¬ T.Countable ∧
      ∃ r : Finset I, T.Pairwise (fun s t => (f s : Set I) ∩ ↑(f t) = ↑r) := by
  classical
  by_cases hfib : ∃ r : Finset I, ¬ {x ∈ S | f x = r}.Countable
  · obtain ⟨r, hr⟩ := hfib
    refine ⟨{x ∈ S | f x = r}, fun _ h => h.1, hr, r, ?_⟩
    intro x hx y hy _
    rw [hx.2, hy.2, inter_self]
  · have hfc : ∀ r : Finset I, {x ∈ S | f x = r}.Countable := by
      intro r
      by_contra hr
      exact hfib ⟨r, hr⟩
    have himg : ¬ (f '' S).Countable := by
      intro hc
      apply hS
      apply (hc.biUnion (fun r _ => hfc r)).mono
      intro x hx
      exact Set.mem_iUnion.mpr ⟨f x, Set.mem_iUnion.mpr ⟨⟨x, hx, rfl⟩, hx, rfl⟩⟩
    obtain ⟨U, hU, hUc, r, hr⟩ := exists_uncountable_isDeltaSystem himg
    have hex : ∀ a : U, ∃ x : X, x ∈ S ∧ f x = a := fun a => hU a.property
    choose g hg hg_eq using hex
    let T : Set X := Set.range g
    have hT : ¬ T.Countable := by
      intro hc
      apply hUc
      apply (hc.image f).mono
      intro a ha
      exact ⟨g ⟨a, ha⟩, Set.mem_range_self _, hg_eq _⟩
    refine ⟨T, ?_, hT, r, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact hg a
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
      rw [hg_eq, hg_eq]
      apply hr ⟨a, a.property, rfl⟩ ⟨b, b.property, rfl⟩
      intro heq
      exact hne (congrArg g (Subtype.ext (Finset.coe_injective heq)))

end Set
