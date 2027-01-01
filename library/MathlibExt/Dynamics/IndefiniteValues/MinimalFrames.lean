/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.IndefiniteValues.TernaryForms
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-!
# Minimal families of frames with compact representatives

Even when the frames themselves form a noncompact space, a compact set
meeting all the right integral orbits suffices for a minimal-set argument.
In a minimal shear family with such representatives, every positive
tail returns arbitrarily close to the starting frame after integral
changes of basis.
-/

@[expose] public noncomputable section

namespace MathlibExt.Dynamics.IndefiniteValues

/-- A closed family of real three-by-three matrices, stable under left
multiplication by matrices satisfying `P` and right integral changes. -/
structure Stable (P : M3 → Prop) (S : Set M3) : Prop where
  closed : IsClosed S
  left : ∀ {h g}, P h → g ∈ S → h * g ∈ S
  right : ∀ {g γ}, g ∈ S → Change γ → g * γ ∈ S

/-- A nonempty stable family having no smaller nonempty stable subfamily. -/
structure MinimalFamily (P : M3 → Prop) (S : Set M3) : Prop extends Stable P S where
  nonempty : S.Nonempty
  minimal : ∀ {T : Set M3}, Stable P T → T.Nonempty → T ⊆ S → S ⊆ T

/-- Every matrix of `S` admits an integral change of frame into a single
compact set. -/
def Represented (S : Set M3) : Prop :=
  ∃ C : Set M3, IsCompact C ∧ ∀ g ∈ S, ∃ γ, Change γ ∧ g * γ ∈ C

/-- Any subset of a family with compact representatives has compact
representatives. -/
theorem Represented.subset {S T : Set M3} (h : Represented S) (ht : T ⊆ S) :
    Represented T := by
  obtain ⟨C, hC, hr⟩ := h
  exact ⟨C, hC, fun g hg => hr g (ht hg)⟩

/-- A nonempty downward directed family of closed sets meeting a fixed
compact set has nonempty intersection, by `IsCompact.elim_directed_family_closed`. -/
private theorem inter_nonempty {ι : Type*} [Nonempty ι] {C : Set M3} (hc : IsCompact C)
    (t : ι → Set M3) (ht : ∀ i, IsClosed (t i)) (hd : Directed (· ⊇ ·) t)
    (hn : ∀ i, (C ∩ t i).Nonempty) : (⋂ i, t i).Nonempty := by
  by_contra he
  have hh : Disjoint C (⋂ i, t i) := Set.disjoint_left.mpr fun x _ hx => he ⟨x, hx⟩
  obtain ⟨i, hi⟩ := hc.elim_directed_family_closed t ht hh hd
  exact Set.not_disjoint_iff_nonempty_inter.mpr (hn i) hi

/-- Every nonempty stable family with compact representatives contains a
minimal family for the same left multipliers, by `zorn_superset_nonempty`. -/
theorem minimal_frames {P : M3 → Prop} {S : Set M3}
    (h : Stable P S) (hne : S.Nonempty) (hr : Represented S) :
    ∃ Y ⊆ S, MinimalFamily P Y := by
  obtain ⟨C, hc, hrep⟩ := hr
  let F := {T : Set M3 | Stable P T ∧ T.Nonempty ∧ T ⊆ S}
  have lower (c : Set (Set M3)) (hsub : c ⊆ F) (hchain : IsChain (· ⊆ ·) c)
      (hn : c.Nonempty) : ∃ T ∈ F, ∀ U ∈ c, T ⊆ U := by
    let t (i : c) := i.val
    have : Nonempty c := hn.to_subtype
    have hh (i : c) : Stable P (t i) := (hsub i.property).1
    have ht : Stable P (⋂ i, t i) := by
      refine ⟨isClosed_iInter fun i => (hh i).closed, fun hp hg => ?_, fun hg hγ => ?_⟩
      · exact Set.mem_iInter.mpr fun i => (hh i).left hp (Set.mem_iInter.mp hg i)
      · exact Set.mem_iInter.mpr fun i => (hh i).right (Set.mem_iInter.mp hg i) hγ
    have hd : Directed (· ⊇ ·) t := by
      intro i j
      rcases hchain.total i.property j.property with hij | hji
      · exact ⟨i, Set.Subset.rfl, hij⟩
      · exact ⟨j, hji, Set.Subset.rfl⟩
    have hm (i : c) : (C ∩ t i).Nonempty := by
      obtain ⟨g, hg⟩ := (hsub i.property).2.1
      obtain ⟨γ, hγ, hg'⟩ := hrep _ ((hsub i.property).2.2 hg)
      exact ⟨_, hg', (hh i).right hg hγ⟩
    obtain ⟨U, hU⟩ := hn
    refine ⟨_, ⟨ht, inter_nonempty hc t (fun i => (hh i).closed) hd hm, ?_⟩,
      fun V hV => Set.iInter_subset t ⟨V, hV⟩⟩
    exact (Set.iInter_subset t ⟨U, hU⟩).trans (hsub hU).2.2
  obtain ⟨Y, hy, hm⟩ := zorn_superset_nonempty F lower S ⟨h, hne, Set.Subset.rfl⟩
  exact ⟨Y, hy, hm.prop.1, hm.prop.2.1,
    fun hT hn ht => hm.le_of_le ⟨hT, hn, ht.trans hy⟩ ht⟩

/-- A stable family meeting a minimal family with the same allowed left
multipliers contains that minimal family. -/
theorem MinimalFamily.subset_of_mem {P : M3 → Prop} {S T : Set M3}
    (h : MinimalFamily P S) (ht : Stable P T) {g : M3} (hs : g ∈ S) (hg : g ∈ T) :
    S ⊆ T := by
  have hi : Stable P (S ∩ T) :=
    ⟨h.closed.inter ht.closed, fun hp hx => ⟨h.left hp hx.1, ht.left hp hx.2⟩,
      fun hx hγ => ⟨h.right hx.1 hγ, ht.right hx.2 hγ⟩⟩
  exact (h.minimal hi ⟨g, hs, hg⟩ Set.inter_subset_left).trans Set.inter_subset_right

/-- The left multipliers obtained by running the ternary shear for real time. -/
def Flow (h : M3) : Prop := ∃ t : ℝ, h = shear t

private def tail (g : M3) (b : ℝ) : Set M3 :=
  {x | ∃ (t : ℝ) (γ : M3), b ≤ t ∧ Change γ ∧ shear t * g * γ = x}

private theorem stable_tails (g : M3) : Stable Flow (⋂ b, closure (tail g b)) := by
  refine ⟨isClosed_iInter fun _ => isClosed_closure, ?_, ?_⟩
  · rintro _ x ⟨u, rfl⟩ hx
    refine Set.mem_iInter.mpr fun b => ?_
    have hc : Continuous (fun y => shear u * y) := by fun_prop
    refine closure_minimal (s := tail g (b - u))
      (t := (fun y => shear u * y) ⁻¹' closure (tail g b)) ?_
      (isClosed_closure.preimage hc) (Set.mem_iInter.mp hx _)
    rintro _ ⟨t, γ, ht, hγ, rfl⟩
    exact subset_closure ⟨u + t, γ, by linarith, hγ, by rw [shear_add]; simp [mul_assoc]⟩
  · intro x γ hx hγ
    refine Set.mem_iInter.mpr fun b => ?_
    have hc : Continuous (fun y => y * γ) := by fun_prop
    refine closure_minimal (s := tail g b)
      (t := (fun y => y * γ) ⁻¹' closure (tail g b)) ?_
      (isClosed_closure.preimage hc) (Set.mem_iInter.mp hx _)
    rintro _ ⟨t, f, ht, hf, rfl⟩
    exact subset_closure ⟨t, f * γ, ht, hf.mul hγ, (mul_assoc _ _ _).symm⟩

/-- In a minimal shear family with compact representatives, any neighborhood
of a member `g` contains a shear translate of `g` followed by an integral
change of frame, with time at least any prescribed real `b`. -/
theorem shear_return {S : Set M3} (h : MinimalFamily Flow S) (hr : Represented S)
    {g : M3} (hg : g ∈ S) {U : Set M3} (hu : U ∈ nhds g) (b : ℝ) :
    ∃ (t : ℝ) (γ : M3), b ≤ t ∧ Change γ ∧ shear t * g * γ ∈ U := by
  obtain ⟨C, hc, hrep⟩ := hr
  have hd : Directed (· ⊇ ·) (fun a => closure (tail g a)) := by
    have hh {a b : ℝ} (hab : a ≤ b) : closure (tail g b) ⊆ closure (tail g a) := by
      apply closure_mono
      rintro _ ⟨t, γ, ht, hγ, rfl⟩
      exact ⟨t, γ, hab.trans ht, hγ, rfl⟩
    exact fun a b => ⟨max a b, hh (le_max_left _ _), hh (le_max_right _ _)⟩
  have hn (a : ℝ) : (C ∩ closure (tail g a)).Nonempty := by
    obtain ⟨γ, hγ, hγ'⟩ := hrep _ (h.left ⟨a, rfl⟩ hg)
    exact ⟨_, hγ', subset_closure ⟨a, γ, le_rfl, hγ, rfl⟩⟩
  obtain ⟨x, hx⟩ := inter_nonempty hc _ (fun _ => isClosed_closure) hd hn
  have hs : x ∈ S := by
    refine closure_minimal (s := tail g 0) ?_ h.closed (Set.mem_iInter.mp hx 0)
    rintro _ ⟨t, γ, -, hγ, rfl⟩
    exact h.right (h.left ⟨t, rfl⟩ hg) hγ
  have ht := Set.mem_iInter.mp (h.subset_of_mem (stable_tails g) hs hx hg) b
  obtain ⟨_, hm, t, γ, htb, hγ, rfl⟩ := mem_closure_iff_nhds.mp ht U hu
  exact ⟨t, γ, htb, hγ, hm⟩

end MathlibExt.Dynamics.IndefiniteValues
