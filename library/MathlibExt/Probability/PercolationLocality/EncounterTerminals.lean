/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ConnectedPatches
public import MathlibExt.Probability.PercolationLocality.LaminarCount

/-! # Terminal counts for separated connected encounter regions -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open SimpleGraph

/-- **Three terminal branches.** Deleting the patch bonds and vertices leaves three terminals
$a,b,c$ in pairwise distinct components; the terminals are required to lie outside the patch.

Source: Local definition for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
def ThreeTerminalBranches {V : Type*} (G : SimpleGraph V) (A : Set V) (T : Finset V) : Prop :=
  let R := (withinGraph G Aᶜ).Reachable
  ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ∉ A ∧ b ∉ A ∧ c ∉ A ∧ ¬R a b ∧ ¬R b c ∧ ¬R a c

private theorem third {V : Type*} {H : SimpleGraph V} {T : Finset V} {a b c : V}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : ¬H.Reachable a b) (hbc : ¬H.Reachable b c)
    (hac : ¬H.Reachable a c) (u v : V) : ∃ t ∈ T, ¬H.Reachable t u ∧ ¬H.Reachable t v := by
  by_contra! h
  have hh (t : V) (ht : t ∈ T) : H.Reachable t u ∨ H.Reachable t v :=
    or_iff_not_imp_left.mpr (h t ht)
  rcases hh a ha with h₁ | h₁ <;> rcases hh b hb with h₂ | h₂ <;> rcases hh c hc with h₃ | h₃
  all_goals first | exact hab (h₁.trans h₂.symm) | exact hbc (h₂.trans h₃.symm)
                  | exact hac (h₁.trans h₃.symm)

private noncomputable def shadow {V : Type*} (G : SimpleGraph V) (A : Set V) (T : Finset V)
    (o : V) : Finset V := by
  classical
  exact T.filter fun t => ¬(withinGraph G Aᶜ).Reachable t o

private theorem nested {V : Type*} (G : SimpleGraph V) {A B : Set V} {a b : V} {T : Finset V}
    {o : V} (ho : o ∈ T) (hd : Disjoint A B) (hA : ConnectedPatch G A a) (hB : ConnectedPatch G B b)
    (hr : ∀ z ∈ T, G.Reachable z a) (h3 : ThreeTerminalBranches G A T)
    (hne : ¬(withinGraph G Aᶜ).Reachable o b) : shadow G B T o ⊂ shadow G A T o := by
  classical
  have sep (z : V) (hz : z ∈ T) := reaches_one_patch hd hA hB (hr z hz)
  have hor := (sep o ho).resolve_right hne
  have incl : shadow G B T o ⊆ shadow G A T o := by
    intro z hz
    obtain ⟨hT,hno⟩ := Finset.mem_filter.mp hz
    have hzb := (sep z hT).resolve_left (fun h => hno (h.trans hor.symm))
    exact Finset.mem_filter.mpr ⟨hT, fun h => hne (h.symm.trans hzb)⟩
  apply (Finset.ssubset_iff_of_subset incl).mpr
  obtain ⟨i,hi,j,hj,k,hk,_,_,_,hij,hjk,hik⟩ := h3
  obtain ⟨t, ht, hto, htb⟩ := third hi hj hk hij hjk hik o b
  have hta := (sep t ht).resolve_right htb
  exact ⟨t, Finset.mem_filter.mpr ⟨ht, hto⟩,
    fun h => (Finset.mem_filter.mp h).2 (hta.trans hor.symm)⟩

/-- **Terminal bound for connected encounter patches.** Let a nonempty finite family of pairwise
disjoint, internally connected patches lie in a common component with a finite set $T$ of
terminals. If deleting any one patch separates three of the terminals, then the number of patches
plus two is at most the number of terminals. The ambient graph need not be a tree.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem connected_encounter_count {V : Type*} (G : SimpleGraph V) (X T : Finset V)
    (A : V → Set V) (hX : X.Nonempty) (hp : ∀ x ∈ X, ConnectedPatch G (A x) x)
    (hd : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Disjoint (A x) (A y))
    (hr : ∀ x ∈ X, ∀ t ∈ T, G.Reachable t x) (h3 : ∀ x ∈ X, ThreeTerminalBranches G (A x) T) :
    X.card + 2 ≤ T.card := by
  classical
  obtain ⟨x₀,hx₀⟩ := hX
  obtain ⟨o,ho,_⟩ := h3 x₀ hx₀
  let S x := shadow G (A x) T o
  have big (x : V) (hx : x ∈ X) : 1 < (S x).card := by
    obtain ⟨i,hi,j,hj,k,hk,_,_,_,hij,hjk,hik⟩ := h3 x hx
    obtain ⟨u,hu,h₁,_⟩ := third hi hj hk hij hjk hik o o
    obtain ⟨v,hv,h₂,hvu⟩ := third hi hj hk hij hjk hik o u
    exact Finset.one_lt_card_iff.mpr ⟨u, v, Finset.mem_filter.mpr ⟨hu,h₁⟩,
      Finset.mem_filter.mpr ⟨hv,h₂⟩, fun he => hvu (he ▸ .refl _)⟩
  have inside (x : V) : S x ⊆ T.erase o := by
    intro z hz
    obtain ⟨h, hn⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_erase.mpr ⟨fun he => hn (he ▸ .refl _), h⟩
  have split (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ X) (hne : x ≠ y) :
      S x ⊂ S y ∨ S y ⊂ S x ∨ Disjoint (S x) (S y) := by
    have hd' := hd x hx y hy hne
    by_cases h : (withinGraph G (A x)ᶜ).Reachable o y
    · by_cases h' : (withinGraph G (A y)ᶜ).Reachable o x
      · right; right; apply Finset.disjoint_left.mpr
        intro t ht ht'
        obtain ⟨hu,hn⟩ := Finset.mem_filter.mp ht
        obtain hl | hl := reaches_one_patch hd' (hp x hx) (hp y hy) (hr x hx t hu)
        · exact (Finset.mem_filter.mp ht').2 (hl.trans h'.symm)
        · exact hn (hl.trans h.symm)
      · exact Or.inl (nested G ho hd'.symm (hp y hy) (hp x hx) (hr y hy) (h3 y hy) h')
    · exact Or.inr (Or.inl (nested G ho hd' (hp x hx) (hp y hy) (hr x hx) (h3 x hx) h))
  have hinj : Set.InjOn S (X : Set V) := by
    intro x hx y hy he
    by_contra h
    rcases split x hx y hy h with h | h | h
    · exact h.ne he
    · exact h.ne he.symm
    · obtain ⟨z,hz⟩ := Finset.card_pos.mp (zero_lt_one.trans (big y hy))
      exact Finset.disjoint_left.mp h (he.symm ▸ hz) hz
  have hne : (T.erase o).Nonempty := by
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (zero_lt_one.trans (big x₀ hx₀))
    exact ⟨z, inside _ hz⟩
  have hh := laminar_card_lt (T.erase o) (X.image S) hne
    (fun _ hz => by obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz; exact inside x)
    (fun _ hz => by obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz; exact big x hx) (by
      intro _ hx _ hy
      obtain ⟨x,hxX,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y,hyX,rfl⟩ := Finset.mem_image.mp hy
      by_cases h : x = y
      · exact Or.inl (h ▸ Finset.Subset.refl _)
      · exact (split x hxX y hyX h).imp (·.le) (fun H => H.imp (·.le) id))
  rw [Finset.card_image_of_injOn hinj] at hh
  have hcard := Finset.card_erase_add_one ho
  omega

end MathlibExt.Probability.PercolationLocality
