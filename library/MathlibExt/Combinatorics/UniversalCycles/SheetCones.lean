/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.JointSlicePacking
import Mathlib.Data.Fintype.BigOperators

/-!
# Recovering physical tagged degrees from the two simultaneous residual bounds
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Union of tagged images of sheets.** For an injective chart $g$ and an arbitrary tag map
$x$, take all sets $\{x_i\}\cup g(f)$ with $f\in H_i$. Their size is $|f|+1$ if $x_i\notin g(f)$
and $|f|$ otherwise. Equal resulting sets occur only once in the union; neither exterior nor
distinct tags are required by the definition.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; joint cone
notation)][glockJoosKuhnOsthus2020]. -/
@[expose] public def sheetCones {I V W : Type*} [Fintype I] [DecidableEq W] (g : V ↪ W)
    (x : I → W) (H : I → Finset (Finset V)) := Finset.univ.biUnion fun i ↦
      ((H i).image (Finset.image g)).image (insert (x i))

/-- **Reading the label of a physical cone.** The edges of the union are exactly
$\{x_i\}\cup g(f)$ for a sheet $i$ and a face $f$ on that sheet.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; physical
cone indexing)][glockJoosKuhnOsthus2020]. -/
public theorem mem_sheetCones {I V W : Type*} [Fintype I] [DecidableEq W] {g : V ↪ W}
    {x : I → W} {H : I → Finset (Finset V)} {e : Finset W} : e ∈ sheetCones g x H ↔
    ∃ i, ∃ f ∈ H i, insert (x i) (f.image g) = e := by
  simp only [sheetCones,Finset.mem_biUnion, Finset.mem_univ,true_and,Finset.mem_image]; grind

/-- **Physical maximum degree of the tagged roots.** Put the inner alphabet into the
physical one injectively and give every sheet its own distinct exterior tag. If each
local residual has maximum $(r-1)$-degree at most $D$ and at most $D$ sheets leave any
one inner face, then the union of their physical cones has maximum $r$-degree at most
$D$, with no factor for the number of sheets. A root entirely inside the inner alphabet
uses the repetition bound; one containing an exterior letter uses a local bound.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; physical
incidence accounting)][glockJoosKuhnOsthus2020]. -/
public theorem cone_degree_of_joint_caps {I V W : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    [DecidableEq W] (g : V ↪ W) (x : I ↪ W) (H : I → Finset (Finset V)) (r D : ℕ)
    (away : ∀ i, x i ∉ Finset.univ.image g) (rank : ∀ i, ∀ f ∈ H i, f.card = r)
    (within : ∀ i (s : Finset V), s.card = r - 1 → ((H i).filter (s ⊆ ·)).card ≤ D)
    (across : ∀ f : Finset V, (Finset.univ.filter fun i ↦ f ∈ H i).card ≤ D) :
    ∀ s : Finset W, s.card = r → ((sheetCones g x H).filter (s ⊆ ·)).card ≤ D := by
  classical
  intro s hs
  let U := Finset.univ.image g
  let C := (sheetCones g x H).filter (s ⊆ ·)
  have proj (f : Finset V) : f.image g ⊆ U := Finset.image_mono g (Finset.subset_univ _)
  by_cases inner : s ⊆ U
  · obtain ⟨u,_,us⟩ := Finset.subset_image_iff.mp inner
    let J := Finset.univ.filter fun i ↦ u ∈ H i
    apply le_trans _ (across u)
    apply le_trans _ (Finset.card_image_le (f := fun i ↦ insert (x i) s)
      (s := J)); apply Finset.card_le_card; intro e he
    obtain ⟨mem,inc⟩ := Finset.mem_filter.mp he
    obtain ⟨i,f,hf,rfl⟩ := mem_sheetCones.mp mem
    have incl : s ⊆ f.image g := fun v hv ↦ (Finset.mem_insert.mp (inc hv)).resolve_left
      (fun eq ↦ away i (eq ▸ inner hv))
    have eq := Finset.eq_of_subset_of_card_le incl (by
      rw [Finset.card_image_of_injective _ g.injective,rank i f hf,hs])
    have uf := Finset.image_injective g.injective (us.trans eq)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,uf.symm ▸ hf⟩,
      congrArg (insert (x i)) eq⟩
  · obtain ⟨v,vs,ext⟩ := Finset.not_subset.mp inner
    by_cases empty : C = ∅
    · change C.card ≤ D; rw [empty,Finset.card_empty]; exact Nat.zero_le _
    · obtain ⟨e,he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨used,inc⟩ := Finset.mem_filter.mp he
      obtain ⟨i,f,hf,eq⟩ := mem_sheetCones.mp used
      have center : v = x i := (Finset.mem_insert.mp (eq.symm ▸ inc vs)).resolve_right
        (fun h ↦ ext (proj f h))
      have rest : s.erase v ⊆ U := fun z hz ↦ proj f ((Finset.mem_insert.mp (eq.symm ▸ inc
        (Finset.mem_erase.mp hz).2)).resolve_left
          (fun h ↦ (Finset.mem_erase.mp hz).1 (h.trans center.symm)))
      obtain ⟨u,_,us⟩ := Finset.subset_image_iff.mp rest
      have ur : u.card = r - 1 := by
        rw [← Finset.card_image_of_injective u g.injective,us,Finset.card_erase_of_mem vs,hs]
      let J := (H i).filter (u ⊆ ·)
      apply le_trans _ (within i u ur)
      apply le_trans _ (Finset.card_image_le (s := J) (f := fun h ↦ insert (x i) (h.image g)))
      apply Finset.card_le_card; intro l hl; obtain ⟨tag,sub⟩ := Finset.mem_filter.mp hl
      obtain ⟨j,h,hj,rfl⟩ := mem_sheetCones.mp tag
      have ji : j = i := x.injective (((Finset.mem_insert.mp (sub vs)).resolve_right
        (fun h' ↦ ext (proj h h'))).symm.trans center)
      subst j
      have incl : u.image g ⊆ h.image g := fun z hz ↦ (Finset.mem_insert.mp (sub
        (Finset.mem_erase.mp (us ▸ hz)).2)).resolve_left (fun eq ↦
          (Finset.mem_erase.mp (us ▸ hz)).1 (eq.trans center.symm))
      exact Finset.mem_image.mpr ⟨h,Finset.mem_filter.mpr ⟨hj,(Finset.image_subset_image_iff
        g.injective).mp incl⟩,rfl⟩

end MathlibExt.Combinatorics.UniversalCycles
