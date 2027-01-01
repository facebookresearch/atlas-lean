/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.SliceFiber
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Relative damage and second-edge incidence in complete slice fibers
-/

namespace MathlibExt.Combinatorics.UniversalCycles

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private theorem slot {B : Finset V} {A : Finset W} {s : Finset V} {e : Finset W} {z : V}
    (out : z ∉ s) (M : ℕ) (room : M + Fintype.card V ≤ A.card ∧
      M + Fintype.card V ≤ (Finset.univ \ A).card) (bad : (V ↪ W) → Prop) [DecidablePred bad]
    (b : ℕ) (limit : ∀ g ∈ sliceFiber B A s e, ∃ U : Finset W, U.card ≤ b ∧
      ∀ f ∈ sliceFiber B A s e, (∀ u, u ≠ z → f u = g u) → bad f → f z ∈ U) :
    M * ((sliceFiber B A s e).filter bad).card ≤ b * (sliceFiber B A s e).card := by
  classical
  let P := if z ∈ B then A else Finset.univ \ A
  have size : M ≤ P.card - Fintype.card V := by dsimp only [P]; split_ifs <;> omega
  apply (Nat.mul_le_mul_right _ size).trans (free_slot_count _ z P bad b _ limit)
  intro g hg y hy fresh; obtain ⟨align,root⟩ := Finset.mem_filter.mp hg
  let f := g.trans (Equiv.swap (g z) y).toEmbedding
  have same (u) (ne : u ≠ z) : f u = g u := Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ ne (g.injective h)) (fun h ↦ fresh (h ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)))
  have fy : f z = y := Equiv.swap_apply_left ..
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun u ↦ ?_⟩,?_⟩
  · by_cases hit : u = z
    · subst u; change f z ∈ A ↔ z ∈ B; rw [fy]; by_cases side : z ∈ B <;> simpa [P,side] using hy
    · change f u ∈ A ↔ u ∈ B; rw [same u hit]; exact (Finset.mem_filter.mp align).2 u
  · exact (Finset.image_congr (fun u hu ↦ same u (fun h ↦ out (h ▸ hu)))).trans root

private theorem union_count {X J : Type*} [DecidableEq X] (S : Finset X) (Q : Finset J)
    (hit : J → X → Prop) [∀ j, DecidablePred (hit j)] (B : Finset X)
    (cover : B ⊆ Q.biUnion fun j ↦ S.filter (hit j)) (M D : ℕ)
    (bound : ∀ j ∈ Q, M * (S.filter (hit j)).card ≤ D * S.card) :
    M * B.card ≤ Q.card * D * S.card := by
  apply (Nat.mul_le_mul_left M ((Finset.card_le_card cover).trans Finset.card_biUnion_le)).trans
  rw [Finset.mul_sum]; apply (Finset.sum_le_sum bound).trans_eq; simp [Nat.mul_assoc]

/-- **Damaged placements through a prescribed live edge.** Write $v$ for the size of the template
vertex alphabet. Let every edge of $F$ have rank $r$ and side count $t$, and both host sides have
size at least $M+v$. At most $b$ eligible slice edges through each $(r-1)$-set are absent from
$H$, with natural subtraction. For $s\in F$ and $e\in H$, let $S$ be the color-compatible
placements taking $s$ to $e$. If $B$ counts those placements sending at least one template edge
outside $H$, then $MB\le |F|b|S|$. This also holds for $M=0$ and for an empty fiber.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted extension counts; slice fiber comparison)][glockKuhnLoOsthus2023]. -/
public theorem slice_fiber_damage (B : Finset V) (A : Finset W) (F : Finset (Finset V))
    (H : Finset (Finset W)) (r t M b : ℕ) (room : M + Fintype.card V ≤ A.card ∧
      M + Fintype.card V ≤ (Finset.univ \ A).card) (shape : ∀ u ∈ F, u.card = r ∧ (u ∩ B).card = t)
    (missing : ∀ g : Finset W, g.card = r-1 → ((sliceEdges A r t \ H).filter (g ⊆ ·)).card ≤ b)
    {s : Finset V} (hs : s ∈ F) {e : Finset W} (he : e ∈ H) :
    let S := sliceFiber B A s e
    M * (S.filter fun g : V ↪ W ↦ ¬∀ u ∈ F, u.image g ∈ H).card ≤ F.card * b * S.card := by
  classical
  intro S
  refine union_count S F (fun u (g : V ↪ W) ↦ u.image g ∉ H) _ ?_ M b ?_
  · intro g hg; obtain ⟨live,fail⟩ := Finset.mem_filter.mp hg; push Not at fail
    obtain ⟨u,hu,miss⟩ := fail
    exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_filter.mpr ⟨live,miss⟩⟩
  · intro u hu; by_cases sub : u ⊆ s
    · have eq := Finset.eq_of_subset_of_card_le sub ((shape s hs).1.trans (shape u hu).1.symm).le
      have empty : (S.filter fun g : V ↪ W ↦ u.image g ∉ H) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr; intro g hg
        rw [eq,(Finset.mem_filter.mp hg).2]; exact not_not_intro he
      simp [empty]
    · obtain ⟨z,zu,zs⟩ := Finset.not_subset.mp sub
      apply slot zs M room _ b; intro g hg
      let f := (u.erase z).image g
      let bad := (sliceEdges A r t \ H).filter (f ⊆ ·)
      let letter (v : Finset W) := v \ f
      have rank : f.card = r-1 := by
        dsimp only [f]
        rw [Finset.card_image_of_injective _ g.injective, Finset.card_erase_of_mem zu,
          (shape u hu).1]
      have small : (bad.biUnion letter).card ≤ b := Finset.card_biUnion_le.trans (by
        apply le_trans _ (missing f rank); calc
          _ ≤ ∑ _v ∈ bad, 1 := Finset.sum_le_sum fun v hv ↦ by
            obtain ⟨inc,sub⟩ := Finset.mem_filter.mp hv
            have vs := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp
              (Finset.mem_sdiff.mp inc).1).1).2
            dsimp only [letter]; rw [Finset.card_sdiff_of_subset sub,rank,vs]; omega
          _ = _ := by simp [bad])
      refine ⟨bad.biUnion letter,small,fun h hh same miss ↦ ?_⟩
      have key : f = (u.erase z).image h := Finset.image_congr fun a ha ↦
        (same a (Finset.mem_erase.mp ha).1).symm
      have align := (Finset.mem_filter.mp hh).1
      have contained : f ⊆ u.image h := key ▸ Finset.image_subset_image (Finset.erase_subset ..)
      have used : u.image h ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨placement_in_slice align (shape u hu).1 (shape u hu).2,miss⟩,contained⟩
      refine Finset.mem_biUnion.mpr ⟨_,used,Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem h zu,?_⟩⟩
      rw [key]; intro hit; obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hit
      exact (Finset.mem_erase.mp hq).1 (h.injective eq)

/-- **Placements through a root that use an extra letter.** Let $v$ be the size of the template
vertex alphabet and let both host sides have at least $M+v$ letters. In the color-compatible
fiber $S$ taking $s$ to $e$, let $T_x$ count the placements using a given $x\notin e$. Then
$MT_x\le v|S|$, including when $M=0$ or $S$ is empty. No deletion hypothesis is needed.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted extension counts; extra letter comparison)][glockKuhnLoOsthus2023]. -/
public theorem slice_fiber_extra (B : Finset V) (A : Finset W) (s : Finset V) (e : Finset W)
    {x : W} (xe : x ∉ e) (M : ℕ) (room : M + Fintype.card V ≤ A.card ∧
      M + Fintype.card V ≤ (Finset.univ \ A).card) :
    let S := sliceFiber B A s e
    M * (S.filter fun g : V ↪ W ↦ x ∈ Finset.univ.image g).card ≤ Fintype.card V * S.card := by
  classical
  intro S
  apply (union_count S Finset.univ (fun z (g : V ↪ W) ↦ g z = x) _ _ M 1 _).trans_eq
  · simp
  · intro g hg; obtain ⟨gs,hit⟩ := Finset.mem_filter.mp hg
    obtain ⟨z,_,eq⟩ := Finset.mem_image.mp hit
    exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,Finset.mem_filter.mpr ⟨gs,eq⟩⟩
  · intro z _; by_cases zs : z ∈ s
    · have empty : (S.filter fun g : V ↪ W ↦ g z = x) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr; intro g hg eq
        exact xe (eq ▸ (Finset.mem_filter.mp hg).2 ▸ Finset.mem_image_of_mem g zs)
      simp [empty]
    · exact slot zs M room _ 1 (fun g _ ↦ ⟨{x},by simp,fun f _ _ eq ↦ Finset.mem_singleton.mpr eq⟩)

end MathlibExt.Combinatorics.UniversalCycles
