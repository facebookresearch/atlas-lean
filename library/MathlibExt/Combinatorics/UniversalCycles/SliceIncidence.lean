/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.SliceDamage
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Relative regularity and spread of the intact slice parents
-/

namespace MathlibExt.Combinatorics.UniversalCycles

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

private theorem exists_aligned (B : Finset V) (A : Finset W) (space : Fintype.card V ≤ A.card ∧
    Fintype.card V ≤ (Finset.univ \ A).card) : (alignedPlacements B A).Nonempty := by
  classical
  obtain ⟨l,left⟩ := Function.Embedding.exists_of_card_le_finset space.1
  obtain ⟨r,right⟩ := Function.Embedding.exists_of_card_le_finset space.2
  have a (x : V) : l x ∈ A := left ⟨x,rfl⟩
  have c (x : V) : r x ∉ A := (Finset.mem_sdiff.mp (right ⟨x,rfl⟩)).2
  let g (x : V) := if x ∈ B then l x else r x
  have inj : Function.Injective g := by
    intro x y eq
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp only [g,hx,hy,↓reduceIte] at eq
    · exact l.injective eq
    · exact False.elim (c y (eq ▸ a x))
    · exact False.elim (c x (eq.symm ▸ a y))
    · exact r.injective eq
  refine ⟨⟨g,inj⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z ↦ ?_⟩⟩
  change g z ∈ A ↔ z ∈ B; by_cases h : z ∈ B <;> simp [g,h,a,c]

private theorem split_count (B : Finset V) (A : Finset W) (F : Finset (Finset V)) (e : Finset W)
    (ok : (V ↪ W) → Prop) [DecidablePred ok] :
    ((alignedPlacements B A).filter fun g : V ↪ W ↦ e ∈ F.image (Finset.image g) ∧ ok g).card =
      ∑ s ∈ F, ((sliceFiber B A s e).filter ok).card := by
  classical
  let D (s : Finset V) := (sliceFiber B A s e).filter ok
  have eq : ((alignedPlacements B A).filter fun g : V ↪ W ↦ e ∈ F.image (Finset.image g) ∧ ok g) =
      F.biUnion D := by
    ext g; simp only [D,sliceFiber,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_image]; grind
  rw [eq]; apply Finset.card_biUnion; intro i _ j _ ij
  apply Finset.disjoint_left.mpr; intro g hi hj
  have eq₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
  have eq₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
  exact ij (Finset.image_injective g.injective (eq₁.trans eq₂.symm))

/-- **Counts of intact parents at live slice edges.** Let $v$ be the size of the template vertex
alphabet. Each edge of the nonempty template $F$ has rank $r$ and meets its distinguished side in
$t$ letters. Both host sides have size at least $M+v$. Let $H$ be contained in the corresponding
slice, with at most $b$ missing slice edges through each $(r-1)$-set (natural subtraction). There
is a reference count $D>0$ with the following bounds for each $e\in H$. Let $T$ count
color-compatible placements sending every template edge into $H$ and some template edge to $e$.
Then $T\le D$ and $M(D-T)\le |F|bD$. For each $x\notin e$, if $T_x$ of those placements use $x$,
then $MT_x\le vD$. The reference on the right is $D$, not $T$; the inequalities require no
division when $M=0$ or $T=0$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted placements; uniform colored parent bounds)][glockKuhnLoOsthus2023]. -/
public theorem slice_parent_counts (B : Finset V) (A : Finset W) (F : Finset (Finset V))
    (H : Finset (Finset W)) (r t M b : ℕ) (ne : F.Nonempty) (room : M + Fintype.card V ≤ A.card ∧
      M + Fintype.card V ≤ (Finset.univ \ A).card) (shape : ∀ u ∈ F, u.card = r ∧ (u ∩ B).card = t)
    (sub : H ⊆ sliceEdges A r t) (missing : ∀ g : Finset W, g.card = r-1 →
      ((sliceEdges A r t \ H).filter (g ⊆ ·)).card ≤ b) :
    let live := (alignedPlacements B A).filter fun g : V ↪ W ↦ ∀ s ∈ F, s.image g ∈ H
    ∃ D : ℕ, 0 < D ∧ ∀ e ∈ H,
      let parents := live.filter fun g : V ↪ W ↦ e ∈ F.image (Finset.image g)
      parents.card ≤ D ∧ M * (D - parents.card) ≤ F.card * b * D ∧ ∀ x ∉ e,
        M * (parents.filter fun g : V ↪ W ↦ x ∈ Finset.univ.image g).card ≤ Fintype.card V * D := by
  classical
  intro live
  obtain ⟨g,hg⟩ := exists_aligned B A ⟨by omega,by omega⟩; obtain ⟨s₀,h₀⟩ := ne
  let e₀ := s₀.image g
  have initial := placement_in_slice hg (shape s₀ h₀).1 (shape s₀ h₀).2
  let D := ∑ s ∈ F, (sliceFiber B A s e₀).card
  have hp : 0 < (sliceFiber B A s₀ e₀).card := Finset.card_pos.mpr
    ⟨g,Finset.mem_filter.mpr ⟨hg,rfl⟩⟩
  refine ⟨D,hp.trans_le
    (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (sliceFiber B A i e₀).card) h₀),?_⟩
  intro e he parents
  have slice := Finset.mem_filter.mp (sub he)
  have norm : D = ∑ s ∈ F, (sliceFiber B A s e).card := Finset.sum_congr rfl fun s _ ↦
    slice_fiber_regular B A s
      ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp initial).1).2.trans
        (Finset.mem_powersetCard.mp slice.1).2.symm)
      ((Finset.mem_filter.mp initial).2.trans slice.2.symm)
  let full := (alignedPlacements B A).filter fun g : V ↪ W ↦ e ∈ F.image (Finset.image g)
  let ok (g : V ↪ W) := ∀ s ∈ F, s.image g ∈ H
  have total : full.card = D := by
    rw [norm]; simpa only [and_true,Finset.filter_true] using split_count B A F e (fun _ ↦ True)
  have eq : parents = full.filter ok := by
    ext f; simp only [parents,live,full,ok,Finset.mem_filter]; tauto
  rw [eq]; refine ⟨(Finset.card_filter_le ..).trans_eq total,?_,?_⟩
  · have complement : D - (full.filter ok).card = (full.filter fun g ↦ ¬ok g).card := by
      have cut := Finset.card_filter_add_card_filter_not (s := full) ok; omega
    rw [complement]; have count := split_count B A F e (fun g ↦ ¬ok g)
    rw [show (full.filter fun g ↦ ¬ok g).card = _ from
      (by simpa only [full,Finset.filter_filter] using count)]
    rw [norm,Finset.mul_sum,Finset.mul_sum]; exact Finset.sum_le_sum fun s hs ↦
      slice_fiber_damage B A F H r t M b room shape missing hs he
  · intro x xe
    have inc := Finset.card_le_card (Finset.filter_subset_filter
      (fun g : V ↪ W ↦ x ∈ Finset.univ.image g) (Finset.filter_subset ok full))
    apply (Nat.mul_le_mul_left M inc).trans
    have count := split_count B A F e (fun g : V ↪ W ↦ x ∈ Finset.univ.image g)
    rw [show (full.filter fun g : V ↪ W ↦ x ∈ Finset.univ.image g).card = _ from
      (by simpa only [full,Finset.filter_filter] using count),norm,Finset.mul_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun s _ ↦ slice_fiber_extra B A s e xe M room

end MathlibExt.Combinatorics.UniversalCycles
