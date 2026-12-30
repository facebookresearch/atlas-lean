/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.FractionalPaired
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Gluing a spread paired cover using only the specified parent charts
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Fractional cover from prescribed intact grids.** Let $H$ be $r$-uniform, $a>0$, and take a
finite family of width-$(a+1)$ parent embeddings with all transversals in $H$. Fix $D,M>0$ and a
natural $v$. For each edge $e\in H$, let $T$ be the number of these parents containing $e$ as a
transversal. Require $T\le D$ and $2(a+1)^r a^r(D-T)\le T$. For every $x\notin e$, require $M
T_x\le vD$, where $T_x$ counts those same parents whose image also contains $x$. There is a
finite family of embedded width-$a$ grids in $H$, each with $a^r$ edges and strictly positive
rational weight. Total weight through each edge is one, and through each distinct pair it is at
most $2(a+1)^r v/M$.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: fractional decompositions; restricted transversal gluing)][glockKuhnLoOsthus2023]. -/
public theorem restricted_grid_cover {W : Type} [DecidableEq W] (r a : ℕ) (ha : 0 < a)
    (H : Finset (Finset W)) (rank : ∀ e ∈ H, e.card = r)
    (G : Finset (Fin r × Fin (a + 1) ↪ W)) (inside : ∀ g ∈ G, ∀ u, gridPoint g u ∈ H)
    (D M v : ℕ) (dp : 0 < D) (mp : 0 < M)
    (regular : ∀ e ∈ H, let T := G.filter fun g ↦ e ∈ Finset.univ.image (gridPoint g)
      T.card ≤ D ∧ 2 * (a + 1) ^ r * a ^ r * (D - T.card) ≤ T.card ∧ ∀ x ∉ e,
        M * (T.filter fun g ↦ x ∈ Finset.univ.image (g : Fin r × Fin (a + 1) ↪ W)).card ≤ v * D) :
    ∃ (I : Type) (_ : Fintype I) (P : I → Finset (Finset W)) (w : I → ℚ),
      (∀ i, (P i).card = a ^ r ∧ 0 < w i ∧ P i ⊆ H ∧ ∃ g : Fin r × Fin a ↪ W,
        P i = Finset.univ.image (gridPoint g)) ∧
      (∀ e ∈ H, (∑ i, if e ∈ P i then w i else 0) = 1) ∧ ∀ e ∈ H, ∀ f ∈ H, e ≠ f →
        (∑ i, if e ∈ P i ∧ f ∈ P i then w i else 0) ≤ 2 * ((a + 1 : ℕ) : ℚ) ^ r * v / M := by
  classical
  let U := Fin r → Fin (a + 1)
  let chart (g : ↥G) := gridPoint g.val
  have hit (e : Finset W) : (Finset.univ.filter fun g : ↥G ↦ e ∈ Finset.univ.image (chart g)).card =
      (G.filter fun g ↦ e ∈ Finset.univ.image (gridPoint g)).card := by
    change (G.attach.filter (fun g ↦ e ∈ Finset.univ.image (gridPoint g.val))).card = _
    rw [Finset.filter_attach (fun g : Fin r × Fin (a + 1) ↪ W ↦ e ∈ Finset.univ.image
      (gridPoint g)) G,Finset.card_map,Finset.card_attach]
  obtain ⟨weights,bounds,loads⟩ := positive_subgrid_gluing r a D ha dp H chart
    (fun i ↦ gridPoint_injective _) (fun i ↦ inside i.val i.property) (fun e he ↦ by
      dsimp only; rw [hit]; exact ⟨(regular e he).1,(regular e he).2.1⟩)
  let I := ↥G × U
  let P (i : I) := omitSubgrid (chart i.1) i.2
  let w (i : I) := weights i.1 i.2
  have parent (i : I) {e : Finset W} (he : e ∈ P i) : e ∈ Finset.univ.image (chart i.1) :=
    Finset.image_subset_image (Finset.filter_subset ..) he
  have containment (i : I) {e : Finset W} (he : e ∈ P i) : e ⊆ Finset.univ.image i.1.val := by
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (parent i he)
    intro x hx; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have Dp : 0 < (D : ℚ) := by exact_mod_cast dp
  have Mp : 0 < (M : ℚ) := by exact_mod_cast mp
  have simple (i) : w i ≤ 2 / (D : ℚ) := (bounds i.1 i.2).2.trans (by
    apply div_le_div_of_nonneg_left (by norm_num) Dp
    have one : (1:ℚ) ≤ (a : ℚ) ^ r := one_le_pow₀ (by exact_mod_cast ha)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one Dp.le)
  refine ⟨I,inferInstance,P,w,fun i ↦ ?_,fun e he ↦ (Fintype.sum_prod_type _).trans (loads e he),?_⟩
  · obtain ⟨g,eq⟩ := omitted_grid_embedding i.1.val i.2
    have same : P i = Finset.univ.image (gridPoint g) := eq.symm
    refine ⟨?_,lt_of_lt_of_le (by positivity) (bounds i.1 i.2).1,fun e he ↦ ?_,
      ⟨g,same⟩⟩
    · rw [same,Finset.card_image_of_injective _ (gridPoint_injective _)]; simp
    · obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (parent i he); exact inside _ i.1.property u
  · intro e he f hf ne
    obtain ⟨x,xf,xe⟩ := Finset.not_subset.mp (show ¬f ⊆ e from fun h ↦ ne
      (Finset.eq_of_subset_of_card_le h ((rank e he).trans (rank f hf).symm).le).symm)
    let A := (G.filter fun g ↦ e ∈ Finset.univ.image (gridPoint g)).filter
      (fun g ↦ x ∈ Finset.univ.image (g : Fin r × Fin (a + 1) ↪ W))
    let T := Finset.univ.filter fun i : I ↦ e ∈ P i ∧ f ∈ P i
    have count : T.card ≤ A.card * (a + 1) ^ r := by
      have le := Finset.card_le_card_of_injOn (s := T) (t := A ×ˢ (Finset.univ : Finset U))
        (fun i : I ↦ (i.1.val,i.2)) (fun i hi ↦ Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨i.1.property,parent i (Finset.mem_filter.mp hi).2.1⟩,
            containment i (Finset.mem_filter.mp hi).2.2 xf⟩,Finset.mem_univ _⟩)
        (fun i _ j _ eq ↦ Prod.ext (Subtype.ext (congrArg Prod.fst eq))
          (congrArg (fun u : (Fin r × Fin (a + 1) ↪ W) × U ↦ u.2) eq))
      simpa [U] using le
    have bound : M * A.card ≤ v * D := (regular e he).2.2 x xe
    have limit : (M:ℚ) * T.card ≤ v * D * ((a + 1:ℕ):ℚ) ^ r := by
      exact_mod_cast (show M * T.card ≤ v * D * (a + 1) ^ r from (Nat.mul_le_mul_left M count).trans
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ bound))
    rw [← Finset.sum_filter]; apply (Finset.sum_le_sum (s := T) (fun i _ ↦ simple i)).trans
    rw [Finset.sum_const,nsmul_eq_mul]; field_simp; nlinarith only [limit]

end MathlibExt.Combinatorics.UniversalCycles
