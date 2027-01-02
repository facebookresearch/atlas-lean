/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.RunLedger

/-!
# Owner coordinates and exact set operations for tagged hosts
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Cones of specified physical sheets.** Attach the tag $x_i$ to each face of
$K_i$ for owners in $P$. The sheets may have different holes or be empty.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; tagged sheet
families)][glockJoosKuhnOsthus2020]. -/
@[expose] public def ownedCones {I W : Type*} [DecidableEq W] (x : I → W) (P : Finset I)
    (K : I → Finset (Finset W)) := P.biUnion fun i ↦ (K i).image (insert (x i))

/-- **Per-owner coordinates of a cone family.** With distinct tags outside the common
inner alphabet $Y$, the link at $x_i$ is exactly $K_i$ for $i\in P$ and is empty for
other owners whose tag is also exterior. No disjointness between inner sheets is needed.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; uniqueness
of cone coordinates)][glockJoosKuhnOsthus2020]. -/
public theorem mem_owned_link {I W : Type*} [DecidableEq W] {x : I ↪ W} {Y : Finset W}
    {P : Finset I} {K : I → Finset (Finset W)} {i : I} {f : Finset W} (out : x i ∉ Y)
    (sub : ∀ j ∈ P, ∀ e ∈ K j, e ⊆ Y) :
    f ∈ vertexLink (ownedCones x P K) (x i) ↔ i ∈ P ∧ f ∈ K i := by
  constructor
  · intro hf; obtain ⟨away,hit⟩ := mem_vertexLink.mp hf
    obtain ⟨j,hj,cell⟩ := Finset.mem_biUnion.mp hit; obtain ⟨e,ek,eq⟩ := Finset.mem_image.mp cell
    have same := (Finset.mem_insert.mp (eq.symm ▸ Finset.mem_insert_self (x i) f)).resolve_right
      (fun h ↦ out (sub j hj e ek h))
    obtain rfl := x.injective same
    have trim := congrArg (fun z : Finset W ↦ z.erase (x i)) eq
    rw [Finset.erase_insert (fun h ↦ out (sub i hj e ek h)),Finset.erase_insert away] at trim
    exact ⟨hj,trim ▸ ek⟩
  · rintro ⟨hi,hf⟩
    exact mem_vertexLink.mpr ⟨fun h ↦ out (sub i hi f hf h),
      Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ hf⟩⟩

/-- **Reading the unique batch for one owner.** At an executed depth $j<L$, the batch selected by
the key of $i\in P$ modulo $2^{j+2}$ is active and is the unique active cohort containing $i$. At
each offset $z=0,1,2$, its vertex block is the dyadic block at depth $j+z$ with the owner's key
modulo $2^{j+z}$: respectively the parent, child and protected grandchild.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortices)][glockKuhnLoOsthus2023]. -/
public theorem owner_batch_facts {I W : Type*} (P : Finset I) (Y : Finset W) (num : W → ℕ)
    (key : I → ℕ) {L j : ℕ} (jl : j < L) {i : I} (hi : i ∈ P) : let b := ownerBatch key j i
    b ∈ cutStage L j ∧ i ∈ cutCohort P key b ∧ (∀ k ∈ cutStage L j, i ∈ cutCohort P key k → k = b) ∧
      ∀ z ≤ 2, cutBlock Y num b z = dyadicBlock Y num (j+z) (key i % (2^(j+z))) := by
  intro b
  have pos : 0 < 2^(j+2) := Nat.pow_pos (by decide)
  refine ⟨?_,Finset.mem_filter.mpr ⟨hi,rfl⟩,fun k hk h ↦ ?_,fun z hz ↦ ?_⟩
  · rw [cutStage,ite_eq_left jl]; exact Finset.mem_image_of_mem (Prod.mk j)
      (Finset.mem_range.mpr (Nat.mod_lt _ pos))
  · rw [cutStage,ite_eq_left jl] at hk; obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hk
    exact Prod.ext rfl (Finset.mem_filter.mp h).2.symm
  · change dyadicBlock Y num (j+z) ((key i % (2^(j+2))) % (2^(j+z))) = _
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : j+z ≤ j+2))]

/-- **Links commute with the actual subtraction of edge families.** Removing $B$
from $A$ removes exactly its link at $x$, including when $B$ is not contained in $A$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links and
residuals)][glockJoosKuhnOsthus2020]. -/
public theorem link_subtract {W : Type*} [DecidableEq W] (A B : Finset (Finset W)) (x : W) :
    vertexLink (A \ B) x = vertexLink A x \ vertexLink B x := by
  ext e; simp only [mem_vertexLink,Finset.mem_sdiff]; tauto

end MathlibExt.Combinatorics.UniversalCycles
