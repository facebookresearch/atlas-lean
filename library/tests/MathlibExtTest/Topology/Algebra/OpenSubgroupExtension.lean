/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Algebra.OpenSubgroupExtension.Basis
import MathlibExt.Topology.Algebra.OpenSubgroupExtension.Mixed
import MathlibExt.Topology.Algebra.OpenSubgroupExtension.Normal
import MathlibExt.Topology.Algebra.OpenSubgroupExtension.Splitting
import Mathlib.Tactic

/-!
# Tests of the prescribed and ambient topologies
-/

noncomputable section
open Set Function Filter Topology Topology.OpenSubgroupExtension
namespace OpenSubgroupExtensionTest

variable {G H : Type*} [Group G] [Group H] [t : TopologicalSpace H] [IsTopologicalGroup H]
variable (i : H →* G) (inj : Injective i)

example (g : G) : @IsOpenEmbedding H G t (cosetTopology i) (chart i g) := chart_embed i inj g
example (g : G) : @nhds G (cosetTopology i) g = map (chart i g) (𝓝 1) := neighborhood i inj g
example (T S : GroupTopology G) (h : Extends i T) (k : Extends i S) : T = S :=
  unique_extension i h k
example (T : GroupTopology G) (h : Extends i T) : T = GroupTopology.coinduced i :=
  (coinduced_eq i T h).symm
example (T : GroupTopology G) (h : @nhds G T.1 1 = map i (𝓝 1)) : Extends i T :=
  (filter_iff i inj T).mpr h
example (T : GroupTopology G) {ι : Type*} {p : ι → Prop} {U : ι → Set H}
    (b : (𝓝 1).HasBasis p U) (h : (@nhds G T.1 1).HasBasis p (fun j => i '' U j)) :
    Extends i T := (basis_iff i inj T b).mpr h
example (g : G) (x : overlap i g) : i (partialConj i inj g x).val = g*i x.val*g⁻¹ :=
  partial_read ..
example (g : G) (y : overlap i g⁻¹) : i ((partialConj i inj g).symm y).val = g⁻¹*i y.val*g :=
  partial_inv_read ..
example (T : GroupTopology G) (h : Extends i T) (g : G) : Continuous (partialConj i inj g) :=
  ((overlap_iff i inj).mp ⟨T,h,fun _ k => unique_extension i k h⟩ g).2.1
example (g : G) (h : ¬ IsOpen (overlap i g : Set H)) : ¬ ∃ T, Extends i T := by
  rintro ⟨T,e⟩; exact h (((overlap_iff i inj).mp ⟨T,e,fun _ k => unique_extension i k e⟩ g).1)
example {A : Type*} [CommGroup A] (L : Subgroup A) [TopologicalSpace L] [IsTopologicalGroup L] :
    ∃ T, Extends L.subtype T := by
  obtain ⟨T,h,_⟩ := abelian_basis L (𝓝 (1 : L)).basis_sets; exact ⟨T,h.1⟩
example [TopologicalSpace G] [IsTopologicalGroup G] (L : Subgroup G) (op : IsOpen (L : Set G))
    (q : G ⧸ L) (x : L) : (splitting L op Quotient.out Quotient.out_eq').symm (q,x) = q.out*x.val :=
  assemble_read ..
example [TopologicalSpace G] [IsTopologicalGroup G] (L : Subgroup G) (op : IsOpen (L : Set G))
    (h : SecondCountableTopology G) : Countable (G ⧸ L) := ((second_countable L op).mp h).2
example : ¬ ∃ T, Extends axis T := swap_obstruction
example : overlap axis flip = ⊥ := swap_overlap
example : ¬ ∃ T : GroupTopology ((Fin 2 → Multiplicative ℝ) ⋊[permute] Equiv.Perm (Fin 2)),
    @IsOpenEmbedding _ _ mixed.toTopologicalSpace T.1 SemidirectProduct.inl := mixed_obstruction.2

example (s : Equiv.Perm (Fin 2)) (x : Fin 2 → Multiplicative ℝ) :
    permute s x 1 = x (s.symm 1) := permute_read ..
example : mixed.toTopologicalSpace =
    TopologicalSpace.induced (fun f : Fin 2 → Multiplicative ℝ => f 0) inferInstance ⊓
    TopologicalSpace.induced (fun f : Fin 2 → Multiplicative ℝ => f 1) ⊥ := mixed_read

example {K : Type*} [Monoid K] [TopologicalSpace K] [ContinuousMul K]
    (T : GroupTopology G) (e : Extends i T) (f : G →* K) (h : Continuous (f.comp i)) :
    Continuous[T.1, inferInstance] f := (restrict_iff i T e f).mpr h

end OpenSubgroupExtensionTest
