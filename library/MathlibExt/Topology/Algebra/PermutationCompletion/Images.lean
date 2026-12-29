/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Algebra.PermutationCompletion.Pointwise
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Tactic

/-!
# The closure of permutations among maps
-/

public noncomputable section
open Set Function Filter Topology UniformSpace
namespace Topology.PermutationCompletion

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

lemma closed_injections : IsClosed {f : A → A | Injective f} := by
  have e : {f : A → A | Injective f} = ⋂ (i : A) (j : A) (_ : i ≠ j),
      {f | f i ≠ f j} := by
    ext f; simp only [mem_ofPred_eq,mem_iInter]; exact injective_iff_pairwise_ne
  rw [e]; refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
  let v (f : A → A) := (f i,f j)
  have c : Continuous v := (continuous_apply i).prodMk (continuous_apply j)
  exact (isClosed_discrete {p : A × A | p.1 ≠ p.2}).preimage c

omit [TopologicalSpace A] [DiscreteTopology A] in
lemma finite_match (f : A → A) (inj : Injective f) (K : Set A) (fin : K.Finite) :
    ∃ p : Equiv.Perm A, EqOn p f K ∧ ∀ x ∉ K ∪ f '' K, p x = x := by
  classical
  let S := K ∪ f '' K
  let a (x : K) : S := ⟨x,Or.inl x.property⟩
  let b (x : K) : S := ⟨f x,Or.inr (mem_image_of_mem _ x.property)⟩
  have := fin.to_subtype
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair a b
    (fun _ _ e => Subtype.ext (congrArg (fun z : S => z.val) e))
    (fun _ _ e => Subtype.ext (inj (congrArg (fun z : S => z.val) e)))
  let p := q.extendDomain (Equiv.refl S)
  refine ⟨p,?_,fun x hx => q.extendDomain_apply_not_subtype _ hx⟩
  intro x hx; have h := congrArg Subtype.val (hq ⟨x,hx⟩)
  exact (q.extendDomain_apply_subtype _ (show x ∈ S from Or.inl hx)).trans h

/-- **The pointwise closure of permutations in a discrete function product consists of injections.**
A self-map of a discrete set is approximable on every finite subset by permutations exactly
when it is injective. This holds on arbitrary sets, without a countability assumption.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§28′6x, 28.Wx–Xx, printed p. 155, for the map and inverse topologies on homeomorphism groups;
§27x, 27.19x, p. 150, for invariant metrization context. The result here is derived. -/
theorem closure_permutations : closure (range (fun p : Equiv.Perm A => (p : A → A))) =
    {f : A → A | Injective f} := by
  have sub : range (fun p : Equiv.Perm A => ⇑p) ⊆ {f | Injective f} := by
    rintro _ ⟨p,rfl⟩; exact p.injective
  refine subset_antisymm (closure_minimal sub closed_injections) ?_
  intro f hf; apply mem_closure_iff_nhds.mpr; intro U hU
  rw [nhds_pi] at hU; simp only [nhds_discrete] at hU
  obtain ⟨S,fin,h⟩ := mem_pi_pure.mp hU
  obtain ⟨p,hp,_⟩ := finite_match f hf S fin
  exact ⟨p,h p (fun _ hx => hp hx),⟨p,rfl⟩⟩

end Topology.PermutationCompletion
