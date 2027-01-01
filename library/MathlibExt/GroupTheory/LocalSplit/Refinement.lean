/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Module.IndecomposableModule
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Refining decompositions of projective modules

If finite projectives have unique decompositions, an indecomposable projective retract of a
binary product of finite projectives is a retract of one of the two factors.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted

/-- The family `N` of submodules of `M` decomposes `M` into indecomposable projective summands:
`M` is the internal direct sum of the `N i`, each indecomposable and projective. -/
def IsProjectiveDecomposition {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [DecidableEq ι] (N : ι → Submodule R M) : Prop :=
  DirectSum.IsInternal N ∧ ∀ i, IsIndecomposable R (N i) ∧ Module.Projective R (N i)

/-- `M` is uniquely, up to permutation and isomorphism of the summands, a direct sum of
indecomposable projective submodules: such a decomposition exists, and any two are matched by a
bijection of the index sets under which corresponding summands are isomorphic. -/
def HasUniqueProjectiveDecomposition (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] :
    Prop :=
  (∃ (ι : Type) (_ : DecidableEq ι) (N : ι → Submodule R M), IsProjectiveDecomposition N) ∧
    ∀ (ι κ : Type) [DecidableEq ι] [DecidableEq κ] (N : ι → Submodule R M)
      (N' : κ → Submodule R M), IsProjectiveDecomposition N → IsProjectiveDecomposition N' →
      ∃ e : ι ≃ κ, ∀ i, Nonempty (N i ≃ₗ[R] N' (e i))

end MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted

open MathlibExt.GroupTheory.LocalizedGroupRingProjectiveKrullSchmidtKourovka4Problem55Wanted

namespace LocalSplit

variable {S X Y Z : Type} [Ring S] [AddCommGroup X] [Module S X] [AddCommGroup Y] [Module S Y]
  [AddCommGroup Z] [Module S Z]

/-- An inclusion of `X` into `Y` with a linear retraction. -/
def Retracts (S X Y : Type) [Ring S] [AddCommGroup X] [Module S X] [AddCommGroup Y]
    [Module S Y] : Prop :=
  ∃ (i : X →ₗ[S] Y) (p : Y →ₗ[S] X), Function.LeftInverse p i

lemma Retracts.trans (h : Retracts S X Y) (h' : Retracts S Y Z) : Retracts S X Z := by
  obtain ⟨i, p, hp⟩ := h
  obtain ⟨j, q, hq⟩ := h'
  exact ⟨j.comp i, p.comp q, fun x => by simp only [LinearMap.comp_apply, hq _, hp _]⟩

lemma Retracts.of_equiv (e : X ≃ₗ[S] Y) : Retracts S X Y :=
  ⟨e.toLinearMap, e.symm.toLinearMap, e.symm_apply_apply⟩

/-- A retract of a projective module is projective, a corollary of `Module.Projective.of_split`. -/
lemma Retracts.projective [Module.Projective S Y] (h : Retracts S X Y) : Module.Projective S X := by
  obtain ⟨i, p, hp⟩ := h
  exact Module.Projective.of_split i p (LinearMap.ext hp)

/-- A retract of a finitely generated module is finitely generated.
This is a corollary of `Module.Finite.of_surjective` applied to the retraction. -/
lemma Retracts.finite [Module.Finite S Y] (h : Retracts S X Y) : Module.Finite S X := by
  obtain ⟨i, p, hp⟩ := h
  exact Module.Finite.of_surjective p hp.surjective

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

private lemma component_compl {N : ι → Submodule S X} (h : DirectSum.IsInternal N) (i : ι) :
    IsCompl (N i) (⨆ j, ⨆ (_ : j ≠ i), N j) :=
  IsCompl.of_eq (h.submodule_iSupIndep i).eq_bot
    ((iSup_split_single N i).symm.trans h.submodule_iSup_eq_top)

lemma component_retract {N : ι → Submodule S X} (h : DirectSum.IsInternal N) (i : ι) :
    Retracts S (N i) X := by
  have hc := component_compl h i
  exact ⟨(N i).subtype, (N i).projectionOnto _ hc, Submodule.projectionOnto_apply_left hc⟩

private lemma transport (e : X ≃ₗ[S] Y) (h : IsIndecomposable S X ∧ Module.Projective S X) :
    IsIndecomposable S Y ∧ Module.Projective S Y := by
  let : Nontrivial X := h.1.1
  let : Module.Projective S X := h.2
  refine ⟨⟨e.symm.toEquiv.nontrivial, ?_⟩, Module.Projective.of_equiv e⟩
  intro P Q hPQ
  let f := Submodule.orderIsoMapComap e.symm
  have hf (T : Submodule S Y) (ht : f T = ⊥) : T = ⊥ :=
    f.injective (ht.trans f.map_bot.symm)
  exact (h.1.2 _ _ (f.isCompl_iff.mp hPQ)).imp (hf _) (hf _)

omit [DecidableEq ι] [DecidableEq κ] in
private lemma combine_indep {L : Type} [CompleteLattice L] [IsModularLattice L]
    {N : ι → L} {M : κ → L} (h : iSupIndep N) (h' : iSupIndep M)
    (hd : Disjoint (⨆ i, N i) (⨆ j, M j)) : iSupIndep (Sum.elim N M) := by
  rintro (i | j)
  · rw [iSup_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inl.injEq]
    apply (h i).disjoint_sup_right_of_disjoint_sup_left
    rw [← iSup_split_single]
    exact hd.mono_right (iSup_le fun j => iSup_le fun _ => le_iSup M j)
  · rw [iSup_sum, sup_comm]
    simp only [Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inr.injEq]
    apply (h' j).disjoint_sup_right_of_disjoint_sup_left
    rw [← iSup_split_single]
    exact hd.symm.mono_right (iSup_le fun i => iSup_le fun _ => le_iSup N i)

private lemma combine {N : ι → Submodule S X} {M : κ → Submodule S Y}
    (h : IsProjectiveDecomposition N) (h' : IsProjectiveDecomposition M)
    (i : X →ₗ[S] Z) (j : Y →ₗ[S] Z) (hi : Function.Injective i) (hj : Function.Injective j)
    (hc : IsCompl i.range j.range) :
    IsProjectiveDecomposition (Sum.elim (fun a => (N a).map i) (fun b => (M b).map j)) := by
  have ht : IsCompl (⨆ a, (N a).map i) (⨆ b, (M b).map j) := by
    rwa [← Submodule.map_iSup, ← Submodule.map_iSup, h.1.submodule_iSup_eq_top,
      h'.1.submodule_iSup_eq_top, Submodule.map_top, Submodule.map_top]
  refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (combine_indep (i.iSupIndep_map hi h.1.submodule_iSupIndep)
      (j.iSupIndep_map hj h'.1.submodule_iSupIndep) ht.disjoint) ?_, ?_⟩
  · rw [iSup_sum]; exact ht.sup_eq_top
  · rintro (a | b)
    · exact transport (Submodule.equivMapOfInjective i hi (N a)) (h.2 a)
    · exact transport (Submodule.equivMapOfInjective j hj (M b)) (h'.2 b)

private lemma singleton (h : IsIndecomposable S Z) [Module.Projective S Z] :
    IsProjectiveDecomposition (fun _ : Unit => (⊤ : Submodule S Z)) := by
  refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ (by simp),
    fun _ => transport (Submodule.topEquiv).symm ⟨h, inferInstance⟩⟩
  intro i
  simp

/-- Unique decomposition for finite projectives forces any indecomposable projective retract
of a product of two finite projectives to be a retract of at least one factor. -/
theorem retract_or [Module.Projective S X] [Module.Finite S X]
    [Module.Projective S Y] [Module.Finite S Y] [Module.Projective S Z]
    (all : ∀ (T : Type) [AddCommGroup T] [Module S T], Module.Projective S T →
      Module.Finite S T → HasUniqueProjectiveDecomposition S T)
    (hZ : IsIndecomposable S Z) (h : Retracts S Z (X × Y)) : Retracts S Z X ∨ Retracts S Z Y := by
  obtain ⟨ι, dι, N, hN⟩ := (all X inferInstance inferInstance).1
  obtain ⟨κ, dκ, M, hM⟩ := (all Y inferInstance inferInstance).1
  have hp := combine hN hM (LinearMap.inl S X Y) (LinearMap.inr S X Y)
    LinearMap.inl_injective LinearMap.inr_injective LinearMap.isCompl_range_inl_inr
  obtain ⟨i, p, hpi⟩ := h
  let q := i.rangeRestrict.comp p
  have hq : ∀ x : i.range, q x = x := by
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (congrArg i (hpi x))
  have hc := LinearMap.isCompl_of_proj hq
  have hk : Retracts S q.ker (X × Y) :=
    ⟨q.ker.subtype, q.ker.projectionOnto _ hc.symm, Submodule.projectionOnto_apply_left hc.symm⟩
  obtain ⟨τ, dτ, U, hU⟩ := (all q.ker hk.projective hk.finite).1
  have hp' := combine (singleton hZ) hU i q.ker.subtype hpi.injective
    (Submodule.subtype_injective _) (by rw [Submodule.range_subtype]; exact hc)
  obtain ⟨e, he⟩ := (all (X × Y) inferInstance inferInstance).2 _ _ _ _ hp' hp
  let l := Submodule.topEquiv (R := S) (M := Z)
  have hs := (l.symm.trans (Submodule.equivMapOfInjective i hpi.injective ⊤)).trans
    (he (Sum.inl ())).some
  generalize e (Sum.inl ()) = a at hs
  rcases a with a | a
  · let u := Submodule.equivMapOfInjective (LinearMap.inl S X Y) LinearMap.inl_injective (N a)
    exact Or.inl ((Retracts.of_equiv (hs.trans u.symm)).trans (component_retract hN.1 a))
  · let u := Submodule.equivMapOfInjective (LinearMap.inr S X Y) LinearMap.inr_injective (M a)
    exact Or.inr ((Retracts.of_equiv (hs.trans u.symm)).trans (component_retract hM.1 a))

/-- Under uniqueness, a retract of two copies of a binary product is generated by its
summands that split off one factor. It suffices to test an additive property there. -/
theorem retract_induction [Module.Projective S X] [Module.Finite S X]
    [Module.Projective S Y] [Module.Finite S Y]
    (all : ∀ (T : Type) [AddCommGroup T] [Module S T], Module.Projective S T →
      Module.Finite S T → HasUniqueProjectiveDecomposition S T)
    (h : Retracts S Z ((X × Y) × (X × Y))) (P : Z → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (piece : ∀ (U : Submodule S Z) (q : Z →ₗ[S] U), Function.LeftInverse q U.subtype →
      (Retracts S U X ∨ Retracts S U Y) → ∀ x : U, P x) (z : Z) : P z := by
  obtain ⟨ι, dι, N, hN⟩ := (all Z h.projective h.finite).1
  have hz : z ∈ ⨆ i, N i := by rw [hN.1.submodule_iSup_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction N (motive := P) hz ?_ zero add
  intro a x hx
  let : Module.Projective S (N a) := (hN.2 a).2
  have hi := (hN.2 a).1
  have ht := component_retract (N := N) hN.1 a
  have hp := or_self_iff.mp (retract_or all hi (ht.trans h))
  have hc := component_compl hN.1 a
  exact piece (N a) ((N a).projectionOnto _ hc) (Submodule.projectionOnto_apply_left hc)
    (retract_or all hi hp) ⟨x, hx⟩

end LocalSplit
