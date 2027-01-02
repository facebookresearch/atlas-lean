/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GroupLawsSharedDefs
import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Diagrams
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Finite support for consequences of group quasi-identities

A reduced product over the finite fragments of a theory combines counterexamples to one
quasi-identity. Its premises hold in the quotient because there are only finitely many of them.
-/

namespace MathlibExt.GroupTheory.GroupQuasiIdentityBasis

open Filter
open MathlibExt.GroupTheory.GroupLawsShared
open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted

private def eventuallyOne {I : Type} (l : Filter I) (K : I → Type) [∀ i, Group (K i)] :
    Subgroup (∀ i, K i) where
  carrier := {a | ∀ᶠ i in l, a i = 1}
  one_mem' := Eventually.of_forall fun _ => rfl
  mul_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with i hai hbi
    exact (congrArg₂ (· * ·) hai hbi).trans (one_mul 1)
  inv_mem' := by
    intro a ha
    filter_upwards [ha] with i hai
    exact (congrArg Inv.inv hai).trans inv_one

private instance eventuallyOneNormal {I : Type} (l : Filter I) (K : I → Type) [∀ i, Group (K i)] :
    (eventuallyOne l K).Normal where
  conj_mem n hn g := by
    change ∀ᶠ i in l, n i = 1 at hn
    change ∀ᶠ i in l, g i * n i * (g i)⁻¹ = 1
    filter_upwards [hn] with i hi
    rw [hi, mul_one, mul_inv_cancel]

private lemma eval_reduced {I J : Type} {l : Filter I} {K : I → Type} [∀ i, Group (K i)]
    {a : J → ∀ i, K i} {w : FreeGroup J} :
    FreeGroup.lift ((QuotientGroup.mk' (eventuallyOne l K)) ∘ a) w = 1 ↔
      ∀ᶠ i in l, FreeGroup.lift (fun j => a j i) w = 1 := by
  rw [← map_word]
  refine (QuotientGroup.eq_one_iff (N := eventuallyOne l K) (FreeGroup.lift a w)).trans ?_
  change (∀ᶠ i in l, FreeGroup.lift a w i = 1) ↔ _
  exact eventually_congr (Eventually.of_forall fun i =>
    congrArg (· = 1) (map_word (Pi.evalMonoidHom K i) a w) |> Iff.of_eq)

private lemma holds_reduced {I : Type} (l : Filter I) (K : I → Type) [∀ i, Group (K i)]
    (q : QuasiIdentity) (hq : ∀ᶠ i in l, q.HoldsIn (K i)) :
    q.HoldsIn ((∀ i, K i) ⧸ eventuallyOne l K) := by
  intro x hx
  choose a ha using fun j => QuotientGroup.mk'_surjective (eventuallyOne l K) (x j)
  have hex : QuotientGroup.mk' (eventuallyOne l K) ∘ a = x := funext ha
  rw [← hex] at hx ⊢
  apply eval_reduced.2
  have hp : ∀ᶠ i in l, ∀ w ∈ q.premises, FreeGroup.lift (fun j => a j i) w = 1 :=
    (eventually_all_finite q.premises.finite_toSet).2 fun w hw => eval_reduced.1 (hx w hw)
  filter_upwards [hq, hp] with i hi hpi
  exact hi _ hpi

/-- **Finite support of a consequence.** If a set of group quasi-identities implies a single
quasi-identity over all groups, some finite subset already implies it. -/
public theorem consequence_finite_support {B : Set QuasiIdentity} {q : QuasiIdentity}
    (h : QuasiIdentityConsequence B q) :
    ∃ s : Finset QuasiIdentity, ↑s ⊆ B ∧ QuasiIdentityConsequence (↑s) q := by
  classical
  by_contra! hn
  have bad (s : Finset B) : ∃ (K : Type) (_ : Group K), Models (Subtype.val '' (s : Set B)) K ∧
      ∃ x : Fin q.n → K, (∀ w ∈ q.premises, FreeGroup.lift x w = 1) ∧
        FreeGroup.lift x q.conclusion ≠ 1 := by
    let t := s.image (Subtype.val : B → QuasiIdentity)
    have hsub : (t : Set QuasiIdentity) ⊆ B := by
      intro b hb
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
      exact c.property
    have hb := hn t hsub
    unfold QuasiIdentityConsequence QuasiIdentity.HoldsIn at hb
    push Not at hb
    simpa only [t, Finset.coe_image] using hb
  choose K inst hK x hx hne using bad
  let P := (∀ i, K i) ⧸ eventuallyOne atTop K
  have hP : Models B P := by
    intro b hb
    apply holds_reduced
    filter_upwards [eventually_ge_atTop ({⟨b, hb⟩} : Finset B)] with s hs
    exact hK s b ⟨⟨b, hb⟩, hs (Finset.mem_singleton_self _), rfl⟩
  let a (j : Fin q.n) (s : Finset B) := x s j
  have hp (w) (hw : w ∈ q.premises) :=
    (eval_reduced (l := atTop) (a := a) (w := w)).2 (Eventually.of_forall fun s => hx s w hw)
  obtain ⟨s, hs⟩ := (eval_reduced.1 (h P hP _ hp)).exists
  exact hne s hs

end MathlibExt.GroupTheory.GroupQuasiIdentityBasis
