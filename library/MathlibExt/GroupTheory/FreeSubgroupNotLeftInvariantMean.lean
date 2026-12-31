/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import MathlibExt.GroupTheory.LeftInvariantMean
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Left-invariant means and free subgroups of rank two

We prove that a group containing a subgroup isomorphic to the free group on two generators admits
no left-invariant mean on its bounded real functions.
-/

public section

open BoundedContinuousFunction WithTopology

namespace MetaMathlibExt

private noncomputable def indBCF {G : Type*} (S : Set G) : WithDiscreteTopology G →ᵇ ℝ :=
  letI := Classical.decPred (· ∈ S)
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => if ofTopology x ∈ S then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ 1
    (fun x y => by
      by_cases hx : ofTopology x ∈ S <;> by_cases hy : ofTopology y ∈ S <;> simp [hx, hy])

private lemma indBCF_apply {G : Type*} (S : Set G) (x : WithDiscreteTopology G)
    [Decidable (ofTopology x ∈ S)] :
    indBCF S x = if ofTopology x ∈ S then (1 : ℝ) else 0 := by
  unfold indBCF
  dsimp only [BoundedContinuousFunction.mkOfBound]
  by_cases h : ofTopology x ∈ S <;> simp [h]

private noncomputable def pullSubgroup {G : Type*} [Group G] (H : Subgroup G)
    (m : LeftInvariantMean G) : LeftInvariantMean H := by
  let s : Setoid G :=
    { r := fun x y => ∃ h : H, (h : G) * x = y
      iseqv :=
        { refl := fun x => ⟨1, one_mul x⟩
          symm := fun ⟨h, hh⟩ => ⟨h⁻¹, by rw [← hh]; simp⟩
          trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ =>
            ⟨h₂ * h₁, by rw [← hh₂, ← hh₁, Subgroup.coe_mul, mul_assoc]⟩ } }
  let rep (x : G) : G := Quotient.out (Quotient.mk s x)
  have hrel (x : G) : s.r (rep x) x := Quotient.mk_out (s := s) x
  let coord (x : G) : H := Classical.choose (hrel x)
  have hcoord (x : G) : (coord x : G) * rep x = x := Classical.choose_spec (hrel x)
  have hrep_mul (h₀ : H) (x : G) : rep ((h₀ : G) * x) = rep x := by
    have heq : Quotient.mk s ((h₀ : G) * x) = Quotient.mk s x :=
      Quotient.sound ⟨h₀⁻¹, by simp⟩
    exact congrArg Quotient.out heq
  have hcoord_mul (h₀ : H) (x : G) : coord ((h₀ : G) * x) = h₀ * coord x := by
    apply Subtype.ext
    have h1 := hcoord ((h₀ : G) * x)
    rw [hrep_mul] at h1
    have h2 : ((h₀ * coord x : H) : G) * rep x = (h₀ : G) * x := by
      change (h₀ : G) * (coord x : G) * rep x = (h₀ : G) * x
      rw [mul_assoc, hcoord x]
    exact mul_right_cancel (h1.trans h2.symm)
  let liftF (f : WithDiscreteTopology H →ᵇ ℝ) : WithDiscreteTopology G →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => f (toTopology _ (coord (ofTopology x))), continuous_of_discreteTopology⟩
      (2 * ‖f‖) (fun x y => by
        calc dist (f (toTopology _ (coord (ofTopology x))))
              (f (toTopology _ (coord (ofTopology y))))
            ≤ ‖f (toTopology _ (coord (ofTopology x)))‖ +
              ‖f (toTopology _ (coord (ofTopology y)))‖ := dist_le_norm_add_norm _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          _ = 2 * ‖f‖ := by ring)
  let liftLM :
      (WithDiscreteTopology H →ᵇ ℝ) →ₗ[ℝ] (WithDiscreteTopology G →ᵇ ℝ) :=
    { toFun := liftF
      map_add' := fun f g => by ext x; simp [liftF]
      map_smul' := fun r f => by ext x; simp [liftF] }
  let liftPM :
      (WithDiscreteTopology H →ᵇ ℝ) →ₚ[ℝ] (WithDiscreteTopology G →ᵇ ℝ) :=
    PositiveLinearMap.mk₀ liftLM (fun f hf x => hf (toTopology _ (coord (ofTopology x))))
  refine ⟨m.toPositiveLinearMap.comp liftPM, ?_, ?_⟩
  · have h1 : liftF 1 = 1 := by ext x; simp [liftF]
    change m.toPositiveLinearMap (liftF 1) = 1
    rw [h1]
    exact m.map_one
  · intro h₀ f
    have hcomp : liftF (f.compContinuous
        ⟨fun x => toTopology _ (h₀⁻¹ * ofTopology x), continuous_of_discreteTopology⟩) =
        (liftF f).compContinuous
          ⟨fun x => toTopology _ ((h₀ : G)⁻¹ * ofTopology x),
            continuous_of_discreteTopology⟩ := by
      ext x
      change f (toTopology _ (h₀⁻¹ * coord (ofTopology x))) =
        f (toTopology _ (coord ((h₀⁻¹ : H) * ofTopology x)))
      rw [hcoord_mul h₀⁻¹ (ofTopology x)]
    change m.toPositiveLinearMap (liftF _) = m.toPositiveLinearMap (liftF f)
    rw [hcomp]
    exact m.invariant (h₀ : G) (liftF f)

private noncomputable def pullMulEquiv {G H : Type*} [Group G] [Group H] (e : H ≃* G)
    (m : LeftInvariantMean G) : LeftInvariantMean H := by
  let emb : C(WithDiscreteTopology G, WithDiscreteTopology H) :=
    ⟨fun x => toTopology _ (e.symm (ofTopology x)), continuous_of_discreteTopology⟩
  let liftCLM := BoundedContinuousFunction.compContinuousCLM ℝ ℝ emb
  let liftPM :
      (WithDiscreteTopology H →ᵇ ℝ) →ₚ[ℝ] (WithDiscreteTopology G →ᵇ ℝ) :=
    PositiveLinearMap.mk₀ liftCLM.toLinearMap (fun f hf x => hf (emb x))
  refine ⟨m.toPositiveLinearMap.comp liftPM, ?_, ?_⟩
  · change m.toPositiveLinearMap (liftCLM 1) = 1
    have h1 : liftCLM 1 = 1 := by ext x; simp [liftCLM]
    rw [h1]
    exact m.map_one
  · intro h f
    have hcomp : liftCLM (f.compContinuous
        ⟨fun x => toTopology _ (h⁻¹ * ofTopology x), continuous_of_discreteTopology⟩) =
        (liftCLM f).compContinuous
          ⟨fun x => toTopology _ ((e h)⁻¹ * ofTopology x),
            continuous_of_discreteTopology⟩ := by
      ext x
      simp [liftCLM, emb, map_mul, map_inv]
    change m.toPositiveLinearMap (liftCLM _) = m.toPositiveLinearMap (liftCLM f)
    rw [hcomp]
    exact m.invariant (e h) (liftCLM f)

private lemma toWord_of_mul_head_iff (i : Fin 2) (w : FreeGroup (Fin 2)) :
    (FreeGroup.of i * w).toWord.head? = some (i, true) ↔
      w.toWord.head? ≠ some (i, false) := by
  rw [FreeGroup.of, FreeGroup.toWord_mk_mul_eq, Bool.not_true]
  by_cases h : w.toWord.head? = some (i, false)
  · simp only [h, ite_true, ne_eq, not_true_eq_false, iff_false]
    cases hw : w.toWord with
    | nil => simp [hw] at h
    | cons p rest =>
      rw [hw] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      have hred := FreeGroup.isReduced_toWord (x := w)
      rw [hw, h] at hred
      cases rest with
      | nil => simp
      | cons q qs =>
        simp only [List.tail_cons, List.head?_cons, ne_eq, Option.some.injEq]
        intro hq
        have hstep := (List.isChain_cons_cons.mp hred).1
        rw [hq] at hstep
        simp at hstep
  · simp [h]

private theorem not_nonempty_leftInvariantMean_freeGroup_fin2 :
    ¬ Nonempty (LeftInvariantMean (FreeGroup (Fin 2))) := by
  classical
  rintro ⟨m⟩
  let starts (p : Fin 2 × Bool) : Set (FreeGroup (Fin 2)) := {w | w.toWord.head? = some p}
  have hsum (i : Fin 2) :
      m.toPositiveLinearMap (indBCF (starts (i, true))) +
        m.toPositiveLinearMap (indBCF (starts (i, false))) = 1 := by
    have hcomp :
        (indBCF (starts (i, true))).compContinuous
          ⟨fun x => toTopology _ ((FreeGroup.of i)⁻¹⁻¹ * ofTopology x),
            continuous_of_discreteTopology⟩ =
        1 - indBCF (starts (i, false)) := by
      ext x
      have hiff := toWord_of_mul_head_iff i (ofTopology x)
      have hl :
          ((indBCF (starts (i, true))).compContinuous
            ⟨fun y => toTopology _ ((FreeGroup.of i)⁻¹⁻¹ * ofTopology y),
              continuous_of_discreteTopology⟩) x =
            if (FreeGroup.of i * ofTopology x).toWord.head? = some (i, true)
            then (1 : ℝ) else 0 := by
        simp [indBCF_apply, starts]
      have hr : (1 - indBCF (starts (i, false))) x =
          1 - if (ofTopology x).toWord.head? = some (i, false) then (1 : ℝ) else 0 := by
        change (1 : ℝ) - indBCF (starts (i, false)) x = _
        simp [indBCF_apply, starts]
      rw [hl, hr]
      by_cases h : (ofTopology x).toWord.head? = some (i, false)
      · have h' : (FreeGroup.of i * ofTopology x).toWord.head? ≠ some (i, true) :=
          fun hc => hiff.mp hc h
        simp [h, h']
      · simp [h, hiff.mpr h]
    have hinv := m.invariant (FreeGroup.of i)⁻¹ (indBCF (starts (i, true)))
    rw [hcomp, map_sub, m.map_one] at hinv
    linarith
  have hle :
      indBCF (starts (0, true)) + indBCF (starts (0, false)) +
        indBCF (starts (1, true)) + indBCF (starts (1, false)) ≤ 1 := by
    intro x
    change indBCF (starts (0, true)) x + indBCF (starts (0, false)) x +
      indBCF (starts (1, true)) x + indBCF (starts (1, false)) x ≤ 1
    simp only [indBCF_apply, Set.mem_ofPred_eq, starts]
    split_ifs <;> simp_all
  have hmono :
      m.toPositiveLinearMap (indBCF (starts (0, true)) + indBCF (starts (0, false)) +
        indBCF (starts (1, true)) + indBCF (starts (1, false))) ≤
      m.toPositiveLinearMap 1 :=
    m.toPositiveLinearMap.monotone hle
  rw [map_add, map_add, map_add, m.map_one] at hmono
  linarith [hsum 0, hsum 1]

/-- If a group $G$ has a subgroup isomorphic to the free group on two generators, then there is
no positive real linear functional on the bounded real functions on $G$ that sends the constant
function $1$ to $1$ and is invariant under all left translations.

Source: [Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester
2019, version of July 30, 2019 (Outlook 2.1.17)][loeh2019groupcohomology] (not read; unverified).
The proof via right-coset restriction to the free subgroup and the standard four-piece partition
of $F_2$ by reduced-word first letter is derived here. -/
theorem not_nonempty_leftInvariantMean_of_free_subgroup_rank_two {G : Type*} [Group G] :
    (∃ H : Subgroup G, Nonempty (H ≃* FreeGroup (Fin 2))) →
      ¬ Nonempty (LeftInvariantMean G) := by
  rintro ⟨H, ⟨e⟩⟩ ⟨m⟩
  exact not_nonempty_leftInvariantMean_freeGroup_fin2 ⟨pullMulEquiv e.symm (pullSubgroup H m)⟩

end MetaMathlibExt
