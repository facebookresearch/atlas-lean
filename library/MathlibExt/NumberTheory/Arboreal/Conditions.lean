/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Order.Ideal

/-!
# Finite conditions on subfields

In a characteristic-zero ambient field, a condition specifies a finitely generated subfield
and finitely many excluded elements. There is a subfield meeting every requirement in any
given countable family of dense requirements.
-/

@[expose] public section

open Polynomial IntermediateField

namespace MathlibExt.NumberTheory.Arboreal

/-- A finitely generated subfield and a finite set of elements which must stay outside it. -/
structure Condition (Ω : Type*) [Field Ω] [CharZero Ω] where
  /-- Elements already admitted to the eventual field. -/
  field : IntermediateField ℚ Ω
  /-- The subfield is finitely generated as a field over `ℚ`. -/
  fg : field.FG
  /-- Elements which all stronger conditions must keep outside the field. -/
  excluded : Finset Ω
  /-- None of the exclusions is already in the field. -/
  avoids : ∀ x ∈ excluded, x ∉ field

instance conditionPreorder {Ω : Type*} [Field Ω] [CharZero Ω] : Preorder (Condition Ω) where
  le c d := c.field ≤ d.field ∧ c.excluded ⊆ d.excluded
  le_refl _ := ⟨le_rfl, fun _ h ↦ h⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩

/-- The subfield contains the positive data of a condition and avoids its exclusions. -/
def Compatible {Ω : Type*} [Field Ω] [CharZero Ω] (c : Condition Ω)
    (F : IntermediateField ℚ Ω) : Prop :=
  c.field ≤ F ∧ ∀ x ∈ c.excluded, x ∉ F

/-- Every condition can be strengthened to ensure the property for every compatible field. -/
def Dense {Ω : Type*} [Field Ω] [CharZero Ω] (P : IntermediateField ℚ Ω → Prop) : Prop :=
  ∀ c : Condition Ω, ∃ d ≥ c, ∀ F, Compatible d F → P F

/-- Simultaneously meet a countable family of dense requirements on subfields. -/
theorem meet_requirements {Ω I : Type*} [Field Ω] [CharZero Ω] [Countable I]
    (P : I → IntermediateField ℚ Ω → Prop) (h : ∀ i, Dense (P i)) :
    ∃ F : IntermediateField ℚ Ω, ∀ i, P i F := by
  classical
  let en : Encodable I := Encodable.ofCountable I
  let D (i : I) : Order.Cofinal (Condition Ω) := {
    carrier := {c | ∀ F, Compatible c F → P i F}
    isCofinal := fun c ↦ by obtain ⟨d, hcd, hd⟩ := h i c; exact ⟨d, hd, hcd⟩ }
  let c₀ : Condition Ω := ⟨⊥, fg_bot, ∅, by simp⟩
  let c := Order.sequenceOfCofinals c₀ D
  have hm : Monotone c := Order.sequenceOfCofinals.monotone c₀ D
  let F := ⨆ n, (c n).field
  refine ⟨F, fun i ↦ ?_⟩
  have hc (n : ℕ) : Compatible (c n) F := by
    refine ⟨le_iSup (fun k ↦ (c k).field) n, fun x hx hF ↦ ?_⟩
    have dir : Directed (· ≤ ·) (fun k ↦ (c k).field) :=
      Monotone.directed_le (fun _ _ hk ↦ (hm hk).1)
    obtain ⟨m, hxm⟩ : ∃ m, x ∈ (c m).field := by
      change x ∈ ((⨆ k, (c k).field : IntermediateField ℚ Ω) : Set Ω) at hF
      rwa [coe_iSup_of_directed dir, Set.mem_iUnion] at hF
    exact (c (max n m)).avoids x ((hm (le_max_left n m)).2 hx) ((hm (le_max_right n m)).1 hxm)
  exact (Order.sequenceOfCofinals.encode_mem c₀ D i : _ ∈ (D i).carrier) F (hc _)

/-- To force a requirement about the coefficients in `A`, either exclude a missing coefficient
or refine a condition that already contains all of `A`. -/
theorem dense_over {Ω : Type*} [Field Ω] [CharZero Ω] (A : IntermediateField ℚ Ω)
    (P : ∀ F : IntermediateField ℚ Ω, A ≤ F → Prop)
    (extend : ∀ c : Condition Ω, A ≤ c.field → ∃ d ≥ c, ∀ F, Compatible d F → ∀
      (hAF : A ≤ F), P F hAF) : Dense (fun F ↦ ∀ hAF : A ≤ F, P F hAF) := by
  classical
  intro c
  by_cases hc : A ≤ c.field
  · exact extend c hc
  · obtain ⟨x, hx, hxc⟩ : ∃ x ∈ A, x ∉ c.field := Set.not_subset.mp hc
    let d : Condition Ω := ⟨c.field, c.fg, insert x c.excluded, by
      intro y hy; rcases Finset.mem_insert.mp hy with rfl | h
      · exact hxc
      · exact c.avoids _ h⟩
    refine ⟨d, ⟨le_rfl, Finset.subset_insert ..⟩, fun F hF hAF ↦ ?_⟩
    exact False.elim (hF.2 x (Finset.mem_insert_self ..) (hAF hx))

/-- Evaluation of a bivariate polynomial at the ambient parameter. -/
noncomputable def specialize {Ω : Type*} [Field Ω] [CharZero Ω] {A : IntermediateField ℚ Ω}
    (t : Ω) (p : A[X][X]) : Ω[X] := p.map (aeval t).toRingHom

/-- Extending the coefficient subfield before specializing does not change the polynomial. -/
theorem specialize_inclusion {Ω : Type*} [Field Ω] [CharZero Ω] {A B : IntermediateField ℚ Ω}
    (h : A ≤ B) (t : Ω) (p : A[X][X]) :
    specialize t (p.map (mapRingHom (inclusion h).toRingHom)) = specialize t p := by
  unfold specialize
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun q ↦ (aeval_eq_aeval_map (φ := (inclusion h).toRingHom) rfl q t).symm

/-- A simultaneous Hilbert specialization for a finite family coming from a subfield. -/
def HilReq {Ω : Type*} [Field Ω] [CharZero Ω] (A : IntermediateField ℚ Ω)
    (s : Finset A[X][X]) (z : Finset Ω) (F : IntermediateField ℚ Ω) : Prop :=
  ∀ h : A ≤ F,
    (∀ p ∈ s, Irreducible (p.map (mapRingHom (inclusion h).toRingHom)) ∧ 2 ≤ p.natDegree) →
    ∃ t ∈ F, t ∉ z ∧ ∀ p ∈ s, ∀ x ∈ F, (specialize t p).eval x ≠ 0

end MathlibExt.NumberTheory.Arboreal
