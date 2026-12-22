/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.InducedCharacter

/-! Tests for `MathlibExt.RepresentationTheory.InducedCharacter`. -/

namespace InducedCharacterTest

open Representation Representation.InducedCharacter

section Headline

variable {G W : Type} [Group G] [Fintype G] (S : Subgroup G) [DecidablePred (· ∈ S)]
  [Fintype (RightCosets S)] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
  (ρ : Representation ℚ S W)

-- The dimension of the induced representation.
example : Module.finrank ℚ (IndV S.subtype ρ) = S.index * Module.finrank ℚ W :=
  (finrank_ind_and_character ρ).2.1

-- The coset formula with the representatives `Quotient.out`.
example (g : G) :
    (ind S.subtype ρ).character g =
      ∑ q : RightCosets S, if h : Quotient.out q * g * (Quotient.out q)⁻¹ ∈ S then
        ρ.character ⟨_, h⟩ else 0 :=
  (finrank_ind_and_character ρ).2.2.1 Quotient.out (fun q ↦ Quotient.out_eq' q) g

-- The coset formula with any other system of representatives, here `s * Quotient.out` for a
-- fixed `s ∈ S`.
example (s : S) (g : G) :
    (ind S.subtype ρ).character g =
      ∑ q : RightCosets S, if h : (s * Quotient.out q) * g * (s * Quotient.out q)⁻¹ ∈ S then
        ρ.character ⟨_, h⟩ else 0 := by
  refine (finrank_ind_and_character ρ).2.2.1 (fun q ↦ s * Quotient.out q) (fun q ↦ ?_) g
  rw [← Quotient.out_eq' q]
  refine Quotient.sound' ?_
  rw [QuotientGroup.rightRel_apply, Quotient.out_eq']
  simp

-- The Frobenius formula over `ℚ`.
example [NeZero (Nat.card S : ℚ)] (g : G) :
    (ind S.subtype ρ).character g =
      ClassFunction.induced S (fun x ↦ if h : x ∈ S then ρ.character ⟨x, h⟩ else 0) g :=
  (finrank_ind_and_character ρ).2.2.2 g

-- The summand of the coset formula depends only on the coset.
example {x y : G} (hxy : (Quotient.mk'' x : RightCosets S) = Quotient.mk'' y) (g : G) :
    (if h : x * g * x⁻¹ ∈ S then ρ.character ⟨_, h⟩ else 0) =
      if h : y * g * y⁻¹ ∈ S then ρ.character ⟨_, h⟩ else 0 :=
  term_eq_of_mk_eq ρ hxy g

end Headline

section NoCosetFintype

variable {G W : Type} [Group G] [Fintype G] (S : Subgroup G) [DecidablePred (· ∈ S)]
  [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W] (ρ : Representation ℚ S W)

-- The headline applies from `[Fintype G]` and `[DecidablePred (· ∈ S)]` alone: the instance
-- `Fintype (RightCosets S)` is inferred.
example (g : G) :
    (ind S.subtype ρ).character g =
      ∑ q : RightCosets S, if h : Quotient.out q * g * (Quotient.out q)⁻¹ ∈ S then
        ρ.character ⟨_, h⟩ else 0 :=
  (finrank_ind_and_character ρ).2.2.1 Quotient.out (fun q ↦ Quotient.out_eq' q) g

end NoCosetFintype

section Boundary

variable {G W : Type} [Group G] [Fintype G] [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]

-- `S = ⊥`: the induced representation has dimension `|G| dim W`.
example (ρ : Representation ℚ (⊥ : Subgroup G) W) :
    Module.finrank ℚ (IndV (⊥ : Subgroup G).subtype ρ) = Nat.card G * Module.finrank ℚ W := by
  classical
  rw [(finrank_ind_and_character ρ).2.1, Subgroup.index_bot]

-- `S = ⊤`: inducing from `G` to itself keeps the dimension.
example (ρ : Representation ℚ (⊤ : Subgroup G) W) :
    Module.finrank ℚ (IndV (⊤ : Subgroup G).subtype ρ) = Module.finrank ℚ W := by
  classical
  rw [(finrank_ind_and_character ρ).2.1, Subgroup.index_top, one_mul]

end Boundary

section Coinduced

variable {G W : Type} [Group G] (S : Subgroup G) [AddCommGroup W] [Module ℚ W]
  (ρ : Representation ℚ S W)

-- `coindEquiv` evaluates at the chosen representatives.
example (f : coindV S.subtype ρ) (q : RightCosets S) :
    coindEquiv ρ f q = f.1 (cosetRep q) :=
  rfl

-- The inverse of `coindEquiv` takes the value `F q` at the representative of `q`.
example (F : RightCosets S → W) (q : RightCosets S) :
    ((coindEquiv ρ).symm F).1 (cosetRep q) = F q :=
  congrFun ((coindEquiv ρ).apply_symm_apply F) q

-- `cosetMul` multiplies a representative on the right.
example (x g : G) : cosetMul (Quotient.mk'' x : RightCosets S) g = Quotient.mk'' (x * g) :=
  rfl

-- `cosetMul` by `1` fixes every coset.
example (q : RightCosets S) : cosetMul q 1 = q := by
  rw [← mk_cosetRep q, cosetMul_mk, mul_one]

-- The block at `q` of `coindBlocks` is `ρ (rep(q) g rep(q g)⁻¹)` applied at `q g`.
example [Fintype (RightCosets S)] [DecidableEq (RightCosets S)] (g : G)
    (F : RightCosets S → W) (q : RightCosets S) :
    coindBlocks ρ g F q = ρ ⟨_, cosetRep_mul_inv_mem q g⟩ (F (cosetMul q g)) := by
  simp only [coindBlocks, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.coe_proj,
    Function.eval, Finset.sum_apply]
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

-- `indEquivCoind` sends `x ⊗ a` to a function with value `a` at `x`.
example [S.FiniteIndex] (x : G) (a : W) :
    ((indEquivCoind ρ) (IndV.mk S.subtype ρ x a)).1 x = a := by
  classical
  change (Rep.indToCoind (Rep.of ρ) (IndV.mk S.subtype ρ x a)).1 x = a
  simp only [IndV.mk, Rep.indToCoind]
  simp
  exact Rep.indToCoindAux_self (A := Rep.of ρ) x a

-- `cosetFiberEquiv q` divides on the right by the representative of `q`.
example (q : RightCosets S) (x : {x : G // (Quotient.mk'' x : RightCosets S) = q}) :
    (cosetFiberEquiv q x : G) = x.1 * (cosetRep q)⁻¹ :=
  rfl

end Coinduced

end InducedCharacterTest
