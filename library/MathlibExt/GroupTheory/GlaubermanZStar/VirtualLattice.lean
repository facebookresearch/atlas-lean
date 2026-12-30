/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.ExceptionalKernel
public import MathlibExt.RepresentationTheory.InducedCharacter

/-!
# Virtual characters and their squared norms

Use the integral lattice in the ordinary irreducible character basis. Orthogonality
computes the coefficients, including the coefficient of the trivial character. This
turns the norm of an induced virtual character into a bound on its number of constituents.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open BurnsidePaqb Representation

variable {G : Type} [Group G] [Fintype G]

/-- **The virtual character lattice.** A function $F:G\to\mathbb C$ on a finite group is a
virtual character if it is an integral linear combination of the ordinary irreducible
characters, evaluated pointwise on $G$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§5, (5.17))][dade1971blocknotes]. -/
@[expose] public def InCharacterLattice (F : G → ℂ) : Prop :=
  ∃ a : Irr G → ℤ, ∀ g, F g = ∑ i, (a i : ℂ) * Irr.charFun G i g

/-- **An ordinary character belongs to the virtual lattice.** For a finite group $G$, the
character of every finite-dimensional complex representation belongs to the integral
span of the irreducible characters. Its coefficients are intertwining-space dimensions.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§5, proof of Proposition 5.8 and (5.17))][dade1971blocknotes]. -/
public theorem character_in_lattice {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) : InCharacterLattice ρ.character := by
  classical
  let σ (i : Irr G) : Representation ℂ G (Irr.repBundle G i).val := (Irr.repBundle G i).val.ρ
  let m (i : Irr G) : ℕ := Module.finrank ℂ (IntertwiningMap (σ i) ρ)
  have hinv : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (NeZero.ne _)
  have h (i : Irr G) : (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * Irr.charFun G i g⁻¹ =
      (m i : ℂ) := by
    simp only [Irr.charFun_eq_repBundle_char]
    exact card_inv_mul_sum_char_mul_char_eq_finrank (σ i) ρ
  refine ⟨fun i ↦ (m i : ℤ), fun g ↦ ?_⟩
  have he := congrFun (classfun_expand G (f := ρ.character) (fun x y ↦ ρ.char_conj x y)) g
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h, Int.cast_natCast] using he

/-- **Integer combinations of virtual characters.** For a finite family of virtual characters
$F_j$ of $G$ and integers $b_j$, the function $\sum_j b_j F_j$ is a virtual character of $G$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§5, (5.17))][dade1971blocknotes]. -/
public theorem lattice_combination {ι : Type*} [Fintype ι] (b : ι → ℤ) (F : ι → G → ℂ)
    (hf : ∀ j, InCharacterLattice (F j)) : InCharacterLattice (fun x ↦ ∑ j, (b j : ℂ) * F j x) := by
  classical
  choose a ha using hf
  refine ⟨fun i ↦ ∑ j, b j * a j i, fun x ↦ ?_⟩
  simp only [ha, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- **Coefficient of a virtual character.** For $F=\sum_i a_i\chi_i$ with integer
coefficients, the mean of $F(g)\chi_j(g^{-1})$ is $a_j$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, (4.20); §5, (5.17))][dade1971blocknotes]. -/
public theorem coeff_eval (F : G → ℂ) (a : Irr G → ℤ)
    (ha : ∀ g, F g = ∑ i, (a i : ℂ) * Irr.charFun G i g) (j : Irr G) :
    (Nat.card G : ℂ)⁻¹ * ∑ g, F g * Irr.charFun G j g⁻¹ = a j := by
  classical
  simp_rw [ha, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hterm (i : Irr G) : (Nat.card G : ℂ)⁻¹ *
      (∑ g : G, (a i : ℂ) * (Irr.charFun G i g * Irr.charFun G j g⁻¹)) =
      (a i : ℂ) * (if i = j then 1 else 0) := by
    rw [← Finset.mul_sum, mul_left_comm, charInner_orth]
  simp only [hterm, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Norm and trivial coefficient of a virtual character.** For a finite group $G$ and an
integral expansion $F=\sum_i a_i\chi_i$, the mean of $F$ is its trivial coefficient and the
mean of $F(g)F(g^{-1})$ is $\sum_i a_i^2$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§4, (4.20); §6, deduction of (6.11))][dade1971blocknotes]. -/
public theorem virtual_moments (F : G → ℂ) (a : Irr G → ℤ)
    (ha : ∀ g, F g = ∑ i, (a i : ℂ) * Irr.charFun G i g) :
    (Nat.card G : ℂ)⁻¹ * ∑ g, F g = a (Irr.triv G) ∧
      (Nat.card G : ℂ)⁻¹ * ∑ g, F g * F g⁻¹ = ∑ i, (a i : ℂ) ^ 2 := by
  constructor
  · simpa only [Irr.charFun_triv, mul_one] using coeff_eval F a ha (Irr.triv G)
  · have he (g : G) : F g * F g⁻¹ = ∑ i, (a i : ℂ) * (F g * Irr.charFun G i g⁻¹) := by
      conv_lhs => rw [ha g⁻¹, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm ..
    simp_rw [he]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, mul_left_comm, coeff_eval F a ha, sq]

end MathlibExt.GroupTheory.GlaubermanZStar
