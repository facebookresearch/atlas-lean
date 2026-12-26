/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.ProfileWords
public import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.TranslationPairDetector

/-!
# Evaluation on the identity slice

Read one entry from each pair of profiles related by a nonzero tag,
keeping the cyclic coordinate equal to one. Take the commutator of
a kernel element with its conjugate by an element projecting to a
corner profile and cyclic identity. Its readout is the sum of the
kernel function on this slice when the label matches, and zero otherwise.

An auxiliary bracket in the reserved letters always has trivial
projection. We exhibit an assignment with identity substitution and
slice sum one by moving a point mass in the cyclic coordinate.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

open SemidirectProduct
open scoped commutatorElement

/-- The extension of the profile group times the cyclic group of order three. -/
abbrev TestGroup (n : ℕ) := Extension (Control n)

/-- Binary arrays on pairs of elements of the projection group. -/
abbrev Arrays (n : ℕ) := Array₂ (Control n)

variable {n : ℕ}

/-- Sum the function over profiles at the identity of the cyclic factor. -/
noncomputable def mass (m : Control n → K) : K :=
  letI := Fintype.ofFinite (Profile n)
  ∑ x : Profile n, m (x, 1)

/-- Read the array on pairs related by the given tag in the identity slice,
taking one orientation per pair. -/
noncomputable def readAt (j : Fin n) : Arrays n →+ K :=
  letI := Fintype.ofFinite (Profile n)
  letI := LinearOrder.lift' _ (Fintype.equivFin (Profile n)).injective
  let s := Profile.cell (tag j)
  { toFun := fun a => ∑ x : Profile n, if x < x * s then a (x, 1) (x * s, 1) else 0
    map_zero' := by simp
    map_add' := by
      intro a b
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by split <;> simp }

open Classical in
/-- For a corner translation, the readout of the commutator array
is the identity-slice sum at a matching tag and zero at any other tag,
by `pair_detect`. -/
theorem read_cross (j : Fin n) (m : Control n → K) (t : Label (Space n)) :
    readAt j (Extension.cross m (Profile.cell t, 1)) =
      if t = tag j then mass m else 0 := by
  let := Fintype.ofFinite (Profile n)
  let := LinearOrder.lift' _ (Fintype.equivFin (Profile n)).injective
  have hn : Profile.cell (tag j) ≠ 1 :=
    fun e => tag_ne_zero j (Profile.cell_injective (e.trans Profile.cell_zero.symm))
  have hp := pair_detect _ _ (Profile.cell_sq (tag j)) hn (Profile.cell_sq t)
    (Profile.cell_commute _ _) (fun x => m (x, 1))
  have he (x : Profile n) :
      (Profile.cell t, (1 : Third))⁻¹ * (x, 1) = (x * Profile.cell t, 1) := by
    change ((Profile.cell t)⁻¹ * x, (1 : Third)⁻¹ * 1) = _
    rw [inv_eq_of_mul_eq_one_left (Profile.cell_sq _), (Profile.cell_commute _ x).eq, inv_one,
      one_mul]
  have hif : Profile.cell (tag j) = Profile.cell t ↔ t = tag j :=
    Profile.cell_injective.eq_iff.trans eq_comm
  simp only [readAt, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Extension.cross, he]
  simpa only [hif, mass] using hp

/-- The auxiliary bracket in the two reserved letters. -/
def seedWord : Word := ⁅FreeGroup.of 0 ^ 8, FreeGroup.of 1⁆

/-- An eighth power projects to a central element, so the auxiliary
word always evaluates in the kernel. -/
theorem seed_kernel (ρ : Word →* TestGroup n) :
    inl (ρ seedWord).left = ρ seedWord := by
  have hr : rightHom (ρ seedWord) = (1 : Control n) := by
    rw [seedWord, map_commutatorElement, map_commutatorElement, map_pow, map_pow]
    apply commutatorElement_eq_one_iff_mul_comm.mpr
    apply Prod.ext
    · change (_ : Profile n) ^ 8 * _ = _ * (_ : Profile n) ^ 8
      rw [Profile.eighth, one_mul, mul_one]
    · exact mul_comm _ _
  apply SemidirectProduct.ext
  · rfl
  · exact hr.symm

private theorem canonical_mass :
    ∃ y b : TestGroup n, mass (⁅y ^ 8, b⁆.left.m) = 1 := by
  classical
  let z : Control n := (1, Multiplicative.ofAdd 1)
  let a : Layer (Control n) := ⟨fun h => if h = 1 then 1 else 0, 0⟩
  refine ⟨inr z, inl a, ?_⟩
  have he : ⁅(inr z : TestGroup n) ^ 8, (inl a : TestGroup n)⁆ =
      (inl (Layer.action (z ^ 8) a * a⁻¹) : TestGroup n) := by
    rw [← map_pow, commutatorElement_def, map_mul, inl_aut, map_inv, map_inv]
  rw [he, left_inl]
  let := Fintype.ofFinite (Profile n)
  have h (x : Profile n) :
      (Layer.action (z ^ 8) a * a⁻¹).m (x, 1) = if x = 1 then 1 else 0 := by
    change a.m ((z ^ 8)⁻¹ * (x, 1)) + -a.m (x, 1) = _
    have hne : (z ^ 8)⁻¹ * (x, 1) ≠ 1 := by
      intro e
      have hh := congrArg Prod.snd (inv_mul_eq_one.mp e)
      exact (by decide : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 8 ≠ 1) hh
    simp [a, hne, CharTwo.neg_eq, Prod.ext_iff]
  change (∑ x : Profile n, (Layer.action (z ^ 8) a * a⁻¹).m (x, 1)) = 1
  simp_rw [h]
  rw [Finset.sum_eq_single (1 : Profile n)]
  · exact ite_eq_left rfl
  · exact fun _ _ hne => ite_eq_right hne
  · simp

/-- In every block count, some assignment induces the identity linear
substitution and gives the auxiliary word slice sum one. -/
theorem calibration (n : ℕ) :
    ∃ ρ : Word →* TestGroup n, substMap n (rightHom.comp ρ) = LinearMap.id ∧
      mass (ρ seedWord).left.m = 1 := by
  obtain ⟨y, b, h⟩ := canonical_mass (n := n)
  let code (p : Fin n × Fin 4) := 4 * p.1.val + p.2.val
  have hi : Function.Injective code := by
    rintro ⟨i, j⟩ ⟨k, l⟩ he
    simp only [code] at he
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  let g (p : Fin n × Fin 4) : TestGroup n := inr (Profile.ofForm (coord p.1 p.2), 1)
  let f : ℕ → TestGroup n
    | 0 => y
    | 1 => b
    | q + 2 => Function.extend code g (fun _ => 1) q
  refine ⟨FreeGroup.lift f, substMap_id _ (fun i j a => ?_), ?_⟩
  · rw [MonoidHom.comp_apply, letter, FreeGroup.lift_apply_of]
    change Profile.form (rightHom (Function.extend code g (fun _ => 1) (code (i, j)))).1 a = _
    rw [hi.extend_apply]
    change Profile.form (Profile.ofForm (coord i j)) a = _
    rw [Profile.form_ofForm]
    rfl
  · rw [seedWord, map_commutatorElement, map_pow, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    rw [show f 0 = y from rfl, show f 1 = b from rfl]
    exact h

end MathlibExt.GroupTheory.LocallyFiniteVarietyLattice
