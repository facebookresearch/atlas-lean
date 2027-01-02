/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.ControlProfile
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Common letters for the quartic labels

Reserve letters zero and one. The other letters supply the binary linear
map determined by any assignment to a profile group times a cyclic group
of order three. Each reachable label has one word that evaluates to its
corner after this substitution, with trivial cyclic component.
Twelfth powers retain the fourth-power label and kill the cyclic component.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

open scoped commutatorElement

/-- The cyclic factor of order three. -/
abbrev Third := Multiplicative (ZMod 3)

/-- The group supplying substitutions and a cyclic coordinate. -/
abbrev Control (n : ℕ) := Profile n × Third

/-- Words in countably many letters. -/
abbrev Word := FreeGroup ℕ

variable {m n : ℕ}

/-- The letter for block `i`, coordinate `j`, after the two reserved letters. -/
def letter (i : Fin n) (j : Fin 4) : Word := FreeGroup.of (4 * i.val + j.val + 2)

/-- Every assignment gives a linear substitution by reading the first
entries at the coordinate letters. -/
noncomputable def substMap (n : ℕ) (ρ : Word →* Control m) : Space m →ₗ[K] Space n :=
  LinearMap.pi fun i => LinearMap.pi fun j => Profile.form (ρ (letter i j)).1

/-- Assigning the coordinate functionals at the coordinate letters gives
the identity substitution regardless of the two reserved letters. -/
theorem substMap_id (ρ : Word →* Control n)
    (h : ∀ (i : Fin n) (j : Fin 4) (a : Space n), Profile.form (ρ (letter i j)).1 a = a i j) :
    substMap n ρ = LinearMap.id := by
  apply LinearMap.ext
  intro a
  funext i j
  exact h i j a

private def Represented (v : Space n →ₗ[K] K) : Prop :=
  ∃ w : Word, ∀ (m : ℕ) (ρ : Word →* Control m) (a : Space m),
    Profile.form (ρ w).1 a = v (substMap n ρ a)

private theorem represented_zero : Represented (0 : Space n →ₗ[K] K) := by
  refine ⟨1, fun m ρ a => ?_⟩
  rw [map_one]
  exact (Profile.first (1 : Profile m) (fun _ => a) 0).symm

private theorem represented_add (v u : Space n →ₗ[K] K) (hv : Represented v)
    (hu : Represented u) : Represented (v + u) := by
  obtain ⟨x, hx⟩ := hv
  obtain ⟨y, hy⟩ := hu
  exact ⟨x * y, fun m ρ a => by
    rw [map_mul, Prod.fst_mul, Profile.form_mul, LinearMap.add_apply, hx, hy, LinearMap.add_apply]⟩

/-- The projection onto a single binary coordinate. -/
def coord (i : Fin n) (j : Fin 4) : Space n →ₗ[K] K :=
  (LinearMap.proj (R := K) (φ := fun _ => K) j).comp
    (LinearMap.proj (φ := fun _ => Block) i)

private theorem represented (v : Space n →ₗ[K] K) : Represented v := by
  let b (i : Fin n) (j : Fin 4) : Space n := Pi.single i (Pi.single j 1)
  have expansion (a : Space n) : (∑ i, ∑ j, a i j • b i j) = a := by
    funext k l
    simp [Finset.sum_apply, b, Pi.single_apply, ite_apply, mul_ite]
  have he : v = ∑ i, ∑ j, v (b i j) • coord i j := by
    apply LinearMap.ext
    intro a
    conv => lhs; rw [← expansion a]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      coord, LinearMap.comp_apply, LinearMap.proj_apply, mul_comm]
  rw [he]
  apply Finset.sum_induction _ _ represented_add represented_zero
  intro i _
  apply Finset.sum_induction _ _ represented_add represented_zero
  intro j _
  have hn : ∀ x : K, x = 0 ∨ x = 1 := by decide
  rcases hn (v (b i j)) with h | h
  · rw [h, zero_smul]; exact represented_zero
  · rw [h, one_smul]; exact ⟨letter i j, fun _ _ _ => rfl⟩

private theorem tuple (f : Space n →ₗ[K] Block) :
    ∃ x : Fin 4 → Word, ∀ (m : ℕ) (ρ : Word →* Control m) (i : Fin 4) (a : Space m),
      Profile.form (ρ (x i)).1 a = f (substMap n ρ a) i := by
  choose x hx using fun i : Fin 4 =>
    show Represented ((LinearMap.proj i).comp f) from represented _
  exact ⟨x, fun m ρ i a => hx i m ρ a⟩

private theorem cube (x : Third) : x ^ 3 = 1 := by
  change (3 : ℕ) • x.toAdd = (0 : ZMod 3)
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

private theorem factors (x y : Control m) :
    ⁅x, y⁆ = (⁅x.1, y.1⁆, (1 : Third)) := by
  refine Prod.ext rfl ?_
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm x.2 y.2)

/-- For a reachable label there is a single word realizing its pullback
in the corner of the profile factor with cyclic component one under
every assignment, in every block count. -/
theorem profile_word {t : Label (Space n)} (ht : Reach t) :
    ∃ w : Word, ∀ (m : ℕ) (ρ : Word →* Control m),
      ρ w = (Profile.cell (pull t (substMap n ρ)), 1) := by
  induction ht with
  | zero => exact ⟨1, fun _ ρ => (map_one ρ).trans rfl⟩
  | @add t u _ _ ih ik =>
      obtain ⟨x, hx⟩ := ih
      obtain ⟨y, hy⟩ := ik
      refine ⟨x * y, fun m ρ => ?_⟩
      rw [map_mul, hx, hy]
      exact Prod.ext (Profile.cell_add _ _).symm (one_mul _)
  | power v =>
      obtain ⟨x, hx⟩ := represented v
      refine ⟨x ^ 12, fun m ρ => ?_⟩
      rw [map_pow]
      apply Prod.ext
      · change (ρ x).1 ^ 12 = _
        rw [Profile.twelfth, show Profile.form (ρ x).1 =
            v.comp (substMap n ρ) from LinearMap.ext (hx m ρ)]
        rfl
      · change (ρ x).2 ^ 12 = 1
        rw [pow_mul (ρ x).2 3 4, cube, one_pow]
  | nest f =>
      obtain ⟨x, hx⟩ := tuple f
      refine ⟨⁅x 0, ⁅x 1, ⁅x 2, x 3⁆⁆⁆, fun m ρ => ?_⟩
      simp only [map_commutatorElement, factors]
      exact congrArg (fun z => (z, (1 : Third))) (Profile.nest (fun i => (ρ (x i)).1)
        (f.comp (substMap n ρ)) (hx m ρ))
  | pair f =>
      obtain ⟨x, hx⟩ := tuple f
      refine ⟨⁅⁅x 0, x 1⁆, ⁅x 2, x 3⁆⁆, fun m ρ => ?_⟩
      simp only [map_commutatorElement, factors]
      exact congrArg (fun z => (z, (1 : Third))) (Profile.pair (fun i => (ρ (x i)).1)
        (f.comp (substMap n ρ)) (hx m ρ))

end MathlibExt.GroupTheory.LocallyFiniteVarietyLattice
