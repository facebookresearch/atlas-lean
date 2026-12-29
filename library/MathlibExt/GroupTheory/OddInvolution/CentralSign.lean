/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OddInvolution.IntegerLamps
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# A nonzero central coordinate at each finite stage

Suppose a homomorphism from the free group on three generators to a finite group `P` of odd
order kills `threeSquares` and the first `n` prescribed powers. For each `i < n`, assume the
image of word `i` has order at least `2 ^ (i + 3)` or its prescribed power is forced by
`threeSquares` and the earlier powers in every finite group of odd order. Then
`exists_constraints` gives integer equations indexed by `J` with `2 * |J| < 3 * |P|`.
Thus the number of equations is strictly less than half the dimension of the space of
triples of functions from `P` to `ZMod 2`.

Lift a basis of the image of the constraint map to the domain. Since reduction modulo two
is surjective, the reduced lifts and the reduction of the integer kernel span the space.
The latter subspace has more than half the dimension, so a bilinear form with zero
left kernel cannot vanish on all pairs from it. The central coordinate of the three
squares gives such a form, with shifted dot products along its diagonal.
-/

namespace MathlibExt.GroupTheory.OddInvolution

open Matrix Module

private abbrev B := ZMod 2

section Reduction

variable {V M J : Type} [AddCommGroup V] [Module B V] [AddCommGroup M] [Fintype J]

private def reducedKernel (q : M →+ V) (d : M →ₗ[ℤ] (J → ℤ)) : Submodule B V :=
  AddSubgroup.toZModSubmodule 2 ((LinearMap.ker d).toAddSubgroup.map q)

private lemma supplement (q : M →+ V) (hq : Function.Surjective q) (d : M →ₗ[ℤ] (J → ℤ)) :
    ∃ W : Submodule B V, reducedKernel q d ⊔ W = ⊤ ∧ finrank B W ≤ Fintype.card J := by
  classical
  obtain ⟨k, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ J) (LinearMap.range d)
  have hk : k ≤ Fintype.card J := by
    have hv := (LinearMap.range d).finrank_le
    rw [finrank_eq_card_basis b, Fintype.card_fin, finrank_pi] at hv
    exact hv
  have hv (i : Fin k) : ∃ m, d m = (b i).val := (b i).property
  choose v h using hv
  let w (i) := q (v i)
  let W := Submodule.span B (Set.range w)
  have hw : finrank B W ≤ k := by
    refine (finrank_span_le_card (R := B) (Set.range w)).trans ?_
    simpa using (Finset.card_image_le (s := Finset.univ) (f := w))
  refine ⟨W, top_unique ?_, hw.trans hk⟩
  intro a _
  obtain ⟨x, rfl⟩ := hq a
  let z : LinearMap.range d := ⟨d x, ⟨x, rfl⟩⟩
  let c := b.repr z
  let u := ∑ i, c i • v i
  have hu : d u = d x := by
    have hz := congrArg Subtype.val (b.sum_repr z)
    change d (∑ i, c i • v i) = z.val
    rw [map_sum]
    simpa only [map_smul, h, Submodule.coe_sum, Submodule.coe_smul, c] using hz
  have hut : q u ∈ W := by
    unfold u
    rw [map_sum]
    refine W.sum_mem fun i _ => ?_
    rw [map_zsmul]
    exact W.toAddSubgroup.zsmul_mem (Submodule.subset_span ⟨i, rfl⟩) _
  have hker : d (x - u) = 0 := by rw [map_sub, hu, sub_self]
  exact Submodule.mem_sup.mpr
    ⟨q (x - u), ⟨x - u, hker, rfl⟩, q u, hut, by rw [map_sub, sub_add_cancel]⟩

private lemma nonzero_pair [FiniteDimensional B V] (q : M →+ V) (hq : Function.Surjective q)
    (d : M →ₗ[ℤ] (J → ℤ)) (hsize : 2 * Fintype.card J < finrank B V)
    (b : LinearMap.BilinForm B V) (hb : Function.Injective b) :
    ∃ x y, d x = 0 ∧ d y = 0 ∧ b (q x) (q y) ≠ 0 := by
  by_contra! hn
  obtain ⟨W, hW, hk⟩ := supplement q hq d
  let S := reducedKernel q d
  have hle : S ≤ b.orthogonal S := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    exact hn x y hx hy
  have hl := Submodule.finrank_mono hle
  have hd := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := b) S
  rw [LinearMap.ker_eq_bot.mpr hb, inf_bot_eq, finrank_bot] at hd
  have he := Submodule.finrank_sup_add_finrank_inf_eq S W
  rw [show S ⊔ W = ⊤ from hW, finrank_top] at he
  omega

end Reduction

variable {P : Type} [Group P] [Fintype P]

private abbrev V (P : Type) := Fin 3 → P → B

private def doubleLamp (a : P) (x : P → B) := x + shift a x

private def pair (g : Fin 3 → P) (u v : V P) : B :=
  (mark g u v threeSquares).t

private lemma pair_eq (g : Fin 3 → P) (u v : V P) :
    pair g u v =
      u 0 ⬝ᵥ shift (g 0) (v 0) + u 1 ⬝ᵥ shift (g 1) (v 1) +
      doubleLamp (g 0) (u 0) ⬝ᵥ shift (g 0 * g 0) (doubleLamp (g 1) (v 1)) +
      u 2 ⬝ᵥ shift (g 2) (v 2) +
      (doubleLamp (g 0) (u 0) + shift (g 0 * g 0) (doubleLamp (g 1) (u 1))) ⬝ᵥ
        shift (g 0 * g 0 * (g 1 * g 1)) (doubleLamp (g 2) (v 2)) := by
  simp [pair, mark, threeSquares, pow_two, doubleLamp]

private def signForm (g : Fin 3 → P) : LinearMap.BilinForm B (V P) :=
  LinearMap.mk₂ B (pair g)
    (by
      intro u v w
      simp only [pair_eq, Pi.add_apply, doubleLamp, map_add, add_dotProduct]
      abel)
    (by
      intro r x y
      have h : r = 0 ∨ r = 1 := by revert r; decide
      rcases h with rfl | rfl <;> simp [pair_eq, doubleLamp])
    (by
      intro u v w
      simp only [pair_eq, Pi.add_apply, doubleLamp, map_add, dotProduct_add]
      abel)
    (by
      intro r x y
      have h : r = 0 ∨ r = 1 := by revert r; decide
      rcases h with rfl | rfl <;> simp [pair_eq, doubleLamp])

private lemma sign_injective (g : Fin 3 → P) : Function.Injective (signForm g) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  have h (v) : pair g u v = 0 := DFunLike.congr_fun hu v
  have onto (a : P) : Function.Surjective (shift (A := B) a) := by
    let : MulAction P (P → B) := arrowAction
    exact MulAction.surjective a
  -- Test the three rows in order. Each earlier row is zero by the time it occurs again.
  have h0 : u 0 = 0 := by
    apply dotProduct_eq_zero
    intro y
    obtain ⟨z, rfl⟩ := onto (g 0) y
    simpa [pair_eq, doubleLamp] using h ![z, 0, 0]
  have h1 : u 1 = 0 := by
    apply dotProduct_eq_zero
    intro y
    obtain ⟨z, rfl⟩ := onto (g 1) y
    simpa [pair_eq, doubleLamp, h0] using h ![0, z, 0]
  have h2 : u 2 = 0 := by
    apply dotProduct_eq_zero
    intro y
    obtain ⟨z, rfl⟩ := onto (g 2) y
    simpa [pair_eq, doubleLamp, h0, h1] using h ![0, 0, z]
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Suppose the homomorphism defined by three elements of a finite odd-order group
kills the product of three squares and the first `n` prescribed powers. For each `i < n`,
assume the image of word `i` has order at least `2 ^ (i + 3)` or its power is forced in every
finite odd-order group by the product of squares and the preceding powers. There is a
homomorphism to the lamp group over `ZMod 2` in which the product of squares is nontrivial,
and both this product and the first `n` powers are central with square one. -/
public theorem finite_stage (g : Fin 3 → P) (w : ℕ → FreeGroup (Fin 3)) (m : ℕ → ℕ) (n : ℕ)
    (hp : Odd (Nat.card P)) (hr : FreeGroup.lift g threeSquares = 1)
    (hk : ∀ i < n, FreeGroup.lift g (w i ^ m i) = 1)
    (hs : ∀ i < n, 2 ^ (i + 3) ≤ orderOf (FreeGroup.lift g (w i)) ∨ Forced threeSquares w m i) :
    ∃ μ : FreeGroup (Fin 3) →* Lamps P (ZMod 2), μ threeSquares ≠ 1 ∧
      ∀ v ∈ insert threeSquares ((fun i => w i ^ m i) '' Set.Iio n),
        μ v ^ 2 = 1 ∧ ∀ a, μ v * a = a * μ v := by
  obtain ⟨J, _, d, hd, kill⟩ := exists_constraints g w m n hp hr hk hs
  let q : (Fin 3 → P → ℤ) →+ V P :=
    { toFun := fun x i p => x i p
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hq : Function.Surjective q := by
    intro u
    have h (i : Fin 3) (a : P) : ∃ z : ℤ, (z : ZMod 2) = u i a := ZMod.intCast_surjective _
    choose x hx using h
    exact ⟨x, funext fun i => funext (hx i)⟩
  have hk : finrank B (V P) = 3 * Fintype.card P := by
    unfold V
    rw [finrank_pi_fintype]
    simp
  obtain ⟨x, y, hx, hy, h⟩ := nonzero_pair q hq d (hk.symm ▸ hd) (signForm g) (sign_injective g)
  exact ⟨mark g (q x) (q y), fun e => h (congrArg Lamps.t e), kill x y hx hy⟩

end MathlibExt.GroupTheory.OddInvolution
