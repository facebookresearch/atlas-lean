/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.Wreath
public import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.Simultaneous
public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Abel

/-!
# Commutator comparisons in the trial groups

For a fixed test, the vector of the squared commutator, the translation of
the commutator of cubes, and the shift of `s` determine the scalar of `delta`
at each coordinate. Under a word assignment into the trial group, the values
of `delta` at `s` and `t` agree exactly when `Pass` holds on the projection.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.QuasivarietyTests

open LaurentPolynomial Motion
open scoped commutatorElement

attribute [local instance] lampChar cycleChar
attribute [-simp] LaurentPolynomial.T_mul

private def τ (x : Lamp) : Motion := ⟨x, 0⟩

private theorem pair_at (f : Test) (k : Motion) {δ : Lamp} (hδ : fold 3 δ = 0)
    (i j : Lamp) :
    pairing f (k⁻¹.move (Finsupp.single i 1))
      (k⁻¹.move ((τ δ).move (Finsupp.single j 1))) =
    if fold 3 i = fold 3 k.c ∧ fold 3 j = fold 3 k.c then f.val (i + j + δ) else 0 := by
  have zero (x : Lamp) : fold 3 (k⁻¹.act x) = 0 ↔ fold 3 x = fold 3 k.c := by
    simp only [act, inv_c, inv_d, ← mul_add, map_mul, map_add,
      ((isUnit_T (-k.d)).map (fold 3)).mul_right_eq_zero, add_eq_zero_iff_neg_eq,
      CharTwo.neg_eq]
    exact eq_comm
  have sum : k⁻¹.act i + k⁻¹.act ((τ δ).act j) = T (-k.d) * (i + j + δ) := by
    simp only [act, τ, inv_c, inv_d, T_zero, one_mul, mul_add]
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
    abel
  rw [move_single, move_single, move_single, pairing_single]
  simp only [sum, f.shift, zero]
  simp [τ, act, hδ]

-- Only the diagonal of this particular transformed pairing survives.
private theorem coordinate (f : Test) (k : Motion) {δ : Lamp} (hδ : fold 3 δ = 0)
    (w : Vec) :
    pairing f (k⁻¹.move w) (k⁻¹.move ((τ δ).move w)) =
      labels w (fold 3 k.c) * f.val δ := by
  let B := (pairing f).compl₁₂ k⁻¹.move (k⁻¹.move.comp (τ δ).move)
  have basis (i j : Lamp) :
      B (Finsupp.single i 1) (Finsupp.single j 1) =
        if fold 3 i = fold 3 k.c ∧ fold 3 j = fold 3 k.c then f.val (i + j + δ) else 0 :=
    pair_at f k hδ i j
  have casesK : ∀ c : K, c = 0 ∨ c = 1 := by decide
  have symm : B = B.flip := by
    apply Finsupp.lhom_ext
    intro i a
    apply Finsupp.lhom_ext
    intro j b
    rcases casesK a with rfl | rfl <;> rcases casesK b with rfl | rfl <;>
      simp [basis, and_comm, add_comm i j]
  change B w w = _
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    have hxy : B y x = B x y := congrArg (fun b : Vec →ₗ[K] Vec →ₗ[K] K => b y x) symm
    simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hx, hy, hxy, add_mul]
    rw [add_add_add_comm, add_assoc, ← add_assoc (B x y), CharTwo.add_self_eq_zero, zero_add]
  | single i c =>
    rcases casesK c with rfl | rfl
    · simp
    · rw [basis]
      simp [labels, Finsupp.single_apply, CharTwo.add_self_eq_zero, ite_mul]

section Words

variable {G : Type} [Group G]

/-- A squared commutator. -/
def squareComm (x y : G) : G := ⁅x, y⁆ ^ 2

/-- A commutator of cubes. -/
def cubeComm (v b : G) : G := ⁅v^3, b^3⁆

/-- Compare a squared commutator with its conjugate by the commutator
of `s` and a commutator of cubes. -/
def delta (x y v b s : G) : G :=
  let u := squareComm x y
  let h := ⁅s, cubeComm v b⁆
  ⁅u, h * u * h⁻¹⁆

end Words

private theorem motion_comm (x y : Point) :
    (⁅x, y⁆ : Point).g = τ (diff y.g.d x.g.c + diff x.g.d y.g.c) := by
  rw [commutatorElement_def, mul_assoc (x*y), ← mul_inv_rev]
  simp only [Point.mul_g, Point.inv_g]
  rw [mul_inv_eq_iff_eq_mul]
  apply Motion.ext
  · simp only [mul_c, τ, diff, T_zero, one_mul, add_mul]
    calc
      _ = x.g.c + T x.g.d * y.g.c +
          ((y.g.c + T y.g.d * x.g.c) + (y.g.c + T y.g.d * x.g.c)) := by
            rw [CharTwo.add_self_eq_zero, add_zero]
      _ = _ := by abel
  · simp [τ, add_comm]

private theorem square_top (x y : Point) : (squareComm x y).g = 1 := by
  simp [squareComm, sq, motion_comm, Motion.ext_iff, τ, CharTwo.add_self_eq_zero]

private theorem cube_top (v b : Point) :
    (cubeComm v b).g.d = 0 ∧ fold 3 (cubeComm v b).g.c = 0 := by
  have h (z : Point) : fold 3 (T (z^3).g.d) = 1 := by
    apply (fold_T_eq_one _ _).mpr
    simp only [pow_succ, pow_zero, one_mul, Point.mul_g, mul_d]
    exact ⟨z.g.d, by simp; omega⟩
  simp [cubeComm, motion_comm, τ, diff, h, CharTwo.add_self_eq_zero]

private theorem conj_vec (g u : Point) (hu : u.g = 1) :
    g * u * g⁻¹ = ⟨g.g.move u.v, 1⟩ := by
  rw [mul_inv_eq_iff_eq_mul]
  simp [Point.ext_iff, hu, add_comm]

private theorem delta_value {f : Test} (x y v b s : Trial f) :
    (delta x y v b s).val =
      ⟨fun k => ⟨0, labels (squareComm (project f x) (project f y)).v (fold 3 k.c) *
        f.val (diff (project f s).g.d (cubeComm (project f v) (project f b)).g.c)⟩, 1⟩ := by
  let u := squareComm (project f x) (project f y)
  let a := cubeComm (project f v) (project f b)
  let δ := diff (project f s).g.d a.g.c
  have ha : a.g.d = 0 ∧ fold 3 a.g.c = 0 := cube_top _ _
  have hd : fold 3 δ = 0 := by simp [δ, diff, ha.2]
  have hu : project f (squareComm x y) = u := by simp [u, squareComm]
  have hh : (project f ⁅s, cubeComm v b⁆).g = τ δ := by
    have he : project f (cubeComm v b) = a := by simp [a, cubeComm]
    rw [map_commutatorElement, he, motion_comm, ha.1]
    simp [diff, δ, CharTwo.add_self_eq_zero]
  have hg : u.g = 1 := square_top _ _
  have hc : project f (⁅s, cubeComm v b⁆ * squareComm x y * ⁅s, cubeComm v b⁆⁻¹) =
      ⟨(τ δ).move u.v, 1⟩ := by
    rw [map_mul, map_inv, map_mul, hu, conj_vec _ _ hg, hh]
  unfold delta
  dsimp only
  rw [base_comm _ _ (by rw [hu, hg]) (by rw [hc]), hu, hc]
  apply RegularWreathProduct.ext
  · funext k
    exact congrArg (Cell.mk 0) (coordinate f k hd u.v)
  · rfl

/-- The comparison of two commutator words, evaluated by a homomorphism
into a trial group, is exactly the scalar test on its projection. -/
theorem delta_iff {f : Test} (φ : Word →* Trial f) (x y v b s t : Word) :
    φ (delta x y v b s) = φ (delta x y v b t) ↔
      Pass f ((project f).comp φ) (squareComm x y) (cubeComm v b) s t := by
  have eval (r : Word) :
      φ (delta x y v b r) = delta (φ x) (φ y) (φ v) (φ b) (φ r) := by
    simp [delta, squareComm, cubeComm]
  rw [eval, eval, Subtype.ext_iff, delta_value, delta_value]
  simp only [Pass, MonoidHom.comp_apply, squareComm, cubeComm, map_pow, map_commutatorElement]
  constructor
  · rintro h ⟨i, hi⟩
    exact mul_left_cancel₀ hi (congrArg (fun z => (z.left (τ i)).z) h)
  · intro h
    refine RegularWreathProduct.ext ?_ rfl
    funext k
    refine Cell.ext rfl ?_
    by_cases hk : labels (⁅project f (φ x), project f (φ y)⁆ ^ 2 : Point).v (fold 3 k.c) = 0
    · simp [hk]
    · exact congrArg (_ * ·) (h ⟨k.c, hk⟩)

private def X : Point := ⟨Finsupp.single 0 1, 0, 1⟩
private def Y : Point := ⟨0, τ 1⟩

private theorem witness_labels : labels (squareComm X Y).v (fold 3 0) = 1 := by
  have h : ⁅X, Y⁆ = (⟨Finsupp.single 0 1 + Finsupp.single (T 1) 1, τ (1 + T 1)⟩ : Point) := by
    rw [commutatorElement_def, mul_assoc (X*Y), ← mul_inv_rev, mul_inv_eq_iff_eq_mul]
    have hz : (1 : Lamp) + T 1 + 1 = T 1 := by
      rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    apply Point.ext
    · simp [X, Y, τ, act, hz, add_assoc, ← Finsupp.single_add, CharTwo.add_self_eq_zero]
    · simp [X, Y, τ, Motion.ext_iff, hz]
  have ht : fold 3 (T 1) ≠ 1 := mt (fold_T_eq_one 3 1).mp (by decide)
  have hn : 1 + fold 3 (T 1) ≠ 0 := by
    rw [Ne, add_eq_zero_iff_neg_eq, CharTwo.neg_eq]
    exact Ne.symm ht
  have nz : fold 3 (T 1) ≠ 0 := ((isUnit_T 1).map (fold 3)).ne_zero
  simp [squareComm, sq, h, τ, act, labels, Finsupp.mapDomain_add,
    add_assoc, CharTwo.add_self_eq_zero, hn, nz]

private theorem witness_cube : (cubeComm X Y).g.c = 1 + T 3 := by
  have h : Y^3 = Y := by
    rw [pow_succ, sq]
    simp [Y, τ, Point.ext_iff, Motion.ext_iff, CharTwo.add_self_eq_zero]
  have hc : (X^3).g.d = 3 := by simp [X, pow_succ]
  rw [cubeComm, h, motion_comm, hc]
  simp [τ, diff, Y, CharTwo.add_self_eq_zero]

private theorem witness_fold {p : ℕ} (hp₄ : 4 < p) :
    fold p (diff 1 (1 + T 3)) ≠ 0 := by
  have hn (d : ℕ) (hd : 0 < d) (hl : d < p) : ((d : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hd hl
  have h₁ : (1 : ZMod p) ≠ 0 := by simpa using hn 1 (by decide) (by omega)
  have h₃ : (3 : ZMod p) ≠ 0 := by simpa using hn 3 (by decide) (by omega)
  have h₄ : (4 : ZMod p) ≠ 0 := by simpa using hn 4 (by decide) hp₄
  intro h
  rw [diff, add_mul, one_mul, mul_add, mul_one, ← T_add,
    show (1 : ℤ) + 3 = 4 by decide] at h
  have hh := congrArg (fun z : Cycle p => z.coeff 0) h
  simp only [map_add, map_one, fold_T, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_single, Finsupp.add_apply] at hh
  simp [h₁, h₃, h₄] at hh

/-- Each cycle of length `p > 4` gives a trial group where the comparison
with the `p`-th power fails, even using just two distinct letters. -/
theorem cycle_failure {p : ℕ} (hp : 4 < p) :
    ∃ φ : Word →* Trial (cycleTest p),
      let x := FreeGroup.of 0
      let y := FreeGroup.of 1
      φ (delta x y x y x) ≠ φ (delta x y x y (x^p)) := by
  let φ : Word →* Trial (cycleTest p) :=
    FreeGroup.lift (fun i => raisePoint (cycleTest p) (if i = 0 then X else Y))
  let ρ := (project (cycleTest p)).comp φ
  have hx : ρ (FreeGroup.of 0) = X := by simp [ρ, φ]
  have hy : ρ (FreeGroup.of 1) = Y := by simp [ρ, φ]
  have hd (n : ℕ) : (X^n).g.d = n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Point.mul_g, mul_d, ih]; simp [X]
  refine ⟨φ, ?_⟩
  dsimp only
  rw [Ne, delta_iff]
  change ¬ Pass _ ρ _ _ _ _
  have h₀ : fold p (diff p (1 + T 3)) = 0 := by
    rw [diff, map_mul, map_add, map_one, (fold_T_eq_one p p).mpr dvd_rfl,
      CharTwo.add_self_eq_zero, zero_mul]
  have h₁ := witness_fold hp
  have hs : X.g.d = 1 := rfl
  have hsq : ρ (squareComm (FreeGroup.of 0) (FreeGroup.of 1)) = squareComm X Y := by
    simp [squareComm, hx, hy]
  have hcu : ρ (cubeComm (FreeGroup.of 0) (FreeGroup.of 1)) = cubeComm X Y := by
    simp [cubeComm, hx, hy]
  unfold Pass
  rw [hsq, hcu, map_pow, hx, hs, hd, witness_cube]
  intro he
  have hh := he ⟨0, by rw [witness_labels]; exact one_ne_zero⟩
  simp [cycleTest, h₁, h₀] at hh

end MathlibExt.GroupTheory.QuasivarietyTests
