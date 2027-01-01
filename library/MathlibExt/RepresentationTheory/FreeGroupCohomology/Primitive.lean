/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.FreeGroupCohomology.Lines
import Mathlib.Tactic

/-!
# Finite primitives and orbit sums along marked lines
-/

@[expose] public noncomputable section
open scoped MonoidAlgebra
namespace FreeRegularCohomology
variable {S : Type} (s : S)

private def up {B : Type} [AddCommGroup B] (v : ℤ → B) : ℕ → B
  | 0 => 0
  | n + 1 => up v n + v n
private def down {B : Type} [AddCommGroup B] (v : ℤ → B) : ℕ → B
  | 0 => 0
  | n + 1 => down v n - v (Int.negSucc n)
private def interval {B : Type} [AddCommGroup B] (v : ℤ → B) : ℤ → B
  | .ofNat n => up v n
  | .negSucc n => down v (n + 1)
private lemma interval_step {B : Type} [AddCommGroup B] (v : ℤ → B) (n : ℤ) :
    interval v (n + 1) = interval v n + v n := by
  cases n with
  | ofNat n => rfl
  | negSucc n => cases n with
    | zero => change 0 = 0 - _ + _; abel
    | succ n => rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]
                change _ = (down v (n + 1) - v _) + v _; abel

private def path (b : Base S) := interval fun n => point (atHeight s b n)
private lemma path_step (b : Base S) (n : ℤ) :
    path s b (n + 1) = path s b n + point (atHeight s b n) := interval_step ..

@[no_expose] def primitive : ℤ[FreeGroup S] →+ ℤ[FreeGroup S] :=
  extend fun g => path s (foot s g) (height g)
def orbitSum : ℤ[FreeGroup S] →+ (Base S →₀ ℤ) := extend fun g => Finsupp.single (foot s g) 1
def origin : (Base S →₀ ℤ) →+ ℤ[FreeGroup S] :=
  (Finsupp.linearCombination ℤ (fun b : Base S => point b.1)).toAddMonoidHom
private lemma primitive_at (b : Base S) (n : ℤ) :
    primitive s (point (atHeight s b n)) = path s b n := by
  unfold primitive; rw [extend_point, foot_at, level_at]
lemma primitive_at_zero (b : Base S) : primitive s (point (atHeight s b 0)) = 0 :=
  primitive_at s b 0
lemma orbit_at (b : Base S) (n : ℤ) :
    orbitSum s (point (atHeight s b n)) = Finsupp.single b 1 := by
  unfold orbitSum; rw [extend_point, foot_at]
lemma origin_single (b : Base S) (n : ℤ) : origin (Finsupp.single b n) = n • point b.1 :=
  Finsupp.linearCombination_single ..

lemma primitive_D (x : ℤ[FreeGroup S]) : primitive s (D s x) = x := by
  suffices (primitive s).comp (D s) = AddMonoidHom.id _ from DFunLike.congr_fun this x
  apply point_ext; intro g; rw [← at_foot s g]
  change primitive s (D s _) = _
  rw [D_point, step_at, map_sub, primitive_at, primitive_at, path_step]
  abel
lemma orbit_D (x : ℤ[FreeGroup S]) : orbitSum s (D s x) = 0 := by
  suffices (orbitSum s).comp (D s) = 0 from DFunLike.congr_fun this x
  apply point_ext; intro g; rw [← at_foot s g]
  change orbitSum s (D s _) = 0; rw [D_point, step_at, map_sub, orbit_at, orbit_at, sub_self]

private lemma D_path (b : Base S) (n : ℤ) :
    D s (path s b n) = point (atHeight s b n) - point b.1 := by
  let P (k : ℤ) := D s (path s b k) = point (atHeight s b k) - point b.1
  have step (k : ℤ) : P (k + 1) ↔ P k := by
    dsimp only [P]; rw [path_step, map_add, D_point, step_at]
    constructor <;> intro h <;> abel_nf at *
    all_goals linear_combination (norm := abel) h
  refine Int.induction_on (motive := P) n ?_ ?_ ?_
  · change D s 0 = point (FreeGroup.of s ^ (0 : ℤ) * b.1) - _; simp
  · intro k h; exact (step k).mpr h
  · intro k h; apply (step (-(k : ℤ) - 1)).mp; simpa using h

/-- **Finite chains on marked lines split into differences and orbit sums.** A finitely
supported integral function on the free group is the sum of a translate-minus-identity
difference of its finite primitive and the function supported on the chosen height-zero
representatives with the same line sums. The primitive involves only finite intervals,
even though an individual line is infinite in both directions.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 5, printed p. 336, for cohomology on a covering tree. The formula for the
marked generator is derived here. -/
lemma decompose (x : ℤ[FreeGroup S]) : D s (primitive s x) + origin (orbitSum s x) = x := by
  suffices (D s).comp (primitive s) + origin.comp (orbitSum s) = AddMonoidHom.id _ from
    DFunLike.congr_fun this x
  apply point_ext; intro g; rw [← at_foot s g]
  change D s (primitive s _) + origin (orbitSum s _) = _
  rw [primitive_at, D_path, orbit_at, origin_single, one_zsmul, sub_add_cancel]; rfl

end FreeRegularCohomology
