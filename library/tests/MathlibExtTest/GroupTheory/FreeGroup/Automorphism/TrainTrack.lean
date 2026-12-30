/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.Automorphism.TrainTrack
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases

/-!
# An expanding rose with a zero-weight gap

On three loops take `a ↦ acb`, `b ↦ a`, `c ↦ c`. With weights the golden ratio, one and zero,
the first image has a nonempty gap between its two positive edges. Its turn stays nondegenerate
because the two directions always have opposite signs.
-/

namespace MathlibExtTest.GroupTheory.FreeGroupAutomorphism

open FreeGroup (of mk lift GraphRepresentative reduceCyclically)
open Real (goldenRatio goldenRatio_pos)

private abbrev F := FreeGroup (Fin 3)

private def f (i : Fin 3) : List (Fin 3 × Bool) :=
  if i = 0 then [(0, true), (2, true), (1, true)]
  else if i = 1 then [(0, true)] else [(2, true)]

private def forward : F →* F := lift fun i => mk (f i)

private def backward : F →* F := lift fun i =>
  if i = 0 then of 1 else if i = 1 then (of 2)⁻¹ * (of 1)⁻¹ * of 0 else of 2

private theorem forward_zero : forward (of 0) = of 0 * of 2 * of 1 := by
  rw [forward, FreeGroup.lift_apply_of]
  rfl

private theorem forward_one : forward (of 1) = of 0 := by
  rw [forward, FreeGroup.lift_apply_of]; rfl

private theorem forward_two : forward (of 2) = of 2 := by
  rw [forward, FreeGroup.lift_apply_of]; rfl

private def aut : MulAut F where
  toFun := forward
  invFun := backward
  left_inv := by
    suffices backward.comp forward = MonoidHom.id F from DFunLike.congr_fun this
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [forward_zero, forward_one, forward_two, backward, mul_assoc]
  right_inv := by
    suffices forward.comp backward = MonoidHom.id F from DFunLike.congr_fun this
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [backward, forward_zero, forward_one, forward_two, mul_assoc]
  map_mul' := map_mul forward

private theorem rose_path (l : List (Fin 3 × Bool)) :
    FreeGroup.IsEdgePath (fun _ => ()) (fun _ => ()) () l () := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with ⟨x, _ | _⟩ <;> exact ⟨rfl, ih⟩

private def rose : GraphRepresentative aut where
  V := Unit
  X := Fin 3
  finV := inferInstance
  decV := inferInstance
  finX := inferInstance
  decX := inferInstance
  ι := fun _ => ()
  τ := fun _ => ()
  f := f
  F := id
  walk := fun _ => rose_path _
  j := MonoidHom.id _
  inj := fun _ _ h => h
  o := ()
  based := fun _ => rose_path _
  c := 1
  equi := fun x => by change forward x = 1 * forward x * (1 : F)⁻¹; simp
  conn := fun v => ⟨[], Subsingleton.elim () v⟩
  surj := fun p _ => ⟨mk p, rfl⟩

private noncomputable def weight (i : Fin 3) : ℝ :=
  if i = 0 then goldenRatio else if i = 1 then 1 else 0

private def first (d : Fin 3 × Bool) : Fin 3 × Bool :=
  (if d.1 = 0 ∧ d.2 = false then 1 else 0, d.2)

private theorem track : rose.IsWeightedTrainTrack goldenRatio weight Set.univ := by
  refine ⟨?_, fun _ _ _ _ => Set.mem_univ _, ?_, fun _ => [], first, ?_, ?_⟩
  · intro i
    change Fin 3 at i
    fin_cases i <;> simp [weight, goldenRatio_pos.le]
  · intro i _
    change Fin 3 at i
    change ((f i).map fun a => weight a.1).sum = goldenRatio * weight i
    fin_cases i <;> simp [f, weight, ← pow_two, Real.goldenRatio_sq]
  · rintro ⟨i, b⟩ _ hi
    change Fin 3 at i
    change 0 < weight i at hi
    change ∃ rest : List (Fin 3 × Bool),
      (if b then f i else FreeGroup.invRev (f i)) = first (i, b) :: rest ∧
        (0 : ℝ) = 0 ∧ 0 < weight (first (i, b)).1
    fin_cases i <;> cases b <;> simp [weight, first, f, FreeGroup.invRev] at * <;>
      exact (show 0 < 1 + Real.sqrt 5 by linarith [Real.sqrt_nonneg 5])
  · intro turn i _ p a u b q he _ _ _ k d
    have sign : ∀ y ∈ rose.f i, y.2 = true := by
      change Fin 3 at i
      change ∀ y ∈ f i, y.2 = true
      fin_cases i <;> simp [f]
    have ha := sign a (by rw [he]; simp)
    have hb := sign b (by rw [he]; simp)
    let z := ((a.1, !a.2), mk u, b)
    have signs : (turn^[k] z).1.2 = false ∧ (turn^[k] z).2.2.2 = true := by
      induction k with
      | zero => exact ⟨by change (!a.2) = false; simp [ha], hb⟩
      | succ k ih => rw [Function.iterate_succ_apply']; exact ih
    change turn^[k] z ≠ (d, 1, d)
    intro hd
    rw [hd] at signs
    exact Bool.false_ne_true (signs.1.symm.trans signs.2)

example : ∃ g : F, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    C * goldenRatio ^ k ≤ ((reduceCyclically ((aut ^ k) g).toWord).length : ℝ) :=
  FreeGroup.exists_exponential_cyclicLength_of_trainTrack rose Real.one_lt_goldenRatio track
    (e := (0 : Fin 3)) (Set.mem_univ _) goldenRatio_pos

end MathlibExtTest.GroupTheory.FreeGroupAutomorphism
