/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.CellularHomology.ProjectiveProduct.Groups
import Mathlib.Tactic

/-!
# Even and odd truncations of finite real projective products
-/

noncomputable section
open CellularHomology.ProjectiveProduct
namespace ProjectiveProductTest

private def renumber {I : Type} [Fintype I] (A : Type) [AddCommGroup A] (k : ℕ)
    (h : Fintype.card I = k) : (I → A) ≃+ (Fin k → A) :=
  (LinearEquiv.piCongrLeft' ℤ (fun _ => A) (Fintype.equivFinOfCardEq h)).toAddEquiv

private def explicit (m n : ℕ) (co : Bool) (d : ℤ) (f t : ℕ)
    (hf : Fintype.card (Free m n co d) = f) (ht : Fintype.card (Target m n co d) = t) :
    (complex m n ℤ co).homology d ≃+ (Fin f → ℤ) × (Fin t → ZMod 2) :=
  (integral co d).trans ((renumber ℤ f hf).prodCongr (renumber (ZMod 2) t ht))

example : Nonempty ((complex 2 2 ℤ false).homology 1 ≃+ (Fin 0 → ℤ) × (Fin 2 → ZMod 2)) :=
  ⟨explicit 2 2 false 1 0 2 (by decide) (by decide)⟩
example : Nonempty ((complex 2 2 ℤ false).homology 2 ≃+ (Fin 0 → ℤ) × (Fin 1 → ZMod 2)) :=
  ⟨explicit 2 2 false 2 0 1 (by decide) (by decide)⟩
example : Nonempty ((complex 2 2 ℤ false).homology 3 ≃+ (Fin 0 → ℤ) × (Fin 1 → ZMod 2)) :=
  ⟨explicit 2 2 false 3 0 1 (by decide) (by decide)⟩
example : Nonempty ((complex 2 2 ℤ true).homology (-4) ≃+ (Fin 0 → ℤ) × (Fin 1 → ZMod 2)) :=
  ⟨explicit 2 2 true (-4) 0 1 (by decide) (by decide)⟩
example : Nonempty ((complex 2 2 ℤ true).homology (-2) ≃+ (Fin 0 → ℤ) × (Fin 2 → ZMod 2)) :=
  ⟨explicit 2 2 true (-2) 0 2 (by decide) (by decide)⟩
example : Nonempty ((complex 3 3 ℤ false).homology 3 ≃+ (Fin 2 → ℤ) × (Fin 1 → ZMod 2)) :=
  ⟨explicit 3 3 false 3 2 1 (by decide) (by decide)⟩
example : Nonempty ((complex 3 3 ℤ true).homology (-6) ≃+ (Fin 1 → ℤ) × (Fin 0 → ZMod 2)) :=
  ⟨explicit 3 3 true (-6) 1 0 (by decide) (by decide)⟩
example : Nonempty ((complex 0 0 ℤ false).homology 0 ≃+ (Fin 1 → ℤ) × (Fin 0 → ZMod 2)) :=
  ⟨explicit 0 0 false 0 1 0 (by decide) (by decide)⟩
example : Nonempty ((complex 0 5 ℤ true).homology (-5) ≃+ (Fin 1 → ℤ) × (Fin 0 → ZMod 2)) :=
  ⟨explicit 0 5 true (-5) 1 0 (by decide) (by decide)⟩
example : Nonempty ((complex 4 3 (ZMod 2) true).homology (-3) ≃+ (Fin 4 → ZMod 2)) :=
  ⟨modTwoRank 4 3 3 true⟩
example : Nonempty ((complex 4 3 (ZMod 2) false).homology 6 ≃+ (Fin 2 → ZMod 2)) :=
  ⟨modTwoRank 4 3 6 false⟩
example : Nonempty ((complex 4 3 (ZMod 2) false).homology 8 ≃+ (Fin 0 → ZMod 2)) :=
  ⟨modTwoRank 4 3 8 false⟩

example {m n : ℕ} (p : Fin (m / 2)) (q : Fin (n / 2)) (x : Position m n → ℤ) :
    differential true x (.upper (.second p q)) =
      2 • (x (.upper (.first p q)) + x (.lower (.second p q))) := rfl
example {m n : ℕ} (p : Fin (m / 2)) (q : Fin (n / 2)) (x : Position m n → ℤ) :
    differential false x (.lower (.first p q)) =
      2 • (x (.upper (.first p q)) - x (.lower (.second p q))) := rfl


example (p : Fin (2 / 2)) (i : Lone 3) (hi : i.val.val = 3) (x : Position 3 2 → ℤ) :
    differential false x (.lower (.vertical i p)) = -(2 • x (.upper (.vertical i p))) := by
  simp [differential, orient, hi]

-- The marked mixed class, not just an abstract cardinality.
private def mixed {m n : ℕ} (p : Fin (m / 2)) (q : Fin (n / 2)) (k : ℤ) :
    Marks m n false (start (.second p q)) ℤ ℤ :=
  (0, Pi.single ⟨.second p q, rfl⟩ k)
example {m n : ℕ} (p : Fin (m / 2)) (q : Fin (n / 2)) (k : ℤ) :
    cycleClass false _ (mixed p q k) = 0 ↔ 2 ∣ k := by
  rw [class_zero]; constructor
  · rintro ⟨_, h⟩; simpa [mixed] using h ⟨.second p q, rfl⟩
  · intro h; refine ⟨rfl, fun a => ?_⟩
    by_cases e : a = ⟨.second p q, rfl⟩
    · subst a; simpa [mixed] using h
    · simp [mixed, Pi.single_eq_of_ne e]

example {m n : ℕ} (d : ℕ) (f : Fin (m + 1) × Fin (n + 1) → ℤ)
    (z : {z : Position m n // weight z = d}) :
    differential true (f ∘ bidegree) z.val =
      oneAxis true (fun i => f (i, (level d z).val.2)) (level d z).val.1 +
      orient (level d z).val.1.val
        (oneAxis true (fun j => f ((level d z).val.1, j)) (level d z).val.2) := by
  simpa only [level_val] using grid_formula true f z.val

end ProjectiveProductTest
