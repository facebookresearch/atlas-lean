/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.DisciplinedConvexProgramming
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

namespace MathlibExt.Analysis.Convex.DisciplinedConvexProgramming

/-! ### Curvature -/

example : Fintype.card Curvature = 5 := rfl

-- The covering pairs of the curvature order (`a ≠ b`, `a ≤ b`, nothing strictly between) are
-- exactly the steps of the chains `const ≤ affine ≤ convex ≤ unknown` and
-- `const ≤ affine ≤ concave ≤ unknown`, so the order is the one these chains generate.
example : ∀ a b : Curvature, (a ≠ b ∧ a ≤ b ∧ ∀ c, a ≤ c → c ≤ b → c = a ∨ c = b) ↔
    (a, b) ∈ [(.const, .affine), (.affine, .convex), (.convex, .unknown), (.affine, .concave),
      (.concave, .unknown)] := by
  decide

-- `convex` and `concave` are incomparable, and their join is `unknown`.
example : ¬Curvature.convex ≤ .concave ∧ ¬Curvature.concave ≤ .convex := by decide

-- `Curvature.covBy_iff` on two pairs: `convex` covers `affine`, but not `const`.
example : Curvature.affine ⋖ .convex := Curvature.covBy_iff.mpr (by decide)

example : ¬Curvature.const ⋖ .convex := fun h ↦ absurd (Curvature.covBy_iff.mp h) (by decide)

example : Curvature.convex ⊔ .concave = .unknown := by simp

example : Curvature.affine ⊔ .convex = .convex ∧ Curvature.const ⊔ .concave = .concave := by
  decide

example : (⊥ : Curvature) = .const ∧ (⊤ : Curvature) = .unknown := ⟨rfl, rfl⟩

-- `flip` exchanges `convex` and `concave`, fixes the other curvatures, and is an involution.
example : Curvature.convex.flip = .concave ∧ Curvature.concave.flip = .convex ∧
    Curvature.affine.flip = .affine := by
  decide

example : ∀ c : Curvature, c.flip.flip = c := by decide

/-! ### Sign -/

example : Fintype.card Sign = 4 := rfl

-- The covering pairs of the sign order are exactly the steps of the chains
-- `zero ≤ nonneg ≤ unknown` and `zero ≤ nonpos ≤ unknown`.
example : ∀ a b : Sign, (a ≠ b ∧ a ≤ b ∧ ∀ c, a ≤ c → c ≤ b → c = a ∨ c = b) ↔
    (a, b) ∈ [(.zero, .nonneg), (.nonneg, .unknown), (.zero, .nonpos), (.nonpos, .unknown)] := by
  decide

example : Sign.nonneg ⊔ .nonpos = .unknown := by simp

-- `Sign.covBy_iff` on two pairs: `nonpos` covers `zero`, and `unknown` does not.
example : Sign.zero ⋖ .nonpos := Sign.covBy_iff.mpr (by decide)

example : ¬Sign.zero ⋖ .unknown := fun h ↦ absurd (Sign.covBy_iff.mp h) (by decide)

example : Sign.zero ⊔ .nonpos = .nonpos ∧ Sign.nonneg ⊔ .unknown = .unknown := by decide

example : (⊥ : Sign) = .zero ∧ (⊤ : Sign) = .unknown := ⟨rfl, rfl⟩

/-! ### Extended monotonicity -/

example : Fintype.card Monotonicity = 3 := rfl

-- `none` covers `nondec` and `noninc`, and nothing else is comparable.
example : ∀ a b : Monotonicity, (a ≠ b ∧ a ≤ b ∧ ∀ c, a ≤ c → c ≤ b → c = a ∨ c = b) ↔
    (a, b) ∈ [(.nondec, .none), (.noninc, .none)] := by
  decide

example : Monotonicity.nondec ⊔ .noninc = .none := by simp

example : (⊤ : Monotonicity) = .none := rfl

-- The monotonicity order has no least element, so it is not a bounded join-semilattice.
example : ¬∃ m : Monotonicity, ∀ n, m ≤ n := by decide

-- In the first argument, `(x₀, x₁) ↦ x₀ + x₁` is nondecreasing and `(x₀, x₁) ↦ -x₀` is
-- nonincreasing.
example : IsNondecreasingIn (fun x : Fin 2 → ℝ ↦ ((x 0 + x 1 : ℝ) : EReal)) 0 := by
  intro x t₁ t₂ h
  simp only [Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
  exact EReal.coe_le_coe_iff.mpr (by gcongr)

example : IsNonincreasingIn (fun x : Fin 2 → ℝ ↦ ((-x 0 : ℝ) : EReal)) 0 := by
  intro x t₁ t₂ h
  simp only [Function.update_self]
  exact EReal.coe_le_coe_iff.mpr (neg_le_neg h)

-- A constant atom has both extended monotonicities.
example (i : Fin 2) : HasMonotonicity (fun _ : Fin 2 → ℝ ↦ (3 : EReal)) i .nondec ∧
    HasMonotonicity (fun _ : Fin 2 → ℝ ↦ (3 : EReal)) i .noninc :=
  ⟨fun _ ↦ monotone_const, fun _ ↦ antitone_const⟩

-- The example of Grant's thesis (§3.1.4, (3.16) and (3.17)): `y ↦ y²` on `y ≥ 0`, extended by
-- `+∞`, is nondecreasing on its domain but not in the extended sense, as its value `+∞` at `-1`
-- exceeds its value `0` at `0` ...
example : ¬IsNondecreasingIn
    (fun x : Fin 1 → ℝ ↦ if 0 ≤ x 0 then ((x 0 ^ 2 : ℝ) : EReal) else ⊤) 0 := by
  intro h
  have h₁ := h 0 (show (-1 : ℝ) ≤ 0 by norm_num)
  norm_num at h₁

-- ... while its extension `y ↦ max(y, 0)²` by `0` is.
example : HasMonotonicity (fun x : Fin 1 → ℝ ↦ ((max (x 0) 0 ^ 2 : ℝ) : EReal)) 0 .nondec := by
  intro x t₁ t₂ h
  simp only [Function.update_self, EReal.coe_le_coe_iff]
  gcongr

-- Weakening a declared monotonicity along the order.
example (φ : (Fin 2 → ℝ) → EReal) (i : Fin 2) (h : HasMonotonicity φ i .noninc) :
    HasMonotonicity φ i .none :=
  h.mono (by decide)

/-! ### Curvature rules -/

-- A nonnegative constant keeps the curvature, a nonpositive one exchanges convex and concave.
example : SMulRule .const .nonneg .convex .convex ∧ SMulRule .const .nonpos .convex .concave ∧
    SMulRule .const .nonpos .affine .affine := by
  decide

-- For a constant of sign `zero` both cases apply: a convex `e` gets `convex` and `concave`.
example : SMulRule .const .zero .convex .convex ∧ SMulRule .const .zero .convex .concave := by
  decide

-- No curvature for a constant of unknown sign, nor for a nonconstant factor.
example : ∀ c, ¬SMulRule .const .unknown .affine c := by decide

example : ∀ c, ¬SMulRule .affine .nonneg .convex c := by decide

-- With sign `nonneg` or `nonpos` the rule gives exactly one curvature.
example : ∀ sa : Sign, sa = .nonneg ∨ sa = .nonpos → ∀ ce c c' : Curvature,
    SMulRule .const sa ce c → SMulRule .const sa ce c' → c = c' := by
  decide

example : addCurvature .convex .concave = .unknown ∧ addCurvature .affine .convex = .convex ∧
    addCurvature .const .const = .const := by
  decide

-- `addCurvature_eq_sup` lets lattice lemmas apply: adding `unknown` gives `unknown`.
example (c : Curvature) : addCurvature c .unknown = .unknown := by
  simp only [addCurvature_eq_sup]
  exact sup_eq_right.mpr le_top

end MathlibExt.Analysis.Convex.DisciplinedConvexProgramming
