/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Size

/-!
# Cobham's function algebra

Cobham's class is the smallest class of functions on `ℕ` that contains the constant `0`, the
coordinate projections, the binary successors `s₀(x) = 2x` and `s₁(x) = 2x + 1` and the smash
function `x # y = 2 ^ (|x| · |y|)`, and is closed under composition and limited recursion on
notation. Here `|x| = ⌈log₂ (x + 1)⌉` is the binary length, which is `Nat.size x`. A function of
`k` arguments is written `(Fin k → ℕ) → ℕ`; in a recursion on notation the recursion variable is
the last argument.

Cobham's theorem, that this class is exactly the class of polynomial-time computable functions,
is the separate wanted statement
`MathlibExt.Computability.CobhamWanted.isPolyTime_iff_cobhamClass`.
-/

@[expose] public section

namespace MathlibExt.Computability.Cobham

/-- The **smash function** `x # y = 2 ^ (|x| · |y|)`, where `|x| = Nat.size x` is the binary
length `⌈log₂ (x + 1)⌉`. -/
def smash (x y : ℕ) : ℕ :=
  2 ^ (Nat.size x * Nat.size y)

/-- **Cobham's class.** `CobhamClass k f` says that the function `f : ℕ^k → ℕ` belongs to the
smallest class of functions on `ℕ` that contains

* the constant `0` (with no arguments; constants of every arity follow by composition),
* the projections `π^k_j (x₁, …, x_k) = x_j`,
* the binary successors `s₀ (x) = 2x` and `s₁ (x) = 2x + 1`,
* the smash function `x # y = 2 ^ (|x| · |y|)`,

and is closed under composition and **limited recursion on notation**: if `g`, `h₀`, `h₁` and `b`
are in the class and `f (x̄, 0) = g (x̄)`, `f (x̄, s_i (y)) = h_i (x̄, y, f (x̄, y))` whenever
`s_i (y) > 0`, and `f (x̄, y) ≤ b (x̄, y)` for all `x̄` and `y`, then `f` is in the class.

Source: [S. Bellantoni and S. Cook, *A new recursion-theoretic characterization of the polytime
functions* (§3, the paragraph before Definition 3.1 and Definition 3.1, pp. 4–5)]
[bellantoni1992new]. -/
inductive CobhamClass : (k : ℕ) → ((Fin k → ℕ) → ℕ) → Prop
  | zero : CobhamClass 0 fun _ => 0
  | proj (k : ℕ) (j : Fin k) : CobhamClass k fun x => x j
  | succ₀ : CobhamClass 1 fun x => 2 * x 0
  | succ₁ : CobhamClass 1 fun x => 2 * x 0 + 1
  | smash : CobhamClass 2 fun x => smash (x 0) (x 1)
  | comp {k m : ℕ} (f : (Fin m → ℕ) → ℕ) (g : Fin m → (Fin k → ℕ) → ℕ) :
      CobhamClass m f → (∀ i, CobhamClass k (g i)) → CobhamClass k fun x => f fun i => g i x
  | limRec {k : ℕ} (g : (Fin k → ℕ) → ℕ) (h₀ h₁ : (Fin (k + 2) → ℕ) → ℕ)
      (b f : (Fin (k + 1) → ℕ) → ℕ) :
      CobhamClass k g → CobhamClass (k + 2) h₀ → CobhamClass (k + 2) h₁ →
      CobhamClass (k + 1) b →
      (∀ x, f (Fin.snoc x 0) = g x) →
      (∀ x y, 0 < 2 * y →
        f (Fin.snoc x (2 * y)) = h₀ (Fin.snoc (Fin.snoc x y) (f (Fin.snoc x y)))) →
      (∀ x y,
        f (Fin.snoc x (2 * y + 1)) = h₁ (Fin.snoc (Fin.snoc x y) (f (Fin.snoc x y)))) →
      (∀ z, f z ≤ b z) →
      CobhamClass (k + 1) f

/-- Every constant function `0`, of any arity, is in Cobham's class. -/
theorem CobhamClass.const_zero (k : ℕ) : CobhamClass k fun _ => 0 :=
  CobhamClass.comp (fun _ => 0) (fun i => Fin.elim0 i) CobhamClass.zero fun i => Fin.elim0 i

end MathlibExt.Computability.Cobham
