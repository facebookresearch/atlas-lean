/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Points below the marked solution in a bounded Pell family -/

namespace MetaMathlibExt

private def rhs (m y : ℕ) := (4*m^2+2)*y^2+(2*m^2+1)
private def small (m y : ℕ) : Prop :=
  (m=11 ∧ y=1) ∨ (m=12 ∧ y=2) ∨ (m=70 ∧ (y=2 ∨ y=12))
private instance bebtmgppInst1 (m y : ℕ) : Decidable (small m y) := by unfold small; infer_instance
set_option maxRecDepth 8192 in
private lemma screen : ∀ m y : Fin 101, 0 < m.val → 0 < y.val → y.val < m.val →
    ((rhs m y).sqrt ^ 2 = rhs m y ↔ small m y) := by decide +kernel

/-- **Four positive solutions fall below the marked point for parameters through one hundred.**
For $x^2-(4m^2+2)y^2=2m^2+1$ the marked point has $y=m$. In the range $1\le m\le100$,
all positive points with $y<m$ occur at $m=11,12,70$, with two at the last parameter.

Source: K. Conrad, [*Pell’s equation, II*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn2.pdf),
Appendix A, Theorem A.2 and the paragraph following it, p. 13. The four exceptions are
Conrad's; the bounded square-test certificate is derived here. -/
public theorem bounded_exceptions_below_the_marked_generalized_pell_point :
    (∀ m : ℕ, (2*m^2+1)^2=(4*m^2+2)*m^2+(2*m^2+1)) ∧
    ∀ m x y : ℕ, 0<m → m≤100 → 0<y → y<m →
      (x^2=(4*m^2+2)*y^2+(2*m^2+1) ↔
        (m,x,y)=(11,27,1) ∨ (m,x,y)=(12,51,2) ∨
        (m,x,y)=(70,297,2) ∨ (m,x,y)=(70,1683,12)) := by
  refine ⟨fun m ↦ by ring,?_⟩; intro m x y pos bound ypos lt
  constructor
  · intro eq; change x^2=rhs m y at eq
    have h : (rhs m y).sqrt=x := by rw [← eq,Nat.sqrt_eq']
    have Q := (screen ⟨m,by omega⟩ ⟨y,by omega⟩ pos ypos lt).mp (by simpa only [h] using eq)
    change small m y at Q; rcases Q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩ <;>
      subst x <;> decide +kernel
  · rintro (e|e|e|e) <;> simp only [Prod.mk.injEq] at e <;>
      obtain ⟨rfl,rfl,rfl⟩ := e <;> decide

end MetaMathlibExt
