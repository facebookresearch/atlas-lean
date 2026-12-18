/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ActionCentralLoopNativeDiagram
public import Mathlib.Algebra.Group.Nat.Hom

/-!
# Actual natural-power action coefficients are earned from the original generator square

Native powersHom and the original generator determine every natural-power
action. A single actual generator coefficient square earns all action
coefficient squares, retaining the original carrier morphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.ActionCentralLoop

open CategoryTheory

variable {C : Type uC} [Category.{vC} C]

/-- **The native natural-power generator is an actual central monoid element.**
Use the native monoid \(\operatorname{Multiplicative}\mathbb N\), with generator
\(g=\operatorname{ofAdd}(1)\).

In \(\operatorname{Multiplicative}\mathbb N\), the element \(g=\operatorname{ofAdd}(1)\)
is central because the original additive natural-number monoid is commutative.

Source: derived here.
-/
theorem naturalPowerGenerator_central (m : Multiplicative ℕ) :
    Multiplicative.ofAdd 1 * m = m * Multiplicative.ofAdd 1 := mul_comm _ _

/-- **The original generator square earns every natural-power coefficient square.**
Let \(C\) be a category, \(X,Y\) native actions of \(\operatorname{Multiplicative}\mathbb N\), and
\(g=\operatorname{ofAdd}(1)\). The actual carrier coefficient is \(f:X.V\to Y.V\).

For native actions \(X,Y\) of \(\operatorname{Multiplicative}\mathbb N\), let
\(f:X.V\to Y.V\) satisfy \(\rho_X(g)f=f\rho_Y(g)\). Native monoid powers
then give \(\rho_X(m)f=f\rho_Y(m)\) for every actual \(m\), without assuming that outcome.

Source: derived here.
-/
theorem naturalPowerGenerator_comm {X Y : Action C (Multiplicative ℕ)}
    (f : X.V ⟶ Y.V)
    (h : (X.ρ (Multiplicative.ofAdd 1)).asHom ≫ f =
      f ≫ (Y.ρ (Multiplicative.ofAdd 1)).asHom) (m : Multiplicative ℕ) :
    (X.ρ m).asHom ≫ f = f ≫ (Y.ρ m).asHom := by
  have hp : ∀ n : ℕ, ((X.ρ (Multiplicative.ofAdd 1)) ^ n).asHom ≫ f =
      f ≫ ((Y.ρ (Multiplicative.ofAdd 1)) ^ n).asHom := by
    intro n
    induction n with
    | zero => simp only [pow_zero, End.one_asHom, Category.id_comp, Category.comp_id]
    | succ n ih =>
      calc
        ((X.ρ (Multiplicative.ofAdd 1)) ^ (n + 1)).asHom ≫ f =
            (X.ρ (Multiplicative.ofAdd 1)).asHom ≫
              (((X.ρ (Multiplicative.ofAdd 1)) ^ n).asHom ≫ f) := by
                rw [pow_succ, End.mul_asHom, Category.assoc]
        _ = (X.ρ (Multiplicative.ofAdd 1)).asHom ≫
              (f ≫ ((Y.ρ (Multiplicative.ofAdd 1)) ^ n).asHom) := by rw [ih]
        _ = ((X.ρ (Multiplicative.ofAdd 1)).asHom ≫ f) ≫
              ((Y.ρ (Multiplicative.ofAdd 1)) ^ n).asHom := (Category.assoc _ _ _).symm
        _ = (f ≫ (Y.ρ (Multiplicative.ofAdd 1)).asHom) ≫
              ((Y.ρ (Multiplicative.ofAdd 1)) ^ n).asHom := by rw [h]
        _ = f ≫ ((Y.ρ (Multiplicative.ofAdd 1)) ^ (n + 1)).asHom := by
              rw [pow_succ, End.mul_asHom, Category.assoc]
  rw [X.ρ.apply_mnat, Y.ρ.apply_mnat]
  exact hp m.toAdd

/-- **An actual generator coefficient defines the native full action morphism.**
Let \(C\) be a category, \(X,Y\) native actions of \(\operatorname{Multiplicative}\mathbb N\), and
\(g=\operatorname{ofAdd}(1)\). The actual carrier coefficient is \(f:X.V\to Y.V\).

For \(X,Y,f,h\) above, the actual native action morphism has carrier map \(f\)
and every action square earned by the original generator relation.

Source: derived here.
-/
def actionHomOfNaturalPowerGenerator {X Y : Action C (Multiplicative ℕ)}
    (f : X.V ⟶ Y.V)
    (h : (X.ρ (Multiplicative.ofAdd 1)).asHom ≫ f =
      f ≫ (Y.ρ (Multiplicative.ofAdd 1)).asHom) : X ⟶ Y where
  hom := f
  comm := naturalPowerGenerator_comm f h

/-- **The generator-built action coefficient keeps the original module morphism.**
Let \(C\) be a category, \(X,Y\) native actions of \(\operatorname{Multiplicative}\mathbb N\), and
\(g=\operatorname{ofAdd}(1)\). The actual carrier coefficient is \(f:X.V\to Y.V\).

For the actual generator data \(f,h\), the resulting native coefficient has
\(\operatorname{hom}=f\), without a replacement carrier or a weakened action statement.

Source: derived here.
-/
theorem actionHomOfNaturalPowerGenerator_hom {X Y : Action C (Multiplicative ℕ)}
    (f : X.V ⟶ Y.V)
    (h : (X.ρ (Multiplicative.ofAdd 1)).asHom ≫ f =
      f ≫ (Y.ρ (Multiplicative.ofAdd 1)).asHom) :
    (actionHomOfNaturalPowerGenerator f h).hom = f := rfl

end MathlibExt.ActionCentralLoop
