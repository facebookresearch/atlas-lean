/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Finsupp.Option
public import Mathlib.Data.Finsupp.Weight
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Monoid.Submonoid

/-!
# Weight orders before and after homogenization

At fixed total weight, a smaller exponent of the new variable means a larger weight in the
original variables. Both weights can therefore be compared in the usual order on `ℕ`.
-/

noncomputable section

namespace HomogenizingOrder

universe u

variable {n : ℕ}

private def byKey {σ : Type} {T : Type u} [AddCommMonoid T] [LinearOrder T]
    [IsOrderedAddMonoid T] [WellFoundedLT T] (f : (σ →₀ ℕ) →+ T)
    (hf : Function.Injective f) (hn : ∀ x, 0 ≤ f x) : MonomialOrder.{0, u} σ := by
  let e : (σ →₀ ℕ) ≃+ AddMonoidHom.mrange f := AddEquiv.ofBijective f.mrangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.mrangeRestrict_surjective⟩
  refine { syn := AddMonoidHom.mrange f, toSyn := e, toSyn_monotone := ?_ }
  intro x y h
  change f x ≤ f y
  obtain ⟨z, rfl⟩ := le_iff_exists_add.mp h
  rw [map_add]
  exact le_add_of_nonneg_right (hn z)

private def oldKey (w : Fin n → ℕ) (o : MonomialOrder.{0, u} (Fin n)) :
    (Fin n →₀ ℕ) →+ ℕ ×ₗ o.syn where
  toFun x := toLex (Finsupp.weight w x, o.toSyn x)
  map_zero' := by simp only [map_zero]; rfl
  map_add' x y := by simp only [map_add]; rfl

private def newKey (w : Fin n → ℕ) (o : MonomialOrder.{0, u} (Fin n)) :
    (Option (Fin n) →₀ ℕ) →+ ℕ ×ₗ ℕ ×ₗ o.syn where
  toFun x := toLex (Finsupp.weight w x.some + x none, oldKey w o x.some)
  map_zero' := by simp only [Finsupp.some_zero, map_zero, Finsupp.zero_apply, add_zero]; rfl
  map_add' x y := by
    rw [Finsupp.some_add, Finsupp.add_apply, map_add, map_add, add_add_add_comm]
    rfl

/-- **Weight orders with a homogenizing variable.** Over a field $K$, take positive integer
weights $w_i$ and a monomial order $o$ in $n$ variables. The first order compares exponents
$u$ by $W(u)=\sum_i w_i u_i$, then by $o$. The second order includes a variable $t$ indexed
by `none`, with the original variables indexed by `some`. It compares $x^u t^i$ by
$W(u)+i$ first. In both orders, greater weight gives the larger monomial. At equal totals,
the smaller exponent of $t$ gives the larger monomial in the second order.
If those exponents agree too, $o$ decides the comparison of the original monomials.
The field and positivity assumptions specify the polynomial setting. The construction
uses only the exponents and the nonnegativity of natural weights.

Source: [W. Bruns and A. Conca, *Gröbner bases and determinantal ideals: An introduction*
(§3, bottom of p. 28 and top of p. 29)][bruns2003groebner] (not read; unverified). -/
public def orders (_K : Type*) [_field : Field _K] (w : Fin n → ℕ) (_hw : ∀ i, 0 < w i)
    (o : MonomialOrder.{0, u} (Fin n)) :
    {p : MonomialOrder.{0, u} (Fin n) × MonomialOrder.{0, u} (Option (Fin n)) //
      (∀ x y, p.1.toSyn x < p.1.toSyn y ↔ Finsupp.weight w x < Finsupp.weight w y ∨
        Finsupp.weight w x = Finsupp.weight w y ∧ o.toSyn x < o.toSyn y) ∧
      (∀ x y, p.2.toSyn x < p.2.toSyn y ↔
        Finsupp.weight w x.some + x none < Finsupp.weight w y.some + y none ∨
        Finsupp.weight w x.some + x none = Finsupp.weight w y.some + y none ∧
        (y none < x none ∨ x none = y none ∧ o.toSyn x.some < o.toSyn y.some))} := by
  have hi : Function.Injective (oldKey w o) := by
    intro x y h
    exact o.toSyn.injective (congrArg (fun z ↦ (ofLex z).2) h)
  have hj : Function.Injective (newKey w o) := by
    intro x y h
    have he : x.some = y.some := hi (congrArg (fun z ↦ (ofLex z).2) h)
    have ht : Finsupp.weight w x.some + x none = Finsupp.weight w y.some + y none :=
      congrArg (fun z ↦ (ofLex z).1) h
    rw [he] at ht
    ext i
    cases i with
    | none => exact Nat.add_left_cancel ht
    | some i => exact DFunLike.congr_fun he i
  let a := byKey (oldKey w o) hi (fun _ ↦ bot_le)
  let b := byKey (newKey w o) hj (fun _ ↦ bot_le)
  have lt (x y : Fin n →₀ ℕ) : oldKey w o x < oldKey w o y ↔
      Finsupp.weight w x < Finsupp.weight w y ∨
      Finsupp.weight w x = Finsupp.weight w y ∧ o.toSyn x < o.toSyn y := Prod.Lex.toLex_lt_toLex
  refine ⟨(a, b), lt, ?_⟩
  intro x y
  change toLex (Finsupp.weight w x.some + x none, oldKey w o x.some) <
    toLex (Finsupp.weight w y.some + y none, oldKey w o y.some) ↔ _
  rw [Prod.Lex.toLex_lt_toLex]
  simp only [lt]
  refine or_congr Iff.rfl (and_congr_right fun h ↦ ?_)
  exact or_congr (by omega) (and_congr_left fun _ ↦ by omega)

/-- For a field $K$, positive integral weights $w_i$ and any monomial order $o$ in $n$
variables, the weight of $x^u$ is $W(u)=\sum_i w_i u_i$. The pair from `orders` gives an
order by weight with ties broken by $o$, and one comparing $x^u t^i$ first by $W(u)+i$.
At equal totals the smaller exponent of $t$ gives the larger monomial, with $o$ deciding
when those exponents agree.

Source: [The Mathlib Community, *Mathlib* (Finsupp.weight_eq_sum for the weight
formula)][mathlib-v4-36-0]. -/
public theorem rules (K : Type*) [Field K] (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (o : MonomialOrder.{0, u} (Fin n)) :
    (∀ x : Fin n →₀ ℕ, Finsupp.weight w x = ∑ i, w i * x i) ∧
    ∃ a : MonomialOrder.{0, u} (Fin n), ∃ b : MonomialOrder.{0, u} (Option (Fin n)),
      (∀ x y, a.toSyn x < a.toSyn y ↔ Finsupp.weight w x < Finsupp.weight w y ∨
        Finsupp.weight w x = Finsupp.weight w y ∧ o.toSyn x < o.toSyn y) ∧
      (∀ x y, b.toSyn x < b.toSyn y ↔
        Finsupp.weight w x.some + x none < Finsupp.weight w y.some + y none ∨
        Finsupp.weight w x.some + x none = Finsupp.weight w y.some + y none ∧
        (y none < x none ∨ x none = y none ∧ o.toSyn x.some < o.toSyn y.some)) := by
  obtain ⟨⟨a, b⟩, h⟩ := orders K w hw o
  exact ⟨fun x ↦ by simp [Finsupp.weight_eq_sum, mul_comm], a, b, h⟩

end HomogenizingOrder
