/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Sharp coefficient energy loss for quartics with quadratic cofactors -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def box : Finset (ℤ × ℤ × ℤ × ℤ) :=
  ({-1, 1} : Finset ℤ) ×ˢ (Icc (-2 : ℤ) 2 ×ˢ (Icc (-2 : ℤ) 2 ×ˢ Icc (-2 : ℤ) 2))

private def raw (g : (ℤ × ℤ × ℤ × ℤ)) : ℤ :=
  let (h, a, b, c) := g;
  h ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 + 1

private def prodE (g : (ℤ × ℤ × ℤ × ℤ)) (u v : ℤ) : ℤ :=
  let (h, a, b, c) := g;
  (h * v) ^ 2 + (h * u + a * v) ^ 2 + (h + a * u + b * v) ^ 2 + (a + b * u + c * v) ^ 2 +
        (b + c * u + v) ^ 2 +
      (c + u) ^ 2 +
    1

private def pal (g : (ℤ × ℤ × ℤ × ℤ)) : Bool :=
  decide (g.1 = 1 ∧ g.2.1 = g.2.2.2)

private def upper : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  {(1, -2, 2, -2, 1, 0), (1, -2, 2, -2, 2, 1), (1, 2, 2, 2, -2, 1), (1, 2, 2, 2, -1, 0)}

private def rest : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  {(1, -2, 2, -1, 1, 0), (1, -1, 2, -2, 1, 0), (1, 1, 2, 2, -1, 0), (1, 2, 2, 1, -1, 0)}

private abbrev G :=
  ℤ × ℤ × ℤ × ℤ

private def ok (g : G) (u v : ℤ) : Prop :=
  let z := (g.1, g.2.1, g.2.2.1, g.2.2.2, u, v);
  2 * raw g ≤ 7 * prodE g u v ∧
    (2 * raw g = 7 * prodE g u v ↔ z ∈ upper) ∧
      (pal g = false →
        4 * raw g ≤ 11 * prodE g u v ∧ (4 * raw g = 11 * prodE g u v ↔ z ∈ rest))

private def flag (g : G) (u v : ℤ) : Bool :=
  let z := (g.1, g.2.1, g.2.2.1, g.2.2.2, u, v);
  decide (2 * raw g ≤ 7 * prodE g u v) &&
      (decide (2 * raw g = 7 * prodE g u v) == decide (z ∈ upper)) &&
    (pal g ||
      (decide (4 * raw g ≤ 11 * prodE g u v) &&
        (decide (4 * raw g = 11 * prodE g u v) == decide (z ∈ rest))))

private theorem flagOK (g : G) (u v : ℤ) (h : flag g u v = true) : ok g u v := by
  unfold flag at h; unfold ok; dsimp only at *; cases hp : pal g <;> simp [hp] at * <;> tauto

private def packed (i : Fin 11) (j : Fin 7) (g : G) : Prop :=
  flag g ((i.val : ℤ) - 5) ((j.val : ℤ) - 3) = true

private instance dPacked (i : Fin 11) (j : Fin 7) (g : G) : Decidable (packed i j g) := by
  unfold packed; infer_instance

private def small (u v : ℤ) : Prop :=
  -5 ≤ u ∧ u ≤ 5 ∧ -3 ≤ v ∧ v ≤ 3

private theorem restrictC (g : G) (h : g ∈ box) (u v : ℤ) (e : prodE g u v ≤ raw g) :
    small u v := by
  have z : ∀ g ∈ box, raw g ≤ 14 ∧ -2 ≤ g.2.2.2 ∧ g.2.2.2 ≤ 2 ∧ (g.1 = 1 ∨ g.1 = -1) := by
    decide +kernel
  obtain ⟨le, cl, ch, hh⟩ := z g h
  have hv : g.1 ^ 2 * v ^ 2 ≤ prodE g u v := by
    unfold prodE; dsimp only
    nlinarith only [sq_nonneg (g.1 * u + g.2.1 * v),
      sq_nonneg (g.1 + g.2.1 * u + g.2.2.1 * v),
      sq_nonneg (g.2.1 + g.2.2.1 * u + g.2.2.2 * v), sq_nonneg (g.2.2.1 + g.2.2.2 * u + v),
      sq_nonneg (g.2.2.2 + u)]
  have hu : (g.2.2.2 + u) ^ 2 ≤ prodE g u v := by
    unfold prodE; dsimp only
    nlinarith only [sq_nonneg (g.1 * v), sq_nonneg (g.1 * u + g.2.1 * v),
      sq_nonneg (g.1 + g.2.1 * u + g.2.2.1 * v),
      sq_nonneg (g.2.1 + g.2.2.1 * u + g.2.2.2 * v), sq_nonneg (g.2.2.1 + g.2.2.2 * u + v)]
  have sq (x : ℤ) (hx : x ^ 2 ≤ 14) : -3 ≤ x ∧ x ≤ 3 := by
    constructor <;> by_contra! bad <;> nlinarith
  have ve : v ^ 2 ≤ 14 := by rcases hh with hh | hh <;> rw [hh] at hv <;> nlinarith
  have aa := sq v ve; have bb := sq (g.2.2.2 + u) (by omega); unfold small; omega

private theorem f0 : ∀ v : Fin 7, ∀ g ∈ box, packed 0 v g := by decide +kernel

private theorem f1 : ∀ v : Fin 7, ∀ g ∈ box, packed 1 v g := by decide +kernel

private theorem f2 : ∀ v : Fin 7, ∀ g ∈ box, packed 2 v g := by decide +kernel

private theorem f3 : ∀ v : Fin 7, ∀ g ∈ box, packed 3 v g := by decide +kernel

private theorem f4 : ∀ v : Fin 7, ∀ g ∈ box, packed 4 v g := by decide +kernel

private theorem f5 : ∀ v : Fin 7, ∀ g ∈ box, packed 5 v g := by decide +kernel

private theorem f6 : ∀ v : Fin 7, ∀ g ∈ box, packed 6 v g := by decide +kernel

private theorem f7 : ∀ v : Fin 7, ∀ g ∈ box, packed 7 v g := by decide +kernel

private theorem f8 : ∀ v : Fin 7, ∀ g ∈ box, packed 8 v g := by decide +kernel

private theorem f9 : ∀ v : Fin 7, ∀ g ∈ box, packed 9 v g := by decide +kernel

private theorem f10 : ∀ v : Fin 7, ∀ g ∈ box, packed 10 v g := by decide +kernel

private theorem casesOK (i : Fin 11) (j : Fin 7) (g : G) (h : g ∈ box) : packed i j g := by
  fin_cases i
  · exact f0 _ _ h
  · exact f1 _ _ h
  · exact f2 _ _ h
  · exact f3 _ _ h
  · exact f4 _ _ h
  · exact f5 _ _ h
  · exact f6 _ _ h
  · exact f7 _ _ h
  · exact f8 _ _ h
  · exact f9 _ _ h
  · exact f10 _ _ h

private theorem allOK (g : G) (hg : g ∈ box) (u v : ℤ) : ok g u v := by
  by_cases s : small u v
  · obtain ⟨lo, hi, low, high⟩ := s
    let i : Fin 11 := ⟨(u + 5).toNat, by omega⟩; let j : Fin 7 := ⟨(v + 3).toNat, by omega⟩
    have eu : (i.val : ℤ) - 5 = u := by dsimp [i]; omega
    have ev : (j.val : ℤ) - 3 = v := by dsimp [j]; omega
    have t := casesOK i j g hg
    unfold packed at t
    rw [eu, ev] at t; exact flagOK _ _ _ t
  · have gt : raw g < prodE g u v := by by_contra! h; exact s (restrictC g hg u v h)
    have pos : 0 < raw g := by unfold raw; dsimp only; positivity
    let z := (g.1, g.2.1, g.2.2.1, g.2.2.2, u, v)
    have no (h : z ∈ upper ∨ z ∈ rest) : False := by
      have test : ∀ z ∈ upper ∪ rest, small z.2.2.2.2.1 z.2.2.2.2.2 := by
        unfold small
        decide +kernel
      exact s (test z (mem_union.mpr h))
    change _ ∧ (_ ↔ z ∈ upper) ∧ (pal g = false → _ ∧ (_ ↔ z ∈ rest));
    refine
      ⟨by omega, ⟨by omega, fun h ↦ False.elim (no (Or.inl h))⟩, fun _ ↦
        ⟨by omega, ⟨by omega, fun h ↦ False.elim (no (Or.inr h))⟩⟩⟩

private def can (g : G) : Bool :=
  decide (∃ i : Fin 11, ∃ j : Fin 7, prodE g ((i.val : ℤ) - 5) ((j.val : ℤ) - 3) < raw g)

private theorem canOK (g : G) (hg : g ∈ box) :
    (∃ u v : ℤ, prodE g u v < raw g) ↔ can g = true := by
  unfold can; rw [decide_eq_true_eq]; constructor
  · rintro ⟨u, v, h⟩; obtain ⟨a, b, c, d⟩ := restrictC g hg u v h.le;
    let i : Fin 11 := ⟨(u + 5).toNat, by omega⟩; let j : Fin 7 := ⟨(v + 3).toNat, by omega⟩
    refine ⟨i, j, ?_⟩; have eu : (i.val : ℤ) - 5 = u := by dsimp [i]; omega
    have ev : (j.val : ℤ) - 3 = v := by dsimp [j]; omega
    rwa [eu, ev]
  · rintro ⟨u, v, h⟩; exact ⟨_, _, h⟩

open Classical in
/-- **Sharp coefficient energy loss for quartics with quadratic cofactors**

For $g=h+aX+bX^2+cX^3+X^4$, take $h=\pm1$ and $|a|,|b|,|c|\le2$. Write $E$ for the
sum of squared coefficients. For every monic integral quadratic $q=X^2+uX+v$, the sharp
upper bound on $E(g)/E(gq)$ is $7/2$. With $(h,a,b,c)=(1,-2,2,-2)$ equality occurs for
$(u,v)=(1,0),(2,1)$; with $(1,2,2,2)$ it occurs for $(-2,1),(-1,0)$.

Outside the subclass $h=1,a=c$, the sharp bound is $11/4$. For $(h,a,b,c)$ equal to
$(1,-2,2,-1)$ or $(1,-1,2,-2)$ take $(u,v)=(1,0)$; for $(1,1,2,2)$ or $(1,2,2,1)$
take $(-1,0)$. These are all equality cases. Exactly 84 of the 250 quartics allow a strict
energy decrease, including 72 outside the subclass. No bound on $u,v$ is assumed.

Source: Andrew Granville, [Computation at the Heart of Mathematics: Celebrating the Work of David Boyd](https://dms.umontreal.ca/~andrew/PDF/boyd.pdf#page=3),
preprint, to appear in the PIMS Magazine, Vol 9.1, Summer 2005, p. 3, the paragraph on the
coefficient norm of a polynomial factor. The two sharp constants and the equality cases in this
family are derived here. -/
public theorem sharp_coefficient_energy_loss_for_quartics_with_quadratic_cofactors :
    let box : Finset (ℤ × ℤ × ℤ × ℤ) :=
      ({-1, 1} : Finset ℤ) ×ˢ (Icc (-2 : ℤ) 2 ×ˢ (Icc (-2 : ℤ) 2 ×ˢ Icc (-2 : ℤ) 2))
    let raw (g : (ℤ × ℤ × ℤ × ℤ)) : ℤ :=
      let (h, a, b, c) := g;
      h ^ 2 + a ^ 2 + b ^ 2 + c ^ 2 + 1
    let prodE (g : (ℤ × ℤ × ℤ × ℤ)) (u v : ℤ) : ℤ :=
      let (h, a, b, c) := g;
      (h * v) ^ 2 + (h * u + a * v) ^ 2 + (h + a * u + b * v) ^ 2 + (a + b * u + c * v) ^ 2 +
            (b + c * u + v) ^ 2 +
          (c + u) ^ 2 +
        1
    let pal (g : (ℤ × ℤ × ℤ × ℤ)) : Bool := decide (g.1 = 1 ∧ g.2.1 = g.2.2.2)
    let upper : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
      {(1, -2, 2, -2, 1, 0), (1, -2, 2, -2, 2, 1), (1, 2, 2, 2, -2, 1), (1, 2, 2, 2, -1, 0)}
    let rest : Finset (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
      {(1, -2, 2, -1, 1, 0), (1, -1, 2, -2, 1, 0), (1, 1, 2, 2, -1, 0), (1, 2, 2, 1, -1, 0)}
    (∀ g ∈ box,
        ∀ u v : ℤ,
          let z := (g.1, g.2.1, g.2.2.1, g.2.2.2, u, v);
          2 * raw g ≤ 7 * prodE g u v ∧
            (2 * raw g = 7 * prodE g u v ↔ z ∈ upper) ∧
              (pal g = false →
                4 * raw g ≤ 11 * prodE g u v ∧ (4 * raw g = 11 * prodE g u v ↔ z ∈ rest))) ∧
      box.card = 250 ∧
        (box.filter (fun g ↦ ∃ u v : ℤ, prodE g u v < raw g)).card = 84 ∧
          (box.filter (fun g ↦ pal g = false ∧ ∃ u v : ℤ, prodE g u v < raw g)).card = 72 := by
  intro box raw prodE pal upper rest
  refine ⟨allOK, by decide +kernel, ?_, ?_⟩
  · have e :
      box.filter (fun g ↦ ∃ u v : ℤ, prodE g u v < raw g) =
        box.filter (fun g ↦ can g = true) :=
      by ext g; simp only [mem_filter]; apply and_congr_right; intro hg; exact canOK g hg
    rw [e];
    exact (by decide +kernel : (MetaMathlibExt.box.filter (fun g ↦ can g = true)).card = 84)
  · have e :
      box.filter (fun g ↦ pal g = false ∧ ∃ u v : ℤ, prodE g u v < raw g) =
        box.filter (fun g ↦ pal g = false ∧ can g = true) := by
      ext g; simp only [mem_filter]; apply and_congr_right; intro hg
      exact and_congr Iff.rfl (canOK g hg)
    rw [e];
    exact
      (by decide +kernel :
        (MetaMathlibExt.box.filter
              (fun g ↦ MetaMathlibExt.pal g = false ∧ can g = true)).card =
          72)

end MetaMathlibExt
