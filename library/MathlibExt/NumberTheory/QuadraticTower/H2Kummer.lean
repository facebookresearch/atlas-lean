/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Descent

/-!
# Square classes representing classes of two-cocycles with binary coefficients
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module groupCohomology

variable {K L : Type} [Field K] [Field L] [Algebra K L]

abbrev Bit := ZMod 2

def sign (L : Type) [Field L] (a : Bit) : Lˣ := if a = 0 then 1 else -1

theorem sign_zero : sign L 0 = 1 := by simp [sign]

private theorem sign_one : sign L 1 = -1 := by simp [sign]

theorem sign_add (a b : Bit) : sign L (a + b) = sign L a * sign L b := by
  have ht : ∀ t : Bit, t = 0 ∨ t = 1 := by decide
  rcases ht a with rfl | rfl <;> rcases ht b with rfl | rfl <;>
    simp [sign, show (1 : Bit) + 1 = 0 by decide]

private theorem sign_sub (a b : Bit) : sign L (a - b) = sign L a / sign L b := by
  rw [eq_div_iff_mul_eq', ← sign_add, sub_add_cancel]

private theorem sign_sq (a : Bit) : sign L a ^ 2 = 1 := by unfold sign; split <;> simp

theorem sign_action (g : Gal(L/K)) (a : Bit) : g • sign L a = sign L a := by
  unfold sign
  split
  · exact smul_one g
  · exact _root_.Units.ext (by change g (-1) = -1; simp)

theorem sign_inj [CharZero L] : Function.Injective (sign L) := by
  intro a b he
  have hn : (-1 : Lˣ) ≠ 1 := fun h => neg_ne_self.mpr (one_ne_zero : (1 : L) ≠ 0)
    (congrArg _root_.Units.val h)
  fin_cases a <;> fin_cases b <;> first | rfl | exact (hn he).elim | exact (hn he.symm).elim

theorem sign_of_sq {x : Lˣ} (hx : x ^ 2 = 1) : ∃ a, sign L a = x := by
  have h : (x : L) ^ 2 = 1 := congrArg _root_.Units.val hx
  rcases sq_eq_one_iff.mp h with h | h
  · exact ⟨0, sign_zero.trans (_root_.Units.ext h.symm)⟩
  · exact ⟨1, sign_one.trans (_root_.Units.ext h.symm)⟩

abbrev binary (G : Type) [Group G] := Rep.trivial Bit G Bit

abbrev Htwo (K L : Type) [Field K] [Field L] [Algebra K L] := H2 (binary Gal(L/K))

def Invariant (K : Type) [Field K] [Algebra K L] (a : Lˣ) : Prop :=
  ∀ g : Gal(L/K), act g a / a ∈ squares ⊤

theorem Invariant.div {x y : Lˣ} (hx : Invariant K x) (hy : Invariant K y) : Invariant K (x/y) := by
  intro g
  rw [map_div, div_div_div_comm]
  exact div_mem (hx g) (hy g)

theorem invariant_incl (x : Kˣ) : Invariant K (incl K L x) := by
  intro g; rw [act_incl, div_self']; exact one_mem _

def Represents (c : cocycles₂ (binary Gal(L/K))) (a : Lˣ) (b : Gal(L/K) → Lˣ) : Prop :=
  (∀ g h, sign L (c.val (g, h)) * b (g * h) = b g * (g • b h)) ∧
  (∀ g, act g a / a = b g ^ 2)

theorem Represents.invariant {c : cocycles₂ (binary Gal(L/K))} {a : Lˣ} {b : Gal(L/K) → Lˣ}
    (h : Represents c a b) : Invariant K a := by
  intro g; rw [h.2]; exact sq_mem (by trivial)

theorem Represents.twist {c : cocycles₂ (binary Gal(L/K))} {a : Lˣ} {b : Gal(L/K) → Lˣ}
    (h : Represents c a b) (x : Kˣ) : Represents c (a / incl K L x) b := by
  refine ⟨h.1, fun g => ?_⟩
  rw [map_div, act_incl, div_div_div_cancel_right, h.2]

private theorem sign_cocycle (c : cocycles₂ (binary Gal(L/K))) : IsMulCocycle₂
    (sign L ∘ c.val) := by
  intro g h j
  simp only [Function.comp_apply, sign_action, ← sign_add]
  have hc := c.prop
  rw [mem_cocycles₂_iff] at hc
  exact congrArg (sign L) (hc g h j)

private theorem square_cocycle (c : cocycles₂ (binary Gal(L/K))) {b : Gal(L/K) → Lˣ}
    (hb : ∀ g h, sign L (c.val (g, h)) * b (g * h) = b g * (g • b h)) :
    IsMulCocycle₁ (fun g => b g ^ 2) := by
  intro g h
  have he := congrArg (fun x : Lˣ => x ^ 2) (hb g h)
  dsimp only at he
  rw [mul_pow, sign_sq, one_mul, mul_pow, ← smul_pow', mul_comm] at he
  exact he

private theorem quotient_coboundary {c d : cocycles₂ (binary Gal(L/K))} {x y : Lˣ}
    {b e : Gal(L/K) → Lˣ} (hc : Represents c x b) (hd : Represents d y e)
    (z : Lˣ) (hz : z ^ 2 = x / y) (g : Gal(L/K)) :
    (b g / e g / (act g z / z)) ^ 2 = 1 := by
  rw [div_pow, div_pow, div_pow, ← map_pow, hz, map_div, div_div_div_comm (act g x),
    hc.2, hd.2, div_self']

private theorem eq_of_sq_aux {c d : cocycles₂ (binary Gal(L/K))} {x y : Lˣ}
    {b e : Gal(L/K) → Lˣ} (hc : Represents c x b) (hd : Represents d y e)
    (z : Lˣ) (f : Gal(L/K) → Bit)
    (hf : ∀ g, sign L (f g) = b g / e g / (act g z / z)) (g h : Gal(L/K)) :
    sign L (f h - f (g * h) + f g) = sign L (c.val (g, h) - d.val (g, h)) := by
  have hh : act g (sign L (f h)) = sign L (f h) := sign_action _ _
  rw [sign_add, sign_sub, ← hh, hf, hf, hf, map_div, map_div, map_div, ← act_mul, sign_sub]
  rw [show sign L (c.val (g, h)) = b g * act g (b h) / b (g * h) from
    (eq_div_iff_mul_eq'.mpr (hc.1 g h)),
      show sign L (d.val (g, h)) = e g * act g (e h) / e (g * h) from
    (eq_div_iff_mul_eq'.mpr (hd.1 g h))]
  apply _root_.Units.ext
  simp only [_root_.Units.val_div_eq_div_val, _root_.Units.val_mul]
  field_simp

theorem eq_of_sq [CharZero L] {c d : cocycles₂ (binary Gal(L/K))} {x y : Lˣ}
    {b e : Gal(L/K) → Lˣ} (hc : Represents c x b) (hd : Represents d y e)
    (hxy : x / y ∈ squares ⊤) : H2π _ c = H2π _ d := by
  obtain ⟨z, _, hz⟩ := mem_squares.mp hxy
  choose f hf using fun g => sign_of_sq (quotient_coboundary hc hd z hz g)
  apply (H2π_eq_iff _ _).mpr
  refine ⟨f, ?_⟩
  ext1 ⟨g, h⟩
  change (Rep.trivial Bit Gal(L/K) Bit).ρ g (f h) - f (g * h) + f g =
    c.val (g, h) - d.val (g, h)
  rw [Rep.trivial_ρ_apply]
  exact sign_inj (eq_of_sq_aux hc hd z f hf g h)

variable [NumberField K] [NumberField L] [IsGalois K L] [IsTotallyReal K] [IsTotallyReal L]

theorem exists_rep (hp : IsPGroup 2 Gal(L/K)) (hk : DyadicSplit K)
    (he : ∀ w : PrimeAt L, ram K w = 1) (hd : ∀ v : PrimeAt K, Dyadic v → Split L v)
    (c : cocycles₂ (binary Gal(L/K))) : ∃ a b, Represents c a b := by
  have hv (w : PrimeAt L) (p : Gal(L/K) × Gal(L/K)) : ord w ((sign L ∘ c.val) p) = 0 := by
    have hh := congrArg (ord w) (sign_sq (L := L) (c.val p))
    rw [ord_pow, ord_one] at hh
    rw [Function.comp_apply]
    omega
  obtain ⟨b, hb⟩ := descent hp hk he hd _ (sign_cocycle c) hv
  obtain ⟨a, ha⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ (square_cocycle c hb)
  exact ⟨a, b, hb, ha⟩

end NumberField.QuadraticTower.Internal
