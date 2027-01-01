/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.GroupTheory.SupersolubleCyclicSeries
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A supersoluble group of odd order without outer automorphisms

Kourovka Notebook Problem 6.20 (V. D. Mazurov) is about finite groups `G` of odd order that have a
normal series with cyclic factors: can `Out(G) = Aut(G) / Inn(G)` be trivial when `G` is not? The
main theorem of this module says that it can. The group in its proof is a semidirect product
`P ⋊ ⟨τ⟩`, where `P` is a group of order `7 ^ 6` given by an explicit multiplication law and `τ` is
an automorphism of `P` of order `3`.

Supersoluble is `IsSupersoluble` of `MathlibExt.GroupTheory.SupersolubleCyclicSeries`. The case
`G = 1` is excluded because it satisfies the other conditions trivially.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 6.20 (V. D. Mazurov) (not read;
unverified). UnsolvedMath record UM-00700367 (`KOU-6.20`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.SupersolubleOddOrderInnerAutomorphismsKourovka6Problem20Wanted

open MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted
  (IsSupersoluble)

@[expose] public section

/-- **Kourovka Problem 6.20: supersoluble groups of odd order without outer automorphisms.**
The proposition that some finite group $G \neq 1$ of odd order is supersoluble, that is, has normal
subgroups $1 = S_0 \le S_1 \le \cdots \le S_k = G$ such that every factor $S_{i+1}/S_i$ is cyclic,
and satisfies $\mathrm{Aut}(G) = \mathrm{Inn}(G)$, that is, for every automorphism $\varphi$ of $G$
there is $g \in G$ with $\varphi(x) = g x g^{-1}$ for all $x \in G$. The trivial group has both
properties and is excluded.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 6.20 (V. D. Mazurov) (not read;
unverified); resolution: B. Hartley and D. J. S. Robinson, On finite complete groups, Arch. Math. 35
(1980), 67-74, https://doi.org/10.1007/BF01235320. -/
def existsSupersolubleOddOrderAllAutomorphismsInner : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G), Nontrivial G ∧ Odd (Nat.card G) ∧ IsSupersoluble G ∧
    ∀ φ : G ≃* G, ∃ g : G, φ = MulAut.conj g

end

/-! ### The integers modulo `7` and `49` -/

/-- Reduction modulo `7`. -/
private def red : ZMod 49 →+* ZMod 7 := ZMod.castHom (by decide) (ZMod 7)

/-- The injection `v ↦ 7 v` of the integers modulo `7` into the integers modulo `49`. -/
private def seven : ZMod 7 →+ ZMod 49 where
  toFun v := 7 * (v.val : ZMod 49)
  map_zero' := by decide
  map_add' := by decide

private theorem red_seven_apply : ∀ v, red (seven v) = 0 := by decide

private theorem red_seven : red 7 = 0 := by decide

private theorem red_eighteen : red 18 = 4 := by decide

private theorem mul_seven : ∀ a v, a * seven v = seven (red a * v) := by decide +kernel

private theorem seven_injective : ∀ v w, seven v = seven w → v = w := by decide

private theorem exists_seven : ∀ a, red a = 0 → ∃ v, a = seven v := by decide +kernel

private theorem seven_mul : ∀ a, 7 * a = seven (red a) := by decide +kernel

private theorem eight_mul : ∀ a, 8 * a = a + seven (red a) := by decide +kernel

private theorem fifteen_mul : ∀ a, 15 * a = a + seven (2 * red a) := by decide +kernel

private theorem twentyone_mul : ∀ a, 21 * a = seven (3 * red a) := by decide +kernel

private theorem seven_eq_zero : (7 : ZMod 7) = 0 := by decide

private instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### The group of order `7 ^ 6` -/

/-- The underlying set of a group of order `7 ^ 6` whose multiplication is polynomial in these
coordinates. -/
@[ext] private structure P where
  x : ZMod 49
  y : ZMod 7
  u : ZMod 7
  v : ZMod 7
  w : ZMod 7
deriving DecidableEq

namespace P

/-- The integer modulo `7` for which the first coordinate of `g * h` is
`g.x + h.x + 7 * correction g h`. -/
private def correction (g h : P) : ZMod 7 :=
  3 * g.y * h.w + 3 * g.y ^ 2 * h.v + red h.x * g.y ^ 3 + 2 * red g.x * h.v +
    2 * red g.x * red h.x * g.y + red h.x ^ 2 * g.y + red g.x * h.u

private instance instMul : Mul P where
  mul g h := ⟨g.x + h.x + seven (correction g h), g.y + h.y, g.u + h.u, g.v + h.v + red h.x * g.y,
    g.w + h.w + 2 * g.y * h.v + red h.x * g.y ^ 2⟩

private instance instOne : One P := ⟨⟨0, 0, 0, 0, 0⟩⟩

private instance instInv : Inv P where
  inv g := ⟨-g.x + seven (3 * g.y * g.w - 3 * g.y ^ 2 * g.v + red g.x * g.y ^ 3 +
    2 * red g.x * g.v - red g.x ^ 2 * g.y + red g.x * g.u), -g.y, -g.u, -g.v + red g.x * g.y,
    -g.w + 2 * g.y * g.v - red g.x * g.y ^ 2⟩

section Coordinates

variable (g h : P)

private theorem mul_x : (g * h).x = g.x + h.x + seven (correction g h) := rfl
private theorem mul_y : (g * h).y = g.y + h.y := rfl
private theorem mul_u : (g * h).u = g.u + h.u := rfl
private theorem mul_v : (g * h).v = g.v + h.v + red h.x * g.y := rfl
private theorem mul_w : (g * h).w = g.w + h.w + 2 * g.y * h.v + red h.x * g.y ^ 2 := rfl
private theorem one_x : (1 : P).x = 0 := rfl
private theorem one_y : (1 : P).y = 0 := rfl
private theorem one_u : (1 : P).u = 0 := rfl
private theorem one_v : (1 : P).v = 0 := rfl
private theorem one_w : (1 : P).w = 0 := rfl
private theorem inv_x : g⁻¹.x = -g.x + seven (3 * g.y * g.w - 3 * g.y ^ 2 * g.v +
    red g.x * g.y ^ 3 + 2 * red g.x * g.v - red g.x ^ 2 * g.y + red g.x * g.u) := rfl
private theorem inv_y : g⁻¹.y = -g.y := rfl
private theorem inv_u : g⁻¹.u = -g.u := rfl
private theorem inv_v : g⁻¹.v = -g.v + red g.x * g.y := rfl
private theorem inv_w : g⁻¹.w = -g.w + 2 * g.y * g.v - red g.x * g.y ^ 2 := rfl

end Coordinates

attribute [local simp] red_seven_apply mul_x mul_y mul_u mul_v mul_w one_x one_y one_u one_v one_w
  inv_x inv_y inv_u inv_v inv_w

private instance instGroup : Group P :=
  Group.ofLeftAxioms
    (fun g h k => by
      ext
      · have key : correction g h + correction (g * h) k =
            correction h k + correction g (h * k) := by
          simp only [correction, mul_x, mul_y, mul_u, mul_v, mul_w, map_add, red_seven_apply]
          ring
        have key := congrArg seven key
        rw [map_add, map_add] at key
        rw [mul_x, mul_x, mul_x, mul_x]
        linear_combination key
      · exact add_assoc _ _ _
      · exact add_assoc _ _ _
      · simp only [mul_x, mul_y, mul_v, map_add, red_seven_apply]
        ring
      · simp only [mul_x, mul_y, mul_v, mul_w, map_add, red_seven_apply]
        ring)
    (fun g => by ext <;> simp [correction])
    (fun g => by
      ext
      · have key : (3 * g.y * g.w - 3 * g.y ^ 2 * g.v + red g.x * g.y ^ 3 + 2 * red g.x * g.v -
            red g.x ^ 2 * g.y + red g.x * g.u) + correction g⁻¹ g = 0 := by
          simp only [correction, inv_x, inv_y, map_add, map_neg, red_seven_apply]
          ring
        have key := congrArg seven key
        rw [map_add, map_zero] at key
        rw [mul_x, one_x, inv_x]
        linear_combination key
      · exact neg_add_cancel _
      · exact neg_add_cancel _
      · simp only [mul_v, inv_v, inv_y, one_v]
        ring
      · simp only [mul_w, inv_w, inv_y, one_w]
        ring)

private def equivProd : P ≃ ZMod 49 × ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7 where
  toFun g := (g.x, g.y, g.u, g.v, g.w)
  invFun a := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩

private theorem card_eq : Nat.card P = 7 ^ 6 := by
  simp [Nat.card_congr equivProd]

/-- An automorphism of `P` of order `3`, diagonal in the coordinates. -/
private def τ : MulAut P where
  toFun g := ⟨18 * g.x, 2 * g.y, g.u, g.v, 2 * g.w⟩
  invFun g := ⟨30 * g.x, 4 * g.y, g.u, g.v, 4 * g.w⟩
  left_inv g := P.ext ((by decide +kernel : ∀ a : ZMod 49, 30 * (18 * a) = a) _)
    ((by decide : ∀ v : ZMod 7, 4 * (2 * v) = v) _) rfl rfl
    ((by decide : ∀ v : ZMod 7, 4 * (2 * v) = v) _)
  right_inv g := P.ext ((by decide +kernel : ∀ a : ZMod 49, 18 * (30 * a) = a) _)
    ((by decide : ∀ v : ZMod 7, 2 * (4 * v) = v) _) rfl rfl
    ((by decide : ∀ v : ZMod 7, 2 * (4 * v) = v) _)
  map_mul' g h := by
    ext
    · simp only [mul_x, mul_add, mul_seven, red_eighteen]
      congr 2
      simp only [correction, map_mul, red_eighteen]
      linear_combination -4 * (red h.x * g.y ^ 3 + 2 * red g.x * red h.x * g.y +
        red h.x ^ 2 * g.y) * seven_eq_zero
    · exact mul_add _ _ _
    · rfl
    · simp only [mul_v, map_mul, red_eighteen]
      linear_combination -red h.x * g.y * seven_eq_zero
    · simp only [mul_w, map_mul, red_eighteen]
      linear_combination -2 * red h.x * g.y ^ 2 * seven_eq_zero

private theorem τ_apply (g : P) : τ g = ⟨18 * g.x, 2 * g.y, g.u, g.v, 2 * g.w⟩ := rfl

/-! ### Powers and generators -/

section Powers

variable (g : P) (n : ℕ)

private theorem τ_pow_apply :
    (τ ^ n) g = ⟨18 ^ n * g.x, 2 ^ n * g.y, g.u, g.v, 2 ^ n * g.w⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, τ_apply]
    ext <;> simp [pow_succ', mul_assoc]

private theorem pow_y : (g ^ n).y = n * g.y := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, add_mul]

private theorem pow_u : (g ^ n).u = n * g.u := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, add_mul]

private theorem red_pow_x : red (g ^ n).x = n * red g.x := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, add_mul]

private theorem pow_v (hg : g.y = 0) : (g ^ n).v = n * g.v := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, pow_y, hg, add_mul]

private theorem pow_w (hg : g.y = 0) : (g ^ n).w = n * g.w := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, pow_y, hg, add_mul]

private theorem mk_x_pow (a : ZMod 49) : (⟨a, 0, 0, 0, 0⟩ : P) ^ n = ⟨n * a, 0, 0, 0, 0⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext <;> simp [correction, add_mul]

private theorem pow_of_red_eq_zero (hg : red g.x = 0) :
    g ^ n = ⟨n * g.x + seven (3 * g.y * g.w * ∑ i ∈ Finset.range n, (i : ZMod 7) +
      3 * g.y ^ 2 * g.v * ∑ i ∈ Finset.range n, (i : ZMod 7) ^ 2), n * g.y, n * g.u, n * g.v,
      n * g.w + 2 * g.y * g.v * ∑ i ∈ Finset.range n, (i : ZMod 7)⟩ := by
  induction n with
  | zero => ext <;> simp
  | succ n ih =>
    have h : correction (g ^ n) g = 3 * g.y * g.w * n + 3 * g.y ^ 2 * g.v * n ^ 2 := by
      simp only [correction, pow_y, red_pow_x, hg]
      ring
    ext
    · rw [pow_succ, mul_x, h, ih, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [mul_add, map_add]
      push_cast
      ring
    · rw [pow_y]
    · rw [pow_u]
    · rw [pow_succ, mul_v, ih, hg]
      push_cast
      ring
    · rw [pow_succ, mul_w, ih, hg, Finset.sum_range_succ]
      push_cast
      ring

private theorem pow_seven_of_red_eq_zero (hg : red g.x = 0) : g ^ 7 = 1 := by
  rw [pow_of_red_eq_zero g 7 hg]
  have h₁ : ∑ i ∈ Finset.range 7, (i : ZMod 7) = 0 := by decide
  have h₂ : ∑ i ∈ Finset.range 7, (i : ZMod 7) ^ 2 = 0 := by decide
  have h₃ : 7 * g.x = 0 := by rw [seven_mul, hg, map_zero]
  ext <;> simp [h₁, h₂, h₃, seven_eq_zero]

end Powers

/-! ### Generators of `P` and relations between them -/

private def gx : P := ⟨1, 0, 0, 0, 0⟩
private def gy : P := ⟨0, 1, 0, 0, 0⟩
private def gu : P := ⟨0, 0, 1, 0, 0⟩
private def gv : P := ⟨0, 0, 0, 1, 0⟩
private def gw : P := ⟨0, 0, 0, 0, 1⟩

private theorem gy_pow (n : ℕ) : gy ^ n = ⟨0, n, 0, 0, 0⟩ := by
  rw [pow_of_red_eq_zero _ _ (map_zero _)]
  ext <;> simp [gy]

private theorem gu_pow (n : ℕ) : gu ^ n = ⟨0, 0, n, 0, 0⟩ := by
  rw [pow_of_red_eq_zero _ _ (map_zero _)]
  ext <;> simp [gu]

private theorem gv_pow (n : ℕ) : gv ^ n = ⟨0, 0, 0, n, 0⟩ := by
  rw [pow_of_red_eq_zero _ _ (map_zero _)]
  ext <;> simp [gv]

private theorem gw_pow (n : ℕ) : gw ^ n = ⟨0, 0, 0, 0, n⟩ := by
  rw [pow_of_red_eq_zero _ _ (map_zero _)]
  ext <;> simp [gw]

private theorem τ_gx : τ gx = gx ^ 18 := by
  rw [gx, mk_x_pow]
  decide

private theorem τ_gy : τ gy = gy * gy := by decide
private theorem τ_gu : τ gu = gu := by decide
private theorem τ_gv : τ gv = gv := by decide
private theorem τ_gw : τ gw = gw * gw := by decide

private theorem gx_mul_gw : gx * gw = gw * gx := by decide

private theorem gy_mul_gw : gy * gw = gw * gy * gx ^ 21 := by
  rw [gx, mk_x_pow]
  decide

private theorem gy_mul_gu : gy * gu = gu * gy := by decide

private theorem gx_mul_gu : gx * gu = gu * gx ^ 8 := by
  rw [gx, mk_x_pow]
  decide

private theorem gx_mul_gv : gx * gv = gv * gx ^ 15 := by
  rw [gx, mk_x_pow]
  decide

private theorem gy_mul_gx : gy * gx = gx * gw * gv * gy := by decide

/-- Every element of `P` is a product of powers of the five generators. -/
private theorem eq_prod_pow (g : P) :
    g = gw ^ g.w.val * gv ^ g.v.val * gu ^ g.u.val * gx ^ g.x.val * gy ^ g.y.val := by
  rw [gw_pow, gv_pow, gu_pow, gx, mk_x_pow, gy_pow]
  ext <;> simp [correction]

private theorem hom_ext {M : Type*} [Monoid M] {f f' : P →* M} (hx : f gx = f' gx)
    (hy : f gy = f' gy) (hu : f gu = f' gu) (hv : f gv = f' gv) (hw : f gw = f' gw) : f = f' := by
  ext g
  rw [eq_prod_pow g]
  simp only [map_mul, map_pow, hx, hy, hu, hv, hw]

/-! ### Endomorphisms of `P` that commute with `τ` -/

private theorem eq_of_τ_eq_self {g : P} (h : τ g = g) : ∃ p q, g = ⟨0, 0, p, q, 0⟩ :=
  ⟨g.u, g.v, P.ext ((by decide +kernel : ∀ a : ZMod 49, 18 * a = a → a = 0) _ (congrArg P.x h))
    ((by decide : ∀ v : ZMod 7, 2 * v = v → v = 0) _ (congrArg P.y h)) rfl rfl
    ((by decide : ∀ v : ZMod 7, 2 * v = v → v = 0) _ (congrArg P.w h))⟩

private theorem eq_of_τ_eq_mul_self {g : P} (h : τ g = g * g) :
    ∃ b e, g = ⟨seven (5 * b * e), b, 0, 0, e⟩ := by
  have hu : g.u = 0 := (by decide : ∀ v : ZMod 7, v = v + v → v = 0) _ (congrArg P.u h)
  have hx : 18 * g.x = g.x + g.x + seven (correction g g) := congrArg P.x h
  have hr : red g.x = 0 := by
    have := congrArg red hx
    rw [map_mul, map_add, map_add, red_seven_apply, red_eighteen] at this
    exact (by decide : ∀ v : ZMod 7, 4 * v = v + v + 0 → v = 0) _ this
  have hv : g.v = 0 := by
    have : g.v = g.v + g.v + red g.x * g.y := congrArg P.v h
    rw [hr, zero_mul] at this
    exact (by decide : ∀ v : ZMod 7, v = v + v + 0 → v = 0) _ this
  obtain ⟨a, ha⟩ := exists_seven _ hr
  refine ⟨g.y, g.w, P.ext ?_ rfl hu hv rfl⟩
  have hc : correction g g = 3 * g.y * g.w := by simp [correction, hr, hv]
  rw [ha, hc, mul_seven, red_eighteen, ← map_add, ← map_add] at hx
  rw [ha]
  congr 1
  linear_combination 4 * seven_injective _ _ hx + (g.y * g.w - a) * seven_eq_zero

private theorem eq_of_τ_eq_pow {g : P} (h : τ g = g ^ 18) : ∃ a, g = ⟨a, 0, 0, 0, 0⟩ := by
  have h₁ : ∀ v : ZMod 7, v = (18 : ℕ) * v → v = 0 := by decide
  have h₂ : ∀ v : ZMod 7, 2 * v = (18 : ℕ) * v → v = 0 := by decide
  have hy : g.y = 0 := h₂ _ (by simpa only [τ_apply, pow_y] using congrArg P.y h)
  exact ⟨g.x, P.ext rfl hy (h₁ _ (by simpa only [τ_apply, pow_u] using congrArg P.u h))
    (h₁ _ (by simpa only [τ_apply, pow_v _ _ hy] using congrArg P.v h))
    (h₂ _ (by simpa only [τ_apply, pow_w _ _ hy] using congrArg P.w h))⟩

section Endomorphism

variable {ψ : P →* P} (hψ : Function.Injective ψ)

include hψ

private theorem red_ne_zero : red (ψ gx).x ≠ 0 := by
  intro h
  have h₁ : ψ (gx ^ 7) = ψ 1 := by rw [map_pow, pow_seven_of_red_eq_zero _ h, map_one]
  have h₂ := congrArg P.x (hψ h₁)
  rw [gx, mk_x_pow] at h₂
  exact absurd h₂ (by decide)

/-- No injective endomorphism of `P` conjugates `τ` to its square. -/
private theorem not_τ_sq (hτ : ∀ g, ψ (τ g) = τ (τ (ψ g))) : False := by
  have h := congrArg (fun g => red g.x) (hτ gx)
  rw [τ_gx, map_pow] at h
  simp only [red_pow_x, τ_apply, map_mul, red_eighteen] at h
  exact red_ne_zero hψ ((by decide : ∀ v : ZMod 7, (18 : ℕ) * v = 4 * (4 * v) → v = 0) _ h)

/-- An injective endomorphism of `P` that commutes with `τ` is a power of `τ` followed by
conjugation by a fixed point of `τ`. -/
private theorem exists_eq_conj_τ_pow (hτ : ∀ g, ψ (τ g) = τ (ψ g)) :
    ∃ (h : P) (j : ℕ), τ h = h ∧ ∀ g, ψ g = h * (τ ^ j) g * h⁻¹ := by
  have ha := red_ne_zero hψ
  obtain ⟨a, hx⟩ := eq_of_τ_eq_pow (g := ψ gx) (by rw [← hτ, τ_gx, map_pow])
  obtain ⟨b, e, hy⟩ := eq_of_τ_eq_mul_self (g := ψ gy) (by rw [← hτ, τ_gy, map_mul])
  obtain ⟨p, q, hu⟩ := eq_of_τ_eq_self (g := ψ gu) (by rw [← hτ, τ_gu])
  obtain ⟨p', q', hv⟩ := eq_of_τ_eq_self (g := ψ gv) (by rw [← hτ, τ_gv])
  obtain ⟨b', e', hw⟩ := eq_of_τ_eq_mul_self (g := ψ gw) (by rw [← hτ, τ_gw, map_mul])
  replace ha : red a ≠ 0 := by rwa [hx] at ha
  -- The relations between the generators determine the coordinates of the images.
  have r₁ := congrArg ψ gx_mul_gw
  have r₂ := congrArg ψ gy_mul_gw
  have r₃ := congrArg ψ gy_mul_gu
  have r₄ := congrArg ψ gx_mul_gu
  have r₅ := congrArg ψ gx_mul_gv
  have r₆ := congrArg ψ gy_mul_gx
  simp only [map_mul, map_pow, hx, hy, hu, hv, hw, mk_x_pow] at r₁ r₂ r₃ r₄ r₅ r₆
  have hb' : b' = 0 := by
    have : red a * b' = 0 := by simpa using (congrArg P.v r₁).symm
    exact (mul_eq_zero.mp this).resolve_left ha
  subst hb'
  have e₂ : 3 * b * e' = 3 * red a := seven_injective _ _ (by
    simpa [correction, twentyone_mul] using congrArg P.x r₂)
  have e₃ : 2 * b * q = 0 := by simpa using congrArg P.w r₃
  have e₄ : 2 * red a * q + red a * p = red a := seven_injective _ _ (by
    simpa [correction, eight_mul] using congrArg P.x r₄)
  have e₅ : 2 * red a * q' + red a * p' = 2 * red a := seven_injective _ _ (by
    simpa [correction, fifteen_mul] using congrArg P.x r₅)
  have e₆ : red a * b = q' := by simpa using congrArg P.v r₆
  have hp' : p' = 0 := by simpa using (congrArg P.u r₆).symm
  have e₇ : e + red a * b ^ 2 = e' + e := by simpa using congrArg P.w r₆
  clear r₁ r₂ r₃ r₄ r₅ r₆
  subst hp'
  have h2 : (2 : ZMod 7) ≠ 0 := by decide
  obtain rfl : q' = 1 := mul_left_cancel₀ (mul_ne_zero h2 ha) (by linear_combination e₅)
  obtain rfl : q = 0 :=
    (mul_eq_zero.mp e₃).resolve_left (mul_ne_zero h2 (right_ne_zero_of_mul_eq_one e₆))
  obtain rfl : p = 1 := mul_left_cancel₀ ha (by linear_combination e₄)
  obtain rfl : b = e' := by linear_combination e₇ - b * e₆
  have ha' : red a = b ^ 2 := by linear_combination -5 * e₂ + 2 * (b ^ 2 - red a) * seven_eq_zero
  have hb : b ^ 3 = 1 := by linear_combination e₆ - b * ha'
  obtain ⟨j, hj⟩ : ∃ j : ℕ, b = 2 ^ j := by
    obtain h | h | h := (by decide :
      ∀ v : ZMod 7, v ^ 3 = 1 → v = 2 ^ 0 ∨ v = 2 ^ 1 ∨ v = 2 ^ 2) _ hb
    exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]
  obtain ⟨c, hc⟩ := exists_seven (18 ^ j - a) (by
    rw [map_sub, map_pow, (by decide : red 18 = 2 ^ 2), ← pow_mul, mul_comm, pow_mul, ← hj, ha',
      sub_self])
  -- The conjugating element is the fixed point of `τ` with the coordinates below.
  let h : P := ⟨0, 0, c * b - 2 * (3 * e * b ^ 2), 3 * e * b ^ 2, 0⟩
  have hx' : seven (2 * red a * (3 * e * b ^ 2)) +
      seven (red a * (c * b - 2 * (3 * e * b ^ 2))) = 18 ^ j - a := by
    rw [← map_add, hc]
    congr 1
    linear_combination c * e₆
  have hy₁ : seven (5 * b * e) + seven (3 * b ^ 2 * (3 * e * b ^ 2)) = 0 := by
    rw [← map_add, ← map_zero seven]
    congr 1
    linear_combination 9 * b * e * hb + 2 * b * e * seven_eq_zero
  have hy₂ : e + 2 * b * (3 * e * b ^ 2) = 0 := by
    linear_combination 6 * e * hb + e * seven_eq_zero
  have key : ψ = (MulAut.conj h * τ ^ j : MulAut P) := by
    apply hom_ext <;>
      simp only [MonoidHom.coe_ofClass, MulAut.mul_apply, MulAut.conj_apply, eq_mul_inv_iff_mul_eq,
        τ_pow_apply, hx, hy, hu, hv, hw]
    · ext <;> simp [correction, gx, h, hx']
    · ext <;> simp [correction, gy, h, hy₁, hy₂, ← hj]
    · ext <;> simp [correction, gu, h, add_comm]
    · ext <;> simp [correction, gv, h, add_comm]
    · ext <;> simp [correction, gw, h, hj]
  exact ⟨h, j, by ext <;> simp [τ_apply, h], fun g => by rw [key]; rfl⟩

end Endomorphism

/-! ### A normal series with cyclic factors -/

/-- The coordinates of `g` numbered `i` and above vanish, where the numbering starting from `0` is
`x`, `w`, `v`, `u`, then `x` modulo `7`, then `y`. -/
private def Vanish (i : ℕ) (g : P) : Prop :=
  (i < 1 → g.x = 0) ∧ (i < 2 → g.w = 0) ∧ (i < 3 → g.v = 0) ∧ (i < 4 → g.u = 0) ∧
    (i < 5 → red g.x = 0) ∧ (i < 6 → g.y = 0)

/-- Generators of `P`, in an order in which the first `i` of them generate the elements `g` with
`Vanish i g`. -/
private def gen : ℕ → P
  | 0 => ⟨7, 0, 0, 0, 0⟩
  | 1 => gw
  | 2 => gv
  | 3 => gu
  | 4 => gx
  | _ => gy

private theorem Vanish.mono {i j : ℕ} (hij : i ≤ j) {g : P} (h : Vanish i g) : Vanish j g :=
  ⟨fun hj => h.1 (by omega), fun hj => h.2.1 (by omega), fun hj => h.2.2.1 (by omega),
    fun hj => h.2.2.2.1 (by omega), fun hj => h.2.2.2.2.1 (by omega),
    fun hj => h.2.2.2.2.2 (by omega)⟩

private theorem vanish_conj_gen {j : ℕ} (hj : j < 6) (p : P) (n : ℕ) :
    Vanish (j + 1) (p * (τ ^ n) (gen j) * p⁻¹) := by
  interval_cases j <;> simp [Vanish, gen, gx, gy, gu, gv, gw, τ_pow_apply, red_seven]
  ring

private theorem mem_of_vanish {i : ℕ} {K : Subgroup P} (hK : ∀ j < i, gen j ∈ K) {g : P}
    (h : Vanish i g) : g ∈ K := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  have aux {m : ℕ} {a : P} {b : ZMod m} (h : b = 0 ∨ a ∈ K) : a ^ b.val ∈ K := by
    obtain rfl | h := h
    · simp
    · exact pow_mem h _
  rw [eq_prod_pow g]
  refine mul_mem (mul_mem (mul_mem (mul_mem (aux ((lt_or_ge i 2).imp h₂ (hK 1)))
    (aux ((lt_or_ge i 3).imp h₃ (hK 2)))) (aux ((lt_or_ge i 4).imp h₄ (hK 3)))) ?_)
    (aux ((lt_or_ge i 6).imp h₆ (hK 5)))
  obtain hi | hi := lt_or_ge i 1
  · exact aux (.inl (h₁ hi))
  obtain hi' | hi' := lt_or_ge i 5
  · obtain ⟨a, ha⟩ := exists_seven _ (h₅ hi')
    have h : gx ^ g.x.val = gen 0 ^ a.val := by
      rw [gx, gen, mk_x_pow, mk_x_pow, ha]
      congr 1
      exact (by decide : ∀ v : ZMod 7, ((seven v).val : ZMod 49) * 1 = v.val * 7) a
    rw [h]
    exact aux (.inr (hK 0 hi))
  · exact aux (.inr (hK 4 hi'))

end P

open P SemidirectProduct

/-! ### The group of order `3 * 7 ^ 6` -/

private theorem τ_pow_three : τ ^ 3 = 1 := by
  ext1 g
  rw [τ_pow_apply, (by decide : (18 : ZMod 49) ^ 3 = 1), (by decide : (2 : ZMod 7) ^ 3 = 1)]
  simp

private theorem orderOf_τ : orderOf τ = 3 :=
  orderOf_eq_prime τ_pow_three fun h => absurd (DFunLike.congr_fun h gy) (by decide)

/-- The cyclic group of order `3` generated by `τ`. -/
private abbrev T : Type := Subgroup.zpowers τ

/-- The action of `T` on `P`. -/
private def act : T →* MulAut P := (Subgroup.zpowers τ).subtype

/-- The semidirect product `P ⋊ ⟨τ⟩`, a group of order `3 * 7 ^ 6`. -/
private abbrev G : Type := P ⋊[act] T

private def t₀ : T := ⟨τ, Subgroup.mem_zpowers τ⟩

private def t : G := inr t₀

private theorem card_T : Nat.card T = 3 := by rw [Nat.card_zpowers, orderOf_τ]

private theorem card_G : Nat.card G = 7 ^ 6 * 3 := by
  rw [SemidirectProduct.card, P.card_eq, card_T]

private instance finite_G : Finite G :=
  Nat.finite_of_card_ne_zero (by rw [card_G]; decide)

private theorem exists_eq_t₀_pow (s : T) : ∃ n < 3, s = t₀ ^ n := by
  classical
  have hf : IsOfFinOrder τ := isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by decide, τ_pow_three⟩
  obtain ⟨n, hn, h⟩ := Finset.mem_image.mp (hf.mem_zpowers_iff_mem_range_orderOf.mp s.2)
  rw [orderOf_τ] at hn
  exact ⟨n, Finset.mem_range.mp hn, Subtype.ext h.symm⟩

private theorem exists_eq_inl_mul_t_pow (g : G) : ∃ p n, g = inl p * t ^ n := by
  obtain ⟨n, -, hn⟩ := exists_eq_t₀_pow g.right
  exact ⟨g.left, n, by rw [t, ← map_pow, ← hn, inl_left_mul_inr_right]⟩

private theorem inl_mul_t_pow_conj (h p : P) (n : ℕ) :
    inl h * t ^ n * inl p * (inl h * t ^ n)⁻¹ = inl (h * (τ ^ n) p * h⁻¹) := by
  have h₁ : inl ((τ ^ n) p) = t ^ n * inl p * (t ^ n)⁻¹ := by
    rw [t, ← map_pow, ← map_inv, ← inl_aut]
    rfl
  rw [map_mul, map_mul, map_inv, h₁]
  simp only [mul_inv_rev, mul_assoc]

/-- An automorphism of `G` that fixes `t` and acts on `P` as the composition of a power of `τ` and
conjugation by a fixed point of `τ` is inner. -/
private theorem eq_conj {θ : MulAut G} {ψ : P →* P} (hψ : ∀ p, θ (inl p) = inl (ψ p))
    (ht : θ t = t) {h : P} {n : ℕ} (hh : τ h = h) (hn : ∀ p, ψ p = h * (τ ^ n) p * h⁻¹) :
    θ = MulAut.conj (inl h * t ^ n) := by
  have h₁ : t * inl h = inl h * t := by
    simpa [hh, mul_inv_eq_iff_eq_mul] using inl_mul_t_pow_conj 1 h 1
  ext1 g
  obtain ⟨p, k, rfl⟩ := exists_eq_inl_mul_t_pow g
  rw [map_mul, map_mul, map_pow, map_pow, hψ, ht, hn, MulAut.conj_apply, MulAut.conj_apply,
    inl_mul_t_pow_conj]
  congr 2
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, ← mul_assoc, h₁]

/-- Every automorphism of `G` is inner. -/
private theorem exists_eq_conj (φ : MulAut G) : ∃ g : G, φ = MulAut.conj g := by
  have hT : Nat.card (inr : T →* G).range = 3 ^ (Nat.card G).factorization 3 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective inr_injective).toEquiv, card_T, card_G,
      Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide), Nat.prime_three.factorization_self,
      zero_add, pow_one]
  -- By Sylow's theorem an inner automorphism brings the image of `T` back to `T`.
  let S : Sylow 3 G := Sylow.ofCard _ hT
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G (φ • S) S
  let θ : MulAut G := MulAut.conj g * φ
  have ht : θ t ∈ (S : Subgroup G) := by
    rw [← hg]
    exact Subgroup.smul_mem_pointwise_smul _ (MulAut.conj g) _
      (Subgroup.smul_mem_pointwise_smul _ φ _ ⟨_, rfl⟩)
  obtain ⟨s, hs⟩ : ∃ s, inr s = θ t := ht
  have hP (p : P) : (θ (inl p)).right = 1 := by
    have h₁ : rightHom (θ (inl p)) ^ 7 ^ 6 = 1 := by
      rw [← map_pow, ← map_pow, ← map_pow, ← P.card_eq, pow_card_eq_one', map_one, map_one,
        map_one]
    have h₂ : rightHom (θ (inl p)) ^ 3 = 1 := by
      rw [← card_T, pow_card_eq_one']
    simpa using pow_gcd_eq_one.mpr ⟨h₁, h₂⟩
  let ψ : P →* P :=
    { toFun p := (θ (inl p)).left
      map_one' := by simp
      map_mul' p q := by simp [hP] }
  have hψ (p : P) : θ (inl p) = inl (ψ p) := SemidirectProduct.ext rfl (hP p)
  have hinj : Function.Injective ψ := fun p q h =>
    inl_injective (θ.injective (by rw [hψ, hψ, h]))
  have hact (p : P) : ψ (τ p) = act s (ψ p) := by
    apply inl_injective (φ := act)
    have h : inl (τ p) = t * inl p * t⁻¹ := by simpa using (inl_mul_t_pow_conj 1 p 1).symm
    rw [← hψ, h, map_mul, map_mul, map_inv, hψ, ← hs, ← map_inv, inl_aut]
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, θ = MulAut.conj g₀ := by
    obtain ⟨n, hn, rfl⟩ := exists_eq_t₀_pow s
    replace hact (p : P) : ψ (τ p) = (τ ^ n) (ψ p) := hact p
    obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    · exact absurd (hinj (hact gy)) (by decide)
    · obtain ⟨h, j, hh, hj⟩ := exists_eq_conj_τ_pow hinj hact
      exact ⟨_, eq_conj hψ (hs.symm.trans (by rw [pow_one, t])) hh hj⟩
    · exact (not_τ_sq hinj hact).elim
  refine ⟨g⁻¹ * g₀, ?_⟩
  rw [map_mul, ← hg₀, map_inv]
  exact (inv_mul_cancel_left (MulAut.conj g) φ).symm

private theorem isSupersoluble : IsSupersoluble G := by
  let f (i : ℕ) : G := if i < 6 then inl (gen i) else t
  let s (i : ℕ) : Subgroup G := Subgroup.closure (f '' Set.Iio i)
  have hf {i : ℕ} (hi : i < 6) : f i = inl (gen i) := ite_eq_left hi
  have hfs {i j : ℕ} (h : j < i) : f j ∈ s i := Subgroup.subset_closure ⟨j, h, rfl⟩
  have hs {i : ℕ} (hi : i < 7) {g : P} (hg : Vanish i g) : inl g ∈ s i := by
    refine mem_of_vanish (K := (s i).comap inl) (fun j hj => ?_) hg
    rw [Subgroup.mem_comap, ← hf (by omega)]
    exact hfs hj
  have hle (i : ℕ) : s i ≤ s (i + 1) :=
    Subgroup.closure_mono (Set.image_mono (Set.Iio_subset_Iio i.le_succ))
  refine ⟨7, s, by simp [s], ?_, fun i hi => ⟨hle i, ⟨fun g hg w => ?_⟩, f i, hfs i.lt_succ_self,
    ?_⟩⟩
  · refine (Subgroup.eq_top_iff' _).mpr fun g => ?_
    obtain ⟨p, n, rfl⟩ := exists_eq_inl_mul_t_pow g
    exact mul_mem (hle 6 (hs (by decide) (by simp [Vanish]))) (pow_mem (hfs (by decide : 6 < 7)) n)
  · obtain ⟨p, n, rfl⟩ := exists_eq_inl_mul_t_pow w
    have h : s i ≤ (s i).comap (MulAut.conj (inl p * t ^ n)).toMonoidHom := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      have hj : j < i := hj
      have h := hs hi ((vanish_conj_gen (by omega) p n).mono hj)
      rwa [← inl_mul_t_pow_conj, ← hf (by omega)] at h
    simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using h hg
  · rw [← Subgroup.closure_union, ← Set.insert_eq, ← Set.image_insert_eq,
      ← Order.Iio_succ_eq_insert, Nat.succ_eq_succ]

/-- **A supersoluble group of odd order without outer automorphisms.**
There is a finite group $G \neq 1$ of odd order that is supersoluble, that is, has normal subgroups
$1 = S_0 \le S_1 \le \cdots \le S_k = G$ such that every factor $S_{i+1}/S_i$ is cyclic, and that
satisfies $\mathrm{Aut}(G) = \mathrm{Inn}(G)$, that is, for every automorphism $\varphi$ of $G$
there is $g \in G$ with $\varphi(x) = g x g^{-1}$ for all $x \in G$. This settles Kourovka
Problem 6.20 in the affirmative; the result is credited to B. Hartley and D. J. S. Robinson (1980).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 6.20 (V. D. Mazurov) (not read;
unverified); resolution: B. Hartley and D. J. S. Robinson, On finite complete groups, Arch. Math. 35
(1980), 67-74, https://doi.org/10.1007/BF01235320. -/
public theorem existsSupersolubleOddOrderAllAutomorphismsInner_holds :
    existsSupersolubleOddOrderAllAutomorphismsInner :=
  ⟨G, inferInstance, inferInstance, Finite.one_lt_card_iff_nontrivial.mp (by rw [card_G]; decide),
    by rw [card_G]; decide, isSupersoluble, exists_eq_conj⟩

end MathlibExt.GroupTheory.SupersolubleOddOrderInnerAutomorphismsKourovka6Problem20Wanted
