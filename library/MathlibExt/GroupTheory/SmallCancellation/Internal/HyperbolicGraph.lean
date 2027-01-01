/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import MathlibExt.GroupTheory.BoundedBurnside.Hyperbolic

import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Hyperbolic spaces with natural-number distances and a group action

A `PGSpace Γ` is a geodesic pseudometric space with distances in `ℕ` and an isometric action of a
group `Γ`, such as the vertices of a connected graph with the path metric. The distance is a
pseudometric: different points may be at distance `0`, and `d x y = 0` does not say that `x = y`. A
`GSpace Γ δ` also satisfies the four-point condition of hyperbolicity with constant `δ`, with the
normalisation of `MathlibExt.Topology.MetricSpace.GromovHyperbolic`, which treats real distances.
Many distance estimates here reduce to linear arithmetic. A point `p` is between `x` and `y` when
`d(x, p) + d(p, y) = d(x, y)`; this is the sense of lying on a geodesic used below.

This file defines quotients by normal subgroups (`PGSpace.quot`), the division of all distances by a
positive number, rounded up (`GSpace.rescale`, `GSpace.scaled`), and the action of the quotient of
`Γ` by a normal subgroup that acts trivially (`GSpace.descend`). It proves first consequences of the
four-point condition: thin tripods, bounds for displacements along geodesics, and
`GSpace.commutator_mid`: if `d(x, y) ≥ 60 δ + 2 + 10 s`, where `s` is the sum of the displacements
of `x` and `y` under two isometries `g` and `h`, then `g h p` and `h g p` are within `32 δ` of each
other for some point `p`.

## References

* M. Gromov, *Hyperbolic groups*, in: Essays in Group Theory, MSRI Publ. 8, Springer (1987)
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.SmallCancellation.Internal

/-- A geodesic `ℕ`-valued pseudometric space with an isometric action of `Γ`. The vertices of a
connected graph, with the path metric and an action by graph automorphisms, are an example
(`PGSpace.ofGraph`). -/
structure PGSpace (Γ : Type) [Group Γ] where
  /-- The points. -/
  V : Type
  /-- The distance. Different points may be at distance `0`. -/
  d : V → V → ℕ
  /-- The action. -/
  act : Γ → V → V
  d_self : ∀ x, d x x = 0
  d_comm : ∀ x y, d x y = d y x
  d_tri : ∀ x y w, d x w ≤ d x y + d y w
  d_geod : ∀ x y, ∀ k ≤ d x y, ∃ p, d x p = k ∧ d p y = d x y - k
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  act_iso : ∀ g x y, d (act g x) (act g y) = d x y

/-- A `PGSpace` that satisfies the four-point condition of hyperbolicity with constant `δ`. -/
structure GSpace (Γ : Type) [Group Γ] (δ : ℕ) extends PGSpace Γ where
  hyp : ∀ x y u v, d x y + d u v ≤ max (d x u + d y v) (d x v + d y u) + 2 * δ

variable {Γ : Type} [Group Γ]

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)

-- The distance, with values in `ℝ`, is hyperbolic in the sense of `BoundedBurnside.Hyp`, whose
-- constant is the additive error of the four-point inequality, here `2 δ`.
theorem toHyp : BoundedBurnside.Hyp (fun x y : S.V => (S.d x y : ℝ)) (2 * (δ : ℝ)) where
  self a := by simp [S.d_self]
  symm a b := by rw [S.d_comm]
  tri a b c := by exact_mod_cast S.d_tri a b c
  four a b c e := by
    have h := S.hyp a c b e
    rw [S.d_comm c b, add_comm (S.d a e), ← max_add_add_right, le_max_iff] at h
    exact_mod_cast h

/-- **Long segments are translated**: let `q` have excess at most `e` over the geodesics from `x` to
`y`, and let `2 d(x, g x) + e + 2 δ < 2 d(x, q)`, `2 d(y, g y) + e + 2 δ < 2 d(q, y)` and
`d(x, g x) + d(y, g y) ≤ 2 d(x, y)`. Then `g q` has excess at most `e + 6 δ` over these geodesics,
and `d(x, g q) - d(x, q)` equals `d(x, g y) - d(x, y)` up to `e + 4 δ`. -/
theorem shift (x y q : S.V) (g : Γ) (e : ℕ) (hq : S.d x q + S.d q y ≤ S.d x y + e)
    (h1 : 2 * S.d x (S.act g x) + e + 2 * δ < 2 * S.d x q)
    (h2 : 2 * S.d y (S.act g y) + e + 2 * δ < 2 * S.d q y)
    (h3 : S.d x (S.act g x) + S.d y (S.act g y) ≤ 2 * S.d x y) :
    S.d x (S.act g q) + S.d (S.act g q) y ≤ S.d x y + e + 6 * δ ∧
    S.d x (S.act g q) + S.d x y ≤ S.d x q + S.d x (S.act g y) + 2 * δ ∧
    S.d x q + S.d x (S.act g y) ≤ S.d x (S.act g q) + S.d x y + e + 4 * δ := by
  have a1 := S.hyp x (S.act g q) (S.act g x) (S.act g y)
  have a2 := S.hyp y (S.act g q) (S.act g x) (S.act g y)
  have a3 := S.hyp x (S.act g y) (S.act g x) y
  have c1 := S.act_iso g x y
  have c2 := S.act_iso g x q
  have c3 := S.act_iso g q y
  have b1 := S.d_tri x (S.act g x) (S.act g q)
  have b1' := S.d_tri (S.act g x) x (S.act g q)
  have b2 := S.d_tri y (S.act g y) (S.act g q)
  have b2' := S.d_tri (S.act g y) y (S.act g q)
  have t1 := S.d_tri x (S.act g q) y
  have e1 := S.d_comm (S.act g x) x
  have e2 := S.d_comm (S.act g y) y
  have e3 := S.d_comm (S.act g q) (S.act g x)
  have e4 := S.d_comm (S.act g q) y
  have e5 := S.d_comm (S.act g y) (S.act g q)
  have e6 := S.d_comm (S.act g x) y
  have e7 := S.d_comm (S.act g y) (S.act g x)
  have t2 := S.d_tri x q y
  simp only [max_def] at a1 a2 a3
  split_ifs at a1 a2 a3 <;> omega

/-- If `d(x, y) ≥ 60 δ + 2 + 10 s`, where `s` is the sum of the displacements of `x` and `y` under
`g` and `h`, then `g h p` and `h g p` are within `32 δ` of each other for some point `p`. -/
theorem commutator_mid (x y : S.V) (g h : Γ) (hD : 60 * δ + 2 + 10 * (S.d x (S.act g x) +
      S.d y (S.act g y) + S.d x (S.act h x) + S.d y (S.act h y)) ≤ S.d x y) :
    ∃ p, S.d (S.act g (S.act h p)) (S.act h (S.act g p)) ≤ 32 * δ := by
  obtain ⟨p, p1, p2⟩ := S.d_geod x y (S.d x y / 2) (Nat.div_le_self _ _)
  refine ⟨p, ?_⟩
  obtain ⟨g1, g2, g3⟩ := S.shift x y p g 0 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨h1, h2, h3⟩ := S.shift x y p h 0 (by omega) (by omega) (by omega) (by omega)
  have tg := S.d_tri x (S.act g x) (S.act g y)
  have tg' := S.d_tri (S.act g x) x (S.act g y)
  have th := S.d_tri x (S.act h x) (S.act h y)
  have th' := S.d_tri (S.act h x) x (S.act h y)
  have cg := S.act_iso g x y
  have ch := S.act_iso h x y
  have sg := S.d_comm (S.act g x) x
  have sh := S.d_comm (S.act h x) x
  have tp := S.d_tri x (S.act h p) y
  have tp' := S.d_tri x (S.act g p) y
  obtain ⟨u1, u2, u3⟩ := S.shift x y (S.act h p) g (6 * δ) (by omega) (by omega) (by omega)
    (by omega)
  obtain ⟨v1, v2, v3⟩ := S.shift x y (S.act g p) h (6 * δ) (by omega) (by omega) (by omega)
    (by omega)
  have f := S.hyp x y (S.act g (S.act h p)) (S.act h (S.act g p))
  have s1 := S.d_comm (S.act h (S.act g p)) y
  have s2 := S.d_comm (S.act g (S.act h p)) y
  have w1 := S.d_tri x (S.act g (S.act h p)) y
  have w2 := S.d_tri x (S.act h (S.act g p)) y
  simp only [max_def] at f
  split_ifs at f <;> omega

end GSpace

/-- For `M > 0`, the ceiling quotient satisfies `a ≤ M (a ⌈/⌉ M) < a + M`. -/
theorem ceilDiv_spec {a M : ℕ} (hM : 0 < M) : a ≤ M * (a ⌈/⌉ M) ∧ M * (a ⌈/⌉ M) < a + M := by
  refine ⟨le_smul_ceilDiv hM, ?_⟩
  have := Nat.mul_div_le (a + M - 1) M
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega

/-- Ceiling division by a positive number is subadditive. -/
private theorem ceilDiv_add_le {a b M : ℕ} (hM : 0 < M) :
    ((a + b) ⌈/⌉ M) ≤ (a ⌈/⌉ M) + (b ⌈/⌉ M) := by
  have ha := ceilDiv_spec (a := a) hM
  have hb := ceilDiv_spec (a := b) hM
  have hab := ceilDiv_spec (a := a + b) hM
  by_contra hc
  have hc' : (a ⌈/⌉ M) + (b ⌈/⌉ M) + 1 ≤ ((a + b) ⌈/⌉ M) := by omega
  have : M * ((a ⌈/⌉ M) + (b ⌈/⌉ M) + 1) ≤ M * ((a + b) ⌈/⌉ M) := Nat.mul_le_mul_left _ hc'
  nlinarith

/-- For `M > 0` and `k M ≤ a`, subtracting `k M` from `a` lowers its ceiling quotient by `k`. -/
private theorem ceilDiv_sub_mul {a k M : ℕ} (hM : 0 < M) (h : k * M ≤ a) :
    ((a - k * M) ⌈/⌉ M) = (a ⌈/⌉ M) - k := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, Nat.ceilDiv_eq_add_pred_div, Nat.ceilDiv_eq_add_pred_div,
    show k * M + b + M - 1 = (b + M - 1) + k * M by omega, Nat.add_mul_div_right _ _ hM,
    Nat.add_sub_cancel]

/-- The space with the distance `⌈d / M⌉`, for `M > 0`. It satisfies the four-point condition with
constant `⌈δ / M⌉ + 1`. -/
def GSpace.rescale {δ : ℕ} (S : GSpace Γ δ) (M : ℕ) (hM : 0 < M) :
    GSpace Γ ((δ ⌈/⌉ M) + 1) where
  V := S.V
  d x y := (S.d x y ⌈/⌉ M)
  act := S.act
  d_self x := by simp only [S.d_self]; exact zero_ceilDiv M
  d_comm x y := by rw [S.d_comm]
  d_tri x y w := by
    exact le_trans ((gc_mul_ceilDiv hM).monotone_l (S.d_tri x y w)) (ceilDiv_add_le hM)
  d_geod x y k hk := by
    by_cases hkM : k * M ≤ S.d x y
    · obtain ⟨p, hp1, hp2⟩ := S.d_geod x y (k * M) hkM
      refine ⟨p, ?_, ?_⟩
      · rw [hp1, mul_comm]; exact smul_ceilDiv hM k
      · rw [hp2, ceilDiv_sub_mul hM hkM]
    · have hs := ceilDiv_spec (a := S.d x y) hM
      have h3 : M * (S.d x y ⌈/⌉ M) < M * (k + 1) := by nlinarith [hs.2]
      have h4 := Nat.lt_of_mul_lt_mul_left h3
      have hck : (S.d x y ⌈/⌉ M) = k := le_antisymm (by omega) hk
      refine ⟨y, hck, ?_⟩
      simp only [S.d_self, zero_ceilDiv]; omega
  hyp x y u v := by
    have h := S.hyp x y u v
    have s1 := ceilDiv_spec (a := S.d x y) hM
    have s2 := ceilDiv_spec (a := S.d u v) hM
    have s3 := ceilDiv_spec (a := S.d x u) hM
    have s4 := ceilDiv_spec (a := S.d y v) hM
    have s5 := ceilDiv_spec (a := S.d x v) hM
    have s6 := ceilDiv_spec (a := S.d y u) hM
    have s7 := ceilDiv_spec (a := δ) hM
    apply Nat.le_of_mul_le_mul_left _ hM
    simp only [max_def] at h ⊢
    split_ifs at h ⊢ <;> nlinarith
  act_one := S.act_one
  act_mul := S.act_mul
  act_iso g x y := by rw [S.act_iso]

private theorem GSpace.rescale_d {δ : ℕ} (S : GSpace Γ δ) (M : ℕ) (hM : 0 < M) (x y : S.V) :
    (S.rescale M hM).d x y = (S.d x y ⌈/⌉ M) := rfl

/-- The same space with a hyperbolicity constant `δ₂ ≥ δ₁`. -/
def GSpace.mono {δ₁ δ₂ : ℕ} (S : GSpace Γ δ₁) (h : δ₁ ≤ δ₂) : GSpace Γ δ₂ :=
  { S with hyp := fun x y u v => le_trans (S.hyp x y u v) (by omega) }

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)

/-- Rescaling by `M > 0` keeps exactly the pairs of points at distance `0`. -/
theorem rescale_d_eq_zero (M : ℕ) (hM : 0 < M) (x y : S.V) :
    (S.rescale M hM).d x y = 0 ↔ S.d x y = 0 := by
  rw [rescale_d]
  simpa using ceilDiv_le_iff_le_mul (b := S.d x y) (c := 0) hM

/-- For `M > 0`, if `k ≤ ρ d(x₀, gᵏ x₀)` for every `k : ℕ`, the distance rescaled by `M` satisfies
the same bound with constant `ρ M`. -/
theorem rescale_gap (M : ℕ) (hM : 0 < M) (ρ : ℕ) (x₀ : S.V) (g : Γ)
    (h : ∀ k : ℕ, k ≤ ρ * S.d x₀ (S.act (g ^ k) x₀)) :
    ∀ k : ℕ, k ≤ (ρ * M) * (S.rescale M hM).d x₀ ((S.rescale M hM).act (g ^ k) x₀) := by
  intro k
  have h1 := h k
  have h2 := (ceilDiv_spec (a := S.d x₀ (S.act (g ^ k) x₀)) hM).1
  change k ≤ ρ * M * (S.d x₀ (S.act (g ^ k) x₀) ⌈/⌉ M)
  calc k ≤ ρ * S.d x₀ (S.act (g ^ k) x₀) := h1
    _ ≤ ρ * (M * (S.d x₀ (S.act (g ^ k) x₀) ⌈/⌉ M)) := Nat.mul_le_mul_left _ h2
    _ = ρ * M * (S.d x₀ (S.act (g ^ k) x₀) ⌈/⌉ M) := by ring

/-- For `M > 0`, if `(⌈Db / M⌉ + 1) + C (⌈a / M⌉ + ⌈b / M⌉ + ⌈e / M⌉ + ⌈f / M⌉) ≤ ⌈t / M⌉`, then
`Db + C (a + b + e + f) ≤ t`. -/
theorem rescale_overlap (M : ℕ) (hM : 0 < M) (Db C : ℕ) (a b e f t : ℕ)
    (h : ((Db ⌈/⌉ M) + 1) + C * ((a ⌈/⌉ M) + (b ⌈/⌉ M) + (e ⌈/⌉ M) + (f ⌈/⌉ M)) ≤ (t ⌈/⌉ M)) :
    Db + C * (a + b + e + f) ≤ t := by
  have sa := ceilDiv_spec (a := a) hM
  have sb := ceilDiv_spec (a := b) hM
  have se := ceilDiv_spec (a := e) hM
  have sf := ceilDiv_spec (a := f) hM
  have st := ceilDiv_spec (a := t) hM
  have sD := ceilDiv_spec (a := Db) hM
  have hm := Nat.mul_le_mul_left M h
  nlinarith

/-- For `M > 0`, if `t ≤ Db + C (a + b)`, then
`⌈t / M⌉ ≤ (⌈Db / M⌉ + 1) + C (⌈a / M⌉ + ⌈b / M⌉)`. -/
theorem rescale_rot (M : ℕ) (hM : 0 < M) (Db C : ℕ) (a b t : ℕ)
    (h : t ≤ Db + C * (a + b)) : (t ⌈/⌉ M) ≤ ((Db ⌈/⌉ M) + 1) + C * ((a ⌈/⌉ M) + (b ⌈/⌉ M)) := by
  have sa := ceilDiv_spec (a := a) hM
  have sb := ceilDiv_spec (a := b) hM
  have st := ceilDiv_spec (a := t) hM
  have sD := ceilDiv_spec (a := Db) hM
  have ca : C * a ≤ C * (M * (a ⌈/⌉ M)) := Nat.mul_le_mul_left C sa.1
  have cb : C * b ≤ C * (M * (b ⌈/⌉ M)) := Nat.mul_le_mul_left C sb.1
  have key : M * (t ⌈/⌉ M) < M * ((Db ⌈/⌉ M) + C * ((a ⌈/⌉ M) + (b ⌈/⌉ M)) + 1) := by nlinarith
  have := Nat.lt_of_mul_lt_mul_left key
  omega

end GSpace

namespace PGSpace
variable (S : PGSpace Γ) (K : Subgroup Γ)

/-- The action of `Γ` on the points, as a `MulAction` of Mathlib. -/
abbrev mulAction : MulAction Γ S.V where
  smul := S.act
  one_smul := S.act_one
  mul_smul := S.act_mul

/-- The relation of lying in one `K`-orbit: this is `MulAction.orbitRel` for the action on the
points. -/
def orbSetoid : Setoid S.V :=
  letI := S.mulAction
  MulAction.orbitRel K S.V

/-- The distance between the `K`-orbits of `u` and `v`: the least distance from `u` to a point `k v`
with `k ∈ K`. -/
noncomputable def dmin (u v : S.V) : ℕ := by
  classical
  exact Nat.find (⟨S.d u v, 1, K.one_mem, by rw [S.act_one]⟩ :
    ∃ m, ∃ k ∈ K, S.d u (S.act k v) = m)

/-- The distance between two orbits is attained. -/
theorem dmin_spec (u v : S.V) : ∃ k ∈ K, S.d u (S.act k v) = S.dmin K u v := by
  classical
  unfold dmin
  exact Nat.find_spec (⟨S.d u v, 1, K.one_mem, by rw [S.act_one]⟩ :
    ∃ m, ∃ k ∈ K, S.d u (S.act k v) = m)

/-- The distance between two orbits is at most the distance from `u` to `k v`, for every `k ∈ K`. -/
theorem dmin_le (u v : S.V) {k : Γ} (hk : k ∈ K) : S.dmin K u v ≤ S.d u (S.act k v) := by
  classical
  unfold dmin
  exact Nat.find_min' _ ⟨k, hk, rfl⟩

/-- The distance between two orbits does not depend on the points chosen in them. -/
theorem dmin_inv (u v : S.V) {k₁ k₂ : Γ} (h₁ : k₁ ∈ K) (h₂ : k₂ ∈ K) :
    S.dmin K (S.act k₁ u) (S.act k₂ v) = S.dmin K u v := by
  apply le_antisymm
  · obtain ⟨k, hk, e⟩ := S.dmin_spec K u v
    have := S.dmin_le K (S.act k₁ u) (S.act k₂ v) (k := k₁ * k * k₂⁻¹)
      (K.mul_mem (K.mul_mem h₁ hk) (K.inv_mem h₂))
    rw [← S.act_mul, show k₁ * k * k₂⁻¹ * k₂ = k₁ * k by group, S.act_mul, S.act_iso, e] at this
    exact this
  · obtain ⟨k, hk, e⟩ := S.dmin_spec K (S.act k₁ u) (S.act k₂ v)
    have h1 := S.dmin_le K u v (k := k₁⁻¹ * k * k₂) (K.mul_mem (K.mul_mem (K.inv_mem h₁) hk) h₂)
    have h2 : S.d u (S.act (k₁⁻¹ * k * k₂) v) = S.d (S.act k₁ u) (S.act k (S.act k₂ v)) := by
      rw [← S.act_iso k₁ u, ← S.act_mul, ← S.act_mul,
        show k₁ * (k₁⁻¹ * k * k₂) = k * k₂ by group]
    rw [h2, e] at h1
    exact h1

/-- The quotient by a normal subgroup `K`: its points are the `K`-orbits, with the distance between
orbits and the induced action. -/
noncomputable def quot (hK : K.Normal) : PGSpace Γ where
  V := Quotient (S.orbSetoid K)
  d := Quotient.lift₂ (S.dmin K) (by
    rintro _ _ u v ⟨k₁, rfl⟩ ⟨k₂, rfl⟩
    exact S.dmin_inv K u v k₁.2 k₂.2)
  act g := Quotient.map (S.act g) (by
    rintro _ v ⟨k, rfl⟩
    refine ⟨⟨g * k * g⁻¹, hK.conj_mem k k.2 g⟩, ?_⟩
    change S.act (g * k * g⁻¹) (S.act g v) = S.act g (S.act k v)
    rw [← S.act_mul, ← S.act_mul, show g * k * g⁻¹ * g = g * k by group])
  d_self := by
    rintro ⟨u⟩
    change S.dmin K u u = 0
    have := S.dmin_le K u u K.one_mem
    rw [S.act_one, S.d_self] at this
    omega
  d_comm := by
    rintro ⟨u⟩ ⟨v⟩
    change S.dmin K u v = S.dmin K v u
    apply le_antisymm
    · obtain ⟨k, hk, e⟩ := S.dmin_spec K v u
      have := S.dmin_le K u v (K.inv_mem hk)
      rw [← S.act_iso k, ← S.act_mul, mul_inv_cancel, S.act_one, S.d_comm, e] at this
      exact this
    · obtain ⟨k, hk, e⟩ := S.dmin_spec K u v
      have := S.dmin_le K v u (K.inv_mem hk)
      rw [← S.act_iso k, ← S.act_mul, mul_inv_cancel, S.act_one, S.d_comm, e] at this
      exact this
  d_tri := by
    rintro ⟨u⟩ ⟨v⟩ ⟨w⟩
    change S.dmin K u w ≤ S.dmin K u v + S.dmin K v w
    obtain ⟨k, hk, e⟩ := S.dmin_spec K u v
    obtain ⟨k', hk', e'⟩ := S.dmin_spec K v w
    have h1 := S.dmin_le K u w (K.mul_mem hk hk')
    have h2 := S.d_tri u (S.act k v) (S.act (k * k') w)
    have h3 : S.d (S.act k v) (S.act (k * k') w) = S.d v (S.act k' w) := by
      rw [S.act_mul, S.act_iso]
    omega
  d_geod := by
    rintro ⟨u⟩ ⟨v⟩ m hm
    change m ≤ S.dmin K u v at hm
    obtain ⟨k, hk, e⟩ := S.dmin_spec K u v
    obtain ⟨p, hp1, hp2⟩ := S.d_geod u (S.act k v) m (by omega)
    refine ⟨⟦p⟧, ?_, ?_⟩
    · change S.dmin K u p = m
      have a1 := S.dmin_le K u p K.one_mem
      rw [S.act_one] at a1
      have a2 := S.dmin_le K p v hk
      have a3 : S.dmin K u v ≤ S.dmin K u p + S.dmin K p v := by
        obtain ⟨k1, hk1, e1⟩ := S.dmin_spec K u p
        obtain ⟨k2, hk2, e2⟩ := S.dmin_spec K p v
        have h1 := S.dmin_le K u v (K.mul_mem hk1 hk2)
        have h2 := S.d_tri u (S.act k1 p) (S.act (k1 * k2) v)
        have h3 : S.d (S.act k1 p) (S.act (k1 * k2) v) = S.d p (S.act k2 v) := by
          rw [S.act_mul, S.act_iso]
        omega
      omega
    · change S.dmin K p v = S.dmin K u v - m
      have a1 := S.dmin_le K u p K.one_mem
      rw [S.act_one] at a1
      have a2 := S.dmin_le K p v hk
      have a3 : S.dmin K u v ≤ S.dmin K u p + S.dmin K p v := by
        obtain ⟨k1, hk1, e1⟩ := S.dmin_spec K u p
        obtain ⟨k2, hk2, e2⟩ := S.dmin_spec K p v
        have h1 := S.dmin_le K u v (K.mul_mem hk1 hk2)
        have h2 := S.d_tri u (S.act k1 p) (S.act (k1 * k2) v)
        have h3 : S.d (S.act k1 p) (S.act (k1 * k2) v) = S.d p (S.act k2 v) := by
          rw [S.act_mul, S.act_iso]
        omega
      omega
  act_one := by
    rintro ⟨u⟩
    change ⟦S.act 1 u⟧ = ⟦u⟧
    rw [S.act_one]
  act_mul := by
    rintro g h ⟨u⟩
    change ⟦S.act (g * h) u⟧ = ⟦S.act g (S.act h u)⟧
    rw [S.act_mul]
  act_iso := by
    rintro g ⟨u⟩ ⟨v⟩
    change S.dmin K (S.act g u) (S.act g v) = S.dmin K u v
    apply le_antisymm
    · obtain ⟨k, hk, e⟩ := S.dmin_spec K u v
      have := S.dmin_le K (S.act g u) (S.act g v) (hK.conj_mem k hk g)
      rw [← S.act_mul, show g * k * g⁻¹ * g = g * k by group, S.act_mul, S.act_iso, e] at this
      exact this
    · obtain ⟨k, hk, e⟩ := S.dmin_spec K (S.act g u) (S.act g v)
      have hk' : g⁻¹ * k * g ∈ K := by
        have := hK.conj_mem k hk g⁻¹; rwa [inv_inv] at this
      have := S.dmin_le K u v hk'
      rw [← S.act_iso g, ← S.act_mul, show g * (g⁻¹ * k * g) = k * g by group, S.act_mul,
        e] at this
      exact this

/-- `K` acts trivially on the quotient. -/
theorem quot_triv (hK : K.Normal) {k : Γ} (hk : k ∈ K) (x : (S.quot K hK).V) :
    (S.quot K hK).act k x = x := by
  induction x using Quotient.inductionOn with | h u =>
  exact Quotient.sound ⟨⟨k, hk⟩, rfl⟩

/-- The quotient map does not increase distances. -/
theorem quot_d_le (hK : K.Normal) (u v : S.V) :
    (S.quot K hK).d ⟦u⟧ ⟦v⟧ ≤ S.d u v := by
  change S.dmin K u v ≤ _
  have := S.dmin_le K u v K.one_mem
  rwa [S.act_one] at this

end PGSpace

/-- The vertices of a connected graph with the path metric, for an action that preserves adjacency.
Such an action is isometric by `SimpleGraph.Hom.dist_le`. -/
noncomputable def PGSpace.ofGraph {W : Type} (G : SimpleGraph W) (hG : G.Connected)
    (act : Γ → W → W) (act_one : ∀ x, act 1 x = x)
    (act_mul : ∀ g h x, act (g * h) x = act g (act h x))
    (act_adj : ∀ g x y, G.Adj x y → G.Adj (act g x) (act g y)) : PGSpace Γ where
  V := W
  d := G.dist
  act := act
  d_self _ := SimpleGraph.dist_self
  d_comm _ _ := SimpleGraph.dist_comm
  d_tri _ _ _ := hG.dist_triangle
  d_geod x y k hk := by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
    have h1 := SimpleGraph.dist_le (p.take k)
    have h2 := SimpleGraph.dist_le (p.drop k)
    rw [SimpleGraph.Walk.take_length] at h1
    rw [SimpleGraph.Walk.drop_length] at h2
    have h3 : G.dist x y ≤ G.dist x (p.getVert k) + G.dist (p.getVert k) y := hG.dist_triangle
    refine ⟨p.getVert k, ?_, ?_⟩
    · have : k ⊓ p.length = k := min_eq_left (by omega)
      omega
    · have : k ⊓ p.length = k := min_eq_left (by omega)
      omega
  act_one := act_one
  act_mul := act_mul
  act_iso g x y := by
    have hom : ∀ g' : Γ, ∀ u v : W, G.dist (act g' u) (act g' v) ≤ G.dist u v := fun g' u v =>
      SimpleGraph.Hom.dist_le ⟨act g', fun h => act_adj g' _ _ h⟩ (hG u v)
    apply le_antisymm (hom g x y)
    have := hom g⁻¹ (act g x) (act g y)
    rwa [← act_mul, ← act_mul, inv_mul_cancel, act_one, act_one] at this

/-- A space that satisfies the four-point condition, as a `GSpace`. -/
def PGSpace.toG (S : PGSpace Γ) (δ : ℕ)
    (hyp : ∀ x y u v, S.d x y + S.d u v ≤ max (S.d x u + S.d y v) (S.d x v + S.d y u) + 2 * δ) :
    GSpace Γ δ :=
  { S with hyp := hyp }

namespace GSpace
variable {δ : ℕ} (S : GSpace Γ δ)

/-- If `q` and `q'` have excess at most `e` and `e'` over the geodesics from `u` to `w`, and their
distances to `u` differ by at most `s`, then `d(q, q') ≤ s + e + e' + 2 δ`. -/
theorem close_of_between (u w q q' : S.V) (e e' s : ℕ)
    (hq : S.d u q + S.d q w ≤ S.d u w + e) (hq' : S.d u q' + S.d q' w ≤ S.d u w + e')
    (hs1 : S.d u q ≤ S.d u q' + s) (hs2 : S.d u q' ≤ S.d u q + s) :
    S.d q q' ≤ s + e + e' + 2 * δ := by
  -- a case of `BoundedBurnside.Hyp.close`
  have h := S.toHyp.close (x := u) (y := w) (a := q) (b := q') (e := (e : ℝ) + e')
    (by exact_mod_cast (show S.d u q + S.d q w ≤ S.d u w + (e + e') by omega))
    (by exact_mod_cast (show S.d u q' + S.d q' w ≤ S.d u w + (e + e') by omega))
  have hs : |(S.d u q : ℝ) - S.d u q'| ≤ s :=
    abs_sub_le_iff.mpr ⟨sub_le_iff_le_add'.mpr (by exact_mod_cast hs1),
      sub_le_iff_le_add'.mpr (by exact_mod_cast hs2)⟩
  rw [add_assoc s e e']
  exact_mod_cast h.trans (add_le_add_left (add_le_add_left hs _) _)

/-- `g⁻¹` undoes the action of `g`: this is `inv_smul_smul` for the action on the points. -/
theorem act_inv_cancel (g : Γ) (x : S.V) : S.act g⁻¹ (S.act g x) = x :=
  letI := S.mulAction
  inv_smul_smul g x

/-- `g` undoes the action of `g⁻¹`: this is `smul_inv_smul` for the action on the points. -/
theorem act_cancel_inv (g : Γ) (x : S.V) : S.act g (S.act g⁻¹ x) = x :=
  letI := S.mulAction
  smul_inv_smul g x

/-- **Thin tripods**: points at the same distance `s` from `w` on geodesics from `w` to `x` and from
`w` to `y` are within `4 δ` of each other if `2 s ≤ d(w, x) + d(w, y) - d(x, y)`. -/
theorem tripod_thin (w x y p q : S.V) (s : ℕ) (hp : S.d w p + S.d p x = S.d w x)
    (hq : S.d w q + S.d q y = S.d w y) (hps : S.d w p = s) (hqs : S.d w q = s)
    (hs : 2 * s + S.d x y ≤ S.d w x + S.d w y) : S.d p q ≤ 4 * δ := by
  have f1 := S.hyp p y x w
  have f2 := S.hyp p q y w
  have c1 := S.d_comm p w
  have c2 := S.d_comm q w
  have c3 := S.d_comm y w
  have c4 := S.d_comm p x
  have c5 := S.d_comm y x
  have c6 := S.d_comm q y
  have c7 := S.d_comm x w
  simp only [max_def] at f1 f2
  split_ifs at f1 f2 <;> omega

/-- Points on a geodesic from `w` to an intermediate point `y` of a geodesic from `w` to `x` lie on
a geodesic from `w` to `x`. -/
theorem between_trans (w y x p : S.V) (hy : S.d w y + S.d y x = S.d w x)
    (hp : S.d w p + S.d p y = S.d w y) : S.d w p + S.d p x = S.d w x := by
  have t1 := S.d_tri p y x
  have t2 := S.d_tri w p x
  omega

end GSpace

namespace GSpace
variable {δ : ℕ} {X : GSpace Γ δ}

/-- **Displacements are quasi-convex**: an element that moves both ends of a geodesic by at most `L`
moves its points by at most `3 L + 2 δ`. -/
theorem between_disp (X : GSpace Γ δ) (x y p : X.V) (g : Γ) (hp : X.d x p + X.d p y = X.d x y)
    (L : ℕ) (h1 : X.d x (X.act g x) ≤ L) (h2 : X.d y (X.act g y) ≤ L) :
    X.d p (X.act g p) ≤ 3 * L + 2 * δ := by
  -- a case of `BoundedBurnside.Hyp.convex`, which gives the bound `L + 2 δ`
  have h := X.toHyp.convex (p := x) (q := y) (p' := X.act g x) (q' := X.act g y)
    (m := p) (m' := X.act g p) (M := L) (e := 0) (by exact_mod_cast h1) (by exact_mod_cast h2)
    (by rw [X.act_iso]) (by rw [X.act_iso]) (by rw [add_zero]; exact_mod_cast hp.le)
  rw [add_zero] at h
  have h' : X.d p (X.act g p) ≤ L + 2 * δ := by exact_mod_cast h
  omega

end GSpace

/-- Every point `w` of a quotient has a lift whose distance to a given point `u` is the distance of
their classes in the quotient. -/
theorem PGSpace.quot_lift (X : PGSpace Γ) (K : Subgroup Γ) (hK : K.Normal) (u : X.V)
    (w : (X.quot K hK).V) :
    ∃ v : X.V, (Quotient.mk _ v : (X.quot K hK).V) = w ∧
      X.d u v = (X.quot K hK).d (Quotient.mk _ u) w := by
  induction w using Quotient.inductionOn with | h v => ?_
  obtain ⟨k, hk, e⟩ := X.dmin_spec K u v
  exact ⟨X.act k v, Quotient.sound ⟨⟨k, hk⟩, rfl⟩, e⟩

/-- An element moves `y` by at most `2 d(x, y)` more than it moves `x`. -/
theorem PGSpace.disp_le (X : PGSpace Γ) (g : Γ) (x y : X.V) :
    X.d y (X.act g y) ≤ 2 * X.d x y + X.d x (X.act g x) := by
  have t1 := X.d_tri y x (X.act g y)
  have t2 := X.d_tri x (X.act g x) (X.act g y)
  have i := X.act_iso g x y
  have c := X.d_comm y x
  omega

/-- The distance between two orbits is at most the distance between the points. -/
theorem PGSpace.dmin_le_d (X : PGSpace Γ) (K : Subgroup Γ) (u v : X.V) :
    X.dmin K u v ≤ X.d u v := by
  have := X.dmin_le K u v K.one_mem
  rwa [X.act_one] at this

namespace GSpace
variable {δ : ℕ}

/-- The distances from `x` to `q` and to `g q` differ by at most the displacement of `x`. -/
theorem pos_shift (X : GSpace Γ δ) (x q : X.V) (g : Γ) :
    X.d x (X.act g q) ≤ X.d x q + X.d x (X.act g x) ∧
      X.d x q ≤ X.d x (X.act g q) + X.d x (X.act g x) := by
  have a1 := X.act_iso g x q
  have b1 := X.d_tri x (X.act g x) (X.act g q)
  have b2 := X.d_tri (X.act g x) x (X.act g q)
  have c := X.d_comm (X.act g x) x
  omega

/-- The distances from `q` and from `g q` to `y` differ by at most the displacement of `y`. -/
theorem pos_shift_right (X : GSpace Γ δ) (q y : X.V) (g : Γ) :
    X.d (X.act g q) y ≤ X.d q y + X.d y (X.act g y) ∧
      X.d q y ≤ X.d (X.act g q) y + X.d y (X.act g y) := by
  have h := X.pos_shift y q g
  rw [X.d_comm y (X.act g q), X.d_comm y q] at h
  exact h

/-- Elements that are congruent modulo a subgroup acting trivially act in the same way. -/
private theorem act_congr (S : GSpace Γ δ) {P : Subgroup Γ} (h : ∀ p ∈ P, ∀ x, S.act p x = x)
    {g g' : Γ} (e : g⁻¹ * g' ∈ P) (x : S.V) : S.act g x = S.act g' x := by
  rw [show g' = g * (g⁻¹ * g') by group, S.act_mul, h _ e]

/-- The same space with the action of `Γ ⧸ P`, for a normal subgroup `P` that acts trivially. -/
noncomputable def descend (S : GSpace Γ δ) (P : Subgroup Γ) [P.Normal]
    (h : ∀ p ∈ P, ∀ x, S.act p x = x) : GSpace (Γ ⧸ P) δ where
  V := S.V
  d := S.d
  act q x := S.act q.out x
  d_self := S.d_self
  d_comm := S.d_comm
  d_tri := S.d_tri
  d_geod := S.d_geod
  hyp := S.hyp
  act_one x := h _ (by
    have : ((Quotient.out (1 : Γ ⧸ P) : Γ) : Γ ⧸ P) = 1 := QuotientGroup.out_eq' _
    exact (QuotientGroup.eq_one_iff _).1 this) x
  act_mul p q x := by
    rw [← S.act_mul]
    refine S.act_congr h (QuotientGroup.eq.1 ?_) x
    rw [QuotientGroup.mk_mul]
    exact (QuotientGroup.out_eq' _).trans
      (congrArg₂ (· * ·) (QuotientGroup.out_eq' p).symm (QuotientGroup.out_eq' q).symm)
  act_iso q x y := S.act_iso _ x y

/-- The class of `g` acts as `g`. -/
theorem descend_act (S : GSpace Γ δ) (P : Subgroup Γ) [P.Normal]
    (h : ∀ p ∈ P, ∀ x, S.act p x = x) (g : Γ) (x : S.V) :
    (S.descend P h).act (g : Γ ⧸ P) x = S.act g x :=
  S.act_congr h (QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : Γ ⧸ P))) x

end GSpace

/-- The space with the distance `⌈d / lam⌉` and the same hyperbolicity constant `δ`, for `lam > 0`
and `⌈δ / lam⌉ + 1 ≤ δ`. -/
def GSpace.scaled {δ : ℕ} (S : GSpace Γ δ) (lam : ℕ) (hlam : 0 < lam) (h : (δ ⌈/⌉ lam) + 1 ≤ δ) :
    GSpace Γ δ := (S.rescale lam hlam).mono h

end MathlibExt.GroupTheory.SmallCancellation.Internal
