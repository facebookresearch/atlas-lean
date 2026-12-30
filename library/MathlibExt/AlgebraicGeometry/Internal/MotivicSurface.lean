/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicFibres
public import MathlibExt.AlgebraicGeometry.Internal.MotivicWildStep
public import MathlibExt.AlgebraicGeometry.Internal.MotivicCubicCurve

/-!
# Separation once the rational base is fixed as a subfield

Over algebraically closed `k`, take `a ≠ 0` with elliptic `model a` and nonzero `c₄,c₆`, and four
distinct branch values starting at zero. We compare the two surface equations with exponents one
and two over a common rational parameter field, without identifying the two coefficient embeddings
in advance.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Polynomial IntermediateField Elliptic WithZero

variable {k B K : Type} [Field k] [Field B] [Field K] [Algebra k B] [Algebra k K]
  {i : B →ₐ[k] K} {t u : K} {s : k[X]} {b : B}

/-- With `B` acting through `i`, the element `t` is transcendental over `B` and `t,u`
generate `K` as a field over `B`. -/
def Surface (i : B →ₐ[k] K) (t u : K) : Prop :=
  let _alg := i.toRingHom.toAlgebra
  Transcendental B t ∧ Generate B t u

/-- If `t,u` generate the field over `B`, then adjoining `u` to `B⟮t⟯` gives the whole field. -/
theorem Generate.top [Algebra B K] (h : Generate B t u) : B⟮t⟯⟮u⟯ = ⊤ := by
  let F := B⟮t⟯⟮u⟯
  have ht : t ∈ F := F.algebraMap_mem (AdjoinSimple.gen B t)
  have hu : u ∈ F := mem_adjoin_simple_self _ _
  have hh := h (F.restrictScalars B) ht hu
  apply top_unique
  intro z _
  change z ∈ F.restrictScalars B
  rw [hh]; trivial

private theorem tower (i : B →ₐ[k] K) :
    let _alg := i.toRingHom.toAlgebra
    IsScalarTower k B K := by
  intro alg
  exact IsScalarTower.of_algebraMap_eq (fun a => (i.commutes a).symm)

/-- For `Surface i t u`, `SimpleTwist s` and `b ≠ 0`, the equation `i b = s(t)^m u⁵` with `m = 1`
or `2` gives a five-term expansion. -/
private theorem Surface.expansion (h : Surface i t u) (hs : SimpleTwist s) (hb : b ≠ 0)
    {m : ℕ} (hm : m = 1 ∨ m = 2) (he : i b = aeval t s ^ m * u ^ 5) : HasExpansion i t u := by
  let alg := i.toRingHom.toAlgebra
  have hT : IsScalarTower k B K := tower i
  obtain ⟨ht, hu⟩ := h
  have he' : algebraMap B K b = aeval t (s.map (algebraMap k B)) ^ m * u ^ 5 := by
    rw [aeval_map_algebraMap]; exact he
  obtain ⟨hi, hd⟩ := twist_degree ht (hs.map (B := B)) hb hm he'
  exact has_expansion hi hu.top hd

/-- For `Surface i t u`, `SimpleTwist s` and `b ≠ 0` with `i b = s(t) u⁵`, some place trivial on
the coefficient copy gives `t` order five. -/
private theorem Surface.branch (h : Surface i t u) (hs : SimpleTwist s) (hb : b ≠ 0)
    (he : i b = aeval t s * u ^ 5) :
    ∃ v : DV K, TrivialOn k v ∧ ConstantCopy v i ∧ v t = exp (-5) := by
  let alg := i.toRingHom.toAlgebra
  have hT : IsScalarTower k B K := tower i
  obtain ⟨ht, hu⟩ := h
  have hg : Generate B t u⁻¹ := by
    intro F hf hinv
    exact hu F hf (by simpa using F.inv_mem hinv)
  have he' : (u⁻¹) ^ 5 = aeval t (C b⁻¹ * s.map (algebraMap k B)) := by
    have h₀ := (_root_.map_ne_zero i).mpr hb
    have hn : u ≠ 0 := fun h => h₀ (he.trans (by simp [h]))
    rw [map_mul, aeval_C, map_inv₀, aeval_map_algebraMap, show algebraMap B K b = i b from rfl, he]
    have hs₀ : aeval t s ≠ 0 := fun h => h₀ (he.trans (by rw [h, zero_mul]))
    field_simp
  obtain ⟨v, hv, hv'⟩ := MonicModel.branched ht hg hs.map (inv_ne_zero hb) he'
  refine ⟨v, ⟨?_⟩, hv.eq_one, hv'⟩
  intro c hc
  rw [← i.commutes]
  exact hv.eq_one _ ((_root_.map_ne_zero _).mpr hc)

private theorem nonpower [IsAlgClosed k] (hw : ∀ z, z ^ 5 ≠ b) {c : k} (hc : c ≠ 0)
    (y : B) : y ^ 5 ≠ b ^ 2 * algebraMap k B c := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 5)
  have hn : a ≠ 0 := fun h => hc (ha.symm.trans (by simp [h]))
  have hb : b ≠ 0 := fun h => hw 0 (by simp [h])
  intro h
  let z := y / algebraMap k B a
  have he : z ^ 5 = b ^ 2 := by
    unfold z
    rw [div_pow, h, ← map_pow, ha, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).mpr hc)]
  apply hw (z ^ 3 / b)
  rw [div_pow, ← pow_mul, Nat.mul_comm 3 5, pow_mul, he, div_eq_iff (pow_ne_zero _ hb)]
  ring

/-- Over algebraically closed `k`, take `Surface i t u` with `SimpleTwist s`, `i b = s(t)² u⁵` and
`b` not a fifth power in `B`. For each `c : k` with `s(c) ≠ 0`, some place trivial on `k` gives
`t-c` order one. -/
private theorem Surface.unbranched [IsAlgClosed k] (h : Surface i t u) (hs : SimpleTwist s)
    (hw : ∀ z, z ^ 5 ≠ b) (he : i b = aeval t s ^ 2 * u ^ 5) (c : k) (hc : s.eval c ≠ 0) :
    ∃ v : DV K, TrivialOn k v ∧ v (t - algebraMap k K c) = exp (-1) := by
  let alg := i.toRingHom.toAlgebra
  have hT : IsScalarTower k B K := tower i
  obtain ⟨ht, hu⟩ := h
  have hb : b ≠ 0 := fun h => hw 0 (by simp [h])
  obtain ⟨hq, hrec⟩ := second_monic he ((_root_.map_ne_zero i).mpr hb)
  let q := aeval t s * u ^ 2
  have hg : Generate B t q := by
    intro F hf hq'
    apply hu F hf
    have hs' : aeval t s ∈ F := by
      rw [← aeval_map_algebraMap B]
      induction s.map (algebraMap k B) using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact F.add_mem hp hq
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C]
        exact F.mul_mem (F.algebraMap_mem a) (pow_mem hf n)
    rw [hrec]
    exact F.div_mem (pow_mem hq' 3) (F.mul_mem hs' (F.algebraMap_mem b))
  have he' : q ^ 5 = aeval t (C (b ^ 2) * s.map (algebraMap k B)) := by
    rw [map_mul, aeval_C, map_pow, aeval_map_algebraMap, mul_comm]
    exact hq
  have hn (z : B) : z ^ 5 ≠ b ^ 2 * (s.map (algebraMap k B)).eval (algebraMap k B c) := by
    rw [← eval₂_eq_eval_map, eval₂_at_apply]
    exact nonpower hw hc z
  obtain ⟨v, hv, hv'⟩ := MonicModel.unbranched ht hg hs.map (pow_ne_zero _ hb) he' _ hn
  refine ⟨v, ⟨?_⟩, ?_⟩
  · intro d hd
    rw [IsScalarTower.algebraMap_apply k B K]
    exact hv.eq_one _ ((_root_.map_ne_zero _).mpr hd)
  · rwa [← IsScalarTower.algebraMap_apply] at hv'

/-- Over algebraically closed `k`, assume `a ≠ 0`, elliptic `model a` with nonzero `c₄,c₆`, and
four distinct values `r` starting at zero. Two surfaces in one field cannot satisfy the
exponent-one and exponent-two equations for `w a` and `four r` if their rational parameter
subfields agree. -/
theorem no_same_base [IsAlgClosed k] {a : k} (ha : a ≠ 0) (hΔ : (model a).IsElliptic)
    (h₄ : (model a).c₄ ≠ 0) (h₆ : (model a).c₆ ≠ 0) {r : Fin 4 → k}
    (hr : Function.Injective r) (hr₀ : r 0 = 0) {T U : K} {i j : CubicField a →ₐ[k] K}
    (h₁ : Surface i t u) (h₂ : Surface j T U)
    (hx : i (w a) = four r t * u ^ 5) (hy : j (w a) = four r T ^ 2 * U ^ 5)
    (hbase : k⟮T⟯ = k⟮t⟯) : False := by
  have hs := nodal_simple hr hr₀
  have hw := w_not_fifth ha hΔ
  have hw₀ : w a ≠ 0 := fun h => hw 0 (by simp [h])
  have hw' : ellipticWeight a ≠ 0 := fun h => weight_not_fifth hΔ 0 (by simp [h])
  have hx' := hx
  have hy' := hy
  rw [← aeval_nodal_four] at hx' hy'
  have he₁ := h₁.expansion hs hw₀ (m := 1) (.inl rfl) (by rw [pow_one]; exact hx')
  have he₂ := h₂.expansion hs hw₀ (m := 2) (.inr rfl) hy'
  obtain ⟨v, hv, hi, ht⟩ := h₁.branch hs hw₀ hx'
  refine incompatible_twists (cubic_curve a) hr hr₀ hw (w_obstruction ha hΔ h₄ h₆)
    (fun z l h => restricted_weight l h ha hw') hx hy hbase ?_ hv hi ht ?_ he₁ he₂
  · intro c hc
    let alg := j.toRingHom.toAlgebra
    apply h₂.1
    rw [hc, ← j.commutes]
    exact isAlgebraic_algebraMap (algebraMap k (CubicField a) c)
  · intro c hc
    apply h₂.unbranched hs hw hy'
    exact Lagrange.eval_nodal_not_at_node fun l _ => hc l

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
