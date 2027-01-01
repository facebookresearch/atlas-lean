/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicSpecialization
import Mathlib.Tactic.LinearCombination

/-!
# Rational parametrisations of the three boundary hypersurfaces

For `a ≠ 0`, consider height-one primes containing `v`, `F` or `D`. The equation `F = 0` is linear
in `x`; for `D = 0` use `x/u` and `v*u²` to obtain an equation linear in `u`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal

open MvPolynomial

namespace SpecPair

variable {R K L : Type} [CommRing R] [Field K] [Field L] {i : R →+* K} {j : R →+* L}
  {x : K} {y : L}

private theorem pow (h : SpecPair i j x y) (m : ℕ) : SpecPair i j (x ^ m) (y ^ m) := by
  induction m with
  | zero => simpa using of_map i j 1
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

private theorem neg (h : SpecPair i j x y) : SpecPair i j (-x) (-y) := by
  simpa using (of_map i j (-1)).mul h

end SpecPair

namespace Quintic

variable {k σ : Type} [Field k] {Q : Ideal (CoordRing k σ)} [Q.IsPrime]

private abbrev inc (k σ : Type) [Field k] :=
  IsScalarTower.toAlgHom k (CoordRing k σ) (Ambient k σ)

private abbrev rho (Q : Ideal (CoordRing k σ)) [Q.IsPrime] :=
  IsScalarTower.toAlgHom k (CoordRing k σ) Q.ResidueField

private def coords (Q : Ideal (CoordRing k σ)) [Q.IsPrime]
    (u : Fin 3 → Q.ResidueField) : Vars σ → Q.ResidueField :=
  Sum.elim u (fun t => rho Q (X (.inr t)))

private def specMap (Q : Ideal (CoordRing k σ)) [Q.IsPrime] (u : Fin 3 → Q.ResidueField) :
    CoordRing k σ →ₐ[k] Q.ResidueField := aeval (coords Q u)

private theorem param_fixed {L : Type} [Field L] [Algebra k L] (u : Fin 3 → L)
    (i : CoordRing k σ →ₐ[k] L) (s : MvPolynomial σ k) :
    aeval (Sum.elim u (fun t => i (X (.inr t))) : Vars σ → L) (rename Sum.inr s) =
      i (rename Sum.inr s) := by
  let z := (Sum.elim u (fun t => i (X (.inr t))) : Vars σ → L)
  have heq : (aeval (R := k) z).comp (rename Sum.inr) = i.comp (rename Sum.inr) := by
    ext t : 1
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, aeval_X]
    rfl
  exact DFunLike.congr_fun heq s

private theorem embed (ht : Q.height = 1) (u : Fin 3 → Q.ResidueField) (z : Fin 3 → Ambient k σ)
    (h : ∀ t, SpecPair (inc k σ).toRingHom (specMap Q u).toRingHom (z t)
      (rho Q (X (.inl t)))) (p : CoordRing k σ) (hp : p ≠ 0)
    (he : aeval (Sum.elim z (fun t => inc k σ (X (.inr t))) : Vars σ → Ambient k σ) p = 0) :
    Nonempty (Q.ResidueField →ₐ[k] Ambient k σ) := by
  refine residue_embedding_of_specialization Q ht (inc k σ) (IsFractionRing.injective _ _)
    (specMap Q u) _ ?_ p hp he
  rintro (t | t)
  · exact h t
  · have h' := SpecPair.of_map (inc k σ).toRingHom (specMap Q u).toRingHom (X (.inr t))
    have hX : (specMap Q u).toRingHom (X (.inr t)) = rho Q (X (.inr t)) :=
      aeval_X (R := k) (coords Q u) (.inr t)
    rw [hX] at h'
    exact h'

private theorem coordinate_pair (Q : Ideal (CoordRing k σ)) [Q.IsPrime]
    (u : Fin 3 → Q.ResidueField) (t : Fin 3) :
    SpecPair (inc k σ).toRingHom (specMap Q u).toRingHom (inc k σ (X (.inl t))) (u t) := by
  have he : (specMap Q u).toRingHom (X (.inl t)) = u t :=
    aeval_X (R := k) (coords Q u) (.inl t)
  exact he ▸ SpecPair.of_map (inc k σ).toRingHom (specMap Q u).toRingHom (X (.inl t))

private theorem fixed_pair (Q : Ideal (CoordRing k σ)) [Q.IsPrime]
    (u : Fin 3 → Q.ResidueField) (s : MvPolynomial σ k) :
    SpecPair (inc k σ).toRingHom (specMap Q u).toRingHom (inc k σ (rename Sum.inr s))
      (rho Q (rename Sum.inr s)) := by
  have he : (specMap Q u).toRingHom (rename Sum.inr s) = rho Q (rename Sum.inr s) :=
    param_fixed u (rho Q) s
  exact he ▸ SpecPair.of_map (inc k σ).toRingHom (specMap Q u).toRingHom (rename Sum.inr s)

private theorem constant_pair (Q : Ideal (CoordRing k σ)) [Q.IsPrime]
    (u : Fin 3 → Q.ResidueField) (a : k) :
    SpecPair (inc k σ).toRingHom (specMap Q u).toRingHom (algebraMap k (Ambient k σ) a)
      (algebraMap k Q.ResidueField a) := by
  have h := SpecPair.of_map (inc k σ).toRingHom (specMap Q u).toRingHom
    (algebraMap k (CoordRing k σ) a)
  change SpecPair _ _ (inc k σ (algebraMap k (CoordRing k σ) a))
    (specMap Q u (algebraMap k (CoordRing k σ) a)) at h
  rw [AlgHom.commutes, AlgHom.commutes] at h
  exact h

private theorem embed_v (ht : Q.height = 1) (hv : X (.inl 1) ∈ Q) :
    Nonempty (Q.ResidueField →ₐ[k] Ambient k σ) := by
  let u : Fin 3 → Q.ResidueField := fun t => rho Q (X (.inl t))
  let z : Fin 3 → Ambient k σ := ![inc k σ (X (.inl 0)), 0, inc k σ (X (.inl 2))]
  refine embed ht u z ?_ (X (.inl 1)) (X_ne_zero _) ?_
  · intro t
    fin_cases t
    · exact coordinate_pair Q u 0
    · have hz : rho Q (X (.inl 1)) = 0 := Ideal.algebraMap_residueField_eq_zero.mpr hv
      change SpecPair _ _ 0 (rho Q (X (.inl 1)))
      rw [hz]
      simpa using SpecPair.of_map (inc k σ).toRingHom (specMap Q u).toRingHom 0
    · exact coordinate_pair Q u 2
  · rw [aeval_X]
    rfl

private theorem embed_F (ht : Q.height = 1) {a : k} (ha : a ≠ 0) (s : MvPolynomial σ k)
    (hF : form F a s ∈ Q) : Nonempty (Q.ResidueField →ₐ[k] Ambient k σ) := by
  let u : Fin 3 → Q.ResidueField := fun t => rho Q (X (.inl t))
  let A := algebraMap k (Ambient k σ) a
  let b := algebraMap k Q.ResidueField a
  let v := inc k σ (X (.inl 1))
  let U := inc k σ (X (.inl 2))
  let S := inc k σ (rename Sum.inr s)
  let T := rho Q (rename Sum.inr s)
  let x := -(v ^ 3 * (S * U ^ 5) + A) / (v - A)
  let z : Fin 3 → Ambient k σ := ![x, v, U]
  have hπ : Function.Injective (inc k σ).toRingHom := IsFractionRing.injective _ _
  have hA := constant_pair Q u a
  have hv := coordinate_pair Q u 1
  have hU := coordinate_pair Q u 2
  have hS := fixed_pair Q u s
  have hne : u 1 - b ≠ 0 := by
    have hh : rho Q (X (.inl 1) - C a) ≠ 0 := mt Ideal.algebraMap_residueField_eq_zero.mp
      (notMem_of_F ha s ht hF)
    rw [map_sub, show rho Q (C a) = b from (rho Q).commutes a] at hh
    exact hh
  have hn : v - A ≠ 0 := (hv.sub hA).ne_zero hπ hne
  have heq : F b (u 0) (u 1) (T * u 2 ^ 5) = 0 := by
    have h : rho Q (form F a s) = 0 := Ideal.algebraMap_residueField_eq_zero.mpr hF
    simp only [form, F, map_add, map_sub, map_one, map_mul, map_pow,
      show rho Q (C a) = b from (rho Q).commutes a] at h
    exact h
  have hxe : -(u 1 ^ 3 * (T * u 2 ^ 5) + b) / (u 1 - b) = u 0 := by
    rw [div_eq_iff hne]
    unfold F at heq
    linear_combination -heq
  have hp : form F a s ≠ 0 := by
    intro he
    have h := congrArg constantCoeff he
    simp [form, F, ha] at h
  refine embed ht u z ?_ _ hp ?_
  · intro t
    fin_cases t
    · have hx := ((((hv.pow 3).mul (hS.mul (hU.pow 5))).add hA).neg).div (hv.sub hA) hπ hne
      rw [show _ = u 0 from hxe] at hx
      exact hx
    · exact hv
    · exact hU
  · simp only [form, F, map_add, map_sub, map_one, map_mul, map_pow, aeval_X, aeval_C,
      param_fixed]
    change v ^ 3 * (S * U ^ 5) + v * x - A * (x - 1) = 0
    dsimp only [x]
    field_simp
    ring

private theorem solve_D {L : Type} [Field L] (b x v u t : L) (hu : u ≠ 0)
    (hd : D b x v (t * u ^ 5) = 0) (hn : v * x ^ 2 + b ≠ 0) :
    let X := x / u
    let V := v * u ^ 2
    V ^ 2 * t - b * X ≠ 0 ∧ -(V * X ^ 2 + b) / (V ^ 2 * t - b * X) = u := by
  intro X V
  have h₁ : V * X ^ 2 + b = v * x ^ 2 + b := by
    dsimp only [V, X]
    field_simp
  have h₂ : u * (V ^ 2 * t - b * X) = -(v * x ^ 2 + b) := by
    unfold D at hd
    dsimp only [V, X]
    field_simp
    linear_combination hd
  have h₃ : V ^ 2 * t - b * X ≠ 0 := right_ne_zero_of_mul (h₂ ▸ neg_ne_zero.mpr hn)
  exact ⟨h₃, (div_eq_iff h₃).mpr (by rw [h₁, h₂])⟩

private theorem param_D {L : Type} [Field L] (a x v t : L) (hn : v ^ 2 * t - a * x ≠ 0)
    (h : v * x ^ 2 + a ≠ 0) :
    let U := -(v * x ^ 2 + a) / (v ^ 2 * t - a * x)
    D a (x * U) (v / U ^ 2) (t * U ^ 5) = 0 := by
  intro U
  have hu : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr h) hn
  have he : U * (v ^ 2 * t - a * x) = -(v * x ^ 2 + a) := div_mul_cancel₀ _ hn
  unfold D
  field_simp
  linear_combination he

private theorem embed_D (ht : Q.height = 1) {a : k} (ha : a ≠ 0) (s : MvPolynomial σ k)
    (hD : form D a s ∈ Q) : Nonempty (Q.ResidueField →ₐ[k] Ambient k σ) := by
  let A := algebraMap k (Ambient k σ) a
  let b := algebraMap k Q.ResidueField a
  let x := inc k σ (X (.inl 0))
  let v := inc k σ (X (.inl 1))
  let S := inc k σ (rename Sum.inr s)
  let T := rho Q (rename Sum.inr s)
  let x' := rho Q (X (.inl 0))
  let v' := rho Q (X (.inl 1))
  let u' := rho Q (X (.inl 2))
  let u : Fin 3 → Q.ResidueField := ![x' / u', v' * u' ^ 2, u']
  let U := -(v * x ^ 2 + A) / (v ^ 2 * S - A * x)
  let z : Fin 3 → Ambient k σ := ![x * U, v / U ^ 2, U]
  have hπ : Function.Injective (inc k σ).toRingHom := IsFractionRing.injective _ _
  have hA := constant_pair Q u a
  have hv := coordinate_pair Q u 1
  have hx := coordinate_pair Q u 0
  have hS := fixed_pair Q u s
  obtain ⟨h₀, h₂⟩ := notMem_of_D ha s ht hD
  have hu : u' ≠ 0 := mt Ideal.algebraMap_residueField_eq_zero.mp h₂
  have hne : v' * x' ^ 2 + b ≠ 0 := by
    have hh : rho Q (X (.inl 1) * X (.inl 0) ^ 2 + C a) ≠ 0 :=
      mt Ideal.algebraMap_residueField_eq_zero.mp h₀
    rw [map_add, map_mul, map_pow, show rho Q (C a) = b from (rho Q).commutes a] at hh
    exact hh
  have heq : D b x' v' (T * u' ^ 5) = 0 := by
    have h : rho Q (form D a s) = 0 := Ideal.algebraMap_residueField_eq_zero.mpr hD
    simp only [form, D, map_add, map_sub, map_one, map_mul, map_pow,
      show rho Q (C a) = b from (rho Q).commutes a] at h
    exact h
  obtain ⟨hc, hur⟩ := solve_D b x' v' u' T hu heq hne
  have hn' : u 1 * u 0 ^ 2 + b ≠ 0 := by
    change v' * u' ^ 2 * (x' / u') ^ 2 + b ≠ 0
    field_simp
    exact hne
  have hnum := (hv.mul (hx.pow 2)).add hA
  have hden := ((hv.pow 2).mul hS).sub (hA.mul hx)
  have hU : SpecPair (inc k σ).toRingHom (specMap Q u).toRingHom U u' := by
    have he : -(u 1 * u 0 ^ 2 + b) / (u 1 ^ 2 * T - b * u 0) = u' := hur
    exact he ▸ hnum.neg.div hden hπ hc
  refine embed ht u z ?_ _ (form_D_ne_zero a s ha) ?_
  · intro t
    fin_cases t
    · have he : u 0 * u' = x' := div_mul_cancel₀ _ hu
      have h := hx.mul hU
      rw [he] at h
      exact h
    · have he : u 1 / u' ^ 2 = v' := mul_div_cancel_right₀ _ (pow_ne_zero _ hu)
      have h := hv.div (hU.pow 2) hπ (pow_ne_zero _ hu)
      rw [he] at h
      exact h
    · exact hU
  · simp only [form, D, map_add, map_sub, map_one, map_mul, map_pow, aeval_X, aeval_C,
      param_fixed]
    exact param_D A x v S (hden.ne_zero hπ hc) (hnum.ne_zero hπ hn')

/-- For `a ≠ 0`, the residue field of every height-one prime containing `v`, `F` or `D` embeds over
`k` in the ambient rational function field. -/
theorem boundary_embedding {a : k} (ha : a ≠ 0) (s : MvPolynomial σ k)
    (Q : Ideal (CoordRing k σ)) [Q.IsPrime] (ht : Q.height = 1)
    (h : X (.inl 1) ∈ Q ∨ form F a s ∈ Q ∨ form D a s ∈ Q) :
    Nonempty (Q.ResidueField →ₐ[k] Ambient k σ) := by
  rcases h with h | h | h
  · exact embed_v ht h
  · exact embed_F ht ha s h
  · exact embed_D ht ha s h

end Quintic

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal
