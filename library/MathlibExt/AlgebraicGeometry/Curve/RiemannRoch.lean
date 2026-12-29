/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.GenusExists
import Mathlib.Order.Int.LeastGreatest
import MathlibExt.AlgebraicGeometry.Curve.WeilDifferentialDimOne

/-!
# The Riemann–Roch theorem for the function field of a curve

Let `F` be the function field of a curve over `K` with a place and with `L(0)` finite-dimensional
over `K`, and suppose that `deg D - ℓ(D)` attains its maximum `γ - 1` over the divisors `D` of `F`
(`RiemannGenusReachedAt γ D₀`). Then every nonzero Weil differential `φ` of `F` has a divisor, the
greatest divisor `W` with `φ ∈ Ω(W)` (`omegaSpace W`), and this canonical divisor satisfies the
Riemann–Roch formula `ℓ(D) - ℓ(W - D) = deg D + 1 - γ` for every divisor `D`. When `K` is perfect
and `F` is essentially of finite type over `K` with field of constants `K`, the maximum is attained,
a nonzero Weil differential exists, and `γ` is the genus of `F`.

## Main statements

* `AlgebraicCurve.hasWeilCanonicalDivisor_of_genusReached`
* `AlgebraicCurve.riemannRoch_of_genusReached`
* `AlgebraicCurve.riemannRoch`
-/

public section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

-- `𝔸(D ⊔ E)` is `𝔸(D) + 𝔸(E)`, so a form vanishing on the last two vanishes on the first.
private theorem mem_omegaSpace_sup {D E : Divisor K F} {φ : Module.Dual K (adeleSpace K F)}
    (hD : φ ∈ omegaSpace D) (hE : φ ∈ omegaSpace E) : φ ∈ omegaSpace (D ⊔ E) := by
  refine (Submodule.mem_dualAnnihilator φ).mpr fun α hα => ?_
  obtain ⟨β, hβ, γ, hγ, rfl⟩ := Submodule.mem_sup.mp hα
  let b : Place K F → F := fun v => if E v ≤ D v then (β : Place K F → F) v else 0
  let c : Place K F → F := fun v => if E v ≤ D v then 0 else (β : Place K F → F) v
  have hb : b ∈ adeleBdd D := fun v => by
    have h := hβ v
    dsimp only [b]
    split_ifs with hv
    · rwa [Finsupp.sup_apply, sup_eq_left.mpr hv] at h
    · rw [map_zero]
      exact zero_le
  have hc : c ∈ adeleBdd E := fun v => by
    have h := hβ v
    dsimp only [c]
    split_ifs with hv
    · rw [map_zero]
      exact zero_le
    · rwa [Finsupp.sup_apply, sup_eq_right.mpr (le_of_not_ge hv)] at h
  have hβbc : β = ⟨b, adeleBdd_le_adeleSpace hb⟩ + ⟨c, adeleBdd_le_adeleSpace hc⟩ :=
    Subtype.ext (funext fun v => by
      change (β : Place K F → F) v = b v + c v
      dsimp only [b, c]
      split_ifs <;> simp)
  rw [map_add, omegaSpace_vanishGlobal hD hγ, hβbc, map_add, omegaSpace_vanishBdd hD hb,
    omegaSpace_vanishBdd hE hc, add_zero, add_zero]

section GenusReached

variable [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K (LSpace (0 : Divisor K F))]
  {γ : ℤ} {D₀ : Divisor K F}

/-- **Existence of the divisor of a Weil differential.** Let $F$ be the function field of a curve
over $K$ (`IsCurveOver K F`). For a divisor $D$ of $F$, let $\ell(D)$ be the dimension over $K$ of
the space $L(D)$ of the $f \in F$ that are $0$ or have order at least $-D(v)$ at every place $v$,
and let $\Omega(D)$ be the space of the $K$-linear forms on the adèles of $F$ that vanish on $F$ and
on the adèles whose component at every place $v$ is $0$ or has order at least $-D(v)$. A Weil
differential is an element of some $\Omega(D)$. Assume that $F$ has a place, that $L(0)$ is
finite-dimensional over $K$, and that $\deg D - \ell(D)$ attains its maximum over all divisors $D$
(`RiemannGenusReachedAt γ D₀`). Then for every Weil differential $\varphi \neq 0$ there is a
greatest divisor $W$ with $\varphi \in \Omega(W)$: every divisor $D$ with $\varphi \in \Omega(D)$
satisfies $D \le W$ (`HasWeilCanonicalDivisor K F`).

Source: H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in
Mathematics 254, Springer, 2009, Lemma 1.5.10. -/
theorem hasWeilCanonicalDivisor_of_genusReached (h : RiemannGenusReachedAt γ D₀) :
    HasWeilCanonicalDivisor K F := by
  intro φ hφ hφ0
  have := (indexOfSpecialty_eq_of_genusReached h 0).1
  have : Module.Finite K (omegaSpace (0 : Divisor K F)) :=
    Module.Finite.equiv (omegaSpaceEquivIndexDual 0).symm
  -- The degrees of the divisors `D` with `φ ∈ Ω(D)` are bounded, as `deg D + 1 - γ ≤ ℓ(D) ≤ i(0)`.
  obtain ⟨d, ⟨W, hW, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun d => ∃ D : Divisor K F, φ ∈ omegaSpace D ∧ Divisor.degree D = d)
    ⟨indexOfSpecialty (0 : Divisor K F) + γ - 1, by
      rintro _ ⟨D, hD, rfl⟩
      have h₁ := ell_sub_le_indexOfSpecialty D 0 hD hφ0
      have h₂ := h.isMax D
      rw [sub_zero] at h₁
      omega⟩
    (let ⟨D, hD⟩ := mem_weilDifferentialModule_iff.mp hφ; ⟨_, D, hD, rfl⟩)
  refine ⟨W, hW, fun D hD v => ?_⟩
  by_contra! hv
  -- Otherwise `φ ∈ Ω(W + v)`, and `W + v` has larger degree than `W`.
  have hle : W + Finsupp.single v 1 ≤ W ⊔ D := fun w => by
    classical
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.sup_apply]
    split_ifs with hvw
    · subst hvw
      exact le_sup_of_le_right hv
    · exact (add_zero _).trans_le le_sup_left
  have hdeg := hmax _ ⟨_, omegaSpace_antitone hle (mem_omegaSpace_sup hW hD), rfl⟩
  rw [map_add, Divisor.degree_single] at hdeg
  have := IsCurveOver.one_le_deg v
  omega

/-- **Riemann–Roch formula for the divisor of a Weil differential.** Let $F$ be the function field
of a curve over $K$ (`IsCurveOver K F`). For a divisor $D$ of $F$, let $\ell(D)$ be the dimension
over $K$ of the space $L(D)$ of the $f \in F$ that are $0$ or have order at least $-D(v)$ at every
place $v$, and let $\Omega(D)$ be the space of the $K$-linear forms on the adèles of $F$ that vanish
on $F$ and on the adèles whose component at every place $v$ is $0$ or has order at least $-D(v)$.
Assume that $F$ has a place, that $L(0)$ is finite-dimensional over $K$, and that
$\deg D - \ell(D)$ attains its maximum over all divisors $D$, written $\gamma - 1$, at $D_0$
(`RiemannGenusReachedAt γ D₀`). Let $\varphi \neq 0$ be a Weil differential, an element of some
$\Omega(D)$, and let $W$ be its divisor, the greatest divisor with $\varphi \in \Omega(W)$
(`AlgebraicCurve.hasWeilCanonicalDivisor_of_genusReached`). Then, for every divisor $D$,

$$\ell(D) - \ell(W - D) = \deg D + 1 - \gamma.$$

Source: H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in
Mathematics 254, Springer, 2009, Theorem 1.5.15. -/
theorem riemannRoch_of_genusReached (h : RiemannGenusReachedAt γ D₀)
    {φ : Module.Dual K (adeleSpace K F)} {W : Divisor K F} (hφ : φ ∈ omegaSpace W) (hφ0 : φ ≠ 0)
    (hW : ∀ E : Divisor K F, φ ∈ omegaSpace E → E ≤ W) (D : Divisor K F) :
    (ell D : ℤ) - (ell (W - D) : ℤ) = Divisor.degree D + 1 - γ := by
  have hdual : ell (W - D) = indexOfSpecialty D :=
    (LinearEquiv.ofBijective _ (residuePairing_bijective_of_rankOne_max
      (weilDifferentialRankOne_of_genusReached h) hφ hφ0 hW D)).finrank_eq.trans
      (finrank_omegaSpace_eq_indexOfSpecialty D)
  rw [hdual, (indexOfSpecialty_eq_of_genusReached h D).2]
  ring

end GenusReached

/-- **Riemann–Roch theorem over a perfect field.** Let $K$ be a perfect field and $F$ the function
field of a curve over $K$ (`IsCurveOver K F`), essentially of finite type over $K$ and with field of
constants $K$, that is, $L(0) = K$ (`ConstantsAreBase K F`). Let $g$ be the genus of $F$, the
dimension over $K$ of the adèles of $F$ modulo the sum of $F$ and the adèles that are integral at
every place (`genusFF K F`). Then there is a divisor $W$ such that, for every divisor $D$,

$$\ell(D) - \ell(W - D) = \deg D + 1 - g.$$

Here $L(D)$ is the space of the functions $f \in F$ that are $0$ or have order at least $-D(v)$ at
every place $v$, and $\ell(D)$ is its dimension over $K$.

Source: H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in
Mathematics 254, Springer, 2009, Theorem 1.5.15. -/
theorem riemannRoch [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (hC : ConstantsAreBase K F) :
    ∃ W : Divisor K F, ∀ D : Divisor K F,
      (ell D : ℤ) - (ell (W - D) : ℤ) = Divisor.degree D + 1 - (genusFF K F : ℤ) := by
  obtain ⟨_, _, γ, D₀, h⟩ := stichtenothGenusExists_of_isCurveOver hC
  obtain ⟨φ, hφ, hφ0, -⟩ := exists_weilDifferential_basis_of_genusReached h
  obtain ⟨W, hW, hmax⟩ := hasWeilCanonicalDivisor_of_genusReached h hφ hφ0
  rw [genusFF_eq_of_genusReached hC h]
  exact ⟨W, riemannRoch_of_genusReached h hW hφ0 hmax⟩

end AlgebraicCurve
