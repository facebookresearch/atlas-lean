/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.QuadraticUnitsModConductor
public import MathlibExt.NumberTheory.DirichletCharacter.Quadratic
public import Mathlib.NumberTheory.KummerDedekind
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import MathlibExt.NumberTheory.NumberField.QuadraticRingOfIntegers
import MathlibExt.RingTheory.DedekindDomain.ElementDifferent

@[expose] public section

set_option autoImplicit false

/-!
# Decomposition of rational primes in a monogenic quadratic field

Let `K` be a number field of degree `2` over `ℚ` whose ring of integers
`𝒪_K = integralClosure ℤ K` is generated over `ℤ` by one element `ω`, a root of
`X² + bX + c` with `b c : ℤ`, and put `D = b² - 4c`. We prove:

* `NumberField.discr_eq_of_adjoin_eq_top`: the discriminant of `K` is `D`;
* `NumberField.quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top`: for a prime `p`, the
  splitting sign `NumberField.quadraticSplittingSign K p` is the Kronecker symbol `(D/p)`;
* `NumberField.quadraticPrimeDecomposition_ramified`,
  `NumberField.quadraticPrimeDecomposition_split` and
  `NumberField.quadraticPrimeDecomposition_inert`: the three shapes of `p𝒪_K` according to
  the value `0`, `1` or `-1` of `(D/p)`; in the split case `p𝒪_K = 𝔭𝔮`, the factor `𝔮` is
  the image of `𝔭` under the nontrivial automorphism of `K`.

## References

* K. Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf),
  Example 4.4, equation (4.1), p. 9.

The proof applies Mathlib's Kummer–Dedekind theorem
(`KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map`), whose
conductor hypothesis holds since `ℤ[ω] = 𝒪_K`, and factors `X² + bX + c` modulo `p`.
This follows F. Keune, *Number Fields*, Radboud University Press, 2023,
<https://doi.org/10.54195/IPVU4488>, §3.1, Theorem 3.6 (Kummer–Dedekind, p. 51) and
Theorem 3.7 (pp. 52–53).
-/

namespace NumberField

open Polynomial UniqueFactorizationMonoid

/-! ### Quadratic polynomials over a field -/

open scoped Classical in
/-- The splitting sign of a polynomial, read off from its normalized factors. -/
private noncomputable def polySign {F : Type*} [Field F] (f : F[X]) : ℤ :=
  if (normalizedFactors f).toFinset.card = 2 then 1
  else if (normalizedFactors f).card = 1 then -1
  else 0

private theorem X_sub_C_ne_X_sub_C {F : Type*} [Field F] {r s : F} (h : r ≠ s) :
    X - C r ≠ X - C s := by
  intro h'
  have := congrArg (eval r) h'
  simp only [eval_sub, eval_X, eval_C, sub_self] at this
  exact h (sub_eq_zero.mp this.symm)

private theorem polySign_mul {F : Type*} [Field F] {r s : F} (h : r ≠ s) :
    polySign ((X - C r) * (X - C s)) = 1 := by
  classical
  have hnf : normalizedFactors ((X - C r) * (X - C s)) = {X - C r, X - C s} := by
    rw [normalizedFactors_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero s),
      normalizedFactors_irreducible (irreducible_X_sub_C r),
      normalizedFactors_irreducible (irreducible_X_sub_C s),
      (monic_X_sub_C r).normalize_eq_self, (monic_X_sub_C s).normalize_eq_self]
    rfl
  unfold polySign
  rw [hnf]
  simp [X_sub_C_ne_X_sub_C h]

private theorem polySign_sq {F : Type*} [Field F] (r : F) :
    polySign ((X - C r) * (X - C r)) = 0 := by
  classical
  have hnf : normalizedFactors ((X - C r) * (X - C r)) = {X - C r, X - C r} := by
    rw [normalizedFactors_mul (X_sub_C_ne_zero r) (X_sub_C_ne_zero r),
      normalizedFactors_irreducible (irreducible_X_sub_C r),
      (monic_X_sub_C r).normalize_eq_self]
    rfl
  unfold polySign
  rw [hnf]
  simp

private theorem polySign_of_irreducible {F : Type*} [Field F] {f : F[X]} (hf : Irreducible f)
    (hm : f.Monic) : polySign f = -1 := by
  classical
  unfold polySign
  rw [normalizedFactors_irreducible hf, hm.normalize_eq_self]
  simp

private theorem quad_monic {R : Type*} [CommRing R] (b c : R) :
    (X ^ 2 + C b * X + C c : R[X]).Monic := by
  monicity!

private theorem quad_natDegree {R : Type*} [CommRing R] [Nontrivial R] (b c : R) :
    (X ^ 2 + C b * X + C c : R[X]).natDegree = 2 := by
  compute_degree!

private theorem quad_eq_mul {F : Type*} [Field F] {b c r s : F} (h1 : b = -(r + s))
    (h2 : c = r * s) : (X ^ 2 + C b * X + C c : F[X]) = (X - C r) * (X - C s) := by
  rw [h1, h2]
  simp only [map_neg, map_add, map_mul]
  ring

/-- A monic quadratic polynomial over a field without roots is irreducible. -/
private theorem quad_irreducible {F : Type*} [Field F] {b c : F}
    (hr : ∀ x : F, x ^ 2 + b * x + c ≠ 0) : Irreducible (X ^ 2 + C b * X + C c : F[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx => hr x ?_
  · rw [quad_natDegree, Finset.mem_Icc]
    omega
  · simpa using hx

private theorem polySign_quad_no_root {F : Type*} [Field F] {b c : F}
    (hr : ∀ x : F, x ^ 2 + b * x + c ≠ 0) : polySign (X ^ 2 + C b * X + C c : F[X]) = -1 :=
  polySign_of_irreducible (quad_irreducible hr) (quad_monic b c)

/-- The splitting sign of `X² + bX + c` modulo `p` is the Kronecker symbol of `b² - 4c` at `p`.
Here `F` is a field with a surjection `φ : ℤ → F` and an isomorphism `e : F ≃ ZMod p`
compatible with the casts from `ℤ`. -/
private theorem polySign_quad_eq_kroneckerSym {F : Type*} [Field F] {p : ℕ} (hp : p.Prime)
    (φ : ℤ →+* F) (hsurj : Function.Surjective φ) (e : F ≃+* ZMod p)
    (he : ∀ n : ℤ, e (φ n) = n) (b c : ℤ) :
    polySign (X ^ 2 + C (φ b) * X + C (φ c) : F[X]) =
      MetaMathlibExt.kroneckerSym (b ^ 2 - 4 * c) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hφ : ∀ n : ℤ, φ n = 0 ↔ (p : ℤ) ∣ n := fun n => by
    rw [← map_eq_zero_iff e e.injective, he, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hφeq : ∀ x y : ℤ, (p : ℤ) ∣ x - y → φ x = φ y := fun x y h => by
    rw [← sub_eq_zero, ← map_sub, hφ]
    exact h
  have hδ : φ (b ^ 2 - 4 * c) = φ b ^ 2 - 4 * φ c := by simp
  rw [MetaMathlibExt.kroneckerSym_prime _ _ hp]
  by_cases hp2 : p = 2
  · subst hp2
    rw [MetaMathlibExt.kroneckerAtPrime_two]
    simp only [Nat.cast_ofNat] at hφ hφeq
    rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · -- `b` even: a double root
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb
      have hD : (b ^ 2 - 4 * c) % 2 = 0 := by
        rw [show b ^ 2 - 4 * c = 2 * (2 * k ^ 2 - 2 * c) by rw [hk]; ring]
        exact Int.mul_emod_right _ _
      have hkr : MetaMathlibExt.kroneckerAtTwo (b ^ 2 - 4 * c) = 0 := by
        simp [MetaMathlibExt.kroneckerAtTwo, hD]
      rw [hkr]
      obtain ⟨j, hj⟩ := Int.even_mul_succ_self (c - 1)
      have h1 : φ b = -(φ c + φ c) := by
        rw [← map_add, ← map_neg]
        exact hφeq _ _ ⟨k + c, by rw [hk]; ring⟩
      have h2 : φ c = φ c * φ c := by
        rw [← map_mul]
        exact hφeq _ _ ⟨-j, by linear_combination (-1 : ℤ) * hj⟩
      rw [quad_eq_mul h1 h2]
      exact polySign_sq _
    · obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      obtain ⟨j, hj⟩ := Int.even_mul_succ_self k
      rcases Int.emod_two_eq_zero_or_one c with hc | hc
      · -- `b` odd, `c` even: two distinct roots
        obtain ⟨m, hm⟩ : (2 : ℤ) ∣ c := Int.dvd_of_emod_eq_zero hc
        have hD : b ^ 2 - 4 * c = 8 * (j - m) + 1 := by
          rw [hk, hm]
          linear_combination 4 * hj
        have hkr : MetaMathlibExt.kroneckerAtTwo (b ^ 2 - 4 * c) = 1 := by
          have h8 : (b ^ 2 - 4 * c) % 8 = 1 := by rw [hD]; omega
          have h2' : (b ^ 2 - 4 * c) % 2 ≠ 0 := by rw [hD]; omega
          simp [MetaMathlibExt.kroneckerAtTwo, h8, h2']
        rw [hkr]
        have hb0 : φ b ≠ 0 := by
          rw [Ne, hφ]
          omega
        have h1 : φ b = -(0 + -φ b) := by ring
        have h2 : φ c = 0 * -φ b := by
          rw [zero_mul, hφ]
          exact ⟨m, hm⟩
        rw [quad_eq_mul h1 h2]
        exact polySign_mul (by rw [Ne, eq_comm, neg_eq_zero]; exact hb0)
      · -- `b` and `c` odd: no root
        obtain ⟨m, hm⟩ : ∃ m, c = 2 * m + 1 := ⟨c / 2, by omega⟩
        have hD : b ^ 2 - 4 * c = 8 * (j - m - 1) + 5 := by
          rw [hk, hm]
          linear_combination 4 * hj
        have hkr : MetaMathlibExt.kroneckerAtTwo (b ^ 2 - 4 * c) = -1 := by
          have h8 : (b ^ 2 - 4 * c) % 8 = 5 := by rw [hD]; omega
          have h2' : (b ^ 2 - 4 * c) % 2 ≠ 0 := by rw [hD]; omega
          simp [MetaMathlibExt.kroneckerAtTwo, h8, h2']
        rw [hkr]
        refine polySign_quad_no_root fun x hx => ?_
        obtain ⟨n, rfl⟩ := hsurj x
        obtain ⟨i, hi⟩ := Int.even_mul_succ_self n
        rw [← map_pow, ← map_mul, ← map_add, ← map_add, hφ] at hx
        have hodd : n ^ 2 + b * n + c = 2 * (i + k * n + m) + 1 := by
          rw [hk, hm]
          linear_combination hi
        rw [hodd] at hx
        generalize i + k * n + m = t at hx
        omega
  · -- odd `p`
    have h2 : (2 : F) ≠ 0 := by
      intro h
      rw [← map_ofNat φ 2, hφ] at h
      have := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.mp h)
      exact hp2 (le_antisymm this hp.two_le)
    have hinv : 2 * (2 : F)⁻¹ = 1 := mul_inv_cancel₀ h2
    have hsq : IsSquare (φ b ^ 2 - 4 * φ c) ↔ IsSquare ((b ^ 2 - 4 * c : ℤ) : ZMod p) := by
      rw [← hδ, ← he]
      constructor
      · rintro ⟨r, hr⟩
        exact ⟨e r, by rw [hr, map_mul]⟩
      · rintro ⟨r, hr⟩
        refine ⟨e.symm r, e.injective ?_⟩
        rw [map_mul, e.apply_symm_apply, hr]
    have hzero : φ b ^ 2 - 4 * φ c = 0 ↔ ((b ^ 2 - 4 * c : ℤ) : ZMod p) = 0 := by
      rw [← hδ, ← he, map_eq_zero_iff e e.injective]
    simp only [MetaMathlibExt.kroneckerAtPrime, hp2, hp, ↓reduceIte, ↓reduceDIte]
    set β := φ b
    set γ := φ c
    set u := (2 : F)⁻¹
    by_cases hD0 : ((b ^ 2 - 4 * c : ℤ) : ZMod p) = 0
    · rw [(legendreSym.eq_zero_iff p _).mpr hD0]
      have hδ0 := hzero.mpr hD0
      have h1 : β = -(-β * u + -β * u) := by linear_combination (-β) * hinv
      have h2 : γ = (-β * u) * (-β * u) := by
        linear_combination (-u ^ 2) * hδ0 + (-γ * (1 + 2 * u)) * hinv
      rw [quad_eq_mul h1 h2]
      exact polySign_sq _
    · by_cases hs : IsSquare ((b ^ 2 - 4 * c : ℤ) : ZMod p)
      · rw [(legendreSym.eq_one_iff p hD0).mpr hs]
        obtain ⟨s, hs'⟩ := hsq.mpr hs
        have hs0 : s ≠ 0 := by
          rintro rfl
          exact hD0 (hzero.mp (by rw [hs', mul_zero]))
        have h1 : β = -((-β + s) * u + (-β - s) * u) := by linear_combination (-β) * hinv
        have h2 : γ = ((-β + s) * u) * ((-β - s) * u) := by
          linear_combination (-u ^ 2) * hs' + (-γ * (1 + 2 * u)) * hinv
        rw [quad_eq_mul h1 h2]
        refine polySign_mul fun h => hs0 ?_
        linear_combination h - s * hinv
      · rw [(legendreSym.eq_neg_one_iff p).mpr hs]
        refine polySign_quad_no_root fun x hx => hs (hsq.mp ⟨2 * x + β, ?_⟩)
        linear_combination (-4) * hx

/-! ### The ring of integers -/

variable {K : Type*} [Field K] [NumberField K]

private theorem moduleFree : Module.Free ℤ (integralClosure ℤ K) :=
  inferInstanceAs (Module.Free ℤ (𝓞 K))

private theorem moduleFinite : Module.Finite ℤ (integralClosure ℤ K) :=
  inferInstanceAs (Module.Finite ℤ (𝓞 K))

attribute [local instance] moduleFree moduleFinite

omit [NumberField K] in
private theorem aeval_quad {ω : integralClosure ℤ K} {b c : ℤ}
    (hroot : ω ^ 2 + b • ω + c • 1 = 0) : aeval ω (X ^ 2 + C b * X + C c : ℤ[X]) = 0 := by
  rw [← hroot, Algebra.smul_def, Algebra.smul_def, mul_one]
  simp

omit [NumberField K] in
private theorem isIntegral_of_root {ω : integralClosure ℤ K} {b c : ℤ}
    (hroot : ω ^ 2 + b • ω + c • 1 = 0) : IsIntegral ℤ ω :=
  ⟨_, quad_monic b c, by rw [← aeval_def]; exact aeval_quad hroot⟩

private theorem dim_eq_two (hK : Module.finrank ℚ K = 2) {ω : integralClosure ℤ K}
    (hω : Algebra.adjoin ℤ {ω} = ⊤) (hint : IsIntegral ℤ ω) :
    (PowerBasis.ofAdjoinEqTop' hint hω).dim = 2 := by
  rw [← PowerBasis.finrank]
  exact (NumberField.RingOfIntegers.rank K).trans hK

private theorem minpoly_eq (hK : Module.finrank ℚ K = 2) {ω : integralClosure ℤ K}
    (hω : Algebra.adjoin ℤ {ω} = ⊤) {b c : ℤ} (hroot : ω ^ 2 + b • ω + c • 1 = 0) :
    minpoly ℤ ω = X ^ 2 + C b * X + C c := by
  have hint := isIntegral_of_root hroot
  have hdeg : (minpoly ℤ ω).natDegree = 2 := by
    have h := (PowerBasis.ofAdjoinEqTop' hint hω).natDegree_minpoly
    rwa [PowerBasis.ofAdjoinEqTop'_gen, dim_eq_two hK hω hint] at h
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (quad_monic b c)
    (minpoly.isIntegrallyClosed_dvd hint (aeval_quad hroot))
    (by rw [hdeg, quad_natDegree])).symm

/-- **The discriminant of a monogenic quadratic field.** Let $K$ be a number field with
$[K : \mathbb{Q}] = 2$ and ring of integers $\mathcal{O}_K$ (`integralClosure ℤ K`), and let
$\omega \in \mathcal{O}_K$ generate $\mathcal{O}_K$ as a $\mathbb{Z}$-algebra
(`Algebra.adjoin ℤ {ω} = ⊤`) and satisfy $\omega^2 + b\omega + c = 0$ with
$b, c \in \mathbb{Z}$. Then the discriminant of $K$ (`NumberField.discr K`) is $b^2 - 4c$, the
discriminant of $X^2 + bX + c$.

The proof computes the discriminant of the $\mathbb{Z}$-basis $(1, \omega)$ of
$\mathcal{O}_K$ as the determinant of its trace matrix, using
$\operatorname{Tr}(1) = 2$, $\operatorname{Tr}(\omega) = -b$ (the trace of $\omega$ is minus the
subleading coefficient of its minimal polynomial, which is $X^2 + bX + c$) and
$\operatorname{Tr}(\omega^2) = b^2 - 2c$. Compare F. Keune, *Number Fields*, 2023,
Proposition 1.29 (p. 16):
$\operatorname{disc}(1, \vartheta, \vartheta^2, \ldots, \vartheta^{n-1}) = \operatorname{disc}(f)$
for $f$ the minimal polynomial of $\vartheta$. -/
theorem discr_eq_of_adjoin_eq_top (hK : Module.finrank ℚ K = 2) {ω : integralClosure ℤ K}
    (hω : Algebra.adjoin ℤ {ω} = ⊤) {b c : ℤ} (hroot : ω ^ 2 + b • ω + c • 1 = 0) :
    NumberField.discr K = b ^ 2 - 4 * c := by
  have hint := isIntegral_of_root hroot
  set pb := PowerBasis.ofAdjoinEqTop' hint hω with hpb
  have hgen : pb.gen = ω := PowerBasis.ofAdjoinEqTop'_gen hint hω
  have hdim : pb.dim = 2 := dim_eq_two hK hω hint
  have hfin : Module.finrank ℤ (integralClosure ℤ K) = 2 := by rw [pb.finrank, hdim]
  let B : Module.Basis (Fin 2) ℤ (integralClosure ℤ K) := pb.basis.reindex (finCongr hdim)
  have hB0 : B 0 = 1 := by
    change (pb.basis.reindex (finCongr hdim)) 0 = 1
    rw [Module.Basis.reindex_apply, PowerBasis.coe_basis]
    simp
  have hB1 : B 1 = ω := by
    change (pb.basis.reindex (finCongr hdim)) 1 = ω
    rw [Module.Basis.reindex_apply, PowerBasis.coe_basis]
    simp [hgen]
  have htr1 : Algebra.trace ℤ (integralClosure ℤ K) 1 = 2 := by
    rw [← map_one (algebraMap ℤ (integralClosure ℤ K)), Algebra.trace_algebraMap, hfin]
    rfl
  have : Nonempty (Fin pb.dim) := ⟨⟨0, by omega⟩⟩
  have htrω : Algebra.trace ℤ (integralClosure ℤ K) ω = -b := by
    rw [Algebra.trace_eq_matrix_trace pb.basis, ← hgen, Matrix.trace_eq_neg_charpoly_coeff,
      charpoly_leftMulMatrix, Fintype.card_fin, hdim, hgen, minpoly_eq hK hω hroot,
      coeff_add, coeff_add, coeff_C_mul, coeff_C, coeff_X_pow]
    simp
  have hω2 : ω * ω = -(b • ω) - c • 1 := by
    linear_combination hroot
  have htrω2 : Algebra.trace ℤ (integralClosure ℤ K) (ω * ω) = b ^ 2 - 2 * c := by
    rw [hω2, map_sub, map_neg, map_zsmul, map_zsmul, htrω, htr1, smul_eq_mul, smul_eq_mul]
    ring
  have hd : Algebra.discr ℤ B = NumberField.discr K := NumberField.discr_eq_discr K B
  have hM : ∀ i j, Algebra.traceMatrix ℤ B i j =
      Algebra.trace ℤ (integralClosure ℤ K) (B i * B j) := fun i j => by
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
  rw [← hd, Algebra.discr_def, Matrix.det_fin_two, hM, hM, hM, hM, hB0, hB1]
  simp only [one_mul, mul_one, htr1, htrω, htrω2]
  ring

/-- Multisets mapped by an injective function keep the number of distinct elements. -/
private theorem card_toFinset_map {α β : Type*} [DecidableEq α] [DecidableEq β] {g : α → β}
    (hg : Function.Injective g) (s : Multiset α) : (s.map g).toFinset.card = s.toFinset.card := by
  rw [Multiset.toFinset_map, Finset.card_image_of_injective _ hg]

/-- **The splitting sign is the Kronecker symbol (Keune, Theorem 3.7).** Let $K$ be
a number field with $[K : \mathbb{Q}] = 2$ and ring of integers $\mathcal{O}_K$
(`integralClosure ℤ K`), and let $\omega \in \mathcal{O}_K$ generate $\mathcal{O}_K$ as a
$\mathbb{Z}$-algebra (`Algebra.adjoin ℤ {ω} = ⊤`) and satisfy $\omega^2 + b\omega + c = 0$ with
$b, c \in \mathbb{Z}$. Then for every prime $p$ the splitting sign
`NumberField.quadraticSplittingSign K p` ($1$, $-1$, $0$ as $p$ splits, is inert or ramifies)
equals the Kronecker symbol `MetaMathlibExt.kroneckerSym (b ^ 2 - 4 * c) p`.

The proof applies the Kummer–Dedekind theorem
(`KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map`), in the
form of F. Keune, *Number Fields*, 2023, Theorem 3.6 (p. 51): if the prime $p$ does not divide
the index $(\mathcal{O}_K : \mathbb{Z}[\vartheta])$ and the reduction modulo $p$ of the minimal
polynomial $f$ of $\vartheta$ factors in $\mathbb{F}_p[X]$ as
$\bar f = \bar g_1^{e_1} \cdots \bar g_r^{e_r}$ with distinct monic irreducible $\bar g_i$, then
$p\mathcal{O}_K = (p, g_1(\vartheta))^{e_1} \cdots (p, g_r(\vartheta))^{e_r}$ is the factorization
of $p\mathcal{O}_K$ into prime ideals. Here $\mathbb{Z}[\omega]
= \mathcal{O}_K$, so the conductor hypothesis holds for every $p$, and the minimal polynomial of
$\omega$ is $X^2 + bX + c$. For odd $p$ its factorization modulo $p$ is read off from
$4(X^2 + bX + c) = (2X + b)^2 - (b^2 - 4c)$, which gives the Legendre symbol; for $p = 2$ it is
$(X + c)^2$ if $b$ is even, $X(X + 1)$ if $b$ is odd and $c$ is even, and the irreducible
$X^2 + X + 1$ if $b$ and $c$ are odd, matching `MetaMathlibExt.kroneckerAtTwo`. This is the
computation behind Keune, Theorem 3.7 (pp. 52–53), stated for $\mathbb{Q}(\sqrt m)$ with
$m \neq 1$ squarefree: for odd $p$, if $p \nmid m$ and $m$ is not a square in $\mathbb{F}_p$,
then $p$ remains prime; for $p = 2$, "If m ≡ 1 (mod 8), then 2 splits completely" and
"If m ≡ 5 (mod 8), then 2 remains prime". -/
theorem quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top (hK : Module.finrank ℚ K = 2)
    {ω : integralClosure ℤ K} (hω : Algebra.adjoin ℤ {ω} = ⊤) {b c : ℤ}
    (hroot : ω ^ 2 + b • ω + c • 1 = 0) {p : ℕ} (hp : p.Prime) :
    quadraticSplittingSign K p = MetaMathlibExt.kroneckerSym (b ^ 2 - 4 * c) p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hint := isIntegral_of_root hroot
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hI' : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hp.ne_zero
  have hx : (conductor ℤ ω).comap (algebraMap ℤ (integralClosure ℤ K)) ⊔
      Ideal.span {(p : ℤ)} = ⊤ := by
    rw [conductor_eq_top_of_adjoin_eq_top hω, Ideal.comap_top, top_sup_eq]
  have hKD :=
    KummerDedekind.normalizedFactors_ideal_map_eq_normalizedFactors_min_poly_mk_map hmax hI' hx
      hint
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (integralClosure ℤ K)) =
      Ideal.span {(p : integralClosure ℤ K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let : Field (ℤ ⧸ Ideal.span {(p : ℤ)}) := Ideal.Quotient.field _
  have hsign : quadraticSplittingSign K p =
      polySign (map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)})) (minpoly ℤ ω)) := by
    unfold quadraticSplittingSign polySign
    rw [← hmap, hKD]
    have hatt := card_toFinset_map Subtype.val_injective
      (normalizedFactors (map (Ideal.Quotient.mk (Ideal.span {(p : ℤ)})) (minpoly ℤ ω))).attach
    rw [Multiset.attach_map_val] at hatt
    rw [Multiset.card_map, Multiset.card_attach,
      card_toFinset_map
        (g := fun f => ((KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk
          hmax hI' hx hint).symm f : Ideal (integralClosure ℤ K)))
        (fun x y h => (KummerDedekind.normalizedFactorsMapEquivNormalizedFactorsMinPolyMk
          hmax hI' hx hint).symm.injective (Subtype.val_injective h)), ← hatt]
  rw [hsign, minpoly_eq hK hω hroot, Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, map_C]
  exact polySign_quad_eq_kroneckerSym hp _ Ideal.Quotient.mk_surjective
    (Int.quotientSpanNatEquivZMod p) (fun n => by simp) b c

private theorem isPrime_of_mem {I P : Ideal (integralClosure ℤ K)}
    (h : P ∈ normalizedFactors I) : P.IsPrime :=
  Ideal.isPrime_of_prime (prime_of_normalized_factor P h)

private theorem span_natCast_ne_bot {p : ℕ} (hp : p.Prime) :
    Ideal.span {(p : integralClosure ℤ K)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact Nat.cast_ne_zero.mpr hp.ne_zero

/-- **$(D/p) = 0$: $p$ ramifies.** Let $K$, $\omega$, $b$, $c$ be as in
`NumberField.quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top` and let $p$ be a prime
with Kronecker symbol $\left(\frac{b^2 - 4c}{p}\right) = 0$. Then
$p\mathcal{O}_K = \mathfrak{p}^2$ for a prime ideal $\mathfrak{p}$ of $\mathcal{O}_K$ with
absolute norm $N(\mathfrak{p}) = p$ (`Ideal.absNorm`).

Keune, *Number Fields*, 2023, Theorem 3.7 c) (p. 53), for $\mathbb{Q}(\sqrt m)$ with
$m \neq 1$ squarefree and $p$ odd: "If p | m, then p ramifies". -/
theorem quadraticPrimeDecomposition_ramified (hK : Module.finrank ℚ K = 2)
    {ω : integralClosure ℤ K} (hω : Algebra.adjoin ℤ {ω} = ⊤) {b c : ℤ}
    (hroot : ω ^ 2 + b • ω + c • 1 = 0) {p : ℕ} (hp : p.Prime)
    (h : MetaMathlibExt.kroneckerSym (b ^ 2 - 4 * c) p = 0) :
    ∃ P : Ideal (integralClosure ℤ K), P.IsPrime ∧
      Ideal.span {(p : integralClosure ℤ K)} = P ^ 2 ∧ Ideal.absNorm P = p := by
  rw [← quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top hK hω hroot hp] at h
  rcases normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
    ⟨P, Q, hPQ, hF, -, -⟩ | ⟨P, hF, -⟩ | ⟨P, hF, hN⟩
  · exact absurd ((quadraticSplittingSign_eq_one_iff hK hp).mpr ⟨P, Q, hPQ, hF⟩)
      (by rw [h]; decide)
  · exact absurd ((quadraticSplittingSign_eq_neg_one_iff hK hp).mpr ⟨P, hF⟩) (by rw [h]; decide)
  · refine ⟨P, isPrime_of_mem (I := Ideal.span {(p : integralClosure ℤ K)}) (by simp [hF]),
      ?_, hN⟩
    rw [← Ideal.prod_normalizedFactors_eq_self (span_natCast_ne_bot hp), hF]
    simp [sq]

omit [NumberField K] in
/-- A prime of `𝒪_K` containing the prime `p` lies over `pℤ`. -/
private theorem liesOver_of_natCast_mem {p : ℕ} (hp : p.Prime) {P : Ideal (integralClosure ℤ K)}
    [P.IsPrime] (h : (p : integralClosure ℤ K) ∈ P) : P.LiesOver (Ideal.span {(p : ℤ)}) := by
  have : Fact p.Prime := ⟨hp⟩
  refine (Ideal.liesOver_iff _ _).mpr ?_
  refine (Int.ideal_span_isMaximal_of_prime p).eq_of_le (Ideal.IsPrime.under ℤ P).ne_top ?_
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap,
    map_natCast]
  exact h

/-- In a group of order `2` any two nontrivial elements are equal. -/
private theorem eq_of_ne_one {G : Type*} [Group G] (hG : Nat.card G = 2) {a b : G} (ha : a ≠ 1)
    (hb : b ≠ 1) : a = b := by
  obtain ⟨x, y, hxy, hU⟩ := Nat.card_eq_two_iff.mp hG
  have h1 : (1 : G) ∈ ({x, y} : Set G) := hU ▸ Set.mem_univ _
  have ha' : a ∈ ({x, y} : Set G) := hU ▸ Set.mem_univ _
  have hb' : b ∈ ({x, y} : Set G) := hU ▸ Set.mem_univ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 ha' hb'
  rcases h1 with rfl | rfl <;> rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    simp_all

/-- In a split prime, the second factor is the conjugate of the first. -/
private theorem conj_eq (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    {P Q : Ideal (integralClosure ℤ K)} (hPQ : P ≠ Q) [P.IsPrime] [Q.IsPrime]
    (hspan : Ideal.span {(p : integralClosure ℤ K)} = P * Q) (σ : K ≃ₐ[ℚ] K) (hσ : σ ≠ 1) :
    Q = P.map (galRestrict ℤ ℚ K (integralClosure ℤ K) σ) := by
  have : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  have hpS : (p : integralClosure ℤ K) ∈ P * Q := by
    rw [← hspan]
    exact Ideal.mem_span_singleton_self _
  have hPmem : P ∈ (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) :=
    ⟨inferInstance, liesOver_of_natCast_mem hp
      (IsConcreteLE.le_iff.mp (Ideal.mul_le_left (I := P) (J := Q)) hpS)⟩
  have hQmem : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) :=
    ⟨inferInstance, liesOver_of_natCast_mem hp
      (IsConcreteLE.le_iff.mp (Ideal.mul_le_right (I := P) (J := Q)) hpS)⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_comap_galRestrict_eq ℤ ℚ K (integralClosure ℤ K) hPmem hQmem
  have hτ1 : τ ≠ 1 := by
    rintro rfl
    apply hPQ
    rw [← hτ, map_one]
    exact Ideal.comap_id P
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = 2 := (IsGalois.card_aut_eq_finrank ℚ K).trans hK
  have hστ : σ⁻¹ = τ := eq_of_ne_one hcard (inv_ne_one.mpr hσ) hτ1
  rw [← hτ, ← hστ, map_inv, AlgEquiv.aut_inv]
  exact Ideal.comap_symm (galRestrict ℤ ℚ K (integralClosure ℤ K) σ).toRingEquiv

/-- **$(D/p) = 1$: $p$ splits.** Let $K$, $\omega$, $b$, $c$ be as in
`NumberField.quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top` and let $p$ be a prime
with Kronecker symbol $\left(\frac{b^2 - 4c}{p}\right) = 1$. Then
$p\mathcal{O}_K = \mathfrak{p}\mathfrak{q}$ for distinct prime ideals $\mathfrak{p} \neq
\mathfrak{q}$ of $\mathcal{O}_K$, both of absolute norm $p$ (`Ideal.absNorm`), and
$\mathfrak{q} = \sigma(\mathfrak{p})$ for every automorphism $\sigma \neq 1$ of $K$ over
$\mathbb{Q}$, where $\sigma(\mathfrak{p})$ is the image of $\mathfrak{p}$ under the restriction
of $\sigma$ to $\mathcal{O}_K$ (`galRestrict`). (There is exactly one such $\sigma$, since
$K/\mathbb{Q}$ is Galois of degree $2$; the proof uses that the Galois group acts transitively on
the primes above $p$, `Ideal.exists_comap_galRestrict_eq`.)

Keune, *Number Fields*, 2023, Theorem 3.7 b) (p. 53), for $\mathbb{Q}(\sqrt m)$ with
$m \neq 1$ squarefree and $p$ odd: "If p ∤ m and m ≡ n² (mod p), then p splits completely". -/
theorem quadraticPrimeDecomposition_split (hK : Module.finrank ℚ K = 2)
    {ω : integralClosure ℤ K} (hω : Algebra.adjoin ℤ {ω} = ⊤) {b c : ℤ}
    (hroot : ω ^ 2 + b • ω + c • 1 = 0) {p : ℕ} (hp : p.Prime)
    (h : MetaMathlibExt.kroneckerSym (b ^ 2 - 4 * c) p = 1) :
    ∃ P Q : Ideal (integralClosure ℤ K), P ≠ Q ∧ P.IsPrime ∧ Q.IsPrime ∧
      Ideal.span {(p : integralClosure ℤ K)} = P * Q ∧
      Ideal.absNorm P = p ∧ Ideal.absNorm Q = p ∧
      ∀ σ : K ≃ₐ[ℚ] K, σ ≠ 1 → Q = P.map (galRestrict ℤ ℚ K (integralClosure ℤ K) σ) := by
  rw [← quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top hK hω hroot hp] at h
  rcases normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
    ⟨P, Q, hPQ, hF, hNP, hNQ⟩ | ⟨P, hF, -⟩ | ⟨P, hF, -⟩
  · have hP := isPrime_of_mem (I := Ideal.span {(p : integralClosure ℤ K)}) (P := P)
      (by simp [hF])
    have hQ := isPrime_of_mem (I := Ideal.span {(p : integralClosure ℤ K)}) (P := Q)
      (by simp [hF])
    have hspan : Ideal.span {(p : integralClosure ℤ K)} = P * Q := by
      rw [← Ideal.prod_normalizedFactors_eq_self (span_natCast_ne_bot hp), hF]
      simp
    exact ⟨P, Q, hPQ, hP, hQ, hspan, hNP, hNQ, conj_eq hK hp hPQ hspan⟩
  · exact absurd ((quadraticSplittingSign_eq_neg_one_iff hK hp).mpr ⟨P, hF⟩) (by rw [h]; decide)
  · exact absurd ((quadraticSplittingSign_eq_zero_iff hK hp).mpr ⟨P, hF⟩) (by rw [h]; decide)

/-- **$(D/p) = -1$: $p$ is inert.** Let $K$, $\omega$, $b$, $c$ be as in
`NumberField.quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top` and let $p$ be a prime
with Kronecker symbol $\left(\frac{b^2 - 4c}{p}\right) = -1$. Then $p\mathcal{O}_K$ is a prime
ideal of $\mathcal{O}_K$ of absolute norm $p^2$ (`Ideal.absNorm`).

Keune, *Number Fields*, 2023, Theorem 3.7 a) (p. 53), for $\mathbb{Q}(\sqrt m)$ with
$m \neq 1$ squarefree and $p$ odd: if $p \nmid m$ and $m$ is not a square in $\mathbb{F}_p$,
then $p$ remains prime. -/
theorem quadraticPrimeDecomposition_inert (hK : Module.finrank ℚ K = 2)
    {ω : integralClosure ℤ K} (hω : Algebra.adjoin ℤ {ω} = ⊤) {b c : ℤ}
    (hroot : ω ^ 2 + b • ω + c • 1 = 0) {p : ℕ} (hp : p.Prime)
    (h : MetaMathlibExt.kroneckerSym (b ^ 2 - 4 * c) p = -1) :
    (Ideal.span {(p : integralClosure ℤ K)}).IsPrime ∧
      Ideal.absNorm (Ideal.span {(p : integralClosure ℤ K)}) = p ^ 2 := by
  rw [← quadraticSplittingSign_eq_kroneckerSym_of_adjoin_eq_top hK hω hroot hp] at h
  rcases normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
    ⟨P, Q, hPQ, hF, -, -⟩ | ⟨P, hF, hN⟩ | ⟨P, hF, -⟩
  · exact absurd ((quadraticSplittingSign_eq_one_iff hK hp).mpr ⟨P, Q, hPQ, hF⟩)
      (by rw [h]; decide)
  · have hP : Ideal.span {(p : integralClosure ℤ K)} = P := by
      rw [← Ideal.prod_normalizedFactors_eq_self (span_natCast_ne_bot hp), hF]
      simp
    rw [hP]
    exact ⟨isPrime_of_mem (I := Ideal.span {(p : integralClosure ℤ K)}) (by simp [hF]), hN⟩
  · exact absurd ((quadraticSplittingSign_eq_zero_iff hK hp).mpr ⟨P, hF⟩) (by rw [h]; decide)

/-- **Different of a quadratic number field.** Let $K=\mathbb Q(\sqrt d)$ for a squarefree
integer $d\ne1$. The different ideal in its ring of integers is $(\sqrt d)$ if $d\equiv1\pmod4$,
and $(2\sqrt d)$ otherwise.

Source: K. Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf),
Example 4.4, equation (4.1), p. 9. -/
theorem differentIdeal_quadratic (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : Squarefree d)
    (hd1 : d ≠ 1) {θ : integralClosure ℤ K} (hθ : θ ^ 2 = d) :
    differentIdeal ℤ (integralClosure ℤ K) =
      Ideal.span {if d % 4 = 1 then θ else 2 * θ} := by
  let w : K := if d % 4 = 1 then (1 + (θ : K)) / 2 else θ
  have hs : (θ : K) ^ 2 = d := congrArg Subtype.val hθ
  have hw : w ∈ integralClosure ℤ K := (mem_integralClosure_iff_of_sq_eq hK hs hd hd1 w).mpr
    ⟨0, 1, by simp [w]⟩
  let ω : integralClosure ℤ K := ⟨w, hw⟩
  have hgen : Algebra.adjoin ℤ {ω} = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a, b, he⟩ := (mem_integralClosure_iff_of_sq_eq hK hs hd hd1 _).mp x.2
    have he' : x = (a : integralClosure ℤ K) + b * ω := Subtype.ext he
    rw [he']
    exact Subalgebra.add_mem _ (Subalgebra.intCast_mem _ a)
      (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ b) (Algebra.self_mem_adjoin_singleton ℤ ω))
  rw [differentIdeal_eq_span_derivative_of_adjoin_eq_top ℤ ℚ K ω hgen]
  congr 1
  apply congrArg Set.singleton
  by_cases h : d % 4 = 1
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, d = 4*k+1 := ⟨d/4, by omega⟩
    have hs' : (θ : K) ^ 2 = 4 * k + 1 := by rw [hs, hk]; push_cast; ring
    have hroot : ω ^ 2 + (-1 : ℤ) • ω + (-k) • 1 = 0 := by
      apply Subtype.ext
      simp only [zsmul_eq_mul, mul_one]
      push_cast
      change w ^ 2 + -1 * w + -(k : K) = 0
      simp only [w, h, ite_true]
      linear_combination hs' / 4
    rw [minpoly_eq hK hgen hroot]
    norm_num [h]
    rw [show aeval ω (2 : ℤ[X]) = 2 from map_ofNat _ 2]
    apply Subtype.ext
    push_cast
    change 2 * w + -1 = (θ : K)
    simp [w, h]; ring
  · have hroot : ω ^ 2 + (0 : ℤ) • ω + (-d) • 1 = 0 := by
      have hwθ : ω = θ := Subtype.ext (by simp [ω, w, h])
      simp [hwθ, hθ, zsmul_eq_mul]
    rw [minpoly_eq hK hgen hroot]
    norm_num [h, ω, w]
    exact Or.inl (map_ofNat _ 2)

end NumberField

end
