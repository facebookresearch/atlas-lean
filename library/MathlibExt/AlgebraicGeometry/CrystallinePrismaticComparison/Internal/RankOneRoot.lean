/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Nakayama
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.Data.Finset.Finsupp
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.NumberTheory.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Div

/-!
# Adjoining a rank-one `p`-th root in Witt coordinates

Let `p` be prime and let `Poly p` be the polynomial ring over the `p`-adic integers in the Witt
coordinates of one element. Its Frobenius lift `psi` is given by the Frobenius polynomials of Witt
vectors. The ring `Root p` is `Poly p` viewed as an algebra over itself through `psi`. It is free,
and the monomials with all exponents less than `p` form a basis (`rootBasis`). It carries a
derivation `der` over the image of `psi` with value `1` on the first variable, and a Frobenius lift
`phi` which extends the one of the base and sends the first variable to its `p`-th power.
-/

@[expose] public noncomputable section

open MvPolynomial Finset

namespace MathlibExt.CrystallineComparison.Internal.RankOneRoot

variable (p : ℕ) [hp : Fact p.Prime]

/-- The polynomial ring in the Witt coordinates of one element. -/
abbrev Poly : Type := MvPolynomial ℕ ℤ_[p]

/-- The Frobenius polynomials over the `p`-adic integers. -/
def frob (n : ℕ) : Poly p := map (Int.castRingHom ℤ_[p]) (WittVector.frobeniusPoly p n)

/-- The Frobenius lift in Witt coordinates. -/
def psi : Poly p →ₐ[ℤ_[p]] Poly p := bind₁ (frob p)

/-- For prime `p`, `psi p` sends the variable of index `n` to `frob p n`. -/
@[simp] theorem psi_X (n : ℕ) : psi p (X n) = frob p n := by simp [psi]

/-- For prime `p`, `psi p` sends each Witt polynomial to the next one. -/
theorem psi_witt (n : ℕ) :
    psi p (wittPolynomial p ℤ_[p] n) = wittPolynomial p ℤ_[p] (n + 1) := by
  have h := congrArg (map (Int.castRingHom ℤ_[p]))
    (WittVector.bind₁_frobeniusPoly_wittPolynomial p n)
  rw [map_bind₁, map_wittPolynomial, map_wittPolynomial] at h
  exact h

/-- Reduction of the coefficients modulo `p`. -/
def red : Poly p →+* MvPolynomial ℕ (ZMod p) := map PadicInt.toZMod

/-- For prime `p`, `frob p n` reduces to the `p`-th power of `X n`. -/
theorem red_frob (n : ℕ) : red p (frob p n) = X n ^ p := by
  rw [red, frob, MvPolynomial.map_map, ← WittVector.frobeniusPoly_zmod p n]
  exact congrArg (fun g : ℤ →+* ZMod p => MvPolynomial.map g (WittVector.frobeniusPoly p n))
    (RingHom.ext_int _ _)

/-- For prime `p`, a polynomial with zero reduction is divisible by the constant `p`. -/
theorem dvd_of_red_eq_zero {t : Poly p} (h : red p t = 0) : C (p : ℤ_[p]) ∣ t := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have h1 : PadicInt.toZMod (t.coeff i) = 0 := by
    rw [← coeff_map]
    exact (congrArg (fun s : MvPolynomial ℕ (ZMod p) => s.coeff i) h).trans (by simp)
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton] at h1
  exact h1

/-- The weight of the `n`-th variable is `p ^ n`. -/
private abbrev wt : ℕ → ℕ := fun n => p ^ n

private theorem wittPolynomial_homogeneous (n : ℕ) :
    IsWeightedHomogeneous (wt p) (wittPolynomial p ℤ_[p] n) (p ^ n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow]
  refine IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  refine IsWeightedHomogeneous.C_mul ?_ _
  have h := (isWeightedHomogeneous_X ℤ_[p] (wt p) i).pow (p ^ (n - i))
  have h1 : p ^ (n - i) • wt p i = p ^ n := by
    rw [smul_eq_mul, ← pow_add]
    congr 1
    have := mem_range.mp hi
    omega
  rwa [h1] at h

private theorem frob_homogeneous (n : ℕ) :
    IsWeightedHomogeneous (wt p) (frob p n) (p ^ (n + 1)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := psi_witt p n
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum, sum_range_succ] at h
    simp only [map_mul, map_pow, psi_X, tsub_self, pow_zero, pow_one] at h
    have hC (r : ℤ_[p]) : psi p (C r) = C r := by simp [psi]
    have h1 : C ((p : ℤ_[p]) ^ n) * frob p n =
        wittPolynomial p ℤ_[p] (n + 1) - ∑ i ∈ range n, C ((p : ℤ_[p]) ^ i) *
          frob p i ^ p ^ (n - i) := by
      rw [← h]
      simp only [hC, map_pow]
      ring
    have h2 : IsWeightedHomogeneous (wt p) (C ((p : ℤ_[p]) ^ n) * frob p n) (p ^ (n + 1)) := by
      rw [h1]
      refine (wittPolynomial_homogeneous p (n + 1)).sub
        (IsWeightedHomogeneous.sum _ _ _ fun i hi => IsWeightedHomogeneous.C_mul ?_ _)
      have h3 := (ih i (mem_range.mp hi)).pow (p ^ (n - i))
      have h4 : p ^ (n - i) • p ^ (i + 1) = p ^ (n + 1) := by
        rw [smul_eq_mul, ← pow_add]
        congr 1
        have := mem_range.mp hi
        omega
      rwa [h4] at h3
    intro d hd
    refine h2 (d := d) ?_
    rw [coeff_C_mul]
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hd

/-- The product of powers of Frobenius polynomials and variables with the leading exponents `β`. -/
private def lead (β : ℕ →₀ ℕ) : Poly p := β.prod fun n k => frob p n ^ (k / p) * X n ^ (k % p)

private theorem red_lead (β : ℕ →₀ ℕ) : red p (lead p β) = red p (monomial β 1) := by
  rw [lead, Finsupp.prod, map_prod, monomial_eq, C_1, one_mul, Finsupp.prod, map_prod]
  refine prod_congr rfl fun n _ => ?_
  rw [map_mul, map_pow, map_pow, map_pow, red_frob, red, map_X, ← pow_mul, ← pow_add,
    Nat.div_add_mod]

private theorem lead_homogeneous (β : ℕ →₀ ℕ) :
    IsWeightedHomogeneous (wt p) (lead p β) (Finsupp.weight (wt p) β) := by
  rw [lead, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]
  refine IsWeightedHomogeneous.prod _ _ _ fun n _ => ?_
  have h := ((frob_homogeneous p n).pow (β n / p)).mul
    ((isWeightedHomogeneous_X ℤ_[p] (wt p) n).pow (β n % p))
  have h1 : (β n / p) • p ^ (n + 1) + (β n % p) • wt p n = β n • wt p n := by
    simp only [smul_eq_mul, wt, pow_succ]
    conv_rhs => rw [← Nat.div_add_mod (β n) p]
    ring
  rwa [h1] at h

/-- The endomorphism sending the monomial of exponent `β` to `lead β`. -/
private def leadMap : Poly p →ₗ[ℤ_[p]] Poly p := (basisMonomials ℕ ℤ_[p]).constr ℤ_[p] (lead p)

private theorem leadMap_monomial (β : ℕ →₀ ℕ) : leadMap p (monomial β 1) = lead p β := by
  have h := (basisMonomials ℕ ℤ_[p]).constr_basis ℤ_[p] (lead p) β
  rwa [coe_basisMonomials] at h

private theorem red_leadMap (t : Poly p) : red p (leadMap p t) = red p t := by
  induction t using MvPolynomial.induction_on' with
  | monomial β a =>
    have h : (monomial β a : Poly p) = a • monomial β 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [h, map_smul, leadMap_monomial, smul_eq_C_mul, map_mul, red_lead, ← map_mul,
      ← smul_eq_C_mul]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]

private theorem leadMap_injective : Function.Injective (leadMap p) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  have key (k : ℕ) : ∃ s : Poly p, t = C ((p : ℤ_[p]) ^ k) * s ∧ leadMap p s = 0 := by
    induction k with
    | zero => exact ⟨t, by simp, ht⟩
    | succ k ih =>
      obtain ⟨s, hs, hs0⟩ := ih
      obtain ⟨u, rfl⟩ := dvd_of_red_eq_zero p (t := s) (by rw [← red_leadMap, hs0, map_zero])
      refine ⟨u, by rw [hs, pow_succ, C_mul]; ring, ?_⟩
      rw [← smul_eq_C_mul, map_smul] at hs0
      exact (smul_eq_zero.mp hs0).resolve_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  ext d
  by_contra hne
  replace hne : t.coeff d ≠ 0 := fun h => hne (by rw [h]; simp)
  have h1 (k : ℕ) : (p : ℤ_[p]) ^ k ∣ t.coeff d := by
    obtain ⟨s, hs, _⟩ := key k
    exact ⟨s.coeff d, by rw [hs, coeff_C_mul]⟩
  have h2 : FiniteMultiplicity (p : ℤ_[p]) (t.coeff d) :=
    FiniteMultiplicity.of_prime_left PadicInt.prime_p hne
  exact h2.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) (h1 _)

/-- For prime `p`, only finitely many exponents have a given weight. -/
private theorem finite_weight (d : ℕ) : {β : ℕ →₀ ℕ | Finsupp.weight (wt p) β = d}.Finite := by
  refine Set.Finite.subset (Finset.finsupp (range (d + 1)) fun _ => range (d + 1)).finite_toSet ?_
  intro β hβ
  have h1 (n : ℕ) (hn : n ∈ β.support) : β n * p ^ n ≤ d := by
    rw [← (hβ : Finsupp.weight (wt p) β = d), Finsupp.weight_apply, Finsupp.sum]
    exact single_le_sum (f := fun n => β n • wt p n) (fun _ _ => Nat.zero_le _) hn
  rw [mem_coe, mem_finsupp_iff]
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have h2 := h1 n hn
    have h3 : 0 < β n := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hn)
    have h4 : n < p ^ n := Nat.lt_pow_self hp.out.one_lt
    rw [mem_range]
    nlinarith
  · by_cases h0 : n ∈ β.support
    · have h2 := h1 n h0
      have h4 : 0 < p ^ n := pow_pos hp.out.pos _
      rw [mem_range]
      nlinarith
    · rw [Finsupp.notMem_support_iff.mp h0, mem_range]
      omega

/-- The polynomials of a given weight, as the span of monomials. -/
private def weightSpan (d : ℕ) : Submodule ℤ_[p] (Poly p) :=
  Submodule.span ℤ_[p] ((fun β => (monomial β 1 : Poly p)) '' {β | Finsupp.weight (wt p) β = d})

private theorem weightSpan_fg (d : ℕ) : (weightSpan p d).FG :=
  Submodule.fg_span ((finite_weight p d).image _)

private theorem mem_weightSpan {d : ℕ} {t : Poly p} (ht : IsWeightedHomogeneous (wt p) t d) :
    t ∈ weightSpan p d := by
  rw [t.as_sum]
  refine Submodule.sum_mem _ fun β hβ => ?_
  have h : (monomial β (t.coeff β) : Poly p) = t.coeff β • monomial β 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, ht (mem_support_iff.mp hβ), rfl⟩)

private theorem leadMap_surjective : Function.Surjective (leadMap p) := by
  have key (d : ℕ) : weightSpan p d ≤ LinearMap.range (leadMap p) := by
    refine Submodule.le_of_le_smul_of_le_jacobson (I := Ideal.span {(p : ℤ_[p])})
      (weightSpan_fg p d) ?_ ?_
    · rw [← PadicInt.maximalIdeal_eq_span_p]
      exact (IsLocalRing.ringJacobson_eq_maximalIdeal ℤ_[p]).ge
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨β, hβ, rfl⟩
      obtain ⟨s, hs⟩ := dvd_of_red_eq_zero p (t := monomial β 1 - lead p β)
        (by rw [map_sub, red_lead, sub_self])
      have h1 : IsWeightedHomogeneous (wt p) (monomial β 1 - lead p β : Poly p) d := by
        rw [← (hβ : Finsupp.weight (wt p) β = d)]
        exact (isWeightedHomogeneous_monomial _ _ _ rfl).sub (lead_homogeneous p β)
      have h2 : IsWeightedHomogeneous (wt p) s d := by
        intro e he
        refine h1 (d := e) ?_
        rw [hs, coeff_C_mul]
        exact mul_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero) he
      have h3 : (monomial β 1 : Poly p) = lead p β + (p : ℤ_[p]) • s := by
        rw [smul_eq_C_mul, ← hs]
        ring
      change (monomial β 1 : Poly p) ∈ _
      rw [h3]
      exact Submodule.add_mem_sup ⟨monomial β 1, leadMap_monomial p β⟩
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (mem_weightSpan p h2))
  intro t
  rw [← LinearMap.mem_range, t.as_sum]
  refine Submodule.sum_mem _ fun β _ => ?_
  have h : (monomial β (t.coeff β) : Poly p) = t.coeff β • monomial β 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (key _ (Submodule.subset_span ⟨β, rfl, rfl⟩))

/-! ### The polynomial ring as a free module over itself through the Frobenius lift -/

/-- The polynomial ring, viewed as an algebra over itself through `psi`. -/
def Root : Type := Poly p

/-- The ring `Root p` inherits the commutative ring structure of `Poly p`. -/
instance instCommRingRoot : CommRing (Root p) := inferInstanceAs (CommRing (Poly p))

private instance instAlgebraPadicRoot : Algebra ℤ_[p] (Root p) :=
  inferInstanceAs (Algebra ℤ_[p] (Poly p))

/-- The `Poly p`-algebra structure on `Root p` is given by `psi p`. -/
instance instAlgebraPolyRoot : Algebra (Poly p) (Root p) := (psi p).toRingHom.toAlgebra

/-- The identity map onto the synonym. -/
def toRoot : Poly p ≃+* Root p := RingEquiv.refl _

private instance instIsScalarTowerRoot : IsScalarTower ℤ_[p] (Poly p) (Root p) :=
  IsScalarTower.of_algebraMap_eq fun r => ((psi p).commutes r).symm

/-- Exponents all of whose values are less than `p`. -/
@[ext]
structure Res where
  /-- The underlying exponent. -/
  val : ℕ →₀ ℕ
  /-- Each exponent is strictly less than `p`. -/
  lt : ∀ n, val n < p

/-- The restricted monomials. -/
def resMon (α : Res p) : Root p := toRoot p (monomial α.1 1)

/-- Division with remainder of exponents by `p`. -/
private def resEquiv : (Σ _ : Res p, (ℕ →₀ ℕ)) ≃ (ℕ →₀ ℕ) where
  toFun x := x.1.1 + p • x.2
  invFun β := ⟨⟨β.mapRange (· % p) (Nat.zero_mod p), fun n => by
    rw [Finsupp.mapRange_apply]; exact Nat.mod_lt _ hp.out.pos⟩,
    β.mapRange (· / p) (Nat.zero_div p)⟩
  left_inv x := by
    obtain ⟨⟨α, hα⟩, γ⟩ := x
    have h1 : (α + p • γ).mapRange (· % p) (Nat.zero_mod p) = α := by
      ext n
      simp [Nat.mod_eq_of_lt (hα n)]
    have h2 : (α + p • γ).mapRange (· / p) (Nat.zero_div p) = γ := by
      ext n
      simp [Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (hα n)]
    dsimp only
    congr 1
    exact Res.ext h1
  right_inv β := by
    ext n
    simp [Nat.mod_add_div]

private theorem psi_monomial (γ : ℕ →₀ ℕ) :
    psi p (monomial γ 1) = γ.prod fun n k => frob p n ^ k := by
  rw [monomial_eq, C_1, one_mul, Finsupp.prod, map_prod, Finsupp.prod]
  exact prod_congr rfl fun n _ => by rw [map_pow, psi_X]

private theorem lead_resEquiv (α : Res p) (γ : ℕ →₀ ℕ) :
    lead p (resEquiv p ⟨α, γ⟩) = psi p (monomial γ 1) * monomial α.1 1 := by
  classical
  obtain ⟨α, hα⟩ := α
  rw [psi_monomial, monomial_eq (s := α), C_1, one_mul, lead]
  change (α + p • γ).prod _ = _
  have hs1 : (α + p • γ).support ⊆ α.support ∪ γ.support := by
    refine Finsupp.support_add.trans (union_subset_union (Subset.refl _) Finsupp.support_smul)
  rw [Finsupp.prod_of_support_subset _ hs1 _ (by simp),
    Finsupp.prod_of_support_subset γ (subset_union_right (s₁ := α.support)) _ (by simp),
    Finsupp.prod_of_support_subset α (subset_union_left (s₂ := γ.support)) _ (by simp),
    ← prod_mul_distrib]
  refine prod_congr rfl fun n _ => ?_
  have h1 : (α + p • γ) n = α n + p * γ n := by simp
  rw [h1, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt (hα n), zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hα n)]

/-- Linear combinations of restricted monomials. -/
def resComb : (Res p →₀ Poly p) →ₗ[Poly p] Root p :=
  Finsupp.linearCombination (Poly p) (resMon p)

/-- The additive identification used to compare `resComb` with `leadMap`. -/
private def resLin : (Res p →₀ Poly p) ≃ₗ[ℤ_[p]] Poly p :=
  (Finsupp.basis fun _ : Res p => basisMonomials ℕ ℤ_[p]).equiv (basisMonomials ℕ ℤ_[p])
    (resEquiv p)

private theorem resComb_eq (v : Res p →₀ Poly p) :
    resComb p v = toRoot p (leadMap p (resLin p v)) := by
  let toR : Poly p ≃ₗ[ℤ_[p]] Root p := LinearEquiv.refl _ _
  have h : (resComb p).restrictScalars ℤ_[p] =
      toR.toLinearMap.comp ((leadMap p).comp (resLin p).toLinearMap) := by
    refine (Finsupp.basis fun _ : Res p => basisMonomials ℕ ℤ_[p]).ext fun x => ?_
    obtain ⟨α, γ⟩ := x
    have h1 : (Finsupp.basis fun _ : Res p => basisMonomials ℕ ℤ_[p]) ⟨α, γ⟩ =
        Finsupp.single α (monomial γ 1) := by
      rw [Finsupp.coe_basis, coe_basisMonomials]
    have h2 : resLin p (Finsupp.single α (monomial γ 1)) = monomial (resEquiv p ⟨α, γ⟩) 1 := by
      rw [← h1, resLin, Module.Basis.equiv_apply, coe_basisMonomials]
    rw [h1]
    change resComb p (Finsupp.single α (monomial γ 1)) =
      toRoot p (leadMap p (resLin p (Finsupp.single α (monomial γ 1))))
    rw [h2, leadMap_monomial, lead_resEquiv, resComb, Finsupp.linearCombination_single]
    exact Algebra.smul_def _ _
  exact LinearMap.congr_fun h v

/-- For prime `p`, the linear combination map `resComb p` is bijective. -/
theorem resComb_bijective : Function.Bijective (resComb p) := by
  have h : (resComb p : (Res p →₀ Poly p) → Root p) =
      (toRoot p) ∘ (leadMap p) ∘ (resLin p) := funext (resComb_eq p)
  rw [h]
  exact (toRoot p).bijective.comp
    (Function.Bijective.comp ⟨leadMap_injective p, leadMap_surjective p⟩ (resLin p).bijective)

/-- **The restricted monomials are a basis** of the polynomial ring over itself through the
Frobenius lift. -/
def rootBasis : Module.Basis (Res p) (Poly p) (Root p) :=
  Module.Basis.ofRepr (LinearEquiv.ofBijective (resComb p) (resComb_bijective p)).symm

private theorem rootBasis_apply (α : Res p) : rootBasis p α = resMon p α := by
  rw [rootBasis, Module.Basis.coe_ofRepr, LinearEquiv.symm_symm]
  change resComb p (Finsupp.single α 1) = _
  rw [resComb, Finsupp.linearCombination_single, one_smul]

/-! ### Comparison of maps on Witt polynomials -/

/-- For prime `p`, the Witt polynomial of index `n` is the sum of `p ^ n * X n` and the terms of
indices less than `n`. -/
theorem witt_succ_expand (n : ℕ) : wittPolynomial p ℤ_[p] n =
    C ((p : ℤ_[p]) ^ n) * X n + ∑ i ∈ range n, C ((p : ℤ_[p]) ^ i) * X i ^ p ^ (n - i) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, sum_range_succ, tsub_self, pow_zero, pow_one, add_comm]

/-- Ring maps from `Poly p` to a `p`-torsion-free ring which agree on constants and on the Witt
polynomials are equal. -/
theorem witt_hom_ext {A : Type*} [CommRing A] (hA : ∀ x : A, (p : A) * x = 0 → x = 0)
    {f g : Poly p →+* A} (hC : ∀ r, f (C r) = g (C r))
    (h : ∀ n, f (wittPolynomial p ℤ_[p] n) = g (wittPolynomial p ℤ_[p] n)) : f = g := by
  have hA' (k : ℕ) : ∀ x : A, (p : A) ^ k * x = 0 → x = 0 := by
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ, mul_assoc] at hx
      exact hA x (ih _ hx)
  refine MvPolynomial.ringHom_ext hC fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := h n
    rw [witt_succ_expand, map_add, map_add, map_mul, map_mul, map_sum, map_sum] at h1
    have h2 : ∑ i ∈ range n, f (C ((p : ℤ_[p]) ^ i) * X i ^ p ^ (n - i)) =
        ∑ i ∈ range n, g (C ((p : ℤ_[p]) ^ i) * X i ^ p ^ (n - i)) :=
      sum_congr rfl fun i hi => by
        rw [map_mul, map_mul, map_pow f, map_pow g, ih i (mem_range.mp hi), hC]
    rw [h2, add_left_inj, hC, map_pow, map_natCast, map_pow, map_natCast] at h1
    exact sub_eq_zero.mp (hA' n _ (by rw [mul_sub, h1, sub_self]))

/-! ### The derivation -/

/-- The derivatives of the variables: the first is `1` and the Witt polynomials of positive index
are constants. -/
def dval : ℕ → Poly p
  | 0 => 1
  | n + 1 => -∑ i : Fin (n + 1), X i.1 ^ (p ^ (n + 1 - i.1) - 1) * dval i.1
decreasing_by exact i.2

/-- For prime `p`, the prescribed derivative of the first variable is `1`. -/
theorem dval_zero : dval p 0 = 1 := by rw [dval]

private theorem dval_succ (n : ℕ) :
    dval p (n + 1) = -∑ i ∈ range (n + 1), X i ^ (p ^ (n + 1 - i) - 1) * dval p i := by
  rw [dval, Finset.sum_range]

/-- The derivation of the polynomial ring with these derivatives. -/
def der : Derivation ℤ_[p] (Poly p) (Poly p) := mkDerivation ℤ_[p] (dval p)

private theorem der_witt_term (f : ℕ → Poly p) (i n : ℕ) (hi : i ≤ n) :
    der p (C ((p : ℤ_[p]) ^ i) * f i ^ p ^ (n - i)) =
      C ((p : ℤ_[p]) ^ n) * (f i ^ (p ^ (n - i) - 1) * der p (f i)) := by
  rw [Derivation.leibniz, show der p (C ((p : ℤ_[p]) ^ i)) = 0 from
    (der p).map_algebraMap _, smul_zero, add_zero, Derivation.leibniz_pow, smul_eq_mul,
    smul_eq_mul, nsmul_eq_mul]
  have h : (C ((p : ℤ_[p]) ^ n) : Poly p) = C ((p : ℤ_[p]) ^ i) * ((p ^ (n - i) : ℕ) : Poly p) := by
    rw [← Nat.add_sub_of_le hi, pow_add, C_mul, Nat.add_sub_cancel_left]
    congr 1
    simp
  rw [h]
  ring

private theorem der_witt (n : ℕ) : der p (wittPolynomial p ℤ_[p] (n + 1)) = 0 := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum,
    sum_congr rfl fun i hi => der_witt_term p X i (n + 1) (Nat.lt_succ_iff.mp (mem_range.mp hi)),
    ← mul_sum, sum_range_succ, tsub_self, pow_zero, tsub_self, pow_zero, one_mul]
  simp only [der, mkDerivation_X]
  rw [dval_succ, add_neg_cancel, mul_zero]

private theorem der_frob (n : ℕ) : der p (frob p n) = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h := psi_witt p n
    have hC (r : ℤ_[p]) : psi p (C r) = C r := by simp [psi]
    rw [wittPolynomial_eq_sum_C_mul_X_pow, map_sum] at h
    simp only [map_mul, map_pow, psi_X, hC] at h
    have h1 := congrArg (der p) h
    simp only [← map_pow] at h1
    rw [der_witt, map_sum] at h1
    rw [sum_congr rfl fun i hi =>
      der_witt_term p (frob p) i n (Nat.lt_succ_iff.mp (mem_range.mp hi)),
      sum_range_succ, sum_eq_zero fun i hi => by rw [ih i (mem_range.mp hi), mul_zero, mul_zero],
      zero_add, tsub_self, pow_zero, tsub_self, pow_zero, one_mul] at h1
    refine (mul_eq_zero.mp h1).resolve_left fun h2 => ?_
    exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero) (C_eq_zero.mp h2)

/-- For prime `p`, `der p` vanishes on the image of `psi p`. -/
theorem der_psi (t : Poly p) : der p (psi p t) = 0 := by
  induction t using MvPolynomial.induction_on with
  | C a =>
    have hC : psi p (C a) = C a := by simp [psi]
    rw [hC]
    exact (der p).map_algebraMap a
  | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
  | mul_X t n ht =>
    rw [map_mul, Derivation.leibniz, ht, psi_X, der_frob, smul_zero, smul_zero, add_zero]

/-! ### The Frobenius lift for which the first variable has rank one -/

/-- Values of the Frobenius lift on the variables. -/
def phiVal : ℕ → Poly p
  | 0 => X 0 ^ p
  | n + 1 => rename Nat.succ (frob p n)

/-- The Frobenius lift for which the first variable has rank one. -/
def phi : Poly p →ₐ[ℤ_[p]] Poly p := bind₁ (phiVal p)

/-- For prime `p`, `phi p` sends the first variable to its `p`-th power. -/
theorem phi_X_zero : phi p (X 0) = X 0 ^ p := by simp [phi, phiVal]

/-- For prime `p`, shifting all variable indices up by one intertwines `psi p` with `phi p`. -/
theorem phi_rename (t : Poly p) :
    phi p (rename Nat.succ t) = rename Nat.succ (psi p t) := by
  have h : (phi p).comp (rename Nat.succ) = (rename Nat.succ).comp (psi p) := by
    refine algHom_ext fun n => ?_
    simp [phi, phiVal, psi]
  exact AlgHom.congr_fun h t

/-- For prime `p`, the next Witt polynomial is `X 0 ^ p ^ (n + 1)` plus `p` times the current Witt
polynomial with all indices shifted up by one. -/
theorem witt_rename (n : ℕ) : wittPolynomial p ℤ_[p] (n + 1) =
    X 0 ^ p ^ (n + 1) + C (p : ℤ_[p]) * rename Nat.succ (wittPolynomial p ℤ_[p] n) := by
  rw [wittPolynomial_eq_sum_C_mul_X_pow, wittPolynomial_eq_sum_C_mul_X_pow, sum_range_succ',
    map_sum, mul_sum, add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right, map_mul, rename_C, map_pow (rename Nat.succ), rename_X, pow_succ',
      C_mul, mul_assoc]

private theorem phi_witt (n : ℕ) :
    phi p (wittPolynomial p ℤ_[p] (n + 1)) = wittPolynomial p ℤ_[p] (n + 2) := by
  have hC (r : ℤ_[p]) : phi p (C r) = C r := by simp [phi]
  rw [witt_rename p n, map_add, map_mul, hC, map_pow, phi_X_zero, phi_rename, psi_witt,
    witt_rename p (n + 1), ← pow_mul, ← pow_succ']

private theorem poly_torsionFree (x : Poly p) (hx : (p : Poly p) * x = 0) : x = 0 :=
  (mul_eq_zero.mp hx).resolve_left (Nat.cast_ne_zero.mpr hp.out.ne_zero)

/-- For prime `p`, `phi p` and `psi p` agree on the image of `psi p`. -/
theorem phi_psi (t : Poly p) : phi p (psi p t) = psi p (psi p t) := by
  have h : ((phi p).comp (psi p)).toRingHom = ((psi p).comp (psi p)).toRingHom := by
    refine witt_hom_ext p (poly_torsionFree p) (fun r => ?_) fun n => ?_
    · simp [phi, psi]
    · change phi p (psi p _) = psi p (psi p _)
      rw [psi_witt, phi_witt, psi_witt]
  exact RingHom.congr_fun h t

/-- For prime `p`, reducing `phi p t` gives the `p`-th power of the reduction of `t`. -/
theorem red_phi (t : Poly p) : red p (phi p t) = red p t ^ p := by
  have h : (red p).comp (phi p).toRingHom =
      (frobenius (MvPolynomial ℕ (ZMod p)) p).comp (red p) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun n => ?_
    · change red p (phi p (C r)) = red p (C r) ^ p
      have hC : phi p (C r) = C r := by simp [phi]
      rw [hC, red, map_C, ← C_pow, ZMod.pow_card]
    · change red p (phi p (X n)) = red p (X n) ^ p
      rw [red, map_X]
      cases n with
      | zero => rw [phi_X_zero, map_pow, map_X]
      | succ n =>
        have h1 : phi p (X (n + 1)) = rename Nat.succ (frob p n) := by simp [phi, phiVal]
        rw [h1, map_rename]
        have h2 := red_frob p n
        rw [red] at h2
        rw [h2, map_pow, rename_X]
  exact RingHom.congr_fun h t

end MathlibExt.CrystallineComparison.Internal.RankOneRoot

end

/-!
## Extensions by a rank-one `p`-th root

Let `B` be a `p`-torsion-free algebra over the `p`-adic integers with a Frobenius lift `φ`. Every
element of `B` has Witt coordinates (`coord_spec`). They define a map from `Poly p` to `B`, and
`Ext` is the base change of `Root p` along this map: a `B`-algebra free as a `B`-module
(`Ext.basis`), with a derivation over `B` (`Ext.der`).
-/

@[expose] public noncomputable section

open MvPolynomial Finset TensorProduct

namespace MathlibExt.CrystallineComparison.Internal.RankOneRoot

variable (p : ℕ) [hp : Fact p.Prime]

section Coordinates

variable {B : Type} [CommRing B] [Algebra ℤ_[p] B] (φ : B →ₐ[ℤ_[p]] B)

open Classical in
/-- Candidate Witt coordinates of `y`, choosing a quotient by `p ^ n` at step `n` when one exists
and zero otherwise. For a Frobenius lift, they satisfy `coord_spec`. -/
def coord (y : B) : ℕ → B
  | n =>
    if h : ∃ z, (p : B) ^ n * z = φ^[n] y - ∑ i : Fin n, (p : B) ^ i.1 * coord y i.1 ^ p ^ (n - i.1)
    then h.choose else 0
decreasing_by exact i.2

/-- For prime `p` and a Frobenius lift `φ` on a `ℤ_[p]`-algebra, the ghost sum of index `n` of the
coordinates of `y` equals the `n`-fold iterate of `φ` at `y`. -/
theorem coord_spec (hφ : ∀ x, (p : B) ∣ φ x - x ^ p) (y : B) (n : ℕ) :
    ∑ i ∈ range (n + 1), (p : B) ^ i * coord p φ y i ^ p ^ (n - i) = φ^[n] y := by
  have key (n : ℕ) (h : ∃ z, (p : B) ^ n * z =
      φ^[n] y - ∑ i : Fin n, (p : B) ^ i.1 * coord p φ y i.1 ^ p ^ (n - i.1)) :
      ∑ i ∈ range (n + 1), (p : B) ^ i * coord p φ y i ^ p ^ (n - i) = φ^[n] y := by
    have h1 : (p : B) ^ n * coord p φ y n =
        φ^[n] y - ∑ i : Fin n, (p : B) ^ i.1 * coord p φ y i.1 ^ p ^ (n - i.1) := by
      rw [coord, dite_eq_left h]
      exact h.choose_spec
    rw [sum_range_succ, tsub_self, pow_zero, pow_one, h1, ← Finset.sum_range
      (fun i => (p : B) ^ i * coord p φ y i ^ p ^ (n - i))]
    ring
  induction n with
  | zero => exact key 0 ⟨y, by simp⟩
  | succ n ih =>
    apply key
    rw [← Finset.sum_range (fun i => (p : B) ^ i * coord p φ y i ^ p ^ (n + 1 - i))]
    have h1 : φ^[n + 1] y =
        ∑ i ∈ range (n + 1), (p : B) ^ i * φ (coord p φ y i) ^ p ^ (n - i) := by
      rw [Function.iterate_succ_apply', ← ih, map_sum]
      exact sum_congr rfl fun i _ => by simp
    have h2 : (p : B) ^ (n + 1) ∣ φ^[n + 1] y -
        ∑ i ∈ range (n + 1), (p : B) ^ i * coord p φ y i ^ p ^ (n + 1 - i) := by
      rw [h1, ← sum_sub_distrib]
      refine dvd_sum fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [← mul_sub]
      have h3 := dvd_sub_pow_of_dvd_sub (hφ (coord p φ y i)) (n - i)
      have h4 : (coord p φ y i ^ p) ^ p ^ (n - i) = coord p φ y i ^ p ^ (n + 1 - i) := by
        rw [← pow_mul, ← pow_succ', Nat.succ_sub hi']
      rw [h4] at h3
      have h5 : (p : B) ^ (n + 1) = (p : B) ^ i * (p : B) ^ (n - i + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h5]
      exact mul_dvd_mul_left _ h3
    obtain ⟨z, hz⟩ := h2
    exact ⟨z, hz.symm⟩

/-- The algebra map from `Poly p` given by evaluation at `coord p φ y`. -/
def coordHom (y : B) : Poly p →ₐ[ℤ_[p]] B := aeval (coord p φ y)

/-- For prime `p` and a Frobenius lift `φ` on a `ℤ_[p]`-algebra, `coordHom p φ y` sends the Witt
polynomial of index `n` to the `n`-fold iterate of `φ` at `y`. -/
theorem coordHom_witt (hφ : ∀ x, (p : B) ∣ φ x - x ^ p) (y : B) (n : ℕ) :
    coordHom p φ y (wittPolynomial p ℤ_[p] n) = φ^[n] y := by
  rw [← coord_spec p φ hφ y n, wittPolynomial_eq_sum_C_mul_X_pow, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow (coordHom p φ y), coordHom, aeval_X, aeval_C, map_pow, map_natCast]

/-- For prime `p` and a Frobenius lift `φ` on a `ℤ_[p]`-algebra, `coordHom p φ y` sends `X 0` to
`y`. -/
theorem coordHom_X_zero (hφ : ∀ x, (p : B) ∣ φ x - x ^ p) (y : B) :
    coordHom p φ y (X 0) = y := by
  have h := coordHom_witt p φ hφ y 0
  rwa [wittPolynomial_zero] at h

/-- For prime `p` and a `p`-torsion-free `ℤ_[p]`-algebra with Frobenius lift `φ`, `coordHom p φ y`
intertwines `psi p` and `φ`. -/
theorem coordHom_psi (hB : ∀ x : B, (p : B) * x = 0 → x = 0)
    (hφ : ∀ x, (p : B) ∣ φ x - x ^ p) (y : B) (t : Poly p) :
    φ (coordHom p φ y t) = coordHom p φ y (psi p t) := by
  have h : (φ.comp (coordHom p φ y)).toRingHom = ((coordHom p φ y).comp (psi p)).toRingHom := by
    refine witt_hom_ext p hB (fun r => ?_) fun n => ?_
    · exact ((φ.comp (coordHom p φ y)).commutes r).trans
        (((coordHom p φ y).comp (psi p)).commutes r).symm
    · change φ (coordHom p φ y _) = coordHom p φ y (psi p _)
      rw [psi_witt, coordHom_witt p φ hφ, coordHom_witt p φ hφ, Function.iterate_succ_apply']
  exact RingHom.congr_fun h t

end Coordinates

/-! ### The extension -/

/-- The derivation, as a linear map over the base. -/
def derRoot : Root p →ₗ[Poly p] Root p where
  toFun t := toRoot p (der p ((toRoot p).symm t))
  map_add' s t := by rw [map_add, map_add, map_add]
  map_smul' f t := by
    have h : (toRoot p).symm (f • t) = psi p f * (toRoot p).symm t := by
      rw [Algebra.smul_def, map_mul]
      rfl
    rw [h, Derivation.leibniz, der_psi, smul_zero, add_zero, smul_eq_mul, map_mul]
    exact (Algebra.smul_def f (toRoot p (der p ((toRoot p).symm t)))).symm

section Extension

variable {p} {B : Type} [CommRing B] (χ : Poly p →+* B)

/-- The ring `B`, viewed as an algebra over the universal ring through `χ`. -/
def Base (_ : Poly p →+* B) : Type := B

/-- The ring `Base χ` inherits the commutative ring structure of `B`. -/
instance instCommRingBase : CommRing (Base χ) := inferInstanceAs (CommRing B)

/-- The `Poly p`-algebra structure on `Base χ` is induced by `χ`. -/
instance instAlgebraPolyBase : Algebra (Poly p) (Base χ) := χ.toAlgebra

/-- The base change of the universal extension along `χ`. -/
def Ext : Type := Base χ ⊗[Poly p] Root p

/-- The extension `Ext χ` carries the commutative ring structure of the tensor product. -/
instance instCommRingExt : CommRing (Ext χ) :=
  inferInstanceAs (CommRing (Base χ ⊗[Poly p] Root p))

/-- The extension `Ext χ` is a `B`-algebra via the base factor. -/
instance instAlgebraExt : Algebra B (Ext χ) :=
  inferInstanceAs (Algebra (Base χ) (Base χ ⊗[Poly p] Root p))

/-- The map from the universal ring to the extension. -/
def var : Poly p →+* Ext χ :=
  ((Algebra.TensorProduct.includeRight : Root p →ₐ[Poly p] Base χ ⊗[Poly p] Root p).toRingHom).comp
    (toRoot p).toRingHom

/-- For prime `p`, `var χ` composed with `psi p` is `χ` followed by the structure map into `Ext
χ`. -/
theorem var_psi (t : Poly p) : var χ (psi p t) = algebraMap B (Ext χ) (χ t) :=
  (Algebra.TensorProduct.includeRight : Root p →ₐ[Poly p] Base χ ⊗[Poly p] Root p).commutes t

private theorem algebraMap_mul_var (b : B) (t : Poly p) :
    algebraMap B (Ext χ) b * var χ t = ((show Base χ from b) ⊗ₜ[Poly p] toRoot p t :) := by
  have h : ((show Base χ from b) ⊗ₜ[Poly p] (1 : Root p)) * ((1 : Base χ) ⊗ₜ[Poly p] toRoot p t) =
      ((show Base χ from b) ⊗ₜ[Poly p] toRoot p t : Base χ ⊗[Poly p] Root p) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  exact h

/-- Induction on `Ext χ` by products of a base element with a universal polynomial and by addition.
-/
@[elab_as_elim]
theorem Ext.induction {motive : Ext χ → Prop} (x : Ext χ)
    (mul : ∀ (b : B) (t : Poly p), motive (algebraMap B (Ext χ) b * var χ t))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive x := by
  refine TensorProduct.inductionOn (motive := motive) x (fun b t => ?_) add
  have h : algebraMap B (Ext χ) b * var χ ((toRoot p).symm t) = (b ⊗ₜ[Poly p] t :) :=
    algebraMap_mul_var χ b ((toRoot p).symm t)
  exact h ▸ mul b ((toRoot p).symm t)

section Lift

variable {D : Type} [CommRing D] (h : B →+* D) (θ : Poly p →+* D)
    (H : ∀ t, θ (psi p t) = h (χ t))

/-- Ring maps out of the extension. -/
def Ext.lift : Ext χ →+* D :=
  letI := (h.comp χ).toAlgebra
  ((Algebra.TensorProduct.productMap (R := Poly p) (A := Base χ) (B := Root p) (S := D)
    { (show Base χ →+* D from h) with commutes' := fun _ => rfl }
    { θ.comp (toRoot p).symm.toRingHom with commutes' := H }).toRingHom :
      Base χ ⊗[Poly p] Root p →+* D)

/-- For compatible ring maps `h` and `θ`, the lift to `Ext χ` restricts to `h` on the base. -/
@[simp] theorem Ext.lift_algebraMap (b : B) :
    Ext.lift χ h θ H (algebraMap B (Ext χ) b) = h b := by
  let := (h.comp χ).toAlgebra
  exact Algebra.TensorProduct.productMap_left_apply (R := Poly p) (A := Base χ) (B := Root p)
    { (show Base χ →+* D from h) with commutes' := fun _ => rfl }
    { θ.comp (toRoot p).symm.toRingHom with commutes' := H } b

/-- For compatible ring maps `h` and `θ`, the lift to `Ext χ` composed with `var χ` is `θ`. -/
@[simp] theorem Ext.lift_var (t : Poly p) : Ext.lift χ h θ H (var χ t) = θ t := by
  let := (h.comp χ).toAlgebra
  exact Algebra.TensorProduct.productMap_right_apply (R := Poly p) (A := Base χ) (B := Root p)
    { (show Base χ →+* D from h) with commutes' := fun _ => rfl }
    { θ.comp (toRoot p).symm.toRingHom with commutes' := H } (toRoot p t)

end Lift

/-- The restricted monomials are a basis of the extension. -/
def Ext.basis : Module.Basis (Res p) B (Ext χ) :=
  (Algebra.TensorProduct.basis (Base χ) (rootBasis p) :
    Module.Basis (Res p) (Base χ) (Base χ ⊗[Poly p] Root p))

/-- The basis vector indexed by `α : Res p` is the image of the monomial of exponent `α` and
coefficient `1`. -/
theorem Ext.basis_apply (α : Res p) : Ext.basis χ α = var χ (monomial α.1 1) := by
  change Algebra.TensorProduct.basis (Base χ) (rootBasis p) α = _
  rw [Algebra.TensorProduct.basis_apply, rootBasis_apply]
  rfl

/-- The derivation of the extension over the base. -/
def Ext.der : Ext χ →ₗ[B] Ext χ :=
  ((derRoot p).baseChange (Base χ) :
    Base χ ⊗[Poly p] Root p →ₗ[Base χ] Base χ ⊗[Poly p] Root p)

/-- The derivation of `Ext χ` sends `b` times the image of `t` to `b` times the image of `der p
t`. -/
theorem Ext.der_mul_var (b : B) (t : Poly p) :
    Ext.der χ (algebraMap B (Ext χ) b * var χ t) =
      algebraMap B (Ext χ) b * var χ (RankOneRoot.der p t) := by
  rw [algebraMap_mul_var, algebraMap_mul_var]
  exact LinearMap.baseChange_tmul (derRoot p) (show Base χ from b) (toRoot p t)

private theorem Ext.der_var (t : Poly p) : Ext.der χ (var χ t) = var χ (RankOneRoot.der p t) := by
  have h := Ext.der_mul_var χ 1 t
  rwa [map_one, one_mul, one_mul] at h

private theorem Ext.der_algebraMap (b : B) : Ext.der χ (algebraMap B (Ext χ) b) = 0 := by
  have h := Ext.der_mul_var χ b 1
  rwa [map_one, mul_one, Derivation.map_one_eq_zero, map_zero, mul_zero] at h

private theorem Ext.der_mul (x y : Ext χ) :
    Ext.der χ (x * y) = x * Ext.der χ y + y * Ext.der χ x := by
  refine Ext.induction χ x (fun b s => ?_) fun x x' hx hx' => ?_
  · refine Ext.induction χ y (fun c t => ?_) fun y y' hy hy' => ?_
    · have h : algebraMap B (Ext χ) b * var χ s * (algebraMap B (Ext χ) c * var χ t) =
          algebraMap B (Ext χ) (b * c) * var χ (s * t) := by
        rw [map_mul, map_mul]; ring
      rw [h, Ext.der_mul_var, Ext.der_mul_var, Ext.der_mul_var, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, map_add, map_mul, map_mul, map_mul]
      ring
    · rw [mul_add, map_add, hy, hy', map_add]
      ring
  · rw [add_mul, map_add, hx, hx', map_add]
    ring

end Extension

end MathlibExt.CrystallineComparison.Internal.RankOneRoot

end

/-!
## The Poincaré lemma for a rank-one `p`-th root

Let `p` be prime and `B` a commutative ring in which `p = 0`. The derivation of `Ext χ` is
surjective with kernel the image of `B` (`Ext.exists_eq_algebraMap`, `Ext.exists_der_eq`).
-/

@[expose] public noncomputable section

open MvPolynomial Finset

namespace MathlibExt.CrystallineComparison.Internal.RankOneRoot

variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [CommRing B] (χ : Poly p →+* B)

namespace Ext

/-- The `n`-th variable of the extension. -/
private def v (n : ℕ) : Ext χ := var χ (X n)

/-- The derivative of the `n`-th variable. -/
private def g (n : ℕ) : Ext χ := var χ (dval p n)

private theorem der_v (n : ℕ) : der χ (v χ n) = g χ n := by
  rw [v, der_var, RankOneRoot.der, mkDerivation_X, g]

/-- The subalgebra generated by the first `n` variables. -/
private def S (n : ℕ) : Subalgebra B (Ext χ) := Algebra.adjoin B (v χ '' {i | i < n})

private theorem v_mem {i n : ℕ} (h : i < n) : v χ i ∈ S χ n := Algebra.subset_adjoin ⟨i, h, rfl⟩

private theorem S_mono {m n : ℕ} (h : m ≤ n) : S χ m ≤ S χ n :=
  Algebra.adjoin_mono (Set.image_mono fun _ hi => lt_of_lt_of_le hi h)

private theorem g_mem (n : ℕ) : g χ n ∈ S χ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [g, dval_zero, map_one]; exact one_mem _
    | succ n =>
      rw [g, dval_succ, map_neg, map_sum]
      refine neg_mem (sum_mem fun i hi => ?_)
      rw [map_mul, map_pow]
      have hi' := mem_range.mp hi
      exact mul_mem (pow_mem (v_mem χ hi') _) (S_mono χ hi'.le (ih i hi'))

private theorem der_mem {n : ℕ} {t : Ext χ} (ht : t ∈ S χ n) : der χ t ∈ S χ n := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    rw [der_v]
    exact S_mono χ (le_of_lt hi) (g_mem χ i)
  | algebraMap b => rw [der_algebraMap]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx' hy' hx hy => rw [der_mul]; exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

private theorem exists_mem (t : Ext χ) : ∃ n, t ∈ S χ n := by
  refine Ext.induction χ t (fun b f => ?_) fun x y hx hy => ?_
  · suffices h : ∃ n, var χ f ∈ S χ n by
      obtain ⟨n, hn⟩ := h
      exact ⟨n, mul_mem (algebraMap_mem _ _) hn⟩
    induction f using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0, ?_⟩
      have h : (C a : Poly p) = psi p (C a) := by simp [psi]
      rw [h, var_psi]
      exact algebraMap_mem _ _
    | add f f' hf hf' =>
      obtain ⟨n, hn⟩ := hf
      obtain ⟨n', hn'⟩ := hf'
      exact ⟨max n n', by
        rw [map_add]
        exact add_mem (S_mono χ (le_max_left _ _) hn) (S_mono χ (le_max_right _ _) hn')⟩
    | mul_X f i hf =>
      obtain ⟨n, hn⟩ := hf
      exact ⟨max n (i + 1), by
        rw [map_mul]
        exact mul_mem (S_mono χ (le_max_left _ _) hn)
          (S_mono χ (le_max_right _ _) (v_mem χ (Nat.lt_succ_self i)))⟩
  · obtain ⟨n, hn⟩ := hx
    obtain ⟨n', hn'⟩ := hy
    exact ⟨max n n', add_mem (S_mono χ (le_max_left _ _) hn) (S_mono χ (le_max_right _ _) hn')⟩

section CharP

variable (h0 : (p : B) = 0)

include h0

/-- If `p` vanishes in the base ring, it also vanishes in `Ext χ`. -/
theorem natCast_eq_zero : (p : Ext χ) = 0 := by
  have h := congrArg (algebraMap B (Ext χ)) h0
  rwa [map_natCast, map_zero] at h

private theorem v_pow (n : ℕ) : v χ n ^ p = algebraMap B (Ext χ) (χ (X n)) := by
  obtain ⟨q, hq⟩ := dvd_of_red_eq_zero p (t := frob p n - X n ^ p)
    (by rw [map_sub, red_frob, map_pow, red, map_X, sub_self])
  have h1 : frob p n = X n ^ p + C (p : ℤ_[p]) * q := by rw [← hq]; ring
  have h2 := var_psi χ (X n)
  rw [psi_X, h1, map_add, map_mul, map_pow] at h2
  have h3 : var χ (C (p : ℤ_[p])) = 0 := by
    have h4 : (C (p : ℤ_[p]) : Poly p) = (p : Poly p) := map_natCast C p
    rw [h4, map_natCast, natCast_eq_zero χ h0]
  rw [h3, zero_mul, add_zero] at h2
  exact h2

/-- Expansion in the last variable. -/
private theorem exists_expansion {n : ℕ} {t : Ext χ} (ht : t ∈ S χ (n + 1)) :
    ∃ c : ℕ → Ext χ, (∀ k, c k ∈ S χ n) ∧ t = ∑ k ∈ range p, c k * v χ n ^ k := by
  have h1 : t ∈ (Algebra.adjoin (S χ n) {v χ n}).restrictScalars B := by
    have h7 := Algebra.adjoin_union_eq_adjoin_adjoin B (v χ '' {i | i < n}) {v χ n}
    refine h7 ▸ Algebra.adjoin_mono ?_ ht
    rintro _ ⟨i, hi, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact Or.inl ⟨i, h, rfl⟩
    · exact Or.inr rfl
  rw [Subalgebra.mem_restrictScalars, Algebra.adjoin_singleton_eq_range_aeval] at h1
  obtain ⟨f, hf⟩ := h1
  let c : S χ n := algebraMap B (S χ n) (χ (X n))
  let m : Polynomial (S χ n) := Polynomial.X ^ p - Polynomial.C c
  have hm : m.Monic := Polynomial.monic_X_pow_sub_C c hp.out.ne_zero
  have hroot : Polynomial.aeval (v χ n) m = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, v_pow χ h0, sub_eq_zero]
    rfl
  have h2 : Polynomial.aeval (v χ n) (f %ₘ m) = t := by
    rw [← hf]
    have h3 := congrArg (Polynomial.aeval (v χ n)) (Polynomial.modByMonic_add_div f m)
    rw [map_add, map_mul, hroot, zero_mul, add_zero] at h3
    exact h3
  by_cases hn : Nontrivial (S χ n)
  · have h3 : (f %ₘ m).natDegree < p := by
      have h4 := Polynomial.natDegree_modByMonic_lt f hm (by
        intro h5
        have h6 := congrArg Polynomial.natDegree h5
        rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_one] at h6
        exact hp.out.ne_zero h6)
      rwa [Polynomial.natDegree_X_pow_sub_C] at h4
    refine ⟨fun k => ((f %ₘ m).coeff k : S χ n), fun k => Subtype.property _, ?_⟩
    rw [← h2, Polynomial.aeval_eq_sum_range' h3]
    rfl
  · have h4 : (1 : S χ n) = 0 := by
      rw [not_nontrivial_iff_subsingleton] at hn
      exact Subsingleton.elim _ _
    have h5 : (1 : Ext χ) = 0 := congrArg Subtype.val h4
    refine ⟨fun _ => 0, fun _ => zero_mem _, ?_⟩
    rw [← mul_one t, h5, mul_zero]
    simp

omit h0 in
private theorem basis_mul_v (α : Res p) (n j : ℕ) (hα : α.1 n = 0) (hj : j < p) :
    ∃ β : Res p, β.1 = α.1 + Finsupp.single n j ∧ basis χ α * v χ n ^ j = basis χ β := by
  refine ⟨⟨α.1 + Finsupp.single n j, fun i => ?_⟩, rfl, ?_⟩
  · rw [Finsupp.add_apply]
    by_cases h : i = n
    · subst h
      rw [hα, zero_add, Finsupp.single_eq_same]
      exact hj
    · rw [Finsupp.single_eq_of_ne h, add_zero]
      exact α.2 i
  · rw [basis_apply, basis_apply, v, ← map_pow, ← map_mul, X_pow_eq_monomial, monomial_mul_monomial,
      one_mul]

/-- Span of the restricted monomials in the first `n` variables. -/
private def N (n : ℕ) : Submodule B (Ext χ) :=
  Submodule.span B (basis χ '' {α | ∀ i, n ≤ i → α.1 i = 0})

private theorem S_le_N (n : ℕ) : Subalgebra.toSubmodule (S χ n) ≤ N χ n := by
  induction n with
  | zero =>
    intro t ht
    have h1 : S χ 0 = ⊥ := by
      rw [S]
      have h2 : {i : ℕ | i < 0} = ∅ := by ext i; simp
      rw [h2, Set.image_empty, Algebra.adjoin_empty]
    rw [Subalgebra.mem_toSubmodule, h1, Algebra.mem_bot] at ht
    obtain ⟨b, rfl⟩ := ht
    rw [Algebra.algebraMap_eq_smul_one]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨0, fun _ => hp.out.pos⟩,
      fun _ _ => rfl, ?_⟩)
    rw [basis_apply]
    exact map_one _
  | succ n ih =>
    intro t ht
    obtain ⟨c, hc, rfl⟩ := exists_expansion χ h0 (n := n) (t := t) ht
    refine Submodule.sum_mem _ fun k hk => ?_
    have h1 : c k ∈ N χ n := ih (hc k)
    rw [N] at h1
    generalize c k = z at h1 ⊢
    induction h1 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨α, hα, rfl⟩ := hx
      obtain ⟨β, hβ, h2⟩ := basis_mul_v χ α n k (hα n le_rfl) (mem_range.mp hk)
      rw [h2]
      refine Submodule.subset_span ⟨β, fun i hi => ?_, rfl⟩
      rw [hβ, Finsupp.add_apply, hα i (by omega), Finsupp.single_eq_of_ne (by omega), add_zero]
    | zero => rw [zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
    | smul b x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

omit h0 in
open Classical in
/-- The projection onto the coefficient of the `k`-th power of the `n`-th variable. -/
private def coeffMap (n k : ℕ) : Ext χ →ₗ[B] Ext χ :=
  (basis χ).constr B fun α => if α.1 n = k then
    basis χ ⟨α.1.erase n, fun i => by
      by_cases h : i = n
      · rw [h, Finsupp.erase_same]; exact hp.out.pos
      · rw [Finsupp.erase_ne h]; exact α.2 i⟩ else 0

private theorem coeffMap_mul (n k j : ℕ) (hj : j < p) {t : Ext χ} (ht : t ∈ S χ n) :
    coeffMap χ n k (t * v χ n ^ j) = if j = k then t else 0 := by
  have h1 : t ∈ N χ n := S_le_N χ h0 n ht
  clear ht
  rw [N] at h1
  induction h1 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, hα, rfl⟩ := hx
    obtain ⟨β, hβ, h2⟩ := basis_mul_v χ α n j (hα n le_rfl) hj
    rw [h2, coeffMap, Module.Basis.constr_basis]
    have h3 : β.1 n = j := by
      rw [hβ, Finsupp.add_apply, hα n le_rfl, zero_add, Finsupp.single_eq_same]
    rw [h3]
    split_ifs
    · congr 1
      refine Res.ext ?_
      change β.1.erase n = α.1
      rw [hβ, Finsupp.erase_add, Finsupp.erase_single, add_zero, Finsupp.erase_of_notMem_support]
      rw [Finsupp.notMem_support_iff]
      exact hα n le_rfl
    · rfl
  | zero => rw [zero_mul, map_zero, ite_self]
  | add x y _ _ hx hy =>
    rw [add_mul, map_add, hx, hy]
    split_ifs <;> simp
  | smul b x _ hx =>
    rw [smul_mul_assoc, map_smul, hx]
    split_ifs <;> simp

/-- Uniqueness of the expansion in the last variable. -/
private theorem expansion_unique {n : ℕ} {c d : ℕ → Ext χ} (hc : ∀ k, c k ∈ S χ n)
    (hd : ∀ k, d k ∈ S χ n) (h : ∑ k ∈ range p, c k * v χ n ^ k = ∑ k ∈ range p, d k * v χ n ^ k)
    (k : ℕ) (hk : k < p) : c k = d k := by
  have h1 (e : ℕ → Ext χ) (he : ∀ k, e k ∈ S χ n) :
      coeffMap χ n k (∑ j ∈ range p, e j * v χ n ^ j) = e k := by
    rw [map_sum, sum_congr rfl fun j hj => coeffMap_mul χ h0 n k j (mem_range.mp hj) (he j),
      sum_ite_eq' (range p) k e, ite_eq_left (mem_range.mpr hk)]
  rw [← h1 c hc, ← h1 d hd, h]

/-- If `p` is prime and vanishes in `B`, every positive integer less than `p` is invertible in `B`.
-/
private theorem exists_natCast_mul (m : ℕ) (h1 : 0 < m) (h2 : m < p) :
    ∃ u : B, (m : B) * u = 1 := by
  have h3 : Nat.Coprime m p := Nat.Coprime.symm
    ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => absurd (Nat.le_of_dvd h1 h) (by omega))
  obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (by simpa using h3 : Int.gcd m p = 1)
  refine ⟨(a : B), ?_⟩
  have h4 := congrArg (Int.cast : ℤ → B) hab
  push_cast at h4
  rw [h0, mul_zero, add_zero] at h4
  rw [mul_comm]
  exact h4

/-- The derivative of an expansion in the last variable. -/
private theorem der_expansion (n : ℕ) (c : ℕ → Ext χ) :
    der χ (∑ k ∈ range p, c k * v χ n ^ k) =
      ∑ k ∈ range p, (der χ (c k) + ((k + 1 : ℕ) : Ext χ) * c (k + 1) * g χ n) * v χ n ^ k := by
  have hpow (k : ℕ) : der χ (v χ n ^ k) = (k : Ext χ) * v χ n ^ (k - 1) * g χ n := by
    induction k with
    | zero =>
      have h := der_algebraMap χ 1
      rw [map_one] at h
      simp [h]
    | succ k ih =>
      rw [pow_succ, der_mul, ih, der_v]
      cases k with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; push_cast; ring
  rw [map_sum]
  have h1 (k : ℕ) : der χ (c k * v χ n ^ k) =
      der χ (c k) * v χ n ^ k + (k : Ext χ) * c k * g χ n * v χ n ^ (k - 1) := by
    rw [der_mul, hpow]; ring
  rw [sum_congr rfl fun k _ => h1 k, sum_add_distrib,
    sum_congr rfl fun k (_ : k ∈ range p) => add_mul (der χ (c k)) _ _, sum_add_distrib]
  congr 1
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  have h2 := natCast_eq_zero χ h0
  have h3 : ∑ k ∈ range p, (k : Ext χ) * c k * g χ n * v χ n ^ (k - 1) =
      ∑ k ∈ range (q + 1), (k : Ext χ) * c k * g χ n * v χ n ^ (k - 1) :=
    sum_congr (congrArg range hq) fun _ _ => rfl
  have h4 : ∑ k ∈ range p, ((k + 1 : ℕ) : Ext χ) * c (k + 1) * g χ n * v χ n ^ k =
      ∑ k ∈ range (q + 1), ((k + 1 : ℕ) : Ext χ) * c (k + 1) * g χ n * v χ n ^ k :=
    sum_congr (congrArg range hq) fun _ _ => rfl
  rw [h3, h4, sum_range_succ', sum_range_succ _ q]
  have h5 : ((q + 1 : ℕ) : Ext χ) = 0 := by rw [← hq]; exact h2
  rw [h5]
  simp

omit h0 in
/-- The derivative of the next variable, up to elements of the previous subalgebra. -/
private theorem g_succ (n : ℕ) : g χ (n + 1) + v χ n ^ (p - 1) * g χ n ∈ S χ n := by
  have h1 : g χ (n + 1) + v χ n ^ (p - 1) * g χ n =
      -∑ i ∈ range n, v χ i ^ (p ^ (n + 1 - i) - 1) * g χ i := by
    rw [g, dval_succ, map_neg, map_sum, sum_range_succ, Nat.add_sub_cancel_left, pow_one]
    simp only [map_mul, map_pow]
    rw [neg_add, add_assoc]
    change _ + (-(v χ n ^ (p - 1) * g χ n) + v χ n ^ (p - 1) * g χ n) = _
    rw [neg_add_cancel, add_zero]
    rfl
  rw [h1]
  refine neg_mem (sum_mem fun i hi => ?_)
  have hi' := mem_range.mp hi
  exact mul_mem (pow_mem (v_mem χ hi') _) (S_mono χ hi'.le (g_mem χ i))

/-- The inductive statement of the Poincaré lemma. -/
private structure Good (n : ℕ) : Prop where
  ker : ∀ t ∈ S χ n, der χ t = 0 → ∃ b, t = algebraMap B (Ext χ) b
  range : ∀ t ∈ S χ n, ∃ s ∈ S χ n, ∃ b, t = der χ s + algebraMap B (Ext χ) b * g χ n
  unique : ∀ b, ∀ s ∈ S χ n, algebraMap B (Ext χ) b * g χ n = der χ s →
    algebraMap B (Ext χ) b = 0

omit h0 in
private theorem good_zero : Good χ 0 := by
  have h1 (t : Ext χ) (ht : t ∈ S χ 0) : ∃ b, t = algebraMap B (Ext χ) b := by
    have h2 : {i : ℕ | i < 0} = ∅ := by ext i; simp
    rw [S, h2, Set.image_empty, Algebra.adjoin_empty, Algebra.mem_bot] at ht
    obtain ⟨b, rfl⟩ := ht
    exact ⟨b, rfl⟩
  have h2 : g χ 0 = 1 := by rw [g, dval_zero, map_one]
  refine ⟨fun t ht _ => h1 t ht, fun t ht => ?_, fun b s hs h => ?_⟩
  · obtain ⟨b, rfl⟩ := h1 t ht
    exact ⟨0, zero_mem _, b, by rw [h2, map_zero, zero_add, mul_one]⟩
  · obtain ⟨b', rfl⟩ := h1 s hs
    rwa [h2, mul_one, der_algebraMap] at h

private theorem good_succ {n : ℕ} (h : Good χ n) : Good χ (n + 1) := by
  have hvn : v χ n ∈ S χ (n + 1) := v_mem χ (Nat.lt_succ_self n)
  have hle : S χ n ≤ S χ (n + 1) := S_mono χ (Nat.le_succ n)
  have hgn := g_mem χ n
  have hcast (m : ℕ) : algebraMap B (Ext χ) (m : B) = (m : Ext χ) := map_natCast _ _
  have hder (c : ℕ → Ext χ) (hc : ∀ k, c k ∈ S χ n) (k : ℕ) :
      der χ (c k) + ((k + 1 : ℕ) : Ext χ) * c (k + 1) * g χ n ∈ S χ n :=
    add_mem (der_mem χ (hc k)) (mul_mem (mul_mem (by rw [← hcast]; exact algebraMap_mem _ _)
      (hc _)) hgn)
  refine ⟨fun t ht hd => ?_, ?_, fun b s hs he => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := exists_expansion χ h0 ht
    rw [der_expansion χ h0] at hd
    have h1 (k : ℕ) (hk : k < p) :
        der χ (c k) + ((k + 1 : ℕ) : Ext χ) * c (k + 1) * g χ n = 0 :=
      expansion_unique χ h0 (hder c hc) (fun _ => zero_mem _)
        (hd.trans (by simp)) k hk
    have h2 (m : ℕ) : ∀ k, 1 ≤ k → k < p → p ≤ k + m → c k = 0 := by
      induction m with
      | zero => intro k _ h3 h4; omega
      | succ m ih =>
        intro k hk1 hk2 hk3
        have h3 : der χ (c k) = 0 := by
          have h4 := h1 k hk2
          by_cases h5 : k + 1 < p
          · rw [ih (k + 1) (by omega) h5 (by omega), mul_zero, zero_mul, add_zero] at h4
            exact h4
          · have h6 : k + 1 = p := by omega
            rw [h6, natCast_eq_zero χ h0, zero_mul, zero_mul, add_zero] at h4
            exact h4
        obtain ⟨b, hb⟩ := h.ker _ (hc k) h3
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have h4 := h1 j (by omega)
        rw [hb, ← hcast, ← map_mul] at h4
        have h5 := h.unique _ (-c j) (neg_mem (hc j))
          (by rw [map_neg (der χ)]; exact eq_neg_of_add_eq_zero_right h4)
        obtain ⟨u, hu⟩ := exists_natCast_mul h0 (j + 1) (by omega) hk2
        rw [hb]
        calc algebraMap B (Ext χ) b = algebraMap B (Ext χ) (((j + 1 : ℕ) : B) * u * b) := by
              rw [hu, one_mul]
          _ = algebraMap B (Ext χ) (((j + 1 : ℕ) : B) * b) * algebraMap B (Ext χ) u := by
              rw [← map_mul]; congr 1; ring
          _ = 0 := by rw [h5, zero_mul]
    have h3 : ∑ k ∈ range p, c k * v χ n ^ k = c 0 := by
      rw [sum_eq_single_of_mem 0 (mem_range.mpr hp.out.pos), pow_zero, mul_one]
      intro k hk hk0
      rw [h2 p k (Nat.one_le_iff_ne_zero.mpr hk0) (mem_range.mp hk) (by omega), zero_mul]
    rw [h3]
    refine h.ker _ (hc 0) ?_
    have h4 := h1 0 hp.out.pos
    rwa [h2 p 1 le_rfl hp.out.one_lt (by omega), mul_zero, zero_mul, add_zero] at h4
  · have hS (t : Ext χ) (ht : t ∈ S χ n) : ∃ s ∈ S χ (n + 1), t = der χ s := by
      obtain ⟨s, hs, b, rfl⟩ := h.range t ht
      refine ⟨s + algebraMap B (Ext χ) b * v χ n,
        add_mem (hle hs) (mul_mem (algebraMap_mem _ _) hvn), ?_⟩
      rw [map_add, der_mul, der_v, der_algebraMap, mul_zero, add_zero]
    have hpow (k : ℕ) : der χ (v χ n ^ (k + 1)) =
        ((k + 1 : ℕ) : Ext χ) * v χ n ^ k * g χ n := by
      induction k with
      | zero => simp [der_v]
      | succ k ih => rw [pow_succ, der_mul, ih, der_v]; push_cast; ring
    have hlow (k : ℕ) (hk : k + 1 < p) : ∀ t ∈ S χ n, ∃ s ∈ S χ (n + 1),
        t * v χ n ^ k = der χ s := by
      induction k with
      | zero => intro t ht; simpa using hS t ht
      | succ k ih =>
        intro t ht
        obtain ⟨s, hs, b, rfl⟩ := h.range t ht
        obtain ⟨s', hs', h1⟩ := ih (by omega) (((k + 1 : ℕ) : Ext χ) * s * g χ n)
          (mul_mem (mul_mem (by rw [← hcast]; exact algebraMap_mem _ _) hs) hgn)
        obtain ⟨u, hu⟩ := exists_natCast_mul h0 (k + 2) (by omega) hk
        have hu' : ((k + 2 : ℕ) : Ext χ) * algebraMap B (Ext χ) u = 1 := by
          rw [← hcast, ← map_mul, hu, map_one]
        refine ⟨s * v χ n ^ (k + 1) - s' + algebraMap B (Ext χ) (b * u) * v χ n ^ (k + 2),
          add_mem (sub_mem (mul_mem (hle hs) (pow_mem hvn _)) hs')
            (mul_mem (algebraMap_mem _ _) (pow_mem hvn _)), ?_⟩
        rw [map_add, map_sub, der_mul, hpow, ← h1, der_mul, hpow, der_algebraMap, mul_zero,
          add_zero, map_mul]
        linear_combination (-(algebraMap B (Ext χ) b * v χ n ^ (k + 1) * g χ n)) * hu'
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
    have hq1 : 0 < q := by have := hp.out.one_lt; omega
    have htop (t : Ext χ) (ht : t ∈ S χ n) : ∃ s ∈ S χ (n + 1), ∃ b,
        t * v χ n ^ q = der χ s + algebraMap B (Ext χ) b * g χ (n + 1) := by
      obtain ⟨s, hs, b, rfl⟩ := h.range t ht
      obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
      obtain ⟨s', hs', h1⟩ := hlow m (by omega) (((m + 1 : ℕ) : Ext χ) * s * g χ n)
        (mul_mem (mul_mem (by rw [← hcast]; exact algebraMap_mem _ _) hs) hgn)
      have h2 := g_succ χ n
      have h3 : p - 1 = m + 1 := by omega
      rw [h3] at h2
      obtain ⟨s'', hs'', h4⟩ := hS (algebraMap B (Ext χ) b *
        (g χ (n + 1) + v χ n ^ (m + 1) * g χ n)) (mul_mem (algebraMap_mem _ _) h2)
      refine ⟨s * v χ n ^ (m + 1) - s' + s'',
        add_mem (sub_mem (mul_mem (hle hs) (pow_mem hvn _)) hs') hs'', -b, ?_⟩
      rw [map_add, map_sub, der_mul, hpow, ← h1, ← h4, map_neg]
      ring
    intro t ht
    obtain ⟨c, hc, rfl⟩ := exists_expansion χ h0 ht
    have h1 : ∑ k ∈ Finset.range p, c k * v χ n ^ k =
        ∑ k ∈ Finset.range q, c k * v χ n ^ k + c q * v χ n ^ q := by
      rw [← Finset.sum_range_succ, ← hq]
    choose! s hs hs' using fun k (hk : k < q) => hlow k (by omega) (c k) (hc k)
    obtain ⟨s₀, hs₀, b, hb⟩ := htop (c q) (hc q)
    refine ⟨∑ k ∈ Finset.range q, s k + s₀,
      add_mem (sum_mem fun k hk => hs k (Finset.mem_range.mp hk)) hs₀, b, ?_⟩
    rw [h1, hb, map_add, map_sum, add_assoc]
    congr 1
    exact Finset.sum_congr rfl fun k hk => hs' k (Finset.mem_range.mp hk)
  · obtain ⟨c, hc, rfl⟩ := exists_expansion χ h0 hs
    rw [der_expansion χ h0] at he
    have hp1 : p - 1 < p := by have := hp.out.pos; omega
    have hp2 : p - 1 ≠ 0 := by have := hp.out.one_lt; omega
    let r := g χ (n + 1) + v χ n ^ (p - 1) * g χ n
    have hr : r ∈ S χ n := g_succ χ n
    let d : ℕ → Ext χ := fun k => if k = p - 1 then -(algebraMap B (Ext χ) b * g χ n) else
      if k = 0 then algebraMap B (Ext χ) b * r else 0
    have hd (k : ℕ) : d k ∈ S χ n := by
      simp only [d]
      split_ifs
      · exact neg_mem (mul_mem (algebraMap_mem _ _) hgn)
      · exact mul_mem (algebraMap_mem _ _) hr
      · exact zero_mem _
    have h1 : ∑ k ∈ Finset.range p, d k * v χ n ^ k = algebraMap B (Ext χ) b * g χ (n + 1) := by
      rw [← Finset.sum_subset (s₁ := {0, p - 1}) (fun k hk => by
        rw [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]
        omega) (fun k _ hk => by
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [d, hk.1, hk.2]), Finset.sum_pair hp2.symm]
      simp only [d, hp2.symm, ite_true, ite_false, pow_zero, r]
      ring
    have h2 := expansion_unique χ h0 hd (hder c hc) (h1.trans he) (p - 1) hp1
    have h3 : p - 1 + 1 = p := by have := hp.out.pos; omega
    simp only [d, ite_true] at h2
    rw [h3, natCast_eq_zero χ h0, zero_mul, zero_mul, add_zero, ← neg_mul, ← map_neg] at h2
    have h4 := h.unique _ _ (hc _) h2
    rwa [map_neg, neg_eq_zero] at h4

private theorem good (n : ℕ) : Good χ n := by
  induction n with
  | zero => exact good_zero χ
  | succ n ih => exact good_succ χ h0 ih

/-- **Constants.** If `p = 0` in the base, elements of derivative zero come from the base. -/
theorem exists_eq_algebraMap {t : Ext χ} (ht : der χ t = 0) :
    ∃ b, t = algebraMap B (Ext χ) b := by
  obtain ⟨n, hn⟩ := exists_mem χ t
  exact (good χ h0 n).ker t hn ht

/-- **Integration.** If `p = 0` in the base, the derivation of the extension is surjective. -/
theorem exists_der_eq (t : Ext χ) : ∃ s, der χ s = t := by
  obtain ⟨n, hn⟩ := exists_mem χ t
  obtain ⟨s, _, b, rfl⟩ := (good χ h0 n).range t hn
  refine ⟨s + algebraMap B (Ext χ) b * v χ n, ?_⟩
  rw [map_add, der_mul, der_v, der_algebraMap, mul_zero, add_zero]

end CharP

end Ext

end MathlibExt.CrystallineComparison.Internal.RankOneRoot

end
