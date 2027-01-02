/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The universal resolvent of a monic polynomial

For integers `0 < d < n` and `lam`, the polynomial `∏_{|S| = d} (Y - ∑_{k<d} lamᵏ cₖ(S))`, where
`cₖ(S)` are the coefficients of the product of the factors `X - αᵢ`, `i ∈ S`, of a monic polynomial
`∏ᵢ (X - αᵢ)` of degree `n`, has coefficients symmetric in the roots; by the fundamental theorem
of symmetric polynomials it is a universal polynomial in the coefficients. Specializing it commutes
with ring homomorphisms, and a monic factor of degree `d` over a field gives a root.
-/

open Polynomial

namespace MathlibExt.Hilbertian.Internal

/- The resolvent in the roots: `∏_{|S| = d} (Y - ∑_{k<d} lamᵏ cₖ(S))` over the polynomials in `n`
roots. -/
private noncomputable def rootsResolvent (n d : ℕ) (lam : ℤ) :
    Polynomial (MvPolynomial (Fin n) ℤ) :=
  ∏ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
    (X - C (∑ k ∈ Finset.range d, (lam : MvPolynomial (Fin n) ℤ) ^ k *
      (∏ j ∈ S, (X - C (MvPolynomial.X j : MvPolynomial (Fin n) ℤ))).coeff k))

private lemma rootsResolvent_monic (n d : ℕ) (lam : ℤ) : (rootsResolvent n d lam).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _

private lemma rootsResolvent_map {A : Type*} [CommRing A] (n d : ℕ) (lam : ℤ)
    (φ : MvPolynomial (Fin n) ℤ →+* A) :
    (rootsResolvent n d lam).map φ =
      ∏ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        (X - C (∑ k ∈ Finset.range d, (lam : A) ^ k *
          (∏ j ∈ S, (X - C (φ (MvPolynomial.X j)))).coeff k)) := by
  simp only [rootsResolvent, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  refine Finset.prod_congr rfl fun S _ ↦ ?_
  congr 2
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, map_intCast, ← Polynomial.coeff_map]
  congr 2
  simp [Polynomial.map_prod]

private lemma rootsResolvent_coeff_isSymmetric (n d : ℕ) (lam : ℤ) (m : ℕ) :
    ((rootsResolvent n d lam).coeff m).IsSymmetric := by
  intro e
  have h := rootsResolvent_map n d lam (MvPolynomial.rename e).toRingHom
  have h2 : (rootsResolvent n d lam).map (MvPolynomial.rename e).toRingHom =
      rootsResolvent n d lam := by
    rw [h, rootsResolvent]
    refine Finset.prod_equiv (Equiv.finsetCongr e) (fun S ↦ ?_) (fun S _ ↦ ?_)
    · simp [Equiv.finsetCongr_apply, Finset.mem_powersetCard]
    · congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 2
      rw [Equiv.finsetCongr_apply, Finset.prod_map]
      simp [MvPolynomial.rename_X]
  have := congrArg (fun P : Polynomial (MvPolynomial (Fin n) ℤ) ↦ P.coeff m) h2
  simpa [Polynomial.coeff_map] using this

/- **The universal resolvent** (fundamental theorem of symmetric polynomials). There is a monic
polynomial in `Y` with coefficients polynomials over `ℤ` in the coefficients `a₀, …, aₙ₋₁` of a
monic polynomial of degree `n`, which at the coefficients of `∏ᵢ (X - αᵢ)` over a field is
`∏_{|S| = d} (Y - ∑_{k<d} lamᵏ cₖ(S))`, `cₖ(S)` the coefficients of `∏_{i ∈ S} (X - αᵢ)`. -/
theorem exists_universalResolvent (n d : ℕ) (lam : ℤ) :
    ∃ Ψ : Polynomial (MvPolynomial (Fin n) ℤ), Ψ.Monic ∧
      ∀ (K : Type) [Field K] (α : Fin n → K),
        Ψ.map (MvPolynomial.eval₂Hom (Int.castRingHom K)
          (fun i ↦ (∏ j, (X - C (α j))).coeff (i : ℕ))) =
        ∏ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          (X - C (∑ k ∈ Finset.range d, (lam : K) ^ k * (∏ j ∈ S, (X - C (α j))).coeff k)) := by
  classical
  have hlift : rootsResolvent n d lam ∈
      Polynomial.lifts (MvPolynomial.symmetricSubalgebra (Fin n) ℤ).val.toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m
    exact ⟨⟨(rootsResolvent n d lam).coeff m, rootsResolvent_coeff_isSymmetric n d lam m⟩, rfl⟩
  obtain ⟨Φs, hΦs, -, hΦsm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift (rootsResolvent_monic n d lam)
  let eqv := MvPolynomial.esymmAlgEquiv (Fin n) ℤ (Fintype.card_fin n)
  let ρ : MvPolynomial.symmetricSubalgebra (Fin n) ℤ →+* MvPolynomial (Fin n) ℤ :=
    ((MvPolynomial.aeval (fun i : Fin n ↦
      (-1 : MvPolynomial (Fin n) ℤ) ^ ((i : ℕ) + 1) * MvPolynomial.X (Fin.rev i))).comp
        eqv.symm.toAlgHom).toRingHom
  refine ⟨Φs.map ρ, hΦsm.map ρ, fun K _ α ↦ ?_⟩
  have key2 : ((MvPolynomial.eval₂Hom (Int.castRingHom K)
      (fun i : Fin n ↦ (∏ j, (X - C (α j))).coeff (i : ℕ))).comp
        (MvPolynomial.aeval (R := ℤ) (fun i : Fin n ↦
          (-1 : MvPolynomial (Fin n) ℤ) ^ ((i : ℕ) + 1) * MvPolynomial.X (Fin.rev i))).toRingHom) =
      (MvPolynomial.aeval α).toRingHom.comp
        (MvPolynomial.aeval (R := ℤ) (fun i : Fin n ↦
          MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X]
      rw [map_mul, map_pow, map_neg, map_one, MvPolynomial.eval₂Hom_X',
        MvPolynomial.aeval_esymm_eq_multiset_esymm]
      have hprod : (∏ j, (X - C (α j)) : Polynomial K) =
          ((Finset.univ.val.map α).map fun t ↦ X - C t).prod := by
        rw [Multiset.map_map]
        rfl
      have hk : (Fin.rev i : ℕ) ≤ Multiset.card (Finset.univ.val.map α) := by
        simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
        omega
      rw [hprod, Multiset.prod_X_sub_C_coeff _ hk]
      have hc : Multiset.card (Finset.univ.val.map α) - (Fin.rev i : ℕ) = (i : ℕ) + 1 := by
        simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
          Fin.val_rev]
        omega
      rw [hc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have key : (MvPolynomial.eval₂Hom (Int.castRingHom K)
      (fun i : Fin n ↦ (∏ j, (X - C (α j))).coeff (i : ℕ))).comp ρ =
      (MvPolynomial.aeval α).toRingHom.comp
        (MvPolynomial.symmetricSubalgebra (Fin n) ℤ).val.toRingHom := by
    refine RingHom.ext fun p ↦ ?_
    obtain ⟨q, rfl⟩ := eqv.surjective p
    have h1 : ρ (eqv q) = MvPolynomial.aeval (R := ℤ) (fun i : Fin n ↦
        (-1 : MvPolynomial (Fin n) ℤ) ^ ((i : ℕ) + 1) * MvPolynomial.X (Fin.rev i)) q := by
      change MvPolynomial.aeval _ (eqv.symm (eqv q)) = _
      rw [AlgEquiv.symm_apply_apply]
    have h2 : ((eqv q : MvPolynomial.symmetricSubalgebra (Fin n) ℤ) : MvPolynomial (Fin n) ℤ) =
        MvPolynomial.aeval (R := ℤ)
          (fun i : Fin n ↦ MvPolynomial.esymm (Fin n) ℤ ((i : ℕ) + 1)) q :=
      MvPolynomial.esymmAlgHom_apply q
    rw [RingHom.comp_apply, h1, RingHom.comp_apply]
    change _ = MvPolynomial.aeval α ((eqv q : MvPolynomial.symmetricSubalgebra (Fin n) ℤ) :
      MvPolynomial (Fin n) ℤ)
    rw [h2]
    exact RingHom.congr_fun key2 q
  rw [Polynomial.map_map, key, ← Polynomial.map_map, hΦs, rootsResolvent_map]
  simp [MvPolynomial.aeval_X]

/- The universal resolvent of degree `d` and parameter `lam` for monic polynomials of degree
`n`. -/
noncomputable def universalResolvent (n d : ℕ) (lam : ℤ) : Polynomial (MvPolynomial (Fin n) ℤ) :=
  Classical.choose (exists_universalResolvent n d lam)

/- The universal resolvent is monic. -/
theorem universalResolvent_monic (n d : ℕ) (lam : ℤ) : (universalResolvent n d lam).Monic :=
  (Classical.choose_spec (exists_universalResolvent n d lam)).1

/- The universal resolvent at the coefficients of a split polynomial. -/
theorem universalResolvent_map_prod (n d : ℕ) (lam : ℤ) (K : Type) [Field K] (α : Fin n → K) :
    (universalResolvent n d lam).map (MvPolynomial.eval₂Hom (Int.castRingHom K)
        (fun i ↦ (∏ j, (X - C (α j))).coeff (i : ℕ))) =
      ∏ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        (X - C (∑ k ∈ Finset.range d, (lam : K) ^ k * (∏ j ∈ S, (X - C (α j))).coeff k)) :=
  (Classical.choose_spec (exists_universalResolvent n d lam)).2 K α

/- The resolvent for factors of size `d`, formed using the coefficients of `f` below degree `n`
as the coefficients of a monic polynomial of degree `n`, and the integer weight `lam`. -/
public noncomputable def resolventOf {A : Type*} [CommRing A] (n d : ℕ) (lam : ℤ)
    (f : Polynomial A) : Polynomial A :=
  (universalResolvent n d lam).map
    (MvPolynomial.eval₂Hom (Int.castRingHom A) (fun i : Fin n ↦ f.coeff (i : ℕ)))

/- The resolvent is monic. -/
public theorem resolventOf_monic {A : Type*} [CommRing A] (n d : ℕ) (lam : ℤ) (f : Polynomial A) :
    (resolventOf n d lam f).Monic :=
  (universalResolvent_monic n d lam).map _

/- Resolvents commute with ring homomorphisms. -/
public theorem resolventOf_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (n d : ℕ)
    (lam : ℤ) (f : Polynomial A) :
    (resolventOf n d lam f).map φ = resolventOf n d lam (f.map φ) := by
  simp only [resolventOf, Polynomial.map_map]
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro z
    simp
  · intro i
    simp [Polynomial.coeff_map]

/- A multiset of cardinality `d` is the image of a family indexed by `Fin d`. -/
private lemma exists_fin_enum {L : Type*} (m : Multiset L) {d : ℕ} (h : Multiset.card m = d) :
    ∃ β : Fin d → L, Finset.univ.val.map β = m := by
  subst h
  refine ⟨fun i ↦ m.toList.get (Fin.cast (Multiset.length_toList m).symm i), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList m]
  congr 1
  apply List.ext_get
  · simp
  · intro k h1 h2
    simp

/- **Roots of the resolvent from factors.** If a monic `F` of degree `d` divides a monic `f` of
degree `n` over a field, then `∑_{k<d} lamᵏ Fₖ` is a root of the resolvent of `f`: over an
algebraic closure, order the roots of `f` with those of `F` first and use
`universalResolvent_map_prod`. -/
public theorem resolventOf_isRoot_of_dvd {K : Type} [Field K] {n d : ℕ} (lam : ℤ)
    {f F : Polynomial K}
    (hf : f.Monic) (hfn : f.natDegree = n) (hF : F.Monic) (hFd : F.natDegree = d)
    (hdvd : F ∣ f) :
    (resolventOf n d lam f).IsRoot (∑ k ∈ Finset.range d, (lam : K) ^ k * F.coeff k) := by
  classical
  obtain ⟨G, hG⟩ := hdvd
  have hGm : G.Monic := hF.of_mul_monic_left (hG ▸ hf)
  have hdeg : f.natDegree = F.natDegree + G.natDegree := by
    rw [hG, hF.natDegree_mul hGm]
  obtain ⟨e, rfl⟩ : ∃ e, n = d + e := ⟨G.natDegree, by omega⟩
  have hGd : G.natDegree = e := by omega
  let L := AlgebraicClosure K
  obtain ⟨β, hβ⟩ := exists_fin_enum (F.map (algebraMap K L)).roots
    (by rw [IsAlgClosed.card_roots_eq_natDegree, hF.natDegree_map, hFd])
  obtain ⟨γ, hγ⟩ := exists_fin_enum (G.map (algebraMap K L)).roots
    (by rw [IsAlgClosed.card_roots_eq_natDegree, hGm.natDegree_map, hGd])
  have hFsplit : F.map (algebraMap K L) = ∏ i : Fin d, (X - C (β i)) := by
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hF.map _)
      IsAlgClosed.card_roots_eq_natDegree, ← hβ, Multiset.map_map]
    rfl
  have hGsplit : G.map (algebraMap K L) = ∏ i : Fin e, (X - C (γ i)) := by
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hGm.map _)
      IsAlgClosed.card_roots_eq_natDegree, ← hγ, Multiset.map_map]
    rfl
  let α : Fin (d + e) → L := Fin.append β γ
  have hfsplit : f.map (algebraMap K L) = ∏ i, (X - C (α i)) := by
    rw [hG, Polynomial.map_mul, hFsplit, hGsplit, Fin.prod_univ_add]
    simp [α, Fin.append_left, Fin.append_right]
  have hres : resolventOf (d + e) d lam (f.map (algebraMap K L)) =
      ∏ S ∈ (Finset.univ : Finset (Fin (d + e))).powersetCard d,
        (X - C (∑ k ∈ Finset.range d, (lam : L) ^ k * (∏ j ∈ S, (X - C (α j))).coeff k)) := by
    rw [resolventOf, hfsplit]
    exact universalResolvent_map_prod (d + e) d lam L α
  let S₀ : Finset (Fin (d + e)) := Finset.univ.map (Fin.castAddEmb e)
  have hS₀ : S₀ ∈ (Finset.univ : Finset (Fin (d + e))).powersetCard d :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [S₀]⟩
  have hS₀prod : ∏ j ∈ S₀, (X - C (α j)) = F.map (algebraMap K L) := by
    rw [hFsplit]
    simp [S₀, Finset.prod_map, α, Fin.append_left]
  have hrootL : (resolventOf (d + e) d lam (f.map (algebraMap K L))).IsRoot
      (algebraMap K L (∑ k ∈ Finset.range d, (lam : K) ^ k * F.coeff k)) := by
    rw [hres, Polynomial.IsRoot, Polynomial.eval_prod]
    apply Finset.prod_eq_zero hS₀
    rw [hS₀prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
    simp [Polynomial.coeff_map]
  rw [← resolventOf_map, Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply,
    map_eq_zero_iff _ (algebraMap K L).injective] at hrootL
  exact hrootL

/- **Few parameters give a value in a subfield** (Vandermonde). If some coefficient `cₖ`, `k < d`,
is not in the image of `K`, then `∑_{k<d} lamᵏ cₖ` lies in the image of `K` for only finitely many
integers `lam`: values at `d` distinct integers determine the coefficients by interpolation
over `K`. -/
theorem finite_lambda_of_not_mem {K L : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]
    {d : ℕ} (c : ℕ → L) (hc : ∃ k < d, c k ∉ Set.range (algebraMap K L)) :
    {lam : ℤ | ∑ k ∈ Finset.range d, (lam : L) ^ k * c k ∈ Set.range (algebraMap K L)}.Finite := by
  classical
  by_contra hinf
  obtain ⟨t, ht, htcard⟩ := Set.Infinite.exists_subset_card_eq hinf d
  have hv : ∀ lam ∈ t, ∃ w : K, algebraMap K L w =
      ∑ k ∈ Finset.range d, (lam : L) ^ k * c k := fun lam hl ↦ ht hl
  choose! w hw using hv
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let node : ℤ → K := fun lam ↦ (lam : K)
  have hinj : Set.InjOn node t := fun a _ b _ h ↦ Int.cast_injective h
  let P' : Polynomial K := Lagrange.interpolate t node w
  have hdeg' : P'.degree < t.card := Lagrange.degree_interpolate_lt w hinj
  have heval' : ∀ lam ∈ t, P'.eval (lam : K) = w lam := fun lam hl ↦
    Lagrange.eval_interpolate_at_node w hinj hl
  let P : Polynomial L := ∑ k ∈ Finset.range d, C (c k) * X ^ k
  have hdegP : P.degree < d := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun k hk ↦ ?_
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast Finset.mem_range.mp hk
  have hPeval : ∀ lam : ℤ, P.eval (lam : L) = ∑ k ∈ Finset.range d, (lam : L) ^ k * c k := by
    intro lam
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have heq : P'.map (algebraMap K L) = P := by
    apply Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
      (t.image (fun lam : ℤ ↦ (lam : L)))
    · rw [Finset.card_image_of_injective _ Int.cast_injective, htcard]
      refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ hdegP)
      rw [Polynomial.degree_map]
      rwa [htcard] at hdeg'
    · intro x hx
      obtain ⟨lam, hl, rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.eval_map, ← map_intCast (algebraMap K L) lam, Polynomial.eval₂_at_apply,
        heval' lam hl, hw lam hl, map_intCast, hPeval]
  obtain ⟨k, hk, hck⟩ := hc
  apply hck
  refine ⟨P'.coeff k, ?_⟩
  rw [← Polynomial.coeff_map, heq]
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp only [ite_eq_right_iff]
    exact fun h ↦ absurd h.symm hj
  · intro h
    exact absurd (Finset.mem_range.mpr hk) h

/- **Proper factors over a splitting field have a coefficient outside `ℚ(t)`.** If a monic `Q`
over `ℤ[t]`, irreducible over `ℚ[t]`, splits as `∏ᵢ (X - αᵢ)` over a field `L` containing `ℚ(t)`,
then for every set `S` of roots of size strictly between `0` and the degree, some coefficient of
`∏_{i ∈ S} (X - αᵢ)` below the top one is not in `ℚ(t)`: otherwise it is a proper monic factor of
`Q` over `ℚ(t)`, where `Q` is irreducible by Gauss's lemma. -/
theorem exists_coeff_not_mem {Q : Polynomial (Polynomial ℤ)} (hQ : Q.Monic)
    (hirr : Irreducible (Q.map (Polynomial.mapRingHom (Int.castRingHom ℚ))))
    {L : Type*} [Field L] [Algebra (FractionRing (Polynomial ℚ)) L] (α : Fin Q.natDegree → L)
    (hsplit : Q.map ((algebraMap (FractionRing (Polynomial ℚ)) L).comp
      ((algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))).comp
        (Polynomial.mapRingHom (Int.castRingHom ℚ)))) = ∏ i, (X - C (α i)))
    (S : Finset (Fin Q.natDegree)) (hS0 : 0 < S.card) (hSn : S.card < Q.natDegree) :
    ∃ k < S.card, (∏ j ∈ S, (X - C (α j))).coeff k ∉
      Set.range (algebraMap (FractionRing (Polynomial ℚ)) L) := by
  classical
  by_contra! hall
  let K := FractionRing (Polynomial ℚ)
  have hmonS : (∏ j ∈ S, (X - C (α j)) : Polynomial L).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (α j)
  have hdegS : (∏ j ∈ S, (X - C (α j)) : Polynomial L).natDegree = S.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (α j)]
    simp
  have hlift : (∏ j ∈ S, (X - C (α j)) : Polynomial L) ∈ Polynomial.lifts (algebraMap K L) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rcases lt_trichotomy k S.card with hk | rfl | hk
    · exact hall k hk
    · rw [← hdegS, hmonS.coeff_natDegree]
      exact ⟨1, map_one _⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdegS]; exact hk)]
      exact ⟨0, map_zero _⟩
  obtain ⟨g, hg, hgdeg, hgm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hmonS
  let Q₁ : Polynomial K := Q.map ((algebraMap (Polynomial ℚ) K).comp
    (Polynomial.mapRingHom (Int.castRingHom ℚ)))
  have hQ₁ : Q₁ = (Q.map (Polynomial.mapRingHom (Int.castRingHom ℚ))).map
      (algebraMap (Polynomial ℚ) K) := by
    rw [Polynomial.map_map]
  have hQ₁irr : Irreducible Q₁ := by
    rw [hQ₁]
    exact (Polynomial.Monic.irreducible_iff_irreducible_map_fraction_map (K := K)
      (hQ.map _)).mp hirr
  have hdvdL : g.map (algebraMap K L) ∣ Q₁.map (algebraMap K L) := by
    rw [hg, Polynomial.map_map]
    rw [hsplit, ← Finset.prod_mul_prod_compl S]
    exact dvd_mul_right _ _
  have hdvd : g ∣ Q₁ := (Polynomial.map_dvd_map' (algebraMap K L)).mp hdvdL
  obtain ⟨h, hgh⟩ := hdvd
  have hQ₁m : Q₁.Monic := hQ.map _
  have hQ₁deg : Q₁.natDegree = Q.natDegree := hQ.natDegree_map _
  have hhm : h.Monic := hgm.of_mul_monic_left (hgh ▸ hQ₁m)
  have hdeg : Q₁.natDegree = g.natDegree + h.natDegree := by
    rw [hgh, hgm.natDegree_mul hhm]
  rcases hQ₁irr.isUnit_or_isUnit hgh with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hgdeg, hdegS] at this
    omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hgdeg, hdegS] at hdeg
    omega

/- For a monic `Q` over `ℤ[t]` irreducible over `ℚ[t]`, choose an integer `lam` so that the
resolvent for factors of degree `d` has no root in `ℚ[t]`, for every `0 < d < deg Q`. Over a
splitting field the candidates are `∑_{k<d} lamᵏ cₖ(S)`. For each subset `S` of size `d`, some
`cₖ(S)` is not in `ℚ(t)`, so only finitely many weights give a sum in `ℚ(t)` for that subset. -/
public theorem exists_lambda_no_root (Q : Polynomial (Polynomial ℤ)) (hQ : Q.Monic)
    (hirr : Irreducible (Q.map (Polynomial.mapRingHom (Int.castRingHom ℚ)))) :
    ∃ lam : ℤ, ∀ d, 0 < d → d < Q.natDegree → ∀ e : Polynomial ℚ,
      ¬ ((resolventOf Q.natDegree d lam Q).map
        (Polynomial.mapRingHom (Int.castRingHom ℚ))).IsRoot e := by
  classical
  let K := FractionRing (Polynomial ℚ)
  let L := AlgebraicClosure K
  let ψ : Polynomial ℚ →+* L := (algebraMap K L).comp (algebraMap (Polynomial ℚ) K)
  let ι : Polynomial ℤ →+* L := (algebraMap K L).comp ((algebraMap (Polynomial ℚ) K).comp
    (Polynomial.mapRingHom (Int.castRingHom ℚ)))
  have hψι : ψ.comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) = ι := RingHom.comp_assoc _ _ _
  obtain ⟨α, hα⟩ := exists_fin_enum (Q.map ι).roots
    (by rw [IsAlgClosed.card_roots_eq_natDegree, hQ.natDegree_map])
  have hsplit : Q.map ι = ∏ i, (X - C (α i)) := by
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hQ.map _)
      IsAlgClosed.card_roots_eq_natDegree, ← hα, Multiset.map_map]
    rfl
  let T : Finset (Finset (Fin Q.natDegree)) :=
    Finset.univ.filter fun S ↦ 0 < S.card ∧ S.card < Q.natDegree
  let bad : Finset (Fin Q.natDegree) → Set ℤ := fun S ↦
    {lam : ℤ | ∑ k ∈ Finset.range S.card, (lam : L) ^ k * (∏ j ∈ S, (X - C (α j))).coeff k ∈
      Set.range (algebraMap K L)}
  have hbad : (⋃ S ∈ T, bad S).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet T) fun S hS ↦ ?_
    have hS' := (Finset.mem_filter.mp hS).2
    exact finite_lambda_of_not_mem (K := K) _ (exists_coeff_not_mem hQ hirr α hsplit S hS'.1 hS'.2)
  obtain ⟨lam, hlam⟩ := (Set.infinite_univ (α := ℤ)).sdiff hbad |>.nonempty
  refine ⟨lam, fun d hd0 hdn e he ↦ hlam.2 ?_⟩
  have hroot : ((resolventOf Q.natDegree d lam Q).map ι).IsRoot (ψ e) := by
    have h := congrArg ψ he
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Polynomial.map_map,
      hψι] at h
    exact h
  rw [resolventOf_map, hsplit] at hroot
  have hres := universalResolvent_map_prod Q.natDegree d lam L α
  unfold resolventOf at hroot
  rw [hres, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨S, hS, h0⟩ := hroot
  rw [Finset.mem_powersetCard] at hS
  rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at h0
  refine Set.mem_biUnion (x := S) ?_ ?_
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
  · change ∑ k ∈ Finset.range S.card, (lam : L) ^ k * (∏ j ∈ S, (X - C (α j))).coeff k ∈
      Set.range (algebraMap K L)
    rw [hS.2, ← h0]
    exact ⟨algebraMap (Polynomial ℚ) K e, rfl⟩

end MathlibExt.Hilbertian.Internal
