/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SeshadriConstant
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import MathlibExt.AlgebraicGeometry.PointMultiplicity

/-!
# Ciliberto and Miranda's lower bound for the ten-point Seshadri constant

The Lean constant is the supremum over injective
affine ten-point configurations of the infimum of degree over summed
multiplicities.

This module proves `cilibertoMiranda2011LowerBound_wanted`: `seshadriConstant10`, the ten-point
constant in the affine-chart model of `MathlibExt.AlgebraicGeometry.SeshadriConstant`, is at least
`55/174`. The projective chart identification is not formalized here.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.SeshadriConstantWanted

open MathlibExt.AlgebraicGeometry.SeshadriConstant Finset MvPolynomial

/-! ### Ten points with independent coordinates -/

/-- A family of ten points of the complex affine plane, not necessarily distinct. -/
private abbrev TenPoints := Fin 10 → AffinePoint

/-- The twenty coordinates of the ten points are algebraically independent over `ℚ`. -/
private def IsGeneric (p : TenPoints) : Prop :=
  AlgebraicIndependent ℚ fun ij : Fin 10 × Fin 2 => p ij.1 ij.2

/-- For every permutation $\sigma$ of the ten indices there is a field automorphism of
$\mathbb{C}$ that sends both coordinates of the $i$-th point to those of the $\sigma(i)$-th, for
every $i$. -/
private def IsSymmetric (p : TenPoints) : Prop :=
  ∀ σ : Equiv.Perm (Fin 10), ∃ φ : ℂ ≃+* ℂ, ∀ i j, φ (p i j) = p (σ i) j

/-- For every transcendence basis $(x_i)$ of $\mathbb{C}$ over $\mathbb{Q}$ and every permutation
$\sigma$ of its indices, some field automorphism $\varphi$ of $\mathbb{C}$ satisfies
$\varphi(x_i) = x_{\sigma(i)}$ for all $i$. -/
private theorem exists_ringEquiv_of_perm {ι : Type} (x : ι → ℂ) (hx : IsTranscendenceBasis ℚ x)
    (σ : Equiv.Perm ι) : ∃ φ : ℂ ≃+* ℂ, ∀ i, φ (x i) = x (σ i) := by
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis x hx
  let E := hx.1.aevalEquiv
  let a := E.symm.trans ((renameEquiv ℚ σ).trans E)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ a.toRingEquiv, fun i => ?_⟩
  have hv (j : ι) : algebraMap (Algebra.adjoin ℚ (Set.range x)) ℂ (E (X j)) = x j :=
    (hx.1.algebraMap_aevalEquiv _).trans (aeval_X _ _)
  rw [← hv i, IsAlgClosure.equivOfEquiv_algebraMap]
  change algebraMap _ ℂ (E ((renameEquiv ℚ σ) (E.symm (E (X i))))) = _
  rw [E.symm_apply_apply]
  simpa using hv (σ i)

open Cardinal in
/-- Some ten pairwise distinct points have algebraically independent coordinates and satisfy
`IsSymmetric`. -/
private theorem exists_isGeneric :
    ∃ p : TenPoints, IsGeneric p ∧ Function.Injective p ∧ IsSymmetric p := by
  classical
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℂ
  have h := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
    _ hs mk_le_aleph0 (by rw [mk_complex]; exact aleph0_lt_continuum)
  have he : #(Fin 10 × Fin 2) ≤ #s := by
    rw [← h, mk_complex]
    exact mk_le_aleph0.trans aleph0_lt_continuum.le
  obtain ⟨ι⟩ := he
  let p : TenPoints := fun i j => (ι (i, j) : ℂ)
  refine ⟨p, hs.1.comp ι ι.injective, fun i j hij => ?_, fun σ => ?_⟩
  · exact congrArg Prod.fst (ι.injective (Subtype.ext (congrFun hij 0)))
  · let τ := Equiv.prodCongr σ (Equiv.refl (Fin 2))
    obtain ⟨φ, hφ⟩ := exists_ringEquiv_of_perm _ hs (Equiv.Perm.viaEmbedding τ ι)
    refine ⟨φ, fun i j => ?_⟩
    unfold p
    rw [hφ, Equiv.Perm.viaEmbedding_apply]
    rfl

/-- Ten points with algebraically independent coordinates have distinct first coordinates. -/
private theorem IsGeneric.injective_fst {p : TenPoints} (hp : IsGeneric p) :
    Function.Injective fun i => p i 0 := by
  intro i j he
  have h : (i, (0 : Fin 2)) = (j, 0) := AlgebraicIndependent.injective hp he
  exact congrArg Prod.fst h

/-! ### Order of vanishing at a point -/

/-- The exponent vectors of monomials in two variables. -/
private abbrev Exponent := Fin 2 →₀ ℕ

/-- A polynomial $F$ in two variables vanishes to order at least $m$ at $a$ if and only if
$F(x + a)$ has no monomial of degree less than $m$. -/
private theorem le_orderAt_iff {R : Type} [CommRing R] {F : MvPolynomial (Fin 2) R}
    {a : Fin 2 → R} {m : ℕ} : (m : ℕ∞) ≤ F.orderAt a ↔
      ∀ e, monomialDegree e < m → (aeval (fun j => X j + C (a j)) F).coeff e = 0 := by
  have hd (e : Exponent) : monomialDegree e = e.degree := (Finsupp.degree_eq_sum e).symm
  simp only [hd, ← MvPolynomial.coeff_coe]
  exact ⟨fun h e he => MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.mpr he).trans_le h),
    fun h => MvPowerSeries.nat_le_order h⟩

/-- Over a domain, the order of vanishing at a point of a product of two polynomials in two
variables is the sum of their orders of vanishing there. -/
private theorem orderAt_mul {R : Type} [CommRing R] [IsDomain R] (F G : MvPolynomial (Fin 2) R)
    (a : Fin 2 → R) : (F * G).orderAt a = F.orderAt a + G.orderAt a := by
  rw [orderAt, map_mul, MvPolynomial.coe_mul, MvPowerSeries.order_mul]
  rfl

/-- An injective ring homomorphism, applied to the coefficients of a polynomial and to the
coordinates of a point, preserves the order of vanishing. -/
private theorem orderAt_map {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Injective φ) (a : Fin 2 → R) (F : MvPolynomial (Fin 2) R) :
    (MvPolynomial.map φ F).orderAt (fun j => φ (a j)) = F.orderAt a := by
  have h : MvPolynomial.map φ (aeval (fun j => X j + C (a j)) F) =
      aeval (fun j => X j + C (φ (a j))) (MvPolynomial.map φ F) := by
    induction F using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.algebraMap_eq]
    | add F G hF hG => simp only [map_add, hF, hG]
    | mul_X F j hF => simp only [map_mul, hF, aeval_X, map_X, map_add, map_C]
  refine ENat.eq_of_forall_natCast_le_iff fun m => ?_
  simp only [le_orderAt_iff, ← h, coeff_map]
  exact forall₂_congr fun e _ => map_eq_zero_iff _ hφ

/-- The multiplicity of a nonzero plane polynomial at a point is its order of vanishing there. -/
private theorem coe_multiplicity {f : PlanePolynomial} (hf : f ≠ 0) (a : AffinePoint) :
    (SeshadriConstant.multiplicity f a : ℕ∞) = f.orderAt a := by
  refine le_antisymm (le_orderAt_iff.mpr fun e he => ?_) ?_
  · by_contra hn
    exact he.not_ge (multiplicity_le_of_mem_support (mem_support_iff.mpr hn))
  · have hn := support_nonempty.mpr (show shifted f a ≠ 0 from mt shifted_eq_zero_iff.mp hf)
    obtain ⟨e, he, hd⟩ := mem_image.mp
      (min'_mem ((shifted f a).support.image monomialDegree) (image_nonempty.mpr hn))
    rw [SeshadriConstant.multiplicity, dite_eq_left hn, ← hd, monomialDegree,
      ← Finsupp.degree_eq_sum]
    exact MvPowerSeries.order_le (by rw [MvPolynomial.coeff_coe]; exact mem_support_iff.mp he)

/-- The multiplicity of a product of nonzero plane polynomials is the sum of the
multiplicities. -/
private theorem PlanePolynomial.multiplicity_mul {f g : PlanePolynomial} (hf : f ≠ 0) (hg : g ≠ 0)
    (a : AffinePoint) : SeshadriConstant.multiplicity (f * g) a =
      SeshadriConstant.multiplicity f a + SeshadriConstant.multiplicity g a := by
  have h := orderAt_mul f g a
  rw [← coe_multiplicity hf, ← coe_multiplicity hg, ← coe_multiplicity (mul_ne_zero hf hg)] at h
  exact_mod_cast h

/-- Let ten points satisfy `IsSymmetric`. For every nonzero plane polynomial $f$, some nonzero plane
polynomial of degree at most $10 \deg f$ vanishes at each of the ten points to order at least the
sum of the multiplicities of $f$ at the ten points. -/
private theorem exists_equal_orders {p : TenPoints} (hp : IsSymmetric p) (f : PlanePolynomial)
    (hf : f ≠ 0) : ∃ g : PlanePolynomial, g ≠ 0 ∧ g.totalDegree ≤ 10 * f.totalDegree ∧
      ∀ i, ((∑ j, SeshadriConstant.multiplicity f (p j) : ℕ) : ℕ∞) ≤ g.orderAt (p i) := by
  choose σ hσ using fun k : Fin 10 => hp (Equiv.addRight k)
  let F := fun k => MvPolynomial.map (σ k).symm.toRingHom f
  have hs (k) : (F k).support = f.support :=
    MvPolynomial.support_map_of_injective _ (σ k).symm.injective
  have hn (k) : F k ≠ 0 := support_nonempty.mp (by rw [hs]; exact support_nonempty.mpr hf)
  have hv (k i) : (F k).orderAt (p i) = SeshadriConstant.multiplicity f (p (i + k)) := by
    have he : p i = fun j => (σ k).symm (p (i + k) j) := by
      funext j
      exact ((σ k).symm_apply_eq.mpr (hσ k i j).symm).symm
    rw [he]
    exact (orderAt_map (σ k).symm.injective _ f).trans (coe_multiplicity hf _).symm
  refine ⟨∏ k, F k, prod_ne_zero_iff.mpr fun k _ => hn k, ?_, fun i => ?_⟩
  · refine (totalDegree_finsetProd _ _).trans (le_of_eq ?_)
    simp only [totalDegree_eq, hs, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · have hprod (s : Finset (Fin 10)) :
        (∏ k ∈ s, F k).orderAt (p i) = ∑ k ∈ s, (F k).orderAt (p i) := by
      induction s using Finset.cons_induction with
      | empty => simpa using orderAt_C_of_ne_zero (one_ne_zero (α := ℂ)) (p i)
      | cons k s hk ih => rw [prod_cons, sum_cons, orderAt_mul, ih]
    rw [hprod, sum_congr rfl fun k _ => hv k i, ← Nat.cast_sum]
    exact Nat.cast_le.mpr (Equiv.sum_comp (Equiv.addLeft i) fun j =>
      SeshadriConstant.multiplicity f (p j)).ge

/-! ### Curves over the ring of coordinates -/

/-- The exponents of total degree less than $m$. -/
private abbrev ExponentLT (m : ℕ) := {e : Exponent // e 0 + e 1 < m}

/-- The bijection $e \mapsto (e_0, e_1)$ from the exponents of total degree less than $m$ to the
pairs $(i, j)$ with $i < m$ and $j < m - i$. -/
private noncomputable def exponentLTEquiv (m : ℕ) :
    ExponentLT m ≃ (Σ i : Fin m, Fin (m - i.val)) where
  toFun e := ⟨⟨e.val 0, by have := e.property; omega⟩, ⟨e.val 1, by have := e.property; grind⟩⟩
  invFun ij := ⟨Finsupp.single 0 ij.1.val + Finsupp.single 1 ij.2.val, by
    have := ij.2.isLt
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, zero_ne_one, one_ne_zero,
      not_false_eq_true, Finsupp.single_eq_of_ne]
    omega⟩
  left_inv e := by
    apply Subtype.ext
    apply Finsupp.ext
    rw [Fin.forall_fin_two]
    simp
  right_inv := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact Sigma.ext (by simp) ((Fin.heq_ext_iff (by simp)).mpr (by simp))

private noncomputable instance instFintypeExponentLT (m : ℕ) : Fintype (ExponentLT m) :=
  Fintype.ofEquiv _ (exponentLTEquiv m).symm

/-- Twice the number of exponents of total degree less than $m$ is $m (m + 1)$. -/
private theorem two_mul_card_exponentLT (m : ℕ) :
    2 * Fintype.card (ExponentLT m) = m * (m + 1) := by
  rw [Fintype.card_congr (exponentLTEquiv m), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← Finset.sum_range fun i => m - i]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    nlinarith

/-- Let $\varphi : R \to \mathbb{C}$ be an injective ring homomorphism, $s$ a finite set and
$(A_{ji})$ a family of elements of $R$ indexed by a finite set of $j$ and by $i \in s$. If some
$c \in \mathbb{C}^s$, not zero on $s$, satisfies $\sum_{i \in s} c_i \varphi(A_{ji}) = 0$ for
every $j$, then some $b \in R^s$, not zero on $s$, satisfies $\sum_{i \in s} b_i A_{ji} = 0$ for
every $j$. -/
private theorem exists_relation_of_injective {R I J : Type} [CommRing R] [Finite J]
    (φ : R →+* ℂ) (hφ : Function.Injective φ) (s : Finset I) (A : J → I → R) (c : I → ℂ)
    (hc : ∃ i ∈ s, c i ≠ 0) (ha : ∀ j, ∑ i ∈ s, c i * φ (A j i) = 0) :
    ∃ b : I → R, (∃ i ∈ s, b i ≠ 0) ∧ ∀ j, ∑ i ∈ s, b i * A j i = 0 := by
  let := φ.toAlgebra
  have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective R ℂ).mpr hφ
  have h : ¬ LinearIndependent ℂ fun i : s => algebraMap R ℂ ∘ fun j => A j i := by
    intro hli
    obtain ⟨i, hi, hci⟩ := hc
    refine hci (Fintype.linearIndependent_iff.mp hli (fun i => c i) (funext fun j => ?_) ⟨i, hi⟩)
    simpa [Finset.sum_apply, ← Finset.sum_coe_sort s, RingHom.algebraMap_toAlgebra] using ha j
  classical
  rw [linearIndependent_algebraMap_comp_iff, Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨g, hg, i, hi⟩ := h
  refine ⟨fun i => if hi : i ∈ s then g ⟨i, hi⟩ else 0, ⟨i, i.2, by simpa using hi⟩, fun j => ?_⟩
  simpa [Finset.sum_apply, ← Finset.sum_coe_sort s] using congrFun hg j

/-- The polynomial ring over $\mathbb{Q}$ in the twenty coordinates of ten points. -/
private abbrev CoordRing := MvPolynomial (Fin 10 × Fin 2) ℚ

/-- The $i$-th of ten points whose coordinates are the variables of the coordinate ring. -/
private noncomputable def varPoint (i : Fin 10) : Fin 2 → CoordRing :=
  fun j => X (i, j)

/-- Evaluation of the polynomials in the twenty coordinates at the coordinates of ten points of
the complex plane. -/
private noncomputable def evalAt (p : TenPoints) : CoordRing →+* ℂ :=
  (aeval (R := ℚ) fun ij : Fin 10 × Fin 2 => p ij.1 ij.2).toRingHom

private theorem evalAt_varPoint (p : TenPoints) (i : Fin 10) (j : Fin 2) :
    evalAt p (varPoint i j) = p i j := by
  simp [evalAt, varPoint]

/-- Let a nonzero plane polynomial $f$ vanish to order at least $k_i$ at the $i$-th of ten points
with algebraically independent coordinates. Then some nonzero polynomial over the coordinate ring,
with all its exponents in the support of $f$, vanishes to order at least $k_i$ at the $i$-th point
with variable coordinates, for every $i$. -/
private theorem IsGeneric.exists_lift {p : TenPoints} (hp : IsGeneric p) {f : PlanePolynomial}
    (hf : f ≠ 0) (k : Fin 10 → ℕ) (hk : ∀ i, (k i : ℕ∞) ≤ f.orderAt (p i)) :
    ∃ F : MvPolynomial (Fin 2) CoordRing, F ≠ 0 ∧ F.support ⊆ f.support ∧
      ∀ i, (k i : ℕ∞) ≤ F.orderAt (varPoint i) := by
  let J := Σ i : Fin 10, ExponentLT (k i)
  let A (t : J) (u : Exponent) : CoordRing :=
    (aeval (fun j => X j + C (varPoint t.1 j)) (monomial u (1 : CoordRing))).coeff t.2.val
  have hA (t : J) (u : Exponent) : evalAt p (A t u) =
      (aeval (fun j => X j + C (p t.1 j)) (monomial u (1 : ℂ))).coeff t.2.val := by
    rw [← coeff_map]
    congr 1
    simp only [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_prod,
      map_pow, map_add, map_X, map_C, evalAt_varPoint, map_one]
  have key {R : Type} [CommRing R] (a : Fin 2 → R) (c : Exponent → R) (e : Exponent) :
      (aeval (fun j => X j + C (a j)) (∑ u ∈ f.support, monomial u (c u))).coeff e =
        ∑ u ∈ f.support, c u * (aeval (fun j => X j + C (a j)) (monomial u (1 : R))).coeff e := by
    rw [map_sum, coeff_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← coeff_C_mul, aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  have hz (t : J) : ∑ u ∈ f.support, f.coeff u * evalAt p (A t u) = 0 := by
    have h0 := le_orderAt_iff.mp (hk t.1) t.2.val
      (by simpa only [monomialDegree, Fin.sum_univ_two] using t.2.property)
    rw [f.as_sum, key] at h0
    simpa only [hA] using h0
  obtain ⟨e, he⟩ := support_nonempty.mpr hf
  obtain ⟨b, ⟨u, hu, hbu⟩, hb⟩ := exists_relation_of_injective (evalAt p) hp f.support A f.coeff
    ⟨e, he, mem_support_iff.mp he⟩ hz
  have hc (v : Exponent) : (∑ v ∈ f.support, monomial v (b v)).coeff v =
      if v ∈ f.support then b v else 0 := by
    simp [coeff_monomial]
  refine ⟨∑ v ∈ f.support, monomial v (b v), fun h => hbu ?_, fun v hv => ?_, fun i => ?_⟩
  · simpa [h, hu] using (hc u).symm
  · by_contra hn
    rw [mem_support_iff, hc, ite_eq_right hn] at hv
    exact hv rfl
  · refine le_orderAt_iff.mpr fun e he => ?_
    rw [monomialDegree, Fin.sum_univ_two] at he
    rw [key]
    exact hb ⟨i, ⟨e, he⟩⟩

/-! ### Moment relations between exponents -/

/-- The product of the coordinates $e_i$ of an exponent $e$ over the entries $i$ of a list, with
repetition; it is $1$ for the empty list. -/
private def coordProd (l : List (Fin 2)) (e : Exponent) : ℚ :=
  (l.map fun i => (e i : ℚ)).prod

/-- The coefficient of $x^u$ in $x_i\,\partial F/\partial x_i$ is $u_i$ times that in $F$. -/
private theorem coeff_X_mul_pderiv {R : Type} [CommRing R] (F : MvPolynomial (Fin 2) R)
    (i : Fin 2) (u : Exponent) : (X i * pderiv i F).coeff u = u i * F.coeff u := by
  rw [F.as_sum, map_sum, Finset.mul_sum, coeff_sum, coeff_sum, Finset.mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [X_mul_pderiv_monomial, coeff_smul, nsmul_eq_mul]
  by_cases he : e = u
  · rw [he]
  · simp [coeff_monomial, he]

/-- Over a domain that contains $\mathbb{Q}$, let $F = \sum_e c_e x^e$ be a polynomial in two
variables that vanishes to order at least $m$ at $a$. Then
$\sum_e c_e\, e_{i_1} \cdots e_{i_k} a^e = 0$ for all indices $i_1, \dots, i_k$ with $k < m$. The
sum may run over any finite set that contains the support of $F$. -/
private theorem sum_coeff_mul_coordProd {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R]
    {F : MvPolynomial (Fin 2) R} {a : Fin 2 → R} {m : ℕ} (h : (m : ℕ∞) ≤ F.orderAt a)
    {s : Finset Exponent} (hs : F.support ⊆ s) (l : List (Fin 2)) (hl : l.length < m) :
    ∑ e ∈ s, F.coeff e * (algebraMap ℚ R (coordProd l e) * (a 0 ^ e 0 * a 1 ^ e 1)) = 0 := by
  have : CharZero R := algebraRat.charZero R
  induction l generalizing F m with
  | nil =>
    have hz : eval a F = 0 :=
      one_le_orderAt_iff.mp (le_trans (by exact_mod_cast Nat.one_le_of_lt hl) h)
    have he : F = ∑ e ∈ s, monomial e (F.coeff e) :=
      F.as_sum.trans (sum_subset hs fun e _ hn => by simp [notMem_support_iff.mp hn])
    rw [he, map_sum] at hz
    simpa [eval_monomial, coordProd, Finsupp.prod_fintype, Fin.prod_univ_two] using hz
  | cons i l ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hs' : (X i * pderiv i F).support ⊆ s := by
        intro e he
        rw [mem_support_iff, coeff_X_mul_pderiv] at he
        exact hs (mem_support_iff.mpr (right_ne_zero_of_mul he))
      have h' : (m : ℕ∞) ≤ (X i * pderiv i F).orderAt a := by
        rw [orderAt_mul]
        exact ((natCast_add_one_le_orderAt_iff.mp (by exact_mod_cast h)).2 i).trans le_add_self
      refine Eq.trans (sum_congr rfl fun e _ => ?_) (ih h' hs' (by simpa using hl))
      simp only [coeff_X_mul_pderiv, coordProd, List.map_cons, List.prod_cons, map_mul,
        map_natCast]
      ring

/-- Rational numbers $r_e$ whose moments of order less than $m$ on $s$ vanish:
$\sum_{e \in s} r_e\, e_{i_1} \cdots e_{i_k} = 0$ for all indices $i_1, \dots, i_k$ with
$k < m$. This is called a moment relation of order $m$ on $s$. -/
private def IsMomentRelation (s : Finset Exponent) (m : ℕ) (r : Exponent → ℚ) : Prop :=
  ∀ l : List (Fin 2), l.length < m → ∑ e ∈ s, r e * coordProd l e = 0

/-- The exponent vectors of monomials in the twenty coordinates of ten points. -/
private abbrev CoordExponent := (Fin 10 × Fin 2) →₀ ℕ

/-- The exponent $e$ placed at the two coordinates of the $i$-th point, and zero at the
others. -/
private noncomputable def slot (i : Fin 10) (e : Exponent) : CoordExponent :=
  Finsupp.single (i, 0) (e 0) + Finsupp.single (i, 1) (e 1)

/-- For a polynomial $F = \sum_e b_e x^e$ over the coordinate ring, the coefficient of the monomial
with exponent $t$ in $b_e x_i^e$, where $x_i$ is the $i$-th point with variable coordinates. -/
private noncomputable def fiber (F : MvPolynomial (Fin 2) CoordRing) (i : Fin 10)
    (t : CoordExponent) (e : Exponent) : ℚ :=
  if slot i e ≤ t then (F.coeff e).coeff (t - slot i e) else 0

/-- If a polynomial $F$ over the coordinate ring vanishes to order at least $m$ at the $i$-th point
with variable coordinates, then `fiber F i t` is a moment relation of order $m$ on the support of
$F$, for every $t$. -/
private theorem isMomentRelation_fiber {F : MvPolynomial (Fin 2) CoordRing} {m : ℕ} {i : Fin 10}
    (h : (m : ℕ∞) ≤ F.orderAt (varPoint i)) (t : CoordExponent) :
    IsMomentRelation F.support m (fiber F i t) := by
  intro l hl
  have he (e : Exponent) : algebraMap ℚ CoordRing (coordProd l e) *
      (varPoint i 0 ^ e 0 * varPoint i 1 ^ e 1) = monomial (slot i e) (coordProd l e) := by
    rw [varPoint, varPoint, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      algebraMap_eq, C_mul_monomial, mul_one, slot]
  have hh := congrArg (fun P : CoordRing => P.coeff t)
    (sum_coeff_mul_coordProd h (Subset.refl _) l hl)
  simp only [he] at hh
  simpa [fiber, ite_mul, coeff_sum, coeff_mul_monomial'] using hh

/-! ### Leading terms and exponent diagrams -/

/-- The integral linear form $a e_0 + c e_1$ of an exponent $e$. -/
private def linForm (a c : ℤ) (e : Exponent) : ℤ :=
  a * e 0 + c * e 1

/-- The integral linear form $a t_{i0} + c t_{i1}$ in the coordinates of the $i$-th point, for an
exponent $t$ in the coordinates of ten points. -/
private def slotForm (i : Fin 10) (a c : ℤ) (t : CoordExponent) : ℤ :=
  a * t (i, 0) + c * t (i, 1)

private theorem slotForm_add_slot (i : Fin 10) (a c : ℤ) (t : CoordExponent) (e : Exponent) :
    slotForm i a c (t + slot i e) = slotForm i a c t + linForm a c e := by
  simp only [slotForm, slot, Finsupp.add_apply, Finsupp.single_eq_same, ne_eq, Prod.mk.injEq,
    true_and, zero_ne_one, one_ne_zero, not_false_eq_true, Finsupp.single_eq_of_ne, linForm]
  push_cast
  ring

/-- Some moment relation of order $m$ on $s$ is nonzero at $e$, and every $u \in s$ at which it is
nonzero lies in $D$ and satisfies $w(u) \leq w(e)$. We then say that $e$ is leading on $s$, in $D$,
for $w$. -/
private def IsLeading (s : Finset Exponent) (m : ℕ) (D : Exponent → Prop) (w : Exponent → ℤ)
    (e : Exponent) : Prop :=
  ∃ r, IsMomentRelation s m r ∧ r e ≠ 0 ∧ ∀ u ∈ s, r u ≠ 0 → D u ∧ w u ≤ w e

/-- For a polynomial $F = \sum_e b_e x^e$ over the coordinate ring: there is a set $T$ of
exponents $t$ in the twenty coordinates such that some $b_e$ has a monomial with exponent in $T$,
such that every $e$ for which $b_e$ has one satisfies $D$, and such that, for $i \in I$, if
$t$ and $u$ are exponents with $x^t x_i^e = x^u x_i^f$ for some $e$ and $f$, where $x_i$ is the
$i$-th point with variable coordinates, and $t \in T$, then $u \in T$. We then say that $F$ has
the diagram $D$ for the points of $I$. -/
private def HasDiagram (F : MvPolynomial (Fin 2) CoordRing) (I : Finset (Fin 10))
    (D : Exponent → Prop) : Prop :=
  ∃ T : CoordExponent → Prop, (∃ e, ∃ t ∈ (F.coeff e).support, T t) ∧
    (∀ e, ∀ t ∈ (F.coeff e).support, T t → D e) ∧
    ∀ i ∈ I, ∀ t u e f, t + slot i e = u + slot i f → T t → T u

/-- Let $F$ vanish to order at least $m$ at the $i$-th point with variable coordinates and have
the diagram $D$ for the points of $I$ (`HasDiagram`), with $i \in I$. If every $e \in D$ in the
support of $F$ that is leading (`IsLeading`) on this support, in $D$, for the form $a e_0 + c e_1$
lies in $E$, then $F$ has the diagram $E$ for the points of $I$ other than $i$. -/
private theorem HasDiagram.erase {F : MvPolynomial (Fin 2) CoordRing} {m : ℕ}
    {I : Finset (Fin 10)} {D E : Exponent → Prop} (H : HasDiagram F I D) {i : Fin 10}
    (h : (m : ℕ∞) ≤ F.orderAt (varPoint i)) (hi : i ∈ I) (a c : ℤ)
    (step : ∀ e ∈ F.support, D e → IsLeading F.support m D (linForm a c) e → E e) :
    HasDiagram F (I.erase i) E := by
  classical
  obtain ⟨T, ⟨e₀, t₀, ht₀, hT₀⟩, hD, hcl⟩ := H
  have hF {e : Exponent} {t : CoordExponent} (ht : t ∈ (F.coeff e).support) : e ∈ F.support :=
    mem_support_iff.mpr (support_nonempty.mp ⟨t, ht⟩)
  let S := (F.support.biUnion fun e => (F.coeff e).support).filter T
  obtain ⟨z, hz, hzmin⟩ := S.exists_min_image (slotForm i a c)
    ⟨t₀, mem_filter.mpr ⟨mem_biUnion.mpr ⟨e₀, hF ht₀, ht₀⟩, hT₀⟩⟩
  obtain ⟨hz', hT⟩ := mem_filter.mp hz
  obtain ⟨v, -, hzv⟩ := mem_biUnion.mp hz'
  refine ⟨fun t => T t ∧ slotForm i a c t = slotForm i a c z, ⟨v, z, hzv, hT, rfl⟩, ?_, ?_⟩
  · rintro e t ht ⟨htt, heq⟩
    refine step e (hF ht) (hD e t ht htt)
      ⟨_, isMomentRelation_fiber h (t + slot i e), ?_, fun u hu hr => ?_⟩
    · simpa [fiber] using mem_support_iff.mp ht
    unfold fiber at hr
    split at hr
    · rename_i hle
      let q := t + slot i e - slot i u
      have hq : t + slot i e = q + slot i u := (tsub_add_cancel_of_le hle).symm
      have hqt := hcl i hi t q e u hq htt
      have hqmem : q ∈ (F.coeff u).support := mem_support_iff.mpr hr
      refine ⟨hD u q hqmem hqt, ?_⟩
      have hzq := hzmin q (mem_filter.mpr ⟨mem_biUnion.mpr ⟨u, hu, hqmem⟩, hqt⟩)
      have hw := congrArg (slotForm i a c) hq
      rw [slotForm_add_slot, slotForm_add_slot] at hw
      omega
    · contradiction
  · rintro j hj t u e f he ⟨ht, hw⟩
    obtain ⟨hji, hjI⟩ := mem_erase.mp hj
    refine ⟨hcl _ hjI _ _ _ _ he ht, ?_⟩
    have he' := congrArg (slotForm i a c) he
    simp only [slotForm, slot, Finsupp.add_apply, ne_eq, Prod.mk.injEq, Ne.symm hji, false_and,
      not_false_eq_true, Finsupp.single_eq_of_ne, add_zero] at he'
    exact he'.symm.trans hw

/-- The product of a moment relation of order $m + 1$ with $a e_0 + c e_1 - z$ is a moment
relation of order $m$. -/
private theorem IsMomentRelation.mul_linForm_sub {s : Finset Exponent} {m : ℕ}
    {r : Exponent → ℚ} (h : IsMomentRelation s (m + 1) r) (a c z : ℤ) :
    IsMomentRelation s m fun e => r e * ((linForm a c e : ℚ) - z) := by
  intro l hl
  have h0 := h (0 :: l) (by simpa using hl)
  have h1 := h (1 :: l) (by simpa using hl)
  have hz := h l (by omega)
  calc
    _ = a * (∑ e ∈ s, r e * coordProd (0 :: l) e) +
        c * (∑ e ∈ s, r e * coordProd (1 :: l) e) - z * (∑ e ∈ s, r e * coordProd l e) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun e _ => ?_
      simp only [linForm, coordProd, List.map_cons, List.prod_cons]
      push_cast
      ring
    _ = 0 := by rw [h0, h1, hz]; ring

/-- Let $r$ be a moment relation of order $m$ on $s$ with $r_e \neq 0$, and let $Z$ be a set of at
most $m$ integers that does not contain $a e_0 + c e_1$. Then some moment relation of order
$m - |Z|$ on $s$ is nonzero at $e$ and vanishes at every $u$ where $r$ vanishes or where
$a u_0 + c u_1 \in Z$. -/
private theorem IsMomentRelation.exists_avoiding {s : Finset Exponent} {r : Exponent → ℚ} {m : ℕ}
    {e : Exponent} (h : IsMomentRelation s m r) (hr : r e ≠ 0) (a c : ℤ) (Z : Finset ℤ)
    (hz : linForm a c e ∉ Z) (hn : Z.card ≤ m) :
    ∃ v, IsMomentRelation s (m - Z.card) v ∧ v e ≠ 0 ∧
      ∀ u, v u ≠ 0 → r u ≠ 0 ∧ linForm a c u ∉ Z := by
  induction Z using Finset.induction_on generalizing r m with
  | empty => exact ⟨r, by simpa, hr, by simp⟩
  | insert z Z hZ ih =>
    rw [card_insert_of_notMem hZ] at hn ⊢
    simp only [mem_insert, not_or] at hz
    cases m with
    | zero => omega
    | succ m =>
      have he : r e * ((linForm a c e : ℚ) - z) ≠ 0 :=
        mul_ne_zero hr (sub_ne_zero.mpr (by exact_mod_cast hz.1))
      obtain ⟨v, hv, he', hu⟩ := ih (h.mul_linForm_sub a c z) he hz.2 (by omega)
      refine ⟨v, by simpa using hv, he', fun u hne => ?_⟩
      obtain ⟨hm, hzu⟩ := hu u hne
      refine ⟨left_ne_zero_of_mul hm, ?_⟩
      simp only [mem_insert, not_or]
      exact ⟨fun h' => hm (by simp [h']), hzu⟩

/-- Let $r$ be a moment relation of order $m$ on $s$ with $e \in s$ and $r_e \neq 0$, let $\ell$
and $\ell'$ be integral linear forms, and let $Z$ and $W$ be finite sets of integers with
$\ell(e) \notin Z$ and $\ell'(e) \notin W$. If every $u \in s$ other than $e$ with $r_u \neq 0$ has
$\ell(u) \in Z$ or $\ell'(u) \in W$, then $m \leq |Z| + |W|$. -/
private theorem IsMomentRelation.le_card_add_card {s : Finset Exponent} {r : Exponent → ℚ}
    {m : ℕ} {e : Exponent} (h : IsMomentRelation s m r) (he : e ∈ s) (hr : r e ≠ 0)
    (a c p q : ℤ) (Z W : Finset ℤ) (hz : linForm a c e ∉ Z) (hw : linForm p q e ∉ W)
    (cover : ∀ u ∈ s, r u ≠ 0 → u ≠ e → linForm a c u ∈ Z ∨ linForm p q u ∈ W) :
    m ≤ Z.card + W.card := by
  by_contra! hl
  obtain ⟨v, hv, hev, hZv⟩ := h.exists_avoiding hr a c Z hz (by omega)
  obtain ⟨w, hf, hew, hWw⟩ := hv.exists_avoiding hev p q W hw (by omega)
  have hh := hf [] (by simp only [List.length_nil]; omega)
  rw [sum_eq_single_of_mem e he] at hh
  · exact hew (by simpa [coordProd] using hh)
  · intro u hu hne
    suffices w u = 0 by simp [this]
    by_contra hn
    obtain ⟨hv', hw'⟩ := hWw u hn
    obtain ⟨hr', hz'⟩ := hZv u hv'
    exact (cover u hu hr' hne).elim hz' hw'

/-- Two linear forms of determinant $1$ or $-1$ take the same values at two exponents only if the
exponents are equal. -/
private theorem eq_of_linForm_eq {a c p q : ℤ} (hd : a * q - c * p = 1 ∨ a * q - c * p = -1)
    {e f : Exponent} (h : linForm a c e = linForm a c f) (h' : linForm p q e = linForm p q f) :
    e = f := by
  unfold linForm at h h'
  have h0 : (a * q - c * p) * (e 0 : ℤ) = (a * q - c * p) * f 0 := by
    linear_combination q * h - c * h'
  have h1 : (a * q - c * p) * (e 1 : ℤ) = (a * q - c * p) * f 1 := by
    linear_combination a * h' - p * h
  apply Finsupp.ext
  rw [Fin.forall_fin_two]
  rcases hd with hd | hd <;> rw [hd] at h0 h1 <;> constructor <;> omega

/-- Let $r$ be a moment relation of order $m$ on $s$, nonzero at $e \in s$, let $\ell$ and $\ell'$
be linear forms of determinant $1$ or $-1$, and let $L \leq \ell \leq H$ on the support of $r$ in
$s$. Then this support has points $u$ and $v$, not necessarily distinct, on the line
$\ell = \ell(e)$ with $m \leq H - L + \ell'(v) - \ell'(u)$. -/
private theorem IsMomentRelation.exists_chord {s : Finset Exponent} {r : Exponent → ℚ} {m : ℕ}
    {e : Exponent} (h : IsMomentRelation s m r) (he : e ∈ s) (hr : r e ≠ 0) {a c p q : ℤ}
    (hd : a * q - c * p = 1 ∨ a * q - c * p = -1) (L H : ℤ)
    (bounds : ∀ u ∈ s, r u ≠ 0 → L ≤ linForm a c u ∧ linForm a c u ≤ H) :
    ∃ u ∈ s, ∃ v ∈ s, r u ≠ 0 ∧ r v ≠ 0 ∧ linForm a c u = linForm a c e ∧
      linForm a c v = linForm a c e ∧ (m : ℤ) ≤ H - L + linForm p q v - linForm p q u := by
  classical
  let col := s.filter fun u => r u ≠ 0 ∧ linForm a c u = linForm a c e
  have hem : e ∈ col := mem_filter.mpr ⟨he, hr, rfl⟩
  obtain ⟨u, hu, hlo⟩ := col.exists_min_image (linForm p q) ⟨e, hem⟩
  obtain ⟨v, hv, hhi⟩ := col.exists_max_image (linForm p q) ⟨e, hem⟩
  obtain ⟨hus, hru, hux⟩ := mem_filter.mp hu
  obtain ⟨hvs, hrv, hvx⟩ := mem_filter.mp hv
  refine ⟨u, hus, v, hvs, hru, hrv, hux, hvx, ?_⟩
  have hwidth := h.le_card_add_card hus hru a c p q ((Icc L H).erase (linForm a c u))
    (Ioc (linForm p q u) (linForm p q v)) (by simp) (by simp) fun w hws hrw hne => by
      by_cases hx : linForm a c w = linForm a c u
      · have hcol : w ∈ col := mem_filter.mpr ⟨hws, hrw, hx.trans hux⟩
        exact Or.inr (mem_Ioc.mpr ⟨lt_of_le_of_ne (hlo _ hcol)
          fun hy => hne (eq_of_linForm_eq hd hx hy.symm), hhi _ hcol⟩)
      · exact Or.inl (mem_erase.mpr ⟨hx, mem_Icc.mpr (bounds _ hws hrw)⟩)
  rw [card_erase_of_mem (mem_Icc.mpr (bounds u hus hru)), Int.card_Icc, Int.card_Ioc] at hwidth
  have := hlo v hv
  have := bounds u hus hru
  omega

/-- Let $F$ vanish to order at least $m$ at the $i$-th point with variable coordinates and have
the diagram $D$ for the points of $I$ (`HasDiagram`), with $i \in I$, and let $\ell$ and $\ell'$
be linear forms of determinant $1$ or $-1$. Let $E$ contain every $e \in D$ for which $D$ has
points $u$, $v$ and
$w$ with $\ell(u) = \ell(v) \leq \ell(e)$, $\ell(w) = \ell(e)$, $\ell'(w) \leq \ell'(e)$,
$m \leq \ell(e) - \ell(u) + \ell'(v) - \ell'(u)$ and
$m \leq \ell(e) - \ell(u) + \ell'(e) - \ell'(w)$. Then $F$ has the diagram $E$ for the points of
$I$ other than $i$. -/
private theorem HasDiagram.erase_of_chords {F : MvPolynomial (Fin 2) CoordRing} {m : ℕ}
    {I : Finset (Fin 10)} {D E : Exponent → Prop} (H : HasDiagram F I D) {i : Fin 10}
    (h : (m : ℕ∞) ≤ F.orderAt (varPoint i)) (hi : i ∈ I) {a c p q : ℤ}
    (hd : a * q - c * p = 1 ∨ a * q - c * p = -1)
    (step : ∀ e u v w, D e → D u → D v → D w →
      linForm a c u = linForm a c v → linForm a c u ≤ linForm a c e →
      linForm a c w = linForm a c e → linForm p q w ≤ linForm p q e →
      (m : ℤ) ≤ linForm a c e - linForm a c u + linForm p q v - linForm p q u →
      (m : ℤ) ≤ linForm a c e - linForm a c u + linForm p q e - linForm p q w → E e) :
    HasDiagram F (I.erase i) E := by
  classical
  obtain ⟨C, hC⟩ := (F.support.image (linForm p q)).bddAbove
  obtain ⟨B, hB⟩ := (F.support.image (linForm p q)).bddBelow
  let A := C - B + 1
  refine H.erase h hi (A * a + p) (A * c + q) ?_
  rintro e he hDe ⟨r, hr, hre, hle⟩
  have hw (f : Exponent) :
      linForm (A * a + p) (A * c + q) f = A * linForm a c f + linForm p q f := by
    unfold linForm; ring
  have hlex (f) (hf : f ∈ F.support) (hn : r f ≠ 0) : linForm a c f ≤ linForm a c e ∧
      (linForm a c f = linForm a c e → linForm p q f ≤ linForm p q e) := by
    have hb : B ≤ linForm p q f := hB (mem_image_of_mem _ hf)
    have hc : linForm p q e ≤ C := hC (mem_image_of_mem _ he)
    have hb' : B ≤ linForm p q e := hB (mem_image_of_mem _ he)
    have ht := (hle _ hf hn).2
    rw [hw, hw] at ht
    constructor
    · by_contra! hh
      have hd := mul_le_mul_of_nonneg_left (show linForm a c e + 1 ≤ linForm a c f by omega)
        (show 0 ≤ A by unfold A; omega)
      rw [mul_add, mul_one] at hd
      unfold A at *
      omega
    · intro heq
      rw [heq] at ht
      omega
  obtain ⟨z, hz, hzmin⟩ := (F.support.filter fun f => r f ≠ 0).exists_min_image (linForm a c)
    ⟨e, mem_filter.mpr ⟨he, hre⟩⟩
  obtain ⟨hzs, hrz⟩ := mem_filter.mp hz
  have hbd : ∀ u ∈ F.support, r u ≠ 0 →
      linForm a c z ≤ linForm a c u ∧ linForm a c u ≤ linForm a c e :=
    fun u hu hn => ⟨hzmin _ (mem_filter.mpr ⟨hu, hn⟩), (hlex _ hu hn).1⟩
  obtain ⟨u, hu, v, hv, hru, hrv, hu', hv', huv⟩ := hr.exists_chord hzs hrz hd _ _ hbd
  obtain ⟨w, hw', t, ht, hrw, hrt, hwx, htx, hwt⟩ := hr.exists_chord he hre hd _ _ hbd
  have hty := (hlex t ht hrt).2 htx
  exact step e u v w hDe (hle _ hu hru).1 (hle _ hv hrv).1 (hle _ hw' hrw).1
    (hu'.trans hv'.symm) (hlex _ hu hru).1 hwx ((hlex _ hw' hrw).2 hwx)
    (by omega) (by omega)

/-- Let $r$ be a moment relation of order $m$ on $s$, nonzero somewhere in $s$, and let $\ell$ and
$\ell'$ be linear forms of determinant $1$ or $-1$. There are integers $L$ and $H$ with
$L \leq \ell \leq H$ on the support of $r$ in $s$ such that this support has points $u$ and $v$,
not necessarily distinct, with $m \leq H - L + \ell'(v) - \ell'(u)$ on the line $\ell = L$, and
two such points on the line $\ell = H$. -/
private theorem IsMomentRelation.exists_extreme_chords {s : Finset Exponent} {r : Exponent → ℚ}
    {m : ℕ} {e : Exponent} (h : IsMomentRelation s m r) (he : e ∈ s) (hr : r e ≠ 0)
    {a c p q : ℤ} (hd : a * q - c * p = 1 ∨ a * q - c * p = -1) :
    ∃ L H : ℤ, (∀ u ∈ s, r u ≠ 0 → L ≤ linForm a c u ∧ linForm a c u ≤ H) ∧
      ∀ t, t = L ∨ t = H → ∃ u ∈ s, ∃ v ∈ s, r u ≠ 0 ∧ r v ≠ 0 ∧
        linForm a c u = t ∧ linForm a c v = t ∧
        (m : ℤ) ≤ H - L + linForm p q v - linForm p q u := by
  classical
  let T := s.filter fun f => r f ≠ 0
  have ht : T.Nonempty := ⟨e, mem_filter.mpr ⟨he, hr⟩⟩
  obtain ⟨u, hu, hl⟩ := T.exists_min_image (linForm a c) ht
  obtain ⟨v, hv, hh⟩ := T.exists_max_image (linForm a c) ht
  have bd : ∀ w ∈ s, r w ≠ 0 →
      linForm a c u ≤ linForm a c w ∧ linForm a c w ≤ linForm a c v := by
    intro w hw hn
    have hw' : w ∈ T := mem_filter.mpr ⟨hw, hn⟩
    exact ⟨hl _ hw', hh _ hw'⟩
  refine ⟨_, _, bd, ?_⟩
  rintro t (rfl | rfl)
  · exact h.exists_chord (mem_filter.mp hu).1 (mem_filter.mp hu).2 hd _ _ bd
  · exact h.exists_chord (mem_filter.mp hv).1 (mem_filter.mp hv).2 hd _ _ bd

/-! ### Successive cuts of the exponent diagram -/

/-- Ten systems of linear inequalities in the coordinates of an exponent $e$, with parameters $m$
and $d$, numbered from $0$ to $9$. System $0$ is $e_0 + e_1 \leq d$; every index above $9$ gives
system $9$. -/
private def Region (m d : ℕ) : ℕ → Exponent → Prop
  | 0, e => (e 0 : ℤ) + e 1 ≤ d
  | 1, e => (e 0 : ℤ) + e 1 ≤ d ∧ (m : ℤ) ≤ e 0 + e 1
  | 2, e => (e 0 : ℤ) + e 1 ≤ d ∧ 2 * (m : ℤ) ≤ 2 * e 0 + e 1
  | 3, e => (e 0 : ℤ) + e 1 ≤ d ∧ 3 * (m : ℤ) ≤ 3 * e 0 + e 1
  | 4, e => (e 0 : ℤ) + e 1 ≤ d ∧ 3 * (m : ℤ) ≤ 3 * e 0 + e 1 ∧ (e 1 : ℤ) ≤ d - m ∧
      (e 1 : ℤ) ≤ e 0 + 2 * d - 5 * m
  | 5, e => (e 0 : ℤ) + e 1 ≤ d ∧ 3 * (m : ℤ) ≤ 3 * e 0 + e 1 ∧
      (e 0 : ℤ) + 2 * e 1 ≤ 2 * d - 2 * m ∧ (e 0 : ℤ) + 3 * e 1 ≤ 4 * d - 7 * m
  | 6, e => (e 0 : ℤ) + e 1 ≤ d ∧ 3 * (m : ℤ) ≤ 3 * e 0 + e 1 ∧
      2 * (e 0 : ℤ) + 3 * e 1 ≤ 3 * d - 3 * m ∧ 3 * (e 0 : ℤ) + 5 * e 1 ≤ 6 * d - 9 * m
  | 7, e => 3 * (m : ℤ) ≤ 3 * e 0 + e 1 ∧ 5 * (e 0 : ℤ) + 7 * e 1 ≤ 8 * d - 11 * m ∧
      7 * (e 0 : ℤ) + 9 * e 1 ≤ 12 * d - 19 * m ∧ 9 * (e 0 : ℤ) + 11 * e 1 ≤ 18 * d - 33 * m
  | 8, e => 3 * (m : ℤ) ≤ 3 * e 0 + e 1 ∧ 5 * (e 0 : ℤ) + 7 * e 1 ≤ 8 * d - 11 * m ∧
      7 * (e 0 : ℤ) + 9 * e 1 ≤ 12 * d - 19 * m ∧ 7 * (e 0 : ℤ) + 2 * e 1 ≤ 12 * d - 26 * m ∧
      9 * (e 0 : ℤ) + 2 * e 1 ≤ 18 * d - 42 * m
  | _, e => 3 * (m : ℤ) ≤ 3 * e 0 + e 1 ∧ 5 * (e 0 : ℤ) + 7 * e 1 ≤ 8 * d - 11 * m ∧
      7 * (e 0 : ℤ) + 9 * e 1 ≤ 12 * d - 19 * m ∧ 7 * (e 0 : ℤ) ≤ 5 * e 1 + 12 * d - 33 * m ∧
      9 * (e 0 : ℤ) ≤ 7 * e 1 + 18 * d - 51 * m ∧ 72 * (m : ℤ) - 18 * d ≤ 12 * e 0 + 7 * e 1

/-- For $k = 0, \dots, 8$, the coefficients $((a, c), p, q)$ of two linear forms $a e_0 + c e_1$ and
$p e_0 + q e_1$ of determinant $1$ or $-1$; every index above $8$ gives the value at $8$. -/
private def cutForms : ℕ → (ℤ × ℤ) × ℤ × ℤ
  | 0 | 1 | 2 => ((1, 0), 0, 1)
  | 3 | 5 | 6 => ((-1, -1), 0, -1)
  | 4 => ((0, -1), -1, 0)
  | 7 => ((0, 1), -1, 0)
  | _ => ((-1, 0), 0, 1)

/-- Let $k < 9$, let $\ell$ and $\ell'$ be the forms of index $k$ in `cutForms`, and let $e$, $u$,
$v$ and $w$ satisfy system $k$ of `Region`. If $\ell(u) = \ell(v) \leq \ell(e)$,
$\ell(w) = \ell(e)$, $\ell'(w) \leq \ell'(e)$,
$m \leq \ell(e) - \ell(u) + \ell'(v) - \ell'(u)$ and
$m \leq \ell(e) - \ell(u) + \ell'(e) - \ell'(w)$, then $e$ satisfies system $k + 1$. -/
private theorem region_succ {m d k : ℕ} (hk : k < 9) {e u v w : Exponent}
    (he : Region m d k e) (hu : Region m d k u) (hv : Region m d k v) (hw : Region m d k w)
    {a c p q : ℤ} (hf : cutForms k = ((a, c), p, q))
    (h₁ : linForm a c u = linForm a c v) (h₂ : linForm a c u ≤ linForm a c e)
    (h₃ : linForm a c w = linForm a c e) (h₄ : linForm p q w ≤ linForm p q e)
    (h₅ : (m : ℤ) ≤ linForm a c e - linForm a c u + linForm p q v - linForm p q u)
    (h₆ : (m : ℤ) ≤ linForm a c e - linForm a c u + linForm p q e - linForm p q w) :
    Region m d (k + 1) e := by
  unfold linForm at *
  interval_cases k <;> simp only [cutForms, Prod.mk.injEq] at hf <;>
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hf <;> simp only [Region] at * <;> split_ands <;> linarith

/-- Let $F \neq 0$ be a polynomial over the coordinate ring, of degree at most $d$, that vanishes
to order at least $m$ at each of the ten points with variable coordinates. Then there is a moment
relation of order $m$ on the support of $F$, nonzero somewhere in this support, such that every
exponent of the support at which it is nonzero satisfies system $9$ of `Region`. -/
private theorem exists_isMomentRelation_region {F : MvPolynomial (Fin 2) CoordRing} (hF : F ≠ 0)
    {m d : ℕ} (h : ∀ i, (m : ℕ∞) ≤ F.orderAt (varPoint i)) (hd : F.totalDegree ≤ d) :
    ∃ r, IsMomentRelation F.support m r ∧ (∃ e ∈ F.support, r e ≠ 0) ∧
      ∀ u ∈ F.support, r u ≠ 0 → Region m d 9 u := by
  have cut (k : ℕ) (hk : k ≤ 9) : HasDiagram F {i | k ≤ i.val} (Region m d k) := by
    induction k with
    | zero =>
      obtain ⟨e, he⟩ := support_nonempty.mpr hF
      obtain ⟨t, ht⟩ := support_nonempty.mpr (mem_support_iff.mp he)
      refine ⟨fun _ => True, ⟨e, t, ht, trivial⟩, fun e t ht _ => ?_, by simp⟩
      have he := (le_totalDegree (mem_support_iff.mpr (support_nonempty.mp ⟨t, ht⟩))).trans hd
      rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at he
      simpa only [Region] using mod_cast he
    | succ k ih =>
      have hs : ({i | k + 1 ≤ i.val} : Finset (Fin 10)) =
          Finset.erase {i | k ≤ i.val} ⟨k, by omega⟩ := by
        ext i
        simp only [mem_filter_univ, mem_erase, ne_eq, Fin.ext_iff]
        omega
      rw [hs]
      obtain ⟨⟨⟨a, c⟩, p, q⟩, hf⟩ : ∃ x, cutForms k = x := ⟨_, rfl⟩
      refine (ih (by omega)).erase_of_chords (h _) (by simp) ?_ fun e u v w he hu hv hw =>
        region_succ (by omega) he hu hv hw hf
      have : k < 9 := by omega
      interval_cases k <;> simp only [cutForms, Prod.mk.injEq] at hf <;>
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hf <;> decide
  by_contra! hn
  obtain ⟨T, ⟨e, t, ht, hT⟩, hE, _⟩ := (cut 9 le_rfl).erase (E := fun _ => False) (h 9)
    (by simp) 0 0 fun e he _ ⟨r, hr, hre, hD⟩ => by
      obtain ⟨u, hu, hru, hn⟩ := hn r hr ⟨e, he, hre⟩
      exact hn (hD u hu hru).1
  exact hE e t ht hT

/-- Let $r$ be a moment relation of order $m > 0$ on $s$ whose support in $s$ satisfies system $9$
of `Region`. If $25 d \leq 79 m$, or $(d, m)$ is $(177, 56)$ or $(256, 81)$, then $r$ vanishes
on $s$. -/
private theorem IsMomentRelation.eq_zero_of_region {s : Finset Exponent} {r : Exponent → ℚ}
    {m d : ℕ} (h : IsMomentRelation s m r) (hm : 0 < m)
    (hmd : 25 * d ≤ 79 * m ∨ d = 177 ∧ m = 56 ∨ d = 256 ∧ m = 81)
    (hd : ∀ u ∈ s, r u ≠ 0 → Region m d 9 u) {e : Exponent} (he : e ∈ s) : r e = 0 := by
  by_contra hr
  obtain ⟨L, H, hx, hx'⟩ := h.exists_extreme_chords he hr (a := 1) (c := 0) (p := 0) (q := 1)
    (by decide)
  obtain ⟨P, Q, hy, hy'⟩ := h.exists_extreme_chords he hr (a := -1) (c := -1) (p := 0) (q := 1)
    (by decide)
  have key (u) (hu : u ∈ s) (hru : r u ≠ 0) := And.intro (hd u hu hru) (And.intro (hx u hu hru)
    (hy u hu hru))
  obtain ⟨u₀, hu₀, v₀, hv₀, hru₀, hrv₀, e₀, f₀, j₀⟩ := hx' L (Or.inl rfl)
  obtain ⟨u₁, hu₁, v₁, hv₁, hru₁, hrv₁, e₁, f₁, j₁⟩ := hx' H (Or.inr rfl)
  obtain ⟨u₂, hu₂, v₂, hv₂, hru₂, hrv₂, e₂, f₂, j₂⟩ := hy' P (Or.inl rfl)
  obtain ⟨u₃, hu₃, v₃, hv₃, hru₃, hrv₃, e₃, f₃, j₃⟩ := hy' Q (Or.inr rfl)
  have a₀ := key u₀ hu₀ hru₀
  have b₀ := key v₀ hv₀ hrv₀
  have a₁ := key u₁ hu₁ hru₁
  have b₁ := key v₁ hv₁ hrv₁
  have a₂ := key u₂ hu₂ hru₂
  have b₂ := key v₂ hv₂ hrv₂
  have a₃ := key u₃ hu₃ hru₃
  have b₃ := key v₃ hv₃ hrv₃
  clear hx hx' hy hy' key hd
  simp only [Region, linForm] at *
  rcases hmd with hmd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · zify at hm hmd
    linarith
  · push_cast at *
    have hP : -131 < P ∧ P < -129 := by constructor <;> linarith
    have hQ : -90 < Q ∧ Q < -88 := by constructor <;> linarith
    omega
  · push_cast at *
    have hP : -189 < P ∧ P < -187 := by constructor <;> linarith
    have hQ : -130 < Q ∧ Q < -128 := by constructor <;> linarith
    omega

/-- Let a nonzero plane polynomial of degree $d$ vanish to order at least $m > 0$ at each of ten
points with algebraically independent coordinates. Then $79 m < 25 d$, and $(d, m)$ is neither
$(177, 56)$ nor $(256, 81)$. -/
private theorem IsGeneric.lt_totalDegree {p : TenPoints} (hp : IsGeneric p) {g : PlanePolynomial}
    (hg : g ≠ 0) {m : ℕ} (hm : 0 < m) (hv : ∀ i, (m : ℕ∞) ≤ g.orderAt (p i)) :
    79 * m < 25 * g.totalDegree ∧ ¬ (g.totalDegree = 177 ∧ m = 56) ∧
      ¬ (g.totalDegree = 256 ∧ m = 81) := by
  obtain ⟨F, hF, hs, h⟩ := hp.exists_lift hg (fun _ => m) hv
  have hd : F.totalDegree ≤ g.totalDegree := by
    rw [totalDegree_eq, totalDegree_eq]
    exact Finset.sup_mono hs
  obtain ⟨r, hr, ⟨e, he, hre⟩, hD⟩ := exists_isMomentRelation_region hF h hd
  have hn := mt (fun hmd => hr.eq_zero_of_region hm hmd hD he) hre
  omega

/-! ### An intersection inequality for two plane curves -/

/-- The space of plane polynomials of total degree at most $d$. -/
private noncomputable abbrev PolyLE (d : ℕ) := restrictTotalDegree (Fin 2) ℂ d

/-- Twice the dimension of the space of plane polynomials of total degree at most $n$ is
$(n + 1)(n + 2)$. -/
private theorem two_mul_finrank_polyLE (n : ℕ) :
    2 * Module.finrank ℂ (PolyLE n) = (n + 1) * (n + 2) := by
  let T : Set Exponent := {e | (e.sum fun _ j => j) ≤ n}
  let t : ↥T ≃ ExponentLT (n + 1) := Equiv.subtypeEquivRight fun e => by
    simp [T, Finsupp.sum_fintype, Fin.sum_univ_two]
  let := Fintype.ofEquiv _ t.symm
  change 2 * Module.finrank ℂ (restrictSupport ℂ T) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℂ T), Fintype.card_congr t]
  exact two_mul_card_exponentLT (n + 1)

/-- Families, for each of ten points, of one complex number for each exponent of total degree less
than $k_i$. -/
private abbrev Jets (k : Fin 10 → ℕ) := (i : Fin 10) → ExponentLT (k i) → ℂ

private theorem two_mul_finrank_jets (k : Fin 10 → ℕ) :
    2 * Module.finrank ℂ (Jets k) = ∑ i, k i * (k i + 1) := by
  rw [Module.finrank_pi_fintype, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Module.finrank_pi, two_mul_card_exponentLT]

/-- Let $A$, $B$ and $D$ be finite-dimensional complex vector spaces, $C$ a complex vector space,
and $T : A \to B$, $\pi : B \to C$ and $K : A \to D$ linear maps with $\pi$ surjective and
$\ker K \subseteq \ker (\pi \circ T)$. Then
$\dim C + \dim A \leq \dim B + \dim D + \dim \ker T$. -/
private theorem finrank_add_finrank_le {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [Module ℂ A] [Module ℂ B] [Module ℂ C] [Module ℂ D]
    [Module.Finite ℂ A] [Module.Finite ℂ B] [Module.Finite ℂ D]
    (T : A →ₗ[ℂ] B) (π : B →ₗ[ℂ] C) (K : A →ₗ[ℂ] D) (hs : Function.Surjective π)
    (hk : LinearMap.ker K ≤ LinearMap.ker (π.comp T)) :
    Module.finrank ℂ C + Module.finrank ℂ A ≤
      Module.finrank ℂ B + Module.finrank ℂ D + Module.finrank ℂ (LinearMap.ker T) := by
  have h1 := T.finrank_range_add_finrank_ker
  have h2 := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at h2
  have h3 := K.finrank_range_add_finrank_ker
  have h4 := (π.comp T).finrank_range_add_finrank_ker
  have h5 := Submodule.finrank_mono hk
  have h6 : Module.finrank ℂ (LinearMap.range K) ≤ Module.finrank ℂ D := Submodule.finrank_le _
  let L := π.domRestrict (LinearMap.range T)
  have h7 := L.finrank_range_add_finrank_ker
  have he : LinearMap.range L = LinearMap.range (π.comp T) := by
    rw [LinearMap.range_domRestrict, LinearMap.range_comp]
  rw [he] at h7
  let g : LinearMap.ker L →ₗ[ℂ] LinearMap.ker π :=
    ((LinearMap.range T).subtype.comp (LinearMap.ker L).subtype).codRestrict _ fun x => x.property
  have h8 := LinearMap.finrank_le_finrank_of_injective (f := g) fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker π => z.val) h))
  omega

/-- The map that sends a plane polynomial $f$ to the coefficients of degree less than $k_i$ of its
translates by the ten points $p_i$. -/
private noncomputable def jetMap (p : TenPoints) (k : Fin 10 → ℕ) :
    PlanePolynomial →ₗ[ℂ] Jets k :=
  LinearMap.pi fun i => LinearMap.pi fun e : ExponentLT (k i) => (lcoeff ℂ e.val).comp
    (aeval (R := ℂ) (fun j => X j + C (p i j) : Fin 2 → PlanePolynomial)).toLinearMap

private theorem jetMap_apply (p : TenPoints) (k : Fin 10 → ℕ) (f : PlanePolynomial) (i : Fin 10)
    (e : ExponentLT (k i)) : jetMap p k f i e = (shifted f (p i)).coeff e.val := rfl

/-- The map `jetMap p k` sends $f$ to zero if and only if $f$ vanishes to order at least $k_i$ at
$p_i$ for every $i$. -/
private theorem jetMap_eq_zero_iff {p : TenPoints} {k : Fin 10 → ℕ} {f : PlanePolynomial} :
    jetMap p k f = 0 ↔ ∀ i, (k i : ℕ∞) ≤ f.orderAt (p i) := by
  simp only [le_orderAt_iff, monomialDegree, Fin.sum_univ_two]
  exact ⟨fun h i e he => congrFun (congrFun h i) ⟨e, he⟩,
    fun h => funext fun i => funext fun e => h i e.val e.property⟩

private theorem PlanePolynomial.X_sub_C_ne_zero (a : AffinePoint) :
    (X 0 - C (a 0) : PlanePolynomial) ≠ 0 := by
  intro h
  have h1 := multiplicity_X_sub_C a
  simp [h, SeshadriConstant.multiplicity, shifted] at h1

/-- The $m$-th power of $x_0 - a_0$ vanishes to order at least $m$ at $a$. -/
private theorem le_orderAt_X_sub_C_pow (a : AffinePoint) (m : ℕ) :
    (m : ℕ∞) ≤ ((X 0 - C (a 0)) ^ m : PlanePolynomial).orderAt a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, orderAt_mul, ← coe_multiplicity (PlanePolynomial.X_sub_C_ne_zero a),
      multiplicity_X_sub_C]
    push_cast
    gcongr

/-- If the first coordinates of ten points are distinct, then `jetMap p k` is surjective: the
coefficients of degree less than $k_i$ of the translates by the $p_i$ can be prescribed. -/
private theorem jetMap_surjective (p : TenPoints) (hp : Function.Injective fun i => p i 0)
    (k : Fin 10 → ℕ) : Function.Surjective (jetMap p k) := by
  intro w
  let L (i : Fin 10) : PlanePolynomial := X 0 - C (p i 0)
  let I (i : Fin 10) := Ideal.span ({L i ^ k i} : Set PlanePolynomial)
  have hI : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    apply IsCoprime.pow
    have hn := sub_ne_zero.mpr (hp.ne hij.symm)
    refine ⟨C (p j 0 - p i 0)⁻¹, -C (p j 0 - p i 0)⁻¹, ?_⟩
    have he : L i - L j = C (p j 0 - p i 0) := by
      unfold L
      rw [map_sub]
      ring
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, he, ← map_mul, inv_mul_cancel₀ hn, map_one]
  let g (i : Fin 10) : PlanePolynomial := ∑ e : ExponentLT (k i), monomial e.val (w i e)
  let F (i : Fin 10) := shifted (g i) (-p i)
  have hF (i) : shifted (F i) (p i) = g i := by
    apply MvPolynomial.funext
    intro y
    unfold F
    rw [eval_shifted, eval_shifted]
    simp
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hI F
  refine ⟨r, funext fun i => funext fun e => ?_⟩
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (hr i)
  have hv : (k i : ℕ∞) ≤ (r - F i).orderAt (p i) := by
    rw [hq, orderAt_mul]
    exact (le_orderAt_X_sub_C_pow _ _).trans le_self_add
  have hzero := le_orderAt_iff.mp hv e.val
    (by simpa only [monomialDegree, Fin.sum_univ_two] using e.property)
  change (shifted (r - F i) (p i)).coeff e.val = 0 at hzero
  rw [show shifted (r - F i) (p i) = shifted r (p i) - shifted (F i) (p i) from map_sub _ _ _,
    coeff_sub, hF, sub_eq_zero] at hzero
  rw [jetMap_apply, hzero]
  unfold g
  rw [coeff_sum, sum_eq_single e]
  · simp
  · intro u _ hne
    simp [coeff_monomial, show u.val ≠ e.val from fun h => hne (Subtype.ext h)]
  · simp

/-- If the first coordinates of ten points are distinct, then for every $d$ there is an $n$ such
that `jetMap p k` is surjective on the polynomials of degree at most $n + 2d$. -/
private theorem exists_jetMap_domRestrict_surjective (p : TenPoints)
    (hp : Function.Injective fun i => p i 0) (k : Fin 10 → ℕ) (d : ℕ) :
    ∃ n : ℕ, Function.Surjective ((jetMap p k).domRestrict (PolyLE (n + d + d))) := by
  let B := Module.finBasis ℂ (Jets k)
  choose F hF using fun i => jetMap_surjective p hp k (B i)
  let n := univ.sup fun i => (F i).totalDegree
  refine ⟨n, LinearMap.range_eq_top.mp (top_unique ?_)⟩
  rw [← B.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  refine ⟨⟨F i, (mem_restrictTotalDegree _ _ _).mpr ?_⟩, hF i⟩
  have hn : (F i).totalDegree ≤ n :=
    Finset.le_sup (f := fun i => (F i).totalDegree) (mem_univ i)
  omega

/-- Multiplication by a polynomial $f$ of degree at most $d$, from the polynomials of degree at
most $n$ to those of degree at most $n + d$. -/
private noncomputable def mulMap {d : ℕ} (n : ℕ) (f : PlanePolynomial) (h : f.totalDegree ≤ d) :
    PolyLE n →ₗ[ℂ] PolyLE (n + d) :=
  ((LinearMap.mulRight ℂ f).domRestrict (PolyLE n)).codRestrict _ fun x =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul (x : PlanePolynomial) f).trans
      (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).mp x.property) h))

/-- The map $(x, y) \mapsto x f + y g$ on pairs of polynomials of degree at most $n$, for
$\deg g \leq \deg f$. -/
private noncomputable def combMap {f g : PlanePolynomial} (hg : g.totalDegree ≤ f.totalDegree)
    (n : ℕ) : (PolyLE n × PolyLE n) →ₗ[ℂ] PolyLE (n + f.totalDegree) :=
  (mulMap n f le_rfl).coprod (mulMap n g hg)

/-- Let $f$ be a prime polynomial that does not divide $g$, with $\deg g \leq \deg f$. The kernel
of $(x, y) \mapsto x f + y g$ on pairs of polynomials of degree at most $n + \deg f$ has dimension
at most that of the space of polynomials of degree at most $n$. -/
private theorem finrank_ker_combMap_le {f g : PlanePolynomial} (hf : Prime f)
    (hg : g.totalDegree ≤ f.totalDegree) (hfg : ¬ f ∣ g) (n : ℕ) :
    Module.finrank ℂ (LinearMap.ker (combMap hg (n + f.totalDegree))) ≤
      Module.finrank ℂ (PolyLE n) := by
  let T := combMap hg (n + f.totalDegree)
  let L := (LinearMap.snd ℂ (PolyLE (n + f.totalDegree)) (PolyLE (n + f.totalDegree))).domRestrict
    (LinearMap.ker T)
  have he (x : LinearMap.ker T) :
      (x.val.1 : PlanePolynomial) * f + (x.val.2 : PlanePolynomial) * g = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
  have hinj : Function.Injective L := by
    intro x y hxy
    have hx : x.val.2 = y.val.2 := hxy
    refine Subtype.ext (Prod.ext (Subtype.ext (mul_right_cancel₀ hf.ne_zero ?_)) hx)
    have h1 := he x
    rw [hx] at h1
    exact add_right_cancel (h1.trans (he y).symm)
  let R := mulMap n f le_rfl
  have hr : LinearMap.range L ≤ LinearMap.range R := by
    rintro _ ⟨x, rfl⟩
    have hd : f ∣ (x.val.2 : PlanePolynomial) * g := by
      rw [eq_neg_of_add_eq_zero_right (he x)]
      exact dvd_neg.mpr (dvd_mul_left _ _)
    obtain ⟨t, ht⟩ := (hf.dvd_or_dvd hd).resolve_right hfg
    have hn := (mem_restrictTotalDegree _ _ _).mp x.val.2.property
    rw [ht] at hn
    have htn : t.totalDegree ≤ n := by
      by_cases h : t = 0
      · simp [h]
      rw [totalDegree_mul_of_isDomain hf.ne_zero h] at hn
      omega
    exact ⟨⟨t, (mem_restrictTotalDegree _ _ _).mpr htn⟩,
      Subtype.ext ((mul_comm t f).trans ht.symm)⟩
  have hi := LinearMap.finrank_le_finrank_of_injective (f := L.rangeRestrict) fun _ _ h =>
    hinj (congrArg Subtype.val h)
  exact hi.trans ((Submodule.finrank_mono hr).trans (LinearMap.finrank_range_le R))

/-- **Intersection inequality.** Let ten points have distinct first coordinates, and let $f$ be a
prime plane polynomial that does not divide $g$, with $\deg g \leq \deg f$. If $f$ and $g$ vanish
at the $i$-th point to order at least $k_i$ and $l_i$, then $\sum_i k_i l_i \leq (\deg f)^2$. -/
private theorem sum_mul_le_sq_totalDegree {p : TenPoints} (hp : Function.Injective fun i => p i 0)
    {f g : PlanePolynomial} (hf : Prime f) (hg : g.totalDegree ≤ f.totalDegree)
    (hfg : ¬ f ∣ g) {k l : Fin 10 → ℕ} (hk : ∀ i, (k i : ℕ∞) ≤ f.orderAt (p i))
    (hl : ∀ i, (l i : ℕ∞) ≤ g.orderAt (p i)) : ∑ i, k i * l i ≤ f.totalDegree ^ 2 := by
  let d := f.totalDegree
  obtain ⟨n, hs⟩ := exists_jetMap_domRestrict_surjective p hp (k + l) d
  let T := combMap hg (n + d)
  let P := (jetMap p (k + l)).domRestrict (PolyLE (n + d + d))
  let K := ((jetMap p l).domRestrict (PolyLE (n + d))).prodMap
    ((jetMap p k).domRestrict (PolyLE (n + d)))
  have hker : LinearMap.ker K ≤ LinearMap.ker (P.comp T) := by
    intro x hx
    have hz := LinearMap.mem_ker.mp hx
    have h1 := jetMap_eq_zero_iff.mp (congrArg Prod.fst hz : jetMap p l (x.1 : PlanePolynomial) = 0)
    have h2 := jetMap_eq_zero_iff.mp (congrArg Prod.snd hz : jetMap p k (x.2 : PlanePolynomial) = 0)
    apply LinearMap.mem_ker.mpr
    change jetMap p (k + l) ((x.1 : PlanePolynomial) * f + (x.2 : PlanePolynomial) * g) = 0
    rw [jetMap_eq_zero_iff]
    intro i
    have hadd : min (((x.1 : PlanePolynomial) * f).orderAt (p i))
        (((x.2 : PlanePolynomial) * g).orderAt (p i)) ≤
        ((x.1 : PlanePolynomial) * f + (x.2 : PlanePolynomial) * g).orderAt (p i) := by
      simp only [orderAt, map_add, MvPolynomial.coe_add]
      exact MvPowerSeries.min_order_le_add
    refine (le_min ?_ ?_).trans hadd
    · rw [Pi.add_apply, Nat.add_comm, orderAt_mul, Nat.cast_add]
      exact add_le_add (h1 i) (hk i)
    · rw [Pi.add_apply, orderAt_mul, Nat.cast_add]
      exact add_le_add (h2 i) (hl i)
  have h := finrank_add_finrank_le T P K hs hker
  have hT : Module.finrank ℂ (LinearMap.ker T) ≤ Module.finrank ℂ (PolyLE n) :=
    finrank_ker_combMap_le hf hg hfg n
  rw [Module.finrank_prod, Module.finrank_prod] at h
  have hj : 2 * Module.finrank ℂ (Jets (k + l)) =
      2 * Module.finrank ℂ (Jets k) + 2 * Module.finrank ℂ (Jets l) + 2 * ∑ i, k i * l i := by
    rw [two_mul_finrank_jets, two_mul_finrank_jets, two_mul_finrank_jets, mul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  change _ ≤ d ^ 2
  nlinarith only [h, hT, hj, two_mul_finrank_polyLE n, two_mul_finrank_polyLE (n + d),
    two_mul_finrank_polyLE (n + d + d)]

/-! ### Derivatives in the coordinates of one point -/

/-- The polynomial obtained from $F$ by applying the derivative with respect to the $j$-th
coordinate of the $k$-th point to every coefficient. -/
private noncomputable def coeffDeriv (k : Fin 10) (j : Fin 2) (F : MvPolynomial (Fin 2) CoordRing) :
    MvPolynomial (Fin 2) CoordRing :=
  ∑ e ∈ F.support, monomial e (pderiv (k, j) (F.coeff e))

private theorem coeff_coeffDeriv (k : Fin 10) (j : Fin 2) (F : MvPolynomial (Fin 2) CoordRing)
    (e : Exponent) : (coeffDeriv k j F).coeff e = pderiv (k, j) (F.coeff e) := by
  rw [coeffDeriv, coeff_sum]
  simp only [coeff_monomial, sum_ite_eq']
  split
  · rfl
  · rename_i hn
    simp [notMem_support_iff.mp hn]

private theorem coeffDeriv_mul (k : Fin 10) (j : Fin 2) (F G : MvPolynomial (Fin 2) CoordRing) :
    coeffDeriv k j (F * G) = coeffDeriv k j F * G + F * coeffDeriv k j G := by
  ext1 e
  simp only [coeff_coeffDeriv, coeff_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_sum,
    pderiv_mul, sum_add_distrib]

private theorem coeffDeriv_add (k : Fin 10) (j : Fin 2) (F G : MvPolynomial (Fin 2) CoordRing) :
    coeffDeriv k j (F + G) = coeffDeriv k j F + coeffDeriv k j G := by
  ext1 e
  simp only [coeff_coeffDeriv, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

private theorem coeffDeriv_C (k : Fin 10) (j : Fin 2) (r : CoordRing) :
    coeffDeriv k j (C r) = C (pderiv (k, j) r) := by
  ext1 e
  rw [coeff_coeffDeriv, coeff_C, coeff_C]
  split <;> simp

private theorem coeffDeriv_X (k : Fin 10) (j t : Fin 2) : coeffDeriv k j (X t) = 0 := by
  ext1 e
  rw [coeff_coeffDeriv, coeff_X]
  split <;> simp

/-- Let $x_i$ be the $i$-th point with variable coordinates, and let $\partial$ be the derivative
of coefficients with respect to $x_{kj}$. Then $\partial (F(x + x_i))$ is
$(\partial F)(x + x_i)$, plus the derivative of $F(x + x_i)$ with respect to the $j$-th variable
when $k = i$. -/
private theorem coeffDeriv_translate (k i : Fin 10) (j : Fin 2)
    (F : MvPolynomial (Fin 2) CoordRing) :
    coeffDeriv k j (aeval (fun t => X t + C (varPoint i t)) F) =
      aeval (fun t => X t + C (varPoint i t)) (coeffDeriv k j F) +
        if k = i then pderiv j (aeval (fun t => X t + C (varPoint i t)) F) else 0 := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [coeffDeriv_C, algebraMap_eq]
  | add F G hF hG =>
    rw [map_add, coeffDeriv_add, hF, hG, coeffDeriv_add, map_add, map_add]
    split <;> ring
  | mul_X F t hF =>
    rw [map_mul, coeffDeriv_mul, hF, coeffDeriv_mul, coeffDeriv_X, mul_zero, add_zero, map_mul,
      pderiv_mul, aeval_X, coeffDeriv_add, coeffDeriv_C, coeffDeriv_X, varPoint]
    by_cases h : k = i
    · subst k
      by_cases ht : t = j
      · subst t
        simp only [↓reduceIte, pderiv_X_self, map_one, zero_add, mul_one, map_add, pderiv_C,
          add_zero]
        ring
      · simp only [↓reduceIte, pderiv_X_of_ne (show (i, t) ≠ (i, j) by simp [ht]), map_zero,
          add_zero, mul_zero, map_add, pderiv_X_of_ne ht, pderiv_C]
        ring
    · simp [h, pderiv_X_of_ne (show (i, t) ≠ (k, j) by simp [Ne.symm h])]

/-- Let ten points have algebraically independent coordinates, let $f$ be a prime plane polynomial
with multiplicity $k_i$ at the $i$-th of them, and let $k_a > 0$. Then
$\sum_i k_i^2 \leq (\deg f)^2 + k_a$. -/
private theorem IsGeneric.sum_sq_multiplicity_le {p : TenPoints} (hp : IsGeneric p)
    {f : PlanePolynomial} (hf : Prime f) (a : Fin 10)
    (ha : 0 < SeshadriConstant.multiplicity f (p a)) :
    ∑ i, SeshadriConstant.multiplicity f (p i) ^ 2 ≤
      f.totalDegree ^ 2 + SeshadriConstant.multiplicity f (p a) := by
  let k i := SeshadriConstant.multiplicity f (p i)
  let l i := if i = a then k i - 1 else k i
  have hk (i) : (k i : ℕ∞) = f.orderAt (p i) := coe_multiplicity hf.ne_zero _
  have hli (i) : l i ≤ k i := by
    unfold l
    split <;> omega
  by_contra! hn
  have hbig : f.totalDegree ^ 2 < ∑ i, k i * l i := by
    have hsum : ∑ i, k i ^ 2 = (∑ i, k i * l i) + k a := by
      rw [← (sum_ite_eq' (s := univ) a k).trans (ite_eq_left (mem_univ a)), ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases h : i = a
      · subst i
        simp only [l, ↓reduceIte, pow_two]
        have h1 : k a - 1 + 1 = k a := Nat.sub_add_cancel ha
        nlinarith
      · simp [h, l, pow_two]
    change f.totalDegree ^ 2 + k a < ∑ i, k i ^ 2 at hn
    omega
  have force (G : PlanePolynomial) (hg : G.totalDegree ≤ f.totalDegree)
      (hl : ∀ i, (l i : ℕ∞) ≤ G.orderAt (p i)) : f ∣ G := by
    by_contra hfg
    exact hbig.not_ge
      (sum_mul_le_sq_totalDegree hp.injective_fst hf hg hfg (fun i => (hk i).le) hl)
  obtain ⟨F, hF, hs, hv⟩ := hp.exists_lift hf.ne_zero k fun i => (hk i).le
  have inj : Function.Injective (evalAt p) := hp
  have hord (P : MvPolynomial (Fin 2) CoordRing) (i : Fin 10) :
      (MvPolynomial.map (evalAt p) P).orderAt (p i) = P.orderAt (varPoint i) := by
    rw [← orderAt_map inj]
    simp only [evalAt_varPoint]
  have hdeg (P : MvPolynomial (Fin 2) CoordRing) (hP : P.support ⊆ F.support) :
      (MvPolynomial.map (evalAt p) P).totalDegree ≤ f.totalDegree := by
    rw [totalDegree_eq, support_map_of_injective _ inj, totalDegree_eq]
    exact Finset.sup_mono (hP.trans hs)
  have hdp (j : Fin 2) : (k a : ℕ∞) ≤ (pderiv j F).orderAt (varPoint a) := by
    have hD (i : Fin 10) (e : Exponent) (he : monomialDegree e < k i) :
        (aeval (fun t => X t + C (varPoint i t)) (coeffDeriv a j F)).coeff e +
          (if a = i then pderiv j (aeval (fun t => X t + C (varPoint i t)) F) else 0).coeff e =
            0 := by
      rw [← Finsupp.add_apply, ← AddMonoidAlgebra.coeff_add, ← coeffDeriv_translate,
        coeff_coeffDeriv, le_orderAt_iff.mp (hv i) e he, map_zero]
    have hdvd : f ∣ MvPolynomial.map (evalAt p) (coeffDeriv a j F) := by
      refine force _ (hdeg _ fun e he => ?_) fun i => ?_
      · by_contra hne
        rw [mem_support_iff, coeff_coeffDeriv, notMem_support_iff.mp hne, map_zero] at he
        exact he rfl
      · rw [hord]
        refine le_orderAt_iff.mpr fun e he => ?_
        have h := hD i e (he.trans_le (hli i))
        by_cases hia : a = i
        · subst i
          have hlt : monomialDegree (e + Finsupp.single j 1) < k a := by
            have hh : monomialDegree (e + Finsupp.single j 1) = monomialDegree e + 1 := by
              simp [monomialDegree, Finset.sum_add_distrib]
            simp only [l, ↓reduceIte] at he
            omega
          rwa [ite_eq_left rfl, coeff_pderiv, le_orderAt_iff.mp (hv a) _ hlt, zero_mul,
            add_zero] at h
        · rwa [ite_eq_right hia, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, add_zero] at h
    obtain ⟨w, hw⟩ := hdvd
    have hB : (k a : ℕ∞) ≤ (coeffDeriv a j F).orderAt (varPoint a) := by
      rw [← hord, hw, orderAt_mul, ← hk]
      exact le_self_add
    refine le_orderAt_iff.mpr fun e he => ?_
    have h := hD a e he
    rwa [le_orderAt_iff.mp hB e he, zero_add, ite_eq_left rfl, pderiv_aeval_X_add_C] at h
  have hv' : ((k a + 1 : ℕ) : ℕ∞) ≤ F.orderAt (varPoint a) := by
    push_cast
    refine natCast_add_one_le_orderAt_iff.mpr ⟨one_le_orderAt_iff.mp (le_trans ?_ (hv a)), hdp⟩
    exact_mod_cast ha
  obtain ⟨q, hq⟩ := force _ (hdeg F (Subset.refl _)) fun i => by
    rw [hord]
    exact (Nat.cast_le.mpr (hli i)).trans (hv i)
  have hGN : f * q ≠ 0 := by
    rw [← hq]
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ inj)).mpr hF
  have hdq := hdeg F (Subset.refl _)
  rw [hq, totalDegree_mul_of_isDomain hf.ne_zero (right_ne_zero_of_mul hGN)] at hdq
  have hc := totalDegree_eq_zero_iff_eq_C.mp (show q.totalDegree = 0 by omega)
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact right_ne_zero_of_mul hGN hc
  rw [← hord, hq, orderAt_mul, hc, orderAt_C_of_ne_zero hc0, add_zero, ← hk] at hv'
  exact absurd (Nat.cast_le.mp hv') (by omega)

/-! ### Prime curves with equal multiplicities -/

/-- Let ten points have distinct first coordinates and satisfy `IsSymmetric`, and let $f$ be a prime
plane polynomial with multiplicity $k_u$ at the $u$-th of them. If $k_i \neq k_j$, then
$\sum_u k_u^2 \leq (\deg f)^2 + (k_i - k_j)^2$. -/
private theorem IsSymmetric.sum_sq_multiplicity_le {p : TenPoints} (hs : IsSymmetric p)
    (hi : Function.Injective fun i => p i 0) {f : PlanePolynomial} (hf : Prime f) (i j : Fin 10)
    (hne : SeshadriConstant.multiplicity f (p i) ≠ SeshadriConstant.multiplicity f (p j)) :
    ∑ u, (SeshadriConstant.multiplicity f (p u) : ℤ) ^ 2 ≤ (f.totalDegree : ℤ) ^ 2 +
      ((SeshadriConstant.multiplicity f (p i) : ℤ) -
        SeshadriConstant.multiplicity f (p j)) ^ 2 := by
  let σ := Equiv.swap i j
  obtain ⟨φ, hφ⟩ := hs σ
  let g := MvPolynomial.map φ.symm.toRingHom f
  have hinj : Function.Injective φ.symm.toRingHom := φ.symm.injective
  have hg : g.totalDegree = f.totalDegree := by
    rw [totalDegree_eq, support_map_of_injective _ hinj, ← totalDegree_eq]
  have hgn : g ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ hinj)).mpr hf.ne_zero
  let k u := SeshadriConstant.multiplicity f (p u)
  have hk (u) : (k u : ℕ∞) = f.orderAt (p u) := coe_multiplicity hf.ne_zero _
  have hM (u) : g.orderAt (p u) = k (σ u) := by
    have he : p u = fun v => φ.symm.toRingHom (p (σ u) v) := by
      funext v
      exact (φ.symm_apply_eq.mpr (hφ u v).symm).symm
    rw [he, orderAt_map hinj, hk]
  have hfg : ¬ f ∣ g := by
    rintro ⟨q, hq⟩
    have hm (u) : k u ≤ k (σ u) := by
      rw [← Nat.cast_le (α := ℕ∞), ← hM, hq, orderAt_mul, hk]
      exact le_self_add
    have h1 := hm i
    have h2 := hm j
    simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1 h2
    exact hne (Nat.le_antisymm h1 h2)
  have h := sum_mul_le_sq_totalDegree hi hf hg.le hfg (fun u => (hk u).le) fun u => (hM u).ge
  have h' : ∑ u, (k u : ℤ) * k (σ u) ≤ (f.totalDegree : ℤ) ^ 2 := by exact_mod_cast h
  have hij : i ≠ j := fun he => hne (by rw [he])
  have he : ∑ u, (k u : ℤ) ^ 2 = (∑ u, (k u : ℤ) * k (σ u)) + ((k i : ℤ) - k j) ^ 2 := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
    have hz : ∑ u ∈ ({i, j} : Finset (Fin 10)), ((k u : ℤ) ^ 2 - k u * k (σ u)) =
        ∑ u, ((k u : ℤ) ^ 2 - k u * k (σ u)) := by
      refine sum_subset (subset_univ _) fun u _ hu => ?_
      simp only [mem_insert, mem_singleton, not_or] at hu
      simp [σ, Equiv.swap_apply_of_ne_of_ne hu.1 hu.2, pow_two]
    rw [← hz, sum_pair hij]
    simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  exact he.le.trans (add_le_add_left h' _)

/-- Let $k_0, \dots, k_9$ be integers with $k_i \neq k_j$ for some $i$ and $j$, and let
$D \leq (k_u - k_v)^2$ whenever $k_u \neq k_v$. Then
$9 D + (\sum_u k_u)^2 \leq 10 \sum_u k_u^2$. -/
private theorem nine_mul_add_sq_sum_le {k : Fin 10 → ℤ} {D : ℤ}
    (hb : ∀ u v, k u ≠ k v → D ≤ (k u - k v) ^ 2) {i j : Fin 10} (hij : k i ≠ k j) :
    9 * D + (∑ u, k u) ^ 2 ≤ 10 * ∑ u, k u ^ 2 := by
  let z (u v) := (k u - k v) ^ 2
  let A u := ∑ v, z u v
  have hne : i ≠ j := fun h => hij (congrArg k h)
  have hpos (u) : D ≤ A u := by
    have hx : ∃ v, k u ≠ k v := by
      by_cases e : k u = k i
      · exact ⟨j, e ▸ hij⟩
      · exact ⟨i, e⟩
    obtain ⟨v, hv⟩ := hx
    exact (hb u v hv).trans (single_le_sum (f := z u) (fun _ _ => sq_nonneg _) (mem_univ v))
  have hpair : 10 * D ≤ A i + A j := by
    have h0 (u) : D ≤ z i u + z j u := by
      by_cases h : k i = k u
      · exact (hb j u (by rw [← h]; exact Ne.symm hij)).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      · exact (hb i u h).trans (le_add_of_nonneg_right (sq_nonneg _))
    unfold A
    rw [← sum_add_distrib]
    simpa using sum_le_sum (s := univ) fun u _ => h0 u
  have hsum : 18 * D ≤ ∑ u, A u := by
    have ht := sum_le_sum (s := (univ : Finset (Fin 10)) \ {i, j}) fun u _ => hpos u
    rw [sum_const, card_sdiff_of_subset (subset_univ _), card_pair hne, card_univ,
      Fintype.card_fin, sum_sdiff_eq_sub (subset_univ _), sum_pair hne] at ht
    norm_num at ht
    omega
  have hf (u) : A u = 10 * k u ^ 2 - 2 * k u * (∑ v, k v) + ∑ v, k v ^ 2 := by
    unfold A z
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  simp_rw [hf] at hsum
  rw [sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum
  linarith

/-- Let $k_0, \dots, k_9 \geq 0$ and $d$ be integers with $79 \sum_u k_u \leq 250 d$ and
$174 d < 55 \sum_u k_u$, such that $\sum_u k_u^2 \leq d^2 + k_i$ whenever $k_i > 0$ and
$\sum_u k_u^2 \leq d^2 + (k_i - k_j)^2$ whenever $k_i \neq k_j$. Then all $k_i$ are equal. -/
private theorem eq_of_sum_sq_le (k : Fin 10 → ℤ) (d : ℤ) (hk : ∀ i, 0 ≤ k i)
    (hl : 79 * ∑ i, k i ≤ 250 * d) (hu : 174 * d < 55 * ∑ i, k i)
    (hx : ∀ i, 0 < k i → ∑ u, k u ^ 2 ≤ d ^ 2 + k i)
    (hs : ∀ i j, k i ≠ k j → ∑ u, k u ^ 2 ≤ d ^ 2 + (k i - k j) ^ 2) (i j : Fin 10) :
    k i = k j := by
  let S := ∑ i, k i
  let Q := ∑ i, k i ^ 2
  change 79 * S ≤ 250 * d at hl
  change 174 * d < 55 * S at hu
  have hmin : 117 ≤ S := by
    by_contra! h
    have : 55 * S - 174 * d = 1 := by omega
    omega
  have hd : 30276 * d ^ 2 < 3025 * S ^ 2 := by nlinarith
  have hc : ∑ i, (10 * k i - S) ^ 2 = 100 * Q - 10 * S ^ 2 := by
    simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold S Q
    ring
  have hq : Q ≤ d ^ 2 + S := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < k i := by
      by_contra! h
      have : S ≤ 0 := sum_nonpos fun i _ => h i
      omega
    exact (hx i hi).trans (add_le_add_right
      (single_le_sum (f := k) (fun i _ => hk i) (mem_univ i)) _)
  have hall (i) : 0 < k i := by
    by_contra! hn
    have ht := single_le_sum (f := fun i => (10 * k i - S) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [hc, le_antisymm hn (hk i)] at ht
    nlinarith only [ht, hd, hq, hmin]
  have htot : 10 * Q ≤ 10 * d ^ 2 + S := by
    have h := sum_le_sum (s := univ) fun i _ => hx i (hall i)
    rw [sum_const, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul] at h
    exact h
  by_contra hij
  have hv : 9 * (Q - d ^ 2) + S ^ 2 ≤ 10 * Q :=
    nine_mul_add_sq_sum_le (fun u v h => by unfold Q; linarith only [hs u v h]) hij
  nlinarith only [hmin, hd, htot, hv]

/-- If natural numbers $d$ and $m$ satisfy $79 m < 25 d$, $87 d < 275 m$ and
$10 m^2 \leq d^2 + m$, then $(d, m)$ is $(177, 56)$ or $(256, 81)$. -/
private theorem eq_or_eq_of_sq_le {d m : ℕ} (hlo : 79 * m < 25 * d) (hhi : 87 * d < 275 * m)
    (hx : 10 * m ^ 2 ≤ d ^ 2 + m) : d = 177 ∧ m = 56 ∨ d = 256 ∧ m = 81 := by
  have hh : (87 * d) ^ 2 < (275 * m) ^ 2 := Nat.pow_lt_pow_left hhi (by decide)
  have hm : m ≤ 116 := by
    by_contra! hn
    nlinarith
  have h : (d = 177 ∧ m = 56 ∨ d = 256 ∧ m = 81) ∨ d = 335 ∧ m = 106 ∨ d = 354 ∧ m = 112 := by
    have : 25 * d = 79 * m + 1 ∨ 25 * d = 79 * m + 2 := by omega
    omega
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · norm_num at hx
  · norm_num at hx

/-! ### The lower bound -/

/-- Let ten points have algebraically independent coordinates and satisfy `IsSymmetric`. For every
prime plane polynomial $f$, the sum of its multiplicities at the ten points is at most
$\frac{174}{55} \deg f$. -/
private theorem sum_multiplicity_le_of_prime {p : TenPoints} (hp : IsGeneric p)
    (hs : IsSymmetric p) {f : PlanePolynomial} (hf : Prime f) :
    55 * ∑ i, SeshadriConstant.multiplicity f (p i) ≤ 174 * f.totalDegree := by
  let k (i : Fin 10) := SeshadriConstant.multiplicity f (p i)
  by_contra! hbad
  change 174 * f.totalDegree < 55 * ∑ i, k i at hbad
  have hlo : 79 * ∑ i, k i ≤ 250 * f.totalDegree := by
    obtain ⟨g, hg, hd, hv⟩ := exists_equal_orders hs f hf.ne_zero
    have hpos : 0 < ∑ i, k i := by omega
    have h : 79 * ∑ i, k i < 25 * g.totalDegree := (hp.lt_totalDegree hg hpos hv).1
    omega
  have hall : ∀ i j, k i = k j := by
    have h := eq_of_sum_sq_le (fun u => (k u : ℤ)) f.totalDegree (fun _ => by omega)
      (by exact_mod_cast hlo) (by exact_mod_cast hbad)
      (fun i hpos => by exact_mod_cast hp.sum_sq_multiplicity_le hf i (by exact_mod_cast hpos))
      fun i j hn => hs.sum_sq_multiplicity_le hp.injective_fst hf i j (by exact_mod_cast hn)
    intro i j
    exact_mod_cast h i j
  let m := k 0
  have he (i) : k i = m := hall i 0
  have hS : ∑ i, k i = 10 * m := by simp [he]
  rw [hS] at hbad
  have hm : 0 < m := by omega
  have hx : 10 * m ^ 2 ≤ f.totalDegree ^ 2 + m := by
    have hh := hp.sum_sq_multiplicity_le hf 0 hm
    change ∑ i, k i ^ 2 ≤ f.totalDegree ^ 2 + m at hh
    simpa [he] using hh
  obtain ⟨hlt, h₁, h₂⟩ := hp.lt_totalDegree hf.ne_zero hm fun i => by
    rw [← he i]
    exact (coe_multiplicity hf.ne_zero _).le
  exact (eq_or_eq_of_sq_le hlt (by omega) hx).elim h₁ h₂

/-- Let ten points have algebraically independent coordinates and satisfy `IsSymmetric`. For every
nonzero plane polynomial $f$, the sum of its multiplicities at the ten points is at most
$\frac{174}{55} \deg f$. -/
private theorem sum_multiplicity_le {p : TenPoints} (hp : IsGeneric p) (hs : IsSymmetric p)
    (f : PlanePolynomial) (hf : f ≠ 0) :
    55 * ∑ i, SeshadriConstant.multiplicity f (p i) ≤ 174 * f.totalDegree := by
  induction f using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit f hu =>
    have hz (i) : SeshadriConstant.multiplicity f (p i) = 0 :=
      multiplicity_eq_zero_of_eval_ne_zero (hu.map (eval (p i))).ne_zero
    simp [hz]
  | mul a f ha hfi ih =>
    have hh := sum_multiplicity_le_of_prime hp hs hfi.prime
    have h := ih ha
    simp_rw [PlanePolynomial.multiplicity_mul hfi.ne_zero ha]
    rw [sum_add_distrib, totalDegree_mul_of_isDomain hfi.ne_zero ha]
    omega

/-- **Ciliberto–Miranda lower bound for the ten-point Seshadri constant.**
The generic ten-point Seshadri constant of $\mathbb{P}^2$, in the affine-chart model, is at least
$55/174$.

Source: Ciliberto--Miranda (2011), degeneration bound `55/174`. -/
theorem cilibertoMiranda2011LowerBound_wanted :
    (55 / 174 : ℝ) ≤ seshadriConstant10 := by
  obtain ⟨p, hp, hi, hs⟩ := exists_isGeneric
  refine le_trans (b := affineSeshadriConstant p) (le_csInf ?_ ?_)
    (le_csSup bddAbove_genericSeshadriSet ⟨p, hi, rfl⟩)
  · have h := single_le_sum (s := univ)
      (f := fun j => SeshadriConstant.multiplicity (X 0 - C (p 0 0)) (p j))
      (fun _ _ => Nat.zero_le _) (mem_univ 0)
    rw [multiplicity_X_sub_C] at h
    exact ⟨_, _, PlanePolynomial.X_sub_C_ne_zero (p 0), h, rfl⟩
  · rintro _ ⟨f, hf, hpos, rfl⟩
    rw [div_le_div_iff₀ (by norm_num) (by exact_mod_cast hpos), mul_comm (f.totalDegree : ℝ)]
    exact_mod_cast sum_multiplicity_le hp hs f hf

end MathlibExt.AlgebraicGeometry.SeshadriConstantWanted
