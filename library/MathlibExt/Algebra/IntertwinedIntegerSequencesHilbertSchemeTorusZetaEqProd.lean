/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.NumberTheory.Divisors
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.Perfect
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Algebra.IntertwinedIntegerSequencesKasselReutenauerCDivPowEqSum
import MathlibExt.RingTheory.MvPowerSeries.Exponential

/-!
# Zeta function of the Hilbert scheme of points on the two-dimensional torus

For a prime power $q$ and $n ≥ 1$, the local zeta function of the Hilbert scheme of $n$ points on
$𝔾_m^2$ over $𝔽_q$ is a product of rational functions indexed by the odd divisors of $n$.

## References

* [C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences* (Article 26.4.4,
  Table 2 and Proposition 25)][kasselReutenauer2026pairs] (not read; unverified).
-/

namespace MetaMathlibExt

section Contraction

open Polynomial

private theorem unit_minpoly_constant {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {x : A} (hu : IsUnit x) (hi : IsIntegral K x) : (minpoly K x).coeff 0 ≠ 0 := by
  intro hz
  obtain ⟨g, hg⟩ := X_dvd_iff.mpr hz
  have he := minpoly.aeval K x
  rw [hg, map_mul, aeval_X] at he
  have hdiv : minpoly K x ∣ g := minpoly.dvd K x (hu.mul_right_inj.mp (he.trans (mul_zero x).symm))
  have hg0 : g ≠ 0 := fun h ↦ (minpoly.ne_zero hi) (by simp [hg, h])
  have hd := natDegree_le_of_dvd hdiv hg0
  rw [hg, natDegree_mul X_ne_zero hg0, natDegree_X] at hd
  omega

private theorem torus_contraction (K : Type*) [Field K] (I : Ideal (AddMonoidAlgebra K (ℤ × ℤ)))
    {n : ℕ} (hn : 0 < n) (hI : Module.finrank K (AddMonoidAlgebra K (ℤ × ℤ) ⧸ I) = n)
    (v : ℤ × ℤ) :
    let x := AddMonoidAlgebra.of K (ℤ × ℤ) (Multiplicative.ofAdd v)
    ∃ f : K[X], f.Monic ∧ f.coeff 0 ≠ 0 ∧ f.natDegree ≤ n ∧
      I.comap (aeval x).toRingHom = Ideal.span {f} := by
  intro x
  let q := Ideal.Quotient.mkₐ K I
  let y := q x
  have hd : 0 < Module.finrank K (AddMonoidAlgebra K (ℤ × ℤ) ⧸ I) := hI.symm ▸ hn
  let instFin := Module.finite_of_finrank_pos hd
  have hi : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hu : IsUnit y :=
      ((Group.isUnit (Multiplicative.ofAdd v)).map (AddMonoidAlgebra.of K (ℤ × ℤ))).map q
  refine ⟨minpoly K y, minpoly.monic hi, unit_minpoly_constant hu hi,
      (minpoly.natDegree_le y).trans hI.le, ?_⟩
  ext t
  change aeval x t ∈ I ↔ t ∈ Ideal.span {minpoly K y}
  rw [Ideal.mem_span_singleton, minpoly.dvd_iff, aeval_algHom_apply q x,
      ← Ideal.Quotient.eq_zero_iff_mem]
  rfl

private abbrev AxisPrime (K : Type*) [Field K] (n : ℕ) :=
  {p : K[X] // p.Monic ∧ Irreducible p ∧ p.coeff 0 ≠ 0 ∧ p.natDegree ≤ n}

private noncomputable instance axisPrimeFin (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Fintype (AxisPrime K n) := by
  let toV (p : AxisPrime K n) : degreeLT K (n + 1) := ⟨p.1, mem_degreeLT.mpr <|
    (natDegree_lt_iff_degree_lt p.2.1.ne_zero).mp (Nat.lt_succ_of_le p.2.2.2.2)⟩
  let instFiniteV : Finite (degreeLT K (n + 1)) :=
      Finite.of_equiv (Fin (n + 1) → K) (degreeLTEquiv K (n + 1)).symm.toEquiv
  exact @Fintype.ofFinite _ (Finite.of_injective toV (fun _ _ h ↦ Subtype.ext (congrArg (fun z :
      degreeLT K (n + 1) ↦ z.val) h)))

private noncomputable def envelope (K : Type*) [Field K] [Finite K] (n : ℕ) : K[X] :=
  ∏ p : AxisPrime K n, p.1 ^ n

private theorem axis_pairwise (K : Type*) [Field K] (n : ℕ) :
    Pairwise (fun p q : AxisPrime K n ↦ IsCoprime (p.val ^ n) (q.val ^ n)) := by
  intro p q hpq
  apply IsCoprime.pow
  apply p.2.2.1.coprime_iff_not_dvd.mpr
  intro h
  exact hpq (Subtype.ext (eq_of_monic_of_associated p.2.1 q.2.1 (p.2.2.1.associated_of_dvd q.2.2.1
      h)))

set_option maxHeartbeats 900000 in
-- Normalizing factor multisets and products over the bounded subtype needs extra reductions.
private theorem dvd_envelope {K : Type*} [Field K] [Finite K] (n : ℕ) (f : K[X])
    (hm : f.Monic) (hc : f.coeff 0 ≠ 0) (hd : f.natDegree ≤ n) : f ∣ envelope K n := by
  classical
  let s := UniqueFactorizationMonoid.normalizedFactors f
  let u := ∏ p : AxisPrime K n, p.val
  have hprod : s.prod = f :=
      (UniqueFactorizationMonoid.prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
  have normalFactor (p) (hp : p ∈ s) : p.Monic ∧ Irreducible p ∧ p.coeff 0 ≠ 0 ∧
      p.natDegree ≤ n := by
    have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
    have hdiv : p ∣ f := hprod ▸ Multiset.dvd_prod hp
    refine ⟨(normalize_eq_self_iff_monic hi.ne_zero).mp
        (UniqueFactorizationMonoid.normalize_normalized_factor p hp), hi, ?_,
      (natDegree_le_of_dvd hdiv hm.ne_zero).trans hd⟩
    intro hz
    obtain ⟨g, rfl⟩ := hdiv
    exact hc (by simp [coeff_mul, hz])
  have allDiv (p) (hp : p ∈ s) : p ∣ u :=
    Finset.dvd_prod_of_mem (fun t : AxisPrime K n ↦ t.val) (Finset.mem_univ ⟨p, normalFactor p hp⟩)
  have haux (t : Multiset K[X]) (ht : t ≤ s) :
      t.prod ∣ u ^ t.card ∧ t.card ≤ (t.map natDegree).sum := by
    induction t using Multiset.induction with
    | empty => simp
    | cons a t ih =>
      have hat : a ∈ s := Multiset.mem_of_le ht (Multiset.mem_cons_self a t)
      obtain ⟨dv, dc⟩ := ih ((Multiset.le_cons_self t a).trans ht)
      have hpos : 0 < a.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible (normalFactor a hat).2.1)
      simp only [Multiset.prod_cons, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons,
          pow_succ']
      exact ⟨mul_dvd_mul (allDiv a hat) dv, by omega⟩
  obtain ⟨dv, dc⟩ := haux s le_rfl
  have hdeg : (s.map natDegree).sum = f.natDegree := by
    rw [← natDegree_multiset_prod_of_monic _ (fun p hp ↦ (normalFactor p hp).1), hprod]
  rw [hprod] at dv
  rw [envelope, Finset.prod_pow]
  exact dv.trans (pow_dvd_pow u (dc.trans (hdeg ▸ hd)))

end Contraction

section LaurentQuotients

open Polynomial
variable {A : Type*} [CommRing A]

private theorem root_unit (p : A[X]) (hp : IsUnit (p.coeff 0)) : IsUnit (AdjoinRoot.root p) := by
  have h := congrArg (AdjoinRoot.mk p) p.X_mul_divX_add
  rw [map_add, map_mul, AdjoinRoot.mk_self] at h
  have hh : AdjoinRoot.root p * (AdjoinRoot.mk p p.divX) = -(AdjoinRoot.of p (p.coeff 0)) :=
    eq_neg_of_add_eq_zero_left h
  apply isUnit_of_mul_isUnit_left (y := AdjoinRoot.mk p p.divX)
  rw [hh]; exact (hp.map (AdjoinRoot.of p)).neg

private noncomputable def evalLaurent (p : A[X]) (hp : IsUnit (p.coeff 0)) :
    LaurentPolynomial A →+* AdjoinRoot p :=
  LaurentPolynomial.eval₂ (AdjoinRoot.of p) (root_unit p hp).unit

private theorem eval_poly (p : A[X]) (hp) (f : A[X]) : evalLaurent p hp (toLaurent f) =
    AdjoinRoot.mk p f := by
  rw [evalLaurent, LaurentPolynomial.eval₂_toLaurent, IsUnit.unit_spec,
      ← AdjoinRoot.algebraMap_eq, ← aeval_def, AdjoinRoot.aeval_eq]

private theorem eval_surj (p : A[X]) (hp) : Function.Surjective (evalLaurent p hp) := by
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {p}) x
  exact ⟨toLaurent f, eval_poly p hp f⟩

private theorem eval_ker (p : A[X]) (hp) (f : LaurentPolynomial A) :
    evalLaurent p hp f = 0 ↔ toLaurent p ∣ f := by
  constructor
  · intro hf
    obtain ⟨n, w, hw⟩ := LaurentPolynomial.exists_T_pow f
    have h := congrArg (evalLaurent p hp) hw
    rw [eval_poly, map_mul, hf, zero_mul, AdjoinRoot.mk_eq_zero] at h
    obtain ⟨g, hg⟩ := h
    refine ⟨toLaurent g * LaurentPolynomial.T (-(n : ℤ)), ?_⟩
    rw [← mul_assoc, ← map_mul, ← hg, hw, mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, mul_one]
  · rintro ⟨g, rfl⟩; rw [map_mul, eval_poly, AdjoinRoot.mk_self, zero_mul]

private theorem const_dvd {A : Type*} [CommRing A] (c : A) (f : LaurentPolynomial A) :
    LaurentPolynomial.C c ∣ f ↔ ∀ i, c ∣ f.coeff i := by
  classical
  constructor
  · rintro ⟨g, rfl⟩ i
    exact ⟨g.coeff i, by rw [← LaurentPolynomial.smul_eq_C_mul]; rfl⟩
  · intro h
    let g : LaurentPolynomial A := AddMonoidAlgebra.ofCoeff <| Finsupp.onFinset f.coeff.support
      (fun i ↦ if i ∈ f.coeff.support then (h i).choose else 0) (by
        intro i hi
        by_contra hn
        exact hi (ite_eq_right hn))
    refine ⟨g, ?_⟩
    rw [← LaurentPolynomial.smul_eq_C_mul]
    ext i
    change f.coeff i = c * (if i ∈ f.coeff.support then (h i).choose else 0)
    split_ifs with hi
    · exact (h i).choose_spec
    · simp [Finsupp.notMem_support_iff.mp hi]

private noncomputable def torusEval (p : A[X]) (hp : IsUnit (p.coeff 0)) : AddMonoidAlgebra A
    (ℤ × ℤ) →+* LaurentPolynomial (AdjoinRoot p) :=
  (AddMonoidAlgebra.mapRingHom ℤ (evalLaurent p hp)).comp AddMonoidAlgebra.curryRingEquiv.toRingHom

private theorem torusEval_surj (p : A[X]) (hp) : Function.Surjective (torusEval p hp) :=
  (AddMonoidAlgebra.map_surjective _ (eval_surj p hp)).comp
      AddMonoidAlgebra.curryRingEquiv.surjective

private noncomputable def axisMap (A : Type*) [CommRing A] : A[X] →+* AddMonoidAlgebra A (ℤ × ℤ) :=
  AddMonoidAlgebra.curryRingEquiv.symm.toRingHom.comp (LaurentPolynomial.C.comp toLaurent)

private theorem axisMap_eq : axisMap A =
    (aeval (AddMonoidAlgebra.of A (ℤ × ℤ) (Multiplicative.ofAdd (0, 1)))).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a
    simp only [axisMap, RingHom.comp_apply, toLaurent_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_C]
    exact AddMonoidAlgebra.curryRingEquiv_symm_single 0 0 a
  · simp only [axisMap, RingHom.comp_apply, toLaurent_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        aeval_X]
    exact AddMonoidAlgebra.curryRingEquiv_symm_single 0 1 1

private theorem torus_ker (p : A[X]) (hp) : RingHom.ker (torusEval p hp) = Ideal.span
    {axisMap A p} := by
  let c : AddMonoidAlgebra A (ℤ × ℤ) ≃+* LaurentPolynomial (LaurentPolynomial A) :=
      AddMonoidAlgebra.curryRingEquiv
  have hgen : c (axisMap A p) = LaurentPolynomial.C (toLaurent p) := c.apply_symm_apply _
  ext f
  rw [Ideal.mem_span_singleton, ← map_dvd_iff c, hgen, const_dvd, RingHom.mem_ker]
  change AddMonoidAlgebra.mapRingHom ℤ (evalLaurent p hp) (c f) = 0 ↔ _
  constructor
  · intro h i
    have hi := congrArg (fun z : LaurentPolynomial (AdjoinRoot p) ↦ z.coeff i) h
    simpa only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply, eval_ker] using hi
  · intro h; ext i; simpa only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply, eval_ker] using h i

end LaurentQuotients

section TruncatedLocalRings

-- At a simple root α of p, translating X to α + u turns divisibility by pⁿ into
-- divisibility by uⁿ. This gives local coordinates over the residue field.
open Polynomial
variable {K : Type*} [Field K] (p : K[X]) [Fact (Irreducible p)]

private noncomputable def translateRoot : K[X] →+* (AdjoinRoot p)[X] :=
  (taylorAlgHom (AdjoinRoot.root p)).toRingHom.comp (mapRingHom (algebraMap K (AdjoinRoot p)))

private theorem const_translate (f : K[X]) : (translateRoot p f).coeff 0 = AdjoinRoot.mk p f := by
  change (taylor (AdjoinRoot.root p) (f.map _)).coeff 0 = _
  rw [taylor_coeff_zero, eval_map, ← aeval_def, AdjoinRoot.aeval_eq]

private theorem X_dvd_translate (f : K[X]) : X ∣ translateRoot p f ↔ p ∣ f := by
  rw [X_dvd_iff, const_translate, AdjoinRoot.mk_eq_zero]

private theorem translate_simple (hs : p.Separable) :
    ∃ w : (AdjoinRoot p)[X], translateRoot p p = X * w ∧ ¬ X ∣ w := by
  obtain ⟨w, hw⟩ := (X_dvd_translate p p).mpr dvd_rfl
  refine ⟨w, hw, fun h ↦ ?_⟩
  have hz : (translateRoot p p).coeff 1 = 0 := by rw [hw, coeff_X_mul w 0, ← X_dvd_iff]; exact h
  change (taylor (AdjoinRoot.root p) (p.map _)).coeff 1 = 0 at hz
  rw [taylor_coeff_one, derivative_map, eval_map, ← aeval_def] at hz
  exact hs.aeval_derivative_ne_zero (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) hz

private theorem jet_dvd (hs : p.Separable) (n : ℕ) (f : K[X]) :
    X ^ n ∣ translateRoot p f ↔ p ^ n ∣ f := by
  obtain ⟨w, hw, hX⟩ := translate_simple p hs
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h
      obtain ⟨g, rfl⟩ := (X_dvd_translate p f).mp ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans h)
      rw [pow_succ', map_mul, hw, mul_assoc, mul_dvd_mul_iff_left X_ne_zero] at h
      have hcop : IsCoprime X w := irreducible_X.coprime_iff_not_dvd.mpr hX
      rw [pow_succ', mul_dvd_mul_iff_left (Fact.out : Irreducible p).ne_zero]
      exact (ih g).mp (hcop.pow_left.dvd_of_dvd_mul_left h)
    · rintro ⟨g, rfl⟩
      rw [map_mul, map_pow, hw, mul_pow]
      exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

private theorem quotient_poly_card {k : Type*} [Field k] (f : k[X]) (hf : f ≠ 0) :
    Nat.card (k[X] ⧸ Ideal.span {f}) = Nat.card k ^ f.natDegree := by
  change Nat.card (AdjoinRoot f) = _
  rw [Nat.card_congr (AdjoinRoot.powerBasisAux hf).equivFun.toEquiv, Nat.card_fun, Nat.card_fin]

private noncomputable def jetEquiv [Finite K] (n : ℕ) :
    (K[X] ⧸ Ideal.span {p ^ n}) ≃+* ((AdjoinRoot p)[X] ⧸ Ideal.span {(X :
        (AdjoinRoot p)[X]) ^ n}) := by
  let I : Ideal K[X] := Ideal.span {p ^ n}
  let J : Ideal (AdjoinRoot p)[X] := Ideal.span {X ^ n}
  have hp : Irreducible p := Fact.out
  have hs := PerfectField.separable_of_irreducible hp
  have co (f : K[X]) : translateRoot p f ∈ J ↔ f ∈ I := by
    simp only [J, I, Ideal.mem_span_singleton, jet_dvd p hs]
  let F := Ideal.quotientMap J (translateRoot p) (fun _ hx ↦ (co _).mpr hx)
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
    change Ideal.Quotient.mk J (translateRoot p f) = 0 → Ideal.Quotient.mk I f = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem, co]
    exact id
  have hL : Nat.card (AdjoinRoot p) = Nat.card K ^ p.natDegree := quotient_poly_card p hp.ne_zero
  have hJ : Nat.card ((AdjoinRoot p)[X] ⧸ J) = (Nat.card K ^ p.natDegree) ^ n := by
    rw [quotient_poly_card _ (pow_ne_zero _ X_ne_zero), natDegree_X_pow, hL]
  let instFiniteJ : Finite ((AdjoinRoot p)[X] ⧸ J) := Nat.finite_of_card_ne_zero (by
    rw [hJ]; exact pow_ne_zero n (pow_ne_zero _ (Nat.card_pos (α := K)).ne'))
  apply RingEquiv.ofBijective F ((Nat.bijective_iff_injective_and_card _).mpr ⟨inj, ?_⟩)
  rw [hJ, quotient_poly_card _ (pow_ne_zero _ hp.ne_zero), natDegree_pow, ← pow_mul, mul_comm]

private abbrev nested {k : Type*} [CommRing k] (f g : k[X]) := AdjoinRoot (g.map (AdjoinRoot.of f))

private noncomputable def swapNestedHom {k : Type*} [CommRing k] (f g : k[X]) :
    nested f g →+* nested g f := by
  let a := AdjoinRoot.of (f.map (AdjoinRoot.of g))
  let b := AdjoinRoot.map (AdjoinRoot.of g) f (f.map (AdjoinRoot.of g)) dvd_rfl
  apply AdjoinRoot.lift b (a (AdjoinRoot.root g))
  rw [Polynomial.eval₂_map, show b.comp (AdjoinRoot.of f) = a.comp (AdjoinRoot.of g) by
    ext x; simp [b, a], ← Polynomial.hom_eval₂, AdjoinRoot.eval₂_root, map_zero]

private theorem swapNestedComp {k : Type*} [CommRing k] (f g : k[X]) :
    (swapNestedHom g f).comp (swapNestedHom f g) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply AdjoinRoot.ringHom_ext
    · ext x; simp [swapNestedHom]
    · simp [swapNestedHom]
  · simp [swapNestedHom]

private noncomputable def swapNested {k : Type*} [CommRing k] (f g : k[X]) :
    nested f g ≃+* nested g f :=
  RingEquiv.ofRingHom _ _ (swapNestedComp g f) (swapNestedComp f g)

private noncomputable def localBox [Finite K] (n m : ℕ) (s : (AdjoinRoot p)[X])
    [Fact (Irreducible s)] :
    let L := AdjoinRoot p
    let e : AdjoinRoot (p ^ n) ≃+* AdjoinRoot ((X : L[X]) ^ n) := jetEquiv p n
    let liftCoeff := e.symm.toRingHom.comp (AdjoinRoot.of ((X : L[X]) ^ n))
    AdjoinRoot ((s ^ m).map liftCoeff) ≃+*
      AdjoinRoot ((X : (AdjoinRoot ((X : (AdjoinRoot s)[X]) ^ m))[X]) ^ n) := by
  intro L e liftCoeff
  let instFiniteL : Finite (AdjoinRoot p) := Nat.finite_of_card_ne_zero (by
    rw [show Nat.card (AdjoinRoot p) = Nat.card K ^ p.natDegree from quotient_poly_card p
        (Fact.out : Irreducible p).ne_zero];
    exact pow_ne_zero _ Nat.card_pos.ne')
  let f := (X : L[X]) ^ n
  have hc : e.toRingHom.comp liftCoeff = AdjoinRoot.of f := RingHom.ext fun a ↦ e.apply_symm_apply _
  let e₁ := AdjoinRoot.mapRingEquiv e ((s ^ m).map liftCoeff) ((s ^ m).map (AdjoinRoot.of f)) (by
    rw [Polynomial.map_map]
    change Associated ((s ^ m).map (e.toRingHom.comp liftCoeff)) _
    rw [hc])
  let e₂ := AdjoinRoot.mapRingEquiv (jetEquiv s m) (f.map (AdjoinRoot.of (s ^ m))) (X ^ n) (by
    dsimp only [f, L]
    erw [Polynomial.map_map, Polynomial.map_pow, Polynomial.map_X])
  exact e₁.trans ((swapNested f (s ^ m)).trans e₂)

end TruncatedLocalRings

section QuotientCardinalities

private abbrev CardIdeals (R : Type*) [CommRing R] (d : ℕ) := {I : Ideal R // Nat.card (R ⧸ I) = d}

private def pullTuple {R ι : Type*} [CommRing R] {A : ι → Type*} [∀ i, CommRing (A i)]
    (φ : R →+* ∀ i, A i) (J : ∀ i, Ideal (A i)) := (Ideal.pi J).comap φ

private theorem card_pullTuple {R ι : Type*} [CommRing R] [Fintype ι] {A : ι → Type*} [∀ i,
    CommRing (A i)]
    (φ : R →+* ∀ i, A i) (hφ : Function.Surjective φ) (J : ∀ i, Ideal (A i)) :
    Nat.card (R ⧸ pullTuple φ J) = ∏ i, Nat.card (A i ⧸ J i) := by
  let F := RingHom.pi (fun i ↦ (Ideal.Quotient.mk (J i)).comp ((Pi.evalRingHom A i).comp φ))
  have hs : Function.Surjective F := by
    intro y
    choose x hx using fun i ↦ Ideal.Quotient.mk_surjective (I := J i) (y i)
    obtain ⟨z, hz⟩ := hφ x
    refine ⟨z, funext fun i ↦ ?_⟩
    change Ideal.Quotient.mk (J i) (φ z i) = y i
    rw [hz, hx]
  have hk : RingHom.ker F = pullTuple φ J := by
    ext x
    simp only [RingHom.mem_ker, funext_iff, F, RingHom.pi_apply, RingHom.comp_apply,
        Pi.evalRingHom_apply,
      Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, pullTuple, Ideal.mem_comap, Ideal.mem_pi]
  rw [← hk, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hs).toEquiv, Nat.card_pi]

private noncomputable def cardCRT {R ι : Type*} [CommRing R] [Fintype ι] {A : ι → Type*} [∀ i,
    CommRing (A i)]
    (φ : R →+* ∀ i, A i) (hφ : Function.Surjective φ) (d : ℕ)
    (covered : ∀ I : Ideal R, Nat.card (R ⧸ I) = d → RingHom.ker φ ≤ I) :
    {J : ∀ i, Ideal (A i) // (∏ i, Nat.card (A i ⧸ J i)) = d} ≃ CardIdeals R d := by
  let e := Ideal.piOrderIso.symm.toEquiv.trans (Ideal.relIsoOfSurjective φ hφ).toEquiv
  have he (J : ∀ i, Ideal (A i)) : (e J).val = pullTuple φ J := rfl
  let G (J : {J : ∀ i, Ideal (A i) // (∏ i, Nat.card (A i ⧸ J i)) = d}) : CardIdeals R d :=
    ⟨(e J.val).val, (card_pullTuple φ hφ J.1).trans J.2⟩
  refine Equiv.ofBijective G ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (e.injective (Subtype.ext (congrArg (fun z : CardIdeals R d ↦ z.val) h)))
  · rintro ⟨I, hI⟩
    obtain ⟨J, hJ⟩ := e.surjective ⟨I, covered I hI⟩
    have eqI : pullTuple φ J = I := congrArg Subtype.val hJ
    refine ⟨⟨J, (card_pullTuple φ hφ J).symm.trans (eqI ▸ hI)⟩, Subtype.ext eqI⟩

private theorem rank_iff_card (K R : Type*) [Field K] [CommRing R] [Algebra K R] [Finite K]
    (I : Ideal R) {n : ℕ} (hn : 0 < n) :
    Module.finrank K (R ⧸ I) = n ↔ Nat.card (R ⧸ I) = (Nat.card K) ^ n := by
  constructor
  · intro he
    let instFin := Module.finite_of_finrank_pos (he.symm ▸ hn)
    rw [Module.natCard_eq_pow_finrank (K := K), he]
  · intro he
    let instFiniteQ : Finite (R ⧸ I) :=
        Nat.finite_of_card_ne_zero (by rw [he]; exact pow_ne_zero n Nat.card_pos.ne')
    rw [Module.natCard_eq_pow_finrank (K := K)] at he
    exact Nat.pow_right_injective (Finite.one_lt_card (α := K)) he

end QuotientCardinalities

section FirstCoordinate

open Polynomial

private theorem surj_pi {R ι : Type*} [CommRing R] [Finite ι] {B : ι → Type*} [∀ i, CommRing (B i)]
    (f : ∀ i, R →+* B i) (hs : ∀ i, Function.Surjective (f i))
    (hc : Pairwise fun i j ↦ IsCoprime (RingHom.ker (f i)) (RingHom.ker (f j))) :
    Function.Surjective (RingHom.pi f) := by
  let instIndex := Fintype.ofFinite ι
  intro y
  choose w hw using fun i ↦ hs i (y i)
  obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective (I := fun i ↦ RingHom.ker (f i)) hc
    (fun i ↦ Ideal.Quotient.mk _ (w i))
  refine ⟨r, funext fun i ↦ ?_⟩
  have hi := Ideal.Quotient.eq.mp (hr i)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, hw] at hi
  exact hi

private theorem ker_pi_span {R ι : Type*} [CommRing R] [Fintype ι] {B : ι → Type*} [∀ i,
    CommRing (B i)]
    (f : ∀ i, R →+* B i) (g : ι → R) (hc : Pairwise fun i j ↦ IsCoprime (g i) (g j))
    (hk : ∀ i, RingHom.ker (f i) = Ideal.span {g i}) :
    RingHom.ker (RingHom.pi f) = Ideal.span {∏ i, g i} := by
  classical
  let J (i : ι) := Ideal.span {g i}
  have hker : RingHom.ker (RingHom.pi f) = ⨅ i, J i := by
    ext x
    simp only [RingHom.mem_ker, funext_iff, RingHom.pi_apply, Pi.zero_apply, Ideal.mem_iInf, J,
        ← hk]
  rw [hker, ← Ideal.prod_span_singleton]
  symm
  simpa [J] using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := J)
    (fun i _ j _ hij ↦ (Ideal.isCoprime_span_singleton_iff _ _).mpr (hc hij))

private abbrev A₁ {K : Type*} [Field K] {n : ℕ} (p : AxisPrime K n) := AdjoinRoot (p.val ^ n)

private abbrev L₁ {K : Type*} [Field K] {n : ℕ} (p : AxisPrime K n) := AdjoinRoot p.val

private instance instAxisIrr {K : Type*} [Field K] {n : ℕ} (p : AxisPrime K n) :
    Fact (Irreducible p.val) := ⟨p.2.2.1⟩

private theorem cardL {K : Type*} [Field K] {n : ℕ} (p : AxisPrime K n) :
    Nat.card (L₁ p) = (Nat.card K) ^ p.val.natDegree := quotient_poly_card p.val p.2.1.ne_zero

private instance instFiniteAxisResidue {K : Type*} [Field K] [Finite K] {n : ℕ} (p :
    AxisPrime K n) : Finite (L₁ p) :=
  Nat.finite_of_card_ne_zero (by rw [cardL]; exact pow_ne_zero _ Nat.card_pos.ne')

private noncomputable def phi₁ {K : Type*} [Field K] (n : ℕ) :
    AddMonoidAlgebra K (ℤ × ℤ) →+* ∀ p : AxisPrime K n, LaurentPolynomial (A₁ p) :=
  RingHom.pi fun p ↦ torusEval (p.val ^ n) (by
    change IsUnit (constantCoeff (p.val ^ n)); rw [map_pow]; exact p.property.2.2.1.isUnit.pow n)

private theorem phi₁_surj (K : Type*) [Field K] [Finite K] (n : ℕ) : Function.Surjective
    (phi₁ (K := K) n) := by
  refine surj_pi _ (fun _ ↦ torusEval_surj _ _) ?_
  intro i j hij
  simp only [torus_ker, Ideal.isCoprime_span_singleton_iff]
  exact (axis_pairwise K n hij).map (axisMap K)

private theorem phi₁_covered (K : Type*) [Field K] [Finite K] {n : ℕ} (hn : 0 < n)
    (I : Ideal (AddMonoidAlgebra K (ℤ × ℤ))) (hI : Nat.card (AddMonoidAlgebra K (ℤ × ℤ) ⧸ I) =
        Nat.card K ^ n) :
    RingHom.ker (phi₁ n) ≤ I := by
  obtain ⟨f, hm, hc, hd, hker⟩ := torus_contraction K I hn ((rank_iff_card K _ I hn).mpr hI) (0, 1)
  rw [phi₁, ker_pi_span _ (fun p : AxisPrime K n ↦ axisMap K (p.val ^ n))
    (fun _ _ hij ↦ (axis_pairwise K n hij).map (axisMap K)) (fun _ ↦ torus_ker ..), Ideal.span_le,
        Set.singleton_subset_iff,
    ← map_prod]
  change axisMap K (envelope K n) ∈ I
  rw [axisMap_eq, ← Ideal.mem_comap]
  erw [hker, Ideal.mem_span_singleton]
  exact dvd_envelope n f hm hc hd

end FirstCoordinate

section SecondCoordinate

open Polynomial
variable {K : Type*} [Field K] [Finite K] {n : ℕ}

private noncomputable def sectionL (p : AxisPrime K n) : L₁ p →+* A₁ p :=
  (jetEquiv p.val n).symm.toRingHom.comp (AdjoinRoot.of ((X : (L₁ p)[X]) ^ n))

private abbrev Second (p : AxisPrime K n) := AxisPrime (L₁ p) (n / p.val.natDegree)

private abbrev Coordinate (p : AxisPrime K n) (q : Second p) :=
    AdjoinRoot ((q.val ^ n).map (sectionL p))

private noncomputable def chi (p : AxisPrime K n) : (L₁ p)[X] →+* LaurentPolynomial (A₁ p) :=
  toLaurent.comp (Polynomial.mapRingHom (sectionL p))

private theorem lifted_const_unit (p : AxisPrime K n) (q : Second p) :
    IsUnit (((q.val ^ n).map (sectionL p)).coeff 0) := by
  rw [coeff_map]; apply IsUnit.map
  change IsUnit (constantCoeff (q.val ^ n)); rw [map_pow]; exact q.2.2.2.1.isUnit.pow n

private noncomputable def phi₂ (p : AxisPrime K n) : LaurentPolynomial (A₁ p) →+* ∀ q : Second p,
    Coordinate p q :=
  RingHom.pi fun q ↦ evalLaurent _ (lifted_const_unit p q)

private theorem cop₂ (p : AxisPrime K n) : Pairwise (fun i j : Second p ↦
    IsCoprime (chi p (i.val ^ n)) (chi p (j.val ^ n))) := by
  intro i j hij
  apply IsCoprime.map
  exact IsCoprime.pow ((i.2.2.1.coprime_iff_not_dvd).mpr fun hd ↦ hij (Subtype.ext
    (eq_of_monic_of_associated i.2.1 j.2.1 (i.2.2.1.associated_of_dvd j.2.2.1 hd))))

private theorem ker₂_each (p : AxisPrime K n) (q : Second p) :
    RingHom.ker (evalLaurent _ (lifted_const_unit p q)) = Ideal.span {chi p (q.val ^ n)} := by
  ext w; rw [Ideal.mem_span_singleton, RingHom.mem_ker, eval_ker]; rfl

private theorem phi₂_surj (p : AxisPrime K n) : Function.Surjective (phi₂ p) := by
  apply surj_pi _ (fun q ↦ eval_surj _ (lifted_const_unit p q))
  intro i j hij; rw [ker₂_each, ker₂_each, Ideal.isCoprime_span_singleton_iff]; exact cop₂ p hij

private theorem phi₂_covered (p : AxisPrime K n) (J : Ideal (LaurentPolynomial (A₁ p)))
    (hpos : 0 < Nat.card (LaurentPolynomial (A₁ p) ⧸ J)) (hsize : Nat.card (LaurentPolynomial (A₁
        p) ⧸ J) ≤ Nat.card K ^ n) :
    RingHom.ker (phi₂ p) ≤ J := by
  let S := LaurentPolynomial (A₁ p) ⧸ J
  let h := (Ideal.Quotient.mk J).comp (chi p)
  let instAlg : Algebra (L₁ p) S := (h.comp Polynomial.C).toAlgebra
  let instFin : Finite S := Nat.finite_of_card_ne_zero hpos.ne'
  let d := p.val.natDegree
  have hd : 0 < d := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible p.2.2.1)
  have hb : Module.finrank (L₁ p) S ≤ n / d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    apply (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := K))).mp
    rw [mul_comm, pow_mul, ← cardL p, ← Module.natCard_eq_pow_finrank (K := L₁ p) (V := S)]
    exact hsize
  let y := h X
  have heval : (aeval y : (L₁ p)[X] →ₐ[L₁ p] S).toRingHom = h := by
    apply Polynomial.ringHom_ext
    · intro a; rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]; rfl
    · exact aeval_X _
  have hu : IsUnit y := by
    change IsUnit (Ideal.Quotient.mk J (toLaurent (X.map (sectionL p))))
    rw [map_X, toLaurent_X]; exact (LaurentPolynomial.isUnit_T 1).map _
  let f := minpoly (L₁ p) y
  have hi : IsIntegral (L₁ p) y := Algebra.IsIntegral.isIntegral _
  have hdiv := dvd_envelope (n / d) f (minpoly.monic hi) (unit_minpoly_constant hu hi)
      ((minpoly.natDegree_le y).trans hb)
  rw [envelope, Finset.prod_pow] at hdiv
  have hdiv' : f ∣ ∏ q : Second p, q.val ^ n := by
    rw [Finset.prod_pow]; exact hdiv.trans (pow_dvd_pow _ (Nat.div_le_self _ _))
  rw [phi₂, ker_pi_span _ _ (cop₂ p) (ker₂_each p), Ideal.span_le, Set.singleton_subset_iff,
      ← map_prod]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change h _ = 0
  rw [← heval]; exact (minpoly.dvd_iff).mp hdiv'

end SecondCoordinate

section ClosedPoints

open Polynomial
variable {K : Type*} [Field K] [Finite K] {n : ℕ}

private abbrev Place (K : Type*) [Field K] (n : ℕ) := (p : AxisPrime K n) × Second p

private abbrev Torus (K : Type*) [Semiring K] := AddMonoidAlgebra K (ℤ × ℤ)

private noncomputable def joint (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Torus K →+* ∀ j : Place K n, Coordinate j.1 j.2 :=
  RingHom.pi fun j ↦ ((Pi.evalRingHom _ j.2).comp (phi₂ j.1)).comp ((Pi.evalRingHom _ j.1).comp
      (phi₁ n))

private theorem joint_surjective : Function.Surjective (joint K n) := by
  intro x
  choose w hw using fun p : AxisPrime K n ↦ phi₂_surj p (fun q ↦ x ⟨p, q⟩)
  obtain ⟨a, ha⟩ := phi₁_surj K n w
  refine ⟨a, funext fun ⟨p, q⟩ ↦ ?_⟩
  change phi₂ p (phi₁ n a p) q = _
  rw [ha, hw]

private theorem joint_covered (hn : 0 < n) (I : Ideal (Torus K)) (hi : Nat.card (Torus K ⧸ I) =
    Nat.card K ^ n) :
    RingHom.ker (joint K n) ≤ I := by
  let φ := phi₁ (K := K) n
  let e := Ideal.piOrderIso.symm.toEquiv.trans (Ideal.relIsoOfSurjective φ (phi₁_surj K n)).toEquiv
  obtain ⟨J, hJ⟩ := e.surjective ⟨I, phi₁_covered K hn I hi⟩
  have hpi : pullTuple φ J = I := congrArg Subtype.val hJ
  have hs := ((card_pullTuple φ (phi₁_surj K n) J).symm.trans (hpi ▸ hi))
  have hlocal (p : AxisPrime K n) : RingHom.ker (phi₂ p) ≤ J p := by
    have dvd := Finset.dvd_prod_of_mem (fun i ↦ Nat.card (LaurentPolynomial (A₁ i) ⧸ J i))
        (Finset.mem_univ p)
    rw [hs] at dvd
    have pos := pow_pos (Nat.card_pos (α := K)) n
    exact phi₂_covered p _ (Nat.pos_of_dvd_of_pos dvd pos) (Nat.le_of_dvd pos dvd)
  intro x hx
  rw [← hpi]; change ∀ p, φ x p ∈ J p
  intro p; apply hlocal p
  change phi₂ p (φ x p) = 0
  exact funext fun q ↦ congrFun (RingHom.mem_ker.mp hx) ⟨p, q⟩

private noncomputable def global_tuple (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    {I : Ideal (Torus K) // Module.finrank K (Torus K ⧸ I) = n} ≃
    {J : ∀ j : Place K n, Ideal (Coordinate j.1 j.2) //
      (∏ j, Nat.card (Coordinate j.1 j.2 ⧸ J j)) = Nat.card K ^ n} :=
  (Equiv.subtypeEquivRight (fun I ↦ rank_iff_card K _ I hn)).trans
      (cardCRT (joint K n) joint_surjective _ (joint_covered hn)).symm

end ClosedPoints

section ColonLifts

-- Given I : v = J and a generator of the image of I modulo v, its possible lifts are
-- parametrized by the kernel of multiplication by v on R/J.

private abbrev colonAt {R : Type*} [CommRing R] (I : Ideal R) (v : R) := I.colon {v}

private theorem mem_colonAt {R : Type*} [CommRing R] {I : Ideal R} {v x : R} :
    x ∈ colonAt I v ↔ v * x ∈ I := by rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

private def stepIdeal {R : Type*} [CommRing R] (v : R) (J : Ideal R) (g : R) : Ideal R :=
  Ideal.span {v} * J ⊔ Ideal.span {g}

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem step_mem_iff {v g x : R} {J : Ideal R} :
    x ∈ stepIdeal v J g ↔ ∃ y ∈ J, ∃ t : R, v * y + g * t = x := by
  simp only [stepIdeal, Submodule.mem_sup, Ideal.mem_span_singleton_mul, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨t, rfl⟩, he⟩
    exact ⟨y, hy, t, he⟩
  · rintro ⟨y, hy, t, rfl⟩
    exact ⟨_, ⟨_, hy, rfl⟩, _, ⟨_, rfl⟩, rfl⟩

private theorem step_gen (v g : R) (J : Ideal R) : g ∈ stepIdeal v J g :=
  step_mem_iff.mpr ⟨0, J.zero_mem, 1, by ring⟩

private theorem step_mul (v g : R) {J : Ideal R} {x : R} (hx : x ∈ J) : v * x ∈ stepIdeal v J g :=
  step_mem_iff.mpr ⟨x, hx, 0, by ring⟩

private theorem colon_step [IsDomain R] [IsDomain S] {v g : R} {J : Ideal R} (hg : g ∈ J) (hv :
    v ≠ 0)
    (π : R →+* S) (hvπ : π v = 0) (hker : ∀ t, π t = 0 → v ∣ t) (ha : π g ≠ 0) :
    colonAt (stepIdeal v J g) v = J := by
  ext x
  rw [mem_colonAt]
  constructor
  · intro hx
    obtain ⟨y, hy, t, he⟩ := step_mem_iff.mp hx
    have ht : π g * π t = 0 := by
      simpa only [map_add, map_mul, hvπ, zero_mul, zero_add] using congrArg π he
    obtain ⟨w, rfl⟩ := hker t ((mul_eq_zero.mp ht).resolve_left ha)
    have heq : v * (y + g * w) = v * x := by simpa only [mul_add, mul_left_comm] using he
    exact mul_left_cancel₀ hv heq ▸ J.add_mem hy (J.mul_mem_right w hg)
  · exact step_mul _ _

private theorem map_step (π : R →+* S) {v g : R} {J : Ideal R}
    (hvπ : π v = 0) : (stepIdeal v J g).map π = Ideal.span {π g} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    obtain ⟨y, hy, t, rfl⟩ := step_mem_iff.mp hx
    exact Ideal.mem_span_singleton.mpr ⟨π t, by simp [hvπ]⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem π (step_gen _ _ _)

private theorem step_unique (π : R →+* S) (hπ : Function.Surjective π) {v g : R} {I J : Ideal R}
    (hker : ∀ t, π t = 0 → v ∣ t) (hc : colonAt I v = J) (hg : g ∈ I)
    (hI : I.map π = Ideal.span {π g}) : stepIdeal v J g = I := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y, hy, t, rfl⟩ := step_mem_iff.mp hx
    exact I.add_mem (mem_colonAt.mp (hc.symm ▸ hy)) (I.mul_mem_right t hg)
  · intro x hx
    have hmem := Ideal.mem_map_of_mem π hx
    rw [hI, Ideal.mem_span_singleton] at hmem
    obtain ⟨s, hs⟩ := hmem
    obtain ⟨t, rfl⟩ := hπ s
    obtain ⟨y, hy⟩ := hker (x - g * t) (by rw [map_sub, map_mul, hs, sub_self])
    have hym : v * y ∈ I := hy ▸ I.sub_mem hx (I.mul_mem_right t hg)
    exact step_mem_iff.mpr ⟨y, hc ▸ mem_colonAt.mpr hym, t, (eq_sub_iff_add_eq.mp hy.symm)⟩

private abbrev Params (J : Ideal R) (v : R) := {z : R ⧸ J // Ideal.Quotient.mk J v * z = 0}

private abbrev Fiber (π : R →+* S) (v : R) (J : Ideal R) (a : S) :=
  {I : Ideal R // colonAt I v = J ∧ I.map π = Ideal.span {a}}

private noncomputable def liftsEquiv [IsDomain R] [IsDomain S] (π : R →+* S) (hπ :
    Function.Surjective π)
    (v : R) (hv : v ≠ 0) (hvπ : π v = 0) (hker : ∀ t, π t = 0 → v ∣ t)
    (J : Ideal R) (g : R) (hg : g ∈ J) (ha : π g ≠ 0) : Params J v ≃ Fiber π v J (π g) := by
  let gen (d : Params J v) : R := g + v * d.val.out
  have hpi d : π (gen d) = π g := by simp [gen, hvπ]
  have hmem d : gen d ∈ J := by
    refine J.add_mem hg (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    rw [map_mul, Ideal.Quotient.mk_out]; exact d.property
  let toI (d : Params J v) : Fiber π v J (π g) :=
    ⟨stepIdeal v J (gen d), colon_step (hmem d) hv π hvπ hker ((hpi d) ▸ ha),
      (map_step π hvπ).trans (by rw [hpi])⟩
  refine Equiv.ofBijective toI ⟨?_, ?_⟩
  · intro d e h
    have h1 : gen d ∈ (toI e).1 :=
        (congrArg Subtype.val h : (toI d).1 = (toI e).1) ▸ step_gen v (gen d) J
    have h2 : gen e ∈ (toI e).1 := step_gen _ _ _
    have hm := (toI e).1.sub_mem h1 h2
    have hdif : gen d - gen e = v * (d.val.out - e.val.out) := by simp only [gen]; ring
    rw [hdif, ← mem_colonAt, (toI e).property.1] at hm
    apply Subtype.ext
    simpa only [Ideal.Quotient.mk_out] using Ideal.Quotient.eq.mpr hm
  · rintro ⟨I, hI, hImage⟩
    have hex : π g ∈ I.map π := hImage ▸ Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨a, hai, hpa⟩ := (Ideal.mem_map_iff_of_surjective π hπ).mp hex
    obtain ⟨w, hw⟩ := hker (a - g) (by rw [map_sub, hpa, sub_self])
    have haj : a ∈ J := hI ▸ mem_colonAt.mpr (I.mul_mem_left v hai)
    have hwj : v * w ∈ J := hw ▸ J.sub_mem haj hg
    let d : Params J v :=
        ⟨Ideal.Quotient.mk J w, by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hwj⟩
    have hdiff : d.val.out - w ∈ J := Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out d.val)
    have hgenI : gen d ∈ I := by
      have hm : v * (d.val.out - w) ∈ I := mem_colonAt.mp (by rwa [hI])
      have he : gen d = a + v * (d.val.out - w) := by
        rw [sub_eq_iff_eq_add.mp hw]; dsimp only [gen]; ring
      rw [he]; exact I.add_mem hai hm
    refine ⟨d, Subtype.ext (step_unique π hπ hker hI hgenI ?_)⟩
    rw [hpi, hImage]

private theorem params_card (π : R →+* S) (hπ : Function.Surjective π)
    (v : R) (hvπ : π v = 0) (hker : ∀ t, π t = 0 → v ∣ t) (J : Ideal R) [Finite (R ⧸ J)] :
    Nat.card (Params J v) = Nat.card (S ⧸ J.map π) := by
  let μ := AddMonoidHom.mulLeft (Ideal.Quotient.mk J v)
  let f : (R ⧸ J) →+* (S ⧸ J.map π) := Ideal.quotientMap _ π Ideal.le_comap_map
  have hspan : μ.range = f.toAddMonoidHom.ker := by
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
      change Ideal.Quotient.mk J v * Ideal.Quotient.mk J s = Ideal.Quotient.mk J r at hy
      rw [← map_mul] at hy
      change f (Ideal.Quotient.mk J r) = 0
      rw [← hy]; simp [f, hvπ]
    · intro hx
      change Ideal.Quotient.mk (J.map π) (π r) = 0 at hx
      obtain ⟨z, hz, hez⟩ :=
          (Ideal.mem_map_iff_of_surjective π hπ).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      obtain ⟨w, hw⟩ := hker (r - z) (by rw [map_sub, hez, sub_self])
      refine ⟨Ideal.Quotient.mk J w, ?_⟩
      change Ideal.Quotient.mk J v * _ = _
      rw [← map_mul, ← hw, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hz, sub_zero]
  have h₁ := AddSubgroup.card_ker_mul_card_range μ
  have h₂ := AddSubgroup.card_ker_mul_card_of_surjective (f := f.toAddMonoidHom)
      (Ideal.quotientMap_surjective (H := Ideal.le_comap_map) hπ)
  change Nat.card μ.ker = _
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.toAddMonoidHom.ker))
  rw [← hspan, h₁, hspan, mul_comm, h₂]

private theorem lifts_card [IsDomain R] [IsDomain S] (π : R →+* S) (hπ : Function.Surjective π)
    (v : R) (hv : v ≠ 0) (hvπ : π v = 0) (hker : ∀ t, π t = 0 → v ∣ t)
    (J : Ideal R) [Finite (R ⧸ J)] (g : R) (hg : g ∈ J) (ha : π g ≠ 0) :
    Nat.card (Fiber π v J (π g)) = Nat.card (S ⧸ J.map π) :=
  (Nat.card_congr (liftsEquiv π hπ v hv hvπ hker J g hg ha).symm).trans (params_card π hπ v hvπ
      hker J)

open Polynomial

private theorem card_quot_Xpow (K : Type*) [Field K] (j : ℕ) :
    Nat.card (K[X] ⧸ Ideal.span {(X : K[X]) ^ j}) = (Nat.card K) ^ j := by
  rw [quotient_poly_card _ (pow_ne_zero j X_ne_zero), natDegree_X_pow]

private theorem punctual_lifts (K : Type*) [Field K] (J : Ideal (Polynomial K[X]))
    [Finite (Polynomial K[X] ⧸ J)]
    (j k : ℕ) (hjk : j ≤ k) (hJ : J.map constantCoeff = Ideal.span {(X : K[X]) ^ j}) :
    Nat.card (Fiber constantCoeff (X : Polynomial K[X]) J ((X : K[X]) ^ k)) = Nat.card K ^ j := by
  have hπ : Function.Surjective (constantCoeff (R := K[X])) := fun a ↦ ⟨C a, by simp⟩
  have hx : (X : K[X]) ^ k ∈ J.map constantCoeff := by
    rw [hJ, Ideal.mem_span_singleton]; exact pow_dvd_pow _ hjk
  obtain ⟨g, hg, he⟩ := (Ideal.mem_map_iff_of_surjective _ hπ).mp hx
  have hk : constantCoeff g ≠ 0 := he ▸ pow_ne_zero _ X_ne_zero
  simpa only [he, hJ, card_quot_Xpow] using (lifts_card constantCoeff hπ X X_ne_zero (by simp)
    (fun t ht ↦ X_dvd_iff.mpr ht) J g hg hk)

private theorem quotient_card_step (π : R →+* S) (hπ : Function.Surjective π)
    (v : R) (hvπ : π v = 0) (hker : ∀ t, π t = 0 → v ∣ t) (I : Ideal R) :
    Nat.card (R ⧸ I) = Nat.card (R ⧸ colonAt I v) * Nat.card (S ⧸ I.map π) := by
  let μ : R →+ R ⧸ I := (Ideal.Quotient.mk I).toAddMonoidHom.comp (AddMonoidHom.mulLeft v)
  let f : (R ⧸ I) →+* (S ⧸ I.map π) := Ideal.quotientMap _ π Ideal.le_comap_map
  have hμ : μ.ker = (colonAt I v).toAddSubgroup := by
    ext t
    exact Ideal.Quotient.eq_zero_iff_mem.trans mem_colonAt.symm
  have hspan : μ.range = f.toAddMonoidHom.ker := by
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · rintro ⟨s, hs⟩
      change f (Ideal.Quotient.mk I r) = 0
      rw [← hs]; change Ideal.Quotient.mk _ (π (v * s)) = 0; simp [hvπ]
    · intro hx
      change Ideal.Quotient.mk (I.map π) (π r) = 0 at hx
      obtain ⟨z, hz, hez⟩ :=
          (Ideal.mem_map_iff_of_surjective π hπ).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
      obtain ⟨w, hw⟩ := hker (r - z) (by rw [map_sub, hez, sub_self])
      refine ⟨w, ?_⟩
      change Ideal.Quotient.mk I (v * w) = _
      rw [← hw, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hz, sub_zero]
  have h := Nat.card_congr (QuotientAddGroup.quotientKerEquivRange μ).toEquiv
  rw [hμ, hspan] at h
  rw [← AddSubgroup.card_ker_mul_card_of_surjective (f := f.toAddMonoidHom)
    (Ideal.quotientMap_surjective (H := Ideal.le_comap_map) hπ), ← h]; rfl

private def staircase (K : Type*) [Field K] : List ℕ → Ideal (Polynomial K[X]) → Prop
  | [], I => I = ⊤
  | k :: ks, I => I.map constantCoeff = Ideal.span {(X : K[X]) ^ k} ∧ staircase K ks (colonAt I X)

private theorem staircase_image {K : Type*} [Field K] {ks : List ℕ} {I : Ideal (Polynomial K[X])}
    (h : staircase K ks I) : I.map constantCoeff = Ideal.span {(X : K[X]) ^ ks.headD 0} := by
  cases ks with
  | nil => change I = ⊤ at h; simp [h, Ideal.map_top]
  | cons k ks => exact h.1

private theorem staircase_quot_card {K : Type*} [Field K] (ks : List ℕ) (I :
    Ideal (Polynomial K[X]))
    (h : staircase K ks I) : Nat.card (Polynomial K[X] ⧸ I) = Nat.card K ^ ks.sum := by
  induction ks generalizing I with
  | nil => change I = ⊤ at h; subst I; simp
  | cons k ks ih =>
    rw [quotient_card_step constantCoeff (fun t ↦ ⟨C t, by simp⟩) X (by simp) (fun t ht ↦
        X_dvd_iff.mpr ht),
      h.1, card_quot_Xpow, ih _ h.2, ← pow_add, List.sum_cons, Nat.add_comm]

private noncomputable def splitSteps (K : Type*) [Field K] (k : ℕ) (ks : List ℕ) :
    {I // staircase K (k::ks) I} ≃ ((J : {J // staircase K ks J}) ×
      Fiber constantCoeff (X : Polynomial K[X]) J.val ((X : K[X]) ^ k)) where
  toFun I := ⟨⟨_, I.property.2⟩, ⟨_, rfl, I.property.1⟩⟩
  invFun p := ⟨p.2.1, p.2.2.2, p.2.2.1.symm ▸ p.1.2⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨J, hJ⟩, ⟨I, hc, hi⟩⟩; change colonAt I X = J at hc; subst J; rfl

private theorem staircase_count (K : Type*) [Field K] [Finite K] (ks : List ℕ) (hs :
    ks.Pairwise (· ≥ ·)) :
    Nat.card {I // staircase K ks I} = Nat.card K ^ ks.tail.sum := by
  classical
  induction ks with
  | nil =>
    change Nat.card {I : Ideal (Polynomial K[X]) // I = ⊤} = Nat.card K ^ 0
    rw [pow_zero, Nat.card_eq_one_iff_exists]
    exact ⟨⟨⊤, rfl⟩, fun x ↦ Subtype.ext x.property⟩
  | cons k ks ih =>
    have htail := ih (List.pairwise_cons.mp hs).2
    let B := {J // staircase K ks J}
    let F (J : B) := Fiber constantCoeff (X : Polynomial K[X]) J.val ((X : K[X]) ^ k)
    have hle : ks.headD 0 ≤ k := by
      cases ks with
      | nil => exact Nat.zero_le _
      | cons j ts => exact (List.pairwise_cons.mp hs).1 j (by simp)
    have hpos : Nat.card K ≠ 0 := Nat.card_pos.ne'
    have hf (J : B) : Nat.card (F J) = Nat.card K ^ ks.headD 0 := by
      let instFiniteQuot :=
          Nat.finite_of_card_ne_zero <| (staircase_quot_card ks J.1 J.2) ▸ pow_ne_zero _ hpos
      exact punctual_lifts K J.1 _ _ hle (staircase_image J.2)
    let instFinB : Fintype B :=
        @Fintype.ofFinite B (Nat.finite_of_card_ne_zero (htail ▸ pow_ne_zero _ hpos))
    let instFinF (J : B) : Finite (F J) := Nat.finite_of_card_ne_zero (hf J ▸ pow_ne_zero _ hpos)
    rw [Nat.card_congr (splitSteps K k ks)]
    change Nat.card (Σ J : B, F J) = _
    have hB : Nat.card B = Nat.card K ^ ks.tail.sum := htail
    simp only [Nat.card_sigma, hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, hB, List.tail_cons]
    cases ks with
    | nil => simp
    | cons j js => simp [pow_add, mul_comm]

private theorem axis_image {K : Type*} [Field K] (I : Ideal (Polynomial K[X])) {a : ℕ}
    (ha : (C (X : K[X])) ^ a ∈ I) : ∃ j, I.map constantCoeff = Ideal.span {(X : K[X]) ^ j} := by
  let M := I.map constantCoeff
  have hm : (X : K[X]) ^ a ∈ M := by
    have h := Ideal.mem_map_of_mem constantCoeff ha
    rw [map_pow, show constantCoeff (C (X : K[X])) = X by simp] at h
    exact h
  obtain ⟨p, hp⟩ := (inferInstance : M.IsPrincipal).principal
  change M = Ideal.span {p} at hp
  rw [hp, Ideal.mem_span_singleton, dvd_prime_pow prime_X] at hm
  obtain ⟨j, -, hj⟩ := hm
  exact ⟨j, hp.trans (Ideal.span_singleton_eq_span_singleton.mpr hj)⟩

private theorem staircase_exists {K : Type*} [Field K] (I : Ideal (Polynomial K[X])) {a b : ℕ}
    (ha : (C (X : K[X])) ^ a ∈ I) (hb : (X : Polynomial K[X]) ^ b ∈ I) :
    ∃ ks : List ℕ, ks.length = b ∧ ks.Pairwise (· ≥ ·) ∧ staircase K ks I := by
  induction b generalizing I with
  | zero => exact ⟨[], rfl, .nil, (Ideal.eq_top_iff_one _).mpr (by simpa using hb)⟩
  | succ b ih =>
    let J := colonAt I X
    have hIJ : I ≤ J := fun x hx ↦ mem_colonAt.mpr (I.mul_mem_left X hx)
    have hbJ : (X : Polynomial K[X]) ^ b ∈ J := mem_colonAt.mpr (by simpa only [pow_succ'] using hb)
    obtain ⟨ks, hlen, hs, hJs⟩ := ih J (hIJ ha) hbJ
    obtain ⟨k, hk⟩ := axis_image I ha
    have hle : I.map constantCoeff ≤ J.map constantCoeff := Ideal.map_mono hIJ
    rw [hk, staircase_image hJs, Ideal.span_singleton_le_span_singleton] at hle
    have hhead : ks.headD 0 ≤ k := by simpa using natDegree_le_of_dvd hle (pow_ne_zero _ X_ne_zero)
    refine ⟨k::ks, by simp [hlen], List.pairwise_cons.mpr ⟨?_, hs⟩, hk, hJs⟩
    intro i hi
    cases ks with
    | nil => simp at hi
    | cons j js =>
      rcases List.mem_cons.mp hi with rfl | h
      · exact hhead
      · exact ((List.pairwise_cons.mp hs).1 _ h).trans hhead

private theorem staircase_unique {K : Type*} [Field K] (I : Ideal (Polynomial K[X])) {ks ls :
    List ℕ}
    (hlen : ks.length = ls.length) (hk : staircase K ks I) (hl : staircase K ls I) : ks = ls := by
  induction ks generalizing ls I with
  | nil => cases ls <;> simp_all
  | cons k ks ih =>
    cases ls with
    | nil => simp at hlen
    | cons l ls =>
      have heq := hk.1.symm.trans hl.1
      have h₁ := natDegree_le_of_dvd (Ideal.span_singleton_le_span_singleton.mp heq.le)
          (pow_ne_zero _ X_ne_zero)
      have h₂ := natDegree_le_of_dvd (Ideal.span_singleton_le_span_singleton.mp heq.ge)
          (pow_ne_zero _ X_ne_zero)
      have hkl : k = l := by simpa using le_antisymm h₂ h₁
      exact congrArg₂ List.cons hkl (ih _ (by simpa using hlen) hk.2 hl.2)

private theorem staircase_powers {K : Type*} [Field K] (ks : List ℕ) (I : Ideal (Polynomial K[X]))
    (hs : staircase K ks I) : (C (X : K[X])) ^ ks.sum ∈ I ∧
        (X : Polynomial K[X]) ^ ks.length ∈ I := by
  induction ks generalizing I with
  | nil => change I = ⊤ at hs; simp [hs]
  | cons k ks ih =>
    obtain ⟨hu, hv⟩ := ih _ hs.2
    have h0 : (X : K[X]) ^ k ∈ I.map constantCoeff := hs.1 ▸ Ideal.subset_span (Set.mem_singleton _)
    obtain ⟨g, hg, he⟩ := (Ideal.mem_map_iff_of_surjective _ (fun t ↦ ⟨C t, by simp⟩)).mp h0
    obtain ⟨w, hw⟩ : (X : Polynomial K[X]) ∣ C (X ^ k) - g := X_dvd_iff.mpr (by
      change constantCoeff (C (X ^ k) - g) = 0
      rw [map_sub, he, constantCoeff_apply, coeff_C_zero, sub_self])
    have hg' : C (X ^ k) = g + X * w := by rw [sub_eq_iff_eq_add.mp hw, add_comm g]
    constructor
    · rw [List.sum_cons, pow_add, ← map_pow, hg', add_mul]
      apply I.add_mem (I.mul_mem_right _ hg)
      rw [mul_assoc]
      exact mem_colonAt.mp ((colonAt I X).mul_mem_left w hu)
    · simpa [pow_succ'] using mem_colonAt.mp hv

end ColonLifts

section PunctualIdeals

open Polynomial

private abbrev SquareRing (F : Type*) [Field F] (n : ℕ) :=
  AdjoinRoot ((X : (AdjoinRoot ((X : F[X]) ^ n))[X]) ^ n)

private noncomputable def reduceInner (F : Type*) [Field F] (n : ℕ) :=
  Polynomial.mapRingHom (AdjoinRoot.mk ((X : F[X]) ^ n))

private noncomputable def toSquare (F : Type*) [Field F] (n : ℕ) : (F[X])[X] →+* SquareRing F n :=
  (AdjoinRoot.mk _).comp (reduceInner F n)

private theorem inner_surj (F : Type*) [Field F] (n : ℕ) : Function.Surjective (reduceInner F n) :=
  Polynomial.map_surjective _ Ideal.Quotient.mk_surjective

private theorem square_surj (F : Type*) [Field F] (n : ℕ) : Function.Surjective (toSquare F n) :=
  Ideal.Quotient.mk_surjective.comp (inner_surj F n)

private theorem square_ker_le {F : Type*} [Field F] (n : ℕ) (I : Ideal (F[X])[X])
    (hu : (C (X : F[X])) ^ n ∈ I) (hv : (X : (F[X])[X]) ^ n ∈ I) : RingHom.ker
        (toSquare F n) ≤ I := by
  let H := reduceInner F n
  have hk : RingHom.ker H ≤ I := by
    change RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk (Ideal.span {(X : F[X]) ^ n}))) ≤ I
    rw [Polynomial.ker_mapRingHom, Ideal.mk_ker, Ideal.map_span, Set.image_singleton,
        Ideal.span_singleton_le_iff_mem, map_pow]; exact hu
  intro w hw
  change AdjoinRoot.mk _ (H w) = 0 at hw
  obtain ⟨s, hs⟩ := AdjoinRoot.mk_eq_zero.mp hw
  obtain ⟨r, hr⟩ := inner_surj F n s
  have hx : H (X ^ n) = X ^ n := by
    change (X ^ n : (F[X])[X]).map _ = _; rw [Polynomial.map_pow, map_X]
  have hd : w - X ^ n * r ∈ RingHom.ker H :=
      RingHom.mem_ker.mpr (by rw [map_sub, map_mul, hx, show H r = s from hr, hs, sub_self])
  exact (I.sub_mem_iff_left (I.mul_mem_right r hv)).mp (hk hd)

private theorem square_powers {F : Type*} [Field F] (n : ℕ) (J : Ideal (SquareRing F n)) :
    (C (X : F[X])) ^ n ∈ J.comap (toSquare F n) ∧ (X : (F[X])[X]) ^ n ∈ J.comap (toSquare F n) := by
  constructor
  · change AdjoinRoot.mk _ ((C X ^ n).map (AdjoinRoot.mk _)) ∈ J
    rw [← map_pow, Polynomial.map_C, AdjoinRoot.mk_self, map_zero, map_zero]; exact J.zero_mem
  · change AdjoinRoot.mk _ ((X ^ n).map (AdjoinRoot.mk _)) ∈ J
    rw [Polynomial.map_pow, map_X, AdjoinRoot.mk_self]; exact J.zero_mem

private theorem card_comap_surj {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (hs :
    Function.Surjective φ) (I : Ideal S) :
    Nat.card (R ⧸ I.comap φ) = Nat.card (S ⧸ I) := by
  let f := (Ideal.Quotient.mk I).comp φ
  have hk : RingHom.ker f = I.comap φ := Ideal.ext (fun r ↦ Ideal.Quotient.eq_zero_iff_mem)
  rw [← hk]; exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective (f :=
      f) (Ideal.Quotient.mk_surjective.comp hs)).toEquiv

private noncomputable def localShape {F : Type*} [Field F] {n : ℕ} (J : Ideal (SquareRing F n)) :=
  (staircase_exists (J.comap (toSquare F n)) (square_powers n J).1 (square_powers n J).2).choose

private theorem localShape_spec {F : Type*} [Field F] {n : ℕ} (J : Ideal (SquareRing F n)) :
    (localShape J).length = n ∧ (localShape J).Pairwise (· ≥ ·) ∧ staircase F (localShape J)
        (J.comap (toSquare F n)) :=
  (staircase_exists _ (square_powers n J).1 (square_powers n J).2).choose_spec

private theorem localShape_size {F : Type*} [Field F] {n : ℕ} (J : Ideal (SquareRing F n)) :
    Nat.card (SquareRing F n ⧸ J) = Nat.card F ^ (localShape J).sum := by
  rw [← card_comap_surj _ (square_surj F n) J]
  exact staircase_quot_card _ _ (localShape_spec J).2.2

private theorem localShape_card {F : Type*} [Field F] [Finite F] {n : ℕ} (s : List ℕ)
    (hs : s.Pairwise (· ≥ ·)) (hl : s.length = n) (hb : s.sum ≤ n) :
    Nat.card {J : Ideal (SquareRing F n) // localShape J = s} = Nat.card F ^ s.tail.sum := by
  let G (J : {J : Ideal (SquareRing F n) // localShape J = s}) : {I // staircase F s I} :=
    ⟨J.1.comap (toSquare F n), by simpa only [J.property] using (localShape_spec J.1).2.2⟩
  apply (Nat.card_congr (Equiv.ofBijective G ⟨?_, ?_⟩)).trans (staircase_count F s hs)
  · intro J J' h
    exact Subtype.ext (Ideal.comap_injective_of_surjective _ (square_surj F n) (congrArg
        Subtype.val h))
  · rintro ⟨I, hI⟩
    obtain ⟨hu, hv⟩ := staircase_powers s I hI
    have hk := square_ker_le n I (I.mem_of_dvd (pow_dvd_pow _ hb) hu) (hl ▸ hv)
    obtain ⟨J, hJ⟩ := (Ideal.relIsoOfSurjective _ (square_surj F n)).surjective ⟨I, hk⟩
    have hJI : J.comap (toSquare F n) = I := congrArg Subtype.val hJ
    refine ⟨⟨J, staircase_unique I ((localShape_spec J).1.trans hl.symm) (hJI ▸ (localShape_spec
        J).2.2) hI⟩, Subtype.ext hJI⟩

end PunctualIdeals

section StaircaseMultiplicities

open Finset

private def stairVec : (n : ℕ) → (Fin n → ℕ) → List ℕ
  | 0, _ => []
  | n + 1, v => (∑ i, v i) :: stairVec n (fun i ↦ v i.succ)

private theorem stair_len (n) (v) : (stairVec n v).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [stairVec, ih]

private theorem stair_head (n) (v) : (stairVec n v).headD 0 = ∑ i, v i := by
  cases n <;> simp [stairVec]

private theorem stair_sorted (n) (v) : (stairVec n v).Pairwise (· ≥ ·) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    simp only [stairVec, List.pairwise_cons]; refine ⟨?_, ih _⟩
    intro a ha
    have h := ih (fun i ↦ v i.succ)
    have hh := stair_head n (fun i ↦ v i.succ)
    have hle : a ≤ (∑ i : Fin n, v i.succ) := by
      generalize stairVec n (fun i ↦ v i.succ) = s at ha h hh
      cases s with
      | nil => simp at ha
      | cons j s =>
        change j = _ at hh; rw [← hh]; rcases List.mem_cons.mp ha with rfl | hm
        · exact le_rfl
        · exact (List.pairwise_cons.mp h).1 _ hm
    rw [Fin.sum_univ_succ]; omega

private def vweight {n : ℕ} (v : Fin n → ℕ) : ℕ := ∑ i, (i.val + 1) * v i

private def vextra {n : ℕ} (v : Fin n → ℕ) : ℕ := ∑ i, i.val * v i

private theorem stair_sum (n) (v) : (stairVec n v).sum = vweight v := by
  induction n with
  | zero => simp [stairVec, vweight]
  | succ n ih =>
    simp only [stairVec, List.sum_cons, ih, vweight]
    rw [Fin.sum_univ_succ v, Fin.sum_univ_succ (fun i ↦ (i.val + 1) * v i)]
    simp only [Fin.val_zero, Fin.val_succ, zero_add, one_mul, add_assoc, add_right_inj,
        ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _; ring

private theorem stair_tail (n) (v) : (stairVec n v).tail.sum = vextra v := by
  cases n with
  | zero => simp [stairVec, vextra]
  | succ n => simp [stairVec, stair_sum, vweight, vextra, Fin.sum_univ_succ (fun i : Fin (n + 1) ↦
      i.val * v i)]

private theorem stair_inj (n : ℕ) : Function.Injective (stairVec n) := by
  induction n with
  | zero => exact fun a b _ ↦ Subsingleton.elim a b
  | succ n ih =>
    intro a b h
    obtain ⟨hh, ht⟩ := List.cons.inj h
    have he : (fun i : Fin n ↦ a i.succ) = (fun i : Fin n ↦ b i.succ) := ih ht
    change (∑ i, a i) = ∑ i, b i at hh
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ b, he] at hh
    exact funext (Fin.cases (add_right_cancel hh) (congrFun he))

private theorem stair_surj (n : ℕ) (s : List ℕ) (hn : s.length = n) (hs : s.Pairwise (· ≥ ·)) :
    ∃ v, stairVec n v = s := by
  induction n generalizing s with
  | zero => obtain rfl := List.length_eq_zero_iff.mp hn; exact ⟨Fin.elim0, rfl⟩
  | succ n ih =>
    cases s with
    | nil => simp at hn
    | cons j js =>
      obtain ⟨w, hw⟩ := ih js (by simpa using hn) (List.pairwise_cons.mp hs).2
      have hh : (∑ i, w i) = js.headD 0 :=
          (stair_head n w).symm.trans (congrArg (fun z ↦ z.headD 0) hw)
      have hle : js.headD 0 ≤ j := by cases js with
        | nil => exact Nat.zero_le _
        | cons k ks => exact (List.pairwise_cons.mp hs).1 k (by simp)
      refine ⟨Fin.cons (j - js.headD 0) w, ?_⟩
      simp only [stairVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hw, List.cons.injEq,
          and_true, hh]
      omega

end StaircaseMultiplicities

section CountingIdeals

-- At a closed point of degree D over F_Q, a staircase of size r accounts for Dr dimensions.
-- Its multiplicities give the exponents in the finite generating product.

open Polynomial Finset
variable {K : Type*} [Field K] {n : ℕ}

private abbrev Residue (j : Place K n) := AdjoinRoot j.2.val

private noncomputable def placeDeg (j : Place K n) := j.1.val.natDegree * j.2.val.natDegree

private theorem place_pos (j : Place K n) : 0 < placeDeg j :=
  Nat.mul_pos (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible j.1.2.2.1))
    (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible j.2.2.2.1))

private theorem residue_card (j : Place K n) : Nat.card (Residue j) = Nat.card K ^ placeDeg j := by
  change Nat.card (L₁ j.2) = _
  rw [cardL j.2, cardL j.1, ← pow_mul]; rfl

private abbrev Spot (j : Place K n) := SquareRing (Residue j) n

private noncomputable def boxAt [Finite K] (j : Place K n) : Coordinate j.1 j.2 ≃+* Spot j :=
    localBox j.1.val n n j.2.val

private abbrev lengthTuples (K : Type*) [Field K] [Finite K] (n : ℕ) :=
  {J : ∀ j : Place K n, Ideal (Spot j) // ∑ j, placeDeg j * (localShape (J j)).sum = n}

private noncomputable def torusLengthTuple (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    {I : Ideal (Torus K) // Module.finrank K (Torus K ⧸ I) = n} ≃ lengthTuples K n := by
  let e := Equiv.piCongrRight fun j : Place K n ↦ (boxAt j).idealComapOrderIso.toEquiv
  refine (global_tuple K n hn).trans (e.subtypeEquiv (fun J ↦ ?_)).symm
  have hsize (j : Place K n) : Nat.card (Coordinate j.1 j.2 ⧸ e J j) = Nat.card K ^
      (placeDeg j * (localShape (J j)).sum) := by
    change Nat.card (_ ⧸ (J j).comap (boxAt j).toRingHom) = _
    rw [card_comap_surj _ (boxAt j).surjective, localShape_size, residue_card, pow_mul]
  change _ ↔ (∏ j, Nat.card (Coordinate j.1 j.2 ⧸ e J j)) = _
  simp only [hsize, Finset.prod_pow_eq_pow_sum, Nat.pow_right_inj (Finite.one_lt_card (α := K))]

private abbrev Counts (n : ℕ) := Fin n → Fin (n + 1)

private abbrev toCounts {n : ℕ} (v : Counts n) : Fin n → ℕ := fun i ↦ (v i).val

private abbrev Layout (K : Type*) [Field K] [Finite K] (n : ℕ) :=
  {v : Place K n → Counts n // ∑ j, placeDeg j * vweight (toCounts (v j)) = n}

private noncomputable instance layoutFintype (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Fintype (Layout K n) := Fintype.ofFinite _

private theorem each_weight {ι : Type*} [Fintype ι] (D s : ι → ℕ) (hd : ∀ i, 0 < D i) (i : ι) :
    s i ≤ ∑ j, D j * s j :=
  (Nat.le_mul_of_pos_left _ (hd i)).trans (Finset.single_le_sum (fun j _ ↦
      Nat.zero_le (D j * s j)) (Finset.mem_univ i))

private theorem each_count {n : ℕ} (v : Fin n → ℕ) (i : Fin n) : v i ≤ vweight v :=
  each_weight (fun j : Fin n ↦ j.val + 1) v (fun _ ↦ Nat.succ_pos _) i

private abbrev Families {K : Type*} [Field K] [Finite K] {n : ℕ} (w : Layout K n) :=
  ∀ j : Place K n, {J : Ideal (Spot j) // localShape J = stairVec n (toCounts (w.val j))}

private noncomputable def shapeFamilies (K : Type*) [Field K] [Finite K] (n : ℕ) :
    ((w : Layout K n) × Families w) ≃ lengthTuples K n := by
  let G (z : (w : Layout K n) × Families w) : lengthTuples K n :=
    ⟨fun j ↦ (z.2 j).val, by simp only [(z.2 _).property, stair_sum]; exact z.1.property⟩
  refine Equiv.ofBijective G ⟨?_, ?_⟩
  · rintro ⟨w, a⟩ ⟨v, b⟩ he
    have hJ (j) : (a j).val = (b j).val :=
        congrFun (congrArg (fun z : lengthTuples K n ↦ z.val) he) j
    have hw : w = v := by
      apply Subtype.ext; funext j i; apply Fin.ext
      exact congrFun (stair_inj n (((a j).property.symm.trans (congrArg localShape (hJ j))).trans
          (b j).property)) i
    subst v
    congr 1; funext j; exact Subtype.ext (hJ j)
  · rintro ⟨J, hJ⟩
    choose w hw using fun j : Place K n ↦ stair_surj n _ (localShape_spec (J j)).1
        (localShape_spec (J j)).2.1
    have hh (j) : vweight (w j) = (localShape (J j)).sum :=
        (stair_sum n _).symm.trans (congrArg List.sum (hw j))
    have hcount (j) (i) : w j i ≤ n := by
      apply (each_count _ _).trans; rw [hh]; exact (each_weight _ _ place_pos j).trans hJ.le
    let v (j) : Counts n := fun i ↦ ⟨w j i, Nat.lt_succ_of_le (hcount j i)⟩
    have he (j) : toCounts (v j) = w j := rfl
    let L : Layout K n := ⟨v, by simp only [he, hh]; exact hJ⟩
    exact ⟨⟨L, fun j ↦ ⟨J j, (hw j).symm⟩⟩, rfl⟩

private theorem layout_card (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    Nat.card {I : Ideal (Torus K) // Module.finrank K (Torus K ⧸ I) = n} =
      ∑ w : Layout K n, (Nat.card K) ^ ∑ j, placeDeg j * vextra (toCounts (w.val j)) := by
  classical
  have hf (w : Layout K n) (j : Place K n) :=
    localShape_card (F := Residue j) (stairVec n (toCounts (w.val j)))
      (stair_sorted n _) (stair_len n _) (by
        rw [stair_sum]
        exact (each_weight _ _ place_pos j).trans w.property.le)
  let instFinF (w : Layout K n) (j : Place K n) : Finite {J : Ideal (Spot j) // localShape J =
      stairVec n (toCounts (w.val j))} :=
    Nat.finite_of_card_ne_zero (by rw [hf w j]; exact pow_ne_zero _ Nat.card_pos.ne')
  rw [Nat.card_congr ((torusLengthTuple K n hn).trans (shapeFamilies K n).symm), Nat.card_sigma]
  apply Finset.sum_congr rfl; intro w _
  change Nat.card (∀ j : Place K n, {J : Ideal (Spot j) // localShape J =
      stairVec n (toCounts (w.val j))}) = _
  simp only [Nat.card_pi, hf, stair_tail, residue_card, ← pow_mul, Finset.prod_pow_eq_pow_sum]

end CountingIdeals

section EffectiveDivisors

open Polynomial

private abbrev WithConstant (K : Type*) [Field K] (d : ℕ) :=
  {f : K[X] // f.Monic ∧ f.natDegree = d ∧ f.coeff 0 ≠ 0}

private abbrev MonicsAt (K : Type*) [Field K] (d : ℕ) := {f : K[X] // f.Monic ∧ f.natDegree = d}

private theorem monic_card (K : Type*) [Field K] (d : ℕ) : Nat.card (MonicsAt K d) =
    (Nat.card K) ^ d := by
  rw [Nat.card_congr ((monicEquivDegreeLT (R := K) d).trans (degreeLTEquiv K d).toEquiv),
      Nat.card_fun, Nat.card_fin]

private noncomputable def withConstantSuccEquiv (K : Type*) [Field K] (d : ℕ) :
    WithConstant K (d + 1) ≃ ({z : K // z ≠ 0} × MonicsAt K d) := by
  let f (x : WithConstant K (d + 1)) : {z : K // z ≠ 0} × MonicsAt K d :=
    (⟨x.val.coeff 0, x.property.2.2⟩, ⟨x.val.divX, by
      have hd := x.property.2.1
      have hd' : x.val.divX.natDegree = d := by rw [natDegree_divX_eq_natDegree_tsub_one, hd]; omega
      refine ⟨?_, hd'⟩
      change x.val.divX.coeff x.val.divX.natDegree = 1
      rw [hd', coeff_divX]; exact (congrArg x.val.coeff hd.symm).trans x.property.1⟩)
  let g (y : {z : K // z ≠ 0} × MonicsAt K d) : WithConstant K (d + 1) :=
    ⟨X * y.2.1 + C y.1.1, by
      have hd : (X * y.2.1).natDegree = d + 1 := by
        rw [natDegree_mul X_ne_zero y.2.2.1.ne_zero, natDegree_X, y.2.2.2, add_comm]
      have hlt : (C y.1.1).degree < (X * y.2.1).degree := by
        rw [degree_C y.1.2, degree_eq_natDegree (mul_ne_zero X_ne_zero y.2.2.1.ne_zero), hd]
        exact_mod_cast Nat.succ_pos d
      exact ⟨(monic_X.mul y.2.2.1).add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans
          hd,
        by simpa using y.1.2⟩⟩
  refine ⟨f, g, ?_, ?_⟩
  · intro x; exact Subtype.ext x.val.X_mul_divX_add
  · intro y; apply Prod.ext
    · apply Subtype.ext; simp [f, g]
    · apply Subtype.ext; ext i; simp [f, g, divX_add, coeff_divX]

private theorem torus_monic_card (K : Type*) [Field K] (d : ℕ) :
    Nat.card (WithConstant K (d + 1)) = (Nat.card K - 1) * (Nat.card K) ^ d := by
  rw [Nat.card_congr (withConstantSuccEquiv K d), Nat.card_prod, monic_card,
    ← Nat.card_congr (unitsEquivNeZero : Kˣ ≃ {a : K // a ≠ 0}), Nat.card_units]

private abbrev DivisorsAt (K : Type*) [Field K] (d : ℕ) := {s : Multiset K[X] //
  (∀ p ∈ s, p.Monic ∧ Irreducible p ∧ p.coeff 0 ≠ 0) ∧ (s.map natDegree).sum = d}

private noncomputable def factorMultisetEquiv (K : Type*) [Field K] (d : ℕ) :
    DivisorsAt K d ≃ WithConstant K d := by
  classical
  let prod (s : DivisorsAt K d) : WithConstant K d := ⟨s.val.prod, by
    have hm (p) (hp : p ∈ s.val) := (s.property.1 p hp).1
    refine ⟨?_, (natDegree_multiset_prod_of_monic _ hm).trans s.property.2, ?_⟩
    · simpa using monic_multiset_prod_of_monic s.val id hm
    · rw [coeff_zero_multiset_prod]
      apply Multiset.prod_ne_zero
      rintro h0
      obtain ⟨p, hp, hpz⟩ := Multiset.mem_map.mp h0
      exact (s.property.1 p hp).2.2 hpz⟩
  have inv (s : DivisorsAt K d) : UniqueFactorizationMonoid.normalizedFactors s.val.prod =
      s.val := by
    rw [UniqueFactorizationMonoid.normalizedFactors_prod_eq _ (fun p hp ↦ (s.property.1 p hp).2.1)]
    exact (Multiset.map_congr rfl (fun p hp ↦ (s.property.1 p hp).1.normalize_eq_self)).trans
        (Multiset.map_id _)
  refine Equiv.ofBijective prod ⟨?_, ?_⟩
  · intro a b he
    apply Subtype.ext
    rw [← inv a, ← inv b]
    exact congrArg UniqueFactorizationMonoid.normalizedFactors (congrArg Subtype.val he)
  · rintro ⟨f, hmon, hd, hc⟩
    let s := UniqueFactorizationMonoid.normalizedFactors f
    have hprod : s.prod = f :=
        (UniqueFactorizationMonoid.prod_normalizedFactors_eq hmon.ne_zero).trans
        hmon.normalize_eq_self
    have hm (p) (hp : p ∈ s) : p.Monic ∧ Irreducible p ∧ p.coeff 0 ≠ 0 := by
      have hi := UniqueFactorizationMonoid.irreducible_of_normalized_factor p hp
      refine ⟨(normalize_eq_self_iff_monic hi.ne_zero).mp
          (UniqueFactorizationMonoid.normalize_normalized_factor p hp), hi, ?_⟩
      have hdiv : p ∣ f := hprod ▸ Multiset.dvd_prod hp
      intro h
      obtain ⟨g, rfl⟩ := hdiv
      exact hc (by simp [coeff_mul, h])
    refine ⟨⟨s, hm, ?_⟩, Subtype.ext hprod⟩
    rw [← natDegree_multiset_prod_of_monic _ (fun p hp ↦ (hm p hp).1), hprod, hd]

end EffectiveDivisors

section BoundedFactorizations

open Polynomial Finset
variable {K : Type*} [Field K] [Finite K] {b B : ℕ}

private noncomputable def degWeight (a : AxisPrime K b → Fin (B + 1)) :=
    ∑ p, p.val.natDegree * (a p).val

private noncomputable def primeBag (a : AxisPrime K b → Fin (B + 1)) : Multiset K[X] :=
  ∑ p, Multiset.replicate (a p).val p.val

private theorem primeBag_count [DecidableEq K[X]] (a : AxisPrime K b → Fin (B + 1)) (p :
    AxisPrime K b) :
    (primeBag a).count p.val = (a p).val := by
  classical
  change Multiset.countAddMonoidHom p.val (∑ _, _) = _
  rw [map_sum]; change (∑ q : AxisPrime K b, (Multiset.replicate (a q).val q.val).count p.val) = _
  simp only [Multiset.count_replicate, Subtype.coe_inj, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

private theorem primeBag_valid (a : AxisPrime K b → Fin (B + 1)) (f : K[X]) (hf : f ∈ primeBag a) :
    f.Monic ∧ Irreducible f ∧ f.coeff 0 ≠ 0 ∧ f.natDegree ≤ b := by
  classical
  change f ∈ ∑ p : AxisPrime K b, Multiset.replicate _ p.val at hf
  obtain ⟨p, _, h⟩ := Multiset.mem_sum.mp hf
  have he := Multiset.eq_of_mem_replicate h
  exact he.symm ▸ p.property

private theorem primeBag_weight (a : AxisPrime K b → Fin (B + 1)) :
    ((primeBag a).map natDegree).sum = degWeight a := by
  change (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom natDegree)) (∑ _, _) = _
  rw [map_sum]; apply sum_congr rfl; intro p _
  change ((Multiset.replicate (a p).val p.val).map natDegree).sum = _
  simp [mul_comm]

private noncomputable def multiplicitiesEquiv (d : ℕ) (hb : d ≤ b) (hB : d ≤ B) :
    {a : AxisPrime K b → Fin (B + 1) // degWeight a = d} ≃ DivisorsAt K d := by
  classical
  let mapB (a : {a : AxisPrime K b → Fin (B + 1) // degWeight a = d}) : DivisorsAt K d :=
    ⟨primeBag a.1, fun f hf ↦ let h := primeBag_valid a.1 f hf; ⟨h.1, h.2.1, h.2.2.1⟩,
        (primeBag_weight a.1).trans a.2⟩
  refine Equiv.ofBijective mapB ⟨?_, ?_⟩
  · intro a c h
    apply Subtype.ext; funext p; apply Fin.ext
    exact ((primeBag_count a.1 p).symm.trans (congrArg (Multiset.count p.val) (congrArg (fun z :
        DivisorsAt K d ↦ z.val) h))).trans (primeBag_count c.1 p)
  · rintro ⟨s, hp, hs⟩
    have bound (t : Multiset K[X]) (ht : t ≤ s) : t.card ≤ (t.map natDegree).sum := by
      induction t using Multiset.induction with
      | empty => simp
      | cons p t ih =>
        have h := (hp p (Multiset.mem_of_le ht (Multiset.mem_cons_self p t))).2.1
        have hd := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible h)
        have hi := ih ((Multiset.le_cons_self t p).trans ht)
        simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]; omega
    let a (p : AxisPrime K b) : Fin (B + 1) := ⟨s.count p.val, Nat.lt_succ_of_le <|
      (Multiset.count_le_card _ _).trans ((bound _ le_rfl).trans (hs.le.trans hB))⟩
    have he : primeBag a = s := by
      ext f
      by_cases h : f.Monic ∧ Irreducible f ∧ f.coeff 0 ≠ 0 ∧ f.natDegree ≤ b
      · exact primeBag_count a (⟨f, h⟩ : AxisPrime K b)
      · have h₁ : f ∉ primeBag a := fun hf ↦ h (primeBag_valid a f hf)
        have h₂ : f ∉ s := by
          intro hf
          have hdeg := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem natDegree hf)
          exact h ⟨(hp f hf).1, (hp f hf).2.1, (hp f hf).2.2, hdeg.trans (hs.le.trans hb)⟩
        simp [Multiset.count_eq_zero.mpr h₁, Multiset.count_eq_zero.mpr h₂]
    refine ⟨⟨a, ?_⟩, Subtype.ext he⟩
    rw [← primeBag_weight, he, hs]

private theorem zero_monic (K : Type*) [Field K] : Nat.card (WithConstant K 0) = 1 := by
  rw [Nat.card_eq_one_iff_exists]
  refine ⟨⟨1, monic_one, natDegree_one, by simp⟩, fun f ↦ Subtype.ext ?_⟩
  have he := Polynomial.eq_C_of_natDegree_eq_zero f.2.2.1
  have hc : f.val.coeff 0 = 1 := (congrArg f.val.coeff f.2.2.1.symm).trans f.property.1
  simpa [hc] using he

end BoundedFactorizations

section TruncatedSeries

open Finset

private def geomF {R : Type*} [CommRing R] (m : ℕ) (z : R) := ∑ a : Fin (m + 1), z ^ (a : ℕ)

private theorem geomF_cancel {R : Type*} [CommRing R] (m : ℕ) (z : R) (h : z ^ (m + 1) = 0) :
    (1 - z) * geomF m z = 1 := by
  rw [geomF, Fin.sum_univ_eq_sum_range, mul_comm, geom_sum_mul_neg, h, sub_zero]

private theorem nil_shift {R : Type*} [CommRing R] {t : R} {n b k : ℕ} (ht : t ^ (n + 1) = 0) (h :
    n < k * (b + 1)) (a : R) :
    (a * t ^ k) ^ (b + 1) = 0 := by
  rw [mul_pow, ←pow_mul, pow_eq_zero_of_le (by omega : n + 1 ≤ k * (b + 1)) ht, mul_zero]

private theorem sum_by_degree {R T : Type*} [CommRing R] [Fintype T] (w : T → ℕ) (z : R) (b :
    ℕ) (hz : z ^ (b + 1) = 0) :
    (∑ x, z ^ (w x)) = ∑ d ∈ range (b + 1), (Nat.card {x // w x = d} : R) * z ^ d := by
  classical
  have hh (x : T) : z ^ (w x) = ∑ d ∈ range (b + 1), if w x = d then z ^ d else 0 := by
    rw [sum_ite_eq]; by_cases hb : w x ≤ b
    · simp [hb]
    · simp [show ¬ w x < b + 1 by omega, pow_eq_zero_of_le (by omega : b + 1 ≤ w x) hz]
  calc
    _ = ∑ x, ∑ d ∈ range (b + 1), if w x = d then z ^ d else 0 := sum_congr rfl fun x _ ↦ hh x
    _ = _ := by
      rw [sum_comm]; apply sum_congr rfl; intro d _
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

end TruncatedSeries

section EulerFactors

open Finset Polynomial
variable {R : Type*} [CommRing R]

private noncomputable def axisP (K : Type*) [Field K] [Finite K] (b N : ℕ) (z : R) :=
  ∏ p : AxisPrime K b, geomF N (z ^ p.val.natDegree)

private theorem axis_eval (K : Type*) [Field K] [Finite K] (b N : ℕ) (hb : b ≤ N) (z : R) (hz :
    z ^ (b + 1) = 0) :
    (1 - (Nat.card K : R) * z) * axisP K b N z = 1 - z := by
  classical
  let Q := (Nat.card K : R)
  have hsum : axisP K b N z = ∑ a : AxisPrime K b → Fin (N + 1), z ^ (degWeight a) := by
    simp only [axisP, geomF, Fintype.prod_sum, ← pow_mul, prod_pow_eq_pow_sum, degWeight]
  have H (d : ℕ) (hd : d ≤ b) : Nat.card {a : AxisPrime K b → Fin (N + 1) // degWeight a = d} =
      Nat.card (WithConstant K d) :=
    Nat.card_congr ((multiplicitiesEquiv d hd (hd.trans hb)).trans (factorMultisetEquiv K d))
  rw [hsum, sum_by_degree _ z b hz, sum_range_succ']
  rw [H 0 (Nat.zero_le _), zero_monic, pow_zero, Nat.cast_one, one_mul]
  have hpos : 1 ≤ Nat.card K := Nat.card_pos
  have hrest : (∑ d ∈ range b, (Nat.card {a : AxisPrime K b → Fin (N + 1) // degWeight a =
      d + 1} : R) * z ^ (d + 1)) =
      (Q - 1) * z * (∑ d ∈ range b, (Q * z) ^ d) := by
    rw [Finset.mul_sum]; apply sum_congr rfl; intro d hd
    rw [H _ (mem_range.mp hd), torus_monic_card, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one,
        Nat.cast_pow, pow_succ]; dsimp [Q]; ring
  rw [hrest]
  have hkill : (Q - 1) * z * (Q * z) ^ b = 0 := by
    rw [mul_pow, show (Q - 1) * z * (Q ^ b * z ^ b) = (Q - 1) * Q ^ b * z ^ (b + 1) by ring, hz,
        mul_zero]
  change (1 - Q * z) * (_ + 1) = _
  calc _ = (Q - 1) * z * ((∑ i ∈ range b, (Q * z) ^ i) * (1 - Q * z)) + (1 - Q * z) := by ring
       _ = _ := by rw [geom_sum_mul_neg]; linear_combination - hkill

private noncomputable def placeP (K : Type*) [Field K] [Finite K] (n : ℕ) (z : R) :=
  ∏ j : Place K n, geomF n (z ^ placeDeg j)

private theorem place_eval (K : Type*) [Field K] [Finite K] (n : ℕ) (z : R) (hz : z ^ (n + 1) = 0) :
    let Q := (Nat.card K : R)
    placeP K n z = (1 - Q * z) ^ 2 * geomF n (Q ^ 2 * z) * geomF n z := by
  classical
  intro Q
  have hk {a : R} : (a * z) ^ (n + 1) = 0 := by rw [mul_pow, hz, mul_zero]
  have hlocal (p : AxisPrime K n) :
      (∏ q : Second p, geomF n (z ^ (p.val.natDegree * q.val.natDegree))) * geomF n
          (z ^ p.val.natDegree) = geomF n ((Q * z) ^ p.val.natDegree) := by
    let d := p.val.natDegree
    have hd : 0 < d := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible p.2.2.1)
    have hb : n < d * (n / d + 1) := by rw [mul_comm, ← Nat.div_lt_iff_lt_mul hd]; omega
    have hn : (z ^ d) ^ (n / d + 1) = 0 := by rw [← pow_mul]; exact pow_eq_zero_of_le hb hz
    have H := axis_eval (L₁ p) (n / d) n (Nat.div_le_self _ _) (z ^ d) hn
    rw [cardL, Nat.cast_pow] at H
    change (1 - Q ^ d * z ^ d) * (∏ q : Second p, geomF n ((z ^ d) ^ q.val.natDegree)) =
        1 - z ^ d at H
    simp_rw [← pow_mul] at H
    rw [← mul_pow] at H
    have H₁ := geomF_cancel n (z ^ d) (pow_eq_zero_of_le (Nat.add_le_add_right (Nat.div_le_self n
        d) 1) hn)
    have H₂ := geomF_cancel n ((Q * z) ^ d) (by rw [pow_right_comm, hk]; exact zero_pow hd.ne')
    change _ * geomF n (z ^ d) = geomF n ((Q * z) ^ d)
    calc _ = geomF n ((Q * z) ^ d) * ((1 - (Q * z) ^ d) * (∏ q : Second p,
            geomF n (z ^ (d * q.val.natDegree)))) * geomF n (z ^ d) := by
             rw [← mul_assoc, mul_comm (geomF n _) (1 - _), H₂, one_mul]
         _ = _ := by rw [H, mul_assoc, H₁, mul_one]
  have HV : placeP K n z * axisP K n n z = axisP K n n (Q * z) := by
    rw [placeP, Fintype.prod_sigma]
    unfold axisP; rw [← prod_mul_distrib]; exact prod_congr rfl fun i _ ↦ hlocal i
  have H₁ := axis_eval K n n le_rfl z hz
  have H₂ := axis_eval K n n le_rfl (Q * z) hk
  change (1 - Q * z) * axisP K n n z = _ at H₁
  change (1 - Q * (Q * z)) * _ = _ at H₂
  have key : (1 - Q ^ 2 * z) * (1 - z) * placeP K n z = (1 - Q * z) ^ 2 := by
    rw [← H₁]
    calc
      _ = (1 - Q * z) * ((1 - Q * (Q * z)) * (placeP K n z * axisP K n n z)) := by ring
      _ = _ := by rw [HV, H₂]; ring
  rw [← key]
  have U := geomF_cancel n (Q ^ 2 * z) hk
  have V := geomF_cancel n z hz
  calc
    _ = placeP K n z * (((1 - Q ^ 2 * z) * geomF n (Q ^ 2 * z)) * ((1 - z) * geomF n z)) := by
      rw [U, V]
      ring
    _ = _ := by ring

end EulerFactors

section CountingCoefficients

open Finset Polynomial

private noncomputable instance placeDecEq {K : Type*} [Field K] {n : ℕ} :
    DecidableEq (Place K n) := Classical.decEq _
variable {R : Type*} [CommRing R]

private noncomputable def countingProduct (K : Type*) [Field K] [Finite K] (n : ℕ) (Q t : R) :=
  ∏ j : Place K n, ∏ i : Fin n, geomF n ((Q ^ i.val * t ^ (i.val + 1)) ^ placeDeg j)

private theorem counting_expand (K : Type*) [Field K] [Finite K] (n : ℕ) (Q t : R) :
    countingProduct K n Q t = ∑ a : Place K n → Counts n,
      Q ^ (∑ j, placeDeg j * vextra (toCounts (a j))) * t ^ (∑ j,
          placeDeg j * vweight (toCounts (a j))) := by
  classical
  have h (d : ℕ) (i : Fin n) (a : Fin (n + 1)) : ((Q ^ i.val * t ^ (i.val + 1)) ^ d) ^ a.val =
      Q ^ (d * (i.val * a.val)) * t ^ (d * ((i.val + 1) * a.val)) := by
    simp only [mul_pow, ← pow_mul]; congr 2 <;> ring
  have cell (j : Place K n) : (∏ i : Fin n, geomF n ((Q ^ i.val * t ^ (i.val + 1)) ^ placeDeg j)) =
      ∑ v : Counts n, Q ^ (placeDeg j * vextra (toCounts v)) * t ^ (placeDeg j * vweight (toCounts
          v)) := by
    simp only [geomF, Fintype.prod_sum, h, prod_mul_distrib, prod_pow_eq_pow_sum, vextra, vweight,
        Finset.mul_sum, toCounts]
  simp only [countingProduct, cell, Fintype.prod_sum, prod_mul_distrib, prod_pow_eq_pow_sum]

private theorem selected_coeff {T : Type*} [Fintype T] (q n : ℕ) (d w : T → ℕ)
    [Fintype {a // d a = n}] :
    ((∑ a : {a // d a = n}, q ^ (w a.val) : ℕ) : ℚ) =
      (∑ a : T, (C (q : ℚ)) ^ (w a) * X ^ (d a)).coeff n := by
  classical
  rw [Nat.cast_sum, finsetSum_coeff]
  simp only [Nat.cast_pow, ← map_pow, coeff_C_mul_X_pow, ← sum_filter]
  symm
  exact sum_subtype (univ.filter (fun a ↦ n = d a)) (by simp [eq_comm]) _

private theorem count_coeff (K : Type*) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    (Nat.card {I : Ideal (Torus K) // Module.finrank K (Torus K ⧸ I) = n} : ℚ) =
    (countingProduct K n (C (Nat.card K : ℚ)) X).coeff n := by
  rw [layout_card K n hn, counting_expand]
  exact @selected_coeff (Place K n → Counts n) _ (Nat.card K) n
    (fun a ↦ ∑ j, placeDeg j * vweight (toCounts (a j)))
    (fun a ↦ ∑ j, placeDeg j * vextra (toCounts (a j))) (layoutFintype K n)

private noncomputable def closedProduct {R : Type*} [CommRing R] (n : ℕ) (Q t : R) :=
  ∏ i : Fin (n + 1), (1 - Q ^ (i.val + 1) * t ^ (i.val + 1)) ^ 2 * geomF n (Q ^ (i.val + 2) * t ^
      (i.val + 1)) * geomF n (Q ^ i.val * t ^ (i.val + 1))

private theorem counting_closed (K : Type*) [Field K] [Finite K] (n : ℕ) (t : R) (ht :
    t ^ (n + 1) = 0) :
    countingProduct K n (Nat.card K : R) t = closedProduct n (Nat.card K : R) t := by
  let Q := (Nat.card K : R)
  have hk (k : ℕ) :=
      place_eval K n (Q ^ k * t ^ (k + 1)) (nil_shift (b := n) ht (by nlinarith :
      n < (k + 1) * (n + 1)) (Q ^ k))
  have hg0 : geomF n (0 : R) = 1 := by
    simpa using geomF_cancel n (0 : R) (zero_pow (Nat.succ_ne_zero n))
  rw [countingProduct, prod_comm, closedProduct, Fin.prod_univ_castSucc]
  simp only [Fin.val_last, ht, mul_zero, sub_zero, one_pow, hg0, mul_one, Fin.val_castSucc]
  apply prod_congr rfl; intro i _
  change placeP K n (Q ^ i.val * t ^ (i.val + 1)) = _
  rw [hk i.val]
  change (1 - Q * (Q ^ i.val * t ^ (i.val + 1))) ^ 2 * geomF n (Q ^ 2 * (Q ^ i.val * t ^ (i.val +
      1))) * _ = _
  rw [show Q * (Q ^ i.val * t ^ (i.val + 1)) = Q ^ (i.val + 1) * t ^ (i.val + 1) by ring,
    show Q ^ 2 * (Q ^ i.val * t ^ (i.val + 1)) = Q ^ (i.val + 2) * t ^ (i.val + 1) by ring]

end CountingCoefficients

section LaurentCoefficients

open LaurentPolynomial Polynomial Finset

private def summand (n r : ℤ) (h : ℕ) : ℤ :=
  if (h : ℤ) * (h + 1 + 2 * r) = 2 * n then (-1) ^ h else 0

private def halfTheta (n r : ℤ) : ℤ := ∑ h ∈ range (2 * n.toNat + 2), summand n r h

private theorem half_bound {n r : ℤ} (hr : -1 ≤ r) {h : ℕ} (hh : 2 * n.toNat + 2 ≤ h) :
    summand n r h = 0 := by
  apply ite_eq_right
  intro hs
  have ht : (1 : ℤ) ≤ h + 1 + 2 * r := by omega
  have hm := mul_le_mul_of_nonneg_left ht (Int.natCast_nonneg h)
  omega

private theorem half_extend (n r : ℤ) (hr : -1 ≤ r) (B : ℕ) (hB : 2 * n.toNat + 2 ≤ B) :
    halfTheta n r = ∑ h ∈ range B, summand n r h :=
  sum_subset (range_mono hB) (fun i _ hi ↦ half_bound hr (by simpa using hi))

private theorem term_shift (n r : ℤ) (h : ℕ) : summand n r (h + 1) = -summand (n - r - 1)
    (r + 1) h := by
  have he : (((h + 1 : ℕ) : ℤ) * ((h + 1 : ℕ) + 1 + 2 * r) = 2 * n) ↔
      (h : ℤ) * (h + 1 + 2 * (r + 1)) = 2 * (n - r - 1) := by
        push_cast; constructor <;> intro h <;> linarith
  simp only [summand, he, pow_succ, mul_neg, mul_one, neg_ite, neg_zero]

private theorem half_recurrence (n r : ℤ) (hr : -1 ≤ r) :
    halfTheta n r + halfTheta (n - r - 1) (r + 1) = if n = 0 then 1 else 0 := by
  let B := 2 * n.toNat + 2
  rw [half_extend n r hr (B + 1) (by dsimp [B]; omega),
    half_extend (n - r - 1) (r + 1) (by omega) B (by dsimp [B]; omega), sum_range_succ']
  simp only [term_shift, sum_neg_distrib]
  have h0 : summand n r 0 = if n = 0 then 1 else 0 := by
    simp only [summand, Nat.cast_zero, zero_mul, pow_zero]; split_ifs <;> omega
  rw [h0]; abel

private def mode (n r : ℤ) := halfTheta n r - halfTheta n (r - 1)

private theorem mode_recurrence (n r : ℤ) (hr : 0 < r) :
    mode n r = mode (n - 1) (r - 1) + mode (n - r) r - mode (n - r - 1) (r + 1) := by
  have h1 := half_recurrence n r (by omega)
  have h2 := half_recurrence n (r - 1) (by omega)
  have h3 := half_recurrence (n - 1) (r - 1) (by omega)
  have h4 := half_recurrence (n - 1) (r - 1 - 1) (by omega)
  unfold mode
  simp only [show n - (r - 1) - 1 = n - r by omega, show r - 1 + 1 = r by omega,
    show n - 1 - (r - 1) - 1 = n - r - 1 by omega, show n - 1 - (r - 1 - 1) - 1 = n - r by omega,
    show r - 1 - 1 + 1 = r - 1 by omega, show r + 1 - 1 = r by omega] at h1 h2 h3 h4 ⊢
  omega

private def lengths (n : ℕ) (r : ℤ) :=
    (Icc 1 (2 * n)).filter fun h : ℕ ↦ (h : ℤ) * (h + 1 + 2 * r) = 2 * n

private def solutions (n : ℕ) := ((Icc 1 (2 * n)) ×ˢ (Icc (-(n : ℤ)) n)).filter
  (fun p : ℕ × ℤ ↦ (p.1 : ℤ) * (p.1 + 1 + 2 * p.2) = 2 * n)

private def sSum (n : ℕ) (r : ℤ) : ℤ := ∑ h ∈ lengths n r, (-1) ^ h

private theorem solution_bounds {n h : ℕ} {a : ℤ} (hn : 0 < n) (hh : 0 < h)
    (he : (h : ℤ) * (h + 1 + 2 * a) = 2 * n) :
    0 < (h : ℤ) + 1 + 2 * a ∧ (h : ℤ) + 1 + 2 * a ≤ 2 * n ∧ -(n : ℤ) ≤ a ∧ a ≤ n := by
  have hp : 0 < (h : ℤ) * (h + 1 + 2 * a) := he.symm ▸ by omega
  have hk := pos_of_mul_pos_right hp (Int.natCast_nonneg h)
  have b1 := mul_le_mul_of_nonneg_left (show 1 ≤ (h : ℤ) + 1 + 2 * a by omega)
      (Int.natCast_nonneg h)
  have b2 := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ h by omega) hk.le
  omega

private theorem slice (n : ℕ) (hn : 0 < n) (r : ℤ) :
    (∑ p ∈ solutions n, if p.2 = r then (-1 : ℤ) ^ p.1 else 0) = sSum n r := by
  rw [← sum_filter, sSum]
  apply sum_nbij' Prod.fst (fun h ↦ (h, r))
  · rintro ⟨h, a⟩ hp
    simp only [solutions, mem_filter, mem_product, mem_Icc] at hp
    simpa only [lengths, mem_filter, mem_Icc, ← hp.2] using And.intro hp.1.1.1 hp.1.2
  · intro h hh
    obtain ⟨hb, he⟩ := mem_filter.mp hh
    have ha := (solution_bounds hn (mem_Icc.mp hb).1 he).2.2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb, mem_Icc.mpr ha⟩, he⟩, rfl⟩
  · rintro ⟨h, a⟩ hp; simp only [mem_filter] at hp; exact Prod.ext rfl hp.2.symm
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl

private noncomputable def row (n : ℕ) : LaurentPolynomial ℤ :=
  (T 1 - 2 + T (-1)) * aeval (T 1 + T (-1) : LaurentPolynomial ℤ) (kasselReutenauerPoly n)

private theorem signedCoeff (p : ℕ × ℤ) (r : ℤ) :
    (((-1) ^ p.1 * (T p.2 + T (-p.2)) : LaurentPolynomial ℤ)).coeff r =
      (if p.2 = r then (-1 : ℤ) ^ p.1 else 0) + (if p.2 = -r then (-1 : ℤ) ^ p.1 else 0) := by
  have hneg : r = -p.2 ↔ p.2 = -r := by omega
  rcases Nat.even_or_odd p.1 with he | ho
  · simp [he.neg_one_pow, T_apply, eq_comm (a := r) (b := p.2), hneg]
  · simp [ho.neg_one_pow, T_apply, eq_comm (a := r) (b := p.2), hneg, neg_ite, add_comm]

private theorem row_coeff (n : ℕ) (hn : 0 < n) (r : ℤ) : (row n).coeff r = sSum n r + sSum n
    (-r) := by
  rw [row, (kasselReutenauer_C_div_pow_eq_sum n hn).1, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
  simp only [signedCoeff, sum_add_distrib]
  exact congrArg₂ (· + ·) (slice n hn r) (slice n hn (-r))

private def flip (r : ℤ) (h : ℕ) := ((h : ℤ) + 1 + 2 * r).toNat

private theorem flip_spec {n : ℕ} (hn : 0 < n) (r : ℤ) (h : ℕ) (hh : h ∈ lengths n r) :
    flip r h ∈ lengths n (-r - 1) ∧ flip (-r - 1) (flip r h) = h ∧
      (-1 : ℤ) ^ h = -((-1 : ℤ) ^ (flip r h)) := by
  obtain ⟨hb, he⟩ := mem_filter.mp hh
  obtain ⟨hpos, hb'⟩ := mem_Icc.mp hb
  have hbds := solution_bounds hn hpos he
  have ht : ((flip r h : ℕ) : ℤ) = (h : ℤ) + 1 + 2 * r := Int.toNat_of_nonneg hbds.1.le
  have second : ((flip r h : ℕ) : ℤ) + 1 + 2 * (-r - 1) = h := by rw [ht]; ring
  refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_, ?_⟩
  · rw [second, ht, mul_comm]; exact he
  · unfold flip at ht ⊢; omega
  · rcases Nat.even_or_odd h with ev | od
    · have ho : Odd (flip r h) := Nat.odd_iff.mpr (by rw [Nat.even_iff] at ev; omega)
      rw [ev.neg_one_pow, ho.neg_one_pow, neg_neg]
    · have ho : Even (flip r h) := Nat.even_iff.mpr (by rw [Nat.odd_iff] at od; omega)
      rw [od.neg_one_pow, ho.neg_one_pow]

private theorem reflected (n : ℕ) (hn : 0 < n) (r : ℤ) : sSum n r = -sSum n (-r - 1) := by
  simp only [sSum, ← sum_neg_distrib]
  have rr : -(-r - 1) - 1 = r := by ring
  apply sum_nbij' (flip r) (flip (-r - 1))
  · exact fun h hh ↦ (flip_spec hn r h hh).1
  · intro h hh; simpa only [rr] using (flip_spec hn (-r - 1) h hh).1
  · exact fun h hh ↦ (flip_spec hn r h hh).2.1
  · intro h hh; simpa only [rr] using (flip_spec hn (-r - 1) h hh).2.1
  · exact fun h hh ↦ (flip_spec hn r h hh).2.2

private theorem half_row (n : ℕ) (hn : 0 < n) (r : ℤ) : halfTheta n r = sSum n r := by
  simp only [halfTheta, Int.toNat_natCast, sSum, lengths, sum_filter]
  change (∑ h ∈ range (2 * n + 2), summand n r h) = ∑ h ∈ Icc 1 (2 * n), summand n r h
  symm
  apply sum_subset (fun h hh ↦ mem_range.mpr (by obtain ⟨_, b⟩ := mem_Icc.mp hh; omega))
  intro h hh hnot
  apply ite_eq_right
  intro eq
  have hpos : 0 < h := by
    by_contra! h0
    have : h = 0 := by omega
    simp [this] at eq
    omega
  have b := solution_bounds hn hpos eq
  have upper := mul_le_mul_of_nonneg_left (show 1 ≤ (h : ℤ) + 1 + 2 * r by omega)
      (Int.natCast_nonneg h)
  apply hnot (mem_Icc.mpr ⟨hpos, by omega⟩)

private theorem coset_formula (n : ℕ) (hn : 0 < n) (r : ℤ) : (row n).coeff r = mode n r := by
  rw [row_coeff n hn, reflected n hn (-r), mode, half_row n hn, half_row n hn, neg_neg]
  exact (sub_eq_add_neg _ _).symm

private noncomputable def kr (n r : ℤ) : ℤ :=
  if n < 0 then 0 else if n = 0 then (if r = 0 then 1 else 0) else (row n.toNat).coeff r

private theorem normalized_mode (n r : ℤ) (hr : 0 ≤ r) : kr n r = mode n r := by
  by_cases hn : 0 < n
  · simp only [kr, not_lt_of_ge hn.le, hn.ne', ↓reduceIte]
    simpa only [Int.toNat_of_nonneg hn.le] using coset_formula n.toNat (by omega) r
  · have ht : n.toNat = 0 := by omega
    simp only [kr, mode, halfTheta, ht, mul_zero, zero_add, sum_range_succ, sum_range_zero,
      summand, Nat.cast_zero, zero_mul, pow_zero, Nat.cast_one, one_mul, pow_one]
    split_ifs <;> omega

private theorem kr_recurrence (n r : ℤ) (hr : 0 < r) :
    kr n r = kr (n - 1) (r - 1) + kr (n - r) r - kr (n - r - 1) (r + 1) := by
  rw [normalized_mode _ _ hr.le, normalized_mode _ _ (by omega : 0 ≤ r - 1),
    normalized_mode _ _ hr.le, normalized_mode _ _ (by omega : 0 ≤ r + 1)]
  exact mode_recurrence n r hr

end LaurentCoefficients

section FiniteProducts

-- Work with finite sums of monomials uⁿqʳ, where a change of exponents is always defined.
-- Removing the first geometric factor lets the shift act on coefficients through the cutoff.

open AddMonoidAlgebra Finset

private abbrev P := AddMonoidAlgebra ℤ (ℤ × ℤ)

private noncomputable def mon (n r : ℤ) : P := .single (n, r) 1

private def atC (f : P) (n r : ℤ) := f.coeff (n, r)

private theorem mon_mul (n r k s : ℤ) : mon n r * mon k s = mon (n + k) (r + s) := by
  simp [mon, single_mul_single]

private theorem mon_pow (n r : ℤ) (k : ℕ) : mon n r ^ k = mon (k * n) (k * r) := by
  induction k with
  | zero => simp [mon, one_def]; rfl
  | succ k ih => rw [pow_succ, ih, mon_mul]; push_cast; congr 1 <;> ring

private theorem atC_shift (n r i j : ℤ) (f : P) : atC (mon i j * f) n r = atC f (n - i)
    (r - j) := by
  simp [atC, mon, AddMonoidAlgebra.coeff_single_mul_apply, sub_eq_add_neg, add_comm]

private def shear : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun x := (x.1 + x.2, x.2)
  invFun x := (x.1 - x.2, x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := Prod.ext (by change x.1 + y.1 + (x.2 + y.2) = x.1 + x.2 + (y.1 + y.2); omega) rfl

private noncomputable def σ := AddMonoidAlgebra.domCongr ℤ ℤ shear

private theorem shear_mon (i j : ℤ) : σ (mon i j) = mon (i + j) j :=
  AddMonoidAlgebra.domCongr_single shear (i, j) 1

private theorem atC_shear (f : P) (n r : ℤ) : atC (σ f) n r = atC f (n - r) r :=
  AddMonoidAlgebra.coeff_domCongr shear f (n, r)

private noncomputable def geo (n r : ℤ) (b : ℕ) : P := ∑ j ∈ range (b + 1), mon n r ^ j

private theorem geo_cancel (n r : ℤ) (b : ℕ) :
    (1 - mon n r) * geo n r b = 1 - mon ((b + 1 : ℕ) * n) ((b + 1 : ℕ) * r) := by
  rw [geo, ← mon_pow, mul_comm, geom_sum_mul_neg]

private theorem shear_geo (n r : ℤ) (b : ℕ) : σ (geo n r b) = geo (n + r) r b := by
  simp only [geo, map_sum, map_pow, shear_mon]

private def nonnegP (f : P) : Prop := ∀ p ∈ f.coeff.support, 0 ≤ p.1

private theorem nonneg_one : nonnegP 1 := by
  intro p hp
  have he : p = 0 := by simpa [one_def] using hp
  simp [he]

private theorem nonneg_mul {f g : P} (hf : nonnegP f) (hg : nonnegP g) : nonnegP (f * g) := by
  intro p hp
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hp)
  exact add_nonneg (hf _ ha) (hg _ hb)

private theorem nonneg_mon {n r : ℤ} (hn : 0 ≤ n) : nonnegP (mon n r) := by
  intro p hp
  have he : p = (n, r) := by simpa [mon] using hp
  exact he ▸ hn

private theorem atC_neg {f : P} (hf : nonnegP f) {n r : ℤ} (hn : n < 0) : atC f n r = 0 := by
  by_contra h; exact (not_le.mpr hn) (hf _ (Finsupp.mem_support_iff.mpr h))

private theorem nonneg_geo {n r : ℤ} (hn : 0 ≤ n) (b : ℕ) : nonnegP (geo n r b) := by
  intro p hp
  simp only [geo, mon_pow, coeff_sum] at hp
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp (Finsupp.support_finsetSum hp)
  exact nonneg_mon (mul_nonneg (Int.natCast_nonneg j) hn) _ hj

private theorem nonneg_prod {ι : Type*} (s : Finset ι) (f : ι → P) (h : ∀ i, nonnegP (f i)) :
    nonnegP (∏ i ∈ s, f i) := by
  induction s using cons_induction with
  | empty => simpa using nonneg_one
  | cons i s hi ih => rw [prod_cons]; exact nonneg_mul (h _) ih

private theorem high_factor {f : P} (hf : nonnegP f) (n r k e : ℤ) (b : ℕ) (hk : n < k) (hk' :
    0 ≤ k) :
    atC (geo k e b * f) n r = atC f n r := by
  simp only [geo, sum_mul, mon_pow, atC, coeff_sum, Finsupp.finsetSum_apply]
  rw [sum_eq_single 0]
  · change atC (mon _ _ * f) n r = atC f n r
    rw [atC_shift]; simp
  · intro j _ hj
    change atC (mon _ _ * f) n r = 0
    rw [atC_shift]
    have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ j by omega) hk'
    exact atC_neg hf (by omega)
  · simp

private theorem remove_factor {f : P} (hf : nonnegP f) (b : ℕ) (n r e : ℤ) (hn : n ≤ b) :
    atC (geo 1 e b * f) n r - atC (geo 1 e b * f) (n - 1) (r - e) = atC f n r := by
  have h : (1 - mon 1 e) * (geo 1 e b * f) = f - mon ((b + 1 : ℕ) * 1) ((b + 1 : ℕ) * e) * f := by
    rw [← mul_assoc, geo_cancel, sub_mul, one_mul]
  rw [sub_mul, one_mul] at h
  have he := congrArg (fun z ↦ atC z n r) h
  have hsub (x y : P) : atC (x - y) n r = atC x n r - atC y n r := rfl
  have hn' : n - ((b + 1 : ℕ) : ℤ) * 1 < 0 := by omega
  rw [hsub, hsub, atC_shift, atC_shift, atC_neg hf hn', sub_zero] at he
  exact he

private noncomputable def block (m b : ℕ) (k e : ℤ) : P := ∏ i ∈ range m, geo (k + i) e b

private theorem block_nonneg (m b : ℕ) (k e : ℤ) (hk : 0 ≤ k) : nonnegP (block m b k e) :=
  nonneg_prod _ _ (fun i ↦ nonneg_geo (add_nonneg hk (Int.natCast_nonneg i)) b)

private theorem block_front (m b : ℕ) (k e : ℤ) : block (m + 1) b k e = geo k e b * block m b
    (k + 1) e := by
  rw [block, prod_range_succ', mul_comm]; simp [block, add_comm, add_left_comm]

private theorem block_back (m b : ℕ) (k e : ℤ) : block (m + 1) b k e = block m b k e * geo
    (k + m) e b :=
  prod_range_succ _ _

private theorem shear_block (m b : ℕ) (k e : ℤ) : σ (block m b k e) = block m b (k + e) e := by
  simp only [block, map_prod, shear_geo]; apply prod_congr rfl; intro i _; congr 1; ring

private noncomputable def approximant (m : ℕ) (B : P) :=
    B * block (m + 1) m 1 1 * block (m + 1) m 1 (-1)

private theorem product_recurrence (m : ℕ) {B : P} (hB : nonnegP B) (hσ : σ B = B)
    (n r : ℤ) (hn : n ≤ m) (hr : 0 < r) :
    let f := atC (approximant m B)
    f n r = f (n - 1) (r - 1) + f (n - r) r - f (n - r - 1) (r + 1) := by
  let A := B * block (m + 1) m 1 1 * block m m 2 (-1)
  let D := B * block m m 2 1 * block (m + 1) m 1 (-1)
  let C := B * block m m 2 1 * block m m 1 (-1)
  have hA : nonnegP A :=
      nonneg_mul (nonneg_mul hB (block_nonneg _ _ _ _ (by decide))) (block_nonneg _ _ _ _ (by
      decide))
  have hD : nonnegP D :=
      nonneg_mul (nonneg_mul hB (block_nonneg _ _ _ _ (by decide))) (block_nonneg _ _ _ _ (by
      decide))
  have hC : nonnegP C :=
      nonneg_mul (nonneg_mul hB (block_nonneg _ _ _ _ (by decide))) (block_nonneg _ _ _ _ (by
      decide))
  have hF₁ : approximant m B = geo 1 (-1) m * A := by
    rw [approximant, block_front m m 1 (-1)]; dsimp [A]; ring
  have hF₂ : approximant m B = geo 1 1 m * D := by
    rw [approximant, block_front m m 1 1]; dsimp [D]; ring
  have hAC : σ A = geo (2 + m) 1 m * C := by
    simp only [A, C, map_mul, hσ, shear_block, show (1:ℤ) + 1 = 2 by decide, show (2:ℤ)+ -1 =
        1 by decide]
    rw [block_back]; ring
  have hDC : D = geo (1 + m) (-1) m * C := by dsimp [D, C]; rw [block_back]; ring
  have h := remove_factor hA m (n - r) r (-1) (by omega)
  have g := remove_factor hD m n r 1 hn
  rw [← hF₁, ← atC_shear A n r, hAC, high_factor hC _ _ _ _ _ (by omega) (by omega),
      sub_neg_eq_add] at h
  rw [← hF₂, hDC, high_factor hC _ _ _ _ _ (by omega) (by omega)] at g
  dsimp only
  omega

private theorem nonneg_sub {f g : P} (hf : nonnegP f) (hg : nonnegP g) : nonnegP (f - g) := by
  rintro ⟨n, r⟩ hp; by_contra! hn
  have h := Finsupp.mem_support_iff.mp hp
  change ¬ atC f n r - atC g n r = 0 at h
  rw [atC_neg hf hn, atC_neg hg hn, sub_self] at h
  exact h rfl

private noncomputable def baseP (m : ℕ) : P := ∏ j ∈ range (m + 1), (1 - mon (j + 1) 0) ^ 2

private theorem base_nonneg (m : ℕ) : nonnegP (baseP m) := by
  apply nonneg_prod; intro j; rw [pow_two]
  have h := nonneg_sub nonneg_one (nonneg_mon (r := 0) (show 0 ≤ (j:ℤ) + 1 by omega))
  exact nonneg_mul h h

private theorem shear_base (m : ℕ) : σ (baseP m) = baseP m := by simp [baseP, shear_mon]

private noncomputable def finiteEuler (m : ℕ) := approximant m (baseP m)

private theorem euler_nonneg (m : ℕ) : nonnegP (finiteEuler m) :=
  nonneg_mul (nonneg_mul (base_nonneg m) (block_nonneg _ _ _ _ (by decide)))
      (block_nonneg _ _ _ _ (by decide))

private theorem euler_recurrence (m : ℕ) (n r : ℤ) (hn : n ≤ m) (hr : 0 < r) :
    let f := atC (finiteEuler m)
    f n r = f (n - 1) (r - 1) + f (n - r) r - f (n - r - 1) (r + 1) :=
        product_recurrence _ (base_nonneg m) (shear_base m) _ _ hn hr

private def mirror : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p t := Prod.ext rfl (by change - (p.2 + t.2) = -p.2 + -t.2; omega)

private noncomputable def mir := AddMonoidAlgebra.domCongr ℤ ℤ mirror

private theorem mir_mon (n r : ℤ) : mir (mon n r) = mon n (-r) :=
    AddMonoidAlgebra.domCongr_single mirror _ _

private theorem euler_even (m : ℕ) (n r : ℤ) : atC (finiteEuler m) n (-r) =
    atC (finiteEuler m) n r := by
  have he : mir (finiteEuler m) = finiteEuler m := by
    simp [finiteEuler, approximant, baseP, block, geo, mir_mon, mul_assoc, mul_comm]
  calc _ = atC (mir (finiteEuler m)) n r := (AddMonoidAlgebra.coeff_domCongr mirror _ (n, r)).symm
       _ = _ := by rw [he]

private def ignoreCharge : (ℤ × ℤ) →+ (ℤ × ℤ) := (AddMonoidHom.inl ℤ ℤ).comp (AddMonoidHom.fst ℤ ℤ)

private noncomputable def ρ := AddMonoidAlgebra.mapDomainRingHom ℤ ignoreCharge

private theorem forget_mon (n r : ℤ) : ρ (mon n r) = mon n 0 := AddMonoidAlgebra.mapDomain_single

private theorem forget_geo (n r : ℤ) (m : ℕ) : ρ (geo n r m) = geo n 0 m := by
  simp only [geo, map_sum, map_pow, forget_mon]

private theorem euler_project (m : ℕ) : ρ (finiteEuler m) =
    ∏ j ∈ range (m + 1), (1 - mon (((m + 1 : ℕ) : ℤ) * (1 + j)) 0) ^ 2 := by
  simp only [finiteEuler, approximant, baseP, block, map_mul, map_prod, map_pow, map_sub, map_one,
      forget_mon, forget_geo]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl; intro j _
  rw [add_comm (j : ℤ) 1, show ∀ x y : P, x ^ 2 * y * y = (x * y) ^ 2 by intros; ring, geo_cancel,
      mul_zero]

private theorem proj_low (m : ℕ) (n r : ℤ) (hn : n ≤ m) : atC (ρ (finiteEuler m)) n r =
    atC 1 n r := by
  let d (i : ℕ) : ℤ := ((m + 1 : ℕ) : ℤ) * (1 + i)
  have hd (i : ℕ) : (m : ℤ) < d i := by
    dsimp [d]; nlinarith [Int.natCast_nonneg m, Int.natCast_nonneg i,
        Int.mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg i)]
  have step (i : ℕ) {f : P} (hf : nonnegP f) : atC ((1 - mon (d i) 0) * f) n r = atC f n r := by
    rw [sub_mul, one_mul]; change atC f n r - atC (mon _ _ * f) n r = _
    rw [atC_shift, atC_neg hf (show n - d i < 0 by have := hd i; omega), sub_zero]
  rw [euler_project]; change atC (∏ j ∈ range _, (1 - mon (d j) 0) ^ 2) n r = _
  have cl (j : ℕ) :=
      nonneg_sub nonneg_one (nonneg_mon (r := 0) (show 0 ≤ d j by have := hd j; omega))
  generalize range (m + 1) = s
  induction s using cons_induction with
  | empty => simp
  | cons i s hi ih =>
    have hf : nonnegP (∏ j ∈ s, (1 - mon (d j) 0) ^ 2) :=
        nonneg_prod s _ (fun j ↦ by rw [pow_two]; exact nonneg_mul (cl j) (cl j))
    rw [prod_cons, pow_two, mul_assoc, step i (nonneg_mul (cl i) hf), step i hf, ih]

private theorem proj_extract {d : P} (n : ℤ) (h : ∀ r : ℤ, r ≠ 0 → atC d n r = 0) :
    atC (ρ d) n 0 = atC d n 0 := by
  change (d.coeff.mapDomain ignoreCharge) (n, 0) = d.coeff (n, 0)
  rw [Finsupp.mapDomain_apply, Finsupp.sum, Finset.sum_eq_single (n, 0)]
  · simp [ignoreCharge]
  · rintro ⟨a, r⟩ _ he
    by_cases ha : a = n
    · subst a
      have hr : r ≠ 0 := fun hr ↦ he (hr ▸ rfl)
      rw [show d.coeff (n, r) = 0 from h _ hr]; simp
    · simp [ignoreCharge, ha]
  · intro hnot
    rw [Finsupp.notMem_support_iff.mp hnot]; simp

private theorem total_determines_mid (f g : P) (n : ℤ) (hp : atC (ρ f) n 0 = atC (ρ g) n 0)
    (ho : ∀ r : ℤ, r ≠ 0 → atC f n r = atC g n r) : atC f n 0 = atC g n 0 := by
  have h := proj_extract (d := f - g) n (fun r hr ↦ sub_eq_zero.mpr (ho _ hr))
  rw [map_sub] at h
  change atC (ρ f) n 0 - atC (ρ g) n 0 = atC f n 0 - atC g n 0 at h
  omega

end FiniteProducts

section CoefficientComparison

open AddMonoidAlgebra LaurentPolynomial

private noncomputable def storeQ : LaurentPolynomial ℤ →+* P :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.inr ℤ ℤ)

private theorem storeT (i : ℤ) : storeQ (T i) = mon 0 i := AddMonoidAlgebra.mapDomain_single

private theorem embed_entry (i j : ℤ) (a : LaurentPolynomial ℤ) : atC (mon i 0 * storeQ a) i j =
    a.coeff j := by
  rw [atC_shift, sub_self, sub_zero]
  exact Finsupp.mapDomain_apply_of_injective (f := (AddMonoidHom.inr ℤ ℤ)) (fun a b h ↦
      congrArg Prod.snd h) _ _

private theorem proj_row (n : ℕ) : ρ (storeQ (row n)) = 0 := by
  simp only [row, map_mul, map_add, map_sub, map_ofNat, storeT, forget_mon]
  have h1 : mon 0 0 = 1 := rfl
  rw [h1]; ring

private noncomputable def storeRow (n : ℤ) : P :=
    if n = 0 then 1 else mon n 0 * storeQ (row n.toNat)

private theorem stored_entry (n r : ℤ) (hn : 0 ≤ n) : atC (storeRow n) n r = kr n r := by
  simp only [kr, not_lt_of_ge hn, storeRow, ↓reduceIte]
  split_ifs with h hr
  · subst n; subst r
    change (Finsupp.single (0 : ℤ × ℤ) (1 : ℤ)) 0 = 1; exact Finsupp.single_eq_same
  · subst n; simp [atC, one_def, hr]
  · exact embed_entry _ _ _

private theorem proj_stored_entry (n : ℤ) : atC (ρ (storeRow n)) n 0 = atC 1 n 0 := by
  by_cases hn : n = 0
  · simp [storeRow, hn]
  · simp only [storeRow, hn, ↓reduceIte, map_mul, proj_row, mul_zero]
    simp [atC, one_def, hn]

private theorem kr_even (n r : ℤ) : kr n (-r) = kr n r := by
  unfold kr
  split_ifs with hn h0 hr hrr
  all_goals first | rfl | omega | rw [row_coeff _ (by omega), row_coeff _ (by omega), neg_neg,
      add_comm]

private theorem euler_eq_kr (m : ℕ) (n r : ℤ) (hn : n ≤ m) : atC (finiteEuler m) n r = kr n r := by
  have h : ∀ k : ℕ, ∀ n : ℤ, n < k → n ≤ m → ∀ r, atC (finiteEuler m) n r = kr n r := by
    intro k
    induction k with
    | zero => intro n hn _ r; rw [atC_neg (euler_nonneg m) (by omega), kr, ite_eq_left (by omega)]
    | succ k ih =>
      intro n hn hb r
      by_cases hlt : n < k
      · exact ih _ hlt hb r
      have hp (j : ℤ) (hj : 0 < j) : atC (finiteEuler m) n j = kr n j := by
        rw [euler_recurrence m n j hb hj, kr_recurrence n j hj, ih (n - 1) (by omega) (by omega),
          ih (n - j) (by omega) (by omega), ih (n - j - 1) (by omega) (by omega)]
      have ho (j : ℤ) (hj : j ≠ 0) : atC (finiteEuler m) n j = kr n j := by
        rcases lt_or_gt_of_ne hj with hj | hj
        · rw [← neg_neg j, euler_even, kr_even]; exact hp _ (by omega)
        · exact hp _ hj
      by_cases hr : r = 0
      · subst r
        rw [← stored_entry n 0 (by omega)]
        apply total_determines_mid
        · rw [proj_low m n 0 hb, proj_stored_entry]
        · intro j hj; rw [stored_entry n j (by omega)]; exact ho j hj
      · exact ho _ hr
  exact h (n.toNat + 1) _ (by omega) hn r

end CoefficientComparison

section Specialization

open Polynomial LaurentPolynomial Finset

private def chargeScale : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun p := (p.1, p.2 + p.1)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp
  map_add' p q := Prod.ext rfl (by change p.2 + q.2 + (p.1 + q.1) = p.2 + p.1 + (q.2 + q.1); omega)

private noncomputable def evaluateQ (Q : ℚ) (hQ : Q ≠ 0) :=
    LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 Q hQ)

private noncomputable def specialize (Q : ℚ) (hQ : Q ≠ 0) : P →+* LaurentPolynomial ℚ :=
  (AddMonoidAlgebra.mapRingHom ℤ (evaluateQ Q hQ)).comp
    (AddMonoidAlgebra.curryRingEquiv.toRingHom.comp (AddMonoidAlgebra.domCongr ℤ ℤ
        chargeScale).toRingHom)

private theorem evaluate_t (Q : ℚ) (hQ) (r : ℤ) : evaluateQ Q hQ (T r) = Q ^ r := by
  rw [evaluateQ, eval₂_T, Units.val_zpow_eq_zpow_val]; rfl

private theorem spec_mon (Q : ℚ) (hQ) (i : ℕ) (r : ℤ) :
    specialize Q hQ (mon i r) = toLaurent (Polynomial.C (Q ^ (r + (i:ℤ))) * X ^ i) := by
  let e := AddMonoidAlgebra.domCongr ℤ ℤ chargeScale
  have h : e (mon i r) = mon i (r + i) := AddMonoidAlgebra.domCongr_single _ _ _
  change AddMonoidAlgebra.mapRingHom ℤ _ (AddMonoidAlgebra.curryRingEquiv (e _)) = _
  rw [h, mon, AddMonoidAlgebra.curryRingEquiv_single, AddMonoidAlgebra.mapRingHom_single,
      Polynomial.toLaurent_C_mul_X_pow, ← single_eq_C_mul_T]
  change AddMonoidAlgebra.single _ (evaluateQ Q hQ (T (r + i))) = _; rw [evaluate_t]

private theorem spec_coeff (Q : ℚ) (hQ) (n : ℕ) (hn : 0 < n) :
    (specialize Q hQ (finiteEuler n)).coeff n = Q ^ n * evaluateQ Q hQ (row n) := by
  let e := AddMonoidAlgebra.domCongr ℤ ℤ chargeScale
  let F := finiteEuler n
  have hC : (AddMonoidAlgebra.curryRingEquiv (e F)).coeff (n : ℤ) =
      (T n : LaurentPolynomial ℤ) * row n := by
    ext r
    change (e F).coeff ((n : ℤ), r) = _
    rw [show (e F).coeff ((n : ℤ), r) = atC F n (r - n) from AddMonoidAlgebra.coeff_domCongr
        chargeScale F (n, r),
      euler_eq_kr n _ _ le_rfl]
    simp only [kr, not_lt_of_ge (Int.natCast_nonneg n), Int.natCast_eq_zero, hn.ne',
      Int.toNat_natCast, ↓reduceIte, T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul,
          sub_eq_add_neg, add_comm]
  change (AddMonoidAlgebra.mapRingHom ℤ (evaluateQ Q hQ) (AddMonoidAlgebra.curryRingEquiv (e
      F))).coeff (n:ℤ) = _
  rw [AddMonoidAlgebra.coeff_mapRingHom, hC, map_mul, evaluate_t, zpow_natCast]

private theorem spec_closed (Q : ℚ) (hQ) (n : ℕ) :
    specialize Q hQ (finiteEuler n) = toLaurent (closedProduct n (Polynomial.C Q) X) := by
  let f := specialize Q hQ
  have hm (i : ℕ) (r : ℤ) : f (mon (1 + (i:ℤ)) r) = toLaurent (Polynomial.C (Q ^ (r + ((i + 1 :
      ℕ):ℤ))) * X ^ (i + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_comm (i:ℤ) 1] using spec_mon Q hQ (i + 1) r
  have hg (i : ℕ) (r : ℤ) : f (geo (1 + i) r n) = toLaurent (geomF n (Polynomial.C (Q ^ (r + ((i +
      1 : ℕ):ℤ))) * X ^ (i + 1))) := by
    simp only [geo, map_sum, map_pow, hm, geomF, Fin.sum_univ_eq_sum_range]
  have hpos (i:ℕ) : (1:ℤ) + (i + 1:ℕ) = ((i + 2:ℕ):ℤ) := by omega
  have hneg (i:ℕ) : (-1:ℤ) + (i + 1:ℕ) = (i:ℤ) := by omega
  change f (finiteEuler n) = _
  simp only [finiteEuler, approximant, baseP, block, map_mul, map_prod, map_pow, map_sub, map_one,
      closedProduct]
  simp only [hg, hpos, hneg, zpow_natCast, ← map_pow]
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl; intro i _
  rw [add_comm (i:ℤ) 1, hm, zero_add, zpow_natCast]
  simp only [map_mul]

end Specialization

section ZetaSeries

open PowerSeries

private abbrev PS := PowerSeries ℚ

private noncomputable abbrev E (f : PS) : PS := (exp ℚ).subst f

private theorem E_zero : E 0 = 1 := by simp [E, subst_zero_eq_C_constantCoeff]

private theorem E_add (f g : PS) (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) :
    E (f + g) = E f * E g := by
  have hs : constantCoeff (f + g) = 0 := by simp [hf, hg]
  rw [E, ← MvPowerSeries.expOfConstantCoeffZero_eq_subst (σ := Unit) (f + g) hs,
    MvPowerSeries.expOfConstantCoeffZero_add (a := f) (b := g) hf hg,
    MvPowerSeries.expOfConstantCoeffZero_eq_subst (σ := Unit) f hf,
    MvPowerSeries.expOfConstantCoeffZero_eq_subst (σ := Unit) g hg]

private noncomputable def L (x : ℚ) := rescale (-x) (log ℚ)

private theorem const_L (x : ℚ) : constantCoeff (L x) = 0 := by
  simp [L, ← coeff_zero_eq_constantCoeff]

private theorem E_L (x : ℚ) : E (L x) = 1 - C x * X := by
  calc E (L x) = rescale (-x) (E (log ℚ)) := by
         rw [E, L, rescale_eq_subst, rescale_eq_subst,
           subst_comp_subst_apply HasSubst.log (HasSubst.smul_X' (-x))]
       _ = _ := by simp [E, subst_exp_log, rescale_X, sub_eq_add_neg]

private theorem coeff_L (x : ℚ) {m : ℕ} (hm : m ≠ 0) : coeff m (L x) = -(x ^ m) / m := by
  simp only [L, coeff_rescale, coeff_log, hm, ↓reduceIte, Algebra.algebraMap_self_apply,
    neg_eq_neg_one_mul x, mul_pow, pow_succ (-1 : ℚ) m]
  have h : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by rw [← mul_pow]; simp
  linear_combination (norm := ring) (-(x ^ m) / m) * h

private theorem E_diff (a b c d : ℚ) :
    E (L a + L b - (L c + L d)) =
      (1 - C a * X) * (1 - C b * X) * ((1 - C c * X) * (1 - C d * X))⁻¹ := by
  apply (eq_mul_inv_iff_mul_eq (by simp : constantCoeff ((1 - C c * X) * (1 - C d * X)) ≠ 0)).2
  have h (x y : ℚ) := (E_add (L x) (L y) (const_L _) (const_L _)).trans (by rw [E_L, E_L])
  rw [← h, ← h, ← E_add, sub_add_cancel]
  · simp [const_L]
  · simp [const_L]

private theorem E_sum {ι : Type*} (s : Finset ι) (f : ι → PS) (hf : ∀ i, constantCoeff (f i) = 0) :
    E (∑ i ∈ s, f i) = ∏ i ∈ s, E (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [E_zero]
  | cons i s hi ih => rw [Finset.sum_cons, Finset.prod_cons, E_add _ _ (hf i) (by simp [hf]), ih]

private theorem zeta_of_counts {ι : Type*} (s : Finset ι) (N : ℕ → ℕ) (a b c d : ι → ℚ)
    (h : ∀ m : ℕ, m ≠ 0 → (N m : ℚ) =
      ∑ i ∈ s, ((c i) ^ m + (d i) ^ m - (a i) ^ m - (b i) ^ m)) :
    (exp ℚ).subst (PowerSeries.mk fun m : ℕ => if m = 0 then (0 : ℚ) else (N m : ℚ) / m) =
      ∏ i ∈ s, (1 - C (a i) * X) * (1 - C (b i) * X) *
        ((1 - C (c i) * X) * (1 - C (d i) * X))⁻¹ := by
  let f i := L (a i) + L (b i) - (L (c i) + L (d i))
  have hf i : constantCoeff (f i) = 0 := by simp [f, const_L]
  have hs : (PowerSeries.mk fun m : ℕ => if m = 0 then (0 : ℚ) else (N m : ℚ) / m) = ∑ i ∈ s,
      f i := by
    apply PowerSeries.ext
    intro m
    by_cases hm : m = 0
    · subst m
      rw [coeff_mk, ite_eq_left rfl, coeff_zero_eq_constantCoeff, map_sum]; simp [hf]
    rw [coeff_mk, ite_eq_right hm, h _ hm, Finset.sum_div, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, map_add, map_sub, coeff_L _ hm]; ring
  change E _ = _
  rw [hs, E_sum _ _ hf]
  exact Finset.prod_congr rfl fun i _ ↦ E_diff _ _ _ _

open Polynomial LaurentPolynomial

private def radius (n d : ℕ) : ℤ := ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)

private noncomputable def pointPolynomial (n : ℕ) (x : ℚ) : ℚ :=
  (x - 1) ^ 2 * x ^ (n - 1) * aeval (x + x⁻¹) (kasselReutenauerPoly n)

private theorem pointPolynomial_sum {n : ℕ} (hn : 1 ≤ n) {x : ℚ} (hx : x ≠ 0) :
    pointPolynomial n x = ∑ d ∈ n.divisors.filter Odd,
      (x ^ ((n : ℤ) + radius n d + 1) + x ^ ((n : ℤ) - radius n d - 1) -
        x ^ ((n : ℤ) + radius n d) - x ^ ((n : ℤ) - radius n d)) := by
  let F := LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 x hx)
  have hT (j : ℤ) : F (T j) = x ^ j := by
    change LaurentPolynomial.eval₂ _ _ _ = _
    rw [eval₂_T, Units.val_zpow_eq_zpow_val]; rfl
  have h := congrArg F (kasselReutenauer_C_div_pow_increasingSequences n hn).2.2.1
  rw [map_mul, aeval_def, Polynomial.hom_eval₂] at h
  rw [RingHom.ext_int (F.comp _) (algebraMap ℤ ℚ), ← aeval_def] at h
  simp only [map_add, map_sub, map_ofNat, map_sum, hT,
    zpow_one, zpow_neg_one] at h
  have hf : (x - 1) ^ 2 * x ^ (n - 1) = x ^ n * (x - 2 + x⁻¹) := by
    rw [show n = (n - 1) + 1 by omega, Nat.add_sub_cancel, pow_succ]
    field_simp
    ring
  rw [pointPolynomial, hf, mul_assoc, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  have h1 : ((n / d : ℕ) : ℤ) - ((d - 1) / 2 : ℕ) = radius n d + 1 := by unfold radius; omega
  have h2 : -((n / d : ℕ) : ℤ) + ((d - 1) / 2 : ℕ) = -radius n d - 1 := by unfold radius; omega
  rw [h1, h2, show - ((n / d : ℕ) : ℤ) + ((d + 1) / 2 : ℕ) = -radius n d by unfold radius; ring]
  change x ^ n * (x ^ (radius n d + 1) + x ^ (-radius n d - 1) - x ^ (radius n d) -
    x ^ (-radius n d)) = _
  simp only [← zpow_natCast x n, sub_eq_add_neg, zpow_add₀ hx, zpow_neg, zpow_one]
  ring

private abbrev PointIdeals (K : Type) [Field K] (n : ℕ) :=
  {I : Ideal (AddMonoidAlgebra K (ℤ × ℤ)) //
    Module.finrank K (AddMonoidAlgebra K (ℤ × ℤ) ⧸ I) = n}

end ZetaSeries

section PointCount

open Polynomial Finset

private theorem map_geomF {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m : ℕ) (z : R) :
    f (geomF m z) = geomF m (f z) := by simp only [geomF, map_sum, map_pow]

private theorem equal_coeff (K : Type*) [Field K] [Finite K] (n : ℕ) :
    (countingProduct K n (C (Nat.card K : ℚ)) X).coeff n = (closedProduct n (C (Nat.card K :
        ℚ)) X).coeff n := by
  let H := AdjoinRoot.mk ((X : ℚ[X]) ^ (n + 1))
  have hnil : (H X) ^ (n + 1) = 0 := by rw [← map_pow]; exact AdjoinRoot.mk_self
  have he := counting_closed K n (H X) hnil
  have hc : H (C (Nat.card K : ℚ)) = (Nat.card K : AdjoinRoot ((X : ℚ[X]) ^ (n + 1))) := by
    simp only [map_natCast]
  have eqH : H (countingProduct K n (C (Nat.card K : ℚ)) X) = H (closedProduct n (C (Nat.card K :
      ℚ)) X) := by
    simpa only [countingProduct, closedProduct, map_prod, map_mul, map_pow, map_sub, map_one,
        map_geomF, hc] using he
  have hd := AdjoinRoot.mk_eq_zero.mp ((map_sub H _ _).trans (sub_eq_zero.mpr eqH))
  exact sub_eq_zero.mp ((X_pow_dvd_iff.mp hd) n (Nat.lt_succ_self n))

private theorem count_eval (K : Type) [Field K] [Finite K] (n : ℕ) (hn : 0 < n) :
    let Q := (Nat.card K : ℚ)
    (Nat.card (PointIdeals K n) : ℚ) = pointPolynomial n Q := by
  intro Q
  have hx : Q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [count_coeff K n hn, equal_coeff]
  let F := closedProduct n (C Q) X
  have hcoef : F.toLaurent.coeff (n : ℤ) = F.coeff n :=
      Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective _ n
  change F.coeff n = _
  rw [← hcoef, ← spec_closed _ hx, spec_coeff _ hx _ hn]
  have hf : (Q - 1) ^ 2 * Q ^ (n - 1) = Q ^ n * (Q - 2 + Q⁻¹) := by
    rw [show n = (n - 1) + 1 by omega, Nat.add_sub_cancel, pow_succ]; field_simp; ring
  rw [pointPolynomial, hf, mul_assoc, row, map_mul, aeval_def, Polynomial.hom_eval₂,
    RingHom.ext_int ((evaluateQ Q hx).comp _) (algebraMap ℤ ℚ), ← aeval_def]
  simp only [map_sub, map_add, map_ofNat, evaluate_t, zpow_one, zpow_neg_one]

end PointCount

open Polynomial

/-- **Small values of the coefficients $a_{n,i}$.** The Kassel–Reutenauer coefficients satisfy
$a_{1,0} = 1$, $a_{2,0} = a_{2,1} = 1$, $a_{3,0} = 0$ and $a_{3,1} = a_{3,2} = 1$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, (2.3) and Table 2. -/
public theorem kasselReutenauerCoeff_small :
    kasselReutenauerCoeff 1 0 = 1 ∧ kasselReutenauerCoeff 2 0 = 1 ∧
      kasselReutenauerCoeff 2 1 = 1 ∧ kasselReutenauerCoeff 3 0 = 0 ∧
      kasselReutenauerCoeff 3 1 = 1 ∧ kasselReutenauerCoeff 3 2 = 1 := by
  decide

/-- **The first Kassel–Reutenauer polynomial.** The Kassel–Reutenauer polynomial $\bar P_1$ is the
constant polynomial $1$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Table 2. -/
public theorem kasselReutenauerPoly_one : kasselReutenauerPoly 1 = 1 := by
  have h : kasselReutenauerCoeff 1 0 = 1 := by decide
  simp [kasselReutenauerPoly, h]

/-- **The Kassel–Reutenauer polynomial $\bar P_2$.** The Kassel–Reutenauer polynomial
$\bar P_2(X) \in \mathbb{Z}[X]$ equals $X + 1$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Table 2. -/
public theorem kasselReutenauerPoly_two : kasselReutenauerPoly 2 = X + 1 := by
  have h0 : kasselReutenauerCoeff 2 0 = 1 := by decide
  have h1 : kasselReutenauerCoeff 2 1 = 1 := by decide
  simp [kasselReutenauerPoly, h0, h1, add_comm]

/-- **The third Kassel–Reutenauer polynomial.** The Kassel–Reutenauer polynomial $\bar P_3$ is
$X^2 + X - 2$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Table 2. -/
public theorem kasselReutenauerPoly_three : kasselReutenauerPoly 3 = X ^ 2 + X - 2 := by
  have h0 : kasselReutenauerCoeff 3 0 = 0 := by decide
  have h1 : kasselReutenauerCoeff 3 1 = 1 := by decide
  have h2 : kasselReutenauerCoeff 3 2 = 1 := by decide
  have hI : Finset.Icc 1 (3 - 1) = {1, 2} := by decide
  rw [kasselReutenauerPoly, hI, Finset.sum_pair (by decide), h0, h1, h2]
  simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, one_mul, zero_add]
  rw [Chebyshev.C_one, Chebyshev.C_two]
  ring

/-- **Zeta function of the Hilbert scheme of points on the two-dimensional torus.** Let $p$ be a
prime, $k \ge 1$, $q = p^k$ and $n \ge 1$. For $m \ge 1$ let $\mathbb{F}_{q^m}$ be the field with
$q^m$ elements and let $N_m$ be the number of ideals $I$ of the Laurent polynomial ring
$\mathbb{F}_{q^m}[x^{\pm 1}, y^{\pm 1}]$ (the group algebra of $\mathbb{Z} \times \mathbb{Z}$)
such that the quotient by $I$ has dimension $n$ over $\mathbb{F}_{q^m}$; this is the number of
$\mathbb{F}_{q^m}$-points of the Hilbert scheme $H^n$ of $n$ points on the torus. For an odd
divisor $d$ of $n$ put $r_n(d) = n/d - (d + 1)/2$, $a_d = n + r_n(d)$ and $b_d = n - r_n(d)$.
Then the zeta function $Z(t) = \exp\big(\sum_{m \ge 1} N_m t^m / m\big)$, a formal power series
with rational coefficients, is
$$Z(t) = \prod_{d} \frac{(1-q^{a_d}t)(1-q^{b_d}t)}{(1-q^{a_d+1}t)(1-q^{b_d-1}t)},$$
the product running over the odd divisors $d$ of $n$.

The exponents $a_d$, $b_d$, $a_d + 1$ and $b_d - 1$ are nonnegative integers.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.4, Proposition 5.5 (`jis-2026-26.4.4-prop-25`). -/
public theorem hilbertSchemeTorus_zeta_eq_prod (p k n : ℕ) [Fact p.Prime] (hk : 0 < k)
    (hn : 1 ≤ n) :
    let q : ℚ := (p : ℚ) ^ k
    let N : ℕ → ℕ := fun m =>
      Nat.card {I : Ideal (AddMonoidAlgebra (GaloisField p (k * m)) (ℤ × ℤ)) //
        Module.finrank (GaloisField p (k * m))
          (AddMonoidAlgebra (GaloisField p (k * m)) (ℤ × ℤ) ⧸ I) = n}
    let r : ℕ → ℤ := fun d => ((n / d : ℕ) : ℤ) - ((d + 1) / 2 : ℕ)
    PowerSeries.subst (PowerSeries.mk fun m : ℕ => if m = 0 then (0 : ℚ) else (N m : ℚ) / m)
        (PowerSeries.exp ℚ) =
      ∏ d ∈ n.divisors.filter Odd,
        (1 - PowerSeries.C (q ^ ((n : ℤ) + r d)) * PowerSeries.X) *
          (1 - PowerSeries.C (q ^ ((n : ℤ) - r d)) * PowerSeries.X) *
          ((1 - PowerSeries.C (q ^ ((n : ℤ) + r d + 1)) * PowerSeries.X) *
            (1 - PowerSeries.C (q ^ ((n : ℤ) - r d - 1)) * PowerSeries.X))⁻¹ := by
  intro q N r
  apply zeta_of_counts (n.divisors.filter Odd) N (fun d ↦ q ^ ((n : ℤ) + r d))
    (fun d ↦ q ^ ((n : ℤ) - r d)) (fun d ↦ q ^ ((n : ℤ) + r d + 1))
    (fun d ↦ q ^ ((n : ℤ) - r d - 1))
  intro m hm
  have hp := (Fact.out : p.Prime).ne_zero
  have hq : q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp)
  have he : (Nat.card (GaloisField p (k * m)) : ℚ) = q ^ m := by
    rw [GaloisField.card p (k * m) (mul_ne_zero hk.ne' hm), Nat.cast_pow, pow_mul]
  have h := count_eval (GaloisField p (k * m)) n hn
  change (N m : ℚ) = pointPolynomial n (Nat.card (GaloisField p (k * m)) : ℚ) at h
  rw [he, pointPolynomial_sum hn (pow_ne_zero m hq)] at h
  have swap (e : ℤ) : (q ^ m) ^ e = (q ^ e) ^ m := by
    rw [← zpow_natCast q m, ← zpow_natCast (q ^ e) m, zpow_comm]
  simp only [swap] at h
  exact h

end MetaMathlibExt
