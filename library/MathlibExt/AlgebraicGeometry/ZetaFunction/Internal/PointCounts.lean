/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Reverse
public import MathlibExt.NumberTheory.SchinzelZassenhaus.Kronecker

public noncomputable section

/-!
# Point counts over finite fields and the inverse zeta series

Internal helpers for `MathlibExt.AlgebraicGeometry.ZetaFunction.Rationality`.

The number of points of a scheme of finite type over a finite field over a finite extension is a
sum of residue degrees of scheme points. The integer coefficients of the inverse zeta series are
exponentially bounded and satisfy Newton's identity with the point counts. Eventual vanishing of
their Hankel determinants gives the point counts as a difference of two power sums.
-/

section ResiduePoints

open AlgebraicGeometry CategoryTheory

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal

universe u

/- A finite field has an extension of every positive degree in its own universe. -/
private theorem exists_finrank_eq (F : Type u) [Field F] [Finite F] {m : ℕ} (hm : 0 < m) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra F E), FiniteDimensional F E ∧
      Module.finrank F E = m := by
  obtain ⟨p, _⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have : NeZero m := ⟨hm.ne'⟩
  refine ⟨Polynomial.SplittingField (Polynomial.X ^ Nat.card F ^ m - Polynomial.X : Polynomial F),
    inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← (Polynomial.IsSplittingField.algEquiv (FiniteField.Extension F p m)
    (Polynomial.X ^ Nat.card F ^ m - Polynomial.X)).toLinearEquiv.finrank_eq]
  exact FiniteField.finrank_extension F p m

namespace Points
variable {F : Type u} [Field F] (E : Type u) [Field E] [Algebra F E]

/- Rational points of a scheme over a field, presented as morphisms between schemes satisfying
the commutative triangle for the structure morphisms. -/
private abbrev sections {Y : Scheme.{u}} (f : Y ⟶ Spec (.of F)) :=
  {g : Spec (.of E) ⟶ Y // g ≫ f = Spec.algebraMap F E}

/- The slice category description of extension points agrees with the triangle description. -/
private def overEquiv (X : Over (Spec (.of F))) :
    (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F E))) ⟶ X) ≃ sections E X.hom where
  toFun g := ⟨g.left, Over.w g⟩
  invFun g := Over.homMk g.val g.property
  left_inv _ := rfl
  right_inv _ := rfl

private lemma affine_bound {Y : Scheme.{u}} [IsAffine Y] (f : Y ⟶ Spec (.of F))
    [LocallyOfFiniteType f] : ∃ r : ℕ, ∀ (L : Type u) [Field L] [Algebra F L] [Finite L],
      Finite (sections L f) ∧ Nat.card (sections L f) ≤ Nat.card L ^ r := by
  let A := Γ(Y, ⊤)
  let φ := Spec.preimage (Y.isoSpec.inv ≫ f)
  let : Algebra F A := φ.hom.toAlgebra
  have he : Spec.algebraMap F A = Y.isoSpec.inv ≫ f := Spec.map_preimage _
  have ht : LocallyOfFiniteType (Spec.map φ) := by rw [Spec.map_preimage]; infer_instance
  have hft : RingHom.FiniteType φ.hom := HasRingHomProperty.Spec_iff.mp ht
  have : Algebra.FiniteType F A := hft
  let s := Algebra.EssFiniteType.finset F A
  refine ⟨Nat.card s, fun L _ _ _ => ?_⟩
  let i : sections L f → sections L (Spec.algebraMap F A) := fun g =>
    ⟨g.val ≫ Y.isoSpec.hom, by rw [he, Category.assoc, Iso.hom_inv_id_assoc]; exact g.property⟩
  have hi : Function.Injective i := fun g g' h =>
    Subtype.ext ((cancel_mono Y.isoSpec.hom).mp (congrArg Subtype.val h))
  let j : (A →ₐ[F] L) → (s → L) := fun g a => g a
  have hj : Function.Injective j := fun g g' h =>
    Algebra.EssFiniteType.algHom_ext L g g' fun a ha => congrFun h ⟨a, ha⟩
  have hk := hj.comp (Spec.homEquivAlgHom.injective.comp hi)
  exact ⟨Finite.of_injective _ hk, (Nat.card_le_card_of_injective _ hk).trans_eq Nat.card_fun⟩

/- Every field-valued point factors through some open of a finite affine cover. -/
private lemma finite_cover (X : Over (Spec (.of F))) [CompactSpace X.left] :
    ∃ f : (Σ i, sections E (X.left.affineCover.finiteSubcover.f i ≫ X.hom)) → sections E X.hom,
      Function.Surjective f := by
  let U := X.left.affineCover.finiteSubcover
  let f : (Σ i, sections E (U.f i ≫ X.hom)) → sections E X.hom := fun ⟨i, g⟩ =>
    ⟨g.val ≫ U.f i, by rw [Category.assoc]; exact g.property⟩
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨i, y, hy⟩ := U.exists_eq (g.val (IsLocalRing.closedPoint E))
    have hr : Set.range g.val ⊆ Set.range (U.f i) := by
      rintro _ ⟨z, rfl⟩
      exact ⟨y, hy.trans (congrArg g.val (Subsingleton.elim _ z))⟩
    let l := IsOpenImmersion.lift (U.f i) g.val hr
    have hl : l ≫ U.f i = g.val := IsOpenImmersion.lift_fac ..
    exact ⟨⟨i, l, by rw [← Category.assoc, hl]; exact g.property⟩, Subtype.ext hl⟩
  exact ⟨f, hf⟩

/-- A scheme of finite type over `F` has finitely many points with values in a finite field. -/
theorem finite_points [Finite E] (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom]
    [CompactSpace X.left] :
    Finite (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F E))) ⟶ X) := by
  let U := X.left.affineCover.finiteSubcover
  have : ∀ i, Finite (sections E (U.f i ≫ X.hom)) := fun i =>
    ((affine_bound (U.f i ≫ X.hom)).choose_spec E).1
  obtain ⟨f, hf⟩ := finite_cover E X
  have := Finite.of_surjective f hf
  exact Finite.of_injective (overEquiv E X) (overEquiv E X).injective

variable (X : Over (Spec (.of F)))

/- The scalar action on the residue field defined by the structure map of `X`. -/
@[instance_reducible] private def scalars (x : X.left) : Algebra F (X.left.residueField x) :=
  (Spec.preimage (X.left.fromSpecResidueField x ≫ X.hom)).hom.toAlgebra

/- The degree of the residue field, with `0` for an infinite extension. -/
private def degree (x : X.left) : ℕ :=
  letI := scalars X x
  Module.finrank F (X.left.residueField x)

private def embeddings (x : X.left) :=
  letI := scalars X x
  X.left.residueField x →ₐ[F] E

private def fiber (x : X.left) :=
  {a : X.left.residueField x ⟶ CommRingCat.of E //
    Spec.map a ≫ X.left.fromSpecResidueField x ≫ X.hom = Spec.algebraMap F E}

private def fiberEquiv (x : X.left) : fiber E X x ≃ embeddings E X x := by
  letI := scalars X x
  have he : Spec.algebraMap F (X.left.residueField x) =
      X.left.fromSpecResidueField x ≫ X.hom := Spec.map_preimage _
  refine Equiv.trans ?_ (Spec.homEquivAlgHom (A := X.left.residueField x) (R := F) (B := E))
  unfold fiber
  apply Equiv.subtypeEquiv Spec.homEquiv.symm
  intro a
  rw [he]
  rfl

private def pointsEquiv : (Over.mk (Spec.algebraMap F E) ⟶ X) ≃ Σ x : X.left, embeddings E X x := by
  let g : (Σ x : X.left, fiber E X x) → sections E X.hom := fun ⟨x, a⟩ =>
    ⟨Spec.map a.val ≫ X.left.fromSpecResidueField x, by rw [Category.assoc]; exact a.property⟩
  have hi : Function.Injective g := by
    rintro ⟨x, a⟩ ⟨y, b⟩ he
    have h : (Sigma.mk x a.val : Σ z : X.left, X.left.residueField z ⟶ CommRingCat.of E) =
        ⟨y, b.val⟩ := (Scheme.SpecToEquivOfField E X.left).symm.injective (congrArg Subtype.val he)
    obtain rfl : x = y := congrArg Sigma.fst h
    exact congrArg (Sigma.mk x) (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
  have hs : Function.Surjective g := by
    rintro ⟨f, hf⟩
    obtain ⟨⟨x, a⟩, rfl⟩ := (Scheme.SpecToEquivOfField E X.left).symm.surjective f
    rw [Scheme.SpecToEquivOfField_symm_apply, Category.assoc] at hf
    exact ⟨⟨x, a, hf⟩, rfl⟩
  exact ((overEquiv E X).trans (Equiv.ofBijective g ⟨hi, hs⟩).symm).trans
    (Equiv.sigmaCongrRight (fiberEquiv E X))

private lemma embeddings_nonempty [Finite E] (x : X.left) :
    Nonempty (embeddings E X x) ↔ degree X x ∣ Module.finrank F E := by
  let := scalars X x
  exact FiniteField.nonempty_algHom_iff_finrank_dvd

/- Points of `X` whose residue degrees divide the extension degree form a finite set. -/
private theorem finite_support [Finite E] [LocallyOfFiniteType X.hom] [CompactSpace X.left] :
    Finite {x : X.left // degree X x ∣ Module.finrank F E} := by
  have := finite_points E X
  have := Finite.of_surjective (pointsEquiv E X) (pointsEquiv E X).surjective
  let g : (Σ x : X.left, embeddings E X x) → {x : X.left // degree X x ∣ Module.finrank F E} :=
    fun ⟨x, f⟩ => ⟨x, (embeddings_nonempty E X x).mp ⟨f⟩⟩
  apply Finite.of_surjective g
  rintro ⟨x, hx⟩
  obtain ⟨f⟩ := (embeddings_nonempty E X x).mpr hx
  exact ⟨⟨x, f⟩, rfl⟩

/- The number of points over a finite field extension is the sum of the residue degrees
over the scheme points whose residue degrees divide the extension degree. -/
private theorem count [Finite E] [LocallyOfFiniteType X.hom] [CompactSpace X.left] :
    letI := finite_support E X
    letI := Fintype.ofFinite {x : X.left // degree X x ∣ Module.finrank F E}
    Nat.card (Over.mk (Spec.algebraMap F E) ⟶ X) =
      ∑ x : {x : X.left // degree X x ∣ Module.finrank F E}, degree X x.val := by
  let S := {x : X.left // degree X x ∣ Module.finrank F E}
  let : Finite S := finite_support E X
  let : Fintype S := Fintype.ofFinite S
  let e := Equiv.sigmaSubtypeEquivOfSubset (embeddings E X)
    (fun x => degree X x ∣ Module.finrank F E) (fun x f => (embeddings_nonempty E X x).mp ⟨f⟩)
  have hf (x : S) : Finite (embeddings E X x.val) := by
    let := scalars X x.val
    obtain ⟨g⟩ := (embeddings_nonempty E X x.val).mpr x.property
    change X.left.residueField x.val →ₐ[F] E at g
    have := Finite.of_injective g g.injective
    unfold embeddings
    infer_instance
  rw [Nat.card_congr (pointsEquiv E X), ← Nat.card_congr e, Nat.card_sigma]
  refine Finset.sum_congr rfl fun x _ => ?_
  let := scalars X x.val
  exact FiniteField.natCard_algHom_of_finrank_dvd x.property

variable [Finite F] [LocallyOfFiniteType X.hom] [CompactSpace X.left]

/- Only finitely many scheme points have positive residue degree bounded by `m`. -/
private lemma finite_degree_le (m : ℕ) : {x : X.left | 0 < degree X x ∧ degree X x ≤ m}.Finite := by
  obtain ⟨L, _, _, _, he⟩ := exists_finrank_eq F (Nat.factorial_pos m)
  have : Finite L := Module.finite_of_finite F
  have hs : {x : X.left | degree X x ∣ Module.finrank F L}.Finite := finite_support L X
  rw [he] at hs
  exact hs.subset fun _ h => Nat.dvd_factorial h.1 h.2

/- The finite set of scheme points of positive residue degree at most `m`. -/
private def cutoff (m : ℕ) : Finset X.left := (finite_degree_le X m).toFinset

@[simp] private lemma mem_cutoff (m : ℕ) (x : X.left) :
    x ∈ cutoff X m ↔ 0 < degree X x ∧ degree X x ≤ m := by simp [cutoff]

/-- The number of points over a finite extension of degree `m`, and `0` for `m = 0`. -/
def sequence (m : ℕ) : ℕ := ∑ x ∈ cutoff X m with degree X x ∣ m, degree X x

/-- The number of points over a finite extension `E` is `sequence X [E : F]`. -/
theorem sequence_eq [FiniteDimensional F E] :
    sequence X (Module.finrank F E) = Nat.card (Over.mk (Spec.algebraMap F E) ⟶ X) := by
  have : Finite E := Module.finite_of_finite F
  let := finite_support E X
  let := Fintype.ofFinite {x : X.left // degree X x ∣ Module.finrank F E}
  have hm : 0 < Module.finrank F E := Module.finrank_pos
  rw [sequence, count E X]
  apply Finset.sum_subtype
  intro x
  rw [Finset.mem_filter, mem_cutoff]
  exact ⟨And.right, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h hm, Nat.le_of_dvd hm h⟩, h⟩⟩

/- Extension point counts of a scheme of finite type over a finite field admit a common
exponential bound in the extension degree. -/
private theorem sequence_bound : ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m → sequence X m ≤ C ^ m := by
  let U := X.left.affineCover.finiteSubcover
  choose r hr using fun i : U.I₀ => affine_bound (U.f i ≫ X.hom)
  let a := Fintype.card U.I₀ + 1
  let t := Finset.univ.sup r
  have ha : 1 ≤ a := Nat.succ_pos _
  refine ⟨a * Nat.card F ^ t, Nat.mul_pos ha (Nat.pow_pos Nat.card_pos), fun m hm => ?_⟩
  obtain ⟨L, _, _, _, he⟩ := exists_finrank_eq F hm
  have : Finite L := Module.finite_of_finite F
  have : ∀ i, Finite (sections L (U.f i ≫ X.hom)) := fun i => (hr i L).1
  obtain ⟨g, hg⟩ := finite_cover L X
  have hL : Nat.card L = Nat.card F ^ m := by rw [Module.natCard_eq_pow_finrank (K := F), he]
  calc
    sequence X m = Nat.card (sections L X.hom) := by
      rw [← he, sequence_eq L X, Nat.card_congr (overEquiv L X)]
    _ ≤ Nat.card (Σ i, sections L (U.f i ≫ X.hom)) := Nat.card_le_card_of_surjective g hg
    _ ≤ ∑ _ : U.I₀, Nat.card L ^ t := by
      rw [Nat.card_sigma]
      exact Finset.sum_le_sum fun i hi => (hr i L).2.trans (Nat.pow_le_pow_right Nat.card_pos
        (Finset.le_sup hi))
    _ ≤ (a * Nat.card F ^ t) ^ m := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hL, mul_pow, ← pow_mul, ← pow_mul,
        Nat.mul_comm m t]
      exact Nat.mul_le_mul_right _ (le_trans (Nat.le_succ _) (Nat.le_self_pow hm.ne' a))

end Points
end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal

end ResiduePoints

section Tower

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal

universe u

/-- A family of finite extensions of a field, one of each positive degree. -/
structure Tower (F : Type u) [Field F] where
  E : ℕ → Type u
  [field : ∀ m, Field (E m)]
  [alg : ∀ m, Algebra F (E m)]
  [fd : ∀ m, FiniteDimensional F (E m)]
  rank : ∀ m, 0 < m → Module.finrank F (E m) = m

attribute [instance] Tower.field Tower.alg Tower.fd

namespace Tower

/-- A finite field has a family of finite extensions, one of each positive degree. -/
theorem exists_tower (F : Type u) [Field F] [Finite F] : Nonempty (Tower F) := by
  choose E f a fd h using fun n : ℕ => exists_finrank_eq F (show 0 < max 1 n by omega)
  exact ⟨{ E := E, field := f, alg := a, fd := fd, rank := fun m hm =>
    (h m).trans (max_eq_right hm) }⟩

end Tower

end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal

end Tower

section Euler

open AlgebraicGeometry CategoryTheory PowerSeries

namespace MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Euler

private def LD (f g : ℂ⟦X⟧) : Prop := constantCoeff f = 1 ∧ -derivative f = f * g

private lemma LD.one : LD 1 0 := by simp [LD]

private lemma LD.mul {f g h j : ℂ⟦X⟧} (hf : LD f g) (hh : LD h j) : LD (f * h) (g + j) := by
  refine ⟨by rw [map_mul, hf.1, hh.1, one_mul], ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination h * hf.2 + f * hh.2

private lemma LD.congr {f g h j : ℂ⟦X⟧} (hf : LD f g) (hh : LD h j) (n : ℕ)
    (he : X ^ (n + 1) ∣ f - h) : X ^ n ∣ g - j := by
  have hD : X ^ n ∣ derivative (f - h) := by
    rw [X_pow_dvd_iff] at he ⊢
    intro m hm
    rw [coeff_derivative, he _ (by omega), zero_mul]
  have hf' : IsUnit f := isUnit_iff_constantCoeff.mpr (by rw [hf.1]; exact isUnit_one)
  rw [← hf'.dvd_mul_left]
  have he' : X ^ n ∣ f - h := dvd_trans (pow_dvd_pow X (Nat.le_succ n)) he
  have hr : f * (g - j) = -derivative (f - h) - (f - h) * j := by
    rw [map_sub]
    linear_combination -hf.2 + hh.2
  rw [hr]
  exact dvd_sub hD.neg_right (dvd_mul_of_dvd_left he' j)

private lemma ld_linear (a : ℂ) : LD (1 - C a * X) (mk fun n => a ^ (n + 1)) := by
  refine ⟨by simp, ?_⟩
  rw [map_sub, derivative_one, derivative_C_mul_X, zero_sub, neg_neg, sub_mul, one_mul, mul_assoc]
  ext n
  rw [map_sub, coeff_mk, coeff_C_mul, coeff_C]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [← pow_one (X : ℂ⟦X⟧), coeff_X_pow_mul, coeff_mk]
    simp [pow_succ']

private lemma ld_local (d : ℕ) (hd : 0 < d) :
    LD (1 - X ^ d) (mk fun n => if d ∣ n + 1 then (d : ℂ) else 0) := by
  refine ⟨by simp [hd.ne'], ?_⟩
  rw [map_sub, derivative_one, derivative_X_pow, zero_sub, neg_neg, sub_mul, one_mul]
  ext n
  rw [coeff_C_mul_X_pow, map_sub, coeff_mk, coeff_X_pow_mul', coeff_mk]
  by_cases h : d ≤ n
  · have hn : n ≠ d - 1 := by omega
    simp only [ite_eq_right hn, ite_eq_left h, show n - d + 1 = n + 1 - d by omega,
      Nat.dvd_sub_iff_left (show d ≤ n + 1 by omega) (dvd_refl d), sub_self]
  · rw [ite_eq_right h, sub_zero]
    have he : n = d - 1 ↔ d ∣ n + 1 := by
      constructor
      · intro eq; rw [show n + 1 = d by omega]
      · intro hdv; have := Nat.le_of_dvd (Nat.succ_pos n) hdv; omega
    simp only [he]

/- The product of the linear terms `1 - aT`, with multiplicity. -/
private def factor (s : Multiset ℂ) : ℂ⟦X⟧ := (s.map (fun a => 1 - C a * X)).prod

private lemma ld_factor (s : Multiset ℂ) :
    LD (factor s) (mk fun n => (s.map (· ^ (n + 1))).sum) := by
  induction s using Multiset.induction_on with
  | empty =>
    convert LD.one using 1
    · simp [factor]
    · ext; simp
  | cons a s ih =>
    convert (ld_linear a).mul ih using 1
    · simp [factor]
    · ext; simp

section
universe u
variable {F : Type u} [Field F] (Y : Over (Spec (.of F)))

/- Inverse local zeta factors for a finite set `S` of points. -/
private def localProduct (S : Finset Y.left) : ℂ⟦X⟧ := ∏ y ∈ S, (1 - X ^ Points.degree Y y)

private lemma ld_localProduct (S : Finset Y.left) (hs : ∀ y ∈ S, 0 < Points.degree Y y) :
    LD (localProduct Y S) (mk fun n => ∑ y ∈ S,
      if Points.degree Y y ∣ n + 1 then (Points.degree Y y : ℂ) else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    convert LD.one using 1
    · simp [localProduct]
    · ext; simp
  | @insert a S ha ih =>
    convert (ld_local _ (hs a (Finset.mem_insert_self ..))).mul
      (ih fun y hy => hs y (Finset.mem_insert_of_mem hy)) using 1
    · simp [localProduct, ha]
    · ext; simp [ha]

/- An inverse zeta function agrees with a ratio of two finite products of linear terms if,
for every cutoff `m`, the cleared identity holds modulo `X^(m+1)` for a finite set of points of
positive degree containing all points of degree at most `m`. -/
private def Factors (P N : Multiset ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ S : Finset Y.left,
    (∀ y ∈ S, 0 < Points.degree Y y) ∧
    (∀ y, 0 < Points.degree Y y → Points.degree Y y ≤ m → y ∈ S) ∧
    X ^ (m + 1) ∣ factor P - localProduct Y S * factor N

/- The finite Euler-product criterion gives the signed characteristic power sums, with
multiplicities, over every finite extension. -/
private theorem count_of_factors [Finite F] [LocallyOfFiniteType Y.hom] [CompactSpace Y.left]
    {P N : Multiset ℂ} (h : Factors Y P N) (E : Type u) [Field E] [Algebra F E]
    [FiniteDimensional F E] :
    (Nat.card (Over.mk (Spec.algebraMap F E) ⟶ Y) : ℂ) =
      (P.map (· ^ Module.finrank F E)).sum - (N.map (· ^ Module.finrank F E)).sum := by
  classical
  have : Finite E := Module.finite_of_finite F
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := F) (M := E)).ne'
  obtain ⟨S, hs, hc, he⟩ := h (n + 1) (Nat.succ_pos n)
  have hcoeff := X_pow_dvd_iff.mp ((ld_factor P).congr
    ((ld_localProduct Y S hs).mul (ld_factor N)) (n + 1) he) n (Nat.lt_succ_self n)
  rw [map_sub, map_add, coeff_mk, coeff_mk, coeff_mk, sub_eq_zero] at hcoeff
  rw [hn, hcoeff, add_sub_cancel_right, ← Finset.sum_filter]
  let := Points.finite_support E Y
  let := Fintype.ofFinite {x : Y.left // Points.degree Y x ∣ Module.finrank F E}
  have hm (y : Y.left) : y ∈ S.filter (fun x => Points.degree Y x ∣ n + 1) ↔
      Points.degree Y y ∣ Module.finrank F E := by
    rw [hn, Finset.mem_filter]
    exact ⟨And.right, fun hy => ⟨hc y (Nat.pos_of_dvd_of_pos hy (Nat.succ_pos n))
      (Nat.le_of_dvd (Nat.succ_pos n) hy), hy⟩⟩
  rw [Finset.sum_subtype _ hm, Points.count E Y, Nat.cast_sum]

variable [Finite F] [LocallyOfFiniteType Y.hom] [CompactSpace Y.left]

/- The reciprocal of the zeta series. Every coefficient uses only finitely many points. -/
private def inverseZeta : ℂ⟦X⟧ := mk fun n => coeff n (localProduct Y (Points.cutoff Y n))

private lemma coeff_localProduct (m n : ℕ) (hm : m ≤ n) :
    coeff m (localProduct Y (Points.cutoff Y n)) =
      coeff m (localProduct Y (Points.cutoff Y m)) := by
  classical
  have hsub : Points.cutoff Y m ⊆ Points.cutoff Y n := by
    intro x hx
    simp only [Points.mem_cutoff] at hx ⊢
    exact ⟨hx.1, hx.2.trans hm⟩
  let s := Points.cutoff Y n \ Points.cutoff Y m
  have h : ∀ i ∈ s, m < Points.degree Y i := by
    intro i hi
    simp only [s, Finset.mem_sdiff, Points.mem_cutoff] at hi
    exact lt_of_not_ge fun hle => hi.2 ⟨hi.1.1, hle⟩
  have hprod (t : Finset Y.left) (ht : ∀ i ∈ t, m < Points.degree Y i) :
      coeff m (localProduct Y t * localProduct Y (Points.cutoff Y m)) =
        coeff m (localProduct Y (Points.cutoff Y m)) := by
    induction t using Finset.induction_on with
    | empty => simp [localProduct]
    | @insert i t hi ih =>
      have hmi := ht i (Finset.mem_insert_self ..)
      rw [show localProduct Y (insert i t) = (1 - X ^ Points.degree Y i) * localProduct Y t from
        Finset.prod_insert hi, mul_assoc, sub_mul, one_mul, map_sub,
        coeff_X_pow_mul', ite_eq_right hmi.not_ge, sub_zero]
      exact ih fun j hj => ht j (Finset.mem_insert_of_mem hj)
  have he := hprod s h
  unfold localProduct s at he
  rwa [Finset.prod_sdiff hsub] at he

/- The inverse zeta series and the product through degree `m` agree modulo `X^(m+1)`. -/
private theorem congr_localProduct (m : ℕ) :
    X ^ (m + 1) ∣ inverseZeta Y - localProduct Y (Points.cutoff Y m) := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub, inverseZeta, coeff_mk, coeff_localProduct Y n m (by omega), sub_self]

/- A split rational presentation of the inverse zeta series gives all the finite Euler-product
congruences. -/
private theorem factors_of_eq {P N : Multiset ℂ} (h : inverseZeta Y * factor N = factor P) :
    Factors Y P N := by
  intro m _
  refine ⟨Points.cutoff Y m, fun y hy => ((Points.mem_cutoff Y m y).mp hy).1,
    fun y hy hl => (Points.mem_cutoff Y m y).mpr ⟨hy, hl⟩, ?_⟩
  rw [← h, ← sub_mul]
  exact dvd_mul_of_dvd_left (congr_localProduct Y m) _

private lemma factor_reverse (s : Multiset ℂ) :
    (((s.map (fun a => Polynomial.X - Polynomial.C a)).prod.reverse : Polynomial ℂ) : ℂ⟦X⟧) =
      factor s := by
  induction s using Multiset.induction_on with
  | empty => simp [factor, Polynomial.reverse, Polynomial.reflect_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.reverse_mul_of_domain, Polynomial.coe_mul,
      ih, Polynomial.reverse, Polynomial.natDegree_X_sub_C, Polynomial.reflect_sub,
      Polynomial.reflect_one_X, Polynomial.reflect_C, pow_one]
    simp [factor]

/- A complex polynomial with constant term one factors using the roots of its reverse. -/
private lemma factor_of_polynomial (f : Polynomial ℂ) (hf : f.coeff 0 = 1) :
    (f : ℂ⟦X⟧) = factor f.reverse.roots := by
  have hn : f.reverse.natDegree = f.natDegree := by
    rw [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr
      (Or.inr (show f.coeff 0 ≠ 0 by rw [hf]; exact one_ne_zero)), Nat.sub_zero]
  have hm : f.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hn, Polynomial.coeff_reverse,
      Polynomial.revAt_le le_rfl, Nat.sub_self, hf]
  rw [← factor_reverse, ← (IsAlgClosed.splits _).eq_prod_roots_of_monic hm]
  change (f : ℂ⟦X⟧) = (Polynomial.reflect f.reverse.natDegree f.reverse : Polynomial ℂ)
  rw [hn, Polynomial.reverse, Polynomial.reflect_reflect]

private lemma constant_inverseZeta : constantCoeff (inverseZeta Y) = 1 := by
  have h0 : Points.cutoff Y 0 = ∅ := by
    ext x
    simp
    omega
  rw [← coeff_zero_eq_constantCoeff_apply, inverseZeta, coeff_mk, h0]
  simp [localProduct]

/- Eventual vanishing of the convolution of the inverse zeta coefficients with a polynomial
of constant coefficient one gives a split rational presentation at every cutoff. -/
private theorem factors_of_recurrence (Q : Polynomial ℂ) (hq : Q.coeff 0 = 1)
    (h : ∀ᶠ n in Filter.atTop, coeff n (inverseZeta Y * (Q : ℂ⟦X⟧)) = 0) :
    ∃ P N, Factors Y P N := by
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp h
  let P := trunc (m + 1) (inverseZeta Y * (Q : ℂ⟦X⟧))
  have he : inverseZeta Y * (Q : ℂ⟦X⟧) = (P : ℂ⟦X⟧) := by
    ext n
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hn
    · rfl
    · exact hm n (by omega)
  have hp : P.coeff 0 = 1 := by
    rw [← Polynomial.coeff_coe, ← he, coeff_zero_eq_constantCoeff_apply, map_mul,
      constant_inverseZeta, one_mul, ← coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, hq]
  rw [factor_of_polynomial Q hq, factor_of_polynomial P hp] at he
  exact ⟨_, _, factors_of_eq Y he⟩

/- Eventual vanishing of the Hankel determinants of the inverse zeta coefficients gives a
split rational presentation at every cutoff. -/
private theorem factors_of_hankel
    (h : ∀ᶠ k in Filter.atTop, (Matrix.hankelFin k (fun n => coeff n (inverseZeta Y))).det = 0) :
    ∃ P N, Factors Y P N := by
  obtain ⟨p, q, hq, he⟩ :=
    MathlibExt.NumberTheory.SchinzelZassenhaus.exists_rational_of_eventually_det_hankelFin_eq_zero
      _ h
  rw [show (mk fun n => coeff n (inverseZeta Y)) = inverseZeta Y by ext; simp] at he
  let c := (q.coeff 0)⁻¹
  refine factors_of_recurrence Y (Polynomial.C c * q) ?_ ?_
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hq]
  · have hn : inverseZeta Y * ((Polynomial.C c * q : Polynomial ℂ) : ℂ⟦X⟧) =
        ((Polynomial.C c * p : Polynomial ℂ) : ℂ⟦X⟧) := by
      rw [Polynomial.coe_mul, Polynomial.coe_mul, ← he]
      ring
    filter_upwards [Filter.eventually_gt_atTop (Polynomial.C c * p).natDegree] with n hn'
    rw [hn, Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt hn']

private lemma eq_sequence (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) :
    (∑ y ∈ Points.cutoff Y n, if Points.degree Y y ∣ m then (Points.degree Y y : ℂ) else 0) =
      Points.sequence Y m := by
  classical
  have he : (Points.cutoff Y n).filter (fun y => Points.degree Y y ∣ m) =
      (Points.cutoff Y m).filter (fun y => Points.degree Y y ∣ m) := by
    ext y
    simp only [Finset.mem_filter, Points.mem_cutoff]
    exact ⟨fun h => ⟨⟨h.1.1, Nat.le_of_dvd hm h.2⟩, h.2⟩,
      fun h => ⟨⟨h.1.1, h.1.2.trans hmn⟩, h.2⟩⟩
  rw [← Finset.sum_filter, he, Points.sequence, Nat.cast_sum]

/- The coefficients of the inverse zeta series satisfy the convolution identity with the
extension point counts. -/
private theorem recurrence (n : ℕ) :
    -(coeff (n + 1) (inverseZeta Y) * (n + 1 : ℂ)) =
      ∑ p ∈ Finset.antidiagonal n, coeff p.1 (inverseZeta Y) * Points.sequence Y (p.2 + 1) := by
  have hl := (ld_localProduct Y (Points.cutoff Y (n + 1))
    (fun y h => ((Points.mem_cutoff ..).mp h).1)).2
  have he := congrArg (coeff n) hl
  rw [map_neg, coeff_derivative, coeff_mul] at he
  rw [inverseZeta, coeff_mk, he]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := Finset.mem_antidiagonal.mp hp
  rw [coeff_mk, coeff_mk, coeff_localProduct Y p.1 (n + 1) (by omega),
    eq_sequence Y _ _ (Nat.succ_pos _) (by omega)]

private lemma coeff_bound : ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, ‖coeff n (inverseZeta Y)‖ ≤ (C : ℝ) ^ n := by
  obtain ⟨C, hC, hc⟩ := Points.sequence_bound Y
  refine ⟨C, hC, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff, constant_inverseZeta]
    | succ n =>
      refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < n + 1 by positivity)
      have hh := congrArg norm (recurrence Y n)
      rw [norm_neg, norm_mul, show ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 by
        simpa using Complex.norm_natCast (n + 1)] at hh
      rw [hh]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _p ∈ Finset.antidiagonal n, (C : ℝ) ^ (n + 1) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have h := Finset.mem_antidiagonal.mp hp
          rw [norm_mul, Complex.norm_natCast]
          refine (mul_le_mul (ih p.1 (by omega)) (show (Points.sequence Y (p.2 + 1) : ℝ) ≤
            (C : ℝ) ^ (p.2 + 1) by exact_mod_cast hc _ (Nat.succ_pos _))
            (by positivity) (by positivity)).trans_eq ?_
          rw [← pow_add, ← add_assoc, h]
        _ = (C : ℝ) ^ n.succ * (n + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.Nat.card_antidiagonal, mul_comm]
          simp

/-- The integer coefficient of degree `n` in the inverse zeta series. -/
def z (n : ℕ) : ℤ := coeff n (∏ y ∈ Points.cutoff Y n,
  (1 - (X : ℤ⟦X⟧) ^ Points.degree Y y))

/- The coefficients of the complex inverse zeta series come from `ℤ`. -/
private theorem cast_z (n : ℕ) : (z Y n : ℂ) = coeff n (inverseZeta Y) := by
  change (Int.castRingHom ℂ) _ = _
  rw [z, ← coeff_map, map_prod, inverseZeta, coeff_mk]
  simp [localProduct]

/-- The integer inverse zeta coefficients are bounded by `C ^ n` for some `C ≥ 1`. -/
theorem z_bound : ∃ C : ℕ, 1 ≤ C ∧ ∀ n, (z Y n).natAbs ≤ C ^ n := by
  obtain ⟨C, hC, h⟩ := coeff_bound Y
  refine ⟨C, hC, fun n => ?_⟩
  have hh := h n
  rw [← cast_z, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_pow] at hh
  exact_mod_cast (show ((z Y n).natAbs : ℝ) ≤ ↑(C ^ n) by rw [Nat.cast_natAbs]; exact hh)

private lemma recurrence_int (n : ℕ) :
    -(z Y (n + 1) * (n + 1 : ℤ)) =
      ∑ u ∈ Finset.antidiagonal n, z Y u.1 * Points.sequence Y (u.2 + 1) := by
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one,
    Int.cast_sum, cast_z]
  exact recurrence Y n

/-- In any commutative ring the inverse zeta series `Z` has `Z(0) = 1`, `-Z' = Z · ∑ Nₙ₊₁ Xⁿ`. -/
theorem ld_integral (R : Type) [CommRing R] :
    let Z : PowerSeries R := mk fun n => (z Y n : R)
    coeff 0 Z = 1 ∧ -derivative Z = Z * mk (fun n => (Points.sequence Y (n + 1) : R)) := by
  have hz : z Y 0 = 1 := by
    have h0 : Points.cutoff Y 0 = ∅ := by ext; simp; omega
    simp [z, h0]
  constructor
  · rw [coeff_mk, hz, Int.cast_one]
  · ext n
    simp only [map_neg, coeff_derivative, coeff_mk, coeff_mul]
    simpa only [eq_intCast, Int.cast_neg, Int.cast_mul, Int.cast_add, Int.cast_natCast,
      Int.cast_one, Int.cast_sum] using congrArg (Int.castRingHom R) (recurrence_int Y n)

/-- Eventually zero Hankel determinants of `z Y` make the counts differences of power sums. -/
theorem signed_counts_of_hankel (h : ∀ᶠ k in Filter.atTop, (Matrix.hankelFin k (z Y)).det = 0) :
    ∃ A B : Multiset ℂ, ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E],
      (Nat.card (Over.mk (Spec.algebraMap F E) ⟶ Y) : ℂ) =
        (A.map (· ^ Module.finrank F E)).sum - (B.map (· ^ Module.finrank F E)).sum := by
  have hc : ∀ᶠ k in Filter.atTop,
      (Matrix.hankelFin k (fun n => coeff n (inverseZeta Y))).det = 0 := by
    filter_upwards [h] with k hk
    have he := congrArg (Int.castRingHom ℂ) hk
    rw [RingHom.map_det, map_zero] at he
    have hmap : (Int.castRingHom ℂ).mapMatrix (Matrix.hankelFin k (z Y)) =
        Matrix.hankelFin k (fun n => coeff n (inverseZeta Y)) := by
      ext i j
      exact cast_z Y (i.val + j.val)
    rwa [hmap] at he
  obtain ⟨A, B, hf⟩ := factors_of_hankel Y hc
  exact ⟨A, B, count_of_factors Y hf⟩

end
end MathlibExt.AlgebraicGeometry.ZetaFunction.Internal.Euler

end Euler
