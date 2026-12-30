/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Defs
public import MathlibExt.NumberTheory.Rat.HasseMinkowski
public import MathlibExt.NumberTheory.Rat.Meyer
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.NumberTheory.Padics.Hensel

/-!
# Random Fano hypersurfaces: reduction to coefficient vectors

For a scaling-invariant predicate, the primitive coefficient count is twice the bounded-height
projective count. For homogeneous forms, adelic solubility is equivalent to solubility at every
place of `ℚ`. For `2 ≤ d ≤ n`, the primitive count in the ball of radius `A` is eventually bounded
below by a positive constant times `A^N`, where `N` is the number of monomials.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted

set_option autoImplicit false

namespace HassePrincipleRandomFano

open MvPolynomial Filter NumberField Real

open scoped LinearAlgebra.Projectivization

variable (d n : ℕ)

open IsDedekindDomain

open scoped Pointwise

/-- A homogeneous rational quadratic in `k` variables has a rational matrix expansion valid over
every field of characteristic zero. -/
lemma quad_expansion {k : ℕ} {f : MvPolynomial (Fin k) ℚ} (hf : f.IsHomogeneous 2) :
    ∃ M : Matrix (Fin k) (Fin k) ℚ, ∀ (K : Type) [Field K] [CharZero K] (x : Fin k → K),
      aeval x f = ∑ i, ∑ j, (M i j : K) * x i * x j := by
  change f ∈ homogeneousSubmodule (Fin k) ℚ 2 at hf
  rw [← homogeneousSubmodule_one_pow, sq, homogeneousSubmodule_one_eq_span_X,
    Submodule.span_mul_span] at hf
  induction hf using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩ := Set.mem_mul.mp hz
    refine ⟨Matrix.of (fun a b => if a = i then if b = j then 1 else 0 else 0), ?_⟩
    intro K _ _ x
    simp [ite_mul, apply_ite, Finset.sum_ite_irrel]
  | zero => exact ⟨0, by intros; simp⟩
  | add f g _ _ h₁ h₂ =>
    obtain ⟨M, hM⟩ := h₁
    obtain ⟨N, hN⟩ := h₂
    refine ⟨M + N, ?_⟩
    intro K _ _ x
    simp [hM K x, hN K x, add_mul, Finset.sum_add_distrib]
  | smul a f _ h =>
    obtain ⟨M, hM⟩ := h
    refine ⟨a • M, ?_⟩
    intro K _ _ x
    simp [hM K x, Rat.smul_def, Finset.mul_sum, mul_assoc]

private lemma real_projection : Nonempty (𝔸 →+* ℝ) := by
  let v : InfinitePlace ℚ := Classical.arbitrary _
  let ev : 𝔸 →+* v.Completion :=
    { toFun := fun x => x.1 v
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨(InfinitePlace.Completion.ringEquivRealOfIsReal
    (IsTotallyReal.isReal v)).toRingHom.comp ev⟩

private lemma padic_projection (p : ℕ) [hp : Fact p.Prime] : Nonempty (𝔸 →+* ℚ_[p]) := by
  suffices h : ∀ q : Nat.Primes, letI : Fact q.val.Prime := ⟨q.property⟩
      Nonempty (𝔸 →+* ℚ_[q.val]) from h ⟨p, hp.out⟩
  intro q
  obtain ⟨v, rfl⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).surjective q
  let ev : 𝔸 →+* v.adicCompletion ℚ :=
    { toFun := fun x => x.2 v
      map_one' := rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨(Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv.toRingHom.comp
    ev⟩

/-- A ring homomorphism between commutative `ℚ`-algebras carries solubility of a rational polynomial
from the source to the target. -/
lemma solution_map {σ : Type} {f : MvPolynomial σ ℚ} {R S : Type} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (φ : R →+* S) (h : HasSolutionsIn f R) :
    HasSolutionsIn f S := by
  obtain ⟨x, hx, hfx⟩ := h
  refine ⟨φ ∘ x, ?_, ?_⟩
  · rw [Set.range_comp, ← Ideal.map_span, hx, Ideal.map_top]
  · have he : aeval (φ ∘ x) = φ.toRatAlgHom.comp (aeval x : MvPolynomial σ ℚ →ₐ[ℚ] R) := by
      ext i
      simp
    rw [he, AlgHom.comp_apply, hfx, map_zero]

/-- Over a field with a `ℚ`-algebra structure, solubility of a rational polynomial means it has a
nonzero zero. -/
lemma solution_field {σ K : Type} [Field K] [Algebra ℚ K] {f : MvPolynomial σ ℚ} :
    HasSolutionsIn f K ↔ ∃ x : σ → K, x ≠ 0 ∧ aeval x f = 0 := by
  constructor
  · rintro ⟨x, hx, hfx⟩
    refine ⟨x, ?_, hfx⟩
    rintro rfl
    have hb : Ideal.span (Set.range (0 : σ → K)) ≤ ⊥ := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp
    exact top_ne_bot (le_bot_iff.mp (hx ▸ hb))
  · rintro ⟨x, hx, hfx⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact ⟨x, Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_range_self i))
      (isUnit_iff_ne_zero.mpr hi), hfx⟩

private lemma quad_hasse {k : ℕ} {f : MvPolynomial (Fin k) ℚ} (hf : f.IsHomogeneous 2)
    (hl : HasSolutionsIn f 𝔸) : HasSolutionsIn f ℚ := by
  obtain ⟨M, hM⟩ := quad_expansion hf
  have local_zero (K : Type) [Field K] [CharZero K] (h : Nonempty (𝔸 →+* K)) :
      ∃ x : Fin k → K, x ≠ 0 ∧ ∑ i, ∑ j, (M i j : K) * x i * x j = 0 := by
    obtain ⟨x, hx, hfx⟩ := solution_field.mp (solution_map h.some hl)
    exact ⟨x, hx, (hM K x).symm.trans hfx⟩
  obtain ⟨x, hx, hfx⟩ := (Rat.exists_quadratic_eq_zero_iff_forall_local M).mpr
    ⟨local_zero ℝ real_projection, fun p _ => local_zero ℚ_[p] (padic_projection p)⟩
  exact solution_field.mpr ⟨x, hx, by simpa [hM ℚ x] using hfx⟩

/-- The proportion of hypersurfaces of height at most `A` that are everywhere locally soluble. -/
noncomputable def localRatio (A : ℝ) : ℝ :=
  ((𝕍Loc d n ∩ heightLE d n A).ncard : ℝ) / (heightLE d n A).ncard

/-- The proportion of hypersurfaces of height at most `A` that are locally soluble everywhere but
have no rational point. -/
noncomputable def exceptionalRatio (A : ℝ) : ℝ :=
  ({V ∈ 𝕍Loc d n ∩ heightLE d n A | ¬ HasSolutionsIn V.rep.1 ℚ}.ncard : ℝ) /
    (heightLE d n A).ncard

private lemma soluble_local {σ : Type} {f : MvPolynomial σ ℚ} (hf : HasSolutionsIn f ℚ) :
    HasSolutionsIn f 𝔸 :=
  solution_map (algebraMap ℚ 𝔸) hf

private lemma density_decomposition (A : ℝ) :
    ρ d n A = localRatio d n A - exceptionalRatio d n A := by
  let B := heightLE d n A
  let L := 𝕍Loc d n ∩ B
  let Q := { V ∈ B | HasSolutionsIn V.rep.1 ℚ }
  have hQL : Q ⊆ L := fun _ h => ⟨soluble_local h.2, h.1⟩
  have diff : { V ∈ L | ¬ HasSolutionsIn V.rep.1 ℚ } = L \ Q := by
    ext V
    exact ⟨fun h => ⟨h.1, fun hq => h.2 hq.2⟩, fun h => ⟨h.1, fun hq => h.2 ⟨h.1.2, hq⟩⟩⟩
  change (Q.ncard : ℝ) / B.ncard = (L.ncard : ℝ) / B.ncard -
    ({ V ∈ L | ¬ HasSolutionsIn V.rep.1 ℚ }.ncard : ℝ) / B.ncard
  rw [diff]
  by_cases hB : B.Finite
  · have hL : L.Finite := hB.subset Set.inter_subset_right
    rw [← Set.ncard_sdiff_add_ncard_of_subset hQL hL, Nat.cast_add, add_div]
    exact (add_sub_cancel_left _ _).symm
  · simp [Set.Infinite.ncard hB]

/-- The exceptional proportion for quadrics vanishes for every height bound. -/
lemma exceptional_quadratic (A : ℝ) : exceptionalRatio 2 n A = 0 := by
  have h : { V ∈ 𝕍Loc 2 n ∩ heightLE 2 n A | ¬ HasSolutionsIn V.rep.1 ℚ } = ∅ := by
    exact Set.eq_empty_of_forall_notMem fun V hv => hv.2 (quad_hasse V.rep.2 hv.1.1)
  rw [exceptionalRatio, h, Set.ncard_empty, Nat.cast_zero, zero_div]

/-! ### Normalisation and the bounded-height parameter space -/

/-- Exponent vectors of monomials of total degree `d` in `n + 1` variables. -/
abbrev Mon := {m : Fin (n + 1) →₀ ℕ // m.degree = d}

/-- The finite type of monomials of fixed degree in `n + 1` variables. -/
noncomputable instance monFintype : Fintype (Mon d n) :=
  (Finsupp.finite_of_degree_eq (σ := Fin (n + 1)) d).fintype

/-- Rational polynomials in `n + 1` variables, with no degree restriction. -/
abbrev Form := MvPolynomial (Fin (n + 1)) ℚ
/-- Integer coefficient vectors indexed by `Mon d n`. -/
abbrev Vec := Mon d n → ℤ

/-- The rational polynomial with degree-`d` coefficient vector `a` and all other coefficients
zero. -/
noncomputable def form (a : Vec d n) : Form n :=
  ∑ i : Mon d n, monomial i.1 (a i : ℚ)

/-- The Euclidean length of the integer coefficient vector. -/
noncomputable def lengthVec (a : Vec d n) : ℝ :=
  √(∑ i, (a i : ℝ) ^ 2)

/-- Only units of `ℤ` divide all coordinates of the vector. -/
def Primitive (a : Vec d n) : Prop := ∀ k : ℤ, (∀ i, k ∣ a i) → IsUnit k

private noncomputable def denLCM (f : Form n) := f.support.lcm fun m => (f.coeff m).den
private noncomputable def cleared (f : Form n) (m : Fin (n + 1) →₀ ℕ) : ℤ :=
  (denLCM n f * f.coeff m).num
private noncomputable def content (f : Form n) := f.support.gcd (cleared n f)
private noncomputable def vector (V : 𝕍 d n) : Vec d n :=
  fun i => cleared n V.rep.1 i.1 / content n V.rep.1

variable {d n}

private lemma coeff_form (a : Vec d n) (i : Mon d n) : (form d n a).coeff i.1 = a i := by
  classical
  rw [form, coeff_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have hj : j.1 ≠ i.1 := fun e => h (Subtype.ext e)
    simp [coeff_monomial, hj]
  · simp

/-- The form associated to an integer coefficient vector is homogeneous of degree `d`. -/
lemma form_homogeneous (a : Vec d n) : (form d n a).IsHomogeneous d := by
  exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ i.property

private lemma rep_ne (V : 𝕍 d n) : V.rep.1 ≠ 0 :=
  fun h => V.rep_ne_zero (Subtype.ext h)

private lemma denLCM_ne (f : Form n) : denLCM n f ≠ 0 :=
  Finset.lcm_ne_zero_iff.mpr fun _ _ => Rat.den_ne_zero _

private lemma cleared_spec (f : Form n) (m : Fin (n + 1) →₀ ℕ) :
    (cleared n f m : ℚ) = denLCM n f * f.coeff m := by
  by_cases h : m ∈ f.support
  · obtain ⟨k, hk⟩ : (f.coeff m).den ∣ denLCM n f :=
      Finset.dvd_lcm (f := fun j => (f.coeff j).den) h
    have he : (denLCM n f : ℚ) * f.coeff m = ((k * (f.coeff m).num : ℤ) : ℚ) := by
      rw [hk, Nat.cast_mul, mul_comm (↑(f.coeff m).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
      push_cast
      rfl
    rw [cleared, he, Rat.num_intCast]
  · simp [cleared, notMem_support_iff.mp h]

private lemma content_ne {f : Form n} (hf : f ≠ 0) : content n f ≠ 0 := by
  intro h
  apply hf
  ext m
  change f.coeff m = 0
  by_cases hm : m ∈ f.support
  · have hc := Finset.gcd_eq_zero_iff.mp h m hm
    have he := cleared_spec f m
    rw [hc, Int.cast_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast denLCM_ne f)
  · exact notMem_support_iff.mp hm

private lemma content_mul (V : 𝕍 d n) (i : Mon d n) :
    content n V.rep.1 * vector d n V i = cleared n V.rep.1 i.1 := by
  apply Int.mul_ediv_cancel'
  by_cases h : i.1 ∈ V.rep.1.support
  · exact Finset.gcd_dvd h
  · simp [cleared, notMem_support_iff.mp h]

private lemma degree_support {f : Form n} (hf : f.IsHomogeneous d) {m : Fin (n + 1) →₀ ℕ}
    (hm : m ∈ f.support) : m.degree = d := by
  by_contra he
  exact mem_support_iff.mp hm (hf.coeff_eq_zero he)

private lemma vector_spec (V : 𝕍 d n) : Primitive d n (vector d n V) ∧
    ∃ q : ℚ, q ≠ 0 ∧ form d n (vector d n V) = q • V.rep.1 := by
  have hg := content_ne (rep_ne V)
  constructor
  · intro k hk
    have hdiv : content n V.rep.1 * k ∣ content n V.rep.1 := by
      refine Finset.dvd_gcd fun m hm => ?_
      let i : Mon d n := ⟨m, degree_support V.rep.2 hm⟩
      exact (content_mul V i) ▸ mul_dvd_mul_left _ (hk i)
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg).mp (by simpa using hdiv))
  · refine ⟨(denLCM n V.rep.1 : ℚ) / content n V.rep.1,
      div_ne_zero (by exact_mod_cast denLCM_ne V.rep.1) (by exact_mod_cast hg), ?_⟩
    ext m
    rw [coeff_smul, smul_eq_mul]
    by_cases hm : m.degree = d
    · let i : Mon d n := ⟨m, hm⟩
      rw [show m = i.1 from rfl, coeff_form, div_mul_eq_mul_div,
        eq_div_iff (by exact_mod_cast hg), mul_comm, ← Int.cast_mul, content_mul, cleared_spec]
    · rw [(form_homogeneous _).coeff_eq_zero hm,
        (show IsHomogeneous V.rep.1 d from V.rep.2).coeff_eq_zero hm, mul_zero]

private lemma proportional_unique {a b : Vec d n} (ha : Primitive d n a) (hb : Primitive d n b)
    {q : ℚ} (he : form d n a = q • form d n b) : a = b ∨ a = -b := by
  have hs (i : Mon d n) : (a i : ℚ) = q * (b i : ℚ) := by
    rw [← coeff_form a i, he, coeff_smul, coeff_form, smul_eq_mul]
  have hu : IsUnit (q.den : ℤ) := by
    apply hb
    intro i
    by_cases hi : b i = 0
    · simp [hi]
    have heq : Rat.divInt (a i) (b i) = q := by
      rw [Rat.divInt_eq_div, hs, mul_div_cancel_right₀ _ (by exact_mod_cast hi)]
    exact heq ▸ Rat.den_dvd (a i) (b i)
  have hd : q.den = 1 := by
    rw [Int.isUnit_iff] at hu
    omega
  have hq : (q.num : ℚ) = q := by simpa [hd] using q.num_div_den
  have hm (i : Mon d n) : a i = q.num * b i := by
    have hi := hs i
    rw [← hq, ← Int.cast_mul] at hi
    exact_mod_cast hi
  have hun := ha q.num fun i => ⟨b i, hm i⟩
  rcases Int.isUnit_iff.mp hun with h | h
  · left; funext i; simp [hm i, h]
  · right; funext i; simp [hm i, h]

private lemma vector_height (V : 𝕍 d n) : lengthVec d n (vector d n V) = height V.rep.1 := by
  classical
  let S : Finset (Fin (n + 1) →₀ ℕ) := Finset.univ.image (fun i : Mon d n => i.1)
  let F := fun m : Fin (n + 1) →₀ ℕ =>
    ((↑(cleared n V.rep.1 m / content n V.rep.1) : ℝ) ^ 2)
  have hsub : V.rep.1.support ⊆ S := fun m hm =>
    Finset.mem_image.mpr ⟨⟨m, degree_support V.rep.2 hm⟩, Finset.mem_univ _, rfl⟩
  have hsum : ∑ m ∈ V.rep.1.support, F m = ∑ m ∈ S, F m := by
    apply Finset.sum_subset hsub
    intro m _ hm
    simp [F, cleared, notMem_support_iff.mp hm]
  rw [show height V.rep.1 = √(∑ m ∈ V.rep.1.support, F m) from rfl, hsum]
  unfold S
  rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
  rfl

private lemma vector_unique {V W : 𝕍 d n} {q : ℚ}
    (h : form d n (vector d n V) = q • form d n (vector d n W)) : V = W := by
  obtain ⟨_, r, hr, he⟩ := vector_spec V
  obtain ⟨_, s, _, he'⟩ := vector_spec W
  rw [he, he'] at h
  have hmk : Projectivization.mk ℚ V.rep V.rep_ne_zero =
      Projectivization.mk ℚ W.rep W.rep_ne_zero := by
    refine (Projectivization.mk_eq_mk_iff' ℚ _ _ _ _).mpr ⟨r⁻¹ * (q * s), Subtype.ext ?_⟩
    change (r⁻¹ * (q * s)) • W.rep.1 = V.rep.1
    rw [mul_smul, mul_smul, ← h, inv_smul_smul₀ hr]
  simpa only [Projectivization.mk_rep] using hmk

private lemma vector_injective : Function.Injective (vector d n) := by
  intro V W h
  exact vector_unique (q := 1) (by rw [h, one_smul])

/-- There are finitely many integer coefficient vectors of length at most `A`. -/
lemma bounded_finite (A : ℝ) : {a : Vec d n | lengthVec d n a ≤ A}.Finite := by
  refine (Set.Finite.pi' (ι := Mon d n) (κ := fun _ => ℤ) (t := fun _ => Set.Icc (-⌈A⌉) ⌈A⌉)
    (fun _ => Set.finite_Icc _ _)).subset ?_
  intro a ha i
  have le : (a i : ℝ) ^ 2 ≤ ∑ j, (a j : ℝ) ^ 2 :=
    Finset.single_le_sum (f := fun j => (a j : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have habs : |(a i : ℝ)| ≤ (⌈A⌉ : ℝ) := calc
    _ = √((a i : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ lengthVec d n a := Real.sqrt_le_sqrt le
    _ ≤ A := ha
    _ ≤ _ := Int.le_ceil A
  exact_mod_cast abs_le.mp habs

private lemma northcott (A : ℝ) : (heightLE d n A).Finite := by
  refine Set.Finite.of_injOn (f := vector d n) ?_ vector_injective.injOn (bounded_finite A)
  exact fun V h => (vector_height V).le.trans h

private lemma form_ne {a : Vec d n} (h : Primitive d n a) : form d n a ≠ 0 := by
  intro he
  have hu := h 0 fun i => by
    have hi := coeff_form a i
    rw [he] at hi
    simp at hi
    rw [zero_dvd_iff]
    exact_mod_cast hi.symm
  exact not_isUnit_zero hu

private lemma form_neg (a : Vec d n) : form d n (-a) = -form d n a := by
  simp [form, Finset.sum_neg_distrib]

private lemma primitive_rep {a : Vec d n} (ha : Primitive d n a) :
    ∃ V : 𝕍 d n, a = vector d n V ∨ a = -vector d n V := by
  let f : homogeneousSubmodule (Fin (n + 1)) ℚ d := ⟨form d n a, form_homogeneous a⟩
  have hf : f ≠ 0 := fun he => form_ne ha (congrArg Subtype.val he)
  let V := Projectivization.mk ℚ f hf
  obtain ⟨hp, q, hq, he⟩ := vector_spec V
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℚ f V.rep hf V.rep_ne_zero).mp
    (Projectivization.mk_rep V).symm
  refine ⟨V, proportional_unique ha hp (q := u * q⁻¹) ?_⟩
  rw [he, mul_smul, inv_smul_smul₀ hq]
  exact congrArg Subtype.val hu.symm

variable (d n)

/-- Primitive coefficient vectors of length at most `A` whose forms satisfy `P`. -/
noncomputable def lattice (P : Form n → Prop) (A : ℝ) :=
  {a : Vec d n | Primitive d n a ∧ lengthVec d n a ≤ A ∧ P (form d n a)}

/-- Invariance of a polynomial predicate under nonzero rational scaling. -/
def Invariant (P : Form n → Prop) := ∀ (f : Form n) (q : ℚ), q ≠ 0 → (P (q • f) ↔ P f)

private lemma lattice_neg (P : Form n → Prop) (hP : Invariant n P) (A : ℝ) {a : Vec d n}
    (ha : a ∈ lattice d n P A) : -a ∈ lattice d n P A := by
  refine ⟨fun k hk => ha.1 k (fun i => by simpa using hk i), ?_, ?_⟩
  · simpa [lengthVec] using ha.2.1
  · rw [form_neg, ← neg_one_smul ℚ, hP _ _ (by norm_num)]
    exact ha.2.2

private lemma lattice_count (P : Form n → Prop) (hP : Invariant n P) (A : ℝ) :
    (lattice d n P A).ncard = 2 * {V ∈ heightLE d n A | P V.rep.1}.ncard := by
  let S := {V ∈ heightLE d n A | P V.rep.1}
  let T := vector d n '' S
  have hS : S.Finite := (northcott A).subset fun _ h => h.1
  have hT : T.Finite := hS.image _
  have hv (V : 𝕍 d n) : vector d n V ∈ lattice d n P A ↔ V ∈ S := by
    obtain ⟨hp, r, hr, he⟩ := vector_spec V
    change (Primitive d n (vector d n V) ∧ lengthVec d n (vector d n V) ≤ A ∧
      P (form d n (vector d n V))) ↔ height V.rep.1 ≤ A ∧ P V.rep.1
    rw [vector_height, he, hP _ r hr, and_iff_right hp]
  have heq : lattice d n P A = T ∪ (-·) '' T := by
    ext a
    constructor
    · intro ha
      obtain ⟨V, e | e⟩ := primitive_rep ha.1
      · subst a
        exact Or.inl ⟨V, (hv V).mp ha, rfl⟩
      · subst a
        have hn := lattice_neg d n P hP A ha
        rw [neg_neg] at hn
        exact Or.inr ⟨_, ⟨V, (hv V).mp hn, rfl⟩, rfl⟩
    · rintro (⟨V, h, rfl⟩ | ⟨_, ⟨V, h, rfl⟩, rfl⟩)
      · exact (hv V).mpr h
      · exact lattice_neg d n P hP A ((hv V).mpr h)
  have hdis : Disjoint T ((-·) '' T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨V, _, rfl⟩ ⟨_, ⟨W, _, rfl⟩, he⟩
    change -vector d n W = vector d n V at he
    have hvw : V = W := vector_unique (q := -1) (by rw [← he, form_neg, neg_one_smul])
    subst W
    have hz : vector d n V = 0 := by
      funext i
      have hi := congrFun he i
      simp only [Pi.neg_apply] at hi
      change vector d n V i = 0
      omega
    exact form_ne (vector_spec V).1 (by rw [hz]; simp [form])
  rw [heq, Set.ncard_union_eq hdis hT (hT.image _), Set.ncard_image_of_injective T neg_injective,
    show T.ncard = S.ncard from Set.ncard_image_of_injective S vector_injective, two_mul]

/-- Solubility over a commutative `ℚ`-algebra is invariant under nonzero rational scaling. -/
lemma solution_invariant (K : Type) [CommRing K] [Algebra ℚ K] :
    Invariant n (fun f => HasSolutionsIn f K) := by
  intro f q hq
  simp only [HasSolutionsIn, map_smul, smul_eq_zero, hq, false_or]

/-- The proportion of primitive vectors of length at most `A` whose forms satisfy `P`. -/
noncomputable def latticeRatio (P : Form n → Prop) (A : ℝ) : ℝ :=
  ((lattice d n P A).ncard : ℝ) / (lattice d n (fun _ => True) A).ncard

private lemma latticeRatio_eq (P : Form n → Prop) (hP : Invariant n P) (A : ℝ) :
    latticeRatio d n P A = ({V ∈ heightLE d n A | P V.rep.1}.ncard : ℝ) /
      (heightLE d n A).ncard := by
  rw [latticeRatio, lattice_count d n P hP, lattice_count d n _ (fun _ _ _ => Iff.rfl)]
  simp only [and_true, Set.ofPred_mem_eq, Nat.cast_mul, Nat.cast_ofNat]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

/-- The local proportion equals the primitive lattice proportion for adelic solubility. -/
lemma localRatio_eq : localRatio d n = latticeRatio d n (fun f => HasSolutionsIn f 𝔸) := by
  funext A
  rw [latticeRatio_eq d n _ (solution_invariant n 𝔸), localRatio, Set.inter_comm]
  rfl

/-- The exceptional proportion equals the primitive lattice proportion for forms with an adelic
point but no rational point. -/
lemma exceptionalRatio_eq : exceptionalRatio d n =
    latticeRatio d n (fun f => HasSolutionsIn f 𝔸 ∧ ¬ HasSolutionsIn f ℚ) := by
  have hi : Invariant n (fun f => HasSolutionsIn f 𝔸 ∧ ¬ HasSolutionsIn f ℚ) :=
    fun f q hq => and_congr (solution_invariant n 𝔸 f q hq)
      (not_congr (solution_invariant n ℚ f q hq))
  funext A
  rw [latticeRatio_eq d n _ hi, exceptionalRatio]
  have he : { V ∈ 𝕍Loc d n ∩ heightLE d n A | ¬ HasSolutionsIn V.rep.1 ℚ } =
      { V ∈ heightLE d n A | HasSolutionsIn V.rep.1 𝔸 ∧ ¬ HasSolutionsIn V.rep.1 ℚ } := by
    ext V
    exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩
  rw [he]

/-! ### The local predicate as a conjunction over places -/

private abbrev Arch := InfinitePlace ℚ
private abbrev Place := HeightOneSpectrum ℤ

private noncomputable def archEval (v : Arch) : 𝔸 →+* v.Completion where
  toFun x := x.1 v
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private noncomputable def finEval (v : Place) : 𝔸 →+* v.adicCompletion ℚ where
  toFun x := x.2 v
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private lemma adele_ext {a b : 𝔸} (h₁ : ∀ v, archEval v a = archEval v b)
    (h₂ : ∀ v, finEval v a = finEval v b) : a = b := by
  exact Prod.ext (funext h₁) (DFunLike.ext _ _ fun v => h₂ v)

private noncomputable def pack (x : (v : Arch) → v.Completion)
    (y : (v : Place) → v.adicCompletion ℚ) (hy : ∀ v, y v ∈ v.adicCompletionIntegers ℚ) : 𝔸 :=
  (x, ⟨y, Filter.Eventually.of_forall hy⟩)

variable {d n}

/-- Over a field extending `ℚ`, scaling the argument of a homogeneous rational form of degree `d` by
`c` scales its value by `c^d`. -/
lemma eval_scalar {K : Type} [Field K] [Algebra ℚ K] {f : Form n} (hf : f.IsHomogeneous d)
    (x : Fin (n + 1) → K) (c : K) : aeval (c • x) f = c ^ d * aeval x f := by
  simpa only [aeval_def, eval_map] using (hf.map (algebraMap ℚ K)).eval_smul c x

private lemma normal_finite (v : Place) {f : Form n} (hf : f.IsHomogeneous d)
    (h : HasSolutionsIn f (v.adicCompletion ℚ)) :
    ∃ (x : Fin (n + 1) → v.adicCompletion ℚ) (j : Fin (n + 1)),
      aeval x f = 0 ∧ x j = 1 ∧ ∀ i, x i ∈ v.adicCompletionIntegers ℚ := by
  obtain ⟨x, hx, he⟩ := solution_field.mp h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun k => Valued.v (x k))
    Finset.univ_nonempty
  have hp : 0 < Valued.v (x j) := by
    apply lt_of_lt_of_le _ (hj i (Finset.mem_univ i))
    have hxi : x i ≠ 0 := hi
    exact pos_iff_ne_zero.mpr ((isUnit_iff_ne_zero.mpr hxi).map Valued.v).ne_zero
  have hne : x j ≠ 0 := by
    intro hz
    simp [hz] at hp
  refine ⟨(x j)⁻¹ • x, j, ?_, ?_, ?_⟩
  · rw [eval_scalar hf, he, mul_zero]
  · exact inv_mul_cancel₀ hne
  · intro k
    rw [v.mem_adicCompletionIntegers ℤ ℚ, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul,
      Valuation.map_div, div_le_one₀ hp]
    exact hj k (Finset.mem_univ k)

private lemma normal_infinite (v : Arch) {f : Form n} (hf : f.IsHomogeneous d)
    (h : HasSolutionsIn f v.Completion) :
    ∃ (x : Fin (n + 1) → v.Completion) (j : Fin (n + 1)), aeval x f = 0 ∧ x j = 1 := by
  obtain ⟨x, hx, he⟩ := solution_field.mp h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  exact ⟨(x i)⁻¹ • x, i, by rw [eval_scalar hf, he, mul_zero], inv_mul_cancel₀ hi⟩

private lemma map_aeval_rat {K : Type} [Field K] [Algebra ℚ K] (φ : 𝔸 →+* K) (f : Form n)
    (x : Fin (n + 1) → 𝔸) : φ (aeval x f) = aeval (φ ∘ x) f := by
  have he : φ.toRatAlgHom.comp (aeval x : Form n →ₐ[ℚ] 𝔸) = aeval (φ ∘ x) := by
    ext i
    simp
  exact DFunLike.congr_fun he f

private lemma glue {f : Form n} (hf : f.IsHomogeneous d)
    (ha : ∀ v : Arch, HasSolutionsIn f v.Completion)
    (hb : ∀ v : Place, HasSolutionsIn f (v.adicCompletion ℚ)) : HasSolutionsIn f 𝔸 := by
  choose x j hx hj using fun v : Arch => normal_infinite v hf (ha v)
  choose y k hy hk hyint using fun v : Place => normal_finite v hf (hb v)
  let z := fun i => pack (fun v => x v i) (fun v => y v i) (fun v => hyint v i)
  let w := fun i : Fin (n + 1) => pack (fun v => if i = j v then 1 else 0)
    (fun v => if i = k v then 1 else 0) (fun v => by split <;> simp)
  refine ⟨z, ?_, ?_⟩
  · have hone : ∑ i, w i * z i = 1 := by
      apply adele_ext
      · intro v
        rw [map_sum, map_one]
        simp only [map_mul]
        change ∑ i, (if i = j v then 1 else 0) * x v i = 1
        simp [ite_mul, hj]
      · intro v
        rw [map_sum, map_one]
        simp only [map_mul]
        change ∑ i, (if i = k v then 1 else 0) * y v i = 1
        simp [ite_mul, hk]
    rw [Ideal.eq_top_iff_one, ← hone]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
      (Ideal.subset_span (Set.mem_range_self i))
  · apply adele_ext
    · intro v
      rw [map_aeval_rat, map_zero]
      exact hx v
    · intro v
      rw [map_aeval_rat, map_zero]
      exact hy v

/-- Solubility over `ℝ` and over `ℚ_[p]` for every prime `p`. -/
def AllLocal (n : ℕ) (f : Form n) := HasSolutionsIn f ℝ ∧
  ∀ (p : ℕ) [Fact p.Prime], HasSolutionsIn f ℚ_[p]

/-- For a homogeneous rational form, adelic solubility is equivalent to solubility at every
place. -/
lemma local_iff {f : Form n} (hf : f.IsHomogeneous d) : HasSolutionsIn f 𝔸 ↔ AllLocal n f := by
  constructor
  · intro h
    exact ⟨solution_map real_projection.some h,
      fun p _ => solution_map (padic_projection p).some h⟩
  · intro h
    apply glue hf
    · intro v
      exact solution_map (InfinitePlace.Completion.ringEquivRealOfIsReal
        (IsTotallyReal.isReal v)).symm.toRingHom h.1
    · intro v
      let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v
      let _ : Fact (Rat.HeightOneSpectrum.primesEquiv v).val.Prime :=
        ⟨(Rat.HeightOneSpectrum.primesEquiv v).property⟩
      exact solution_map e.symm.toAlgEquiv.toRingEquiv.toRingHom (h.2 _)

variable (d n)

/-- If the local proportion converges and the exceptional proportion tends to zero, the rational
proportion tends to `ρLoc d n`. -/
lemma density_of_estimates (hL : ∃ l, Tendsto (localRatio d n) atTop (nhds l))
    (hE : Tendsto (exceptionalRatio d n) atTop (nhds 0)) :
    Tendsto (ρ d n) atTop (nhds (ρLoc d n)) := by
  obtain ⟨l, h⟩ := hL
  have hl : ρLoc d n = l := h.limUnder_eq
  rw [hl, show ρ d n = fun A => localRatio d n A - exceptionalRatio d n A from
    funext (density_decomposition d n)]
  simpa using h.sub hE

/-- Tests at infinity and at all primes up to `B`. -/
def SmallLocal (B : ℕ) (f : Form n) : Prop := HasSolutionsIn f ℝ ∧
  ∀ (p : ℕ) [Fact p.Prime], p ≤ B → HasSolutionsIn f ℚ_[p]

/-- Forms that pass the small tests and fail at some larger prime. -/
def Tail (B : ℕ) (f : Form n) : Prop := SmallLocal n B f ∧
  ∃ p : ℕ, ∃ hp : Fact p.Prime, B < p ∧ ¬ HasSolutionsIn f (@Padic p hp)

/-- The bounded primitive lattice set is finite for any predicate and radius. -/
lemma lattice_finite (P : Form n → Prop) (A : ℝ) : (lattice d n P A).Finite :=
  (bounded_finite A).subset fun _ h => h.2.1

private lemma tests_split (B : ℕ) (A : ℝ) : latticeRatio d n (SmallLocal n B) A =
    latticeRatio d n (AllLocal n) A + latticeRatio d n (Tail n B) A := by
  have h₁ : lattice d n (SmallLocal n B) A =
      lattice d n (AllLocal n) A ∪ lattice d n (Tail n B) A := by
    ext a
    constructor
    · rintro ⟨hp, hA, h⟩
      by_cases ht : ∃ p : ℕ, ∃ hq : Fact p.Prime,
          B < p ∧ ¬ HasSolutionsIn (form d n a) (@Padic p hq)
      · exact Or.inr ⟨hp, hA, h, ht⟩
      · refine Or.inl ⟨hp, hA, h.1, ?_⟩
        intro p hq
        rcases le_or_gt p B with hle | hgt
        · exact h.2 p hle
        · exact by_contra fun hn => ht ⟨p, hq, hgt, hn⟩
    · rintro (⟨hp, hA, h⟩ | ⟨hp, hA, h, _⟩)
      · exact ⟨hp, hA, h.1, fun p _ _ => h.2 p⟩
      · exact ⟨hp, hA, h⟩
  have h₂ : Disjoint (lattice d n (AllLocal n) A) (lattice d n (Tail n B) A) := by
    rw [Set.disjoint_left]
    rintro a ⟨_, _, h⟩ ⟨_, _, _, p, hp, _, hbad⟩
    exact hbad (@h.2 p hp)
  unfold latticeRatio
  rw [h₁, Set.ncard_union_eq h₂ (lattice_finite d n _ A) (lattice_finite d n _ A),
    Nat.cast_add, add_div]

/-- The all-place lattice proportion converges if each finite-cutoff proportion converges and, for
every `ε > 0`, some cutoff makes the tail proportion eventually at most `ε`. -/
lemma local_limit_of_sieve
    (hfin : ∀ B : ℕ, ∃ l, Tendsto (latticeRatio d n (SmallLocal n B)) atTop (nhds l))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ᶠ A : ℝ in atTop,
      latticeRatio d n (Tail n B) A ≤ ε) :
    ∃ l, Tendsto (latticeRatio d n (AllLocal n)) atTop (nhds l) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨B, hB⟩ := htail (ε / 4) (by positivity)
  obtain ⟨l, hl⟩ := hfin B
  refine ⟨{x | dist x l < ε / 2}, ?_, ?_⟩
  · change ∀ᶠ A : ℝ in atTop, dist (latticeRatio d n (AllLocal n) A) l < ε / 2
    filter_upwards [hB, Metric.tendsto_nhds.mp hl (ε / 4) (by positivity)] with A ht h
    have hp : 0 ≤ latticeRatio d n (Tail n B) A := by unfold latticeRatio; positivity
    rw [tests_split, Real.dist_eq, abs_lt] at h
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro x hx y hy
    change dist x l < ε / 2 at hx
    change dist y l < ε / 2 at hy
    linarith [dist_triangle_right x y l]

/-! ### A lower bound for the number of primitive coefficient vectors in a ball -/

private noncomputable def box (m : ℕ) : Finset (Vec d n) :=
  Fintype.piFinset fun _ => Finset.Icc 1 (m : ℤ)

private lemma box_card (m : ℕ) : (box d n m).card = m ^ Fintype.card (Mon d n) := by
  simp [box, Fintype.card_piFinset, Int.card_Icc]

/-- For `2 ≤ d ≤ n`, there are at least two degree-`d` monomials in `n + 1` variables. -/
lemma mon_card (hd : 2 ≤ d) (h₁ : d ≤ n) : 2 ≤ Fintype.card (Mon d n) := by
  let i : Fin (n + 1) := ⟨0, by omega⟩
  let j : Fin (n + 1) := ⟨1, by omega⟩
  have hji : j ≠ i := by simp [j, i]
  refine Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨⟨Finsupp.single i d, by simp⟩,
    ⟨Finsupp.single j d, by simp⟩, ?_⟩⟩
  intro he
  have h := congrArg (fun m : Mon d n => m.1 i) he
  simp [hji] at h
  omega

private lemma box_length (m : ℕ) {a : Vec d n} (ha : a ∈ box d n m) :
    lengthVec d n a ≤ Fintype.card (Mon d n) * (m : ℝ) := by
  let N := Fintype.card (Mon d n)
  rw [lengthVec, Real.sqrt_le_left (by positivity), mul_pow]
  calc
    _ ≤ ∑ _i : Mon d n, (m : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha i)
      exact pow_le_pow_left₀ (by exact_mod_cast (show 0 ≤ a i by omega)) (by exact_mod_cast h₂) _
    _ = (N : ℝ) * m ^ 2 := by simp [N]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) N

private noncomputable def dilated (m k : ℕ) : Finset (Vec d n) := by
  classical
  exact (box d n (m / k)).image (fun b i => (k : ℤ) * b i)

private lemma common_factor (hd : 2 ≤ d) (h₁ : d ≤ n) (m : ℕ) {a : Vec d n}
    (ha : a ∈ box d n m) (hp : ¬ Primitive d n a) :
    ∃ k ∈ Finset.Icc 2 m, a ∈ dilated d n m k := by
  unfold Primitive at hp
  push Not at hp
  obtain ⟨g, hg, hu⟩ := hp
  let k := g.natAbs
  have hk (i : Mon d n) : (k : ℤ) ∣ a i := Int.natAbs_dvd.mpr (hg i)
  have hb (i : Mon d n) : 1 ≤ a i ∧ a i ≤ (m : ℤ) :=
    Finset.mem_Icc.mp (Fintype.mem_piFinset.mp ha i)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) (mon_card d n hd h₁))
  have hi := hb i
  have hk0 : k ≠ 0 := by
    intro he
    have h := hk i
    rw [he, Nat.cast_zero, zero_dvd_iff] at h
    omega
  have hk2 : 2 ≤ k := by
    rw [Int.isUnit_iff] at hu
    unfold k at *
    omega
  have hkm : (k : ℤ) ≤ a i := Int.le_of_dvd (by omega) (hk i)
  refine ⟨k, Finset.mem_Icc.mpr ⟨hk2, by omega⟩, ?_⟩
  apply Finset.mem_image.mpr
  refine ⟨fun j => a j / (k : ℤ), Fintype.mem_piFinset.mpr ?_, funext (fun j =>
    Int.mul_ediv_cancel' (hk j))⟩
  intro j
  obtain ⟨hj, hjm⟩ := hb j
  rw [Finset.mem_Icc, Int.natCast_ediv]
  exact ⟨Int.ediv_pos_of_pos_of_dvd (by omega) (by omega) (hk j),
    Int.ediv_le_ediv (by omega) hjm⟩

private lemma reciprocal_bound (m : ℕ) : (∑ k ∈ Finset.Icc 2 m, 1 / (k : ℝ) ^ 2) ≤ 3 / 4 := by
  by_cases h : m < 2
  · simp [Finset.Icc_eq_empty_of_lt h]; norm_num
  have aux : (∑ k ∈ Finset.Icc 2 m, 1 / (k : ℝ) ^ 2) ≤ 3 / 4 - 1 / (m : ℝ) := by
    induction m, Nat.le_of_not_lt h using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one]
      have hm' : (0 : ℝ) < m := by positivity
      have hx : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        field_simp
        nlinarith
      linarith [ih (by omega)]
  exact aux.trans (sub_le_self _ (by positivity))

private lemma dilated_bound (hd : 2 ≤ d) (h₁ : d ≤ n) (m : ℕ) :
    (∑ k ∈ Finset.Icc 2 m, ((dilated d n m k).card : ℝ)) ≤
      (3 / 4) * m ^ Fintype.card (Mon d n) := by
  let N := Fintype.card (Mon d n)
  calc
    _ ≤ ∑ k ∈ Finset.Icc 2 m, (1 / (k : ℝ) ^ 2) * m ^ N := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      have hk0 : (0 : ℝ) < k := by linarith
      have hb : (dilated d n m k).card ≤ (m / k) ^ N := by
        rw [← show (box d n (m / k)).card = (m / k) ^ N from box_card d n _]
        exact Finset.card_image_le
      have hm : (↑(m / k : ℕ) : ℝ) ≤ (m : ℝ) / k := by
        rw [le_div_iff₀ hk0]
        exact_mod_cast Nat.div_mul_le_self m k
      calc
        _ ≤ (↑(m / k : ℕ) : ℝ) ^ N := by exact_mod_cast hb
        _ ≤ ((m : ℝ) / k) ^ N := pow_le_pow_left₀ (by positivity) hm _
        _ ≤ _ := by
          rw [div_pow, one_div, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hk1 (mon_card d n hd h₁))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (reciprocal_bound m) (by positivity)

private lemma primitive_lower (hd : 2 ≤ d) (h₁ : d ≤ n) (m : ℕ) (A : ℝ)
    (hA : Fintype.card (Mon d n) * (m : ℝ) ≤ A) :
    (m : ℝ) ^ Fintype.card (Mon d n) ≤ 4 * (lattice d n (fun _ => True) A).ncard := by
  classical
  let U := (Finset.Icc 2 m).biUnion (dilated d n m)
  have hU : U.card ≤ ∑ k ∈ Finset.Icc 2 m, (dilated d n m k).card := Finset.card_biUnion_le
  have hf : (lattice d n (fun _ => True) A).Finite :=
    (bounded_finite A).subset fun _ h => h.2.1
  have hsub : box d n m ⊆ hf.toFinset ∪ U := by
    intro a ha
    by_cases hp : Primitive d n a
    · exact Finset.mem_union_left _
        (hf.mem_toFinset.mpr ⟨hp, (box_length d n m ha).trans hA, trivial⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr (common_factor d n hd h₁ m ha hp))
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [box_card, ← Set.ncard_eq_toFinset_card _ hf] at hc
  have ht := (Nat.cast_le (α := ℝ)).mpr (hc.trans (Nat.add_le_add_left hU _))
  push_cast at ht
  linarith [dilated_bound d n hd h₁ m]

/-- For `2 ≤ d ≤ n`, some `c > 0` satisfies `A^#Mon ≤ c` times the primitive count for all
sufficiently large `A`. -/
lemma lattice_lower (hd : 2 ≤ d) (h₁ : d ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ A : ℝ in atTop, A ^ Fintype.card (Mon d n) ≤
      c * (lattice d n (fun _ => True) A).ncard := by
  let N := Fintype.card (Mon d n)
  have hp : (0 : ℝ) < N := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (mon_card d n hd h₁)
  refine ⟨(2 * (N : ℝ)) ^ N * 4, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (N : ℝ))] with A hA
  let m := ⌊A / N⌋₊
  have h0 : 0 ≤ A := by linarith
  have hm : (N : ℝ) * m ≤ A := by
    rw [mul_comm, ← le_div_iff₀ hp]
    exact Nat.floor_le (by positivity)
  have hm' : A ≤ (2 * (N : ℝ)) * m := by
    have ht : A / N < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hp] at ht
    linarith
  calc
    _ ≤ (2 * (N : ℝ) * m) ^ N := pow_le_pow_left₀ h0 hm' _
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (primitive_lower d n hd h₁ m A hm) (by positivity)

/-- Predicates equivalent on homogeneous forms of degree `d` have equal lattice proportions. -/
lemma latticeRatio_congr {P Q : Form n → Prop}
    (h : ∀ f : Form n, f.IsHomogeneous d → (P f ↔ Q f)) :
    latticeRatio d n P = latticeRatio d n Q := by
  funext A
  have hl : lattice d n P A = lattice d n Q A := by
    ext a
    exact and_congr_right fun _ => and_congr_right fun _ => h _ (form_homogeneous a)
  rw [latticeRatio, latticeRatio, hl]

/-- Convergence of the all-place lattice proportion implies convergence of the local proportion. -/
lemma local_convergence_of_lattice
    (h : ∃ l, Tendsto (latticeRatio d n (AllLocal n)) atTop (nhds l)) :
    ∃ l, Tendsto (localRatio d n) atTop (nhds l) := by
  rw [localRatio_eq, latticeRatio_congr d n (P := fun f => HasSolutionsIn f 𝔸)
    (Q := AllLocal n) (fun _ hf => local_iff hf)]
  exact h

/-- For `2 ≤ d ≤ n`, if the primitive count for `P` divided by `A^#Mon` tends to zero, its lattice
proportion tends to zero. -/
lemma density_zero_of_sparse (hd : 2 ≤ d) (h₁ : d ≤ n) (P : Form n → Prop)
    (h : Tendsto (fun A : ℝ => ((lattice d n P A).ncard : ℝ) / A ^ Fintype.card (Mon d n))
      atTop (nhds 0)) : Tendsto (latticeRatio d n P) atTop (nhds 0) := by
  obtain ⟨c, hc, hvol⟩ := lattice_lower d n hd h₁
  have hlim := h.const_mul c
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => by unfold latticeRatio; positivity) ?_
  filter_upwards [hvol, eventually_gt_atTop (0 : ℝ)] with A hv hA
  have hden : 0 < ((lattice d n (fun _ => True) A).ncard : ℝ) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (pow_pos hA _) hv) hc.le
  rw [latticeRatio, ← mul_div_assoc, div_le_div_iff₀ hden (pow_pos hA _), mul_comm c,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
