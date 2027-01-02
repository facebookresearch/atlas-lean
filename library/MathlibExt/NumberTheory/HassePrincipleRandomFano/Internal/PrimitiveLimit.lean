/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.HassePrincipleRandomFano.Internal.ConicSieve
import Mathlib.Algebra.Divisibility.Prod
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Random Fano hypersurfaces: densities of primitive coefficient vectors

For `2 ≤ d ≤ n`, primitive counts divided by `A^Dim` have limits for predicates represented by
measurable radial regions with null frontier. The proportion of primitive coefficient vectors
satisfying the real solubility condition also has a limit.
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

namespace PrimitiveLimit

open MeasureTheory Bornology

/-- The number of degree-`d` monomials in `n + 1` variables. -/
noncomputable abbrev Dim := Fintype.card (Mon d n)

private def allowed (s : Finset Nat.Primes) (a : Vec d n) :=
  ∀ p ∈ s, ¬∀ i, (p.val : ℤ) ∣ a i

/-- Integer coefficient vectors of length at most `A` satisfying `P`. -/
def region (P : Vec d n → Prop) (A : ℝ) := {a : Vec d n | lengthVec d n a ≤ A ∧ P a}

/-- The count in `region d n P A` divided by `A^Dim`. -/
noncomputable def ratio (P : Vec d n → Prop) (A : ℝ) :=
  ((region d n P A).ncard : ℝ) / A ^ Dim d n

/-- The normalised lattice count for `P` has a real limit as `A` tends to infinity. -/
def limitExists (P : Vec d n → Prop) :=
  ∃ l : ℝ, Tendsto (ratio d n P) atTop (nhds l)

/-- Invariance of `P` under multiplication by positive integers. -/
def stable (P : Vec d n → Prop) :=
  ∀ (k : ℕ), 0 < k → ∀ a, P (fun i => (k : ℤ) * a i) ↔ P a

/-- A bounded region of integer coefficient vectors is finite. -/
lemma finite_region (P : Vec d n → Prop) (A : ℝ) : (region d n P A).Finite :=
  (bounded_finite A).subset fun _ h => h.1

/-- Coordinatewise multiplication of a coefficient vector by a natural number. -/
def mult (k : ℕ) (a : Vec d n) : Vec d n := fun i => (k : ℤ) * a i

/-- Multiplication by a positive natural number is injective on integer coefficient vectors. -/
lemma mult_inj {k : ℕ} (hk : 0 < k) : Function.Injective (mult d n k) :=
  smul_right_injective (Vec d n) (show (k : ℤ) ≠ 0 by omega)

/-- Multiplication by a natural number `k` scales the Euclidean length by `k`. -/
lemma length_mult (k : ℕ) (a : Vec d n) :
    lengthVec d n (mult d n k a) = k * lengthVec d n a := by
  simp only [lengthVec, mult, Int.cast_mul, Int.cast_natCast, mul_pow, ← Finset.mul_sum,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- A natural number divides every coordinate precisely when the vector is a multiple of it. -/
lemma multiple_iff (k : ℕ) (a : Vec d n) : (∀ i, (k : ℤ) ∣ a i) ↔ ∃ b, mult d n k b = a := by
  rw [← pi_dvd_iff (x := fun _ : Mon d n => (k : ℤ)) (y := a), dvd_def]
  exact exists_congr fun _ => eq_comm

private lemma allowed_mult {s : Finset Nat.Primes} {p : Nat.Primes} (hp : p ∉ s) (a : Vec d n) :
    allowed d n s (mult d n p.val a) ↔ allowed d n s a := by
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  apply not_congr
  apply forall_congr'
  intro i
  have hq' := Nat.prime_iff_prime_int.mp q.property
  have hne : ¬(q.val : ℤ) ∣ (p.val : ℤ) := by
    rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq q.property p.property]
    exact fun e => hp ((Subtype.ext e : q = p) ▸ hq)
  exact (hq'.dvd_mul).trans (or_iff_right hne)

private lemma finite_sieve (P : Vec d n → Prop) (hp : stable d n P) (hl : limitExists d n P)
    (s : Finset Nat.Primes) : limitExists d n (fun a => allowed d n s a ∧ P a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [allowed, Finset.notMem_empty, false_implies, forall_const, true_and] using hl
  | @insert p s hps ih =>
    let Q := fun a => allowed d n s a ∧ P a
    let W := fun a => allowed d n (insert p s) a ∧ P a
    have hQ (a) : W a ↔ Q a ∧ ¬∀ i, (p.val : ℤ) ∣ a i := by
      simp only [Q, W, allowed, Finset.forall_mem_insert]
      tauto
    have hp' : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
    have hW (A : ℝ) : region d n W A ⊆ region d n Q A := fun a ha => ⟨ha.1, ((hQ a).mp ha.2).1⟩
    have hdiff (A : ℝ) : region d n Q A \ region d n W A =
        mult d n p.val '' region d n Q (A / p.val) := by
      ext a
      constructor
      · rintro ⟨⟨hA, hqa⟩, hn⟩
        have hd : ∀ i, (p.val : ℤ) ∣ a i := by_contra fun h => hn ⟨hA, (hQ a).mpr ⟨hqa,h⟩⟩
        obtain ⟨b, rfl⟩ := (multiple_iff d n p.val a).mp hd
        rw [length_mult, mul_comm, ← le_div_iff₀ hp'] at hA
        exact ⟨b, ⟨hA, (allowed_mult d n hps b).mp hqa.1, (hp _ p.property.pos b).mp hqa.2⟩, rfl⟩
      · rintro ⟨b, ⟨hA, hbs, hb⟩, rfl⟩
        rw [le_div_iff₀ hp', mul_comm, ← length_mult] at hA
        exact ⟨⟨hA, (allowed_mult d n hps b).mpr hbs, (hp _ p.property.pos b).mpr hb⟩,
          fun h => ((hQ _).mp h.2).2 (fun i => dvd_mul_right _ (b i))⟩
    obtain ⟨l, hlim⟩ := ih
    change Tendsto (ratio d n Q) atTop (nhds l) at hlim
    have hlim' := hlim.comp (tendsto_id.atTop_div_const hp')
    refine ⟨_, (hlim.sub (hlim'.div_const ((p.val : ℝ) ^ Dim d n))).congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
    have he := Set.ncard_sdiff_add_ncard_of_subset (hW A) (finite_region d n Q A)
    rw [hdiff, Set.ncard_image_of_injective _ (mult_inj d n p.property.pos)] at he
    change ratio d n Q A - ratio d n Q (A / p.val) / (p.val : ℝ) ^ Dim d n = ratio d n W A
    unfold ratio
    rw [← he, Nat.cast_add, div_div, div_pow, div_mul_cancel₀ _ (by positivity), add_div,
      add_sub_cancel_left]

/-- For `K ≥ 2`, the sum of `1/k²` over integers `K < k ≤ m` is at most `1/K`. -/
lemma tail_bound (K m : ℕ) (hk : 2 ≤ K) :
    ∑ k ∈ Finset.Icc (K+1) m, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  by_cases hm : K ≤ m
  · rw [show Finset.Icc (K + 1) m = Finset.Ioc K m from Finset.Icc_succ_left_eq_Ioc K m]
    simp only [one_div]
    exact (sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega) hm).trans (sub_le_self _ (by positivity))
  rw [Finset.Icc_eq_empty_of_lt (by omega : m < K + 1), Finset.sum_empty]
  positivity

/-- The absolute value of each coefficient is at most the vector's Euclidean length. -/
lemma coordinate_bound (a : Vec d n) (i : Mon d n) : |(a i : ℝ)| ≤ lengthVec d n a := by
  simpa [lengthVec, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs] using
    PiLp.norm_apply_le (WithLp.toLp 2 fun j => (a j : ℝ)) i

private lemma ball_bound (A : ℝ) (hA : 1 ≤ A) :
    ((region d n (fun _ => True) A).ncard : ℝ) ≤ (5 * A) ^ Dim d n := by
  classical
  have hc : Sieve.Covers (fun _ : Vec d n => True) 1 Finset.univ :=
    fun a _ => Finset.mem_univ _
  have he := Sieve.count_le (by decide : 0 < 1) hc (A := A) (by simpa using hA)
    (F := region d n (fun _ => True) A)
    (fun a ha => ⟨trivial, fun i => (coordinate_bound d n a i).trans ha.1⟩)
  simpa [Sieve.ModVec] using he

private lemma multiples_bound (hd : 2 ≤ d) (h₁ : d ≤ n) (P : Vec d n → Prop)
    (K : ℕ) (hk : 2 ≤ K) :
    ∃ s : Finset Nat.Primes, ∀ A : ℝ, 1 ≤ A →
      |ratio d n (fun a => allowed d n s a ∧ P a) A -
        ratio d n (fun a => Primitive d n a ∧ P a) A| ≤ 5 ^ Dim d n / K := by
  classical
  have hf : {p : Nat.Primes | p.val ≤ K}.Finite :=
    (Set.finite_Iic K).preimage (f := fun p : Nat.Primes => p.val) Subtype.val_injective.injOn
  let s := hf.toFinset
  refine ⟨s, ?_⟩
  intro A hA
  let U := region d n (fun a => allowed d n s a ∧ P a) A
  let V := region d n (fun a => Primitive d n a ∧ P a) A
  have hU : U.Finite := finite_region d n _ _
  have hsub : V ⊆ U := fun a ha => ⟨ha.1, fun p _ hdiv =>
    (Nat.prime_iff_prime_int.mp p.property).not_isUnit (ha.2.1 _ hdiv), ha.2.2⟩
  let I := Finset.Icc (K + 1) ⌊A⌋₊
  let D := fun k : ℕ => (finite_region d n (fun _ => True) (A / k)).toFinset.image (mult d n k)
  have hinc : U \ V ⊆ (↑(I.biUnion D) : Set (Vec d n)) := by
    rintro a ⟨⟨ha, hs, hP⟩, hv⟩
    have hbad : ¬ Primitive d n a := fun hh => hv ⟨ha, hh, hP⟩
    unfold Primitive at hbad
    push Not at hbad
    obtain ⟨z, hz, hzu⟩ := hbad
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (mt Int.isUnit_iff_natAbs_eq.mpr hzu)
    have hdv (i) : (p : ℤ) ∣ a i :=
      dvd_trans (show (p : ℤ) ∣ z by
        rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]; exact hpd) (hz i)
    have hlarge : K < p := lt_of_not_ge fun h => hs ⟨p,hp⟩ (hf.mem_toFinset.mpr h) hdv
    have hi : ∃ i, a i ≠ 0 := by
      by_contra! he
      exact hs ⟨2,Nat.prime_two⟩ (hf.mem_toFinset.mpr hk) (fun i => by rw [he]; exact dvd_zero _)
    obtain ⟨i, hi⟩ := hi
    have hpi : p ≤ (a i).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hi)
      (by simpa using (Int.natAbs_dvd_natAbs.mpr (hdv i)))
    have hpr : (p : ℝ) ≤ A := calc
      _ ≤ ((a i).natAbs : ℝ) := by exact_mod_cast hpi
      _ = |(a i : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      _ ≤ A := (coordinate_bound d n a i).trans ha
    obtain ⟨b, rfl⟩ := (multiple_iff d n p a).mp hdv
    rw [length_mult, mul_comm, ← le_div_iff₀ (by exact_mod_cast hp.pos : (0 : ℝ) < p)] at ha
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hlarge, Nat.le_floor hpr⟩,
      Finset.mem_image.mpr ⟨b, (finite_region d n _ _).mem_toFinset.mpr ⟨ha, trivial⟩, rfl⟩⟩
  have hh := Set.ncard_le_ncard hinc (I.biUnion D).finite_toSet
  rw [Set.ncard_coe_finset] at hh
  have hcard := hh.trans Finset.card_biUnion_le
  have hA' : 0 < A := by linarith
  have hbound : ((U \ V).ncard : ℝ) ≤ (5 * A) ^ Dim d n * (1 / (K : ℝ)) := by
    calc
      _ ≤ ∑ k ∈ I, ((D k).card : ℝ) := by exact_mod_cast hcard
      _ ≤ ∑ k ∈ I, (5 * A) ^ Dim d n * (1 / (k : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro k hk'
        obtain ⟨hlo, hup⟩ := Finset.mem_Icc.mp hk'
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        have hk0 : (0 : ℝ) < k := by linarith
        have hAk : 1 ≤ A / k := by
          rw [le_div_iff₀ hk0, one_mul]
          exact (Nat.cast_le.mpr hup).trans (Nat.floor_le hA'.le)
        rw [show (D k).card = (region d n (fun _ => True) (A / k)).ncard from by
          rw [Set.ncard_eq_toFinset_card _ (finite_region d n _ _)]
          exact Finset.card_image_of_injective _ (mult_inj d n (by omega))]
        apply (ball_bound d n _ hAk).trans
        rw [← mul_div_assoc, div_pow, one_div, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ hk1 (mon_card d n hd h₁))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (tail_bound K _ hk) (by positivity)
  change |(U.ncard : ℝ) / A ^ Dim d n - V.ncard / A ^ Dim d n| ≤ _
  rw [← Set.ncard_sdiff_add_ncard_of_subset hsub hU, Nat.cast_add, add_div, add_sub_cancel_right,
    abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  apply hbound.trans
  rw [mul_pow]
  exact le_of_eq (by ring)

/-- For `2 ≤ d ≤ n`, a predicate stable under positive integer scaling with a limiting normalised
count still has such a limit after restriction to primitive vectors. -/
lemma primitive_limit (hd : 2 ≤ d) (h₁ : d ≤ n) (P : Vec d n → Prop)
    (hp : stable d n P) (hl : limitExists d n P) :
    limitExists d n (fun a => Primitive d n a ∧ P a) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
  intro ε hε
  obtain ⟨K, hk⟩ := exists_nat_gt (max 2 ((5:ℝ) ^ Dim d n / (ε / 4)))
  have hk2 : 2 ≤ K := by exact_mod_cast (le_max_left _ _).trans hk.le
  have hk0 : (0 : ℝ) < K := by positivity
  have hv : (5 : ℝ) ^ Dim d n / K < ε / 4 := by
    rw [div_lt_iff₀ hk0, mul_comm, ← div_lt_iff₀ (by positivity : 0 < ε / 4)]
    exact (le_max_right _ _).trans_lt hk
  obtain ⟨s, hs⟩ := multiples_bound d n hd h₁ P K hk2
  obtain ⟨l, hlim⟩ := finite_sieve d n P hp hl s
  refine ⟨{x | dist x l < ε / 2}, ?_, ?_⟩
  · change ∀ᶠ A in atTop, dist (ratio d n (fun a => Primitive d n a ∧ P a) A) l < ε / 2
    filter_upwards [eventually_ge_atTop (1 : ℝ), Metric.tendsto_nhds.mp hlim (ε/4)
      (by positivity)] with A hA h
    have hnear := (hs A hA).trans_lt hv
    rw [Real.dist_eq, abs_lt] at h ⊢
    rw [abs_lt] at hnear
    constructor <;> linarith
  · intro x hx y hy
    change dist x l < ε / 2 at hx
    change dist y l < ε / 2 at hy
    linarith [dist_triangle_right x y l]

/-- Real coefficient vectors indexed by `Mon d n`. -/
abbrev Space := Mon d n → ℝ

/-- The integer coefficient vector viewed as a real vector. -/
def castVec (a : Vec d n) : Space d n := fun i => a i

/-- The closed Euclidean unit ball of real coefficient vectors. -/
def unit : Set (Space d n) := {a | ∑ i, a i ^ 2 ≤ 1}

/-- Membership in `C` is invariant under multiplication by positive real scalars. -/
def radial (C : Set (Space d n)) := ∀ (a : Space d n) (r : ℝ), 0 < r → (r • a ∈ C ↔ a ∈ C)

private lemma unit_convex : Convex ℝ (unit d n) := by
  intro x hx y hy a b ha hb hab
  change ∑ i, (a * x i + b * y i) ^ 2 ≤ (1 : ℝ)
  calc
    _ ≤ ∑ i, (a * x i ^ 2 + b * y i ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      have hh : a * x i ^ 2 + b * y i ^ 2 - (a * x i + b * y i) ^ 2 =
          a * b * (x i - y i) ^ 2 := by
        rw [show b = 1 - a by linarith]
        ring
      exact sub_nonneg.mp (hh.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
    _ ≤ 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)).trans
        (by simpa using hab.le)

/-- The closed Euclidean unit ball of coefficient vectors is bounded. -/
lemma unit_bounded : Bornology.IsBounded (unit d n) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨1, fun a ha => ?_⟩
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, Real.sqrt_le_left zero_le_one, one_pow]
  exact (Finset.single_le_sum (f := fun j => (a j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans ha

/-- For a measurable radial set `C` with null frontier, the number of lattice points in `C` of
length at most `A`, divided by `A^Dim`, tends to the volume of `C` intersected with the unit
ball. -/
lemma ratio_tendsto (C : Set (Space d n)) (hc : radial d n C)
    (hm : MeasurableSet C) (hf : volume (frontier C) = 0) :
    Tendsto (ratio d n (fun a => castVec d n a ∈ C)) atTop
      (nhds (volume.real (unit d n ∩ C))) := by
  classical
  let S := unit d n ∩ C
  have hb : IsBounded S := (unit_bounded d n).subset Set.inter_subset_left
  have hmeas : MeasurableSet S := by
    have hclosed : IsClosed (unit d n) := isClosed_le (by fun_prop) continuous_const
    exact hclosed.measurableSet.inter hm
  have hfr : volume (frontier S) = 0 := by
    apply measure_mono_null (frontier_inter_subset _ _)
    exact measure_union_null
      (measure_mono_null Set.inter_subset_left ((unit_convex d n).addHaar_frontier volume))
      (measure_mono_null Set.inter_subset_right hf)
  have hmono : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • S ⊆ y • S := by
    rintro x y hx hxy _ ⟨a, ha, rfl⟩
    have hy := hx.trans_le hxy
    have hu : (0 : Space d n) ∈ unit d n := by simp [unit]
    have hz := (unit_convex d n) ha.1 hu (div_pos hx hy).le
      (sub_nonneg.mpr ((div_le_one hy).mpr hxy)) (add_sub_cancel _ (1 : ℝ))
    rw [smul_zero, add_zero] at hz
    exact ⟨_, ⟨hz, (hc a _ (div_pos hx hy)).mpr ha.2⟩, by
      dsimp only
      rw [smul_smul, mul_div_cancel₀ _ hy.ne']⟩
  refine (tendsto_card_div_pow_atTop_volume' S hb hmeas hfr hmono).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Mon d n)))
  let f := fun a : Vec d n => A⁻¹ • castVec d n a
  have hmem (a : Vec d n) : f a ∈ S ↔
      a ∈ region d n (fun v => castVec d n v ∈ C) A := by
    change (∑ i, (A⁻¹ * (a i : ℝ)) ^ 2 ≤ 1 ∧ A⁻¹ • castVec d n a ∈ C) ↔
      (lengthVec d n a ≤ A ∧ castVec d n a ∈ C)
    rw [hc _ _ (inv_pos.mpr hA), lengthVec, Real.sqrt_le_left hA.le]
    simp_rw [mul_pow, ← Finset.mul_sum, inv_pow, inv_mul_eq_div]
    rw [div_le_one₀ (by positivity)]
  have him : S ∩ A⁻¹ • (L : Set (Space d n)) =
      f '' region d n (fun a => castVec d n a ∈ C) A := by
    ext y
    constructor
    · rintro ⟨hy, z, hz, rfl⟩
      have hh := ((Pi.basisFun ℝ (Mon d n)).mem_span_iff_repr_mem ℤ z).mp hz
      have hu (i) : ∃ k : ℤ, (k : ℝ) = z i := hh i
      choose a ha using hu
      have he : f a = A⁻¹ • z := congrArg (fun v : Space d n => A⁻¹ • v) (funext ha)
      exact ⟨a, (hmem a).mp (he.symm ▸ hy), he⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨(hmem a).mpr ha, castVec d n a, ?_, rfl⟩
      exact ((Pi.basisFun ℝ (Mon d n)).mem_span_iff_repr_mem ℤ _).mpr fun i => ⟨a i, rfl⟩
  have hinj : Function.Injective f := by
    intro a b hab
    funext i
    apply Int.cast_injective (α := ℝ)
    exact mul_left_cancel₀ (inv_ne_zero hA.ne') (congrFun hab i)
  rw [Nat.card_coe_set_eq, him, Set.ncard_image_of_injective _ hinj]
  rfl

/-- The normalised integer count has a limit for a measurable radial set with null frontier. -/
lemma full_limit (C : Set (Space d n)) (hc : radial d n C)
    (hm : MeasurableSet C) (hf : volume (frontier C) = 0) :
    limitExists d n (fun a => castVec d n a ∈ C) :=
  ⟨_, ratio_tendsto d n C hc hm hf⟩

/-- For `2 ≤ d ≤ n`, if `P` on integer forms agrees with membership of the coefficient vector in a
measurable radial set with null frontier, the primitive count divided by `A^Dim` converges. -/
lemma primitive_count_limit (hd : 2 ≤ d) (h₁ : d ≤ n) (P : Form n → Prop)
    (C : Set (Space d n)) (hc : radial d n C) (hm : MeasurableSet C)
    (hf : volume (frontier C) = 0) (he : ∀ a : Vec d n, P (form d n a) ↔ castVec d n a ∈ C) :
    ∃ l, Tendsto (fun A => ((lattice d n P A).ncard : ℝ) / A ^ Dim d n) atTop (nhds l) := by
  have hs : stable d n (fun a => castVec d n a ∈ C) := by
    intro k hk a
    dsimp only
    rw [show castVec d n (fun i => (k : ℤ) * a i) = (k : ℝ) • castVec d n a from by
      funext i; simp [castVec]]
    exact hc _ _ (by exact_mod_cast hk)
  have hr (A) : lattice d n P A = region d n
      (fun a => Primitive d n a ∧ castVec d n a ∈ C) A := by
    ext a
    simp only [lattice, region, Set.mem_ofPred_eq, he, and_left_comm]
  simp_rw [hr]
  exact primitive_limit d n hd h₁ _ hs (full_limit d n C hc hm hf)

private lemma lattice_limit (hd : 2 ≤ d) (h₁ : d ≤ n) (P : Form n → Prop)
    (C : Set (Space d n)) (hc : radial d n C) (hm : MeasurableSet C)
    (hf : volume (frontier C) = 0) (he : ∀ a : Vec d n, P (form d n a) ↔ castVec d n a ∈ C) :
    ∃ l, Tendsto (latticeRatio d n P) atTop (nhds l) := by
  obtain ⟨l, hl⟩ := primitive_count_limit d n hd h₁ P C hc hm hf he
  obtain ⟨m, hm'⟩ := primitive_count_limit d n hd h₁ (fun _ => True) Set.univ
    (fun _ _ _ => Iff.rfl) MeasurableSet.univ (by simp) (fun _ => Iff.rfl)
  obtain ⟨c, hc', hbound⟩ := lattice_lower d n hd h₁
  have hlo : 1 / c ≤ m := by
    apply ge_of_tendsto hm'
    filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with A hb hA
    rw [div_le_div_iff₀ hc' (by positivity), one_mul, mul_comm _ c]
    exact hb
  refine ⟨_, (hl.div hm' (ne_of_gt ((one_div_pos.mpr hc').trans_le hlo))).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with A hA
  exact div_div_div_cancel_right₀ (by positivity : A ^ Dim d n ≠ 0) _ _

/-- Evaluation of a degree-`d` form with real coefficient vector `a` at `x`. -/
noncomputable def value (a : Space d n) (x : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i, a i * ∏ j ∈ i.1.support, x j ^ i.1 j

/-- The unit sphere about zero for the sup norm on real coordinate vectors. -/
abbrev Sphere (n : ℕ) := Metric.sphere (0 : Fin (n + 1) → ℝ) 1

/-- Real coefficient vectors whose form times `t` is strictly positive on `Sphere n`. -/
def positive (t : ℝ) := {a : Space d n | ∀ x ∈ Sphere n, 0 < t * value d n a x}

/-- Forms that are neither strictly positive nor strictly negative on `Sphere n`. -/
def soluble := (positive d n 1 ∪ positive d n (-1))ᶜ

private lemma value_eval (a : Vec d n) (x : Fin (n + 1) → ℝ) :
    value d n (castVec d n a) x = aeval x (form d n a) := by
  simp [value, castVec, form, map_sum, aeval_monomial, Finsupp.prod]

/-- Evaluation is jointly continuous in the real coefficients and the point. -/
lemma value_cont : Continuous (fun z : Space d n × (Fin (n + 1) → ℝ) => value d n z.1 z.2) := by
  unfold value
  fun_prop

/-- For `n ≥ 2`, a form with integer coefficients has a nonzero real zero exactly when its real
coefficient vector belongs to `soluble d n`. -/
lemma real_iff (hn : 2 ≤ n) (a : Vec d n) :
    HasSolutionsIn (form d n a) ℝ ↔ castVec d n a ∈ soluble d n := by
  rw [solution_field]
  constructor
  · rintro ⟨x, hx, hfx⟩ (h | h)
    all_goals
      have hu : ‖x‖⁻¹ • x ∈ Sphere n := by
        rw [Sphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
      have ht := h _ hu
      rw [value_eval, eval_scalar (form_homogeneous a), hfx, mul_zero, mul_zero] at ht
      exact lt_irrefl _ ht
  · intro h
    have hrank : 1 < Module.rank ℝ (Fin (n + 1) → ℝ) := by
      rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
      exact_mod_cast (show 1 < n + 1 by omega)
    have hs := isPreconnected_sphere hrank 0 1
    have hp : ¬ castVec d n a ∈ positive d n 1 := fun hp => h (Or.inl hp)
    have hm : ¬ castVec d n a ∈ positive d n (-1) := fun hm => h (Or.inr hm)
    simp only [positive, Set.mem_ofPred_eq, one_mul, neg_mul] at hp hm
    push Not at hp hm
    obtain ⟨x, hx, hfx⟩ := hp
    obtain ⟨y, hy, hfy⟩ := hm
    have hc : Continuous (value d n (castVec d n a)) :=
      (value_cont d n).comp (continuous_const.prodMk continuous_id)
    obtain ⟨z, hz, he⟩ := hs.intermediate_value hx hy hc.continuousOn
      (show 0 ∈ Set.Icc _ _ from ⟨hfx, by linarith⟩)
    refine ⟨z, ?_, (value_eval d n a z).symm.trans he⟩
    rintro rfl
    simp at hz

/-- For every real `t`, the set `positive d n t` is convex. -/
lemma positive_convex (t : ℝ) : Convex ℝ (positive d n t) := by
  intro a ha b hb x y hx hy hxy z hz
  have h : t * value d n (x • a + y • b) z =
      x * (t * value d n a z) + y * (t * value d n b z) := by
    simp only [value, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [h]
  rcases eq_or_lt_of_le hx with he | hlt
  · subst x
    simpa [show y = 1 by linarith] using hb z hz
  · exact add_pos_of_pos_of_nonneg (mul_pos hlt (ha z hz)) (mul_nonneg hy (hb z hz).le)

/-- For every real `t`, the set `positive d n t` is open. -/
lemma positive_open (t : ℝ) : IsOpen (positive d n t) := by
  let _ : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let F := fun z : Space d n × Sphere n => t * value d n z.1 z.2.1
  have hc : Continuous F := continuous_const.mul ((value_cont d n).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
  have he : (positive d n t)ᶜ = Prod.fst '' {z | F z ≤ 0} := by
    ext a
    constructor
    · intro h
      simp only [Set.mem_compl_iff, positive, Set.mem_ofPred_eq] at h
      push Not at h
      obtain ⟨x, hx, hfx⟩ := h
      exact ⟨(a, ⟨x, hx⟩), hfx, rfl⟩
    · rintro ⟨⟨a, x⟩, hx, rfl⟩ ha
      exact (ha x.1 x.2).not_ge hx
  rw [← isClosed_compl_iff, he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_le hc continuous_const)

private lemma arch_limit (hd : 2 ≤ d) (h₁ : d ≤ n) :
    ∃ l, Tendsto (latticeRatio d n (fun f => HasSolutionsIn f ℝ)) atTop (nhds l) := by
  refine lattice_limit d n hd h₁ _ (soluble d n) ?_ ?_ ?_ (real_iff d n (hd.trans h₁))
  · intro a r hr
    have he (t : ℝ) : r • a ∈ positive d n t ↔ a ∈ positive d n t := by
      have hh (x) : t * value d n (r • a) x = r * (t * value d n a x) := by
        simp only [value, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        ring
      simp only [positive, Set.mem_ofPred_eq, hh, mul_pos_iff_of_pos_left hr]
    exact not_congr (or_congr (he _) (he _))
  · exact ((positive_open d n 1).union (positive_open d n (-1))).measurableSet.compl
  · rw [soluble, frontier_compl]
    apply measure_mono_null (frontier_union_subset _ _)
    exact measure_union_null
      (measure_mono_null Set.inter_subset_left ((positive_convex d n 1).addHaar_frontier volume))
      (measure_mono_null Set.inter_subset_right
        ((positive_convex d n (-1)).addHaar_frontier volume))

private lemma padic_all {k : ℕ} (hk : 5 ≤ k) (p : ℕ) [Fact p.Prime]
    {f : MvPolynomial (Fin k) ℚ} (hf : f.IsHomogeneous 2) : HasSolutionsIn f ℚ_[p] := by
  obtain ⟨M, hM⟩ := quad_expansion hf
  let A : Matrix (Fin k) (Fin k) ℚ_[p] := M.map Rat.cast
  let Q := LinearMap.BilinMap.toQuadraticMap
    (Matrix.toLinearMap₂' ℚ_[p] A : LinearMap.BilinMap ℚ_[p] (Fin k → ℚ_[p]) ℚ_[p])
  let _ : Invertible (2 : ℚ_[p]) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, ⟨e⟩⟩ := QuadraticForm.equivalent_weightedSumSquares Q
  have hy : ∃ y : Fin (Module.finrank ℚ_[p] (Fin k → ℚ_[p])) → ℚ_[p],
      y ≠ 0 ∧ ∑ i, w i * y i ^ 2 = (0 : ℚ_[p]) := by
    by_cases hw : ∀ i, w i ≠ 0
    · exact Padic.exists_diagonal_eq_zero_of_five_le (by rwa [Module.finrank_fin_fun]) w hw
    push Not at hw
    obtain ⟨i, hi⟩ := hw
    exact ⟨Pi.single i 1, by simp, by simp [Pi.single_apply, hi]⟩
  obtain ⟨y, hy, hq⟩ := hy
  let x := e.toLinearEquiv.symm y
  have hx : x ≠ 0 := (map_ne_zero_iff _ e.toLinearEquiv.symm.injective).mpr hy
  have hval : Q x = 0 := by
    rw [← e.map_app]
    have ex : e x = y := e.toLinearEquiv.apply_symm_apply y
    rw [ex, QuadraticMap.weightedSumSquares_apply]
    simpa [smul_eq_mul, mul_comm, sq] using hq
  apply solution_field.mpr
  refine ⟨x, hx, ?_⟩
  rw [hM ℚ_[p] x, ← hval]
  unfold Q
  rw [LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, A, Matrix.map_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma large_quadrics (hn : 4 ≤ n) :
    ∃ l, Tendsto (latticeRatio 2 n (AllLocal n)) atTop (nhds l) := by
  rw [latticeRatio_congr 2 n (P := AllLocal n) (Q := fun f => HasSolutionsIn f ℝ)
    (fun f hf => ⟨And.left, fun h => ⟨h, fun p _ => padic_all (by omega) p hf⟩⟩)]
  exact arch_limit 2 n le_rfl (by omega)

/-- For quadrics in projective dimension `n ≥ 4`, the rational proportion tends to the local
density. -/
theorem quad_case (hn : 4 ≤ n) : Tendsto (ρ 2 n) atTop (nhds (ρLoc 2 n)) := by
  apply density_of_estimates 2 n (local_convergence_of_lattice 2 n (large_quadrics n hn))
  rw [show exceptionalRatio 2 n = fun _ => 0 from funext (exceptional_quadratic n)]
  exact tendsto_const_nhds

end PrimitiveLimit

end HassePrincipleRandomFano

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted
