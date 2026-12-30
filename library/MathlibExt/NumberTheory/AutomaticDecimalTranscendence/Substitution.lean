/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.Integer

/-!
# Rational substitutions on an orbit

Work along a free ultrafilter so each nonzero class has nonzero values on a large set.
A dependence with coefficients in an extension of the rationals can be projected to a rational
one, since both the substitutions and the monomials take rational values.
-/

open Filter Polynomial
open scoped RatFunc nonZeroDivisors

namespace AutomaticDecimalTranscendence

/-- Germs of sequences along the free ultrafilter `hyperfilter ℕ`. -/
public abbrev SeqGerm (A : Type) := Germ (hyperfilter ℕ : Filter ℕ) A

/-- The ring homomorphism sending a sequence to its germ at `hyperfilter ℕ`. -/
public noncomputable abbrev seq {A : Type} [Semiring A] : (ℕ → A) →+* SeqGerm A :=
  Germ.coeRingHom _

/-- A coefficient homomorphism acts pointwise on germs at `hyperfilter ℕ`. -/
@[expose] public noncomputable def mapSeq {A B : Type} [Semiring A] [Semiring B] (f : A →+* B) :
    SeqGerm A →+* SeqGerm B where
  toFun := Germ.map f
  map_zero' := by exact congrArg (seq (A := B)) (funext fun _ => map_zero f)
  map_one' := by exact congrArg (seq (A := B)) (funext fun _ => map_one f)
  map_mul' x y := by
    refine Germ.inductionOn₂ x y fun a b => ?_
    exact congrArg (seq (A := B)) (funext fun i => map_mul f (a i) (b i))
  map_add' x y := by
    refine Germ.inductionOn₂ x y fun a b => ?_
    exact congrArg (seq (A := B)) (funext fun i => map_add f (a i) (b i))

/-- On a sequence germ the induced map applies the given homomorphism term by term. -/
public theorem mapSeq_seq {A B : Type} [Semiring A] [Semiring B] (f : A →+* B) (x : ℕ → A) :
    mapSeq f (seq x) = seq (f ∘ x) := rfl

/-- Substituting pairwise distinct rational numbers defines a rational function field
embedding into the field of rational sequence germs. The formula on polynomials fixes the
substitution even where a rational denominator has finitely many zeros. -/
public theorem exists_substitution (z : ℕ → ℚ) (hz : Function.Injective z) :
    ∃ e : ℚ⟮X⟯ →+* SeqGerm ℚ, ∀ p : ℚ[X], e (p : ℚ⟮X⟯) = seq fun n => p.eval (z n) := by
  let g : ℚ[X] →+* SeqGerm ℚ := seq.comp (RingHom.pi fun n => evalRingHom (z n))
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro p hp
    have he : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), p.eval (z n) = 0 :=
      Germ.coe_eq.mp (show seq (fun n => p.eval (z n)) = seq (fun _ => 0) from hp)
    by_contra hn
    have hne : ∀ᶠ n in (cofinite : Filter ℕ), p.eval (z n) ≠ 0 := by
      rw [eventually_cofinite]
      simp only [ne_eq, not_not]
      exact (finite_setOfPred_isRoot hn).preimage hz.injOn
    obtain ⟨n, hn', hnn⟩ := (he.and (hne.filter_mono hyperfilter_le_cofinite)).exists
    exact hnn hn'
  refine ⟨IsFractionRing.lift hg, fun p => ?_⟩
  exact IsFractionRing.lift_algebraMap hg p

/-- A finite family of rational functions in one variable has a common nonzero polynomial
denominator. This is `IsLocalization.exist_integer_multiples_of_finite` for `ℚ[X]`. -/
public theorem common_denominator {ι : Type} [Finite ι] (a : ι → ℚ⟮X⟯) :
    ∃ d : ℚ[X], d ≠ 0 ∧ ∃ b : ι → ℚ[X], ∀ i, (b i : ℚ⟮X⟯) = (d : ℚ⟮X⟯) * a i := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (ℚ[X])⁰ a
  unfold IsLocalization.IsInteger at hd
  choose b hb using hd
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp d.2, b, fun i => ?_⟩
  exact (hb i).trans (Algebra.smul_def (d : ℚ[X]) (a i))

variable {ι K : Type} [Fintype ι] [Field K] [CharZero K]

private theorem projected_relation {H : ℕ} (z : ℕ → ℚ) (y : ι → ℕ → ℚ)
    (b : ι → Fin H → K) (π : K →ₗ[ℚ] ℚ)
    (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∑ i, (y i n : K) * ∑ r : Fin H, b i r * (z n : K) ^ r.val = 0) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∑ i, y i n * ∑ r : Fin H, π (b i r) * z n ^ r.val = 0 := by
  have hmul (x : ℚ) (a : K) : π (x * a) = x * π a := by
    rw [← Rat.smul_def, map_smul, smul_eq_mul]
  have hpow (x : ℚ) (r : ℕ) (a : K) : π (a * (x : K) ^ r) = π a * x ^ r := by
    have hm : (x : K) ^ r = ((x ^ r : ℚ) : K) := (map_pow (algebraMap ℚ K) x r).symm
    rw [mul_comm, hm, hmul, mul_comm]
  filter_upwards [h] with n hn
  simpa only [map_sum, hmul, hpow, map_zero] using congrArg π hn

private theorem rational_relation (inst : Algebra ℚ⟮X⟯ (SeqGerm ℚ)) (z : ℕ → ℚ)
    (hz : ∀ p : ℚ[X], algebraMap ℚ⟮X⟯ (SeqGerm ℚ) (p : ℚ⟮X⟯) = seq fun n => p.eval (z n))
    (y : ι → ℕ → ℚ) (hy : LinearIndependent ℚ⟮X⟯ (fun i => seq (y i)))
    {H : ℕ} (b : ι → Fin H → ℚ)
    (h : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∑ i, y i n * ∑ r : Fin H, b i r * z n ^ r.val = 0) : b = 0 := by
  let p := fun i => ∑ r : Fin H, monomial r.val (b i r)
  have he : ∑ i, (p i : ℚ⟮X⟯) • seq (y i) = 0 := by
    simp_rw [Algebra.smul_def, hz, ← map_mul, ← map_sum]
    rw [← map_zero (seq (A := ℚ))]
    apply Germ.coe_eq.mpr
    filter_upwards [h] with n hn
    simpa only [Finset.sum_apply, Pi.mul_apply, Pi.zero_apply, p, eval_finsetSum,
      eval_monomial, mul_comm] using hn
  funext i r
  have hi := Fintype.linearIndependent_iff.mp hy (fun i => (p i : ℚ⟮X⟯)) he i
  have hp : p i = 0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)).mp hi
  have heq := congrArg (fun q : ℚ[X] => q.coeff r.val) hp
  simpa [p, finsetSum_coeff, coeff_monomial, Finsupp.single_apply, Fin.val_inj] using heq

/-- If a finite family of rational sequences `y` has germs independent over `ℚ(X)` for substitution
at `z`, then weighting them by polynomials evaluated at `z n` of length `H` with a nonzero
coefficient array in a characteristic-zero field gives a nonzero sum on a set in
`hyperfilter ℕ`. -/
public theorem nonzero_specialization (inst : Algebra ℚ⟮X⟯ (SeqGerm ℚ)) (z : ℕ → ℚ)
    (hz : ∀ p : ℚ[X], algebraMap ℚ⟮X⟯ (SeqGerm ℚ) (p : ℚ⟮X⟯) = seq fun n => p.eval (z n))
    (y : ι → ℕ → ℚ) (hy : LinearIndependent ℚ⟮X⟯ (fun i => seq (y i)))
    {H : ℕ} (b : ι → Fin H → K) (hb : b ≠ 0) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∑ i, (y i n : K) * ∑ r : Fin H, b i r * (z n : K) ^ r.val ≠ 0 := by
  apply Ultrafilter.eventually_not.mpr
  intro h
  apply hb
  funext i r
  change b i r = 0
  by_contra hn
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  have he := rational_relation inst z hz y hy (fun j l => π (b j l)) (projected_relation z y b π h)
  exact one_ne_zero (hπ.symm.trans (congrFun (congrFun he i) r))

end AutomaticDecimalTranscendence
