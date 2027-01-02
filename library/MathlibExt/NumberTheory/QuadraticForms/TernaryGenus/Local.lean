/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.Basic

/-!
# Local representations by integral quadratic forms

For a symmetric matrix `T` with entries in `ℤ` and a prime `p`, this file collects the facts about
representations over the `p`-adic integers used by the local–global theorem for ternary forms:

* `exists_qform_eq_of_norm_lt`: Hensel's lemma for a quadratic form over `ℤ_[p]`: an
  approximate solution of `qform T x = c` whose error is small compared to the square of a partial
  derivative lifts to an exact solution.
* `exists_padic_of_congr`: the same starting from an integer vector `x₀` with
  `p ^ k ∣ qform T x₀ - N` and `p ^ (e + 1) ∤ 2 (T x₀)ᵢ` for some `2 e < k`.
* `exists_padic_of_not_dvd`: a ternary form whose determinant is prime to an odd prime `p`
  represents every integer over `ℤ_[p]` (Chevalley–Warning and Hensel).
* `exists_int_approx`: a representation over `ℤ_[p]` gives integer vectors representing `N`
  modulo every power of `p`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Springer, 1973, Chapter I, §2 (Chevalley–Warning) and
  Chapter II, §2 (Hensel's lemma).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TernaryGenus

open Matrix

variable {p : ℕ} [Fact p.Prime]

/-- An integer matrix viewed over `ℤ_[p]`. -/
noncomputable abbrev castP (p : ℕ) [Fact p.Prime] {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ_[p] :=
  T.map (Int.castRingHom ℤ_[p])

/-- The value of a symmetric form along a line in a coordinate direction. -/
theorem qform_add_smul_single {R : Type*} [CommRing R] {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsSymm) (x : Fin n → R) (t : R) (i : Fin n) :
    qform T (x + t • Pi.single i 1) = qform T x + 2 * t * (T *ᵥ x) i + t ^ 2 * T i i := by
  have hsym : x ⬝ᵥ (T *ᵥ Pi.single i 1) = (T *ᵥ x) i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT.eq, dotProduct_single, mul_one]
  simp only [qform_eq_dotProduct, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, hsym, single_dotProduct, one_mul, smul_eq_mul]
  rw [mulVec_single_one, col_apply]
  ring

/-- **Hensel's lemma for quadratic forms over `ℤ_[p]`.** If `‖qform T x - c‖ < ‖2 (T x)ᵢ‖²` for a
symmetric `T`, then `qform T y = c` for some `y`. -/
theorem exists_qform_eq_of_norm_lt {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ_[p]} (hT : T.IsSymm)
    (x : Fin n → ℤ_[p]) (c : ℤ_[p]) (i : Fin n)
    (h : ‖qform T x - c‖ < ‖2 * (T *ᵥ x) i‖ ^ 2) : ∃ y : Fin n → ℤ_[p], qform T y = c := by
  set F : Polynomial ℤ_[p] := Polynomial.C (T i i) * Polynomial.X ^ 2 +
    Polynomial.C (2 * (T *ᵥ x) i) * Polynomial.X + Polynomial.C (qform T x - c) with hF
  have h0 : Polynomial.aeval (0 : ℤ_[p]) F = qform T x - c := by simp [hF]
  have h1 : Polynomial.aeval (0 : ℤ_[p]) (Polynomial.derivative F) = 2 * (T *ᵥ x) i := by
    simp [hF]
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := 0) (by rw [h0, h1]; exact h)
  refine ⟨x + z • Pi.single i 1, ?_⟩
  rw [qform_add_smul_single hT]
  have : Polynomial.aeval z F = T i i * z ^ 2 + 2 * (T *ᵥ x) i * z + (qform T x - c) := by
    simp [hF]
  rw [hz] at this
  linear_combination -this

theorem isSymm_castP {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} (hT : T.IsSymm) :
    (castP p T).IsSymm := by
  simp [Matrix.IsSymm, castP, ← transpose_map, hT.eq]

theorem castP_mulVec {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) (i : Fin n) :
    (castP p T *ᵥ fun j => (x j : ℤ_[p])) i = ((T *ᵥ x) i : ℤ_[p]) := by
  simp [castP, mulVec, dotProduct]

theorem qform_castP {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) :
    qform (castP p T) (fun j => (x j : ℤ_[p])) = ((qform T x : ℤ) : ℤ_[p]) := by
  rw [show ((qform T x : ℤ) : ℤ_[p]) = Int.castRingHom ℤ_[p] (qform T x) from rfl, map_qform]
  rfl

/-- A `p`-adic integer `x` with `p ^ (e + 1) ∤ x` has `‖x‖ ≥ p ^ (-e)`. -/
theorem le_norm_int_of_not_dvd {g : ℤ} {e : ℕ} (hg : ¬ (p : ℤ) ^ (e + 1) ∣ g) :
    (p : ℝ) ^ (-(e : ℤ)) ≤ ‖(g : ℤ_[p])‖ := by
  rw [← PadicInt.norm_int_le_pow_iff_dvd] at hg
  rw [PadicInt.norm_def] at hg ⊢
  have := (Padic.norm_le_pow_iff_norm_lt_pow_add_one ((g : ℤ_[p]) : ℚ_[p]) (-((e + 1 : ℕ) : ℤ)))
  push_cast at this hg ⊢
  rw [this] at hg
  push Not at hg
  convert hg using 2
  ring

/-- **Hensel's lemma from a congruence.** If `p ^ k ∣ qform T x₀ - N` and
`p ^ (e + 1) ∤ 2 (T x₀)ᵢ` with `2 e < k`, then `N` is represented by `T` over `ℤ_[p]`. -/
theorem exists_padic_of_congr {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} (hT : T.IsSymm)
    (x₀ : Fin n → ℤ) (N : ℤ) (i : Fin n) {k e : ℕ} (hk : (p : ℤ) ^ k ∣ qform T x₀ - N)
    (he : ¬ (p : ℤ) ^ (e + 1) ∣ 2 * (T *ᵥ x₀) i) (hek : 2 * e < k) :
    ∃ y : Fin n → ℤ_[p], qform (castP p T) y = N := by
  have h1 : ‖((qform T x₀ - N : ℤ) : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) :=
    PadicInt.norm_int_le_pow_iff_dvd.mpr hk
  have h2 : (p : ℝ) ^ (-(e : ℤ)) ≤ ‖((2 * (T *ᵥ x₀) i : ℤ) : ℤ_[p])‖ :=
    le_norm_int_of_not_dvd he
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h3 : (p : ℝ) ^ (-(k : ℤ)) < ((p : ℝ) ^ (-(e : ℤ))) ^ 2 := by
    rw [← zpow_natCast, ← _root_.zpow_mul]
    exact zpow_lt_zpow_right₀ hp1 (by push_cast; omega)
  have h4 : ((p : ℝ) ^ (-(e : ℤ))) ^ 2 ≤ ‖((2 * (T *ᵥ x₀) i : ℤ) : ℤ_[p])‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have key : ‖qform (castP p T) (fun j => (x₀ j : ℤ_[p])) - (N : ℤ_[p])‖ <
      ‖2 * (castP p T *ᵥ fun j => (x₀ j : ℤ_[p])) i‖ ^ 2 := by
    rw [castP_mulVec, qform_castP]
    have e1 : ((qform T x₀ : ℤ) : ℤ_[p]) - (N : ℤ_[p]) = ((qform T x₀ - N : ℤ) : ℤ_[p]) := by
      push_cast; rfl
    have e2 : (2 : ℤ_[p]) * ((T *ᵥ x₀) i : ℤ_[p]) = ((2 * (T *ᵥ x₀) i : ℤ) : ℤ_[p]) := by
      push_cast; rfl
    rw [e1, e2]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h3 h4)
  exact exists_qform_eq_of_norm_lt (isSymm_castP hT) _ _ i key

/-- A representation over `ℤ_[p]` gives integer vectors that represent `N` modulo any power of
`p`. -/
theorem exists_int_approx {n : ℕ} {T : Matrix (Fin n) (Fin n) ℤ} {N : ℤ} {y : Fin n → ℤ_[p]}
    (hy : qform (castP p T) y = N) (K : ℕ) : ∃ z : Fin n → ℤ, (p : ℤ) ^ K ∣ qform T z - N := by
  set φ := PadicInt.toZModPow (p := p) K
  refine ⟨fun j => ((φ (y j)).val : ℤ), ?_⟩
  have hz : (fun j => (((φ (y j)).val : ℤ) : ZMod (p ^ K))) = fun j => φ (y j) :=
    funext fun j => by simp
  have hT' : (castP p T).map φ = T.map (Int.castRingHom (ZMod (p ^ K))) := by
    ext a b; simp [castP]
  have hcast : ((qform T (fun j => ((φ (y j)).val : ℤ)) - N : ℤ) : ZMod (p ^ K)) = 0 := by
    have h := congrArg φ hy
    rw [map_qform, map_intCast, hT'] at h
    rw [Int.cast_sub, show ((qform T _ : ℤ) : ZMod (p ^ K)) =
      Int.castRingHom (ZMod (p ^ K)) (qform T (fun j => ((φ (y j)).val : ℤ))) from rfl, map_qform]
    simp only [Int.coe_castRingHom] at h ⊢
    rw [hz, h, sub_self]
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ K)).mp hcast
  exact_mod_cast this

/-- The value of a symmetric form at a sum. -/
theorem qform_add {R : Type*} [CommRing R] {n : ℕ} {T : Matrix (Fin n) (Fin n) R}
    (hT : T.IsSymm) (u v : Fin n → R) :
    qform T (u + v) = qform T u + 2 * (u ⬝ᵥ (T *ᵥ v)) + qform T v := by
  have hsym : v ⬝ᵥ (T *ᵥ u) = u ⬝ᵥ (T *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hT.eq, dotProduct_comm]
  simp only [qform_eq_dotProduct, mulVec_add, dotProduct_add, add_dotProduct, hsym]
  ring

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp this)

/-- Over `ZMod p` for an odd prime `p ∤ det T`, the ternary form of `T` takes every value at a
point where its gradient does not vanish. -/
theorem exists_zmod_rep {T : Matrix (Fin 3) (Fin 3) ℤ} (hT : T.IsSymm) (hp2 : p ≠ 2)
    (hpd : ¬ (p : ℤ) ∣ T.det) (N : ℤ) :
    ∃ z : Fin 3 → ZMod p, qform (T.map (Int.castRingHom (ZMod p))) z = N ∧
      ∃ j, (T.map (Int.castRingHom (ZMod p)) *ᵥ z) j ≠ 0 := by
  classical
  set Tp := T.map (Int.castRingHom (ZMod p)) with hTp
  have hTps : Tp.IsSymm := by simp [Matrix.IsSymm, hTp, ← transpose_map, hT.eq]
  have hdet : Tp.det ≠ 0 := by
    rw [hTp, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Int.coe_castRingHom]
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hinj : ∀ x : Fin 3 → ZMod p, x ≠ 0 → Tp *ᵥ x ≠ 0 := by
    intro x hx h
    have hu : IsUnit Tp := (isUnit_iff_isUnit_det Tp).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact hx (mulVec_injective_iff_isUnit.mpr hu (by rw [h, mulVec_zero]))
  -- an isotropic vector by Chevalley–Warning
  obtain ⟨x₀, hx₀, hQ₀⟩ : ∃ x : Fin 3 → ZMod p, x ≠ 0 ∧ qform Tp x = 0 := by
    set f : MvPolynomial (Fin 3) (ZMod p) := ∑ i, ∑ j,
      MvPolynomial.C (Tp i j) * MvPolynomial.X i * MvPolynomial.X j with hf
    have hev : ∀ x, MvPolynomial.eval x f = qform Tp x := by
      intro x; simp [hf, qform_apply]
    have hdeg : f.totalDegree < Fintype.card (Fin 3) := by
      have : f.totalDegree ≤ 2 := by
        refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
          MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
        simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
      simp only [Fintype.card_fin]; omega
    have hdvd := char_dvd_card_solutions (K := ZMod p) p hdeg
    have hpos : 0 < Fintype.card {x // MvPolynomial.eval x f = 0} :=
      Fintype.card_pos_iff.mpr ⟨⟨0, by rw [hev]; simp⟩⟩
    have hcard : 1 < Fintype.card {x // MvPolynomial.eval x f = 0} :=
      lt_of_lt_of_le (Fact.out : p.Prime).one_lt (Nat.le_of_dvd hpos hdvd)
    obtain ⟨⟨x, hx⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card hcard ⟨0, by rw [hev]; simp⟩
    refine ⟨x, fun h => hne (Subtype.ext h), by rw [← hev]; exact hx⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hinj x₀ hx₀)
  by_cases hN : (N : ZMod p) = 0
  · exact ⟨x₀, by rw [hQ₀, hN], i, hi⟩
  set t := ((N : ZMod p) - Tp i i) / (2 * (Tp *ᵥ x₀) i) with ht
  have h2 : (2 : ZMod p) * (Tp *ᵥ x₀) i ≠ 0 := mul_ne_zero (two_ne_zero_zmod hp2) (by exact hi)
  have hz : qform Tp (t • x₀ + Pi.single i 1) = N := by
    rw [qform_add hTps, qform_smul, hQ₀, qform_single, dotProduct_mulVec, smul_vecMul,
      smul_dotProduct, ← mulVec_transpose, hTps.eq, dotProduct_single, mul_one, smul_eq_mul]
    have htg : t * (2 * (Tp *ᵥ x₀) i) = (N : ZMod p) - Tp i i := div_mul_cancel₀ _ h2
    linear_combination htg
  refine ⟨t • x₀ + Pi.single i 1, hz, ?_⟩
  have hz0 : t • x₀ + Pi.single i 1 ≠ 0 := by
    intro h; rw [h, QuadraticMap.map_zero] at hz; exact hN hz.symm
  exact Function.ne_iff.mp (hinj _ hz0)

/-- **Local universality at good primes.** For an odd prime `p` not dividing `det T`, the ternary
form of a symmetric integer matrix `T` represents every integer over `ℤ_[p]`. -/
theorem exists_padic_of_not_dvd {T : Matrix (Fin 3) (Fin 3) ℤ} (hT : T.IsSymm) (hp2 : p ≠ 2)
    (hpd : ¬ (p : ℤ) ∣ T.det) (N : ℤ) : ∃ y : Fin 3 → ℤ_[p], qform (castP p T) y = N := by
  obtain ⟨z, hz, j, hj⟩ := exists_zmod_rep hT hp2 hpd N
  set z' : Fin 3 → ℤ := fun j => ((z j).val : ℤ) with hz'
  have hcz : (fun j => ((z' j : ℤ) : ZMod p)) = z := funext fun j => by simp [hz']
  have hmapQ : ((qform T z' : ℤ) : ZMod p) = qform (T.map (Int.castRingHom (ZMod p))) z := by
    rw [show ((qform T z' : ℤ) : ZMod p) = Int.castRingHom (ZMod p) (qform T z') from rfl,
      map_qform]
    simp only [Int.coe_castRingHom] at hcz ⊢
    rw [hcz]
  have hmapV : (((T *ᵥ z') j : ℤ) : ZMod p) = (T.map (Int.castRingHom (ZMod p)) *ᵥ z) j := by
    rw [← hcz]; simp [mulVec, dotProduct]
  refine exists_padic_of_congr hT z' N j (k := 1) (e := 0) ?_ ?_ (by norm_num)
  · rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmapQ, hz, sub_self]
  · rw [zero_add, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_mul, hmapV]
    exact mul_ne_zero (by exact_mod_cast two_ne_zero_zmod hp2) hj

end MathlibExt.NumberTheory.TernaryGenus
