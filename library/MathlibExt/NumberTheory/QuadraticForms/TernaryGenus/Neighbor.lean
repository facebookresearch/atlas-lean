/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination
public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.Basic

/-!
# Kneser neighbours of integral ternary lattices

Let `G ∈ M₃(ℤ)` be symmetric, viewed as the Gram matrix of the lattice `ℤ³` in `ℚ³` with the
bilinear form `(x, y) ↦ xᵀ G y`, and let `ℓ` be a prime not dividing `det G`. If `V ∈ ℤ³` is not
divisible by `ℓ` and `ℓ² ∣ Vᵀ G V`, then the `ℓ`-neighbour
`L' = {w ∈ ℤ³ : ℓ ∣ wᵀ G V} + ℤ (V / ℓ)` is again an integral lattice of determinant `det G`
containing `V / ℓ`, and it agrees with `ℤ³` at every prime other than `ℓ`. We record `L'` by a
rational matrix `R` with `L' = R ℤ³` (`exists_neighbor_step`).

Iterating neighbour steps at the primes of a denominator `D` coprime to `det G` turns a rational
vector `V / D` with integral norm into a vector of an integral lattice of the same determinant
(`exists_neighbor_descent`). This is the step of the local–global theorem for ternary forms that
moves a rational representation into an integral lattice in the genus.

## References

* M. Kneser, *Klassenzahlen definiter quadratischer Formen*, Arch. Math. 8 (1957), 241–250.
* J. W. S. Cassels, *Rational Quadratic Forms*, Academic Press, 1978, Chapter 9, Section 3.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TernaryGenus

open Matrix

/-- The entries of `Mᵀᵀ G Mᵀ` are the values of the bilinear form at the rows of `M`. -/
theorem congr_transpose_apply (M G : Matrix (Fin 3) (Fin 3) ℤ) (i j : Fin 3) :
    ((Mᵀ)ᵀ * G * Mᵀ) i j = M i ⬝ᵥ (G *ᵥ M j) := by
  simp only [transpose_transpose, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- The integral core of a neighbour step, in coordinates where `ℓ ∤ V₀` and `ℓ ∤ (G V)₁`: an
integer matrix `A` whose columns span `ℓ L'`, with `det A = ℓ³`, `A y = V` for an integer `y`,
and `ℓ² ∣ Aᵀ G A`. -/
theorem exists_neighbor_core {G : Matrix (Fin 3) (Fin 3) ℤ} (hG : G.IsSymm) {ℓ : ℤ}
    (hℓ : Prime ℓ) {V : Fin 3 → ℤ} (hV0 : ¬ ℓ ∣ V 0) (hg1 : ¬ ℓ ∣ (G *ᵥ V) 1)
    (hQ : ℓ ^ 2 ∣ qform G V) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ, ∃ y : Fin 3 → ℤ, A.det = ℓ ^ 3 ∧ A *ᵥ y = V ∧
      ∀ i j, ℓ ^ 2 ∣ (Aᵀ * G * A) i j := by
  have h10 : G 1 0 = G 0 1 := hG.apply 0 1
  have h20 : G 2 0 = G 0 2 := hG.apply 0 2
  have h21 : G 2 1 = G 1 2 := hG.apply 1 2
  set g := G *ᵥ V with hg
  obtain ⟨a, u, hau⟩ := (Prime.coprime_iff_not_dvd hℓ).mpr hg1
  obtain ⟨α, β, hαβ⟩ := ((Prime.coprime_iff_not_dvd hℓ).mpr hV0).symm
  set c₀ := -(g 0 * u) with hc₀
  set c₂ := -(g 2 * u) with hc₂
  obtain ⟨k₀, hk₀⟩ : ℓ ∣ g 0 + c₀ * g 1 := ⟨g 0 * a, by rw [hc₀]; linear_combination -g 0 * hau⟩
  obtain ⟨k₂, hk₂⟩ : ℓ ∣ g 2 + c₂ * g 1 := ⟨g 2 * a, by rw [hc₂]; linear_combination -g 2 * hau⟩
  obtain ⟨m, hm⟩ := hQ
  have hQg : qform G V = V 0 * g 0 + V 1 * g 1 + V 2 * g 2 := by
    rw [qform_eq_dotProduct]; simp [dotProduct, Fin.sum_univ_three, hg]
  obtain ⟨n₁, hn₁⟩ : ℓ ∣ V 1 - c₀ * V 0 - c₂ * V 2 := by
    have h : ℓ ∣ g 1 * (V 1 - c₀ * V 0 - c₂ * V 2) :=
      ⟨ℓ * m - (g 0 * V 0 + g 2 * V 2) * a, by
        rw [hc₀, hc₂]; linear_combination hQg.symm.trans hm + (g 0 * V 0 + g 2 * V 2) * hau⟩
    exact (hℓ.dvd_or_dvd h).resolve_left hg1
  set h₀ : Fin 3 → ℤ := ![1, c₀, 0] with hh₀
  set h₂ : Fin 3 → ℤ := ![0, c₂, 1] with hh₂
  set e₁ : Fin 3 → ℤ := ![0, 1, 0] with he₁
  set a₀ : Fin 3 → ℤ := ![α * V 0 + β * ℓ, α * V 1 + β * ℓ * c₀, α * V 2] with ha₀
  set a₁ : Fin 3 → ℤ := ![0, ℓ ^ 2, 0] with ha₁
  set a₂ : Fin 3 → ℤ := ![0, ℓ * c₂, ℓ] with ha₂
  set M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![a₀, a₁, a₂] with hM
  refine ⟨Mᵀ, ![V 0, β * n₁, β * V 2], ?_, ?_, ?_⟩
  · rw [det_transpose, det_fin_three]
    simp only [hM, ha₀, ha₁, ha₂, of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons,
      tail_cons, Nat.succ_eq_add_one, Nat.reduceAdd]
    linear_combination ℓ ^ 3 * hαβ
  · ext i
    fin_cases i <;>
      simp only [mulVec, dotProduct, Fin.sum_univ_three, hM, ha₀, ha₁, ha₂, transpose_apply,
        of_apply, cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons,
        Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · linear_combination V 0 * hαβ
    · linear_combination V 1 * hαβ - β * ℓ * hn₁
    · linear_combination V 2 * hαβ
  · simp only [hg, mulVec, dotProduct, Fin.sum_univ_three, h10, h20, h21] at hk₀ hk₂
    rw [qform_three, h10, h20, h21] at hm
    intro i j
    rw [congr_transpose_apply]
    fin_cases i <;> fin_cases j
    · refine Dvd.intro (α ^ 2 * m + 2 * α * β * k₀ + β ^ 2 * (h₀ ⬝ᵥ (G *ᵥ h₀))) ?_
      simp only [hM, hh₀, ha₀, ha₁, ha₂, mulVec, dotProduct, Fin.sum_univ_three, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.zero_eta, Fin.isValue, h10, h20, h21]
      linear_combination -α ^ 2 * hm - 2 * α * β * ℓ * hk₀
    · refine Dvd.intro (a₀ ⬝ᵥ (G *ᵥ e₁)) ?_
      simp only [hM, he₁, ha₀, ha₁, ha₂, mulVec, dotProduct, Fin.sum_univ_three, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue, h10, h20, h21]
      ring
    · refine Dvd.intro (α * k₂ + β * (h₀ ⬝ᵥ (G *ᵥ h₂))) ?_
      simp only [hM, hh₀, hh₂, ha₀, ha₁, ha₂, mulVec, dotProduct, Fin.sum_univ_three, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, h10, h20, h21]
      linear_combination -α * ℓ * hk₂
    · refine Dvd.intro (e₁ ⬝ᵥ (G *ᵥ a₀)) ?_
      simp only [hM, he₁, ha₀, ha₁, ha₂, mulVec, dotProduct, Fin.sum_univ_three, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.zero_eta, Fin.mk_one, Fin.isValue, h10, h20, h21]
      ring
    · refine Dvd.intro (ℓ ^ 2 * G 1 1) ?_
      simp only [hM, ha₀, ha₁, ha₂, mulVec, dotProduct, Fin.sum_univ_three, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.mk_one, Fin.isValue, h10, h20, h21]
      ring
    · refine Dvd.intro (e₁ ⬝ᵥ (G *ᵥ h₂) * ℓ) ?_
      simp only [hM, hh₂, he₁, ha₀, ha₁, ha₂, mulVec, dotProduct, Fin.sum_univ_three, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h10, h20, h21]
      ring
    · refine Dvd.intro (α * k₂ + β * (h₂ ⬝ᵥ (G *ᵥ h₀))) ?_
      simp only [hM, hh₀, hh₂, ha₀, ha₁, ha₂, mulVec, dotProduct, Fin.sum_univ_three, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, h10, h20, h21]
      linear_combination -α * ℓ * hk₂
    · refine Dvd.intro (h₂ ⬝ᵥ (G *ᵥ e₁) * ℓ) ?_
      simp only [hM, hh₂, he₁, ha₀, ha₁, ha₂, mulVec, dotProduct, Fin.sum_univ_three, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h10, h20, h21]
      ring
    · refine Dvd.intro (h₂ ⬝ᵥ (G *ᵥ h₂)) ?_
      simp only [hM, hh₂, ha₀, ha₁, ha₂, mulVec, dotProduct, Fin.sum_univ_three, of_apply,
        cons_val_zero, cons_val_one, cons_val_two, head_cons, tail_cons, Nat.succ_eq_add_one,
        Nat.reduceAdd, Fin.reduceFinMk, Fin.isValue, h10, h20, h21]
      ring

/-- Any ordered pair of distinct indices is the image of `(0, 1)` under a permutation. -/
theorem exists_perm_fin_three {j k : Fin 3} (h : k ≠ j) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = j ∧ σ 1 = k := by
  revert j k; decide

theorem qform_submatrix (G : Matrix (Fin 3) (Fin 3) ℤ) (σ : Equiv.Perm (Fin 3))
    (V : Fin 3 → ℤ) : qform (G.submatrix σ σ) (V ∘ σ) = qform G V := by
  simp only [qform_apply, submatrix_apply, Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => ∑ j, G i (σ j) * V i * V (σ j))]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => G i j * V i * V j)

/-- The integral form of a neighbour step: for a prime `ℓ ∤ det G`, a vector `V` not divisible by
`ℓ` with `ℓ² ∣ Vᵀ G V` lies in `A ℤ³` for an integer matrix `A` with `(det A)² = ℓ⁶` and
`ℓ² ∣ Aᵀ G A`. -/
theorem exists_neighbor_int {G : Matrix (Fin 3) (Fin 3) ℤ} (hG : G.IsSymm) {ℓ : ℤ}
    (hℓ : Prime ℓ) (hℓd : ¬ ℓ ∣ G.det) {V : Fin 3 → ℤ} (hV : ¬ ∀ i, ℓ ∣ V i)
    (hQ : ℓ ^ 2 ∣ qform G V) :
    ∃ A : Matrix (Fin 3) (Fin 3) ℤ, ∃ y : Fin 3 → ℤ, A.det ^ 2 = ℓ ^ 6 ∧ A *ᵥ y = V ∧
      ∀ i j, ℓ ^ 2 ∣ (Aᵀ * G * A) i j := by
  push Not at hV
  obtain ⟨j, hj⟩ := hV
  set g := G *ᵥ V with hg
  -- some coordinate `k ≠ j` of `G V` is prime to `ℓ`
  have hgk : ∃ k, k ≠ j ∧ ¬ ℓ ∣ g k := by
    by_contra hcon
    push Not at hcon
    have hQg : qform G V = ∑ i, V i * g i := by
      rw [qform_eq_dotProduct]; rfl
    have hall : ∀ i, ℓ ∣ g i := by
      have hgj : ℓ ∣ g j := by
        have hsum : ℓ ∣ ∑ i, V i * g i := hQg ▸ (dvd_pow_self ℓ two_ne_zero).trans hQ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsum
        have hrest : ℓ ∣ ∑ i ∈ Finset.univ.erase j, V i * g i :=
          Finset.dvd_sum fun i hi => (hcon i (Finset.ne_of_mem_erase hi)).mul_left _
        exact ((hℓ.dvd_or_dvd ((dvd_add_left hrest).mp hsum)).resolve_left hj)
      intro i
      by_cases hij : i = j
      · exact hij ▸ hgj
      · exact hcon i hij
    apply hj
    have hadj : adjugate G *ᵥ g = G.det • V := by
      rw [hg, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    have := congrFun hadj j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have hdiv : ℓ ∣ (adjugate G *ᵥ g) j := by
      simp only [mulVec, dotProduct]
      exact Finset.dvd_sum fun i _ => (hall i).mul_left _
    rw [this] at hdiv
    exact (hℓ.dvd_or_dvd hdiv).resolve_left hℓd
  obtain ⟨k, hkj, hk⟩ := hgk
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_fin_three hkj
  set G' := G.submatrix σ σ with hG'
  set V' := V ∘ σ with hV'
  have hG's : G'.IsSymm := by
    ext a b; simp [hG', hG.apply]
  have hg' : G' *ᵥ V' = g ∘ σ := by
    rw [hG', hV', hg]
    ext i
    simp only [mulVec, dotProduct, submatrix_apply, Function.comp_apply]
    exact Equiv.sum_comp σ (fun l => G (σ i) l * V l)
  obtain ⟨A₀, y, hdet, hAy, hdvd⟩ := exists_neighbor_core (V := V') hG's hℓ
    (by simpa [hV', hσ0] using hj) (by rw [hg']; simpa [hσ1] using hk)
    (by rw [hG', hV', qform_submatrix]; exact hQ)
  refine ⟨A₀.submatrix σ.symm id, y, ?_, ?_, ?_⟩
  · rw [det_permute, hdet]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h | h <;> simp [h] <;> ring
  · ext i
    have := congrFun hAy (σ.symm i)
    simpa [mulVec, dotProduct, hV'] using this
  · intro a b
    have hrw : (A₀.submatrix σ.symm id)ᵀ * G * A₀.submatrix σ.symm id = A₀ᵀ * G' * A₀ := by
      have hGG : G = G'.submatrix σ.symm σ.symm := by simp [hG']
      conv_lhs => rw [hGG]
      rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ σ.symm.bijective,
        ← submatrix_mul _ _ _ _ _ σ.symm.bijective]
      simp
    rw [hrw]
    exact hdvd a b

theorem castQ_mul {m k l : ℕ} (M : Matrix (Fin m) (Fin k) ℤ) (N : Matrix (Fin k) (Fin l) ℤ) :
    castQ (M * N) = castQ M * castQ N :=
  Matrix.map_mul

theorem castQ_mulVec {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℤ) (v : Fin k → ℤ) :
    castQ M *ᵥ castV v = castV (M *ᵥ v) := by
  ext i; simp [castQ, castV, mulVec, dotProduct]

theorem det_castQ (M : Matrix (Fin 3) (Fin 3) ℤ) : (castQ M).det = (M.det : ℚ) :=
  ((Int.castRingHom ℚ).map_det M).symm

/-- **One neighbour step.** For a prime `ℓ ∤ det G` and `V ∈ ℤ³` not divisible by `ℓ` with
`ℓ² ∣ Vᵀ G V`, the `ℓ`-neighbour lattice `R ℤ³` has integral Gram matrix `Rᵀ G R`, determinant
`(det R)² = 1`, agrees with `ℤ³` away from `ℓ` (`ℓ² R` and `ℓ² R⁻¹` are integral), and contains
`V / ℓ`. -/
theorem exists_neighbor_step {G : Matrix (Fin 3) (Fin 3) ℤ} (hG : G.IsSymm) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓd : ¬ (ℓ : ℤ) ∣ G.det) {V : Fin 3 → ℤ} (hV : ¬ ∀ i, (ℓ : ℤ) ∣ V i)
    (hQ : (ℓ : ℤ) ^ 2 ∣ qform G V) :
    ∃ R R' : Matrix (Fin 3) (Fin 3) ℚ, R * R' = 1 ∧ R.det ^ 2 = 1 ∧
      IsIntMat ((ℓ : ℚ) ^ 2 • R) ∧ IsIntMat ((ℓ : ℚ) ^ 2 • R') ∧
      IsIntMat (Rᵀ * castQ G * R) ∧ IsIntVec (R' *ᵥ ((ℓ : ℚ)⁻¹ • castV V)) := by
  have hℓp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  obtain ⟨A, y, hdet, hAy, hdvd⟩ := exists_neighbor_int hG hℓp hℓd hV hQ
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hdet' : A.det = (ℓ : ℤ) ^ 3 ∨ A.det = -(ℓ : ℤ) ^ 3 := by
    have : A.det ^ 2 = ((ℓ : ℤ) ^ 3) ^ 2 := by rw [hdet]; ring
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  have hdetQ : (A.det : ℚ) ≠ 0 := by
    rcases hdet' with h | h <;> rw [h] <;> push_cast <;> simp [hℓ0]
  set R : Matrix (Fin 3) (Fin 3) ℚ := (ℓ : ℚ)⁻¹ • castQ A with hR
  set R' : Matrix (Fin 3) (Fin 3) ℚ := ((ℓ : ℚ) * (A.det : ℚ)⁻¹) • castQ (adjugate A) with hR'
  have hRR' : R * R' = 1 := by
    rw [hR, hR', smul_mul_smul_comm, ← castQ_mul, mul_adjugate]
    ext i j
    simp only [castQ, Matrix.smul_apply, map_apply, smul_eq_mul, Int.coe_castRingHom]
    by_cases hij : i = j
    · subst hij
      rw [one_apply_eq, one_apply_eq, mul_one]
      field_simp
    · rw [one_apply_ne hij, one_apply_ne hij]
      simp
  refine ⟨R, R', hRR', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR, det_smul, det_castQ, Fintype.card_fin, mul_pow, ← Int.cast_pow, hdet]
    push_cast
    field_simp
  · refine ⟨(ℓ : ℤ) • A, ?_⟩
    ext i j
    simp only [hR, castQ, Matrix.smul_apply, map_apply, smul_eq_mul, Int.coe_castRingHom,
      Int.cast_mul, Int.cast_natCast]
    field_simp
  · rcases hdet' with h | h
    · refine ⟨adjugate A, ?_⟩
      ext i j
      simp [hR', castQ, h]
      field_simp
    · refine ⟨-adjugate A, ?_⟩
      ext i j
      simp [hR', castQ, h]
      field_simp
  · refine ⟨Matrix.of fun i j => (Aᵀ * G * A) i j / (ℓ : ℤ) ^ 2, ?_⟩
    have hsm : ∀ (c : ℚ) (M N : Matrix (Fin 3) (Fin 3) ℚ), (c • M)ᵀ * N * (c • M) =
        (c * c) • (Mᵀ * N * M) := by
      intro c M N
      rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hR, hsm, ← transpose_map, ← castQ_mul, ← castQ_mul]
    ext i j
    obtain ⟨k, hk⟩ := hdvd i j
    simp only [castQ, Matrix.smul_apply, map_apply, of_apply, smul_eq_mul, Int.coe_castRingHom, hk]
    rw [Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hℓp.ne_zero)]
    push_cast
    field_simp
  · refine ⟨y, ?_⟩
    have hRy : R *ᵥ castV y = (ℓ : ℚ)⁻¹ • castV V := by
      rw [hR, smul_mulVec, castQ_mulVec, hAy]
    have hR'R : R' * R = 1 := mul_eq_one_comm.mp hRR'
    rw [← hRy, mulVec_mulVec, hR'R, one_mulVec]

theorem castQ_injective {m k : ℕ} : Function.Injective (castQ : Matrix (Fin m) (Fin k) ℤ → _) := by
  intro M N h
  ext i j
  have := congrFun (congrFun h i) j
  simpa [castQ] using this

/-- **Neighbour descent.** Let `G ∈ M₃(ℤ)` be symmetric, let `D > 0` be coprime to a multiple
`m` of `det G`, and let `V ∈ ℤ³` with `D² ∣ Vᵀ G V`. Then there is a lattice `R ℤ³ ⊆ ℚ³`
with integral Gram matrix `Rᵀ G R` and `(det R)² = 1`, which agrees with `ℤ³` at every prime
dividing `m` (`s R` and `s R⁻¹` are integral for some `s` coprime to `m`), and which contains
`V / D`. -/
theorem exists_neighbor_descent (m : ℕ) :
    ∀ (D : ℕ), 0 < D → D.Coprime m → ∀ G : Matrix (Fin 3) (Fin 3) ℤ, G.IsSymm →
      G.det.natAbs ∣ m → ∀ V : Fin 3 → ℤ, (D : ℤ) ^ 2 ∣ qform G V →
      ∃ R R' : Matrix (Fin 3) (Fin 3) ℚ, R * R' = 1 ∧ R.det ^ 2 = 1 ∧
        (∃ s : ℕ, 0 < s ∧ s.Coprime m ∧ IsIntMat ((s : ℚ) • R) ∧ IsIntMat ((s : ℚ) • R')) ∧
        IsIntMat (Rᵀ * castQ G * R) ∧ IsIntVec (R' *ᵥ ((D : ℚ)⁻¹ • castV V)) := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro hD hDm G hG hGm V hV
  by_cases hD1 : D = 1
  · subst hD1
    refine ⟨1, 1, by simp, by simp, ⟨1, one_pos, Nat.coprime_one_left _, ?_, ?_⟩, ?_, ?_⟩
    · simpa using isIntMat_one
    · simpa using isIntMat_one
    · simpa using isIntMat_castQ G
    · simpa using isIntVec_cast V
  set ℓ := D.minFac with hℓdef
  have hℓ : ℓ.Prime := Nat.minFac_prime hD1
  obtain ⟨D₀, hD₀⟩ : ℓ ∣ D := Nat.minFac_dvd D
  have hD₀pos : 0 < D₀ := by
    rcases Nat.eq_zero_or_pos D₀ with h | h
    · rw [h, mul_zero] at hD₀; omega
    · exact h
  have hD₀lt : D₀ < D := by
    rw [hD₀]; exact lt_mul_left hD₀pos hℓ.one_lt
  have hD₀m : D₀.Coprime m := Nat.Coprime.coprime_dvd_left (Dvd.intro_left ℓ hD₀.symm) hDm
  have hℓm : ℓ.Coprime m := Nat.Coprime.coprime_dvd_left (Dvd.intro D₀ hD₀.symm) hDm
  have hℓd : ¬ (ℓ : ℤ) ∣ G.det := by
    intro h
    have h' : ℓ ∣ G.det.natAbs := Int.natCast_dvd.mp h
    exact hℓ.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hℓm (h'.trans hGm))
  have hDcast : (D : ℤ) = ℓ * D₀ := by exact_mod_cast hD₀
  have hDq : (D : ℚ) = ℓ * D₀ := by exact_mod_cast hD₀
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hD₀0 : (D₀ : ℚ) ≠ 0 := by exact_mod_cast hD₀pos.ne'
  by_cases hall : ∀ i, (ℓ : ℤ) ∣ V i
  · choose V₀ hV₀ using hall
    have hVeq : V = (ℓ : ℤ) • V₀ := funext fun i => by simp [hV₀ i]
    have hQ : qform G V = (ℓ : ℤ) ^ 2 * qform G V₀ := by rw [hVeq, qform_smul]
    have hV₀' : (D₀ : ℤ) ^ 2 ∣ qform G V₀ := by
      rw [hQ, hDcast, mul_pow] at hV
      exact (mul_dvd_mul_iff_left (pow_ne_zero 2 (by exact_mod_cast hℓ.ne_zero))).mp hV
    obtain ⟨R, R', h1, h2, h3, h4, h5⟩ := ih D₀ hD₀lt hD₀pos hD₀m G hG hGm V₀ hV₀'
    refine ⟨R, R', h1, h2, h3, h4, ?_⟩
    convert h5 using 2
    ext i
    simp only [castV, Pi.smul_apply, smul_eq_mul, hV₀ i, Int.cast_mul, Int.cast_natCast, hDq]
    field_simp
  · have hQℓ : (ℓ : ℤ) ^ 2 ∣ qform G V :=
      (pow_dvd_pow_of_dvd (by rw [hDcast]; exact dvd_mul_right _ _) 2).trans hV
    obtain ⟨R₁, R₁', hRR₁, hdet₁, hs₁, hs₁', ⟨K, hK⟩, ⟨W, hW⟩⟩ :=
      exists_neighbor_step hG hℓ hℓd hall hQℓ
    replace hK : R₁ᵀ * castQ G * R₁ = castQ K := hK
    have hKs : K.IsSymm := by
      apply castQ_injective
      have : (R₁ᵀ * castQ G * R₁)ᵀ = R₁ᵀ * castQ G * R₁ := by
        rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
        congr 1
        rw [← transpose_map, hG.eq]
      rw [hK] at this
      rw [Matrix.IsSymm, castQ, transpose_map] at *
      exact this
    have hKdet : K.det = G.det := by
      have h := congrArg Matrix.det hK
      rw [det_castQ, det_mul, det_mul, det_transpose, det_castQ] at h
      have : (K.det : ℚ) = G.det := by rw [← h]; linear_combination (G.det : ℚ) * hdet₁
      exact_mod_cast this
    have hW' : R₁' *ᵥ ((ℓ : ℚ)⁻¹ • castV V) = castV W := hW
    have hR₁W : R₁ *ᵥ castV W = (ℓ : ℚ)⁻¹ • castV V := by
      rw [← hW', mulVec_mulVec, hRR₁, one_mulVec]
    have hKW : ((qform K W : ℤ) : ℚ) * (ℓ : ℚ) ^ 2 = ((qform G V : ℤ) : ℚ) := by
      rw [← qform_castQ, ← hK, ← qform_mulVec, hR₁W, qform_smul, qform_castQ]
      field_simp
    have hKW' : qform K W * (ℓ : ℤ) ^ 2 = qform G V := by exact_mod_cast hKW
    have hW₀ : (D₀ : ℤ) ^ 2 ∣ qform K W := by
      rw [← hKW', hDcast, mul_pow, mul_comm] at hV
      exact (mul_dvd_mul_iff_right (pow_ne_zero 2 (by exact_mod_cast hℓ.ne_zero))).mp hV
    obtain ⟨R₂, R₂', h1, h2, ⟨s, hs, hsm, hs2, hs2'⟩, h4, h5⟩ :=
      ih D₀ hD₀lt hD₀pos hD₀m K hKs (hKdet ▸ hGm) W hW₀
    refine ⟨R₁ * R₂, R₂' * R₁', ?_, ?_, ⟨ℓ ^ 2 * s, Nat.mul_pos (pow_pos hℓ.pos 2) hs,
      Nat.Coprime.mul_left (Nat.Coprime.pow_left 2 hℓm) hsm, ?_, ?_⟩, ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc R₂, h1, Matrix.one_mul, hRR₁]
    · rw [det_mul, mul_pow, hdet₁, h2, one_mul]
    · have : ((ℓ ^ 2 * s : ℕ) : ℚ) • (R₁ * R₂) = ((ℓ : ℚ) ^ 2 • R₁) * ((s : ℚ) • R₂) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; ring_nf
      rw [this]; exact hs₁.mul hs2
    · have : ((ℓ ^ 2 * s : ℕ) : ℚ) • (R₂' * R₁') = ((s : ℚ) • R₂') * ((ℓ : ℚ) ^ 2 • R₁') := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; ring_nf
      rw [this]; exact hs2'.mul hs₁'
    · have : (R₁ * R₂)ᵀ * castQ G * (R₁ * R₂) = R₂ᵀ * (R₁ᵀ * castQ G * R₁) * R₂ := by
        simp [transpose_mul, Matrix.mul_assoc]
      rw [this, hK]; exact h4
    · have : (R₂' * R₁') *ᵥ ((D : ℚ)⁻¹ • castV V) = R₂' *ᵥ ((D₀ : ℚ)⁻¹ • castV W) := by
        rw [← mulVec_mulVec, ← hW']
        simp only [mulVec_smul, smul_smul, hDq, mul_inv]
        congr 1
        ring
      rw [this]; exact h5

end MathlibExt.NumberTheory.TernaryGenus
