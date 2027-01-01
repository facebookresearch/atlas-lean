/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.GetD
public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.Cert
public import MathlibExt.NumberTheory.QuadraticForms.TernaryGenus.Neighbor
public import MathlibExt.NumberTheory.Rat.HasseMinkowski

/-!
# A local–global theorem for positive definite ternary forms

Let `T` be a positive definite integral ternary form of determinant `d`, and suppose a finite
certificate (`GenusCert`) shows that every positive definite integral ternary form of
determinant `d` which agrees with `T` at the primes dividing `2 d` is `GL₃(ℤ)`-equivalent to a
form congruent to one of finitely many target forms. Then every positive integer `N` represented
by `T` over `ℤ_[p]` for every prime `p ∣ 2 d` is represented over `ℤ` by one of the targets
(`reps_of_forall_padic`). When `T` is alone in its genus the targets are `[T]`, and `T` itself
represents `N`.

## Proof

1. By the Hasse–Minkowski theorem, `N` is represented by `T` over `ℚ`: over `ℝ` because `T` is
   positive definite, over `ℚ_[p]` for `p ∣ 2 d` by hypothesis, and for `p ∤ 2 d` because a
   ternary form with unit determinant represents every integer over `ℤ_[p]`
   (`exists_padic_of_not_dvd`).
2. A reflection makes the denominator of the rational representation prime to `2 d`
   (`exists_rep_coprime_denom`).
3. Kneser neighbour steps at the primes of the remaining denominator give an integral lattice
   `L = R ℤ³` of determinant `d`, equal to `ℤ³` at the primes dividing `2 d`, containing a vector
   of norm `N` (`exists_neighbor_descent`).
4. The Gram matrix of `L` is equivalent to a reduced form (`exists_isReduced`), which the
   certificate either identifies with a target or rules out by a congruence that contradicts
   `L` agreeing with `ℤ³` at some `p ∣ 2 d`.

## References

* J. W. S. Cassels, *Rational Quadratic Forms*, Academic Press, 1978, Chapters 9 and 12.
* L. E. Dickson, *Ternary quadratic forms and congruences*, Ann. of Math. 28 (1927), 333–341.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.TernaryGenus

open Matrix

/-- A rational vector is an integer vector divided by a positive integer. -/
theorem exists_int_smul_eq {n : ℕ} (x : Fin n → ℚ) :
    ∃ (D₀ : ℕ) (X : Fin n → ℤ), 0 < D₀ ∧ castV X = (D₀ : ℚ) • x := by
  refine ⟨∏ i, (x i).den, fun i => (x i).num * ∏ j ∈ Finset.univ.erase i, ((x j).den : ℤ),
    Finset.prod_pos fun i _ => (x i).pos, ?_⟩
  ext i
  simp only [castV, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_prod, Int.cast_natCast,
    Nat.cast_prod]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => ((x j).den : ℚ)) (Finset.mem_univ i),
    ← Rat.mul_den_eq_num (x i)]
  ring

/-- The `p`-adic representations needed for the Hasse–Minkowski theorem. -/
theorem exists_padic_rat {T : Matrix (Fin 3) (Fin 3) ℤ} (hT : T.IsSymm) {N : ℤ}
    (hloc : ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ 2 * T.det →
      ∃ y : Fin 3 → ℤ_[p], qform (castP p T) y = N)
    (p : ℕ) [Fact p.Prime] :
    ∃ x : Fin 3 → ℚ_[p], ∑ i, ∑ j, ((castQ T i j : ℚ) : ℚ_[p]) * x i * x j = (N : ℚ) := by
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → ℤ_[p], qform (castP p T) y = N := by
    by_cases hp : (p : ℤ) ∣ 2 * T.det
    · exact hloc p hp
    · have hp2 : p ≠ 2 := by
        rintro rfl; exact hp (dvd_mul_right _ _)
      have hpd : ¬ (p : ℤ) ∣ T.det := fun h => hp (h.mul_left _)
      exact exists_padic_of_not_dvd hT hp2 hpd N
  refine ⟨fun i => (y i : ℚ_[p]), ?_⟩
  have h := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hy
  simp only [qform_apply, castP, Matrix.map_apply, Int.coe_castRingHom, PadicInt.coe_sum,
    PadicInt.coe_mul, PadicInt.coe_intCast] at h
  simpa using h

/-- **Local–global theorem for positive definite ternary forms with a genus certificate.**
Let `S` be a positive definite ternary form (Sylvester's criterion) of determinant `d`, with a
genus certificate `C`. If a positive integer `N` is represented by `S` over `ℤ_[p]` for every
prime `p ∣ 2 d`, then `N` is represented over `ℤ` by one of the target forms of `C`. -/
theorem reps_of_forall_padic {S : Sym3} (hS : S.PosDef) {C : GenusCert}
    (hC : C.check S S.det = true) {N : ℤ} (hN : 0 < N)
    (hloc : ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ 2 * S.det →
      ∃ y : Fin 3 → ℤ_[p], qform (castP p S.toMatrix) y = N) :
    ∃ S' ∈ C.targets, ∃ x : Fin 3 → ℤ, qform S'.toMatrix x = N := by
  set T := S.toMatrix with hTdef
  have hT : T.IsSymm := S.isSymm_toMatrix
  have hposT : ∀ x : Fin 3 → ℤ, x ≠ 0 → 0 < qform T x := hS.pos
  have hdetT : T.det = S.det := S.det_toMatrix
  have hd0 : S.det ≠ 0 := hS.2.2.ne'
  rw [← hdetT] at hloc
  -- step 1: a rational representation (Hasse–Minkowski)
  obtain ⟨x, hx⟩ : ∃ x : Fin 3 → ℚ, ∑ i, ∑ j, castQ T i j * x i * x j = (N : ℚ) := by
    have hA : (castQ T).IsSymm := by
      simp [Matrix.IsSymm, castQ, ← transpose_map, hT.eq]
    have hdetA : (castQ T).det ≠ 0 := by
      rw [det_castQ, hdetT]; exact_mod_cast hd0
    refine (Rat.exists_quadratic_eq_iff_forall_local (castQ T) hA hdetA N).mpr ⟨?_, ?_⟩
    · have h00 : (0 : ℝ) < T 0 0 := by exact_mod_cast pos_diag hposT 0
      refine ⟨Pi.single 0 (Real.sqrt (N / T 0 0)), ?_⟩
      simp only [Pi.single_apply, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, castQ, map_apply, Int.coe_castRingHom, Rat.cast_intCast]
      rw [mul_assoc, Real.mul_self_sqrt (div_nonneg (by exact_mod_cast hN.le) h00.le)]
      field_simp
    · intro p _
      exact exists_padic_rat hT hloc p
  -- step 2: clear denominators at the primes dividing `2 d`
  obtain ⟨D₀, X, hD₀, hXx⟩ := exists_int_smul_eq x
  have hX : qform T X = (D₀ : ℤ) ^ 2 * N := by
    have h : qform (castQ T) (castV X) = (D₀ : ℚ) ^ 2 * N := by
      rw [hXx, qform_smul]
      exact congrArg _ ((qform_apply (castQ T) x).trans hx)
    rw [qform_castQ] at h
    exact_mod_cast h
  set m : ℕ := 2 * S.det.natAbs with hm
  have hm0 : m ≠ 0 := by rw [hm]; positivity
  have hloc' : ∀ p : ℕ, p.Prime → p ∣ m → ∀ K : ℕ, ∃ z : Fin 3 → ℤ,
      (p : ℤ) ^ K ∣ qform T z - N := by
    intro p hp hpm K
    have : Fact p.Prime := ⟨hp⟩
    have : (p : ℤ) ∣ 2 * T.det := by
      rw [hdetT]
      have : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
      rw [hm] at this; push_cast at this
      rw [show (2 : ℤ) * |S.det| = |2 * S.det| by rw [abs_mul, abs_two]] at this
      exact (dvd_abs _ _).mp this
    obtain ⟨y, hy⟩ := hloc p this
    exact exists_int_approx hy K
  obtain ⟨D, V, hD, hDm, hV⟩ := exists_rep_coprime_denom hT hposT hN hm0 hloc' hD₀ hX
  -- step 3: neighbour descent
  have hdm : T.det.natAbs ∣ m := by rw [hdetT, hm]; exact dvd_mul_left _ _
  obtain ⟨R, R', hRR', hdetR, ⟨s, hs, hsm, hsR, hsR'⟩, ⟨K, hK⟩, ⟨v, hv⟩⟩ :=
    exists_neighbor_descent m D hD hDm T hT hdm V (by rw [hV]; exact dvd_mul_right _ _)
  replace hK : Rᵀ * castQ T * R = castQ K := hK
  replace hv : R' *ᵥ ((D : ℚ)⁻¹ • castV V) = castV v := hv
  have hR'R : R' * R = 1 := mul_eq_one_comm.mp hRR'
  have hRv : R *ᵥ castV v = (D : ℚ)⁻¹ • castV V := by
    rw [← hv, mulVec_mulVec, hRR', one_mulVec]
  have hKq : ∀ u : Fin 3 → ℤ, ((qform K u : ℤ) : ℚ) = qform (castQ T) (R *ᵥ castV u) := by
    intro u; rw [qform_mulVec, hK, qform_castQ]
  have hKv : qform K v = N := by
    have h := hKq v
    rw [hRv, qform_smul, qform_castQ, hV] at h
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have : ((qform K v : ℤ) : ℚ) = N := by rw [h]; push_cast; field_simp
    exact_mod_cast this
  have hTq : (castQ T)ᵀ = castQ T := by
    ext i j; simp [castQ, hT.apply]
  have hKs : K.IsSymm := by
    have h1 : (castQ K)ᵀ = castQ K := by
      rw [← hK, transpose_mul, transpose_mul, transpose_transpose, hTq, Matrix.mul_assoc]
    apply castQ_injective
    rw [← h1]
    exact transpose_map.symm
  have hKdet : K.det = S.det := by
    have h := congrArg Matrix.det hK
    rw [det_castQ, det_mul, det_mul, det_transpose, det_castQ, hdetT] at h
    have : (K.det : ℚ) = S.det := by rw [← h]; linear_combination (S.det : ℚ) * hdetR
    exact_mod_cast this
  -- integer vectors of `L` and of `ℤ³`
  have hsInt : ∀ u : Fin 3 → ℤ, IsIntVec ((s : ℚ) • (R *ᵥ castV u)) := by
    intro u
    rw [← smul_mulVec]
    exact hsR.mulVec (isIntVec_cast u)
  have hsInt' : ∀ u : Fin 3 → ℤ, IsIntVec ((s : ℚ) • (R' *ᵥ castV u)) := by
    intro u
    rw [← smul_mulVec]
    exact hsR'.mulVec (isIntVec_cast u)
  have hKpos : ∀ u : Fin 3 → ℤ, u ≠ 0 → 0 < qform K u := by
    intro u hu
    obtain ⟨z, hz⟩ := hsInt u
    have hz0 : z ≠ 0 := by
      rintro rfl
      apply hu
      have h1 : (s : ℚ) • (R *ᵥ castV u) = 0 := by rw [hz]; ext; simp
      have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
      have h2 : R *ᵥ castV u = 0 := by
        rcases smul_eq_zero.mp h1 with h | h
        · exact absurd h hs0
        · exact h
      have h3 : castV u = 0 := by
        have := congrArg (R' *ᵥ ·) h2
        simpa [mulVec_mulVec, hR'R] using this
      ext i
      have := congrFun h3 i
      simpa [castV] using this
    have h := hposT z hz0
    have hq : ((qform T z : ℤ) : ℚ) = (s : ℚ) ^ 2 * qform K u := by
      rw [← qform_castQ, ← hz, qform_smul, hKq]
    have : (0 : ℚ) < (s : ℚ) ^ 2 * qform K u := by rw [← hq]; exact_mod_cast h
    have hs2 : (0 : ℚ) < (s : ℚ) ^ 2 := by positivity
    exact_mod_cast (pos_of_mul_pos_right this hs2.le)
  -- step 4: reduction and the certificate
  obtain ⟨U, hU, hred⟩ := exists_isReduced hKs hKpos
  rw [hKdet] at hred
  set H := Uᵀ * K * U with hH
  have hHs : H.IsSymm := isSymm_congr hKs U
  obtain ⟨e, he, hform, hvalid⟩ := GenusCert.covers_of_check hC hred
  have hformM : e.form.toMatrix = H := by rw [hform, Sym3.toMatrix_ofMatrix hHs]
  have hUinv : U * U⁻¹ = 1 := mul_nonsing_inv U hU
  have hHq : ∀ u : Fin 3 → ℤ, qform H u = qform K (U *ᵥ u) := by
    intro u; rw [hH, qform_mulVec]
  have hHN : qform H (U⁻¹ *ᵥ v) = N := by
    rw [hHq, mulVec_mulVec, hUinv, one_mulVec, hKv]
  have hps : ∀ p : ℕ, 1 < p → (p : ℤ) ∣ 2 * S.det → ¬ (p : ℤ) ∣ (s : ℤ) := by
    intro p hp hpd hps
    have h1 : p ∣ m := by
      rw [hm]
      have : (p : ℤ) ∣ ((2 * S.det.natAbs : ℕ) : ℤ) := by
        push_cast
        rw [show (2 : ℤ) * |S.det| = |2 * S.det| by rw [abs_mul, abs_two]]
        exact (dvd_abs _ _).mpr hpd
      exact_mod_cast this
    have h2 : p ∣ s := by exact_mod_cast hps
    have h3 : p ∣ Nat.gcd s m := Nat.dvd_gcd h2 h1
    rw [Nat.Coprime.gcd_eq_one hsm] at h3
    have := Nat.dvd_one.mp h3
    omega
  unfold Entry.valid at hvalid
  split at hvalid
  · -- `H = Wᵀ Sⱼ W`
    rename_i j W hver
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨hj, hcong⟩ := hvalid
    refine ⟨C.targets.getD j S, ?_, W.toMatrix *ᵥ (U⁻¹ *ᵥ v), ?_⟩
    · rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    · rw [qform_mulVec, ← Sym3.toMatrix_congr, hcong, hformM, hHN]
  · -- an `H`-value not represented by `T` modulo `p ^ k`
    rename_i w₀ w₁ w₂ p k hver
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨⟨hp, hk⟩, hpd⟩, hno⟩ := hvalid
    exfalso
    set w : Fin 3 → ℤ := ![w₀, w₁, w₂] with hw
    obtain ⟨z, hz⟩ := hsInt (U *ᵥ w)
    have hzv : qform T z = (s : ℤ) ^ 2 * e.form.eval w₀ w₁ w₂ := by
      have h : ((qform T z : ℤ) : ℚ) = (s : ℚ) ^ 2 * ((qform K (U *ᵥ w) : ℤ) : ℚ) := by
        rw [← qform_castQ, ← hz, qform_smul, hKq]
      rw [← hHq, ← hformM, Sym3.qform_toMatrix e.form] at h
      simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h
      exact_mod_cast h
    apply noRep_sound hno hp hk z s (hps p hp hpd)
    rw [hzv]; exact ⟨0, by ring⟩
  · -- a `T`-value not represented by `H` modulo `p ^ k`
    rename_i v₀ v₁ v₂ p k hver
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
    obtain ⟨⟨⟨hp, hk⟩, hpd⟩, hno⟩ := hvalid
    exfalso
    set u : Fin 3 → ℤ := ![v₀, v₁, v₂] with hu
    obtain ⟨z, hz⟩ := hsInt' u
    have hzv : qform K z = (s : ℤ) ^ 2 * S.eval v₀ v₁ v₂ := by
      have h := hKq z
      rw [← hz, mulVec_smul, mulVec_mulVec, hRR', one_mulVec, qform_smul, qform_castQ,
        hTdef, Sym3.qform_toMatrix S] at h
      simp only [hu, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at h
      exact_mod_cast h
    apply noRep_sound hno hp hk (U⁻¹ *ᵥ z) s (hps p hp hpd)
    rw [hformM, hHq, mulVec_mulVec, hUinv, one_mulVec, hzv]
    exact ⟨0, by ring⟩

end MathlibExt.NumberTheory.TernaryGenus
