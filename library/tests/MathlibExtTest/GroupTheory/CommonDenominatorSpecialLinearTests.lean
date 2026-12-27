/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.Squarefree
public import MathlibExt.GroupTheory.CommonDenominatorSpecialLinear

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

private theorem den_int_div_nat_dvd (m : ℤ) (k : ℕ) : ((m : ℚ) / (k : ℚ)).den ∣ k := by
  have h : (m : ℚ) / (k : ℚ) = Rat.divInt m (k : ℤ) := by
    rw [Rat.divInt_eq_div]
    simp
  rw [h]
  exact Int.ofNat_dvd.mp (Rat.den_dvd m k)

private def upperShear (q : ℚ) : SL(2, ℚ) :=
  ⟨!![1, q; 0, 1], by simp [Matrix.det_fin_two]⟩

private theorem upperShear_mul (q r : ℚ) : upperShear q * upperShear r = upperShear (q + r) := by
  ext i j
  change ((upperShear q).1 * (upperShear r).1) i j = (upperShear (q + r)).1 i j
  fin_cases i <;> fin_cases j <;> simp [upperShear, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem upperShear_inv (q : ℚ) : (upperShear q)⁻¹ = upperShear (-q) := by
  apply inv_eq_of_mul_eq_one_right
  rw [upperShear_mul, add_neg_cancel]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperShear]

private theorem upperShear_zpow (q : ℚ) (n : ℤ) :
    upperShear q ^ n = upperShear ((n : ℚ) * q) := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperShear]
  | succ k ih =>
    rw [zpow_add_one, ih, upperShear_mul]
    congr 1
    push_cast
    ring
  | pred k ih =>
    rw [zpow_sub_one, ih, upperShear_inv, upperShear_mul]
    congr 1
    push_cast
    ring

-- Concrete test: `Λ = ⟨!![1, 1/2; 0, 1]⟩ ≤ SL(2, ℚ)` satisfies the primewise bounds
-- (`b_2 = 1`, `b_p = 0` for `p ≠ 2`), so the theorem yields a common denominator,
-- and `D = 2` works while `D = 1` does not.
example :
    let Λ : Subgroup SL(2, ℚ) := Subgroup.zpowers (upperShear (1 / 2))
    (∃ D : ℕ, 0 < D ∧ ∀ A ∈ Λ, ∀ i j : Fin 2, ∃ z : ℤ, (D : ℚ) * A i j = z) ∧
    (∀ A ∈ Λ, ∀ i j : Fin 2, ∃ z : ℤ, (2 : ℚ) * A i j = z) ∧
    (¬ ∀ A ∈ Λ, ∀ i j : Fin 2, ∃ z : ℤ, (1 : ℚ) * A i j = z) := by
  dsimp only
  let g : SL(2, ℚ) := upperShear (1 / 2)
  let Λ : Subgroup SL(2, ℚ) := Subgroup.zpowers g
  have hfg : Λ.FG := by
    let g1 : Λ := ⟨1, Λ.one_mem⟩
    let gp : Λ := ⟨g, Subgroup.mem_zpowers g⟩
    let gn : Λ := ⟨g⁻¹, Λ.inv_mem (Subgroup.mem_zpowers g)⟩
    refine ⟨{g1, gp, gn}, eq_top_iff.mpr ?_⟩
    rintro ⟨_, n, rfl⟩ _
    induction n using Int.induction_on with
    | zero =>
      exact Subsemigroup.subset_closure (by simp [g1])
    | succ k ih =>
      have heq : (⟨g ^ ((k : ℤ) + 1), ⟨(k : ℤ) + 1, rfl⟩⟩ : Λ) =
          ⟨g ^ (k : ℤ), ⟨(k : ℤ), rfl⟩⟩ * gp := Subtype.ext (zpow_add_one g k)
      rw [heq]
      exact Subsemigroup.mul_mem _ (ih (Subsemigroup.mem_top _))
        (Subsemigroup.subset_closure (by simp [gp]))
    | pred k ih =>
      have heq : (⟨g ^ (-(k : ℤ) - 1), ⟨-(k : ℤ) - 1, rfl⟩⟩ : Λ) =
          ⟨g ^ (-(k : ℤ)), ⟨-(k : ℤ), rfl⟩⟩ * gn :=
        Subtype.ext (zpow_sub_one g (-(k : ℤ)))
      rw [heq]
      exact Subsemigroup.mul_mem _ (ih (Subsemigroup.mem_top _))
        (Subsemigroup.subset_closure (by simp [gn]))
  have hbound : ∀ p : ℕ, p.Prime →
      ∃ b : ℕ, ∀ A ∈ Λ, ∀ i j : Fin 2, ¬ p ^ (b + 1) ∣ (A i j).den := by
    intro p hp
    refine ⟨if p = 2 then 1 else 0, ?_⟩
    rintro _ ⟨n, rfl⟩ i j hdvd
    change p ^ ((if p = 2 then 1 else 0) + 1) ∣ ((upperShear (1 / 2) ^ n) i j).den at hdvd
    rw [upperShear_zpow] at hdvd
    fin_cases i <;> fin_cases j
    · simp [upperShear] at hdvd
      exact hp.ne_one hdvd
    · have hden_dvd : ((n : ℚ) * (1 / 2)).den ∣ 2 := by
        have h1 : (n : ℚ) * (1 / 2) = (n : ℚ) / (2 : ℕ) := by norm_num; ring
        rw [h1]
        exact den_int_div_nat_dvd n 2
      have hp_dvd : p ^ ((if p = 2 then 1 else 0) + 1) ∣ 2 := hdvd.trans hden_dvd
      by_cases hp2 : p = 2
      · subst hp2; norm_num at hp_dvd
      · simp [hp2] at hp_dvd
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd)
    · simp [upperShear] at hdvd
      exact hp.ne_one hdvd
    · simp [upperShear] at hdvd
      exact hp.ne_one hdvd
  have h2 : ∀ A ∈ Λ, ∀ i j : Fin 2, ∃ z : ℤ, (2 : ℚ) * A i j = z := by
    rintro _ ⟨n, rfl⟩ i j
    change ∃ z : ℤ, (2 : ℚ) * (upperShear (1 / 2) ^ n) i j = z
    rw [upperShear_zpow]
    fin_cases i <;> fin_cases j
    · exact ⟨2, by simp [upperShear]⟩
    · exact ⟨n, by simp [upperShear]; ring⟩
    · exact ⟨0, by simp [upperShear]⟩
    · exact ⟨2, by simp [upperShear]⟩
  refine ⟨exists_common_denominator_of_primewise_bounds Λ (by decide) hfg hbound, h2, ?_⟩
  intro h1
  obtain ⟨z, hz⟩ := h1 g (Subgroup.mem_zpowers _) 0 1
  simp [g, upperShear] at hz
  have h2z : (1 : ℤ) = 2 * z := by
    exact_mod_cast (by linarith : (1 : ℚ) = 2 * (z : ℚ))
  omega

-- Two-prime test in `SL(3, ℚ)`: `!![1, m/2, n/3; 0, 1, 0; 0, 0, 1]` for `m, n ∈ ℤ`.
private def e1213 (a b : ℚ) : SL(3, ℚ) :=
  ⟨!![1, a, b; 0, 1, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

private theorem e1213_mul (a b c d : ℚ) :
    e1213 a b * e1213 c d = e1213 (a + c) (b + d) := by
  ext i j
  change ((e1213 a b).1 * (e1213 c d).1) i j = (e1213 (a + c) (b + d)).1 i j
  fin_cases i <;> fin_cases j <;>
    simp [e1213, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private def e1213Hom : Multiplicative (ℤ × ℤ) →* SL(3, ℚ) where
  toFun p := e1213 ((p.toAdd.1 : ℚ) / 2) ((p.toAdd.2 : ℚ) / 3)
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e1213]
  map_mul' p q := by
    dsimp only [toAdd_mul, Prod.fst_add, Prod.snd_add]
    rw [e1213_mul]
    push_cast
    congr 1 <;> ring

private theorem e1213Hom_ofAdd (m n : ℤ) :
    e1213Hom (Multiplicative.ofAdd (m, n)) = e1213 ((m : ℚ) / 2) ((n : ℚ) / 3) := rfl

example :
    let Λ : Subgroup SL(3, ℚ) := e1213Hom.range
    (∃ D : ℕ, 0 < D ∧ ∀ A ∈ Λ, ∀ i j : Fin 3, ∃ z : ℤ, (D : ℚ) * A i j = z) ∧
    (¬ ∀ A ∈ Λ, ∀ i j : Fin 3, ∃ z : ℤ, (2 : ℚ) * A i j = z) ∧
    (¬ ∀ A ∈ Λ, ∀ i j : Fin 3, ∃ z : ℤ, (3 : ℚ) * A i j = z) := by
  dsimp only
  let Λ : Subgroup SL(3, ℚ) := e1213Hom.range
  have hfg : Λ.FG := by
    let s1 : Λ := ⟨e1213Hom (Multiplicative.ofAdd (0, 0)), ⟨_, rfl⟩⟩
    let s2 : Λ := ⟨e1213Hom (Multiplicative.ofAdd (1, 0)), ⟨_, rfl⟩⟩
    let s3 : Λ := ⟨e1213Hom (Multiplicative.ofAdd (-1, 0)), ⟨_, rfl⟩⟩
    let s4 : Λ := ⟨e1213Hom (Multiplicative.ofAdd (0, 1)), ⟨_, rfl⟩⟩
    let s5 : Λ := ⟨e1213Hom (Multiplicative.ofAdd (0, -1)), ⟨_, rfl⟩⟩
    let S : Finset Λ := {s1, s2, s3, s4, s5}
    refine ⟨S, eq_top_iff.mpr ?_⟩
    have hm : ∀ m : ℤ,
        (⟨e1213Hom (Multiplicative.ofAdd (m, 0)), ⟨_, rfl⟩⟩ : Λ) ∈
          Subsemigroup.closure (S : Set Λ) := by
      intro m
      induction m using Int.induction_on with
      | zero => exact Subsemigroup.subset_closure (by simp [S, s1])
      | succ k ih =>
        have heq : (⟨e1213Hom (Multiplicative.ofAdd ((k : ℤ) + 1, 0)), ⟨_, rfl⟩⟩ : Λ) =
            ⟨e1213Hom (Multiplicative.ofAdd ((k : ℤ), 0)), ⟨_, rfl⟩⟩ * s2 := by
          apply Subtype.ext; change _ = _ * _; rw [← map_mul]; rfl
        rw [heq]
        exact Subsemigroup.mul_mem _ ih (Subsemigroup.subset_closure (by simp [S, s2]))
      | pred k ih =>
        have heq : (⟨e1213Hom (Multiplicative.ofAdd (-(k : ℤ) - 1, 0)), ⟨_, rfl⟩⟩ : Λ) =
            ⟨e1213Hom (Multiplicative.ofAdd (-(k : ℤ), 0)), ⟨_, rfl⟩⟩ * s3 := by
          apply Subtype.ext; change _ = _ * _; rw [← map_mul]; rfl
        rw [heq]
        exact Subsemigroup.mul_mem _ ih (Subsemigroup.subset_closure (by simp [S, s3]))
    have hn : ∀ n : ℤ,
        (⟨e1213Hom (Multiplicative.ofAdd (0, n)), ⟨_, rfl⟩⟩ : Λ) ∈
          Subsemigroup.closure (S : Set Λ) := by
      intro n
      induction n using Int.induction_on with
      | zero => exact Subsemigroup.subset_closure (by simp [S, s1])
      | succ k ih =>
        have heq : (⟨e1213Hom (Multiplicative.ofAdd (0, (k : ℤ) + 1)), ⟨_, rfl⟩⟩ : Λ) =
            ⟨e1213Hom (Multiplicative.ofAdd (0, (k : ℤ))), ⟨_, rfl⟩⟩ * s4 := by
          apply Subtype.ext; change _ = _ * _; rw [← map_mul]; rfl
        rw [heq]
        exact Subsemigroup.mul_mem _ ih (Subsemigroup.subset_closure (by simp [S, s4]))
      | pred k ih =>
        have heq : (⟨e1213Hom (Multiplicative.ofAdd (0, -(k : ℤ) - 1)), ⟨_, rfl⟩⟩ : Λ) =
            ⟨e1213Hom (Multiplicative.ofAdd (0, -(k : ℤ))), ⟨_, rfl⟩⟩ * s5 := by
          apply Subtype.ext; change _ = _ * _; rw [← map_mul]; rfl
        rw [heq]
        exact Subsemigroup.mul_mem _ ih (Subsemigroup.subset_closure (by simp [S, s5]))
    rintro ⟨_, p, rfl⟩ _
    have heq : (⟨e1213Hom p, ⟨p, rfl⟩⟩ : Λ) =
        ⟨e1213Hom (Multiplicative.ofAdd (p.toAdd.1, 0)), ⟨_, rfl⟩⟩ *
        ⟨e1213Hom (Multiplicative.ofAdd (0, p.toAdd.2)), ⟨_, rfl⟩⟩ := by
      apply Subtype.ext
      change e1213Hom p = _ * _
      rw [← map_mul]
      congr 1
      apply Multiplicative.toAdd.injective
      ext <;> simp
    rw [heq]
    exact Subsemigroup.mul_mem _ (hm p.toAdd.1) (hn p.toAdd.2)
  have hbound : ∀ p : ℕ, p.Prime →
      ∃ b : ℕ, ∀ A ∈ Λ, ∀ i j : Fin 3, ¬ p ^ (b + 1) ∣ (A i j).den := by
    intro p hp
    refine ⟨if p = 2 ∨ p = 3 then 1 else 0, ?_⟩
    rintro _ ⟨p0, rfl⟩ i j hdvd
    change p ^ ((if p = 2 ∨ p = 3 then 1 else 0) + 1) ∣
      ((e1213Hom (Multiplicative.ofAdd (p0.toAdd.1, p0.toAdd.2))) i j).den at hdvd
    rw [e1213Hom_ofAdd] at hdvd
    fin_cases i <;> fin_cases j
    · simp [e1213] at hdvd
      exact hp.ne_one hdvd
    · have hden_dvd : ((p0.toAdd.1 : ℚ) / 2).den ∣ 2 := by
        simpa using den_int_div_nat_dvd p0.toAdd.1 2
      have hdvd' : p ^ ((if p = 2 ∨ p = 3 then 1 else 0) + 1) ∣
          ((p0.toAdd.1 : ℚ) / 2).den := by
        simpa [e1213] using hdvd
      have hp_dvd : p ^ ((if p = 2 ∨ p = 3 then 1 else 0) + 1) ∣ 2 := hdvd'.trans hden_dvd
      by_cases hp2 : p = 2
      · subst hp2; norm_num at hp_dvd
      · by_cases hp3 : p = 3
        · subst hp3; norm_num at hp_dvd
        · simp [hp2, hp3] at hp_dvd
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd)
    · have hden_dvd : ((p0.toAdd.2 : ℚ) / 3).den ∣ 3 := by
        simpa using den_int_div_nat_dvd p0.toAdd.2 3
      have hdvd' : p ^ ((if p = 2 ∨ p = 3 then 1 else 0) + 1) ∣
          ((p0.toAdd.2 : ℚ) / 3).den := by
        simpa [e1213] using hdvd
      have hp_dvd : p ^ ((if p = 2 ∨ p = 3 then 1 else 0) + 1) ∣ 3 := hdvd'.trans hden_dvd
      by_cases hp2 : p = 2
      · subst hp2; norm_num at hp_dvd
      · by_cases hp3 : p = 3
        · subst hp3; norm_num at hp_dvd
        · simp [hp2, hp3] at hp_dvd
          exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp_dvd)
    · simp [e1213] at hdvd
      exact hp.ne_one hdvd
    · simp [e1213] at hdvd
      exact hp.ne_one hdvd
    · simp [e1213] at hdvd
      exact hp.ne_one hdvd
    · simp [e1213] at hdvd
      exact hp.ne_one hdvd
    · simp [e1213] at hdvd
      exact hp.ne_one hdvd
    · simp [e1213] at hdvd
      exact hp.ne_one hdvd
  refine ⟨exists_common_denominator_of_primewise_bounds Λ (by decide) hfg hbound, ?_, ?_⟩
  · intro h2
    obtain ⟨z, hz⟩ := h2 (e1213Hom (Multiplicative.ofAdd (0, 1))) ⟨_, rfl⟩ 0 2
    rw [e1213Hom_ofAdd] at hz
    simp [e1213] at hz
    have h3z : (2 : ℤ) = 3 * z := by
      exact_mod_cast (by linarith : (2 : ℚ) = 3 * (z : ℚ))
    omega
  · intro h3
    obtain ⟨z, hz⟩ := h3 (e1213Hom (Multiplicative.ofAdd (1, 0))) ⟨_, rfl⟩ 0 1
    rw [e1213Hom_ofAdd] at hz
    simp [e1213] at hz
    have h2z : (3 : ℤ) = 2 * z := by
      exact_mod_cast (by linarith : (3 : ℚ) = 2 * (z : ℚ))
    omega

-- Sharpness of `Λ.FG`: the subgroup of upper shears with squarefree denominators satisfies
-- `b_p = 1` for every prime `p`, yet has no common denominator.
example :
    ∃ Λ : Subgroup SL(2, ℚ),
      (∀ p : ℕ, p.Prime → ∀ A ∈ Λ, ∀ i j : Fin 2, ¬ p ^ 2 ∣ (A i j).den) ∧
      ¬ ∃ D : ℕ, 0 < D ∧
        ∀ A ∈ Λ, ∀ i j : Fin 2, ∃ z : ℤ, (D : ℚ) * A i j = z := by
  let Λ : Subgroup SL(2, ℚ) :=
    { carrier := { A | ∃ q : ℚ, Squarefree q.den ∧ A = upperShear q }
      one_mem' := ⟨0, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear]⟩
      mul_mem' := by
        rintro _ _ ⟨q, hq, rfl⟩ ⟨r, hr, rfl⟩
        refine ⟨q + r, ?_, upperShear_mul q r⟩
        refine Squarefree.squarefree_of_dvd (Rat.add_den_dvd_lcm q r) ?_
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp_dvd
        have hsq : ∀ {n : ℕ}, Squarefree n → n ≠ 0 → (n.factorization p) ≤ 1 := by
          intro n hn hn0
          by_contra hgt
          push Not at hgt
          have hdvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr hgt
          exact hp.not_isUnit (hn p (by simpa [pow_two] using hdvd))
        have hlcm0 : q.den.lcm r.den ≠ 0 := Nat.lcm_ne_zero q.den_pos.ne' r.den_pos.ne'
        have hle : (q.den.lcm r.den).factorization p ≤ 1 := by
          rw [Nat.factorization_lcm q.den_pos.ne' r.den_pos.ne']
          exact max_le (hsq hq q.den_pos.ne') (hsq hr r.den_pos.ne')
        have hge : 2 ≤ (q.den.lcm r.den).factorization p :=
          (hp.pow_dvd_iff_le_factorization hlcm0).mp (by simpa [pow_two] using hp_dvd)
        omega
      inv_mem' := by
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨-q, by simpa [Rat.neg_den] using hq, upperShear_inv q⟩ }
  refine ⟨Λ, ?_, ?_⟩
  · rintro p hp _ ⟨q, hq, rfl⟩ i j hdvd
    fin_cases i <;> fin_cases j
    · simp [upperShear] at hdvd
      exact hp.ne_one hdvd
    · simp [upperShear] at hdvd
      exact hp.not_isUnit (hq p (by simpa [pow_two] using hdvd))
    · simp [upperShear] at hdvd
      exact hp.ne_one hdvd
    · simp [upperShear] at hdvd
      exact hp.ne_one hdvd
  · rintro ⟨D, hDpos, hD⟩
    obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (D + 1)
    have hmem : upperShear (1 / (p : ℚ)) ∈ Λ := by
      refine ⟨1 / (p : ℚ), ?_, rfl⟩
      have hden_dvd : (1 / (p : ℚ)).den ∣ p := by
        simpa using den_int_div_nat_dvd 1 p
      exact hp.squarefree.squarefree_of_dvd hden_dvd
    obtain ⟨z, hz⟩ := hD (upperShear (1 / (p : ℚ))) hmem 0 1
    simp [upperShear] at hz
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hDzQ : (D : ℚ) = (p : ℚ) * (z : ℚ) := by
      have := congrArg (fun x : ℚ => (p : ℚ) * x) hz
      have hcancel : (p : ℚ) * ((D : ℚ) * (p : ℚ)⁻¹) = (D : ℚ) := by
        rw [mul_comm (D : ℚ), ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
      linarith
    have hDz : (D : ℤ) = (p : ℤ) * z := by
      exact_mod_cast hDzQ
    have hp_dvd : p ∣ D := Int.ofNat_dvd.mp ⟨z, hDz⟩
    have hp_le : p ≤ D := Nat.le_of_dvd hDpos hp_dvd
    omega
