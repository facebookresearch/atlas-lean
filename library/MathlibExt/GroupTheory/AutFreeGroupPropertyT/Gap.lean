/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AutFreeGroupPropertyT.Local

/-!
# The Laplacian on vectors fixed by the signed permutations

For every rank from six on, a lower bound for the norm of the Laplacian of all transvections on
vectors fixed by the signed permutations.

## Main results

* `lap_ineq`: the inequality for the Laplacian.
* `exists_conj`: signed permutations permute the transvections by conjugation.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AutFreeGroupPropertyT

open NielsenGeneration
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### Conjugation of transvections -/

private theorem conj_transvection {h : MulAut (FreeGroup (Fin n))} {σ : Equiv.Perm (Fin n)}
    {ε : Fin n → ℤ} (hh : ∀ i, h (.of i) = .of (σ i) ^ ε i) {i j : Fin n} {a b a' b' : ℤ}
    (hab : (ε i = 1 ∧ a' = ε j * a ∧ b' = ε j * b) ∨
      (ε i = -1 ∧ a' = -(ε j * b) ∧ b' = -(ε j * a))) :
    h * transvection i j a b = transvection (σ i) (σ j) a' b' * h := by
  rcases eq_or_ne i j with rfl | hij
  · simp [transvection]
  apply MulEquiv.toMonoidHom_injective
  ext k
  change h (transvection i j a b (.of k)) = transvection (σ i) (σ j) a' b' (h (.of k))
  rcases eq_or_ne k i with rfl | hk
  · rw [transvection_self hij, hh, map_zpow, transvection_self (σ.injective.ne hij)]
    simp only [map_mul, map_zpow, hh]
    rcases hab with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
    · simp [h1, zpow_mul]
    · simp [h1, zpow_mul, mul_assoc]
  · rw [transvection_of_ne hk, hh, map_zpow, transvection_of_ne (σ.injective.ne hk)]

/-- **Conjugation by a signed permutation permutes the transvections.** For every signed permutation
`h` there are a permutation `σ` of the letters and permutations `π i j` of the four exponents such
that `h * transv i j e = transv (σ i) (σ j) (π i j e) * h` for all `i`, `j` and `e`. -/
theorem exists_conj {h : MulAut (FreeGroup (Fin n))} (hh : h ∈ signedPerm (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n), ∃ π : Fin n → Fin n → Equiv.Perm (Fin 4),
      ∀ i j e, h * transv i j e = transv (σ i) (σ j) (π i j e) * h := by
  obtain ⟨σ, ε, hσ⟩ := exists_perm_of_mem_signedPerm hh
  have key (i j : Fin n) : ∃ π : Equiv.Perm (Fin 4),
      ∀ e, h * transv i j e = transv (σ i) (σ j) (π e) * h := by
    rcases (hσ i).1 with hi | hi <;> rcases (hσ j).1 with hj | hj
    · exact ⟨1, fun e => conj_transvection (fun i => (hσ i).2)
        (.inl ⟨hi, by simp [hj], by simp [hj]⟩)⟩
    · refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3, fun e =>
        conj_transvection (fun i => (hσ i).2) (.inl ⟨hi, ?_⟩)⟩
      rw [hj]; revert e; decide
    · refine ⟨Equiv.swap 0 3 * Equiv.swap 1 2, fun e =>
        conj_transvection (fun i => (hσ i).2) (.inr ⟨hi, ?_⟩)⟩
      rw [hj]; revert e; decide
    · refine ⟨Equiv.swap 0 2 * Equiv.swap 1 3, fun e =>
        conj_transvection (fun i => (hσ i).2) (.inr ⟨hi, ?_⟩)⟩
      rw [hj]; revert e; decide
  choose π hπ using key
  exact ⟨σ, π, hπ⟩

/- The automorphism that permutes the generators. -/
private def permAut (σ : Equiv.Perm (Fin n)) : MulAut (FreeGroup (Fin n)) :=
  FreeGroup.freeGroupCongr σ

private theorem permAut_of (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    permAut σ (.of i) = .of (σ i) := by
  simp [permAut]

private theorem permAut_mem (σ : Equiv.Perm (Fin n)) : permAut σ ∈ signedPerm (Fin n) :=
  fun i => ⟨σ i, .inl (permAut_of σ i)⟩

private theorem permAut_conj (σ : Equiv.Perm (Fin n)) (i j : Fin n) (e : Fin 4) :
    permAut σ * transv i j e = transv (σ i) (σ j) e * permAut σ :=
  conj_transvection (ε := fun _ => 1) (fun i => by rw [permAut_of, zpow_one]) (.inl (by simp))

/-! ### Inner products of displacements -/

private theorem transv_self (i : Fin n) (e : Fin 4) : transv i i e = 1 := by
  simp [transv, transvection]

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : MulAut (FreeGroup (Fin n)) → E}

omit [InnerProductSpace ℝ E] in
private theorem disp_self (i : Fin n) : disp u i i = 0 := by simp [disp, transv_self]

omit [InnerProductSpace ℝ E] in
private theorem disp_comm (i j : Fin n) : disp u i j = disp u j i := add_comm _ _

private theorem IsOrbitMap.disp_perm (hu : IsOrbitMap u) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    disp u (σ i) (σ j) = ∑ e, (u (permAut σ * 1) - u (permAut σ * transv i j e)) +
      ∑ e, (u (permAut σ * 1) - u (permAut σ * transv j i e)) := by
  have h1 : u (permAut σ * 1) = u 1 := by
    rw [mul_one, ← one_mul (permAut σ), hu.mul_right _ _ (permAut_mem σ)]
  have h2 (i j : Fin n) (e : Fin 4) :
      u (permAut σ * transv i j e) = u (transv (σ i) (σ j) e) := by
    rw [permAut_conj, hu.mul_right _ _ (permAut_mem σ)]
  simp_rw [h1, h2]
  rfl

private theorem IsOrbitMap.inner_perm (hu : IsOrbitMap u) (σ : Equiv.Perm (Fin n))
    (i j k l : Fin n) :
    ⟪disp u (σ i) (σ j), disp u (σ k) (σ l)⟫_ℝ = ⟪disp u i j, disp u k l⟫_ℝ := by
  rw [hu.disp_perm, hu.disp_perm, disp, disp]
  simp only [inner_add_left, inner_add_right, sum_inner, inner_sum, inner_sub_left,
    inner_sub_right, hu.inner_mul_left]

private theorem IsOrbitMap.inner_perm_one (hu : IsOrbitMap u) (σ : Equiv.Perm (Fin n))
    (i j : Fin n) :
    ⟪disp u (σ i) (σ j), u 1⟫_ℝ = ⟪disp u i j, u 1⟫_ℝ := by
  have h1 : u 1 = u (permAut σ * 1) := by
    rw [mul_one, ← one_mul (permAut σ), hu.mul_right _ _ (permAut_mem σ)]
  rw [h1, hu.disp_perm, disp]
  simp only [inner_add_left, sum_inner, inner_sub_left, hu.inner_mul_left]
  rw [← h1]

/- A sum over the letters of a function that is constant outside a finite set. -/
private theorem sum_except (s : Finset (Fin n)) {g : Fin n → ℝ} {c : ℝ} (h : ∀ k, k ∉ s → g k = c) :
    ∑ k, g k = ∑ k ∈ s, g k + (n - s.card : ℝ) * c := by
  have h' : ∑ k ∈ sᶜ, g k = (n - s.card : ℝ) * c := by
    rw [Finset.sum_congr rfl fun k hk => h k (Finset.mem_compl.mp hk), Finset.sum_const,
      Finset.card_compl, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by simpa using s.card_le_univ)]
  rw [← Finset.sum_add_sum_compl s, h']

/- The inner product of the displacement of the first two letters with the vector itself. -/
private noncomputable def ipOne (u : MulAut (FreeGroup (Fin n)) → E) (hn : 6 ≤ n) : ℝ :=
  ⟪disp u ⟨0, by omega⟩ ⟨1, by omega⟩, u 1⟫_ℝ

/- The inner product of a displacement with itself. -/
private noncomputable def ipSame (u : MulAut (FreeGroup (Fin n)) → E) (hn : 6 ≤ n) : ℝ :=
  ⟪disp u ⟨0, by omega⟩ ⟨1, by omega⟩, disp u ⟨0, by omega⟩ ⟨1, by omega⟩⟫_ℝ

/- The inner product of displacements of two pairs of letters with one common letter. -/
private noncomputable def ipAdj (u : MulAut (FreeGroup (Fin n)) → E) (hn : 6 ≤ n) : ℝ :=
  ⟪disp u ⟨0, by omega⟩ ⟨1, by omega⟩, disp u ⟨0, by omega⟩ ⟨2, by omega⟩⟫_ℝ

/- The inner product of displacements of two disjoint pairs of letters. -/
private noncomputable def ipDisj (u : MulAut (FreeGroup (Fin n)) → E) (hn : 6 ≤ n) : ℝ :=
  ⟪disp u ⟨0, by omega⟩ ⟨1, by omega⟩, disp u ⟨2, by omega⟩ ⟨3, by omega⟩⟫_ℝ

variable (hu : IsOrbitMap u) (hn : 6 ≤ n)
include hu hn

/- The inner products of displacements depend only on the coincidences between the letters. -/
private theorem inner_types {i j k l : Fin n} (hij : i ≠ j) :
    ⟪disp u i j, u 1⟫_ℝ = ipOne u hn ∧
    ⟪disp u i j, disp u i j⟫_ℝ =
      ipSame u hn ∧
    (i ≠ k → j ≠ k → ⟪disp u i j, disp u i k⟫_ℝ =
      ipAdj u hn) ∧
    (i ≠ k → j ≠ k → i ≠ l → j ≠ l → k ≠ l → ⟪disp u i j, disp u k l⟫_ℝ =
      ipDisj u hn) := by
  have h2 : ∃ σ : Equiv.Perm (Fin n), σ ⟨0, by omega⟩ = i ∧ σ ⟨1, by omega⟩ = j := by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (![⟨0, by omega⟩, ⟨1, by omega⟩] : Fin 2 → Fin n) ![i, j]
      (by intro a b; fin_cases a <;> fin_cases b <;> simp)
      (by intro a b; fin_cases a <;> fin_cases b <;> simp [hij, hij.symm])
    exact ⟨σ, hσ 0, hσ 1⟩
  obtain ⟨σ, hi, hj⟩ := h2
  refine ⟨by rw [← hi, ← hj, hu.inner_perm_one, ipOne], by rw [← hi, ← hj, hu.inner_perm, ipSame],
    ?_, ?_⟩
  · intro hik hjk
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] : Fin 3 → Fin n) ![i, j, k]
      (by intro a b; fin_cases a <;> fin_cases b <;> simp)
      (by
        intro a b
        fin_cases a <;> fin_cases b <;> simp [hij, hij.symm, hik, hik.symm, hjk, hjk.symm])
    have h0 : σ ⟨0, by omega⟩ = i := hσ 0
    have h1 : σ ⟨1, by omega⟩ = j := hσ 1
    have h2 : σ ⟨2, by omega⟩ = k := hσ 2
    rw [← h0, ← h1, ← h2, hu.inner_perm, ipAdj]
  · intro hik hjk hil hjl hkl
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] : Fin 4 → Fin n) ![i, j, k, l]
      (by intro a b; fin_cases a <;> fin_cases b <;> simp)
      (by
        intro a b
        fin_cases a <;> fin_cases b <;>
          simp [hij, hij.symm, hik, hik.symm, hjk, hjk.symm, hil, hil.symm, hjl, hjl.symm, hkl,
            hkl.symm])
    have h0 : σ ⟨0, by omega⟩ = i := hσ 0
    have h1 : σ ⟨1, by omega⟩ = j := hσ 1
    have h2 : σ ⟨2, by omega⟩ = k := hσ 2
    have h3 : σ ⟨3, by omega⟩ = l := hσ 3
    rw [← h0, ← h1, ← h2, ← h3, hu.inner_perm, ipDisj]

/- The sum of the inner products of a displacement with all displacements that share its first
letter. -/
private theorem sum_adjacent {i j : Fin n} (hij : i ≠ j) :
    ∑ l, ⟪disp u i j, disp u i l⟫_ℝ =
      ipSame u hn +
        (n - 2) * ipAdj u hn := by
  have h := inner_types hu hn hij (k := i) (l := i)
  rw [sum_except {i, j} fun l hl => ((inner_types hu hn hij (k := l) (l := l)).2.2.1
    (fun e => hl (by simp [e])) (fun e => hl (by simp [e]))), Finset.sum_pair hij, disp_self,
    inner_zero_right, zero_add, h.2.1, Finset.card_pair hij]
  norm_num

/- The sum of the inner products of a displacement with all displacements. -/
private theorem sum_inner_disp {i j : Fin n} (hij : i ≠ j) :
    ∑ k, ∑ l, ⟪disp u i j, disp u k l⟫_ℝ =
      2 * (ipSame u hn +
        (n - 2) * ipAdj u hn) +
      (n - 2) * (2 *
        ipAdj u hn + (n - 3) *
          ipDisj u hn) := by
  have h1 : ∑ l, ⟪disp u i j, disp u j l⟫_ℝ = ipSame u hn + (n - 2) * ipAdj u hn := by
    rw [disp_comm i j]; exact sum_adjacent hu hn hij.symm
  have h2 (k : Fin n) (hk : k ∉ ({i, j} : Finset (Fin n))) :
      ∑ l, ⟪disp u i j, disp u k l⟫_ℝ = 2 *
        ipAdj u hn + (n - 3) *
          ipDisj u hn := by
    have hik : i ≠ k := fun e => hk (by simp [e])
    have hjk : j ≠ k := fun e => hk (by simp [e])
    have k1 := (inner_types hu hn hij (k := k) (l := k)).2.2.1 hik hjk
    have k2 := (inner_types hu hn hij.symm (k := k) (l := k)).2.2.1 hjk hik
    have hc : ({i, j, k} : Finset (Fin n)).card = 3 := Finset.card_eq_three.mpr
      ⟨i, j, k, hij, hik, hjk, rfl⟩
    rw [sum_except {i, j, k} fun l hl => ((inner_types hu hn hij (k := k) (l := l)).2.2.2 hik hjk
      (fun e => hl (by simp [e])) (fun e => hl (by simp [e])) (fun e => hl (by simp [e]))),
      Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk, disp_self, inner_zero_right,
      disp_comm k i, disp_comm k j, k1, disp_comm i j, k2, hc]
    push_cast
    ring
  rw [sum_except {i, j} h2, Finset.sum_pair hij, sum_adjacent hu hn hij, h1,
    Finset.card_pair hij]
  push_cast
  ring

omit hu hn in
/-- The Laplacian of all transvections, applied to the vector of the orbit map: the sum of
`u 1 - u (transv i j e)` over all letters `i`, `j` and all `e`. -/
noncomputable def lap (u : MulAut (FreeGroup (Fin n)) → E) : E :=
  ∑ i, ∑ j, ∑ e, (u 1 - u (transv i j e))

omit hu hn in
private theorem sum_disp : ∑ i, ∑ j, disp u i j = (2 : ℝ) • lap u := by
  simp only [disp, Finset.sum_add_distrib]
  rw [two_smul, lap]
  congr 1
  exact Finset.sum_comm

/-- **The Laplacian on vectors fixed by the signed permutations.** Let `n ≥ 6` and let `u` be an
orbit map. The inner product of `lap u` with `u 1` is at most `16` times the inner product of
`lap u` with itself. -/
theorem lap_ineq : ⟪lap u, u 1⟫_ℝ ≤ 16 * ⟪lap u, lap u⟫_ℝ := by
  have hN : (6 : ℝ) ≤ n := by exact_mod_cast hn
  have hD : 0 ≤ ipOne u hn := by
    rw [ipOne, (inner_disps hu hn).1]
    linarith [hu.kk_le (cg n 1), show cls u 1 = kk u (cg n 1) from rfl]
  have hC : 0 ≤ ipDisj u hn := local_nonneg hu hn
  have hloc : ipOne u hn ≤ 64 * ipAdj u hn + 96 * ipDisj u hn := local_ineq hu hn
  have s1 : ∑ i, ∑ j, ⟪disp u i j, u 1⟫_ℝ =
      n * ((n - 1) * ipOne u hn) := by
    have h (i : Fin n) : ∑ j, ⟪disp u i j, u 1⟫_ℝ =
        (n - 1) * ipOne u hn := by
      rw [sum_except {i} fun j hj => (inner_types hu hn (i := i) (j := j) (k := i) (l := i)
        (fun e => hj (by simp [e]))).1, Finset.sum_singleton, disp_self, inner_zero_left, zero_add]
      simp
    rw [Finset.sum_congr rfl fun i _ => h i]
    simp
  have s2 : ⟪∑ i, ∑ j, disp u i j, ∑ i, ∑ j, disp u i j⟫_ℝ = n * ((n - 1) *
      (2 * (ipSame u hn + (n - 2) * ipAdj u hn) +
        (n - 2) * (2 * ipAdj u hn + (n - 3) * ipDisj u hn))) := by
    have h (i : Fin n) : ∑ j, ∑ k, ∑ l, ⟪disp u i j, disp u k l⟫_ℝ = (n - 1) *
        (2 * (ipSame u hn + (n - 2) * ipAdj u hn) +
        (n - 2) * (2 * ipAdj u hn + (n - 3) * ipDisj u hn)) := by
      rw [sum_except {i} fun j hj => sum_inner_disp hu hn (i := i) (j := j)
        (fun e => hj (by simp [e])), Finset.sum_singleton, disp_self]
      simp only [inner_zero_left, Finset.sum_const_zero, zero_add, Finset.card_singleton,
        Nat.cast_one]
    have e : ⟪∑ i, ∑ j, disp u i j, ∑ i, ∑ j, disp u i j⟫_ℝ =
        ∑ i, ∑ j, ∑ k, ∑ l, ⟪disp u i j, disp u k l⟫_ℝ := by
      simp only [sum_inner]
      simp only [inner_sum]
    rw [e, Finset.sum_congr rfl fun i _ => h i]
    simp
  have s3 : 0 ≤ (n - 1 : ℝ) *
      (ipSame u hn +
        (n - 2) * ipAdj u hn) := by
    have h0 := real_inner_self_nonneg (x := ∑ j, disp u ⟨0, by omega⟩ j)
    have e : ⟪∑ j, disp u ⟨0, by omega⟩ j, ∑ j, disp u ⟨0, by omega⟩ j⟫_ℝ =
        ∑ j, ∑ l, ⟪disp u ⟨0, by omega⟩ j, disp u ⟨0, by omega⟩ l⟫_ℝ := by
      simp only [sum_inner]
      simp only [inner_sum]
    rw [e, sum_except {⟨0, by omega⟩} fun j hj => sum_adjacent hu hn (i := ⟨0, by omega⟩) (j := j)
      (fun e => hj (by simp [e])), Finset.sum_singleton, disp_self] at h0
    simpa using h0
  have e1 : 2 * ⟪lap u, u 1⟫_ℝ = ∑ i, ∑ j, ⟪disp u i j, u 1⟫_ℝ := by
    rw [← real_inner_smul_left, ← sum_disp]
    simp only [sum_inner]
  have e2 : 4 * ⟪lap u, lap u⟫_ℝ = ⟪∑ i, ∑ j, disp u i j, ∑ i, ∑ j, disp u i j⟫_ℝ := by
    rw [sum_disp, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [s1] at e1
  rw [s2] at e2
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have h3 := nonneg_of_mul_nonneg_right s3 hn1
  have h4 : ipOne u hn ≤ 32 * (2 * ipAdj u hn + (n - 3) * ipDisj u hn) := by nlinarith
  have hW : ipOne u hn ≤ 8 * (2 * (ipSame u hn + (n - 2) * ipAdj u hn) +
      (n - 2) * (2 * ipAdj u hn + (n - 3) * ipDisj u hn)) := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hW (mul_nonneg (by linarith : (0 : ℝ) ≤ n) hn1.le)
  linarith

end

end MathlibExt.GroupTheory.AutFreeGroupPropertyT
