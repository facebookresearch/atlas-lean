/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TotientIncreasingSetErdosProblem49.Cofactors
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshShortInterval

/-!
# Increasing totient chains with intermediate cofactors
-/

@[expose] public section

open Finset Real

namespace MathlibExt.NumberTheory.TotientChains

private theorem short_primes {x Y U : ℕ} (hU : 10 ≤ U) (hY : U ^ 4 ≤ Y) :
    (((Ioc x (x + Y)).filter Nat.Prime).card : ℝ) ≤ 2 * Y / Real.log U := by
  have hu : (10 : ℝ) ≤ U := by exact_mod_cast hU
  have hy : (U : ℝ) ^ 4 ≤ Y := by exact_mod_cast hY
  have hu1 : (1 : ℝ) < U := by linarith
  have hY1 : (1 : ℝ) < Y := lt_of_lt_of_le (one_lt_pow₀ hu1 (by decide : 4 ≠ 0)) hy
  have hy0 : (0 : ℝ) < Y := by linarith
  let t := Real.sqrt Y
  have htsq : t ^ 2 = Y := Real.sq_sqrt hy0.le
  have ht : 1 < t := by nlinarith [show 0 ≤ t from Real.sqrt_nonneg _]
  have h := Nat.brun_titchmarsh_short_interval (X := x+Y) (Y := Y) (k := 1) (l := 1)
    (u := t) (by omega) (by simp) le_rfl hU (by simp [t]) ht
  rw [Nat.primeCountingMod_diff, Nat.add_sub_cancel, Nat.totient_one, Nat.cast_one, one_mul,
    htsq] at h
  simp only [Nat.mod_one, and_true] at h
  have hlt : 0 < Real.log t := Real.log_pos ht
  have hlu : 0 < Real.log U := Real.log_pos hu1
  have hsmall : (U : ℝ) ^ 2 / (4 * Y) ≤ 1 / Real.log U := by
    rw [div_le_div_iff₀ (by positivity) hlu]
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < U)
    have h3 : (U : ℝ) ^ 3 ≤ (U : ℝ) ^ 4 := pow_le_pow_right₀ hu1.le (by decide)
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (U : ℝ))]
  apply le_of_mul_le_mul_left _ (div_pos hlt hy0)
  refine h.trans ?_
  calc Real.log t * (1 / Real.log U + (U : ℝ) ^ 2 / (4 * Y)) ≤
        Real.log t * (1 / Real.log U + 1 / Real.log U) := by gcongr
    _ = Real.log t / Y * (2 * Y / Real.log U) := by field_simp; ring

private abbrev cof (n : ℕ) := n / largestPrimeFactor n

private theorem one_cofactor {u U m : ℕ} (hU : 10 ≤ U) (hlog : Real.log u ≤ 20 * Real.log U)
    (hu : 1 < u) (hm : 1 ≤ m) (hmU : m ≤ U) (B : Finset ℕ)
    (hB : ∀ n ∈ B, u < n ∧ cof n = m) (hW : ∀ n ∈ B, ∀ k ∈ B, n ≤ k + U ^ 5) :
    (B.card : ℝ) ≤ (80 * (U : ℝ) ^ 5 / Real.log u) * (1 / m) := by
  have hlu := Real.log_pos (show (1 : ℝ) < u by exact_mod_cast hu)
  have hlU := Real.log_pos (show (1 : ℝ) < U by exact_mod_cast (by omega : 1 < U))
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero]; positivity
  obtain ⟨k,hk,hkmin⟩ := exists_min_image B id hne
  have eqn (n : ℕ) (hn : n ∈ B) : largestPrimeFactor n * m = n := by
    obtain ⟨hn',he⟩ := hB n hn
    rw [mul_comm, ← he]; exact div_largestPrimeFactor_mul (by omega)
  let x := largestPrimeFactor k - 1
  let Y := U ^ 5 / m + 1
  have hY : U ^ 4 ≤ Y := by
    refine le_trans ((Nat.le_div_iff_mul_le hm).mpr ?_) (Nat.le_succ _)
    calc U ^ 4 * m ≤ U ^ 4 * U := by gcongr
      _ = U ^ 5 := by ring
  have hcard : B.card ≤ ((Ioc x (x + Y)).filter Nat.Prime).card := by
    apply card_le_card_of_injOn largestPrimeFactor
    · intro n hn
      have hn2 : 2 ≤ n := by have := (hB n hn).1; omega
      have hp := Nat.prime_of_mem_primeFactors (largestPrimeFactor_mem hn2)
      have hle : largestPrimeFactor k ≤ largestPrimeFactor n := by
        apply Nat.le_of_mul_le_mul_right _ hm
        rw [eqn k hk, eqn n hn]; exact hkmin n hn
      have hgap : largestPrimeFactor n - largestPrimeFactor k ≤ U ^ 5 / m := by
        rw [Nat.le_div_iff_mul_le hm, Nat.sub_mul, eqn n hn, eqn k hk]
        exact Nat.sub_le_iff_le_add'.mpr (hW n hn k hk)
      refine mem_filter.mpr ⟨mem_Ioc.mpr ?_,hp⟩
      have := hp.pos
      unfold x Y
      omega
    · intro n hn n' hn' he
      rw [← eqn n hn, ← eqn n' hn', he]
  have hb : (Y : ℝ) * m ≤ 2 * (U : ℝ) ^ 5 := by
    have hu5 : U ≤ U ^ 5 := by simpa using
      (pow_le_pow_right₀ (by omega : 1 ≤ U) (by decide : 1 ≤ 5))
    have hb' : Y * m ≤ 2 * U ^ 5 := by
      unfold Y; rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self (U ^ 5) m; omega
    exact_mod_cast hb'
  refine (Nat.cast_le.mpr hcard).trans ((short_primes hU hY).trans ?_)
  rw [div_mul_div_comm, div_le_div_iff₀ hlU (by positivity)]
  calc 2 * (Y : ℝ) * (Real.log u * m) = 2 * (Y * (m : ℝ)) * Real.log u := by ring
    _ ≤ 2 * (2 * (U : ℝ) ^ 5) * (20 * Real.log U) := by gcongr
    _ = _ := by ring

private theorem ratio_le {u U n n' m m' : ℕ}
    (hu : (U ^ 6 + U + U ^ 5) * U ^ 2 < u) (hn : u < n)
    (hW : n ≤ n' + U ^ 5) (hV : n'.totient ≤ n.totient + U ^ 6)
    (hm : m ≤ U) (hm' : m' ≤ U)
    (he : m.totient * n = (n.totient + m.totient) * m)
    (he' : m'.totient * n' = (n'.totient + m'.totient) * m') :
    m'.totient * m ≤ m.totient * m' := by
  by_contra! h
  have ht : m'.totient ≤ m' := Nat.totient_le _
  have h1 : m'.totient * m * n ≤ (n.totient + U ^ 6 + U + U ^ 5) * (m * m') := by
    calc m'.totient * m * n ≤ m'.totient * m * (n' + U ^ 5) := by gcongr
      _ = (m'.totient * n') * m + m'.totient * m * U ^ 5 := by ring
      _ = (n'.totient + m'.totient) * m' * m + m'.totient * m * U ^ 5 := by rw [he']
      _ ≤ (n.totient + U ^ 6 + U) * m' * m + m' * m * U ^ 5 := by
        have := ht.trans hm'; gcongr
      _ = _ := by ring
  have h2 : n.totient * (m * m') + n ≤ m'.totient * m * n := by
    calc n.totient * (m * m') + n ≤ (n.totient + m.totient) * m * m' + n := by
          rw [← mul_assoc n.totient]; gcongr; omega
      _ = (m.totient * m' + 1) * n := by rw [← he]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ h
  have h3 : (U ^ 6 + U + U ^ 5) * (m * m') < n := by
    refine lt_of_le_of_lt ?_ (hu.trans hn)
    rw [sq]; gcongr
  linarith

private theorem totient_line {u U n : ℕ} (hu : U * U < u) (hn : u < n) (hm : cof n ≤ U) :
    (cof n).totient * n = (n.totient + (cof n).totient) * cof n := by
  have hn2 : 2 ≤ n := by omega
  have he : cof n * largestPrimeFactor n = n := div_largestPrimeFactor_mul hn2
  have hp : cof n < largestPrimeFactor n := by
    by_contra! h
    have := Nat.mul_le_mul hm (h.trans hm); omega
  have hp1 := (Nat.prime_of_mem_primeFactors (largestPrimeFactor_mem hn2)).one_lt
  have ht : n.totient = (cof n).totient * (largestPrimeFactor n - 1) :=
    totient_eq_of_div_largestPrimeFactor_lt hn2 hp
  rw [ht, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_one_add_one (by omega)]
  calc (cof n).totient * n = (cof n).totient * (cof n * largestPrimeFactor n) := by rw [he]
    _ = _ := by ring

private theorem medium_cell {u U M : ℕ} {δ : ℝ} (hU : 10 ≤ U) (hu : 1 < u)
    (hu2 : U * U < u) (hu3 : (U ^ 6 + U + U ^ 5) * U ^ 2 < u)
    (hlog : Real.log u ≤ 20 * Real.log U)
    (hsmall : ∀ F : Finset ℕ, (∀ m ∈ F, M < m) →
      (∀ m ∈ F, ∀ k ∈ F, m.primeFactors = k.primeFactors) → ∑ m ∈ F, (1 : ℝ) / m ≤ δ)
    (B : Finset ℕ) (hB : ∀ n ∈ B, u < n ∧ M < cof n ∧ cof n ≤ U)
    (hgap : ∀ n ∈ B, ∀ k ∈ B, n ≤ k + U ^ 5 ∧ k.totient ≤ n.totient + U ^ 6) :
    (B.card : ℝ) ≤ (80 * (U : ℝ) ^ 5 / Real.log u) * δ := by
  have hle (n) (hn : n ∈ B) (k) (hk : k ∈ B) :
      (cof k).totient * cof n ≤ (cof n).totient * cof k := by
    obtain ⟨hn1,_,hnU⟩ := hB n hn
    obtain ⟨hk1,_,hkU⟩ := hB k hk
    exact ratio_le hu3 hn1 (hgap n hn k hk).1 (hgap n hn k hk).2 hnU hkU
      (totient_line hu2 hn1 hnU) (totient_line hu2 hk1 hkU)
  have hm (m) (h : m ∈ B.image cof) : M < m ∧ m ≤ U := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h; exact (hB n hn).2
  have hsum : ∑ m ∈ B.image cof, (1 : ℝ) / m ≤ δ := by
    apply hsmall _ (fun m h => (hm m h).1)
    intro m hm' k hk
    have hm0 := (hm m hm').1
    have hk0 := (hm k hk).1
    apply primeFactors_eq_of_totient_div_eq (by omega) (by omega)
    rw [div_eq_div_iff (by exact_mod_cast (show m ≠ 0 by omega))
      (by exact_mod_cast (show k ≠ 0 by omega))]
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm'
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact_mod_cast le_antisymm (hle j hj n hn) (hle n hn j hj)
  have hlu := Real.log_pos (show (1 : ℝ) < u by exact_mod_cast hu)
  rw [card_eq_sum_card_image cof B, Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤
    80 * (U : ℝ) ^ 5 / Real.log u))
  rw [mul_sum]
  apply sum_le_sum
  intro m h
  obtain ⟨hm1,hmU⟩ := hm m h
  apply one_cofactor hU hlog hu (by omega) hmU
  · intro n hn; exact ⟨(hB n (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
  · intro n hn k hk; exact (hgap n (mem_filter.mp hn).1 k (mem_filter.mp hk).1).1

private def cellIndex (u U n : ℕ) := ((n - u) * U + n.totient) / U ^ 6

private theorem cell_gap {u U n k : ℕ} (hU : 10 ≤ U) (hn : u < n) (hk : u < k)
    (he : cellIndex u U n = cellIndex u U k) (h : n ≤ k) (hφ : n.totient ≤ k.totient) :
    k ≤ n + U ^ 5 ∧ k.totient ≤ n.totient + U ^ 6 := by
  have hgap := Nat.lt_div_mul_add (a := (k - u) * U + k.totient) (show 0 < U ^ 6 by positivity)
  unfold cellIndex at he
  rw [← he] at hgap
  have hb := Nat.div_mul_le_self ((n - u) * U + n.totient) (U ^ 6)
  have h1 := Nat.mul_le_mul_right U (Nat.sub_le_sub_right h u)
  refine ⟨?_, by omega⟩
  have hh : (k - u) * U ≤ (n - u + U ^ 5) * U := by
    rw [Nat.add_mul, ← pow_succ, show 5 + 1 = (6 : ℕ) by rfl]; omega
  have := Nat.le_of_mul_le_mul_right hh (by omega : 0 < U)
  omega

private theorem root_exists (u : ℕ) : ∃ U : ℕ, U ^ 10 ≤ u ∧ u < (U + 1) ^ 10 := by
  have h : ∃ a : ℕ, u < a ^ 10 := by
    refine ⟨u + 1, lt_of_lt_of_le (lt_add_one _) ?_⟩
    simpa using pow_le_pow_right₀ (show 1 ≤ u + 1 by omega) (by decide : 1 ≤ 10)
  have hh := Nat.find_spec h
  have hp : Nat.find h ≠ 0 := by intro he; rw [he] at hh; simp at hh
  refine ⟨Nat.find h - 1, le_of_not_gt (Nat.find_min h (by omega)), ?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]

private theorem card_indices {u U : ℕ} {η : ℝ} (hU : 10 ≤ U) (hu : U ^ 10 ≤ u)
    (hη : 0 < η) (hη1 : η ≤ 1) (hηU : 1 ≤ η * U) {A : Finset ℕ}
    (hA : A ⊆ Ioc u (u + ⌈η * u⌉₊)) :
    ((A.image (cellIndex u U)).card : ℝ) * (U : ℝ) ^ 5 ≤ 5 * (η * u) := by
  let H := ⌈η * u⌉₊
  let J := (H * U + 2 * u) / U ^ 6
  have hH : H ≤ u := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hη1)
  have hcard : (A.image (cellIndex u U)).card ≤ J + 1 := by
    rw [← card_range (J + 1)]
    apply card_le_card
    intro i hi
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hi
    obtain ⟨hn1,hn2⟩ := mem_Ioc.mp (hA hn)
    have hnH : n ≤ u + H := hn2
    have := Nat.totient_le n
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.add_le_add (Nat.mul_le_mul_right U (by omega : n-u ≤ H)) (by omega : n.totient ≤ 2*u))))
  have h6 : U ^ 6 ≤ u :=
    (pow_le_pow_right₀ (by omega : 1 ≤ U) (by decide : 6 ≤ 10)).trans hu
  have huU : U ≤ u := by
    apply le_trans _ h6
    simpa using pow_le_pow_right₀ (by omega : 1 ≤ U) (by decide : 1 ≤ 6)
  have hb : (A.image (cellIndex u U)).card * U ^ 6 ≤ H * U + 3 * u := by
    apply (Nat.mul_le_mul_right _ hcard).trans
    rw [Nat.add_mul, one_mul]
    have hJ : J * U ^ 6 ≤ H * U + 2 * u := Nat.div_mul_le_self _ _
    omega
  have hb' : ((A.image (cellIndex u U)).card : ℝ) * (U : ℝ) ^ 6 ≤ H * (U : ℝ) + 3 * u := by
    exact_mod_cast hb
  have hh : (H : ℝ) < η * u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hUu : (U : ℝ) ≤ u := by exact_mod_cast huU
  apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < U)
  linarith [mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (α := ℝ) U),
    mul_le_mul_of_nonneg_right hηU (Nat.cast_nonneg (α := ℝ) u)]

private theorem root_estimates {u U : ℕ} (hU : 10 ≤ U) (hu : U ^ 10 ≤ u)
    (hupper : u < (U + 1) ^ 10) :
    1 < u ∧ U * U < u ∧ (U ^ 6 + U + U ^ 5) * U ^ 2 < u ∧
    Real.log u ≤ 20 * Real.log U := by
  have h1 : 1 ≤ U := by omega
  have h2 : 1 < U := by omega
  have h3 : 1 < u := (one_lt_pow₀ h2 (by decide : 10 ≠ 0)).trans_le hu
  have h4 : U * U < u := by
    rw [← sq]; exact (pow_lt_pow_right₀ h2 (by decide : 2 < 10)).trans_le hu
  refine ⟨h3,h4,?_,?_⟩
  · have h5 : U ^ 5 ≤ U ^ 6 := pow_le_pow_right₀ h1 (by decide)
    have h6 : U ≤ U ^ 6 := by simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 6)
    calc (U ^ 6 + U + U ^ 5) * U ^ 2 ≤ (3 * U ^ 6) * U ^ 2 := by gcongr; omega
      _ = 3 * U ^ 8 := by ring
      _ < U ^ 2 * U ^ 8 := Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
      _ = U ^ 10 := by ring
      _ ≤ u := hu
  · have hub : u ≤ U ^ 20 := by
      calc u ≤ (U + 1) ^ 10 := hupper.le
        _ ≤ (U ^ 2) ^ 10 := Nat.pow_le_pow_left (by nlinarith) _
        _ = U ^ 20 := by ring
    have h := Real.log_le_log (by positivity : (0 : ℝ) < u)
      (show (u : ℝ) ≤ (U : ℝ) ^ 20 by exact_mod_cast hub)
    rw [Real.log_pow] at h; norm_num at h; exact h

/-- For `ε > 0` there is `M` such that for each `0 < η ≤ 1` and all large `u`, every
`A ⊆ (u, u + ⌈η u⌉]` with `φ` strictly increasing and cofactors `M < n / P⁺(n) ≤ T`,
where `T^10 ≤ u`, satisfies `|A| ≤ ε η u / log u`. -/
theorem medium_cofactors (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u →
      ∀ T : ℕ, T ^ 10 ≤ u → ∀ A : Finset ℕ, A ⊆ Finset.Ioc u (u + ⌈η * u⌉₊) →
        (∀ n ∈ A, M < n / largestPrimeFactor n ∧ n / largestPrimeFactor n ≤ T) →
        StrictMonoOn Nat.totient (A : Set ℕ) →
          (A.card : ℝ) ≤ ε * (η * u) / Real.log u := by
  obtain ⟨M,hM⟩ := small_sum_inv (ε / 400) (by positivity)
  refine ⟨M, fun η hη hη1 => ⟨(max 10 ⌈1 / η⌉₊) ^ 10, ?_⟩⟩
  intro u hu T hT A hA hm hmono
  obtain ⟨U,huU,hupper⟩ := root_exists u
  have hroot (x : ℕ) (hx : x ^ 10 ≤ u) : x ≤ U := by
    by_contra! h
    exact hupper.not_ge ((Nat.pow_le_pow_left (by omega : U + 1 ≤ x) _).trans hx)
  have hU : 10 ≤ U := le_of_max_le_left (hroot _ hu)
  have hηU : 1 ≤ η * U := by
    have hh := Nat.ceil_le.mp (le_of_max_le_right (hroot _ hu))
    rw [mul_comm]; exact (div_le_iff₀ hη).mp hh
  obtain ⟨hu1,hu2,hu3,hlog⟩ := root_estimates hU huU hupper
  have hlogu := Real.log_pos (show (1 : ℝ) < u by exact_mod_cast hu1)
  have hb (i) (_hi : i ∈ A.image (cellIndex u U)) :
      ((A.filter (fun n => cellIndex u U n = i)).card : ℝ) ≤
        (80 * (U : ℝ) ^ 5 / Real.log u) * (ε / 400) := by
    apply medium_cell hU hu1 hu2 hu3 hlog hM
    · intro n hn
      have hn' := (mem_filter.mp hn).1
      exact ⟨(mem_Ioc.mp (hA hn')).1,(hm n hn').1,(hm n hn').2.trans (hroot T hT)⟩
    · intro n hn k hk
      obtain ⟨hn,hn'⟩ := mem_filter.mp hn
      obtain ⟨hk,hk'⟩ := mem_filter.mp hk
      have hn1 := (mem_Ioc.mp (hA hn)).1
      have hk1 := (mem_Ioc.mp (hA hk)).1
      rcases le_total n k with h | h
      · have hφ := hmono.monotoneOn hn hk h
        have := cell_gap hU hn1 hk1 (hn'.trans hk'.symm) h hφ
        exact ⟨by omega,this.2⟩
      · have hφ := hmono.monotoneOn hk hn h
        have := cell_gap hU hk1 hn1 (hk'.trans hn'.symm) h hφ
        exact ⟨this.1,by omega⟩
  have hcount := card_indices hU huU hη hη1 hηU hA
  rw [card_eq_sum_card_image (cellIndex u U) A, Nat.cast_sum]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc ((A.image (cellIndex u U)).card : ℝ) * (80 * (U : ℝ) ^ 5 / Real.log u * (ε / 400))
      = ((A.image (cellIndex u U)).card * (U : ℝ) ^ 5) * (ε / (5 * Real.log u)) := by ring
    _ ≤ 5 * (η * u) * (ε / (5 * Real.log u)) := by gcongr
    _ = _ := by ring

end MathlibExt.NumberTheory.TotientChains
