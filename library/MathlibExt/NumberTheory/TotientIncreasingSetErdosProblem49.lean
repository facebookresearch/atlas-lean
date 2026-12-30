/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import MathlibExt.NumberTheory.TotientIncreasingSetErdosProblem49.Scale
public import MathlibExt.NumberTheory.TotientIncreasingSetErdosProblem49.Intervals
import Mathlib.Algebra.Order.Floor.Semifield
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshShortInterval

/-!
# Sets on which Euler's totient is strictly increasing
-/

@[expose] public section

open Filter Finset Real Asymptotics

namespace MathlibExt.NumberTheory.TotientChains

/-- Prime counts in intervals of fixed relative length: for `ε, κ > 0` and all large `y`, if
`κ y ≤ L ≤ y` then `π(y + L) - π(y) ≤ (1 + ε) L / log y`. -/
private theorem eventually_primeCounting_sub_le {ε κ : ℝ} (hε : 0 < ε) (hκ : 0 < κ) :
    ∀ᶠ y : ℝ in atTop, ∀ L : ℝ, κ * y ≤ L → L ≤ y →
      (Nat.primeCounting ⌊y + L⌋₊ : ℝ) - Nat.primeCounting ⌊y⌋₊ ≤ (1 + ε) * L / Real.log y := by
  set δ := ε * κ / 3 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨X, hX⟩ := eventually_atTop.mp (Nat.isEquivalent_primeCounting.isLittleO.bound hδ)
  filter_upwards [eventually_ge_atTop (max X 2)] with y hy L hL hLy
  have hy2 : 2 ≤ y := le_trans (le_max_right _ _) hy
  have hyX : X ≤ y := le_trans (le_max_left _ _) hy
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hL0 : 0 ≤ L := le_trans (by positivity) hL
  have hlogyL : Real.log y ≤ Real.log (y + L) := Real.log_le_log (by linarith) (by linarith)
  have h1 := hX y hyX
  have h2 := hX (y + L) (by linarith)
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h1 h2
  have hpos1 : 0 < y / Real.log y := div_pos (by linarith) hlogy
  have hpos2 : 0 < (y + L) / Real.log (y + L) := div_pos (by linarith) (by linarith)
  rw [abs_of_pos hpos1] at h1
  rw [abs_of_pos hpos2] at h2
  have l1 := (abs_le.mp h1).1
  have u2 := (abs_le.mp h2).2
  have hyL : (y + L) / Real.log (y + L) ≤ (y + L) / Real.log y := by
    rw [div_le_div_iff₀ (by linarith) hlogy]
    exact mul_le_mul_of_nonneg_left hlogyL (by linarith)
  have e : ((1 + δ) * (y + L) - (1 - δ) * y) / Real.log y =
      (1 + δ) * ((y + L) / Real.log y) - (1 - δ) * (y / Real.log y) := by ring
  have hδ1 : δ ≤ 1 / 3 * ε * κ := by rw [hδdef]; linarith
  have key : (Nat.primeCounting ⌊y + L⌋₊ : ℝ) - Nat.primeCounting ⌊y⌋₊ ≤
      ((1 + δ) * (y + L) - (1 - δ) * y) / Real.log y := by
    rw [e]; nlinarith
  have hnum : (1 + δ) * (y + L) - (1 - δ) * y ≤ (1 + ε) * L := by
    have h3 : δ * (2 * y + L) ≤ 3 * δ * y := by nlinarith
    have h4 : 3 * δ * y = ε * (κ * y) := by rw [hδdef]; ring
    have h5 : ε * (κ * y) ≤ ε * L := mul_le_mul_of_nonneg_left hL hε.le
    nlinarith
  calc _ ≤ ((1 + δ) * (y + L) - (1 - δ) * y) / Real.log y := key
    _ ≤ (1 + ε) * L / Real.log y := by
        rw [div_le_div_iff₀ hlogy hlogy]
        exact mul_le_mul_of_nonneg_right hnum hlogy.le

/-- The number of primes in `(x, y]` is `π(y) - π(x)`. -/
private theorem card_filter_prime_Ioc {x y : ℕ} (hxy : x ≤ y) :
    ((Finset.Ioc x y).filter Nat.Prime).card = y.primeCounting - x.primeCounting := by
  simpa only [Nat.primeCountingMod_one, Nat.sub_sub_self hxy, Nat.mod_one, and_true] using
    (Nat.primeCountingMod_diff y (y - x) 1 1).symm

/-- Elements `n ∈ (a, b]` with cofactor `m = n / P⁺(n) ≤ M` and `φ(m) / m = c`: at most
`∑_{m ≤ M, φ(m)/m = c} #{primes in (a / m, b / m]}` of them. -/
private theorem card_cell_le {a b M : ℕ} (ha : M * M < a) (c : ℝ) (B : Finset ℕ)
    (hB : B ⊆ Finset.Ioc a b) (hBM : ∀ n ∈ B, n / largestPrimeFactor n ≤ M)
    (hBc : ∀ n ∈ B, ((n / largestPrimeFactor n).totient : ℝ) / (n / largestPrimeFactor n : ℕ) = c) :
    B.card ≤ ∑ m ∈ (Finset.Icc 1 M).filter (fun m : ℕ => (m.totient : ℝ) / m = c),
      ((Finset.Ioc (a / m) (b / m)).filter Nat.Prime).card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn
    (fun n => (⟨n / largestPrimeFactor n, largestPrimeFactor n⟩ : Σ _ : ℕ, ℕ))
  · intro n hn
    have hnab := Finset.mem_Ioc.mp (hB hn)
    have hn2 : 2 ≤ n := by nlinarith
    have hmul := div_largestPrimeFactor_mul hn2
    have hp : (largestPrimeFactor n).Prime :=
      Nat.prime_of_mem_primeFactors (largestPrimeFactor_mem hn2)
    have hm1 : 1 ≤ n / largestPrimeFactor n := by
      rcases Nat.eq_zero_or_pos (n / largestPrimeFactor n) with h0 | h0
      · rw [h0, zero_mul] at hmul; omega
      · exact h0
    have hmpos : 0 < n / largestPrimeFactor n := hm1
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_Ioc]
    refine ⟨⟨⟨hm1, hBM n hn⟩, by exact_mod_cast hBc n hn⟩, ⟨?_, ?_⟩, hp⟩
    · rw [Nat.div_lt_iff_lt_mul hmpos]
      calc a < n := hnab.1
        _ = n / largestPrimeFactor n * largestPrimeFactor n := hmul.symm
        _ = largestPrimeFactor n * (n / largestPrimeFactor n) := by ring
    · rw [Nat.le_div_iff_mul_le hmpos]
      calc largestPrimeFactor n * (n / largestPrimeFactor n)
          = n / largestPrimeFactor n * largestPrimeFactor n := by ring
        _ = n := hmul
        _ ≤ b := hnab.2
  · intro n hn n' hn' h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    have hn2 : 2 ≤ n := by have := Finset.mem_Ioc.mp (hB hn); nlinarith
    have hn2' : 2 ≤ n' := by have := Finset.mem_Ioc.mp (hB hn'); nlinarith
    rw [← div_largestPrimeFactor_mul hn2, ← div_largestPrimeFactor_mul hn2', h.1, h.2]

/-- If `f` and `g` are monotone along `A`, with `f < K` and `g` in a finite set `T`, then the
pairs `(f n, g n)`, `n ∈ A`, take at most `K + |T|` values. -/
private theorem card_image_pair_le {A : Finset ℕ} {K : ℕ} {T : Finset ℝ} (f : ℕ → ℕ) (g : ℕ → ℝ)
    (hf : ∀ n ∈ A, f n < K) (hg : ∀ n ∈ A, g n ∈ T)
    (hmono : ∀ n ∈ A, ∀ n' ∈ A, n ≤ n' → f n ≤ f n' ∧ g n ≤ g n') :
    (A.image (fun n => (f n, g n))).card ≤ K + T.card := by
  classical
  let rank : ℝ → ℕ := fun c => (T.filter (· < c)).card
  have hrank_lt : ∀ c ∈ T, rank c < T.card := fun c hc =>
    Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨c, hc, lt_irrefl c⟩)
  have hrank_strict : ∀ c ∈ T, ∀ c' : ℝ, c < c' → rank c < rank c' := by
    intro c hc c' h
    apply Finset.card_lt_card
    refine ⟨fun x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1, lt_trans (Finset.mem_filter.mp hx).2 h⟩, ?_⟩
    intro hsub
    have : c ∈ T.filter (· < c') := Finset.mem_filter.mpr ⟨hc, h⟩
    exact lt_irrefl c (Finset.mem_filter.mp (hsub this)).2
  have hkey : ∀ n ∈ A, ∀ n' ∈ A, n ≤ n' → f n + rank (g n) = f n' + rank (g n') →
      (f n, g n) = (f n', g n') := by
    intro n hn n' hn' hle heq
    obtain ⟨h1, h2⟩ := hmono n hn n' hn' hle
    rcases eq_or_lt_of_le h2 with h3 | h3
    · rw [h3] at heq ⊢
      have : f n = f n' := by omega
      rw [this]
    · have := hrank_strict (g n) (hg n hn) (g n') h3
      omega
  have hinj : Set.InjOn (fun q : ℕ × ℝ => q.1 + rank q.2)
      (A.image (fun n => (f n, g n)) : Set (ℕ × ℝ)) := by
    intro q hq q' hq' heq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hq hq'
    obtain ⟨n, hn, rfl⟩ := hq
    obtain ⟨n', hn', rfl⟩ := hq'
    simp only at heq
    rcases le_total n n' with h | h
    · exact hkey n hn n' hn' h heq
    · exact (hkey n' hn' n hn h heq.symm).symm
  calc (A.image (fun n => (f n, g n))).card
      = ((A.image (fun n => (f n, g n))).image (fun q : ℕ × ℝ => q.1 + rank q.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (K + T.card)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        obtain ⟨n, hn, rfl⟩ := hq
        have := hf n hn
        have := hrank_lt (g n) (hg n hn)
        simp only [Finset.mem_range]
        omega
    _ = K + T.card := Finset.card_range _

private theorem cell_real_bound {ε' κ Y : ℝ}
    (hY : ∀ y ≥ Y, ∀ L : ℝ, κ * y ≤ L → L ≤ y →
      (Nat.primeCounting ⌊y + L⌋₊ : ℝ) - Nat.primeCounting ⌊y⌋₊ ≤ (1 + ε') * L / Real.log y)
    {a b m : ℕ} (hm : 1 ≤ m) (hab : a ≤ b) (hYa : Y ≤ (a : ℝ) / m)
    (hκ : κ * a ≤ (b : ℝ) - a) (hba : (b : ℝ) - a ≤ a) :
    (((Finset.Ioc (a / m) (b / m)).filter Nat.Prime).card : ℝ) ≤
      (1 + ε') * (((b : ℝ) - a) / m) / Real.log ((a : ℝ) / m) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiv : a / m ≤ b / m := Nat.div_le_div_right hab
  rw [card_filter_prime_Ioc hdiv, Nat.cast_sub (Nat.monotone_primeCounting hdiv)]
  have h1 : κ * ((a : ℝ) / m) ≤ ((b : ℝ) - a) / m := by
    calc κ * ((a : ℝ) / m) = κ * a / m := by ring
      _ ≤ ((b : ℝ) - a) / m := by gcongr
  have h2 : ((b : ℝ) - a) / m ≤ (a : ℝ) / m := by gcongr
  have h := hY ((a : ℝ) / m) hYa (((b : ℝ) - a) / m) h1 h2
  have e1 : (a : ℝ) / m + ((b : ℝ) - a) / m = (b : ℝ) / m := by ring
  rw [e1, Nat.floor_div_eq_div, Nat.floor_div_eq_div] at h
  exact h

private theorem cell_length (u i H K : ℕ) (hK : 0 < K) :
    (H : ℝ) / K ≤ ((u + (i + 1) * H / K + 1 : ℕ) : ℝ) - (u + i * H / K : ℕ) ∧
      ((u + (i + 1) * H / K + 1 : ℕ) : ℝ) - (u + i * H / K : ℕ) ≤ (H : ℝ) / K + 2 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 := Nat.div_mul_le_self (i * H) K
  have h2 := Nat.lt_div_mul_add (a := i * H) hK
  have h3 := Nat.div_mul_le_self ((i + 1) * H) K
  have h4 := Nat.lt_div_mul_add (a := (i + 1) * H) hK
  obtain ⟨q1, hq1⟩ : ∃ q, q = i * H / K := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q, q = (i + 1) * H / K := ⟨_, rfl⟩
  rw [← hq1] at h1 h2 ⊢
  rw [← hq2] at h3 h4 ⊢
  have r1 : (q1 : ℝ) * K ≤ (i : ℝ) * H := by exact_mod_cast h1
  have r2 : (i : ℝ) * H < (q1 : ℝ) * K + K := by exact_mod_cast h2
  have r3 : (q2 : ℝ) * K ≤ (i : ℝ) * H + H := by
    have : ((q2 * K : ℕ) : ℝ) ≤ (((i + 1) * H : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this; linarith
  have r4 : (i : ℝ) * H + H < (q2 : ℝ) * K + K := by
    have : (((i + 1) * H : ℕ) : ℝ) < ((q2 * K + K : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at this; linarith
  have e : ((u + q2 + 1 : ℕ) : ℝ) - (u + q1 : ℕ) = ((q2 : ℝ) * K + K - q1 * K) / K := by
    push_cast; field_simp; ring
  rw [e]
  constructor
  · rw [div_le_div_iff_of_pos_right hKr]; linarith
  · rw [div_add' _ _ _ hKr.ne', div_le_div_iff_of_pos_right hKr]; linarith

private theorem one_add_pow_four_le {x ε : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 8) (h8 : 8 * x ≤ ε) :
    (1 + x) * ((1 + x) * (1 + x)) * (1 + x) ≤ 1 + ε := by
  have q1 : x * x ≤ x / 8 := by nlinarith
  have q2 : x * x * x ≤ x * x / 8 := by nlinarith
  have q3 : x * x * x * x ≤ x * x * x / 8 := by nlinarith
  nlinarith

private theorem fiber_card_le {ε' κ Y η c : ℝ}
    (hY : ∀ y ≥ Y, ∀ L : ℝ, κ * y ≤ L → L ≤ y →
      (Nat.primeCounting ⌊y + L⌋₊ : ℝ) - Nat.primeCounting ⌊y⌋₊ ≤ (1 + ε') * L / Real.log y)
    {u H K M' i : ℕ} (hK : 0 < K) (hK2 : 2 ≤ K) (hM' : 1 ≤ M') (hu_MM : M' * M' < u)
    (hu_Y : Y * M' ≤ (u : ℝ)) (hu6 : 6 ≤ u) (hη1 : η ≤ 1)
    (hHr1 : η * u ≤ H) (hHr2 : (H : ℝ) < η * u + 1) (hκ0 : 0 < κ)
    (hκ3 : κ * (3 * u) ≤ η * u / K) (hε' : 0 < ε') (hi : i < K) (B : Finset ℕ)
    (hsub : B ⊆ Finset.Ioc (u + i * H / K) (u + (i + 1) * H / K + 1))
    (hBM : ∀ n ∈ B, n / largestPrimeFactor n ≤ M')
    (hBc : ∀ n ∈ B,
      ((n / largestPrimeFactor n).totient : ℝ) / (n / largestPrimeFactor n : ℕ) = c) :
    (B.card : ℝ) ≤ (1 + ε') * ((H : ℝ) / K + 2) / Real.log ((u : ℝ) / M') := by
  classical
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hur : (6 : ℝ) ≤ u := by exact_mod_cast hu6
  have hupos : (0 : ℝ) < u := by linarith
  have hM'r : (1 : ℝ) ≤ M' := by exact_mod_cast hM'
  have hMu : (M' : ℝ) < u := by
    have : M' ≤ M' * M' := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast (lt_of_le_of_lt this hu_MM)
  have hlogpos : 0 < Real.log ((u : ℝ) / M') :=
    Real.log_pos (by rw [one_lt_div (by positivity)]; exact hMu)
  have hηu_le : η * (u : ℝ) ≤ u := mul_le_of_le_one_left hupos.le hη1
  have h1ε : (0 : ℝ) < 1 + ε' := by linarith
  set Bnd : ℝ := (1 + ε') * ((H : ℝ) / K + 2) / Real.log ((u : ℝ) / M') with hBnd
  have hBnd0 : 0 ≤ Bnd := div_nonneg (mul_nonneg h1ε.le (by positivity)) hlogpos.le
  set a := u + i * H / K with hadef
  set b := u + (i + 1) * H / K + 1 with hbdef
  have hau : u ≤ a := by rw [hadef]; exact Nat.le_add_right _ _
  have hcell := card_cell_le (lt_of_lt_of_le hu_MM hau) c _ hsub hBM hBc
  -- real bounds on the cell interval
  have hab : a ≤ b := by
    have : i * H / K ≤ (i + 1) * H / K := Nat.div_le_div_right (by nlinarith)
    omega
  obtain ⟨hlen', hlen⟩ := cell_length u i H K hK
  rw [← hadef, ← hbdef] at hlen' hlen
  have hiHK : i * H / K ≤ H := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul_right H hi.le
  have har_le : (a : ℝ) ≤ 3 * u := by
    have : a ≤ u + H := by rw [hadef]; omega
    have : (a : ℝ) ≤ u + H := by exact_mod_cast this
    linarith [hHr2, hηu_le]
  have hua : (u : ℝ) ≤ a := by exact_mod_cast hau
  have hHK_u : (H : ℝ) / K + 2 ≤ u := by
    have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
    rw [div_add' _ _ _ hKr.ne', div_le_iff₀ hKr]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ u - 6 by linarith) (show (0 : ℝ) ≤ K - 2 by linarith),
      hHr2, hηu_le]
  have hκa : κ * a ≤ (b : ℝ) - a := by
    calc κ * a ≤ κ * (3 * u) := mul_le_mul_of_nonneg_left har_le hκ0.le
      _ ≤ η * u / K := hκ3
      _ ≤ (H : ℝ) / K := by gcongr
      _ ≤ (b : ℝ) - a := hlen'
  have hba : (b : ℝ) - a ≤ a := by linarith
  -- sum over the cofactors
  have hterm : ∀ m ∈ (Finset.Icc 1 M').filter (fun m : ℕ => (m.totient : ℝ) / m = c),
      (((Finset.Ioc (a / m) (b / m)).filter Nat.Prime).card : ℝ) ≤ Bnd * (1 / (m : ℝ)) := by
    intro m hm
    have hm' := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    have hmr : (0 : ℝ) < m := by exact_mod_cast hm'.1
    have hmM : (m : ℝ) ≤ M' := by exact_mod_cast hm'.2
    have hYa : Y ≤ (a : ℝ) / m := by
      rcases le_or_gt Y 0 with hY0 | hY0
      · exact hY0.trans (by positivity)
      · rw [le_div_iff₀ hmr]
        calc Y * m ≤ Y * M' := mul_le_mul_of_nonneg_left hmM hY0.le
          _ ≤ u := hu_Y
          _ ≤ a := hua
    have h := cell_real_bound (fun y hy L h1 h2 => hY y hy L h1 h2) hm'.1 hab hYa hκa hba
    have hlog : Real.log ((u : ℝ) / M') ≤ Real.log ((a : ℝ) / m) := by
      apply Real.log_le_log (by positivity)
      rw [div_le_div_iff₀ (by positivity) hmr]
      exact mul_le_mul hua hmM hmr.le (by positivity)
    have hnum : (1 + ε') * (((b : ℝ) - a) / m) ≤ (1 + ε') * (((H : ℝ) / K + 2) / m) := by
      apply mul_le_mul_of_nonneg_left _ h1ε.le
      gcongr
    have hc0 : 0 ≤ (1 + ε') * (((H : ℝ) / K + 2) / m) :=
      mul_nonneg h1ε.le (div_nonneg (by positivity) hmr.le)
    calc (((Finset.Ioc (a / m) (b / m)).filter Nat.Prime).card : ℝ)
        ≤ (1 + ε') * (((b : ℝ) - a) / m) / Real.log ((a : ℝ) / m) := h
      _ ≤ (1 + ε') * (((H : ℝ) / K + 2) / m) / Real.log ((u : ℝ) / M') :=
          div_le_div₀ hc0 hnum hlogpos hlog
      _ = Bnd * (1 / (m : ℝ)) := by rw [hBnd]; ring
  calc (B.card : ℝ)
      ≤ ∑ m ∈ (Finset.Icc 1 M').filter (fun m : ℕ => (m.totient : ℝ) / m = c),
          (((Finset.Ioc (a / m) (b / m)).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast hcell
    _ ≤ ∑ m ∈ (Finset.Icc 1 M').filter (fun m : ℕ => (m.totient : ℝ) / m = c),
          Bnd * (1 / (m : ℝ)) := Finset.sum_le_sum hterm
    _ = Bnd * ∑ m ∈ (Finset.Icc 1 M').filter (fun m : ℕ => (m.totient : ℝ) / m = c),
          (1 : ℝ) / m := by rw [Finset.mul_sum]
    _ ≤ Bnd * 1 := mul_le_mul_of_nonneg_left (sum_inv_le_one_of_totient_div_eq M' c) hBnd0
    _ = Bnd := mul_one _

/-- Structured window bound: for `ε > 0` and `M`, for all small `η > 0` and all large `u`, a set
`A ⊆ (u, u + ⌈η u⌉]` on which `φ` is strictly increasing, all of whose elements `n` satisfy
`n / P⁺(n) ≤ M` (`P⁺(n)` the largest prime factor), has `|A| ≤ (1 + ε) η u / log u`. -/
private theorem card_le_of_strictMonoOn_window_structured (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ → ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u →
      ∀ A : Finset ℕ, A ⊆ Finset.Ioc u (u + ⌈η * u⌉₊) →
        (∀ n ∈ A, n / largestPrimeFactor n ≤ M) → StrictMonoOn Nat.totient (A : Set ℕ) →
          (A.card : ℝ) ≤ (1 + ε) * (η * u) / Real.log u := by
  classical
  set M' := max M 1 with hM'def
  have hM' : 1 ≤ M' := le_max_right _ _
  have hMM' : M ≤ M' := le_max_left _ _
  have hM'r : (1 : ℝ) ≤ M' := by exact_mod_cast hM'
  obtain ⟨η₀, hη₀, hord⟩ := totient_div_le_of_totient_lt M' hM'
  refine ⟨min η₀ 1, lt_min hη₀ one_pos, fun η hη hηη₀ => ?_⟩
  have hη1 : η ≤ 1 := hηη₀.trans (min_le_right _ _)
  obtain ⟨u₁, hu₁⟩ := hord η hη (hηη₀.trans (min_le_left _ _))
  set ε' := min ε 1 / 8 with hε'def
  have hε' : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 / 8 := by rw [hε'def]; have := min_le_right ε 1; linarith
  have hε'ε : 8 * ε' ≤ ε := by rw [hε'def]; have := min_le_left ε 1; linarith
  set K : ℕ := ⌈(M' : ℝ) / ε'⌉₊ + 1 with hKdef
  have hK2 : 2 ≤ K := by
    have : 0 < ⌈(M' : ℝ) / ε'⌉₊ := Nat.ceil_pos.mpr (by positivity)
    omega
  have hKpos : 0 < K := by omega
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hK2r : (2 : ℝ) ≤ K := by exact_mod_cast hK2
  have hMK : (M' : ℝ) ≤ ε' * K := by
    have h1 : (M' : ℝ) / ε' ≤ ⌈(M' : ℝ) / ε'⌉₊ := Nat.le_ceil _
    have h2 : (K : ℝ) = ⌈(M' : ℝ) / ε'⌉₊ + 1 := by rw [hKdef]; push_cast; ring
    rw [div_le_iff₀ hε'] at h1
    calc (M' : ℝ) ≤ ⌈(M' : ℝ) / ε'⌉₊ * ε' := h1
      _ ≤ K * ε' := mul_le_mul_of_nonneg_right (by rw [h2]; linarith) hε'.le
      _ = ε' * K := mul_comm _ _
  set κ := η / (4 * K) with hκdef
  have hκ : 0 < κ := by positivity
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (eventually_primeCounting_sub_le hε' hκ)
  have hev : ∀ᶠ u : ℕ in atTop, M' * M' < u ∧ Y * M' ≤ (u : ℝ) ∧
      (3 + 2 * K : ℝ) ≤ ε' * η * u ∧ Real.log M' * (1 + ε') ≤ ε' * Real.log u ∧ 6 ≤ u := by
    have e1 : ∀ᶠ u : ℕ in atTop, M' * M' < u := eventually_gt_atTop _
    have e2 : ∀ᶠ u : ℕ in atTop, Y * M' ≤ (u : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    have e3 : ∀ᶠ u : ℕ in atTop, (3 + 2 * K : ℝ) / (ε' * η) ≤ (u : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    have e4 : ∀ᶠ u : ℕ in atTop, Real.log M' * (1 + ε') / ε' ≤ Real.log (u : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    have e5 : ∀ᶠ u : ℕ in atTop, 6 ≤ u := eventually_ge_atTop _
    filter_upwards [e1, e2, e3, e4, e5] with u h1 h2 h3 h4 h5
    refine ⟨h1, h2, ?_, ?_, h5⟩
    · rw [div_le_iff₀ (by positivity)] at h3; linarith
    · rw [div_le_iff₀ hε'] at h4; linarith
  obtain ⟨u₂, hu₂⟩ := eventually_atTop.mp hev
  refine ⟨max u₁ u₂, fun u hu A hA hAM hmono => ?_⟩
  obtain ⟨hu_MM, hu_Y, hu_K, hu_log, hu6⟩ := hu₂ u (le_of_max_le_right hu)
  have hu1 := hu₁ u (le_of_max_le_left hu)
  have hur : (6 : ℝ) ≤ u := by exact_mod_cast hu6
  have hupos : (0 : ℝ) < u := by linarith
  have hMu : (M' : ℝ) < u := by
    have : M' ≤ M' * M' := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast (lt_of_le_of_lt this hu_MM)
  set H := ⌈η * u⌉₊ with hHdef
  have hHpos : 0 < H := Nat.ceil_pos.mpr (by positivity)
  have hHr1 : η * u ≤ H := Nat.le_ceil _
  have hHr2 : (H : ℝ) < η * u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hηu_le : η * (u : ℝ) ≤ u := mul_le_of_le_one_left hupos.le hη1
  have h1ε : (0 : ℝ) < 1 + ε' := by linarith
  set f : ℕ → ℕ := fun n => (n - u - 1) * K / H with hfdef
  set g : ℕ → ℝ := fun n =>
    ((n / largestPrimeFactor n).totient : ℝ) / (n / largestPrimeFactor n : ℕ) with hgdef
  set T : Finset ℝ := (Finset.Icc 1 M').image (fun m : ℕ => (m.totient : ℝ) / m) with hTdef
  have hT : T.card ≤ M' := Finset.card_image_le.trans (by simp)
  have hAmem : ∀ n ∈ A, u < n ∧ n ≤ u + H := fun n hn => Finset.mem_Ioc.mp (hA hn)
  have hAM' : ∀ n ∈ A, n / largestPrimeFactor n ≤ M' := fun n hn => (hAM n hn).trans hMM'
  have hcof1 : ∀ n ∈ A, 1 ≤ n / largestPrimeFactor n := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (hAmem n hn).1; omega
    have hmul := div_largestPrimeFactor_mul hn2
    rcases Nat.eq_zero_or_pos (n / largestPrimeFactor n) with h0 | h0
    · rw [h0, zero_mul] at hmul; omega
    · exact h0
  have hf : ∀ n ∈ A, f n < K := by
    intro n hn
    have h := hAmem n hn
    change (n - u - 1) * K / H < K
    rw [Nat.div_lt_iff_lt_mul hHpos]
    have : n - u - 1 < H := by omega
    calc (n - u - 1) * K < H * K := Nat.mul_lt_mul_of_pos_right this hKpos
      _ = K * H := by ring
  have hg : ∀ n ∈ A, g n ∈ T := fun n hn =>
    Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hcof1 n hn, hAM' n hn⟩)
  have hmonoFG : ∀ n ∈ A, ∀ n' ∈ A, n ≤ n' → f n ≤ f n' ∧ g n ≤ g n' := by
    intro n hn n' hn' hle
    refine ⟨Nat.div_le_div_right (Nat.mul_le_mul_right K (by omega)), ?_⟩
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · exact hu1 n n' (hA hn) (hA hn') (hAM' n hn) (hAM' n' hn') (hmono hn hn' hlt)
  have himage := card_image_pair_le f g hf hg hmonoFG
  have hlogpos : 0 < Real.log ((u : ℝ) / M') :=
    Real.log_pos (by rw [one_lt_div (by positivity)]; exact hMu)
  set Bnd : ℝ := (1 + ε') * ((H : ℝ) / K + 2) / Real.log ((u : ℝ) / M') with hBnd
  have hBnd0 : 0 ≤ Bnd := div_nonneg (mul_nonneg h1ε.le (by positivity)) hlogpos.le
  have hκ3 : κ * (3 * u) ≤ η * u / K := by
    have e : κ * (3 * u) = 3 / 4 * (η * u / K) := by rw [hκdef]; ring
    have h0 : 0 ≤ η * u / K := by positivity
    linarith
  have hfiber : ∀ q ∈ A.image (fun n => (f n, g n)),
      ((A.filter (fun n => (f n, g n) = q)).card : ℝ) ≤ Bnd := by
    intro q hq
    obtain ⟨n₀, hn₀, hq0⟩ := Finset.mem_image.mp hq
    set i := q.1
    set c := q.2
    have hsub : A.filter (fun n => (f n, g n) = q) ⊆
        Finset.Ioc (u + i * H / K) (u + (i + 1) * H / K + 1) := by
      intro n hn
      obtain ⟨hnA, hnq⟩ := Finset.mem_filter.mp hn
      have hfi : f n = i := congrArg Prod.fst hnq
      have h := hAmem n hnA
      set x := n - u - 1 with hx
      have hfi' : x * K / H = i := hfi
      have h1 : i * H ≤ x * K := by rw [← hfi']; exact Nat.div_mul_le_self _ _
      have h2 : x * K < H * (i + 1) := by rw [← hfi']; exact Nat.lt_mul_div_succ _ hHpos
      have h3 : i * H / K ≤ x := Nat.div_le_of_le_mul (by linarith [mul_comm K x])
      have h4 : x ≤ (i + 1) * H / K := by
        rw [Nat.le_div_iff_mul_le hKpos]; nlinarith
      simp only [Finset.mem_Ioc]
      omega
    have hlevel : ∀ n ∈ A.filter (fun n => (f n, g n) = q),
        ((n / largestPrimeFactor n).totient : ℝ) / (n / largestPrimeFactor n : ℕ) = c := by
      intro n hn
      obtain ⟨_, hnq⟩ := Finset.mem_filter.mp hn
      exact congrArg Prod.snd hnq
    have hfi_lt : i < K := by
      have h1 := hf n₀ hn₀
      have h2 : f n₀ = i := congrArg Prod.fst hq0
      omega
    exact fiber_card_le hY hKpos hK2 hM' hu_MM hu_Y hu6 hη1 hHr1 hHr2 hκ hκ3 hε' hfi_lt _ hsub
      (fun n hn => hAM' n (Finset.mem_filter.mp hn).1) hlevel
  have hcard : (A.card : ℝ) ≤ (K + M') * Bnd := by
    rw [Finset.card_eq_sum_card_image (fun n => (f n, g n)) A]
    push_cast
    calc ∑ q ∈ A.image (fun n => (f n, g n)), ((A.filter (fun n => (f n, g n) = q)).card : ℝ)
        ≤ ∑ q ∈ A.image (fun n => (f n, g n)), Bnd := Finset.sum_le_sum hfiber
      _ = (A.image (fun n => (f n, g n))).card * Bnd := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K + M') * Bnd := by
          apply mul_le_mul_of_nonneg_right _ hBnd0
          have : (A.image (fun n => (f n, g n))).card ≤ K + M' := himage.trans (by omega)
          exact_mod_cast this
  -- final estimate
  have hlogu : 0 < Real.log u := Real.log_pos (by linarith)
  have hlogM : Real.log ((u : ℝ) / M') = Real.log u - Real.log M' :=
    Real.log_div (by positivity) (by positivity)
  have hlog2 : Real.log u ≤ (1 + ε') * Real.log ((u : ℝ) / M') := by
    rw [hlogM]
    have e : (1 + ε') * (Real.log u - Real.log M') =
        Real.log u + ε' * Real.log u - Real.log M' * (1 + ε') := by ring
    rw [e]; linarith
  have hKM : ((K : ℝ) + M') * ((H : ℝ) / K + 2) ≤ (1 + ε') * ((1 + ε') * (η * u)) := by
    have e : ((K : ℝ) + M') * ((H : ℝ) / K + 2) = (1 + (M' : ℝ) / K) * (H + 2 * K) := by
      field_simp
    rw [e]
    have h1 : (M' : ℝ) / K ≤ ε' := by rw [div_le_iff₀ hKr]; linarith
    have h2 : (H : ℝ) + 2 * K ≤ (1 + ε') * (η * u) := by
      have e : (1 + ε') * (η * u) = η * u + ε' * η * u := by ring
      rw [e]; linarith
    have h3 : 0 ≤ (H : ℝ) + 2 * K := by positivity
    calc (1 + (M' : ℝ) / K) * (H + 2 * K) ≤ (1 + ε') * (H + 2 * K) :=
          mul_le_mul_of_nonneg_right (by linarith) h3
      _ ≤ (1 + ε') * ((1 + ε') * (η * u)) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hfinal : (K + M') * Bnd ≤ (1 + ε) * (η * u) / Real.log u := by
    rw [hBnd]
    have e : ((K : ℝ) + M') * ((1 + ε') * ((H : ℝ) / K + 2) / Real.log ((u : ℝ) / M')) =
        (1 + ε') * (((K : ℝ) + M') * ((H : ℝ) / K + 2)) / Real.log ((u : ℝ) / M') := by ring
    rw [e, div_le_div_iff₀ hlogpos hlogu]
    have hηu : 0 ≤ η * u := by positivity
    have hpow : (1 + ε') * ((1 + ε') * (1 + ε')) * (1 + ε') ≤ 1 + ε :=
      one_add_pow_four_le hε'.le hε'1 hε'ε
    calc (1 + ε') * (((K : ℝ) + M') * ((H : ℝ) / K + 2)) * Real.log u
        ≤ (1 + ε') * ((1 + ε') * ((1 + ε') * (η * u))) * ((1 + ε') * Real.log ((u : ℝ) / M')) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hKM (by positivity)) hlog2 hlogu.le
          positivity
      _ = ((1 + ε') * ((1 + ε') * (1 + ε')) * (1 + ε')) * (η * u) *
            Real.log ((u : ℝ) / M') := by ring
      _ ≤ (1 + ε) * (η * u) * Real.log ((u : ℝ) / M') := by
          apply mul_le_mul_of_nonneg_right _ hlogpos.le
          exact mul_le_mul_of_nonneg_right hpow hηu
  exact hcard.trans hfinal

/-- Sparse window bound: for `ε > 0` there is `M` such that, for every `0 < η ≤ 1` and all
large `u`, a set `A ⊆ (u, u + ⌈η u⌉]` on which `φ` is strictly increasing, all of whose
elements `n` satisfy `M < n / P⁺(n)`, has `|A| ≤ ε η u / log u + 1`. -/
private theorem card_le_of_strictMonoOn_window_sparse (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ η : ℝ, 0 < η → η ≤ 1 → ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u →
      ∀ A : Finset ℕ, A ⊆ Finset.Ioc u (u + ⌈η * u⌉₊) →
        (∀ n ∈ A, M < n / largestPrimeFactor n) → StrictMonoOn Nat.totient (A : Set ℕ) →
          (A.card : ℝ) ≤ ε * (η * u) / Real.log u + 1 := by
  obtain ⟨M, hM⟩ := medium_cofactors (ε / 2) (by positivity)
  refine ⟨M, fun η hη hη1 => ?_⟩
  obtain ⟨v, hv⟩ := hM η hη hη1
  obtain ⟨w, hw⟩ := eventually_atTop.mp (cutoff_exists (ε / 2 * η) (by positivity))
  refine ⟨max v w, fun u hu A hA hm hmono => ?_⟩
  obtain ⟨D, hD, ht, he⟩ := hw u (le_of_max_le_right hu)
  let P := fun n => n / largestPrimeFactor n ≤ cutoff D
  have h1 := hv u (le_of_max_le_left hu) _ ht (A.filter P) ((filter_subset _ _).trans hA)
    (fun n hn => ⟨hm n (mem_filter.mp hn).1, (mem_filter.mp hn).2⟩)
    (hmono.mono (coe_subset.mpr (filter_subset _ _)))
  have hceil : ⌈η * u⌉₊ ≤ u := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hη1)
  have hsub : A ⊆ Icc 1 (2 * u) := fun n hn => by
    have := mem_Ioc.mp (hA hn); rw [mem_Icc]; omega
  have h2 := large_cofactors hD (A := A.filter (fun n => ¬P n)) ((filter_subset _ _).trans hsub)
    (fun n hn => not_le.mp (mem_filter.mp hn).2) (hmono.mono (coe_subset.mpr (filter_subset _ _)))
  have hDr : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have h3 := le_of_mul_le_mul_left (h2.trans he) hDr
  rw [← card_filter_add_card_filter_not (s := A) P, Nat.cast_add]
  refine (add_le_add h1 h3).trans (le_add_of_le_of_nonneg ?_ zero_le_one)
  apply le_of_eq; ring

/-- Window bound: for every `ε > 0` there is `0 < η ≤ ε` such that, for all large `u`, a set
`A ⊆ (u, u + ⌈η u⌉]` on which `φ` is strictly increasing has
`|A| ≤ (1 + ε) η u / log u + 1`. -/
private theorem card_le_of_strictMonoOn_window (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u → ∀ A : Finset ℕ,
      A ⊆ Finset.Ioc u (u + ⌈η * u⌉₊) → StrictMonoOn Nat.totient (A : Set ℕ) →
        (A.card : ℝ) ≤ (1 + ε) * (η * u) / Real.log u + 1 := by
  obtain ⟨M, hM⟩ := card_le_of_strictMonoOn_window_sparse (ε / 2) (by positivity)
  obtain ⟨η₀, hη₀, hstr⟩ := card_le_of_strictMonoOn_window_structured (ε / 2) (by positivity) M
  have hη : 0 < min η₀ (min ε 1) := lt_min hη₀ (lt_min hε one_pos)
  have hηε : min η₀ (min ε 1) ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hη1 : min η₀ (min ε 1) ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨u₁, hu₁⟩ := hstr _ hη (min_le_left _ _)
  obtain ⟨u₂, hu₂⟩ := hM _ hη hη1
  refine ⟨min η₀ (min ε 1), hη, hηε, max u₁ u₂, fun u hu A hA hmono => ?_⟩
  set η := min η₀ (min ε 1)
  have hsplit : A.card = (A.filter (fun n => n / largestPrimeFactor n ≤ M)).card +
      (A.filter (fun n => ¬ n / largestPrimeFactor n ≤ M)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have h1 := hu₁ u (le_of_max_le_left hu) _ ((Finset.filter_subset _ _).trans hA)
    (fun n hn => (Finset.mem_filter.mp hn).2)
    (hmono.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  have h2 := hu₂ u (le_of_max_le_right hu) _ ((Finset.filter_subset _ _).trans hA)
    (fun n hn => not_le.mp (Finset.mem_filter.mp hn).2)
    (hmono.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
  rw [hsplit]
  push_cast
  have e : (1 + ε) * (η * u) / Real.log u =
      (1 + ε / 2) * (η * u) / Real.log u + ε / 2 * (η * u) / Real.log u := by ring
  linarith

/-- Summing a window bound over consecutive windows `(b, b + ⌈η b⌉]` covering `(a, N]`. -/
private theorem card_le_of_windows {η c : ℝ} (hη : 0 < η) (hc : 0 ≤ c) {a : ℕ} (ha : 1 ≤ a)
    (hwin : ∀ u : ℕ, a ≤ u → ∀ B : Finset ℕ, B ⊆ Finset.Ioc u (u + ⌈η * u⌉₊) →
      StrictMonoOn Nat.totient (B : Set ℕ) → (B.card : ℝ) ≤ c * (η * u) + 1)
    {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Ioc a N)
    (hmono : StrictMonoOn Nat.totient (A : Set ℕ)) :
    (A.card : ℝ) ≤ c * ((1 + η) * N) + N / (η * a) + 1 := by
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hηa : 0 < η * a := mul_pos hη hapos
  have claim : ∀ m : ℕ, ∀ b : ℕ, a ≤ b → b ≤ N → N - b ≤ m → ∀ B : Finset ℕ,
      B ⊆ Finset.Ioc b N → StrictMonoOn Nat.totient (B : Set ℕ) →
      (B.card : ℝ) ≤ c * ((N : ℝ) - b + η * N) + ((N : ℝ) - b) / (η * a) + 1 := by
    intro m
    induction m with
    | zero =>
      intro b hab hbN hm B hB _
      have hbN' : b = N := by omega
      have hB0 : B = ∅ := Finset.subset_empty.mp fun x hx => by
        have := hB hx; simp only [Finset.mem_Ioc] at this; omega
      rw [hB0, hbN']
      simp only [Finset.card_empty, Nat.cast_zero, sub_self, zero_div, zero_add]
      have : 0 ≤ c * (η * N) := mul_nonneg hc (by positivity)
      linarith
    | succ m ih =>
      intro b hab hbN hm B hB hBm
      have hb1 : 1 ≤ b := ha.trans hab
      have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
      have hceil : η * b ≤ (⌈η * b⌉₊ : ℝ) := Nat.le_ceil _
      have hceil1 : 0 < ⌈η * b⌉₊ := Nat.ceil_pos.mpr (by positivity)
      have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
      have hbN'' : (b : ℝ) ≤ N := by exact_mod_cast hbN
      by_cases hcase : N ≤ b + ⌈η * b⌉₊
      · have hBsub : B ⊆ Finset.Ioc b (b + ⌈η * b⌉₊) := fun x hx => by
          have := hB hx; simp only [Finset.mem_Ioc] at this ⊢; omega
        have h1 := hwin b hab B hBsub hBm
        have h2 : 0 ≤ ((N : ℝ) - b) / (η * a) := div_nonneg (by linarith) hηa.le
        have h3 : c * (η * b) ≤ c * (η * N) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbN'' hη.le) hc
        have h4 : 0 ≤ c * ((N : ℝ) - b) := mul_nonneg hc (by linarith)
        have e : c * ((N : ℝ) - b + η * N) = c * ((N : ℝ) - b) + c * (η * N) := by ring
        linarith
      · replace hcase : b + ⌈η * b⌉₊ < N := not_le.mp hcase
        set b' := b + ⌈η * b⌉₊ with hb'
        have hsplit : B.card = (B.filter (· ≤ b')).card + (B.filter (fun x => ¬ x ≤ b')).card :=
          (Finset.card_filter_add_card_filter_not (fun x => x ≤ b')).symm
        have hB₁ : B.filter (· ≤ b') ⊆ Finset.Ioc b (b + ⌈η * b⌉₊) := fun x hx => by
          simp only [Finset.mem_filter] at hx
          have := hB hx.1; simp only [Finset.mem_Ioc] at this ⊢; omega
        have hB₂ : B.filter (fun x => ¬ x ≤ b') ⊆ Finset.Ioc b' N := fun x hx => by
          simp only [Finset.mem_filter] at hx
          have := hB hx.1; simp only [Finset.mem_Ioc] at this ⊢; omega
        have h1 := hwin b hab _ hB₁
          (hBm.mono (by intro x hx; simp only [Finset.coe_filter] at hx; exact hx.1))
        have h2 := ih b' (hab.trans (by omega)) hcase.le (by omega) _ hB₂
          (hBm.mono (by intro x hx; simp only [Finset.coe_filter] at hx; exact hx.1))
        have hb'r : (b' : ℝ) = b + ⌈η * b⌉₊ := by rw [hb']; push_cast; ring
        have key : η * a ≤ (⌈η * b⌉₊ : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_left hab' hη.le) hceil
        have e1 : ((N : ℝ) - b) / (η * a) - ((N : ℝ) - b') / (η * a) =
            ((b' : ℝ) - b) / (η * a) := by ring
        have e2 : 1 ≤ ((b' : ℝ) - b) / (η * a) := by
          rw [le_div_iff₀ hηa]; linarith
        have h4 : c * (η * b) ≤ c * (⌈η * b⌉₊ : ℝ) := mul_le_mul_of_nonneg_left hceil hc
        have e3 : c * ((N : ℝ) - b' + η * N) = c * ((N : ℝ) - b + η * N) - c * ⌈η * b⌉₊ := by
          rw [hb'r]; ring
        rw [hsplit]; push_cast
        linarith
  rcases le_or_gt a N with haN | haN
  · have h := claim (N - a) a le_rfl haN le_rfl A hA hmono
    have e : c * ((N : ℝ) - a + η * N) = c * ((1 + η) * N) - c * a := by ring
    have hca : 0 ≤ c * a := mul_nonneg hc hapos.le
    have e2 : (N : ℝ) / (η * a) - ((N : ℝ) - a) / (η * a) = a / (η * a) := by ring
    have e3 : 0 ≤ (a : ℝ) / (η * a) := div_nonneg hapos.le hηa.le
    linarith
  · have hA0 : A = ∅ := Finset.subset_empty.mp fun x hx => by
      have := hA hx; simp only [Finset.mem_Ioc] at this; omega
    rw [hA0]
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ c * ((1 + η) * N) := mul_nonneg hc (by positivity)
    have : 0 ≤ (N : ℝ) / (η * a) := div_nonneg (by positivity) hηa.le
    linarith

private theorem eventually_primeCounting_ge {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (1 - δ) * ((N : ℝ) / Real.log N) ≤ Nat.primeCounting N := by
  have h := Nat.isEquivalent_primeCounting.isLittleO.bound hδ
  have h2 : ∀ᶠ x : ℝ in atTop, (1 - δ) * (x / Real.log x) ≤ Nat.primeCounting ⌊x⌋₊ := by
    filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    have hpos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos hx1)
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_of_pos hpos] at hx
    have := (abs_le.mp hx).1
    linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h2] with N hN
  simpa using hN

private theorem eventually_bounds {ε₁ η : ℝ} (hε₁ : 0 < ε₁) (hη : 0 < η) (u₀ : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      u₀ ≤ ⌊(N : ℝ) / Real.log N ^ 2⌋₊ ∧ 1 ≤ ⌊(N : ℝ) / Real.log N ^ 2⌋₊ ∧
      0 < Real.log N ∧
      (⌊(N : ℝ) / Real.log N ^ 2⌋₊ : ℝ) ≤ ε₁ * (N / Real.log N) ∧
      (N : ℝ) / (η * ⌊(N : ℝ) / Real.log N ^ 2⌋₊) ≤ ε₁ * (N / Real.log N) ∧
      1 ≤ ε₁ * (N / Real.log N) ∧
      Real.log N ≤ (1 + ε₁) * Real.log ⌊(N : ℝ) / Real.log N ^ 2⌋₊ := by
  set δ := η * ε₁ / 2 with hδdef
  have hδ : 0 < δ := by positivity
  set κ := ε₁ / (8 * (1 + ε₁)) with hκdef
  have hκ : 0 < κ := by positivity
  have h3 : ∀ᶠ x : ℝ in atTop, Real.log x ^ 3 ≤ δ * x := by
    filter_upwards [(Real.isLittleO_pow_log_id_atTop (n := 3)).bound hδ,
      eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
    simpa [Real.norm_eq_abs, abs_of_nonneg hl, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
      using hx
  have hll : ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ≤ κ * Real.log x := by
    filter_upwards [(Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).bound hκ,
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hx1
    have hl : 0 ≤ Real.log (Real.log x) := Real.log_nonneg hx1
    simpa [Function.comp_def, Real.norm_eq_abs, abs_of_nonneg hl,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log x)] using hx
  set K : ℝ := max (max (max 1 (1 / ε₁)) (max (δ * u₀ + 1) (2 * δ + 1)))
    (max (η * ε₁ + 1) (max (δ / ε₁ + 1) (2 * (1 + ε₁) / ε₁))) with hKdef
  have hreal : ∀ᶠ x : ℝ in atTop,
      u₀ ≤ ⌊x / Real.log x ^ 2⌋₊ ∧ 1 ≤ ⌊x / Real.log x ^ 2⌋₊ ∧
      0 < Real.log x ∧
      (⌊x / Real.log x ^ 2⌋₊ : ℝ) ≤ ε₁ * (x / Real.log x) ∧
      x / (η * ⌊x / Real.log x ^ 2⌋₊) ≤ ε₁ * (x / Real.log x) ∧
      1 ≤ ε₁ * (x / Real.log x) ∧
      Real.log x ≤ (1 + ε₁) * Real.log ⌊x / Real.log x ^ 2⌋₊ := by
    filter_upwards [h3, hll, Real.tendsto_log_atTop.eventually_ge_atTop K,
      eventually_ge_atTop (1 : ℝ)] with x h3x hllx hLx hx1
    set L := Real.log x with hLdef
    simp only [hKdef, max_le_iff] at hLx
    obtain ⟨⟨⟨hL1, hLe⟩, ⟨hLu, hLd⟩⟩, ⟨hLηε, ⟨hLdε, hLlog⟩⟩⟩ := hLx
    have hLpos : 0 < L := by linarith
    have hx0 : 0 < x := by linarith
    set y := x / L ^ 2 with hydef
    have hy : L / δ ≤ y := by
      rw [hydef, div_le_div_iff₀ hδ (by positivity)]
      calc L * L ^ 2 = L ^ 3 := by ring
        _ ≤ δ * x := h3x
        _ = x * δ := by ring
    have hεL : 1 ≤ ε₁ * L := by
      rw [div_le_iff₀ hε₁] at hLe; linarith
    have hyu : (u₀ : ℝ) ≤ y := le_trans (by rw [le_div_iff₀ hδ]; linarith) hy
    have hy2 : 2 ≤ y := le_trans (by rw [le_div_iff₀ hδ]; linarith) hy
    have ha_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    have ha_gt : y - 1 < ⌊y⌋₊ := by have := Nat.lt_floor_add_one y; linarith
    have hapos : (0 : ℝ) < ⌊y⌋₊ := by linarith
    refine ⟨Nat.le_floor hyu, Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ y)),
      hLpos, ?_, ?_, ?_, ?_⟩
    · refine ha_le.trans ?_
      rw [hydef, div_le_iff₀ (by positivity)]
      have e : ε₁ * (x / L) * L ^ 2 = x * (ε₁ * L) := by field_simp
      rw [e]; nlinarith
    · have hδe : η * ε₁ * (L / δ) = 2 * L := by rw [hδdef]; field_simp
      have hηε : 0 < η * ε₁ := by positivity
      have hL' : L ≤ η * ε₁ * ⌊y⌋₊ := by nlinarith
      rw [div_le_iff₀ (mul_pos hη hapos)]
      have e : ε₁ * (x / L) * (η * ⌊y⌋₊) = x * (η * ε₁ * ⌊y⌋₊) / L := by field_simp
      rw [e, le_div_iff₀ hLpos]; nlinarith
    · have hxL : x / L = y * L := by rw [hydef]; field_simp
      rw [hxL]
      have h1 : δ ≤ ε₁ * L * L := by
        have hd : δ / ε₁ ≤ L := by linarith
        have : δ ≤ ε₁ * L := by rw [div_le_iff₀ hε₁] at hd; linarith
        nlinarith
      have h2 : 1 ≤ ε₁ * (L / δ) * L := by
        rw [show ε₁ * (L / δ) * L = ε₁ * L * L / δ by ring, le_div_iff₀ hδ]; linarith
      nlinarith
    · have hay : y / 2 ≤ ⌊y⌋₊ := by linarith
      have hlogy : Real.log (y / 2) ≤ Real.log ⌊y⌋₊ := Real.log_le_log (by positivity) hay
      have hlogy2 : Real.log (y / 2) = L - 2 * Real.log L - Real.log 2 := by
        rw [Real.log_div (by positivity) (by norm_num), hydef,
          Real.log_div hx0.ne' (by positivity), Real.log_pow]
        push_cast; ring
      have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have hκe : 2 * (1 + ε₁) * κ = ε₁ / 4 := by rw [hκdef]; field_simp; ring
      have hLl : 2 * (1 + ε₁) ≤ ε₁ * L := by rw [div_le_iff₀ hε₁] at hLlog; linarith
      nlinarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hreal] with N hN
  exact hN

end MathlibExt.NumberTheory.TotientChains

namespace MathlibExt.NumberTheory.TotientIncreasingSetErdosProblem49Wanted

open MathlibExt.NumberTheory.TotientChains

/-!
Source: T. F. Bloom, Erdős Problems, Problem #49, https://www.erdosproblems.com/49 (status PROVED
(LEAN)). UnsolvedMath record UM-30006698 (`EP-49`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`(1 + o(1)) π(N)` is unfolded as "for every `ε > 0` and all large `N`, `|A| ≤ (1 + ε) π(N)`". It
implies `|A| = o(N)`. Whether the primes are exactly optimal is not part of the target. Compared
with the formal-conjectures statement `ErdosProblems/49.lean` (equivalent to `erdos_49`; it uses a
`sSup`; no code imported).
-/

/-- Erdős Problem 49: if `A ⊆ {1, …, N}` and `φ` is strictly increasing on `A`, then
`|A| ≤ (1 + o(1)) π(N)`. For every `ε > 0` and all large `N`, `|A| ≤ (1 + ε) π(N)`. -/
def totientStrictMonoSetCardBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    StrictMonoOn Nat.totient (A : Set ℕ) → (A.card : ℝ) ≤ (1 + ε) * Nat.primeCounting N

/--
Resolved true: Tao proved `|A| ≤ (1 + O((log log N) ^ 5 / log N)) π(N)` even when `φ` is only
nondecreasing on `A`. Source: T. F. Bloom, Erdős Problems, Problem #49,
https://www.erdosproblems.com/49 (status PROVED (LEAN)); resolution: T. Tao, Monotone nondecreasing
sequences of the Euler totient function, Matematica (2024), 793-820, arXiv:2309.02325 abstract: the
largest subset of {n ≤ x} on which φ is non-decreasing has (1 + O((log log x)^5 / log x)) π(x)
elements for all x ≥ 10; erdosproblems.com/49, https://arxiv.org/abs/2309.02325.
-/
public theorem totientStrictMonoSetCardBound_holds : totientStrictMonoSetCardBound := by
  intro ε hε
  set m := min ε 1 with hmdef
  have hm : 0 < m := lt_min hε one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hmε : m ≤ ε := min_le_left _ _
  set ε₁ := m / 32 with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hε₁1 : ε₁ ≤ 1 / 32 := by rw [hε₁def]; linarith
  obtain ⟨η, hη, hηε, u₀, hu₀⟩ := card_le_of_strictMonoOn_window ε₁ hε₁
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_primeCounting_ge hε₁).and (eventually_bounds hε₁ hη u₀))
  refine ⟨N₀, fun N hN A hA hmono => ?_⟩
  obtain ⟨hπ, hu, ha1, hlogN, haX, hNa, h1X, hlog⟩ := hN₀ N hN
  set a := ⌊(N : ℝ) / Real.log N ^ 2⌋₊ with hadef
  set X := (N : ℝ) / Real.log N with hXdef
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hloga : 0 < Real.log a := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  have hXpos : 0 ≤ X := div_nonneg (Nat.cast_nonneg _) hlogN.le
  have hsplit : A.card = (A.filter (· ≤ a)).card + (A.filter (fun x => ¬ x ≤ a)).card :=
    (Finset.card_filter_add_card_filter_not (fun x => x ≤ a)).symm
  have hA₁ : ((A.filter (· ≤ a)).card : ℝ) ≤ a := by
    have hsub : A.filter (· ≤ a) ⊆ Finset.Icc 1 a := fun x hx => by
      simp only [Finset.mem_filter] at hx
      have := hA hx.1
      simp only [Finset.mem_Icc] at this ⊢
      omega
    have := Finset.card_le_card hsub
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    exact_mod_cast this
  have hA₂ : ((A.filter (fun x => ¬ x ≤ a)).card : ℝ) ≤
      (1 + ε₁) / Real.log a * ((1 + η) * N) + N / (η * a) + 1 := by
    refine card_le_of_windows hη (by positivity) ha1 ?_ ?_ ?_
    · intro u hu' B hB hBm
      have h := hu₀ u (hu.trans hu') B hB hBm
      have hlogu : Real.log a ≤ Real.log u :=
        Real.log_le_log hapos (by exact_mod_cast hu')
      have hnum : 0 ≤ (1 + ε₁) * (η * u) := by positivity
      calc (B.card : ℝ) ≤ (1 + ε₁) * (η * u) / Real.log u + 1 := h
        _ ≤ (1 + ε₁) * (η * u) / Real.log a + 1 := by
          gcongr
        _ = (1 + ε₁) / Real.log a * (η * u) + 1 := by ring
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have := hA hx.1
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at this ⊢
      omega
    · exact hmono.mono (by intro x hx; simp only [Finset.coe_filter] at hx; exact hx.1)
  have hNa' : (N : ℝ) / Real.log a ≤ (1 + ε₁) * X := by
    rw [div_le_iff₀ hloga]
    have hNX : (N : ℝ) = X * Real.log N := by
      rw [hXdef, div_mul_cancel₀ _ hlogN.ne']
    calc (N : ℝ) = X * Real.log N := hNX
      _ ≤ X * ((1 + ε₁) * Real.log a) := mul_le_mul_of_nonneg_left hlog hXpos
      _ = (1 + ε₁) * X * Real.log a := by ring
  have hmid : (1 + ε₁) / Real.log a * ((1 + η) * N) ≤ (1 + ε₁) ^ 3 * X := by
    have e : (1 + ε₁) / Real.log a * ((1 + η) * N) =
        (1 + ε₁) * (1 + η) * ((N : ℝ) / Real.log a) := by ring
    rw [e]
    have h1 : (1 + ε₁) * (1 + η) ≤ (1 + ε₁) * (1 + ε₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 0 ≤ (N : ℝ) / Real.log a := div_nonneg (Nat.cast_nonneg _) hloga.le
    calc (1 + ε₁) * (1 + η) * ((N : ℝ) / Real.log a) ≤ (1 + ε₁) * (1 + ε₁) * ((1 + ε₁) * X) :=
          mul_le_mul h1 hNa' h2 (by positivity)
      _ = (1 + ε₁) ^ 3 * X := by ring
  have hpoly : 3 * ε₁ + (1 + ε₁) ^ 3 ≤ (1 + ε) * (1 - ε₁) := by
    have h32 : 32 * ε₁ ≤ ε := by rw [hε₁def]; linarith
    have q1 : ε₁ * ε₁ ≤ ε₁ / 32 := by nlinarith
    have q2 : ε₁ * ε₁ * ε₁ ≤ ε₁ * ε₁ := by nlinarith
    have q3 := mul_le_mul_of_nonneg_right h32 (by linarith : (0 : ℝ) ≤ 1 - ε₁)
    nlinarith
  rw [hsplit]
  push_cast
  calc ((A.filter (· ≤ a)).card : ℝ) + (A.filter (fun x => ¬ x ≤ a)).card
      ≤ a + ((1 + ε₁) / Real.log a * ((1 + η) * N) + N / (η * a) + 1) := by linarith
    _ ≤ (3 * ε₁ + (1 + ε₁) ^ 3) * X := by nlinarith
    _ ≤ (1 + ε) * (1 - ε₁) * X := mul_le_mul_of_nonneg_right hpoly hXpos
    _ ≤ (1 + ε) * Nat.primeCounting N := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hπ (by linarith)

end MathlibExt.NumberTheory.TotientIncreasingSetErdosProblem49Wanted
