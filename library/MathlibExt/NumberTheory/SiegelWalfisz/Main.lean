/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SiegelWalfisz.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.LSeries.Linearity
import MathlibExt.NumberTheory.SiegelWalfisz.Desmoothing
import MathlibExt.NumberTheory.SiegelWalfisz.ZetaLogDeriv
import MathlibExt.NumberTheory.SiegelWalfisz.TwistedLogDeriv

/-!
# The Siegel–Walfisz theorem and the prime number theorem with a power-of-logarithm error

* `primeNumberTheoremLogPowerError`: $\psi(x) = x + O_A(x/(\log x)^A)$ for every $A > 0$;
* `siegelWalfiszCharacterBound`: $\sum_{n \le x} \chi(n)\Lambda(n) = O_{A,B}(x/(\log x)^A)$
  uniformly for non-principal characters $\chi$ modulo $q \le (\log x)^B$.

## Method

No zero-free region and no explicit formula are used. With $\sigma = 1 + 1/\log x$ and
$F(s) = \sum_n a_n n^{-s}$ for $a_n = \chi(n)\Lambda(n)$ (resp. $\Lambda(n) - 1$), Perron's formula
with the kernel $1/s^2$ and $k$ integrations by parts along $\operatorname{Re} s = \sigma$ bound
$\sum_{n \le x} a_n \log(x/n)$ by $x (\log x)^{-k}$ times the size of $F^{(j)}$, $j \le k$, on that
line; these derivatives are bounded uniformly in $1 < \sigma \le 2$ by $q^\varepsilon$ times a power
of $\log(q(|t| + 3))$ (`exists_norm_iteratedDeriv_LSeries_twist_vonMangoldt_le`, which rests on
Siegel's theorem, and `exists_norm_iteratedDeriv_LSeries_vonMangoldt_sub_one_le`). Desmoothing
with step $h = (\log x)^{-A-1}$ and the choices $k = \lceil 2A + 2 \rceil$,
$\varepsilon = 1/(4B)$ give the results.

## References

* [H. Davenport, *Multiplicative Number Theory* (Chapters 18, 21 and
  22)][davenport1980multiplicative]
* [A. Walfisz, *Zur additiven Zahlentheorie. II*][walfisz1936additiven]
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SiegelWalfisz

open Complex Filter Asymptotics ArithmeticFunction

/-- Finitely many polynomial-in-`g` bounds combine into one. -/
private lemma uniform_of_forall {α : Type*} (P : α → Prop) (f : ℕ → α → ℝ) (w g : α → ℝ)
    (hw : ∀ a, P a → 0 ≤ w a) (hg : ∀ a, P a → 1 ≤ g a)
    (h : ∀ j, ∃ C K : ℝ, 0 < C ∧ ∀ a, P a → f j a ≤ C * w a * g a ^ K) (k : ℕ) :
    ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ j ≤ k, ∀ a, P a → f j a ≤ C * w a * g a ^ K := by
  induction k with
  | zero =>
    obtain ⟨C, K, hC, hb⟩ := h 0
    refine ⟨C, |K|, hC, abs_nonneg _, fun j hj a ha => ?_⟩
    obtain rfl : j = 0 := by omega
    refine (hb a ha).trans ?_
    gcongr
    · exact mul_nonneg hC.le (hw a ha)
    · exact hg a ha
    · exact le_abs_self K
  | succ k ih =>
    obtain ⟨C₁, K₁, hC₁, hK₁, hb₁⟩ := ih
    obtain ⟨C₂, K₂, hC₂, hb₂⟩ := h (k + 1)
    refine ⟨C₁ + C₂, max K₁ |K₂|, by positivity, le_max_of_le_left hK₁, fun j hj a ha => ?_⟩
    have hg1 := hg a ha
    have hwa := hw a ha
    have hpow : ∀ K : ℝ, K ≤ max K₁ |K₂| → g a ^ K ≤ g a ^ (max K₁ |K₂|) := fun K hK =>
      Real.rpow_le_rpow_of_exponent_le hg1 hK
    have hnn : 0 ≤ w a * g a ^ (max K₁ |K₂|) :=
      mul_nonneg hwa (Real.rpow_nonneg (by linarith) _)
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · calc f j a ≤ C₁ * w a * g a ^ K₁ := hb₁ j (by omega) a ha
        _ ≤ C₁ * w a * g a ^ (max K₁ |K₂|) := by
            gcongr
            exact le_max_left _ _
        _ ≤ (C₁ + C₂) * w a * g a ^ (max K₁ |K₂|) := by
            rw [mul_assoc, mul_assoc]; gcongr; linarith
    · obtain rfl : j = k + 1 := by omega
      calc f (k + 1) a ≤ C₂ * w a * g a ^ K₂ := hb₂ a ha
        _ ≤ C₂ * w a * g a ^ (max K₁ |K₂|) := by
            gcongr
            exact (le_abs_self K₂).trans (le_max_right _ _)
        _ ≤ (C₁ + C₂) * w a * g a ^ (max K₁ |K₂|) := by
            rw [mul_assoc, mul_assoc]; gcongr; linarith

/-- The final elementary inequality. -/
private lemma key_ineq {A : ℝ} (hA : 0 < A) {k : ℕ} (hk : 2 * A + 2 ≤ k) {C₁ D x P : ℝ}
    (hC₁ : 0 ≤ C₁) (hx : Real.exp 1 ≤ x) (hx2 : 3 * Real.log x ^ (A + 1) ≤ x) (hP0 : 0 ≤ P)
    (hP : P ≤ D * Real.log x ^ (1 / 2 : ℝ)) :
    C₁ * x * P / (Real.log x ^ (-(A + 1)) * Real.log x ^ k) +
        (Real.log x + 2) * ((Real.exp (Real.log x ^ (-(A + 1))) - 1) * x + 1) ≤
      (C₁ * D + 7) * x / Real.log x ^ A := by
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  set L := Real.log x with hLdef
  have hL1 : 1 ≤ L := by rw [hLdef, Real.le_log_iff_exp_le hx0]; exact hx
  have hL0 : 0 < L := by linarith
  set h := L ^ (-(A + 1)) with hhdef
  have hh0 : 0 < h := Real.rpow_pos_of_pos hL0 _
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hD : 0 ≤ D := by
    by_contra hneg
    have : D * L ^ (1 / 2 : ℝ) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hL0 _)
    linarith
  -- term 1
  have hLk : L ^ k = L ^ (k : ℝ) := (Real.rpow_natCast L k).symm
  have hT1 : C₁ * x * P / (h * L ^ k) ≤ C₁ * D * x / L ^ A := by
    rw [hLk, div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : h * L ^ (k : ℝ) = L ^ ((k : ℝ) - (A + 1)) := by
      rw [hhdef, ← Real.rpow_add hL0]; ring_nf
    rw [e1]
    have e2 : L ^ (1 / 2 : ℝ) * L ^ A ≤ L ^ ((k : ℝ) - (A + 1)) := by
      rw [← Real.rpow_add hL0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc C₁ * x * P * L ^ A ≤ C₁ * x * (D * L ^ (1 / 2 : ℝ)) * L ^ A := by gcongr
      _ = C₁ * D * x * (L ^ (1 / 2 : ℝ) * L ^ A) := by ring
      _ ≤ C₁ * D * x * L ^ ((k : ℝ) - (A + 1)) := by gcongr
  -- term 2
  have hexp : Real.exp h - 1 ≤ 2 * h := by
    have := Real.abs_exp_sub_one_sub_id_le (x := h) (by rw [abs_of_pos hh0]; exact hh1)
    have h2 : h ^ 2 ≤ h := by nlinarith
    have := (abs_le.mp this).2
    linarith
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have h3 : (L + 2) * h ≤ 3 / L ^ A := by
    rw [hhdef, Real.rpow_neg hL0.le, Real.rpow_add hL0, Real.rpow_one, le_div_iff₀ hLA]
    field_simp
    nlinarith
  have h4 : L + 2 ≤ x / L ^ A := by
    rw [le_div_iff₀ hLA]
    have : L ^ (A + 1) = L ^ A * L := by rw [Real.rpow_add hL0, Real.rpow_one]
    nlinarith
  have hT2 : (L + 2) * ((Real.exp h - 1) * x + 1) ≤ 7 * x / L ^ A := by
    calc (L + 2) * ((Real.exp h - 1) * x + 1) ≤ (L + 2) * (2 * h * x + 1) := by
          gcongr
      _ = 2 * x * ((L + 2) * h) + (L + 2) := by ring
      _ ≤ 2 * x * (3 / L ^ A) + x / L ^ A := by gcongr
      _ = 7 * x / L ^ A := by ring
  calc C₁ * x * P / (h * L ^ k) + (L + 2) * ((Real.exp h - 1) * x + 1)
      ≤ C₁ * D * x / L ^ A + 7 * x / L ^ A := add_le_add hT1 hT2
    _ = (C₁ * D + 7) * x / L ^ A := by ring


/-- Eventually `e ≤ x`, `log(3 (log x)^B)^K ≤ (log x)^{1/4}`, `3 (log x)^{A+1} ≤ x` and
`D ≤ (log x)^{1/4}`. -/
private lemma eventually_bounds (A B K D : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∀ᶠ x : ℝ in atTop, Real.exp 1 ≤ x ∧
      Real.log (3 * Real.log x ^ B) ^ K ≤ Real.log x ^ (1 / 4 : ℝ) ∧
      3 * Real.log x ^ (A + 1) ≤ x ∧ D ≤ Real.log x ^ (1 / 4 : ℝ) := by
  have hE1 : ∀ᶠ y : ℝ in atTop, Real.log (3 * y ^ B) ^ K ≤ y ^ (1 / 4 : ℝ) := by
    have hc : (0 : ℝ) < 1 / (B + 1) ^ K := by positivity
    filter_upwards [(isLittleO_log_rpow_rpow_atTop K (by norm_num : (0 : ℝ) < 1 / 4)).bound hc,
      eventually_ge_atTop 3] with y hy hy3
    have hy0 : 0 < y := by linarith
    have hly : 1 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le hy0]
      exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hy3
    have hlog3 : Real.log 3 ≤ Real.log y := Real.log_le_log (by norm_num) hy3
    have hl : Real.log (3 * y ^ B) ≤ (B + 1) * Real.log y := by
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hy0 _).ne', Real.log_rpow hy0]
      nlinarith
    have hl0 : 0 ≤ Real.log (3 * y ^ B) :=
      Real.log_nonneg (by nlinarith [Real.one_le_rpow (by linarith : (1 : ℝ) ≤ y) hB])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] at hy
    calc Real.log (3 * y ^ B) ^ K ≤ ((B + 1) * Real.log y) ^ K :=
          Real.rpow_le_rpow hl0 hl hK
      _ = (B + 1) ^ K * Real.log y ^ K := Real.mul_rpow (by linarith) (by linarith)
      _ ≤ (B + 1) ^ K * (1 / (B + 1) ^ K * y ^ (1 / 4 : ℝ)) := by gcongr
      _ = y ^ (1 / 4 : ℝ) := by field_simp
  have hE4 : ∀ᶠ y : ℝ in atTop, D ≤ y ^ (1 / 4 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop D
  have hE2 : ∀ᶠ x : ℝ in atTop, 3 * Real.log x ^ (A + 1) ≤ x := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (A + 1) one_pos).bound
      (by norm_num : (0 : ℝ) < 1 / 3), eventually_ge_atTop 1] with x hx hx1
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
    linarith
  filter_upwards [Real.tendsto_log_atTop.eventually hE1, Real.tendsto_log_atTop.eventually hE4,
    hE2, eventually_ge_atTop (Real.exp 1)] with x h1 h4 h2 h0
  exact ⟨h0, h1, h2, h4⟩

/-- `∑_{n < N + 1} f n = f 0 + ∑_{1 ≤ n ≤ N} f n`. -/
private lemma sum_range_succ_eq_add_sum_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), f n = f 0 + ∑ n ∈ Finset.Icc 1 N, f n := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
  rfl

/-- **Prime number theorem with a power-of-logarithm error.** For every $A > 0$ there are $C > 0$
and $X_0$ such that $|\psi(x) - x| \le C x/(\log x)^A$ for all $x \ge X_0$, where
$\psi(x) = \sum_{n \le x} \Lambda(n)$.

Source: [H. Davenport, *Multiplicative Number Theory* (Chapter 18)][davenport1980multiplicative];
the proof here, by Perron's formula with the kernel $1/s^2$ on $\operatorname{Re} s = 1 + 1/\log x$
and integration by parts instead of a zero-free region, is derived here.

Source claims: the error there is the stronger $x \exp(-c\sqrt{\log x})$ for some $c > 0$. -/
theorem primeNumberTheoremLogPowerError :
    PrimeNumberTheoremLogPowerError := by
  intro A hA
  set k : ℕ := ⌈2 * A + 2⌉₊
  have hk : 2 * A + 2 ≤ k := Nat.le_ceil _
  obtain ⟨CZ, KZ, hCZ, hKZ, hZ⟩ := uniform_of_forall
    (fun s : ℂ => 1 < s.re ∧ s.re ≤ 2)
    (fun j s => ‖iteratedDeriv j (LSeries (fun n => (Λ n : ℂ) - 1)) s‖)
    (fun _ => 1) (fun s => Real.log (|s.im| + 3)) (fun _ _ => zero_le_one)
    (fun s _ => by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9; have := abs_nonneg s.im; linarith)
    (fun j => by
      obtain ⟨C, K, hC, hb⟩ := exists_norm_iteratedDeriv_LSeries_vonMangoldt_sub_one_le j
      exact ⟨C, K, hC, fun s hs => by simpa using hb s hs.1 hs.2⟩) k
  obtain ⟨CG, hCG, hG⟩ := exists_norm_sum_le_of_iteratedDeriv_le k hKZ
  set D : ℝ := CZ * Real.log 3 ^ KZ
  have hD : 0 ≤ D := by positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (eventually_bounds A 0 0 (D + 1) le_rfl le_rfl)
  refine ⟨CG * D + 8, X₀, by positivity, fun x hx => ?_⟩
  obtain ⟨hxe, -, hx2, hxD⟩ := hX₀ x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  set L := Real.log x with hL
  have hL1 : 1 ≤ L := by rw [hL, Real.le_log_iff_exp_le hx0]; exact hxe
  set h : ℝ := L ^ (-(A + 1))
  have hh0 : 0 < h := Real.rpow_pos_of_pos (by linarith) _
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  set a : ℕ → ℂ := fun n => (Λ n : ℂ) - 1
  have ha : ∀ n : ℕ, ‖a n‖ ≤ Real.log n + 1 := fun n => by
    simp only [a]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    linarith [vonMangoldt_le_log (n := n)]
  have hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s := fun s hs =>
    LSeriesSummable.sub (LSeriesSummable_vonMangoldt hs) ((LSeriesSummable_one_iff).mpr hs)
  have hbound := hG a 1 CZ x h le_rfl hCZ.le hxe hh0 hh1 ha hsum (fun j hj t => by
    have := hZ j hj ((1 + 1 / L : ℝ) + t * I) (by
      have h1 : 0 < L⁻¹ := inv_pos.mpr (by linarith)
      have h2 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      constructor <;> simp <;> linarith)
    simpa using this)
  have hlog3 : (1 : ℝ) * 3 = 3 := by norm_num
  rw [mul_comm 3 (1 : ℝ), hlog3] at hbound
  have hkey := key_ineq hA hk hCG.le hxe hx2 (P := CZ * Real.log 3 ^ KZ) (D := D) hD
    (by
      have : 1 ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      simp only [D]; nlinarith)
  have hmain : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤ (CG * D + 7) * x / L ^ A := by
    refine hbound.trans (le_of_eq_of_le ?_ hkey)
    ring
  -- from `∑ (Λ n - 1)` to `ψ(x) - x`
  have hsplit : ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n - x =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Λ n : ℝ) - 1)) + ((⌊x⌋₊ : ℝ) - x) := by
    rw [sum_range_succ_eq_add_sum_Icc, ArithmeticFunction.map_zero, zero_add,
      Finset.sum_sub_distrib]
    simp
  have hreal : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Λ n : ℝ) - 1)| = ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; push_cast; rfl
  have hfl : |(⌊x⌋₊ : ℝ) - x| ≤ 1 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [Nat.floor_le hx0.le])]
    linarith [Nat.lt_floor_add_one x]
  have hone : 1 ≤ x / L ^ A := by
    have hLA : 0 < L ^ A := Real.rpow_pos_of_pos (by linarith) _
    rw [le_div_iff₀ hLA]
    have : L ^ (A + 1) = L ^ A * L := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    nlinarith
  rw [hsplit]
  calc |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Λ n : ℝ) - 1)) + ((⌊x⌋₊ : ℝ) - x)|
      ≤ |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((Λ n : ℝ) - 1)| + |(⌊x⌋₊ : ℝ) - x| := abs_add_le _ _
    _ ≤ (CG * D + 7) * x / L ^ A + x / L ^ A := by
        rw [hreal]; exact add_le_add hmain (hfl.trans hone)
    _ = (CG * D + 8) * x / L ^ A := by ring


/-- **Siegel–Walfisz theorem for character sums.** For all $A, B > 0$ there are $C > 0$ and $X_0$
such that $|\sum_{n \le x} \chi(n)\Lambda(n)| \le C x/(\log x)^A$ for every $x \ge X_0$, every
$q$ with $1 \le q \le (\log x)^B$ and every non-principal Dirichlet character $\chi$ modulo $q$.

Sources: [A. Walfisz, *Zur additiven Zahlentheorie. II*][walfisz1936additiven];
[H. Davenport, *Multiplicative Number Theory* (Chapter 22)][davenport1980multiplicative]; the proof
here, which rests on Siegel's theorem and so gives no computable $C$, is derived here.

Source claims: the saving there is the stronger $\exp(-c\sqrt{\log x})$, with $c > 0$ depending
on $B$. -/
theorem siegelWalfiszCharacterBound :
    SiegelWalfiszCharacterBound := by
  intro A B hA hB
  set k : ℕ := ⌈2 * A + 2⌉₊
  have hk : 2 * A + 2 ≤ k := Nat.le_ceil _
  set ε : ℝ := 1 / (4 * B)
  have hε : 0 < ε := by positivity
  obtain ⟨CT, KT, hCT, hKT, hT⟩ := uniform_of_forall
    (fun p : (Σ q : ℕ, DirichletCharacter ℂ q × ℂ) =>
      1 ≤ p.1 ∧ p.2.1 ≠ 1 ∧ 1 < p.2.2.re ∧ p.2.2.re ≤ 2)
    (fun j p => ‖iteratedDeriv j (LSeries (fun n => p.2.1 n * (Λ n : ℂ))) p.2.2‖)
    (fun p => (p.1 : ℝ) ^ ε) (fun p => Real.log ((p.1 : ℝ) * (|p.2.2.im| + 3)))
    (fun p _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun p hp => by
      have hq : (1 : ℝ) ≤ p.1 := by exact_mod_cast hp.1
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9; have := abs_nonneg p.2.2.im; nlinarith)
    (fun j => by
      obtain ⟨C, K, hC, hb⟩ := exists_norm_iteratedDeriv_LSeries_twist_vonMangoldt_le hε j
      refine ⟨C, K, hC, fun p hp => ?_⟩
      have : NeZero p.1 := ⟨by have := hp.1; omega⟩
      exact hb p.1 p.2.1 hp.2.1 p.2.2 hp.2.2.1 hp.2.2.2) k
  obtain ⟨CG, hCG, hG⟩ := exists_norm_sum_le_of_iteratedDeriv_le k hKT
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (eventually_bounds A B KT 0 hB.le hKT)
  refine ⟨CG * CT + 7, X₀, by positivity, fun x hx q χ hq hqx hχ => ?_⟩
  obtain ⟨hxe, hx1, hx2, -⟩ := hX₀ x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  set L := Real.log x with hL
  have hL1 : 1 ≤ L := by rw [hL, Real.le_log_iff_exp_le hx0]; exact hxe
  set h : ℝ := L ^ (-(A + 1))
  have hh0 : 0 < h := Real.rpow_pos_of_pos (by linarith) _
  have hh1 : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set a : ℕ → ℂ := fun n => χ n * (Λ n : ℂ)
  have ha : ∀ n : ℕ, ‖a n‖ ≤ Real.log n + 1 := fun n => by
    simp only [a]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
    have h1 := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have h2 := vonMangoldt_le_log (n := n)
    nlinarith [vonMangoldt_nonneg (n := n), norm_nonneg (χ n)]
  have hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s := fun s hs =>
    χ.LSeriesSummable_twist_vonMangoldt hs
  have hbound := hG a q (CT * (q : ℝ) ^ ε) x h hq1 (by positivity) hxe hh0 hh1 ha hsum
    (fun j hj t => by
      have h1 : 0 < L⁻¹ := inv_pos.mpr (by linarith)
      have h2 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
      have := hT j hj ⟨q, χ, ((1 + 1 / L : ℝ) : ℂ) + t * I⟩
        ⟨hq, hχ, by simp; linarith, by simp; linarith⟩
      simpa [a] using this)
  -- the factor `q^ε log(3q)^K` is at most `(log x)^{1/2}`
  have hLB : 0 < L ^ B := Real.rpow_pos_of_pos (by linarith) _
  have hqε : (q : ℝ) ^ ε ≤ L ^ (1 / 4 : ℝ) := by
    calc (q : ℝ) ^ ε ≤ (L ^ B) ^ ε := Real.rpow_le_rpow (by positivity) hqx hε.le
      _ = L ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul (by linarith)]; congr 1; simp only [ε]; field_simp [hB.ne']
  have hl0 : 0 ≤ Real.log (3 * q) ^ KT := Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  have hlogq : Real.log (3 * q) ^ KT ≤ L ^ (1 / 4 : ℝ) := by
    refine le_trans ?_ hx1
    exact Real.rpow_le_rpow (Real.log_nonneg (by linarith))
      (Real.log_le_log (by positivity) (by linarith)) hKT
  have hP : CT * (q : ℝ) ^ ε * Real.log (3 * q) ^ KT ≤ CT * L ^ (1 / 2 : ℝ) := by
    have e : L ^ (1 / 2 : ℝ) = L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hqε hlogq hl0
      (Real.rpow_nonneg (by linarith) _)) hCT.le
  have hkey := key_ineq hA hk hCG.le hxe hx2
    (mul_nonneg (mul_nonneg hCT.le (Real.rpow_nonneg (by positivity) _)) hl0) hP
  have hmain : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n‖ ≤ (CG * CT + 7) * x / L ^ A := by
    refine hbound.trans (le_of_eq_of_le ?_ hkey)
    ring
  rw [sum_range_succ_eq_add_sum_Icc]
  simpa [a] using hmain

end MathlibExt.NumberTheory.SiegelWalfisz
