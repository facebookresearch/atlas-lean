/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Defs
public import MathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The Elliott–Halberstam estimate below level one half

The Bombieri–Vinogradov theorem, in the form
`MetaMathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovBound`, implies the dyadic
Elliott–Halberstam estimate `WantedExt.NumberTheory.Polymath8b.ElliottHalberstamAt θ` at every
level $0 < \theta < 1/2$.

For $x \ge 1$ put $y_1 = \lfloor 2x \rfloor$ and $y_0 = \lceil x \rceil - 1$. The von Mangoldt
sum over $x \le n \le 2x$ in a residue class is $\psi(y_1; q, a) - \psi(y_0; q, a)$; writing
$\psi(y; q, b) = y / \varphi(q) + e(y; q, b)$ with $|e(y; q, b)| = E(y; q, b)$, the main terms
cancel in the discrepancy, so $|\Delta(\Lambda_x; a \bmod q)| \le 4 E^{\ast\ast}(y_1; q)$. Summing
over $q \le Q(x) \le \sqrt{y_1} / (\log y_1)^{A + 5}$ bounds the averaged discrepancy by four
times the Bombieri–Vinogradov sum at $y_1$.

Sources: E. Bombieri, *On the large sieve*, Mathematika 12 (1965), 201-225; D. H. J. Polymath,
*Variants of the Selberg sieve, and bounded intervals containing many primes*,
arXiv:1407.4897v1, Claim 2.2 (the estimate $\mathrm{EH}[\vartheta]$) and Theorem 2.3 (the
Bombieri–Vinogradov theorem, giving $\mathrm{EH}[\vartheta]$ for $0 < \vartheta < 1/2$).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSmallGaps

open Filter Asymptotics MathlibExt.NumberTheory.PrimeDistribution
  MetaMathlibExt.NumberTheory.PrimeCounting

/-- The residue-class Chebyshev function at a natural number cutoff. -/
private theorem psiResidueClass_natCast_eq (q b y : ℕ) :
    Chebyshev.psiResidueClass ((b : ℕ) : ZMod q) (y : ℝ) =
      ∑ n ∈ Finset.Ioc 0 y,
        if n % q = b % q then ArithmeticFunction.vonMangoldt n else 0 := by
  unfold Chebyshev.psiResidueClass
  rw [Nat.floor_natCast]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply,
    Set.mem_ofPred_eq, ZMod.natCast_eq_natCast_iff']

/-- Differences of the residue-class Chebyshev function at natural cutoffs. -/
private theorem psiResidueClass_sub_eq (q b y₀ y₁ : ℕ) (h : y₀ ≤ y₁) :
    Chebyshev.psiResidueClass ((b : ℕ) : ZMod q) (y₁ : ℝ) -
        Chebyshev.psiResidueClass ((b : ℕ) : ZMod q) (y₀ : ℝ) =
      ∑ n ∈ Finset.Ioc y₀ y₁,
        if n % q = b % q then ArithmeticFunction.vonMangoldt n else 0 := by
  rw [psiResidueClass_natCast_eq, psiResidueClass_natCast_eq,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le y₀) h]
  ring

/-- Sums of the dyadic von Mangoldt function over a condition on positive indices. -/
private theorem dyadicVonMangoldt_sum_eq (x : ℝ) (hx : 0 < x) (P : ℕ → Prop)
    [DecidablePred P] :
    (dyadicVonMangoldt x).sum (fun n v => if 0 < n ∧ P n then v else 0) =
      ∑ n ∈ Finset.Ioc (⌈x⌉₊ - 1) ⌊2 * x⌋₊,
        if P n then ArithmeticFunction.vonMangoldt n else 0 := by
  unfold dyadicVonMangoldt
  rw [Finsupp.onFinset_sum _ (fun n => by simp)]
  have hc : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
  have hIoc : Finset.Ioc (⌈x⌉₊ - 1) ⌊2 * x⌋₊ =
      (Finset.Icc 1 ⌊2 * x⌋₊).filter (fun n => ⌈x⌉₊ ≤ n) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hIoc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h0 : 0 < n := (Finset.mem_Icc.mp hn).1
  have hiff : x ≤ (n : ℝ) ↔ ⌈x⌉₊ ≤ n := Nat.ceil_le.symm
  simp only [hn, true_and, h0, hiff]
  split_ifs <;> rfl

/-- Splitting a sum over integers coprime to `q` into the coprime residue classes. -/
private theorem sum_coprime_eq_sum_classes (q : ℕ) (hq : 0 < q) (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ s, (if Nat.Coprime n q then f n else 0) =
      ∑ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
        ∑ n ∈ s, if n % q = b % q then f n else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hb : ∀ b ∈ (Finset.range q).filter (fun b => Nat.Coprime b q),
      (if n % q = b % q then f n else 0) = if n % q = b then f n else 0 := by
    intro b hb
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)]
  have key : Nat.Coprime (n % q) q ↔ Nat.Coprime n q := by
    unfold Nat.Coprime
    rw [← Nat.gcd_rec, Nat.gcd_comm]
  rw [Finset.sum_congr rfl hb, Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_range, Nat.mod_lt n hq, true_and, key]

/-- An element of a finite family is at most its maximum, read with default `0`. -/
private theorem le_image_max_unbotD {s : Finset ℕ} {f : ℕ → ℝ} {a : ℕ} (ha : a ∈ s) :
    f a ≤ (s.image f).max.unbotD 0 := by
  obtain ⟨m, hm⟩ := Finset.max_of_mem (Finset.mem_image_of_mem f ha)
  rw [hm, WithBot.unbotD_coe]
  exact Finset.le_max_of_eq (Finset.mem_image_of_mem f ha) hm

/-- The maximum of a nonnegative finite family, read with default `0`, is nonnegative. -/
private theorem image_max_unbotD_nonneg {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    0 ≤ (s.image f).max.unbotD 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · exact (hf a ha).trans (le_image_max_unbotD ha)

private theorem maxUpToError_nonneg (x q : ℕ) : 0 ≤ bombieriVinogradovMaxUpToError x q := by
  unfold bombieriVinogradovMaxUpToError
  refine image_max_unbotD_nonneg fun y _ => ?_
  unfold bombieriVinogradovMaxResidueError
  exact image_max_unbotD_nonneg fun a _ => abs_nonneg _

private theorem residueError_le_maxUpToError {y y₁ q b : ℕ} (hy : y ≤ y₁) (hb : b < q)
    (hcop : Nat.Coprime b q) :
    bombieriVinogradovResidueError y q b ≤ bombieriVinogradovMaxUpToError y₁ q := by
  have h1 : bombieriVinogradovResidueError y q b ≤ bombieriVinogradovMaxResidueError y q := by
    unfold bombieriVinogradovMaxResidueError
    exact le_image_max_unbotD (f := fun a => bombieriVinogradovResidueError y q a)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hcop⟩)
  refine h1.trans ?_
  unfold bombieriVinogradovMaxUpToError
  exact le_image_max_unbotD (f := fun y => bombieriVinogradovMaxResidueError y q)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hy))

/-- The discrepancy of the dyadic von Mangoldt function in a coprime class is at most four
times the maximal residue-class error up to `⌊2x⌋`. -/
private theorem abs_discrepancy_dyadicVonMangoldt_le (x : ℝ) (hx : 1 ≤ x) (n : ℕ) (hn : 0 < n)
    (a : (ZMod n)ˣ) :
    |discrepancy (dyadicVonMangoldt x) ⟨n, hn⟩ a.val.val| ≤
      4 * bombieriVinogradovMaxUpToError ⌊2 * x⌋₊ n := by
  have hx0 : 0 < x := by linarith
  have : NeZero n := ⟨hn.ne'⟩
  set a0 : ℕ := a.val.val with ha0_def
  set y₀ : ℕ := ⌈x⌉₊ - 1 with hy₀
  set y₁ : ℕ := ⌊2 * x⌋₊ with hy₁
  set M : ℝ := bombieriVinogradovMaxUpToError y₁ n with hM
  have hy : y₀ ≤ y₁ := by
    have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
    have h2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
    have h3 : ⌈x⌉₊ ≤ y₁ := Nat.le_floor h2
    omega
  set T : Finset ℕ := (Finset.range n).filter (fun b => Nat.Coprime b n) with hT
  set φ : ℝ := (n.totient : ℝ) with hφ_def
  have hφ : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hcard : (T.card : ℝ) = φ := by
    rw [hφ_def, Nat.totient_eq_card_coprime]
    exact congrArg (fun s : Finset ℕ => (s.card : ℝ))
      (Finset.filter_congr fun b _ => Nat.coprime_comm)
  let ψ : ℕ → ℕ → ℝ := fun y b => Chebyshev.psiResidueClass ((b : ℕ) : ZMod n) (y : ℝ)
  let e : ℕ → ℕ → ℝ := fun y b => ψ y b - (y : ℝ) / φ
  have hE : ∀ y ≤ y₁, ∀ b ∈ T, |e y b| ≤ M := fun y hy' b hb =>
    residueError_le_maxUpToError hy' (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
      (Finset.mem_filter.mp hb).2
  have ha0 : a0 ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ZMod.val_coe_unit_coprime a⟩
  have hnum : (dyadicVonMangoldt x).sum (fun m v => if 0 < m ∧ m % n = a0 % n then v else 0) =
      ψ y₁ a0 - ψ y₀ a0 := by
    rw [dyadicVonMangoldt_sum_eq x hx0 (fun m => m % n = a0 % n)]
    exact (psiResidueClass_sub_eq n a0 y₀ y₁ hy).symm
  have hden : (dyadicVonMangoldt x).sum (fun m v => if 0 < m ∧ Nat.Coprime m n then v else 0) =
      ∑ b ∈ T, (ψ y₁ b - ψ y₀ b) := by
    rw [dyadicVonMangoldt_sum_eq x hx0 (fun m => Nat.Coprime m n),
      sum_coprime_eq_sum_classes n hn]
    exact Finset.sum_congr rfl fun b _ => (psiResidueClass_sub_eq n b y₀ y₁ hy).symm
  have hsum : ∑ b ∈ T, (ψ y₁ b - ψ y₀ b) =
      ∑ b ∈ T, (e y₁ b - e y₀ b) + ((y₁ : ℝ) - y₀) := by
    have h2 : ∀ b ∈ T, ψ y₁ b - ψ y₀ b = (e y₁ b - e y₀ b) + ((y₁ : ℝ) - y₀) / φ := by
      intro b _
      simp only [e]
      ring
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp
  have key : discrepancy (dyadicVonMangoldt x) ⟨n, hn⟩ a0 =
      (e y₁ a0 - e y₀ a0) - (∑ b ∈ T, (e y₁ b - e y₀ b)) / φ := by
    have hd : discrepancy (dyadicVonMangoldt x) ⟨n, hn⟩ a0 =
        (dyadicVonMangoldt x).sum (fun m v => if 0 < m ∧ m % n = a0 % n then v else 0) -
          (dyadicVonMangoldt x).sum (fun m v => if 0 < m ∧ Nat.Coprime m n then v else 0) / φ :=
      rfl
    have he : ∀ y b, e y b = ψ y b - (y : ℝ) / φ := fun _ _ => rfl
    rw [hd, hnum, hden, hsum, he y₁ a0, he y₀ a0]
    ring
  set S : ℝ := ∑ b ∈ T, (e y₁ b - e y₀ b) with hS_def
  have hS : |S| ≤ φ * (2 * M) := by
    calc |S| ≤ ∑ b ∈ T, |e y₁ b - e y₀ b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ T, 2 * M := by
        refine Finset.sum_le_sum fun b hb => ?_
        have h1 := abs_le.mp (hE y₁ le_rfl b hb)
        have h2 := abs_le.mp (hE y₀ hy b hb)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      _ = φ * (2 * M) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hSφ : |S / φ| ≤ 2 * M := by
    rw [abs_div, abs_of_pos hφ, div_le_iff₀ hφ]
    linarith
  rw [key]
  have h1 := abs_le.mp (hE y₁ le_rfl a0 ha0)
  have h2 := abs_le.mp (hE y₀ hy a0 ha0)
  have h3 := abs_le.mp hSφ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The averaged discrepancy of the dyadic von Mangoldt function is at most four times the
Bombieri–Vinogradov sum at `⌊2x⌋` when the cutoff is in the Bombieri–Vinogradov range. -/
private theorem averagedDiscrepancy_dyadicVonMangoldt_le (x : ℝ) (hx : 1 ≤ x) (Q : ℕ) (A : ℝ)
    (hQ : (Q : ℝ) ≤ √(⌊2 * x⌋₊ : ℝ) / Real.log (⌊2 * x⌋₊ : ℝ) ^ (A + 5))
    (hQ' : Q ≤ ⌊2 * x⌋₊) :
    averagedDiscrepancy (dyadicVonMangoldt x) Q ≤ 4 * bombieriVinogradovSum ⌊2 * x⌋₊ A := by
  unfold averagedDiscrepancy bombieriVinogradovSum
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Icc 1 Q) ?_ ?_)
  · refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hq0 : 0 < q := hq1
    have hqc := (Nat.cast_le (α := ℝ)).mpr hqQ |>.trans hQ
    simp only [hq0, hqc, and_self, ↓reduceDIte, ↓reduceIte]
    have : NeZero q := ⟨hq0.ne'⟩
    exact ciSup_le fun a => abs_discrepancy_dyadicVonMangoldt_le x hx q hq0 a
  · intro q hq
    have := Finset.mem_Icc.mp hq
    exact Finset.mem_range.mpr (by omega)
  · intro q _ _
    refine mul_nonneg (by norm_num) ?_
    split_ifs
    · exact maxUpToError_nonneg _ _
    · exact le_rfl

/-- **Elliott–Halberstam estimate below level one half.** If the Bombieri–Vinogradov bound
`MetaMathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovBound` holds, then for every real
$\theta$ with $0 < \theta < 1/2$ the dyadic Elliott–Halberstam estimate at level $\theta$ holds: for
every cutoff $Q(x) \ll_\varepsilon x^{\theta + \varepsilon}$ and every $A \ge 1$ there is $C > 0$
with
$$\sum_{1 \le q \le Q(x)} \max_{(a, q) = 1} |\Delta(\Lambda_x; a \bmod q)| \le
\frac{C x}{(\log x)^A}$$
for all sufficiently large $x$, where $\Lambda_x$ is the von Mangoldt function restricted to
$x \le n \le 2x$.

Source: D. H. J. Polymath, *Variants of the Selberg sieve, and bounded intervals containing many
primes*, arXiv:1407.4897v1, Claim 2.2 (the estimate) and Theorem 2.3 (the Bombieri–Vinogradov
theorem gives it for every $0 < \theta < 1/2$). -/
theorem elliottHalberstamAt_of_bombieriVinogradovBound
    (h : MetaMathlibExt.NumberTheory.PrimeCounting.BombieriVinogradovBound) :
    ∀ θ : ℝ, 0 < θ → θ < 1 / 2 → WantedExt.NumberTheory.Polymath8b.ElliottHalberstamAt θ := by
  intro θ hθ hθ2 Q hQ A hA
  obtain ⟨C, x₀, hC, hBV⟩ := h A (by linarith)
  set δ : ℝ := (1 / 2 - θ) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨C₀, hC₀, hO⟩ := (hQ δ hδ0).exists_pos
  rw [isBigOWith_iff] at hO
  have hgrowth : ∀ᶠ y : ℝ in atTop,
      C₀ * y ^ (θ + δ) ≤ √y / Real.log y ^ (A + 5) ∧ 1 ≤ Real.log y := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (A + 5) hδ0).def (inv_pos.mpr hC₀)
    filter_upwards [hlo, eventually_ge_atTop (Real.exp 1)] with y hy hye
    have hy1 : 1 ≤ y := le_trans (Real.one_le_exp (by norm_num)) hye
    have hy0 : 0 < y := by linarith
    have hlog : 1 ≤ Real.log y := by rw [Real.le_log_iff_exp_le hy0]; exact hye
    have hL : 0 < Real.log y ^ (A + 5) := Real.rpow_pos_of_pos (by linarith) _
    refine ⟨?_, hlog⟩
    rw [Real.norm_of_nonneg hL.le, Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _)] at hy
    rw [le_div_iff₀ hL, Real.sqrt_eq_rpow]
    have hp : 0 ≤ C₀ * y ^ (θ + δ) := by positivity
    calc C₀ * y ^ (θ + δ) * Real.log y ^ (A + 5)
        ≤ C₀ * y ^ (θ + δ) * (C₀⁻¹ * y ^ δ) := mul_le_mul_of_nonneg_left hy hp
      _ = y ^ (θ + δ) * y ^ δ := by
        rw [mul_mul_mul_comm, mul_inv_cancel₀ hC₀.ne', one_mul]
      _ = y ^ (θ + δ + δ) := (Real.rpow_add hy0 _ _).symm
      _ ≤ y ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 (by rw [hδ]; linarith)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp hgrowth
  refine ⟨8 * C, by positivity, ?_⟩
  filter_upwards [hO, eventually_ge_atTop (max (max Y 3) (x₀ : ℝ))] with x hOx hx
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hx)
  have hxY : Y ≤ x := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hx)
  have hxx₀ : (x₀ : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  set y₁ : ℕ := ⌊2 * x⌋₊ with hy₁
  have hy₁le : (y₁ : ℝ) ≤ 2 * x := Nat.floor_le (by linarith)
  have hy₁ge : x ≤ (y₁ : ℝ) := by
    have := Nat.lt_floor_add_one (2 * x)
    linarith
  obtain ⟨hgy, hlogy⟩ := hY y₁ (by linarith)
  have hQx : (Q x : ℝ) ≤ C₀ * (y₁ : ℝ) ^ (θ + δ) := by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (by positivity)] at hOx
    calc (Q x : ℝ) ≤ C₀ * (x ^ δ * x ^ θ) := hOx
      _ = C₀ * x ^ (θ + δ) := by rw [← Real.rpow_add hx0, add_comm]
      _ ≤ C₀ * (y₁ : ℝ) ^ (θ + δ) := by gcongr
  have hQ1 : (Q x : ℝ) ≤ √(y₁ : ℝ) / Real.log (y₁ : ℝ) ^ (A + 5) := hQx.trans hgy
  have hQ2 : Q x ≤ y₁ := by
    have hL1 : 1 ≤ Real.log (y₁ : ℝ) ^ (A + 5) := Real.one_le_rpow hlogy (by linarith)
    have hs : √(y₁ : ℝ) ≤ y₁ := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have : (Q x : ℝ) ≤ y₁ := hQ1.trans ((div_le_self (Real.sqrt_nonneg _) hL1).trans hs)
    exact_mod_cast this
  have hy₁x₀ : x₀ ≤ y₁ := by exact_mod_cast hxx₀.trans hy₁ge
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlogle : Real.log x ≤ Real.log y₁ := Real.log_le_log hx0 hy₁ge
  calc averagedDiscrepancy (dyadicVonMangoldt x) (Q x)
      ≤ 4 * bombieriVinogradovSum y₁ A :=
        averagedDiscrepancy_dyadicVonMangoldt_le x (by linarith) (Q x) A hQ1 hQ2
    _ ≤ 4 * (C * y₁ / Real.log y₁ ^ A) := by
        gcongr
        exact hBV y₁ hy₁x₀
    _ ≤ 4 * (C * (2 * x) / Real.log x ^ A) := by
        gcongr 4 * ?_
        exact div_le_div₀ (by positivity) (by gcongr) (Real.rpow_pos_of_pos hlogx A)
          (Real.rpow_le_rpow hlogx.le hlogle (by linarith))
    _ = 8 * C * x / Real.log x ^ A := by ring

end MathlibExt.NumberTheory.MaynardSmallGaps
