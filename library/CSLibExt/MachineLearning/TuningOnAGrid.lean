/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.HedgeTuning
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# How finely a step must be tuned

Many guarantees have the form $A/\eta^p + B\eta^s$ in a step size $\eta > 0$: small steps learn
slowly, large ones are noisy. The best step depends on $A$ and $B$, which are often not known. How
much of the guarantee is lost with a step that is wrong by a factor, and how many values must one
try?

Let $A, B, p, s > 0$, let $f(\eta) = A/\eta^p + B\eta^s$ for $\eta > 0$, with real powers, and let
$\eta^* = (pA/(sB))^{1/(p+s)}$, the step at which the two terms balance. The usual case is
$p = s = 1$, where $f(\eta) = A/\eta + B\eta$ and $\eta^* = \sqrt{A/B}$.

* `twoTermBound`: the guarantee $f(\eta) = A/\eta^p + B\eta^s$.
* `balancedStep`: the step $\eta^* = (pA/(sB))^{1/(p+s)}$.
* `excessFactor`: the factor $F_{p,s}(\rho) = (s\rho^{-p} + p\rho^s)/(p + s)$.
* `bound_off_by_a_factor`: for $A, B, p, s > 0$ and $\rho > 0$,
  $f(\rho\eta^*) = F_{p,s}(\rho)\, f(\eta^*)$; the factor is at least $1$, equal to $1$ only at
  $\rho = 1$, decreasing for $\rho \le 1$ and increasing for $\rho \ge 1$, so $\eta^*$ gives the
  least value of $f$.
* `factor_for_equal_powers`: for $p = s = 1$,
  $F_{1,1}(\rho) = (\rho + 1/\rho)/2 = \cosh(\log \rho)$, and $F_{1,1}(2) = F_{1,1}(1/2) = 5/4$.
* `coarse_grid_is_enough`: for $p = s = 1$, $A, B > 0$, $q > 1$ and $\eta^* \in [a, b]$ with
  $a > 0$, a grid $a, aq, \dots, aq^m$ with $aq^m \ge b$, for which
  $m = \lceil \log(b/a)/\log q \rceil$ suffices, has a step within the factor
  $(\sqrt q + 1/\sqrt q)/2$ of the best guarantee, and this factor is reached when $\eta^*$ is the
  geometric mean of two consecutive grid points.
* `one_value_for_an_interval`: for $p = s = 1$ and $0 < a \le b$, the step $\sqrt{ab}$ is within the
  factor $(\sqrt{b/a} + \sqrt{a/b})/2$ of the best guarantee whenever $\eta^* \in [a, b]$, and no
  other step has this worst-case factor.
* `hedge_learning_rate_off_by_a_factor`: for Hedge with $n \ge 2$ experts and $T \ge 1$ rounds of
  losses in $[0, 1]$, the learning rate $\rho\sqrt{8\log n/T}$ has regret at most
  $\frac{\rho + 1/\rho}{2}\sqrt{T\log n/2}$, and a grid of ratio $q$ around $\sqrt{8\log n/T}$ has a
  learning rate within the factor $(\sqrt q + 1/\sqrt q)/2$ of the tuned guarantee.

**Reading.** These are statements on a guarantee of the form $A/\eta^p + B\eta^s$, not on the actual
regret or error. Such a guarantee is flat near its best step: for $p = s = 1$ a step off by the
factor $\rho$ multiplies it by $(\rho + 1/\rho)/2$, so for $p = s = 1$ a step twice too large or
twice too small raises the guarantee by $25\,\%$. For $p = s = 1$ and a best step known to lie in
$[a, b]$, a multiplicative grid of ratio $q > 1$, with fewer than $2 + \log(b/a)/\log q$ points, has
a step within the factor $(\sqrt q + 1/\sqrt q)/2$ of the best guarantee: $3/(2\sqrt 2)$ for $q = 2$
and $5/4$ for $q = 4$, and no finer grid improves on the ratio $2$ by more than the factor
$3/(2\sqrt 2)$, since no step does better than the balanced step. With nothing but such an interval
and $p = s = 1$, the geometric mean $\sqrt{ab}$ of its ends is the only step with the smallest
worst-case factor $(\sqrt{b/a} + \sqrt{a/b})/2$; for $a < b$ this factor is above $1$, and for
$a = b$ it is $1$. For Hedge with $n \ge 2$ experts and $T \ge 1$ rounds of losses in $[0, 1]$, a
learning rate twice or half the tuned one keeps the guarantee on the regret within $5/4$ of the
tuned guarantee $\sqrt{T\log n/2}$.

**Not claimed:** how to choose among the grid points without looking at the data, guarantees of
another form, or steps that change with time.

## References

* N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*, Cambridge University Press,
  2006, Chapter 2 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.TuningOnAGrid

open Real Set

/-- **A guarantee with two terms in the step.** For real numbers $A$, $B$, $p$, $s$ and a step
$\eta > 0$,

$$f(\eta) = \frac{A}{\eta^p} + B\, \eta^s,$$

with real powers. For $A, B, p, s > 0$ the first term falls and the second grows with $\eta$, as in
a guarantee in which small steps learn slowly and large ones are noisy.

Source: introduced here. -/
noncomputable def twoTermBound (A B p s η : ℝ) : ℝ := A / η ^ p + B * η ^ s

/-- **The balanced step.** For real numbers $A$, $B$, $p$, $s$,

$$\eta^* = \Bigl(\frac{pA}{sB}\Bigr)^{1/(p+s)},$$

with real powers. For $A, B, p, s > 0$ it is the step $\eta > 0$ at which $pA/\eta^p = sB\eta^s$.

Source: introduced here. -/
noncomputable def balancedStep (A B p s : ℝ) : ℝ := (p * A / (s * B)) ^ (1 / (p + s))

/-- **The factor of a step off by a ratio.** For real numbers $p$, $s$ and $\rho > 0$,

$$F_{p,s}(\rho) = \frac{s\, \rho^{-p} + p\, \rho^s}{p + s},$$

with real powers.

Source: introduced here. -/
noncomputable def excessFactor (p s ρ : ℝ) : ℝ := (s * ρ ^ (-p) + p * ρ ^ s) / (p + s)

-- The derivative of the factor.
private theorem hasDerivAt_excessFactor {p s ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (excessFactor p s)
      ((s * (-p * ρ ^ (-p - 1)) + p * (s * ρ ^ (s - 1))) / (p + s)) ρ := by
  have h1 := Real.hasDerivAt_rpow_const (p := -p) (Or.inl hρ.ne')
  have h2 := Real.hasDerivAt_rpow_const (p := s) (Or.inl hρ.ne')
  exact (((h1.const_mul s).add (h2.const_mul p)).div_const (p + s))

-- The sign of the derivative of the factor: negative below `1`, positive above.
private theorem deriv_excessFactor_sign {p s ρ : ℝ} (hp : 0 < p) (hs : 0 < s) (hρ : 0 < ρ) :
    (ρ < 1 → deriv (excessFactor p s) ρ < 0) ∧ (1 < ρ → 0 < deriv (excessFactor p s) ρ) := by
  rw [(hasDerivAt_excessFactor hρ).deriv]
  have hps : 0 < p + s := by linarith
  have e : (s * (-p * ρ ^ (-p - 1)) + p * (s * ρ ^ (s - 1))) / (p + s) =
      p * s * (ρ ^ (s - 1) - ρ ^ (-p - 1)) / (p + s) := by ring
  rw [e]
  have hexp : -p - 1 < s - 1 := by linarith
  constructor
  · intro h1
    have := Real.rpow_lt_rpow_of_exponent_gt hρ h1 hexp
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hp hs) (by linarith)) hps
  · intro h1
    have := Real.rpow_lt_rpow_of_exponent_lt h1 hexp
    exact div_pos (mul_pos (mul_pos hp hs) (by linarith)) hps

-- The factor at `1`.
private theorem excessFactor_one {p s : ℝ} (hp : 0 < p) (hs : 0 < s) : excessFactor p s 1 = 1 := by
  simp only [excessFactor, Real.one_rpow, mul_one]
  rw [add_comm s p, div_self (by linarith)]

/-- **For $A, B, p, s > 0$ and every $\rho > 0$, the guarantee $f(\eta) = A/\eta^p + B\eta^s$ at the
step $\rho\eta^*$ is $F_{p,s}(\rho) = (s\rho^{-p} + p\rho^s)/(p + s)$ times its value at the
balanced step $\eta^* = (pA/(sB))^{1/(p+s)}$, a factor that depends on $\rho$ alone; it is at least
$1$, equal to $1$ only at $\rho = 1$, decreasing for $0 < \rho \le 1$ and increasing for
$\rho \ge 1$, so that $\eta^*$ gives the least value of $f$ on the steps $\eta > 0$.** Let
$A, B, p, s > 0$, let $f(\eta) = A/\eta^p + B\eta^s$ for $\eta > 0$, with real powers, and let
$\eta^* = (pA/(sB))^{1/(p+s)}$ be the balanced step. Let
$F_{p,s}(\rho) = (s\rho^{-p} + p\rho^s)/(p + s)$ for $\rho > 0$. Then:

1. $\eta^* > 0$;
2. $f(\eta^*) > 0$;
3. $f(\rho\eta^*) = F_{p,s}(\rho)\, f(\eta^*)$ for every $\rho > 0$;
4. $F_{p,s}(\rho) \ge 1$ for every $\rho > 0$;
5. $F_{p,s}(\rho) = 1$ exactly when $\rho = 1$, for $\rho > 0$;
6. $F_{p,s}$ is strictly decreasing on $(0, 1]$;
7. $F_{p,s}$ is strictly increasing on $[1, \infty)$;
8. $f(\eta^*) \le f(\eta)$ for every $\eta > 0$.

Source: derived here. -/
theorem bound_off_by_a_factor {A B p s : ℝ} (hA : 0 < A) (hB : 0 < B) (hp : 0 < p)
    (hs : 0 < s) :
    0 < balancedStep A B p s ∧ 0 < twoTermBound A B p s (balancedStep A B p s) ∧
    (∀ ρ, 0 < ρ → twoTermBound A B p s (ρ * balancedStep A B p s) =
      excessFactor p s ρ * twoTermBound A B p s (balancedStep A B p s)) ∧
    (∀ ρ, 0 < ρ → 1 ≤ excessFactor p s ρ) ∧
    (∀ ρ, 0 < ρ → (excessFactor p s ρ = 1 ↔ ρ = 1)) ∧
    StrictAntiOn (excessFactor p s) (Ioc 0 1) ∧ StrictMonoOn (excessFactor p s) (Ici 1) ∧
    (∀ η, 0 < η → twoTermBound A B p s (balancedStep A B p s) ≤ twoTermBound A B p s η) := by
  have hps : 0 < p + s := by linarith
  set e := balancedStep A B p s with he_def
  have he : 0 < e := Real.rpow_pos_of_pos (by positivity) _
  have hepow : e ^ (p + s) = p * A / (s * B) := by
    rw [he_def, balancedStep, ← Real.rpow_mul (by positivity), one_div,
      inv_mul_cancel₀ hps.ne', Real.rpow_one]
  have hsplit : e ^ (p + s) = e ^ p * e ^ s := Real.rpow_add he p s
  have hEp : 0 < e ^ p := Real.rpow_pos_of_pos he p
  have hEs : 0 < e ^ s := Real.rpow_pos_of_pos he s
  have hprod : s * B * (e ^ p * e ^ s) = p * A := by
    rw [← hsplit, hepow]
    field_simp
  have key : A / e ^ p = s * (B * e ^ s) / p := by
    rw [div_eq_div_iff hEp.ne' hp.ne']
    linear_combination -hprod
  have hf : twoTermBound A B p s e = B * e ^ s * (p + s) / p := by
    rw [twoTermBound, key]
    field_simp
    ring
  have hfpos : 0 < twoTermBound A B p s e := by
    rw [hf]
    exact div_pos (mul_pos (mul_pos hB hEs) hps) hp
  have hfactor : ∀ ρ, 0 < ρ → twoTermBound A B p s (ρ * e) =
      excessFactor p s ρ * twoTermBound A B p s e := by
    intro ρ hρ
    have hRp : 0 < ρ ^ p := Real.rpow_pos_of_pos hρ p
    rw [twoTermBound, Real.mul_rpow hρ.le he.le, Real.mul_rpow hρ.le he.le, hf, excessFactor,
      Real.rpow_neg hρ.le]
    rw [show A / (ρ ^ p * e ^ p) = (A / e ^ p) / ρ ^ p by
      field_simp, key]
    field_simp
  have hcont : ∀ D : Set ℝ, (∀ x ∈ D, 0 < x) → ContinuousOn (excessFactor p s) D :=
    fun D hD x hx => (hasDerivAt_excessFactor (p := p) (s := s) (hD x hx)).continuousAt
      |>.continuousWithinAt
  have hanti : StrictAntiOn (excessFactor p s) (Ioc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) (hcont _ fun x hx => hx.1) ?_
    intro x hx
    rw [interior_Ioc] at hx
    exact (deriv_excessFactor_sign hp hs hx.1).1 hx.2
  have hmono : StrictMonoOn (excessFactor p s) (Ici 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1)
      (hcont _ fun x hx => lt_of_lt_of_le one_pos hx) ?_
    intro x hx
    rw [interior_Ici] at hx
    exact (deriv_excessFactor_sign hp hs (lt_trans one_pos hx)).2 hx
  have hgt : ∀ ρ, 0 < ρ → ρ ≠ 1 → 1 < excessFactor p s ρ := by
    intro ρ hρ hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hanti ⟨hρ, h.le⟩ ⟨one_pos, le_rfl⟩ h
      rwa [excessFactor_one hp hs] at this
    · have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h
      rwa [excessFactor_one hp hs] at this
  have hge : ∀ ρ, 0 < ρ → 1 ≤ excessFactor p s ρ := by
    intro ρ hρ
    by_cases h : ρ = 1
    · rw [h, excessFactor_one hp hs]
    · exact (hgt ρ hρ h).le
  refine ⟨he, hfpos, hfactor, hge, fun ρ hρ => ⟨fun h => ?_, fun h => by
    rw [h, excessFactor_one hp hs]⟩, hanti, hmono, fun η hη => ?_⟩
  · by_contra hne
    exact (hgt ρ hρ hne).ne' h
  · have h := hfactor (η / e) (div_pos hη he)
    rw [div_mul_cancel₀ η he.ne'] at h
    rw [h]
    exact le_mul_of_one_le_left hfpos.le (hge _ (div_pos hη he))

/-- **For the powers $p = s = 1$ and $\rho > 0$, the factor is
$F_{1,1}(\rho) = (\rho + 1/\rho)/2 = \cosh(\log \rho)$, and a step twice too large or twice too
small gives $5/4$ times the best guarantee.** Let $F_{1,1}(\rho) = (\rho^{-1} + \rho)/2$ for
$\rho > 0$, the factor of a step off by the ratio $\rho$ for the guarantee $A/\eta + B\eta$ with
$A, B > 0$. Then:

1. $F_{1,1}(\rho) = (\rho + 1/\rho)/2$;
2. $F_{1,1}(\rho) = \cosh(\log \rho)$, with $\log$ the natural logarithm;
3. $F_{1,1}(2) = 5/4$;
4. $F_{1,1}(1/2) = 5/4$.

Source: derived here. -/
theorem factor_for_equal_powers {ρ : ℝ} (hρ : 0 < ρ) :
    excessFactor 1 1 ρ = (ρ + 1 / ρ) / 2 ∧ excessFactor 1 1 ρ = cosh (log ρ) ∧
    excessFactor 1 1 2 = 5 / 4 ∧ excessFactor 1 1 (1 / 2) = 5 / 4 := by
  have h : ∀ x : ℝ, 0 < x → excessFactor 1 1 x = (x + 1 / x) / 2 := fun x hx => by
    simp only [excessFactor, Real.rpow_neg hx.le, Real.rpow_one]
    field_simp
    ring
  refine ⟨h ρ hρ, ?_, ?_, ?_⟩
  · rw [h ρ hρ, Real.cosh_log hρ, one_div]
  · rw [h 2 two_pos]; norm_num
  · rw [h (1 / 2) (by norm_num)]; norm_num

-- For equal powers the balanced step is `√(A / B)`.
private theorem balancedStep_one_one (A B : ℝ) : balancedStep A B 1 1 = √(A / B) := by
  rw [balancedStep, Real.sqrt_eq_rpow, one_mul, one_mul]
  norm_num

-- For equal powers the bound at `η` is `cosh (log (η / η*))` times the bound at `η*`.
private theorem bound_eq_cosh {A B η : ℝ} (hA : 0 < A) (hB : 0 < B) (hη : 0 < η) :
    twoTermBound A B 1 1 η =
      cosh (log (η / balancedStep A B 1 1)) * twoTermBound A B 1 1 (balancedStep A B 1 1) := by
  obtain ⟨he, -, hfac, -⟩ := bound_off_by_a_factor hA hB one_pos one_pos
  have h := hfac (η / balancedStep A B 1 1) (div_pos hη he)
  rw [div_mul_cancel₀ η he.ne'] at h
  rw [h, (factor_for_equal_powers (div_pos hη he)).2.1]

-- `(√q + 1 / √q) / 2 = cosh (log q / 2)` for `q > 0`.
private theorem half_sqrt_add_inv {q : ℝ} (hq : 0 < q) :
    (√q + 1 / √q) / 2 = cosh (log q / 2) := by
  rw [← Real.log_sqrt hq.le, Real.cosh_log (Real.sqrt_pos.2 hq), one_div]

/-- **For the guarantee $f(\eta) = A/\eta + B\eta$ with $A, B > 0$, a ratio $q > 1$ and
$0 < a \le b$ with $a \le \eta^* = \sqrt{A/B} \le b$, every grid $a, aq, \dots, aq^m$ with
$aq^m \ge b$ contains a step with at most $(\sqrt q + 1/\sqrt q)/2$ times the best guarantee
$f(\eta^*)$; the number $m = \lceil \log(b/a)/\log q \rceil$ has $aq^m \ge b$ and
$m < 1 + \log(b/a)/\log q$; and when $\eta^*$ is the geometric mean of two consecutive grid points,
no grid point does better than this factor.** Let $A, B > 0$, let $f(\eta) = A/\eta + B\eta$ for
$\eta > 0$, the case $p = s = 1$, and let $\eta^* = \sqrt{A/B}$ be its balanced step. Let $q > 1$
and $0 < a \le b$, and let $\log$ be the natural logarithm. Then:

1. $m_0 = \lceil \log(b/a)/\log q \rceil$ has $b \le a q^{m_0}$;
2. $m_0 < \log(b/a)/\log q + 1$;
3. for every natural number $m$ with $b \le a q^m$ and all $A, B > 0$ with $a \le \eta^* \le b$,
   some $k \le m$ has $f(aq^k) \le \frac{\sqrt q + 1/\sqrt q}{2}\, f(\eta^*)$;
4. for all $A, B > 0$ and every natural number $k$ with $\eta^* = \sqrt{aq^k \cdot aq^{k+1}}$,
   $f(aq^j) \ge \frac{\sqrt q + 1/\sqrt q}{2}\, f(\eta^*)$ for every natural number $j$.

Source: derived here. -/
theorem coarse_grid_is_enough {q a b : ℝ} (hq : 1 < q) (ha : 0 < a) (hab : a ≤ b) :
    b ≤ a * q ^ ⌈log (b / a) / log q⌉₊ ∧
    (⌈log (b / a) / log q⌉₊ : ℝ) < log (b / a) / log q + 1 ∧
    (∀ m : ℕ, b ≤ a * q ^ m → ∀ A B, 0 < A → 0 < B →
      a ≤ balancedStep A B 1 1 → balancedStep A B 1 1 ≤ b →
      ∃ k ≤ m, twoTermBound A B 1 1 (a * q ^ k) ≤
        (√q + 1 / √q) / 2 * twoTermBound A B 1 1 (balancedStep A B 1 1)) ∧
    (∀ A B, 0 < A → 0 < B → ∀ k : ℕ,
      balancedStep A B 1 1 = √(a * q ^ k * (a * q ^ (k + 1))) → ∀ j : ℕ,
        (√q + 1 / √q) / 2 * twoTermBound A B 1 1 (balancedStep A B 1 1) ≤
          twoTermBound A B 1 1 (a * q ^ j)) := by
  have hq0 : 0 < q := lt_trans one_pos hq
  have hL : 0 < log q := Real.log_pos hq
  have hc : (√q + 1 / √q) / 2 = cosh (log q / 2) := half_sqrt_add_inv hq0
  have hba : 1 ≤ b / a := by rw [le_div_iff₀ ha]; linarith
  have hlogba : 0 ≤ log (b / a) := Real.log_nonneg hba
  set m₀ := ⌈log (b / a) / log q⌉₊ with hm₀
  refine ⟨?_, ?_, fun m hm A B hA hB h1 h2 => ?_, fun A B hA hB k hk j => ?_⟩
  · -- the grid reaches `b`
    have hle : log (b / a) / log q ≤ m₀ := Nat.le_ceil _
    have : log (b / a) ≤ log (q ^ m₀) := by
      rw [Real.log_pow]
      rwa [div_le_iff₀ hL] at hle
    have hb : b / a ≤ q ^ m₀ := (Real.log_le_log_iff (by positivity) (by positivity)).1 this
    rw [div_le_iff₀ ha] at hb
    linarith
  · exact Nat.ceil_lt_add_one (div_nonneg hlogba hL.le)
  · -- the largest grid point below `η*`
    set e := balancedStep A B 1 1 with he_def
    obtain ⟨he, hfpos, -⟩ := bound_off_by_a_factor hA hB one_pos one_pos
    have hP0 : a * q ^ 0 ≤ e := by simpa using h1
    set k := Nat.findGreatest (fun k => a * q ^ k ≤ e) m with hk_def
    have hkm : k ≤ m := Nat.findGreatest_le m
    have hPk : a * q ^ k ≤ e := Nat.findGreatest_spec (P := fun k => a * q ^ k ≤ e)
      (Nat.zero_le m) hP0
    have hpt : ∀ j : ℕ, 0 < a * q ^ j := fun j => mul_pos ha (pow_pos hq0 j)
    have hgood : ∀ j : ℕ, |log (a * q ^ j / e)| ≤ log q / 2 →
        twoTermBound A B 1 1 (a * q ^ j) ≤ (√q + 1 / √q) / 2 * twoTermBound A B 1 1 e := by
      intro j hj
      rw [bound_eq_cosh hA hB (hpt j), hc]
      refine mul_le_mul_of_nonneg_right ?_ hfpos.le
      rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity : 0 ≤ log q / 2)]
      exact hj
    have hlk : log (a * q ^ k / e) ≤ 0 :=
      Real.log_nonpos (div_nonneg (hpt k).le he.le) ((div_le_one he).2 hPk)
    by_cases hkm' : k < m
    · -- the next grid point lies above `η*`
      have hnext : e < a * q ^ (k + 1) := by
        have := Nat.findGreatest_is_greatest (P := fun k => a * q ^ k ≤ e)
          (Nat.lt_succ_self k) (Nat.succ_le_of_lt hkm')
        exact lt_of_not_ge this
      have hlnext : log (a * q ^ (k + 1) / e) = log (a * q ^ k / e) + log q := by
        rw [pow_succ, ← mul_assoc, mul_div_right_comm,
          Real.log_mul (div_pos (hpt k) he).ne' hq0.ne']
      have hpos : 0 < log (a * q ^ (k + 1) / e) :=
        Real.log_pos ((one_lt_div he).2 hnext)
      by_cases hhalf : log (a * q ^ (k + 1) / e) ≤ log q / 2
      · exact ⟨k + 1, Nat.succ_le_of_lt hkm', hgood (k + 1) (by
          rw [abs_of_pos hpos]; exact hhalf)⟩
      · refine ⟨k, hkm, hgood k ?_⟩
        rw [abs_of_nonpos hlk]
        push Not at hhalf
        linarith
    · -- `η*` is the last grid point
      have hkeq : k = m := le_antisymm hkm (not_lt.1 hkm')
      have heq : a * q ^ k = e := le_antisymm hPk (by rw [hkeq]; linarith)
      refine ⟨k, hkm, hgood k ?_⟩
      rw [heq, div_self he.ne', Real.log_one, abs_zero]
      positivity
  · -- the geometric mean of two neighbours
    obtain ⟨he, hfpos, -⟩ := bound_off_by_a_factor hA hB one_pos one_pos
    have hpt : ∀ j : ℕ, 0 < a * q ^ j := fun j => mul_pos ha (pow_pos hq0 j)
    have hsq : √(a * q ^ k * (a * q ^ (k + 1))) = a * q ^ k * √q := by
      rw [show a * q ^ k * (a * q ^ (k + 1)) = (a * q ^ k) ^ 2 * q by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (hpt k).le]
    have hke : balancedStep A B 1 1 = a * q ^ k * √q := hk.trans hsq
    rw [bound_eq_cosh hA hB (hpt j), hc]
    refine mul_le_mul_of_nonneg_right ?_ hfpos.le
    rw [hke]
    rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity : 0 ≤ log q / 2)]
    have hlog : log (a * q ^ j / (a * q ^ k * √q)) = ((j : ℝ) - k) * log q - log q / 2 := by
      rw [Real.log_div (hpt j).ne' (by positivity), Real.log_mul (hpt k).ne'
        (Real.sqrt_pos.2 hq0).ne', Real.log_mul ha.ne' (pow_pos hq0 j).ne',
        Real.log_mul ha.ne' (pow_pos hq0 k).ne', Real.log_pow, Real.log_pow,
        Real.log_sqrt hq0.le]
      ring
    rw [hlog]
    rcases le_or_gt j k with hjk | hjk
    · have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
      have : ((j : ℝ) - k) * log q ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
      rw [abs_of_neg (by linarith)]
      linarith
    · have hjk' : (k : ℝ) + 1 ≤ j := by exact_mod_cast hjk
      have : log q ≤ ((j : ℝ) - k) * log q := by nlinarith
      rw [abs_of_pos (by linarith)]
      linarith

/-- **For the guarantee $f(\eta) = A/\eta + B\eta$ with $A, B > 0$ and $0 < a \le b$, the step
$\sqrt{ab}$ gives at most $(\sqrt{b/a} + \sqrt{a/b})/2$ times the best guarantee $f(\eta^*)$ for
every $A, B$ with $a \le \eta^* = \sqrt{A/B} \le b$, with equality when $\eta^* = a$ or
$\eta^* = b$, and every other step $\eta > 0$ gives more than this factor for some such $A, B$.**
Let $A, B > 0$, let $f(\eta) = A/\eta + B\eta$ for $\eta > 0$, the case $p = s = 1$, and let
$\eta^* = \sqrt{A/B}$ be its balanced step. Let $0 < a \le b$ and $c = (\sqrt{b/a} + \sqrt{a/b})/2$;
for $a < b$ the factor $c$ is above $1$, and for $a = b$ it is $1$. Then:

1. $f(\sqrt{ab}) \le c\, f(\eta^*)$ for all $A, B > 0$ with $a \le \eta^* \le b$;
2. $f(\sqrt{ab}) = c\, f(\eta^*)$ for all $A, B > 0$ with $\eta^* = a$ or $\eta^* = b$;
3. for every $\eta > 0$ with $\eta \ne \sqrt{ab}$ there are $A, B > 0$ with $a \le \eta^* \le b$ and
   $f(\eta) > c\, f(\eta^*)$.

Source: derived here. -/
theorem one_value_for_an_interval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∀ A B, 0 < A → 0 < B → a ≤ balancedStep A B 1 1 → balancedStep A B 1 1 ≤ b →
      twoTermBound A B 1 1 (√(a * b)) ≤
        (√(b / a) + √(a / b)) / 2 * twoTermBound A B 1 1 (balancedStep A B 1 1)) ∧
    (∀ A B, 0 < A → 0 < B → (balancedStep A B 1 1 = a ∨ balancedStep A B 1 1 = b) →
      twoTermBound A B 1 1 (√(a * b)) =
        (√(b / a) + √(a / b)) / 2 * twoTermBound A B 1 1 (balancedStep A B 1 1)) ∧
    (∀ η, 0 < η → η ≠ √(a * b) → ∃ A B, 0 < A ∧ 0 < B ∧
      a ≤ balancedStep A B 1 1 ∧ balancedStep A B 1 1 ≤ b ∧
      (√(b / a) + √(a / b)) / 2 * twoTermBound A B 1 1 (balancedStep A B 1 1) <
        twoTermBound A B 1 1 η) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hba : 0 < b / a := div_pos hb ha
  set r := √(b / a) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hba
  have hinv : √(a / b) = 1 / r := by
    rw [hr, one_div, ← Real.sqrt_inv, inv_div]
  have hc : (r + √(a / b)) / 2 = cosh (log r) := by
    rw [hinv, Real.cosh_log hr0, one_div]
  have hlr : log r = (log b - log a) / 2 := by
    rw [hr, Real.log_sqrt hba.le, Real.log_div hb.ne' ha.ne']
  have hlr0 : 0 ≤ log r := by
    rw [hlr]
    have := Real.log_le_log ha hab
    linarith
  have hab0 : 0 < a * b := mul_pos ha hb
  have hm : 0 < √(a * b) := Real.sqrt_pos.2 hab0
  have hlm : log √(a * b) = (log a + log b) / 2 := by
    rw [Real.log_sqrt hab0.le, Real.log_mul ha.ne' hb.ne']
  -- the factor of the geometric mean for `η*` in `[a, b]`
  have hratio : ∀ e, 0 < e → log (√(a * b) / e) = (log a + log b) / 2 - log e := fun e he => by
    rw [Real.log_div hm.ne' he.ne', hlm]
  refine ⟨fun A B hA hB h1 h2 => ?_, fun A B hA hB h => ?_, fun η hη hne => ?_⟩
  · obtain ⟨he, hfpos, -⟩ := bound_off_by_a_factor hA hB one_pos one_pos
    rw [bound_eq_cosh hA hB hm, hc]
    refine mul_le_mul_of_nonneg_right ?_ hfpos.le
    rw [Real.cosh_le_cosh, abs_of_nonneg hlr0, hratio _ he, hlr, abs_le]
    have l1 := Real.log_le_log ha h1
    have l2 := Real.log_le_log he h2
    constructor <;> linarith
  · obtain ⟨he, hfpos, -⟩ := bound_off_by_a_factor hA hB one_pos one_pos
    rw [bound_eq_cosh hA hB hm, hc]
    congr 1
    rw [← Real.cosh_abs, ← Real.cosh_abs (log r), abs_of_nonneg hlr0, hratio _ he, hlr]
    rcases h with h | h <;> rw [h]
    · rw [abs_of_nonneg (by have := Real.log_le_log ha hab; linarith)]
      ring_nf
    · rw [abs_of_nonpos (by have := Real.log_le_log ha hab; linarith)]
      ring_nf
  · -- another value is worse for one end of the interval
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨b ^ 2, 1, by positivity, one_pos, ?_, ?_, ?_⟩
      · rw [balancedStep_one_one, div_one, Real.sqrt_sq hb.le]; exact hab
      · rw [balancedStep_one_one, div_one, Real.sqrt_sq hb.le]
      · have hA : (0 : ℝ) < b ^ 2 := by positivity
        obtain ⟨he, hfpos, -⟩ := bound_off_by_a_factor hA one_pos one_pos one_pos
        rw [bound_eq_cosh hA one_pos hη, hc]
        refine mul_lt_mul_of_pos_right ?_ hfpos
        rw [balancedStep_one_one, div_one, Real.sqrt_sq hb.le, Real.cosh_lt_cosh,
          abs_of_nonneg hlr0]
        have hl : log η < (log a + log b) / 2 := by
          rw [← hlm]; exact Real.log_lt_log hη hlt
        rw [Real.log_div hη.ne' hb.ne', abs_of_neg (by linarith), hlr]
        linarith
    · refine ⟨a ^ 2, 1, by positivity, one_pos, ?_, ?_, ?_⟩
      · rw [balancedStep_one_one, div_one, Real.sqrt_sq ha.le]
      · rw [balancedStep_one_one, div_one, Real.sqrt_sq ha.le]; exact hab
      · have hA : (0 : ℝ) < a ^ 2 := by positivity
        obtain ⟨he, hfpos, -⟩ := bound_off_by_a_factor hA one_pos one_pos one_pos
        rw [bound_eq_cosh hA one_pos hη, hc]
        refine mul_lt_mul_of_pos_right ?_ hfpos
        rw [balancedStep_one_one, div_one, Real.sqrt_sq ha.le, Real.cosh_lt_cosh,
          abs_of_nonneg hlr0]
        have hl : (log a + log b) / 2 < log η := by
          rw [← hlm]; exact Real.log_lt_log hm hgt
        rw [Real.log_div hη.ne' ha.ne', abs_of_pos (by linarith), hlr]
        linarith

open Cslib.MachineLearning.Hedge in
/-- **For Hedge with $n \ge 2$ experts started from equal weights and $T \ge 1$ rounds of losses in
$[0, 1]$, the learning rate $\rho\sqrt{8\log n/T}$ with $\rho > 0$ has regret at most
$\frac{\rho + 1/\rho}{2}\sqrt{T\log n/2}$ against every expert, and for $q > 1$ and
$0 < a \le \sqrt{8\log n/T} \le b$ every grid $a, aq, \dots, aq^m$ of learning rates with
$aq^m \ge b$ contains one with regret at most $\frac{\sqrt q + 1/\sqrt q}{2}\sqrt{T\log n/2}$
against that expert.** Let $n \ge 2$ experts receive, in each of $T \ge 1$ rounds, losses in
$[0, 1]$. Hedge with the learning rate $\eta$ starts from equal weights, pays in each round the
average of the experts' losses weighted by its current weights, and then multiplies the weight of
every expert by $e^{-\eta \ell}$, where $\ell$ is the expert's loss in the round. Its regret against
an expert $i$ is its total payment minus the total loss of $i$, and $\log$ is the natural logarithm.
Then, for every expert $i$:

1. for every $\rho > 0$, the regret with the learning rate $\rho\sqrt{8\log n/T}$ is at most
   $\frac{\rho + 1/\rho}{2}\sqrt{T\log n/2}$;
2. for $q > 1$, $0 < a \le \sqrt{8\log n/T} \le b$ and every natural number $m$ with $b \le aq^m$,
   some $k \le m$ gives the learning rate $aq^k$ a regret at most
   $\frac{\sqrt q + 1/\sqrt q}{2}\sqrt{T\log n/2}$.

Source: derived here, except that the bound $\log n/\eta + \eta T/8$ on the regret for every
learning rate $\eta > 0$ is N. Cesa-Bianchi and G. Lugosi, *Prediction, Learning, and Games*,
Cambridge University Press, 2006, Section 2.2, Theorem 2.2 (not read; unverified), and that for
$\rho = 1$ item 1 is the sharp tuned bound for Hedge: Cesa-Bianchi and Lugosi 2006, §2.2 (not read;
unverified). -/
theorem hedge_learning_rate_off_by_a_factor {n : ℕ} (hn : 1 < n) (ls : List (Fin n → ℝ))
    (hb : Bounded ls) (hT : 0 < ls.length) (i : Fin n) :
    (∀ ρ, 0 < ρ → algLoss (ρ * √(8 * log n / ls.length)) ls (fun _ => 1) - expertLoss i ls ≤
      (ρ + 1 / ρ) / 2 * √(ls.length * log n / 2)) ∧
    (∀ (q a b : ℝ) (m : ℕ), 1 < q → 0 < a → a ≤ √(8 * log n / ls.length) →
      √(8 * log n / ls.length) ≤ b → b ≤ a * q ^ m →
      ∃ k ≤ m, algLoss (a * q ^ k) ls (fun _ => 1) - expertLoss i ls ≤
        (√q + 1 / √q) / 2 * √(ls.length * log n / 2)) := by
  have hTpos : (0 : ℝ) < ls.length := by exact_mod_cast hT
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn)
  have hB : (0 : ℝ) < ls.length / 8 := by positivity
  have hstep : balancedStep (log n) (ls.length / 8) 1 1 = √(8 * log n / ls.length) := by
    rw [balancedStep_one_one]
    congr 1
    field_simp
  have hbound : ∀ η, 0 < η → twoTermBound (log n) (ls.length / 8) 1 1 η =
      hoeffdingBound (log n) η ls.length := fun η hη => by
    simp only [twoTermBound, hoeffdingBound, Real.rpow_one]
    ring
  have hbest : twoTermBound (log n) (ls.length / 8) 1 1 (balancedStep (log n) (ls.length / 8) 1 1)
      = √(ls.length * log n / 2) := by
    rw [hstep, hbound _ (Real.sqrt_pos.2 (by positivity)), hoeffdingBound_tuned hTpos hlog]
  have hregret : ∀ η, 0 < η → algLoss η ls (fun _ => 1) - expertLoss i ls ≤
      twoTermBound (log n) (ls.length / 8) 1 1 η := fun η hη => by
    rw [hbound η hη]
    exact regret_le_hoeffding hη ls hb i
  obtain ⟨he, -, hfac, -⟩ := bound_off_by_a_factor hlog hB one_pos one_pos
  refine ⟨fun ρ hρ => ?_, fun q a b m hq ha h1 h2 hm => ?_⟩
  · have h := hregret _ (mul_pos hρ he)
    rw [hfac ρ hρ, hbest, (factor_for_equal_powers hρ).1, hstep] at h
    exact h
  · rw [← hstep] at h1 h2
    obtain ⟨k, hk, hle⟩ := (coarse_grid_is_enough hq ha (h1.trans h2)).2.2.1 m hm _ _ hlog hB h1 h2
    refine ⟨k, hk, ?_⟩
    have hq0 : 0 < q := lt_trans one_pos hq
    have := hregret _ (mul_pos ha (pow_pos hq0 k))
    rw [hbest] at hle
    linarith

end Cslib.MachineLearning.TuningOnAGrid
