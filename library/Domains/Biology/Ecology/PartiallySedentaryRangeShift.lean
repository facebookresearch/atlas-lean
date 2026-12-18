/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Field.GeomSum

/-! # Critical climate speed for partially sedentary populations

A population with discrete annual generations lives in a habitat patch $[-L/2, L/2]$ that shifts
at the climate speed $c$ per year. After growth, a fraction $p$ of the population disperses with a
kernel $k$ and the rest stays put; individuals outside the patch die. In the frame moving with the
patch, the linearization at zero, with growth rate $R$ at low density, leads to the eigenvalue
problem
$\lambda u(x) = \int_{-L/2}^{L/2} pR\,u(y)\,k(x - y + c)\,dy + (1 - p)R\,u(x + c)$ on the patch,
with $u = 0$ outside it. For the top-hat kernel, which is constant on $[-2\beta, 2\beta]$, and a
climate speed $0 < c \le 2\beta - L$, so that $2\beta \ge L + c$, the dispersal term is a constant
$B$ on the patch, and every eigenfunction for an eigenvalue $\lambda \ne 0$ is a step function of
the number $n(x)$ of years after which the point $x$ leaves the patch. At the eigenvalue $1$, a
nonzero eigenfunction gives an equation for the climate speed.

## Main definitions

- `topHat`: the top-hat kernel $k(x) = \frac{1}{4\beta}\chi_{[-2\beta, 2\beta]}(x)$, with
  $\frac{1}{4\beta}$ read as $0$ when $\beta = 0$.
- `IsEigenpair`: the eigenvalue problem in the moving frame.
- `stepIndex`: $n(x) = \min\{n \ge 1 : x + nc \notin [-L/2, L/2]\}$.

## Main results

- `stepIndex_steps`: for $L \ge 0$ and $c > 0$, a point $x$ of the patch has $n(x) = k$, for an
  integer $k \ge 1$, exactly when $L/2 - kc < x \le L/2 - (k - 1)c$, and $n$ takes the values
  $1, \dots, \lfloor L/c \rfloor + 1$ on the patch.
- `stepIndex_last_step` and `stepIndex_positive_steps`: the last step can consist of just the
  left endpoint. Exactly $\lceil L/c \rceil$ steps have positive length.
- `eigenfunction_eq`: for the top-hat kernel and $0 < c \le 2\beta - L$, every eigenfunction for an
  eigenvalue $\lambda \ne 0$ is the step function
  $u(x) = \frac{B}{\lambda}\sum_{i < n(x)} (q/\lambda)^i$ on the patch, with $q = R(1 - p)$ and
  $B = \frac{Rp}{4\beta}\int_{-L/2}^{L/2} u$.
- `criticalSpeed_eq`: for $L > 0$, the top-hat kernel and $0 < c \le 2\beta - L$, a nonzero
  eigenfunction for the eigenvalue $1$ forces the critical-speed equation, for $q \ne 1$ and for
  $q = 1$.

## Notes

Not stated here: that the population persists when the dominant eigenvalue exceeds $1$, which
concerns the nonlinear model, and the existence of a dominant eigenvalue. The results hold for
all real $p$ and $R$.

## References

- C. A. Cobbold and R. Stana, "Should I stay or should I go: partially sedentary populations can
  outperform fully dispersing populations in response to climate-induced range shifts", Bulletin
  of Mathematical Biology 82(2) (2020), article 26, read in PMC6994560: Section 2, Eqs. (3)–(4);
  Section 3.1, Eqs. (7)–(8); Section 3.2, Lemma 1 (Eqs. (9)–(12)) and its proof; Appendix A.
-/

@[expose] public section

namespace Domains.Biology.Ecology.PartiallySedentaryRangeShift

open Set Finset MeasureTheory intervalIntegral

/-- **Top-hat dispersal kernel.** For real $\beta$ and $x$, $k(x) = \frac{1}{4\beta}$ if
$|x| \le 2\beta$ and $k(x) = 0$ otherwise, where $\frac{1}{4\beta}$ is read as $0$ when
$\beta = 0$: the uniform density on $[-2\beta, 2\beta]$ when $\beta > 0$, whose mean dispersal
distance is $\beta$.

Source: C. A. Cobbold and R. Stana, "Should I stay or should I go: partially sedentary populations
can outperform fully dispersing populations in response to climate-induced range shifts", *Bulletin
of Mathematical Biology* 82(2) (2020), article 26, Section 2, Eq. (3), stated there for a mean
dispersal distance $\beta > 0$. -/
noncomputable def topHat (β x : ℝ) : ℝ :=
  if |x| ≤ 2 * β then (4 * β)⁻¹ else 0

/-- **Moving-frame eigenvalue problem.** For real $L$, $c$, $p$, $R$, a kernel
$k : \mathbb R \to \mathbb R$, a real $\lambda$ and $u : \mathbb R \to \mathbb R$, the pair
$(\lambda, u)$ solves the eigenvalue problem when

$$\lambda u(x) = \int_{-L/2}^{L/2} pR\,u(y)\,k(x - y + c)\,dy + (1 - p)R\,u(x + c)$$

for every $x \in [-L/2, L/2]$, and $u(x) = 0$ for every $x \notin [-L/2, L/2]$. The integral of a
function that is not integrable on the interval is read as $0$. The zero function solves it for
every $\lambda$.

Source: C. A. Cobbold and R. Stana, "Should I stay or should I go: partially sedentary populations
can outperform fully dispersing populations in response to climate-induced range shifts", *Bulletin
of Mathematical Biology* 82(2) (2020), article 26, Section 3.1, Eq. (8), stated there for a
symmetric dispersal kernel, a constant fraction $p$ of dispersers and $R = f'(0)$. -/
def IsEigenpair (L c p R : ℝ) (k : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (-(L / 2)) (L / 2),
      lam * u x = (∫ y in (-(L / 2))..(L / 2), p * R * u y * k (x - y + c)) +
        (1 - p) * R * u (x + c)) ∧
    ∀ x ∉ Icc (-(L / 2)) (L / 2), u x = 0

/-- **Number of years before a point leaves the patch.** For real $L$, $c$ and $x$,
$n(x) = \min\{n \ge 1 : x + nc \notin [-L/2, L/2]\}$, the least integer $n \ge 1$ with
$x + nc$ outside the patch, and $n(x) = 0$ if there is none (which happens only when $c = 0$ and
$x$ lies in the patch).

Source: C. A. Cobbold and R. Stana, "Should I stay or should I go: partially sedentary populations
can outperform fully dispersing populations in response to climate-induced range shifts", *Bulletin
of Mathematical Biology* 82(2) (2020), article 26, Section 3.2, Lemma 1, stated there for
$x \in [-L/2, L/2]$ under the hypotheses of the lemma. -/
noncomputable def stepIndex (L c x : ℝ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ x + n * c ∉ Icc (-(L / 2)) (L / 2)}

private theorem stepIndex_eq_floor {L c x : ℝ} (hc : 0 < c) (hx : x ∈ Icc (-(L / 2)) (L / 2)) :
    stepIndex L c x = ⌊(L / 2 - x) / c⌋₊ + 1 := by
  have ht : 0 ≤ (L / 2 - x) / c := div_nonneg (by linarith [hx.2]) hc.le
  have hmem : ⌊(L / 2 - x) / c⌋₊ + 1 ∈
      {n : ℕ | 1 ≤ n ∧ x + n * c ∉ Icc (-(L / 2)) (L / 2)} := by
    refine ⟨by omega, fun h => ?_⟩
    have h1 : (L / 2 - x) / c < ((⌊(L / 2 - x) / c⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hc] at h1
    linarith [h.2]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun n hn => ?_)
  obtain ⟨-, hn2⟩ := hn
  have hlow : -(L / 2) ≤ x + n * c := by
    have : (0 : ℝ) ≤ n * c := mul_nonneg (Nat.cast_nonneg n) hc.le
    linarith [hx.1]
  have hgt : L / 2 < x + n * c := by
    by_contra h
    exact hn2 ⟨hlow, not_lt.1 h⟩
  have h2 : (L / 2 - x) / c < n := by
    rw [div_lt_iff₀ hc]
    linarith
  have := (Nat.floor_lt ht).2 h2
  omega

private theorem stepIndex_eq_iff_aux {L c x : ℝ} (hc : 0 < c) (hx : x ∈ Icc (-(L / 2)) (L / 2))
    {k : ℕ} (hk : 1 ≤ k) :
    stepIndex L c x = k ↔ L / 2 - k * c < x ∧ x ≤ L / 2 - (k - 1) * c := by
  have ht : 0 ≤ (L / 2 - x) / c := div_nonneg (by linarith [hx.2]) hc.le
  rw [stepIndex_eq_floor hc hx]
  have e1 : ⌊(L / 2 - x) / c⌋₊ + 1 = k ↔ ⌊(L / 2 - x) / c⌋₊ = k - 1 := by omega
  rw [e1, Nat.floor_eq_iff ht, Nat.cast_sub hk, Nat.cast_one, sub_add_cancel,
    le_div_iff₀ hc, div_lt_iff₀ hc]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- **Steps of the eigenfunction.** Let $L \ge 0$, $c > 0$, and let
$n(x) = \min\{n \ge 1 : x + nc \notin [-L/2, L/2]\}$. Then:

- for every $x \in [-L/2, L/2]$ and every integer $k \ge 1$, $n(x) = k$ if and only if
  $L/2 - kc < x \le L/2 - (k - 1)c$;
- the values of $n$ on $[-L/2, L/2]$ are exactly the integers $1, \dots, \lfloor L/c \rfloor + 1$.

The value $\lfloor L/c \rfloor + 1$ is taken on $[-L/2, L/2 - \lfloor L/c \rfloor c]$, which is the
single point $-L/2$ when $L/c$ is an integer.

Source: C. A. Cobbold and R. Stana, "Should I stay or should I go: partially sedentary populations
can outperform fully dispersing populations in response to climate-induced range shifts", *Bulletin
of Mathematical Biology* 82(2) (2020), article 26, Section 3.2, Lemma 1 and the discussion after its
proof (the steps of the eigenfunction), stated there for the top-hat kernel with $2\beta > L$ and
$c < 2\beta - L$. The intervals on which $n$ is constant and its range are derived here. -/
theorem stepIndex_steps {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) :
    (∀ x ∈ Icc (-(L / 2)) (L / 2), ∀ k : ℕ, 1 ≤ k →
      (stepIndex L c x = k ↔ L / 2 - k * c < x ∧ x ≤ L / 2 - (k - 1) * c)) ∧
      stepIndex L c '' Icc (-(L / 2)) (L / 2) = Set.Icc 1 (⌊L / c⌋₊ + 1) := by
  refine ⟨fun x hx k hk => stepIndex_eq_iff_aux hc hx hk, ?_⟩
  ext k
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [stepIndex_eq_floor hc hx]
    refine ⟨by omega, ?_⟩
    have : (L / 2 - x) / c ≤ L / c := div_le_div_of_nonneg_right (by linarith [hx.1]) hc.le
    have := Nat.floor_mono this
    omega
  · rintro ⟨hk1, hk2⟩
    have hk2' : (k : ℝ) - 1 ≤ ⌊L / c⌋₊ := by
      have : (k : ℝ) ≤ (⌊L / c⌋₊ : ℝ) + 1 := by exact_mod_cast hk2
      linarith
    have hfl : (⌊L / c⌋₊ : ℝ) ≤ L / c := Nat.floor_le (div_nonneg hL hc.le)
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hle : ((k : ℝ) - 1) * c ≤ L := by
      have := (le_div_iff₀ hc).1 (hk2'.trans hfl)
      linarith
    have hx : L / 2 - (k - 1) * c ∈ Icc (-(L / 2)) (L / 2) := by
      refine ⟨by linarith, ?_⟩
      have : (0 : ℝ) ≤ (k - 1) * c := mul_nonneg (by linarith) hc.le
      linarith
    refine ⟨_, hx, (stepIndex_eq_iff_aux hc hx hk1).2 ⟨by nlinarith, le_rfl⟩⟩

/-- **Last step of the exit time.** For $L \ge 0$ and $c > 0$, put $m = \lfloor L/c \rfloor$.
The points of the patch with exit time $m+1$ form $[-L/2,L/2-mc]$. If $L/c$ is an integer,
this interval consists of the left endpoint alone. Derived here from `stepIndex_steps`. -/
theorem stepIndex_last_step {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) :
    let m := ⌊L / c⌋₊
    let last := {x ∈ Icc (-(L / 2)) (L / 2) | stepIndex L c x = m + 1}
    last = Icc (-(L / 2)) (L / 2 - m * c) ∧ (L / c = m → last = {-(L / 2)}) := by
  intro m last
  have hlt : L < ((m : ℝ) + 1) * c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one _)
  have hmc : 0 ≤ (m : ℝ) * c := mul_nonneg (Nat.cast_nonneg m) hc.le
  have heq : last = Icc (-(L / 2)) (L / 2 - m * c) := by
    ext x
    have hstep := fun hx => (stepIndex_steps hL hc).1 x hx (m + 1) (Nat.succ_pos m)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hstep
    constructor
    · rintro ⟨hx, hn⟩
      exact ⟨hx.1, ((hstep hx).mp hn).2⟩
    · rintro ⟨hlo, hhi⟩
      have hx : x ∈ Icc (-(L / 2)) (L / 2) := ⟨hlo, by linarith⟩
      exact ⟨hx, (hstep hx).mpr ⟨by linarith, hhi⟩⟩
  refine ⟨heq, fun hint => ?_⟩
  have h := (div_eq_iff hc.ne').mp hint
  rw [heq, show L / 2 - m * c = -(L / 2) by linarith, Set.Icc_self]

/-- **Positive-length steps of the exit time.** For $L \ge 0$ and $c > 0$, the exit times whose
level sets in the patch have positive Lebesgue measure are exactly $1,\ldots,\lceil L/c \rceil$,
so there are $\lceil L/c \rceil$ such steps. Derived here from `stepIndex_steps`. -/
theorem stepIndex_positive_steps {L c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) :
    let steps := {j : ℕ | 0 < volume {x ∈ Icc (-(L / 2)) (L / 2) | stepIndex L c x = j}}
    steps = Set.Icc 1 ⌈L / c⌉₊ ∧ steps.ncard = ⌈L / c⌉₊ := by
  intro steps
  suffices heq : steps = Set.Icc 1 ⌈L / c⌉₊ by
    refine ⟨heq, ?_⟩
    rw [heq, ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]
  ext j
  change 0 < volume {x ∈ Icc (-(L / 2)) (L / 2) | stepIndex L c x = j} ↔ 1 ≤ j ∧ j ≤ ⌈L / c⌉₊
  obtain ⟨hstep, hrange⟩ := stepIndex_steps hL hc
  cases j with
  | zero =>
    constructor
    · intro h
      obtain ⟨x, hx, hn⟩ := nonempty_of_measure_ne_zero h.ne'
      have hm : 0 ∈ stepIndex L c '' Icc (-(L / 2)) (L / 2) := ⟨x, hx, hn⟩
      rw [hrange] at hm
      exact absurd hm.1 (by decide)
    · exact fun h => absurd h.1 (by decide)
  | succ k =>
    rw [and_iff_right (show 1 ≤ k + 1 by omega), Nat.add_one_le_iff, Nat.lt_ceil, lt_div_iff₀ hc]
    have hpiece := fun x hx => hstep x hx (k + 1) (Nat.succ_pos k)
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hpiece
    constructor
    · intro h
      have hsub : {x ∈ Icc (-(L / 2)) (L / 2) | stepIndex L c x = k + 1} ⊆
          Icc (-(L / 2)) (L / 2 - k * c) := by
        rintro x ⟨hx, hn⟩
        exact ⟨hx.1, ((hpiece x hx).mp hn).2⟩
      have hpos := h.trans_le (measure_mono hsub)
      rw [Real.volume_Icc, ENNReal.ofReal_pos] at hpos
      linarith
    · intro h
      -- The open left endpoint avoids counting a singleton when the ratio is integral.
      let a := max (-(L / 2)) (L / 2 - (k + 1) * c)
      have ha : a < L / 2 - k * c := max_lt (by linarith) (by linarith)
      have hpos : 0 < volume (Ioc a (L / 2 - k * c)) := by
        rw [Real.volume_Ioc, ENNReal.ofReal_pos, sub_pos]
        exact ha
      apply hpos.trans_le
      apply measure_mono
      rintro x ⟨hlo, hhi⟩
      obtain ⟨hl, hr⟩ := max_lt_iff.mp hlo
      have hkc := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hc.le
      have hx : x ∈ Icc (-(L / 2)) (L / 2) := ⟨hl.le, by linarith⟩
      exact ⟨hx, (hpiece x hx).mpr ⟨hr, hhi⟩⟩

private theorem stepIndex_add {L c x : ℝ} (hc : 0 < c) (hx : x ∈ Icc (-(L / 2)) (L / 2))
    (hxc : x + c ∈ Icc (-(L / 2)) (L / 2)) :
    stepIndex L c x = stepIndex L c (x + c) + 1 := by
  rw [stepIndex_eq_floor hc hx, stepIndex_eq_floor hc hxc]
  have h1 : (L / 2 - (x + c)) / c = (L / 2 - x) / c - 1 := by
    field_simp
    ring
  have h2 : 1 ≤ (L / 2 - x) / c := by
    rw [le_div_iff₀ hc]
    linarith [hxc.2]
  rw [h1, Nat.floor_sub_one]
  have : 1 ≤ ⌊(L / 2 - x) / c⌋₊ := Nat.le_floor (by simpa using h2)
  omega

private theorem stepIndex_eq_one {L c x : ℝ} (hc : 0 < c) (hx : x ∈ Icc (-(L / 2)) (L / 2))
    (hxc : x + c ∉ Icc (-(L / 2)) (L / 2)) : stepIndex L c x = 1 := by
  rw [stepIndex_eq_floor hc hx]
  have hgt : L / 2 < x + c := by
    by_contra h
    exact hxc ⟨by linarith [hx.1], not_lt.1 h⟩
  have : ⌊(L / 2 - x) / c⌋₊ = 0 := by
    rw [Nat.floor_eq_zero, div_lt_one hc]
    linarith
  omega

-- On the patch, the top-hat dispersal term is the constant `B`.
private theorem integral_topHat {L c β p R x : ℝ} {u : ℝ → ℝ} (hc : 0 < c)
    (hcβ : c ≤ 2 * β - L) (hx : x ∈ Icc (-(L / 2)) (L / 2)) :
    ∫ y in (-(L / 2))..(L / 2), p * R * u y * topHat β (x - y + c) =
      R * p / (4 * β) * ∫ y in (-(L / 2))..(L / 2), u y := by
  have hL : -(L / 2) ≤ L / 2 := hx.1.trans hx.2
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => ?_)
  rw [Set.uIoc_of_le hL] at hy
  have hk : |x - y + c| ≤ 2 * β := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  simp only [topHat, hk, ite_true]
  ring

-- The eigenvalue problem for the top-hat kernel reduces to `λ u(x) = B + q u(x + c)`.
private theorem eigen_rec {L c β p R lam : ℝ} {u : ℝ → ℝ} (hc : 0 < c) (hcβ : c ≤ 2 * β - L)
    (hu : IsEigenpair L c p R (topHat β) lam u) {x : ℝ} (hx : x ∈ Icc (-(L / 2)) (L / 2)) :
    lam * u x = R * p / (4 * β) * (∫ y in (-(L / 2))..(L / 2), u y) +
      R * (1 - p) * u (x + c) := by
  rw [hu.1 x hx, integral_topHat hc hcβ hx]
  ring

/-- **Eigenfunctions for the top-hat kernel.** Let $L$, $c$, $\beta$, $p$, $R$ be real with
$0 < c \le 2\beta - L$, let $k$ be the top-hat kernel, $k(x) = \frac{1}{4\beta}$ for
$|x| \le 2\beta$ and $0$ otherwise, and let $q = R(1 - p)$. Let $\lambda \ne 0$ and
$u : \mathbb R \to \mathbb R$ solve the eigenvalue problem
$\lambda u(x) = \int_{-L/2}^{L/2} pR\,u(y)\,k(x - y + c)\,dy + (1 - p)R\,u(x + c)$ for
$x \in [-L/2, L/2]$, with $u = 0$ outside $[-L/2, L/2]$, the integral of a function that is not
integrable on the interval being read as $0$. Let $B = \frac{Rp}{4\beta}\int_{-L/2}^{L/2} u(y)\,dy$
and $n(x) = \min\{n \ge 1 : x + nc \notin [-L/2, L/2]\}$. Then for every $x \in [-L/2, L/2]$:

- $u(x) = \frac{B}{\lambda} \sum_{i=0}^{n(x) - 1} \left(\frac{q}{\lambda}\right)^i$;
- if moreover $\lambda \ne q$, then
  $u(x) = \frac{B\,(\lambda^{n(x)} - q^{n(x)})}{\lambda^{n(x)}(\lambda - q)}$.

Source: C. A. Cobbold and R. Stana, "Should I stay or should I go: partially sedentary populations
can outperform fully dispersing populations in response to climate-induced range shifts", *Bulletin
of Mathematical Biology* 82(2) (2020), article 26, Section 3.2, Lemma 1, Eqs. (9), (10) and (12),
and Appendix A, Eqs. (15)–(17), stated there, with the top-hat kernel, $2\beta > L$ and
$c < 2\beta - L$, for the solution of the eigenvalue problem (8); its proof takes the positive
eigenvalue of largest modulus. The statement for every eigenvalue $\lambda \ne 0$, every real $p$
and $R$ and $c \le 2\beta - L$ is derived here. -/
theorem eigenfunction_eq {L c β p R q B lam : ℝ} {u : ℝ → ℝ} (hc : 0 < c)
    (hcβ : c ≤ 2 * β - L) (hq : q = R * (1 - p))
    (hB : B = R * p / (4 * β) * ∫ y in (-(L / 2))..(L / 2), u y)
    (hu : IsEigenpair L c p R (topHat β) lam u) (hlam : lam ≠ 0) :
    ∀ x ∈ Icc (-(L / 2)) (L / 2),
      u x = B / lam * ∑ i ∈ range (stepIndex L c x), (q / lam) ^ i ∧
        (lam ≠ q → u x = B * (lam ^ stepIndex L c x - q ^ stepIndex L c x) /
          (lam ^ stepIndex L c x * (lam - q))) := by
  -- The sum form, by induction on `n(x)`.
  have key : ∀ m : ℕ, ∀ x ∈ Icc (-(L / 2)) (L / 2), stepIndex L c x = m + 1 →
      u x = B / lam * ∑ i ∈ range (m + 1), (q / lam) ^ i := by
    intro m
    induction m with
    | zero =>
      intro x hx hn
      have hxc : x + c ∉ Icc (-(L / 2)) (L / 2) := by
        intro hxc
        rw [stepIndex_add hc hx hxc, stepIndex_eq_floor hc hxc] at hn
        omega
      have h := eigen_rec hc hcβ hu hx
      rw [hu.2 _ hxc, ← hB] at h
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one]
      field_simp
      linarith
    | succ m ih =>
      intro x hx hn
      have hxc : x + c ∈ Icc (-(L / 2)) (L / 2) := by
        by_contra hxc
        rw [stepIndex_eq_one hc hx hxc] at hn
        omega
      have hn' : stepIndex L c (x + c) = m + 1 := by
        rw [stepIndex_add hc hx hxc] at hn
        omega
      have h := eigen_rec hc hcβ hu hx
      rw [ih _ hxc hn', ← hB, ← hq] at h
      have hs : ∑ i ∈ range (m + 1 + 1), (q / lam) ^ i =
          1 + q / lam * ∑ i ∈ range (m + 1), (q / lam) ^ i := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs]
      have hux : u x = (B + q * (B / lam * ∑ i ∈ range (m + 1), (q / lam) ^ i)) / lam := by
        rw [eq_div_iff hlam, mul_comm]
        exact h
      rw [hux]
      field_simp
  intro x hx
  have hpos : 1 ≤ stepIndex L c x := by
    rw [stepIndex_eq_floor hc hx]
    omega
  obtain ⟨m, hm⟩ : ∃ m, stepIndex L c x = m + 1 := ⟨stepIndex L c x - 1, by omega⟩
  have hsum := key m x hx hm
  rw [← hm] at hsum
  refine ⟨hsum, fun hlq => ?_⟩
  have hr : q / lam ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hlam]
    exact fun h => hlq h.symm
  rw [hsum, geom_sum_eq hr, div_pow]
  have hlq' : lam - q ≠ 0 := sub_ne_zero.2 hlq
  have hlq'' : q - lam ≠ 0 := sub_ne_zero.2 (Ne.symm hlq)
  have hpow : lam ^ stepIndex L c x ≠ 0 := pow_ne_zero _ hlam
  field_simp
  ring

-- A function equal to `g k` where `n = k`, integrated over the patch, split at the steps.
private theorem integral_step {L c : ℝ} {N : ℕ} (hL : 0 < L) (hc : 0 < c)
    (hN : N = ⌈L / c⌉₊ - 1) {u : ℝ → ℝ} {g : ℕ → ℝ}
    (hu : ∀ x ∈ Icc (-(L / 2)) (L / 2), u x = g (stepIndex L c x)) :
    ∫ x in (-(L / 2))..(L / 2), u x =
      c * ∑ k ∈ range N, g (k + 1) + (L - N * c) * g (N + 1) := by
  have hLc : 0 < L / c := div_pos hL hc
  have hceil : 1 ≤ ⌈L / c⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hLc).ne'
  have hNc : ((N : ℕ) : ℝ) + 1 = ⌈L / c⌉₊ := by
    rw [hN]
    push_cast [Nat.cast_sub hceil]
    ring
  have hN1 : (N : ℝ) * c < L := by
    have := Nat.ceil_lt_add_one hLc.le
    rw [← hNc] at this
    have : (N : ℝ) < L / c := by linarith
    exact (lt_div_iff₀ hc).1 this
  have hN2 : L ≤ ((N : ℝ) + 1) * c := by
    have := Nat.le_ceil (L / c)
    rw [← hNc] at this
    exact (div_le_iff₀ hc).1 this
  set a : ℕ → ℝ := fun j => L / 2 - j * c with ha
  -- On each full step, `u` is constant.
  have hpiece : ∀ j < N, ∀ x ∈ Set.uIoc (a j) (a (j + 1)), u x = g (j + 1) := by
    intro j hj x hx
    have hle : a (j + 1) ≤ a j := by
      simp only [ha]
      push_cast
      nlinarith
    rw [Set.uIoc_of_ge hle] at hx
    have hj' : ((j : ℝ) + 1) * c ≤ N * c := by
      have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
      nlinarith
    have hxI : x ∈ Icc (-(L / 2)) (L / 2) := by
      simp only [ha] at hx
      push_cast at hx
      constructor
      · nlinarith [hx.1]
      · have : (0 : ℝ) ≤ j * c := mul_nonneg (Nat.cast_nonneg j) hc.le
        linarith [hx.2]
    rw [hu x hxI, (stepIndex_eq_iff_aux hc hxI (by omega : 1 ≤ j + 1)).2]
    simp only [ha] at hx
    push_cast at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint : ∀ j < N, IntervalIntegrable u volume (a j) (a (j + 1)) := by
    intro j hj
    exact (intervalIntegrable_const (c := g (j + 1))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2
        (Filter.Eventually.of_forall fun x hx => (hpiece j hj x hx).symm))
  -- On the last, partial step, `u` is constant too.
  have hlast : ∀ x ∈ Set.uIoc (-(L / 2)) (a N), u x = g (N + 1) := by
    intro x hx
    have hle : -(L / 2) ≤ a N := by simp only [ha]; linarith
    rw [Set.uIoc_of_le hle] at hx
    have hxI : x ∈ Icc (-(L / 2)) (L / 2) := by
      simp only [ha] at hx
      have : (0 : ℝ) ≤ N * c := mul_nonneg (Nat.cast_nonneg N) hc.le
      exact ⟨hx.1.le, by linarith [hx.2]⟩
    rw [hu x hxI, (stepIndex_eq_iff_aux hc hxI (by omega : 1 ≤ N + 1)).2]
    simp only [ha] at hx
    push_cast
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hint_last : IntervalIntegrable u volume (-(L / 2)) (a N) :=
    (intervalIntegrable_const (c := g (N + 1))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2
        (Filter.Eventually.of_forall fun x hx => (hlast x hx).symm))
  have hint_steps : IntervalIntegrable u volume (a N) (a 0) :=
    (IntervalIntegrable.trans_iterate hint).symm
  have ha0 : a 0 = L / 2 := by simp [ha]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have hpieces : ∀ j ∈ range N, ∫ x in a j..a (j + 1), u x = -(c * g (j + 1)) := by
    intro j hj
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall
      (hpiece j (Finset.mem_range.1 hj))), intervalIntegral.integral_const, smul_eq_mul]
    simp only [ha]
    push_cast
    ring
  rw [Finset.sum_congr rfl hpieces] at hsum
  have hlast_int : ∫ x in (-(L / 2))..a N, u x = (L - N * c) * g (N + 1) := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hlast),
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [ha]
    ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_last hint_steps
  rw [ha0] at hsplit
  rw [← hsplit, hlast_int, intervalIntegral.integral_symm, ← ha0, ← hsum,
    Finset.sum_neg_distrib, Finset.mul_sum]
  ring

private theorem sum_range_natCast_add_one (N : ℕ) :
    ∑ k ∈ range N, ((k : ℝ) + 1) = N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Critical climate speed for the top-hat kernel.** Let $L > 0$, $c > 0$, $\beta$, $p$, $R$ be
real with $c \le 2\beta - L$, let $k$ be the top-hat kernel, $k(x) = \frac{1}{4\beta}$ for
$|x| \le 2\beta$ and $0$ otherwise, let $q = R(1 - p)$, $N = \lceil L/c \rceil - 1$ and
$\epsilon = L/c - N$. Let $u : \mathbb R \to \mathbb R$, not identically zero, solve the
eigenvalue problem for the eigenvalue $1$:
$u(x) = \int_{-L/2}^{L/2} pR\,u(y)\,k(x - y + c)\,dy + (1 - p)R\,u(x + c)$ for
$x \in [-L/2, L/2]$, with $u = 0$ outside $[-L/2, L/2]$, the integral of a function that is not
integrable on the interval being read as $0$. Then:

- $0 < \epsilon \le 1$;
- if $q \ne 1$, then
  $c = \frac{4\beta\,(1 - q)}{pR\,\left(N + \epsilon\,(1 - q^{N+1}) -
  \frac{q\,(1 - q^{N})}{1 - q}\right)}$;
- if $q = 1$, then $c = \frac{4\beta}{pR\,(N + 1)(N/2 + \epsilon)}$.

Source: C. A. Cobbold and R. Stana, "Should I stay or should I go: partially sedentary populations
can outperform fully dispersing populations in response to climate-induced range shifts", *Bulletin
of Mathematical Biology* 82(2) (2020), article 26, Section 3.2, Lemma 1, Eq. (11), with its proof
and Appendix A, stated there for the top-hat kernel with $2\beta > L$ and $c < 2\beta - L$. The
equation stated here, its form for $q = 1$, and the statement for every real $p$ and $R$ and
$c \le 2\beta - L$ are derived here. -/
theorem criticalSpeed_eq {L c β p R q ε : ℝ} {N : ℕ} {u : ℝ → ℝ} (hL : 0 < L) (hc : 0 < c)
    (hcβ : c ≤ 2 * β - L) (hq : q = R * (1 - p)) (hN : N = ⌈L / c⌉₊ - 1)
    (hε : ε = L / c - N) (hu : IsEigenpair L c p R (topHat β) 1 u) (hu0 : u ≠ 0) :
    0 < ε ∧ ε ≤ 1 ∧
      (q ≠ 1 → c = 4 * β * (1 - q) /
        (p * R * (N + ε * (1 - q ^ (N + 1)) - q * (1 - q ^ N) / (1 - q)))) ∧
      (q = 1 → c = 4 * β / (p * R * (N + 1) * (N / 2 + ε))) := by
  have hLc : 0 < L / c := div_pos hL hc
  have hβ : 0 < β := by linarith
  have hceil : 1 ≤ ⌈L / c⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hLc).ne'
  have hNc : ((N : ℕ) : ℝ) + 1 = ⌈L / c⌉₊ := by
    rw [hN]
    push_cast [Nat.cast_sub hceil]
    ring
  have hε1 : 0 < ε := by
    have := Nat.ceil_lt_add_one hLc.le
    rw [← hNc] at this
    rw [hε]
    linarith
  have hε2 : ε ≤ 1 := by
    have := Nat.le_ceil (L / c)
    rw [← hNc] at this
    rw [hε]
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = R * p / (4 * β) * ∫ y in (-(L / 2))..(L / 2), u y := ⟨_, rfl⟩
  have heig := eigenfunction_eq hc hcβ hq hB hu one_ne_zero
  -- The eigenfunction is `B` times a geometric sum of `q`.
  have hux : ∀ x ∈ Icc (-(L / 2)) (L / 2),
      u x = (fun k => B * ∑ i ∈ range k, q ^ i) (stepIndex L c x) := by
    intro x hx
    rw [(heig x hx).1]
    simp
  have hint := integral_step (u := u) (g := fun k => B * ∑ i ∈ range k, q ^ i) hL hc hN hux
  -- `B ≠ 0`, as `u` is not identically zero.
  have hB0 : B ≠ 0 := by
    intro h0
    apply hu0
    funext x
    by_cases hx : x ∈ Icc (-(L / 2)) (L / 2)
    · simp only [hux x hx, h0, zero_mul, Pi.zero_apply]
    · exact hu.2 x hx
  -- `4 β = p R c T`.
  set S : ℕ → ℝ := fun k => ∑ i ∈ range k, q ^ i with hS
  have hLN : L - N * c = ε * c := by
    rw [hε]
    field_simp
  have hkey : 4 * β = p * R * c * (∑ k ∈ range N, S (k + 1) + ε * S (N + 1)) := by
    have hint' : ∫ y in (-(L / 2))..(L / 2), u y =
        B * (c * (∑ k ∈ range N, S (k + 1) + ε * S (N + 1))) := by
      rw [hint, ← Finset.mul_sum, hLN]
      ring
    have h1 : B = R * p / (4 * β) * (B * (c * (∑ k ∈ range N, S (k + 1) + ε * S (N + 1)))) := by
      rw [← hint']
      exact hB
    have h2 : B * (4 * β) = B * (p * R * c * (∑ k ∈ range N, S (k + 1) + ε * S (N + 1))) := by
      have h4 : (4 * β) ≠ 0 := by positivity
      calc B * (4 * β) = R * p / (4 * β) *
            (B * (c * (∑ k ∈ range N, S (k + 1) + ε * S (N + 1)))) * (4 * β) := by
              rw [← h1]
        _ = B * (p * R * c * (∑ k ∈ range N, S (k + 1) + ε * S (N + 1))) := by
              field_simp
    exact mul_left_cancel₀ hB0 h2
  refine ⟨hε1, hε2, fun hq1 => ?_, fun hq1 => ?_⟩
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq1)
    have hSk : ∀ k, S k = (1 - q ^ k) / (1 - q) := by
      intro k
      simp only [hS]
      rw [geom_sum_eq hq1]
      field_simp
      ring
    have hT : ∑ k ∈ range N, S (k + 1) + ε * S (N + 1) =
        (N + ε * (1 - q ^ (N + 1)) - q * (1 - q ^ N) / (1 - q)) / (1 - q) := by
      simp only [hSk]
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, pow_succ]
      rw [← Finset.sum_mul, geom_sum_eq hq1]
      field_simp
      ring
    rw [hT] at hkey
    have hD : p * R * (N + ε * (1 - q ^ (N + 1)) - q * (1 - q ^ N) / (1 - q)) ≠ 0 := by
      intro h0
      have : 4 * β = c * (p * R * (N + ε * (1 - q ^ (N + 1)) - q * (1 - q ^ N) / (1 - q))) /
          (1 - q) := by
        rw [hkey]
        ring
      rw [h0, mul_zero, zero_div] at this
      linarith
    rw [eq_div_iff hD]
    rw [hkey]
    field_simp
  · have hSk : ∀ k, S k = k := by
      intro k
      simp [hS, hq1]
    have hT : ∑ k ∈ range N, S (k + 1) + ε * S (N + 1) = (N + 1) * (N / 2 + ε) := by
      simp only [hSk]
      push_cast
      rw [sum_range_natCast_add_one]
      ring
    rw [hT] at hkey
    have hD : p * R * (N + 1) * (N / 2 + ε) ≠ 0 := by
      intro h0
      have : 4 * β = c * (p * R * (N + 1) * (N / 2 + ε)) := by
        rw [hkey]
        ring
      rw [h0, mul_zero] at this
      linarith
    rw [eq_div_iff hD, hkey]
    ring

end Domains.Biology.Ecology.PartiallySedentaryRangeShift
