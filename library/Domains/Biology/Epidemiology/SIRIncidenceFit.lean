/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIR
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Time and amplitude changes for SIR incidence

Time translation and positive dilation preserve the reproduction number. They translate and
scale the mean time of incidence, while only the dilation affects its standard deviation.
The target triple consists of a positive case count, a real mean time and a positive spread.
-/

public section

open Filter MeasureTheory Topology

namespace MathlibExt.Biology.Epidemiology.SIR.IncidenceFit

/-- **Nontrivial SIR epidemic on the whole time line.** For real $\rho$ and $\tau>0$, the
susceptible and infectious fractions $S,I$ satisfy $S'=-\rho SI/\tau$ and
$I'=(\rho SI-I)/\tau$ on the real line, with $S(-\infty)=1$ and $I$ not identically zero.
On each half-line starting at $b$ this is the unit-population SIR system with transmission
rate $\rho/\tau$, removal rate $1/\tau$ and removed fraction $1-S-I$. -/
def IsWholeLineEpidemic (ρ τ : ℝ) (S I : ℝ → ℝ) : Prop :=
  0 < τ ∧ (∃ t, I t ≠ 0) ∧ Tendsto S atBot (𝓝 1) ∧
    ∀ b : ℝ, IsSolution (ρ / τ) (1 / τ) 1 (fun t => S (t + b)) (fun t => I (t + b))
      (fun t => 1 - S (t + b) - I (t + b))

/-- **Mass and mean time of an incidence curve.** A nonnegative curve $f$ on the real line
has mass $M>0$ and mean time $m$ if $f$ and $(t-m)f(t)$ are integrable with respective
integrals $M$ and zero. -/
def HasIncidenceMean (f : ℝ → ℝ) (M m : ℝ) : Prop :=
  0 < M ∧ (∀ t, 0 ≤ f t) ∧ (Integrable f ∧ (∫ t, f t) = M) ∧
    Integrable (fun t => (t - m) * f t) ∧ (∫ t, (t - m) * f t) = 0

/-- **Good fit to an incidence target triple.** The nonnegative curve $f$ has mass $M>0$,
mean time $m$ and standard deviation $s>0$. Its centred moments through order two are
finite, with second centred integral $Ms^2$. -/
def GoodFit (f : ℝ → ℝ) (M m s : ℝ) : Prop :=
  HasIncidenceMean f M m ∧ 0 < s ∧ Integrable (fun t => (t - m) ^ 2 * f t) ∧
    (∫ t, (t - m) ^ 2 * f t) = M * s ^ 2

private theorem transportIntegral {f : ℝ → ℝ} {M a : ℝ}
    (hf : Integrable f ∧ (∫ t, f t) = M) (ha : 0 < a) (b k : ℝ) :
    Integrable (fun t => k * f ((t - b) / a)) ∧ (∫ t, k * f ((t - b) / a)) = k * (a * M) := by
  refine ⟨((hf.1.comp_div ha.ne').comp_sub_right b).const_mul k, ?_⟩
  rw [integral_const_mul, integral_sub_right_eq_self (fun t => f (t / a)) b,
    Measure.integral_comp_div, abs_of_pos ha, smul_eq_mul, hf.2]

private theorem transportMean {f : ℝ → ℝ} {M m a A : ℝ}
    (hf : HasIncidenceMean f M m) (ha : 0 < a) (hA : 0 < A) (b : ℝ) :
    HasIncidenceMean (fun t => A * (f ((t - b) / a) / a)) (A * M) (a * m + b) := by
  obtain ⟨hM, hpos, hmass, hfirst⟩ := hf
  refine ⟨mul_pos hA hM, fun t => mul_nonneg hA.le (div_nonneg (hpos _) ha.le), ?_, ?_⟩
  · convert transportIntegral hmass ha b (A / a) using 2
    · funext t; ring
    · congr 1; funext t; ring
    · field_simp
  · convert transportIntegral hfirst ha b A using 2
    · funext t; dsimp; field_simp; ring
    · congr 1; funext t; dsimp; field_simp; ring
    · ring

private theorem transportFit {f : ℝ → ℝ} {M m s a A : ℝ}
    (hf : GoodFit f M m s) (ha : 0 < a) (hA : 0 < A) (b : ℝ) :
    GoodFit (fun t => A * (f ((t - b) / a) / a)) (A * M) (a * m + b) (a * s) := by
  refine ⟨transportMean hf.1 ha hA b, mul_pos ha hf.2.1, ?_⟩
  convert transportIntegral hf.2.2 ha b (A * a) using 2
  · funext t; dsimp; field_simp; ring
  · congr 1; funext t; dsimp; field_simp; ring
  · ring

private theorem tendstoTimeChange {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun t : ℝ => (t - b) / a) atBot atBot := by
  simp only [sub_eq_add_neg]
  exact (tendsto_atBot_add_const_right _ (-b) tendsto_id).atBot_div_const ha

private theorem incidenceTimeChange (S : ℝ → ℝ) (a b t : ℝ) :
    -deriv (fun u => S ((u - b) / a)) t = -deriv S ((t - b) / a) / a := by
  simp only [div_eq_inv_mul, deriv_comp_sub_const (fun x => S (a⁻¹ * x)) b t,
    deriv_comp_mul_left, smul_eq_mul, mul_neg]

private theorem stretchSolution {ρ a : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic ρ 1 S I)
    (ha : 0 < a) (b : ℝ) :
    IsWholeLineEpidemic ρ a (fun t => S ((t - b) / a)) (fun t => I ((t - b) / a)) := by
  obtain ⟨_, ⟨u, hu⟩, hlim, hsol⟩ := h
  refine ⟨ha, ⟨a * u + b, by simpa [mul_div_cancel_left₀ _ ha.ne']⟩,
    hlim.comp (tendstoTimeChange ha b), fun c => ?_⟩
  have sol := hsol ((c - b) / a)
  have heq (x : ℝ) : (x + c - b) / a = x / a + (c - b) / a := by ring
  simp only [heq]
  constructor <;> intro t ht
  · convert (sol.hasDerivAt_susceptible (t / a) (div_nonneg ht ha.le)).comp t
      ((hasDerivAt_id' t).div_const a) using 1
    · rfl
    · ring
  · convert (sol.hasDerivAt_infected (t / a) (div_nonneg ht ha.le)).comp t
      ((hasDerivAt_id' t).div_const a) using 1
    · rfl
    · ring
  · convert (sol.hasDerivAt_removed (t / a) (div_nonneg ht ha.le)).comp t
      ((hasDerivAt_id' t).div_const a) using 1
    · rfl
    · ring

/-- **Time symmetries of SIR incidence.** Suppose a whole-line epidemic with reproduction
number $\rho$ and unit infectious period has incidence $-S'$ of mass $M$ and mean time zero.
For $a>0$ and real $b$, replacing time by $(t-b)/a$ gives an epidemic with the same $\rho$
and period $a$. Its incidence has mass $M$, mean time $b$ and standard deviation $as$
whenever the original standard deviation is $s$.

Source: [B. Shayak, S. Jahedi and J. A. Yorke, *Ambiguity in identifying parameters of an SIR
model when fitting epidemic incidence data*
(Theorem 1, Proposition 1 and Theorem 2) (not read; unverified)][shayak2024ambiguity]. -/
theorem incidenceSymmetries {ρ M a : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic ρ 1 S I)
    (hf : HasIncidenceMean (fun t => -deriv S t) M 0) (ha : 0 < a) (b : ℝ) :
    IsWholeLineEpidemic ρ a (fun t => S ((t - b) / a)) (fun t => I ((t - b) / a)) ∧
    HasIncidenceMean (fun t => -deriv (fun u => S ((u - b) / a)) t) M b ∧
    ∀ s, GoodFit (fun t => -deriv S t) M 0 s →
      GoodFit (fun t => -deriv (fun u => S ((u - b) / a)) t) M b (a * s) := by
  refine ⟨stretchSolution h ha b, ?_, fun s hs => ?_⟩
  · simpa only [incidenceTimeChange, one_mul, mul_zero, zero_add] using
      transportMean hf ha zero_lt_one b
  · simpa only [incidenceTimeChange, one_mul, mul_zero, zero_add] using
      transportFit hs ha zero_lt_one b

private theorem matchTarget {f : ℝ → ℝ} {M m s P σ : ℝ} (hf : GoodFit f M m s)
    (hP : 0 < P) (μ : ℝ) (hσ : 0 < σ) :
    ∃ a > 0, ∃ b : ℝ, ∃ A > 0, GoodFit (fun t => A * (f ((t - b) / a) / a)) P μ σ := by
  have ha := div_pos hσ hf.2.1
  have hA := div_pos hP hf.1.1
  refine ⟨_, ha, μ - σ / s * m, _, hA, ?_⟩
  simpa only [div_mul_cancel₀ _ hf.1.1.ne', div_mul_cancel₀ _ hf.2.1.ne',
    add_sub_cancel] using transportFit hf ha hA (μ - σ / s * m)

/-- **Fitting an SIR incidence curve from a centred epidemic.** Given a unit-period
whole-line epidemic with incidence of mass $M>0$, mean time zero and standard deviation
$s>0$, any target of mass $P>0$, mean $\mu$ and spread $\sigma>0$ can be fitted by a
positive amplitude and a time change. The new period is positive and $\rho$ is unchanged.

Source: [B. Shayak, S. Jahedi and J. A. Yorke, *Ambiguity in identifying parameters of an SIR
model when fitting epidemic incidence data*
(Theorem 1, Proposition 1 and Theorem 2) (not read; unverified)][shayak2024ambiguity]. -/
theorem fitOfCenteredEpidemic {ρ M s P σ : ℝ} {S I : ℝ → ℝ} (h : IsWholeLineEpidemic ρ 1 S I)
    (hf : GoodFit (fun t => -deriv S t) M 0 s) (hP : 0 < P) (μ : ℝ) (hσ : 0 < σ) :
    ∃ a > 0, ∃ b : ℝ, ∃ A > 0,
      IsWholeLineEpidemic ρ a (fun t => S ((t - b) / a)) (fun t => I ((t - b) / a)) ∧
      GoodFit (fun t => A * -deriv (fun u => S ((u - b) / a)) t) P μ σ := by
  obtain ⟨a, ha, b, A, hA, hfit⟩ := matchTarget hf hP μ hσ
  exact ⟨a, ha, b, A, hA, stretchSolution h ha b, by simpa only [incidenceTimeChange]⟩

/-- **Whole-line SIR epidemic with several groups.** For $N$ groups with positive infectious
periods $\tau_i$ and reproduction matrix $(\rho_{ij})$, the susceptible fractions satisfy
$S_i(-\infty)=1$. At every real time, writing $F_i=S_i\sum_j\rho_{ij}I_j/\tau_j$, the
equations are $S_i'=-F_i$ and $I_i'=F_i-I_i/\tau_i$. At least one infectious fraction is
not identically zero. -/
def IsGroupEpidemic {N : ℕ} (ρ : Fin N → Fin N → ℝ) (τ : Fin N → ℝ)
    (S I : Fin N → ℝ → ℝ) : Prop :=
  (∃ i t, I i t ≠ 0) ∧ ∀ i, 0 < τ i ∧ Tendsto (S i) atBot (𝓝 1) ∧ ∀ t,
    let F := S i t * ∑ j, ρ i j / τ j * I j t
    HasDerivAt (S i) (-F) t ∧ HasDerivAt (I i) (F - I i t / τ i) t

private theorem stretchGroups {N : ℕ} {ρ : Fin N → Fin N → ℝ} {τ : Fin N → ℝ}
    {S I : Fin N → ℝ → ℝ} (h : IsGroupEpidemic ρ τ S I) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsGroupEpidemic ρ (fun j => a * τ j) (fun i t => S i ((t - b) / a))
      (fun i t => I i ((t - b) / a)) := by
  obtain ⟨⟨k, u, hu⟩, hsol⟩ := h
  refine ⟨⟨k, a * u + b, by simpa [mul_div_cancel_left₀ _ ha.ne']⟩, fun i => ?_⟩
  obtain ⟨hτ, hlim, hd⟩ := hsol i
  refine ⟨mul_pos ha hτ, hlim.comp (tendstoTimeChange ha b), fun t => ?_⟩
  have hsum : (∑ j, ρ i j / (a * τ j) * I j ((t - b) / a)) =
      (∑ j, ρ i j / τ j * I j ((t - b) / a)) / a := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have dt := ((hasDerivAt_id' t).sub_const b).div_const a
  obtain ⟨hS, hI⟩ := hd ((t - b) / a)
  dsimp only
  rw [hsum]
  constructor
  · convert hS.comp t dt using 1
    · rfl
    · ring
  · convert hI.comp t dt using 1
    · rfl
    · ring

/-- **Fitting aggregate incidence in a multigroup SIR epidemic.** For each reproduction
matrix with $N^2$ entries and each whole-line epidemic with that matrix, suppose the summed
incidence $-\sum_i S_i'$ has mass $M>0$, finite mean $m$ and finite standard deviation
$s>0$. Any target of mass $P>0$, mean $\mu$ and standard deviation $\sigma>0$ is attained
by multiplying all infectious periods by one positive factor $a$, applying the same time
change $(t-b)/a$ to every group and scaling aggregate incidence by $A>0$. The matrix
indexing the fits is unchanged.

Source: [B. Shayak, S. Jahedi and J. A. Yorke, *Ambiguity in identifying parameters of an SIR
model when fitting epidemic incidence data*
(Theorem 1, Proposition 1 and Theorem 2) (not read; unverified)][shayak2024ambiguity]. -/
theorem fitGroupEpidemic {N : ℕ} {ρ : Fin N → Fin N → ℝ} {τ : Fin N → ℝ}
    {S I : Fin N → ℝ → ℝ} {M m s P σ : ℝ} (h : IsGroupEpidemic ρ τ S I)
    (hf : GoodFit (fun t => ∑ i, -deriv (S i) t) M m s) (hP : 0 < P) (μ : ℝ) (hσ : 0 < σ) :
    ∃ a > 0, ∃ b : ℝ, ∃ A > 0,
      IsGroupEpidemic ρ (fun j => a * τ j) (fun i t => S i ((t - b) / a))
        (fun i t => I i ((t - b) / a)) ∧
      GoodFit (fun t => A * ∑ i, -deriv (fun u => S i ((u - b) / a)) t) P μ σ := by
  obtain ⟨a, ha, b, A, hA, hfit⟩ := matchTarget hf hP μ hσ
  refine ⟨a, ha, b, A, hA, stretchGroups h ha b, ?_⟩
  simpa only [incidenceTimeChange, Finset.sum_div] using hfit

end MathlibExt.Biology.Epidemiology.SIR.IncidenceFit
