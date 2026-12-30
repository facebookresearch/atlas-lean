/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
public import MathlibExt.Probability.DirichletForm.LogSobolevGap
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy and spectral gap of the chain watched on a subset

The induced transition takes one original step and then waits until the next visit to the
retained set. It is generally neither a submatrix nor the matrix obtained by conditioning
a single transition on staying inside. If every outside state can reach the retained set
and the weights are nonnegative and reversible, harmonic extension identifies the induced
energy for the restricted weights with the least full-chain energy over all extensions.

The comparison is for the ordinary (Poincaré) gap, not the absolute spectral gap.
For a singleton the repository defines the infimum of the empty Rayleigh family to be zero,
so the Poincaré inequality, not numerical gap monotonicity, is the valid conclusion there.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and
Mixing Times*, 2nd ed., §13.3, Example 13.15 and Theorem 13.16, pp. 186–187.
-/

noncomputable section

namespace MathlibExt.Probability.FiniteMarkovChain.Induced

open Finset Matrix MeasureTheory ProbabilityTheory
open MathlibExt.Probability.DirichletForm
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.MarkovChainPath (shiftPath)

variable {M : ℕ}
local notation "law[" P ", " x "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
variable (P : StochasticMatrix M) (A : Finset (Fin (M + 1)))
local notation "T[" A "]" =>
  hittingAfter (fun n (w : ℕ → Fin (M + 1)) ↦ w n) (A : Set (Fin (M + 1))) 0

/-- **First-entrance distribution.** The mass at $a\in A$ is the probability that the
first visit to $A$ occurs at a finite time and at $a$, allowing time zero. If the chain
never visits $A$, that path contributes to no entry.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and
Mixing Times*, 2nd ed.,
[proof of Theorem 13.16, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202). -/
@[expose] public def entrance (x : Fin (M + 1)) (a : A) : ℝ :=
  law[P, x].real {w | ∃ n : ℕ, T[A] w = n ∧ w n = a}

/-- **Transition matrix of the induced chain.** Starting at $a\in A$, take one step and
then enter $A$ for the first time. Immediate moves within $A$, including self-loops,
therefore count as returns. If return is not certain the row can lose mass.

Source: Levin and Peres,
[Example 13.15, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202). -/
@[expose] public def traceKernel : Matrix A A ℝ := fun a b ↦ ∑ y, P.prob a y * entrance P A y b

/-- **Extension by harmonic measure.** Extend boundary data on $A$ by the expected value
at first entrance; on paths that never enter, use value zero.

Source: Levin and Peres,
[Theorem 13.16, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202). -/
@[expose] public def extension (f : A → ℝ) (x : Fin (M + 1)) : ℝ := ∑ a : A, entrance P A x a * f a

variable (reach : ∀ x ∉ A, ∃ n : ℕ, ∃ a ∈ A, 0 < (P.toMatrix ^ n) x a)

include reach in
private lemma hit_ae (x : Fin (M + 1)) : ∀ᵐ w ∂law[P, x], T[A] w < ⊤ := by
  apply ae_hittingAfter_lt_top
  intro y hy
  obtain ⟨n, a, ha, hn⟩ := reach y hy
  have e := measureReal_eval_eq_matPow P n y a
  rw [StochasticMatrix.matPow_eq_pow] at e
  have pos : 0 < law[P, y] {w | w n = a} := by
    by_contra! z; rw [nonpos_iff_eq_zero.mp z, ENNReal.toReal_zero] at e; linarith
  exact pos.trans_le (measure_mono fun w hw ↦
    (hittingAfter_coord_lt_top_iff (A : Set (Fin (M + 1))) w).mpr
    ⟨n, by change w n ∈ A; rw [show w n = a from hw]; exact ha⟩)

include reach in
private lemma dirichlet (a : A) :
    (∀ x ∉ A, entrance P A x a = ∑ y, P.prob x y * entrance P A y a) ∧
    (∀ b : A, entrance P A b a = if b = a then 1 else 0) := by
  have K := measure_hittingAfter_mem_unique P (A : Set (Fin (M + 1))) {a.val}
    (Set.singleton_subset_iff.mpr a.property)
    (hit_ae P A reach)
  refine ⟨K.1, fun b ↦ ?_⟩
  have e : entrance P A b a = ({a.val} : Set (Fin (M + 1))).indicator (fun _ ↦ (1 : ℝ)) b :=
    K.2.1 b b.property
  rw [e]; by_cases h : b = a
  · subst b; simp
  · simp [Set.indicator, h, show b.val ≠ a.val from fun eq ↦ h (Subtype.ext eq)]

include reach in
private lemma row (x : Fin (M + 1)) : ∑ a : A, entrance P A x a = 1 := by
  apply Matrix.eq_of_harmonic (P := P.toMatrix) (B := (A : Set (Fin (M + 1))))
    (Matrix.mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩) reach
    (f := fun y ↦ ∑ a : A, entrance P A y a) (g := fun _ ↦ 1) _ _ _ x
  · intro y hy; change ∑ a : A, entrance P A y a = ∑ z, P.prob y z * ∑ a : A, entrance P A z a
    simp_rw [Finset.mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun a _ ↦ (dirichlet P A reach a).1 y hy
  · intro y _; simpa only [StochasticMatrix.toMatrix, mul_one] using (P.row_sum y).symm
  · intro b hb; simp_rw [(dirichlet P A reach _).2 ⟨b, hb⟩]; simp

include reach in
private lemma ext_bd (f : A → ℝ) (a : A) : extension P A f a = f a := by
  unfold extension; simp_rw [(dirichlet P A reach _).2 a]; simp [ite_mul]

private lemma ext_step (f : A → ℝ) (x : Fin (M + 1)) : (P.toMatrix *ᵥ extension P A f) x =
    ∑ a : A, (∑ y, P.prob x y * entrance P A y a) * f a := by
  change ∑ y, P.prob x y * (∑ a : A, entrance P A y a * f a) = _
  simp_rw [Finset.mul_sum]; rw [sum_comm]; simp_rw [sum_mul, mul_assoc]

include reach in
private lemma ext_harm (f : A → ℝ) {x : (Fin (M + 1))} (hx : x ∉ A) :
    (P.toMatrix *ᵥ extension P A f) x = extension P A f x := by
  rw [ext_step]; unfold extension
  exact sum_congr rfl fun a _ ↦ by rw [← (dirichlet P A reach a).1 x hx]

private lemma ext_trace (f : A → ℝ) (a : A) :
    (P.toMatrix *ᵥ extension P A f) a = (traceKernel P A *ᵥ f) a := ext_step P A f a

include reach in
/-- **Characterization of the entrance extension.** Boundary values on $A$ extend to one
and only one function satisfying the averaging equation off $A$. On $A$, averaging that
extension for one original step gives the induced transition acting on the boundary data.
Every outside state need only be able to reach $A$.

Source: Levin and Peres,
[Theorem 13.16, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202),
and uniqueness by the finite-chain maximum principle. -/
public theorem harmonic_extension (f : A → ℝ) :
    (∀ v : Fin (M + 1) → ℝ, ((∀ a : A, v a = f a) ∧
      ∀ x ∉ A, v x = (P.toMatrix *ᵥ v) x) ↔ v = extension P A f) ∧
    ∀ a : A, (P.toMatrix *ᵥ extension P A f) a = (traceKernel P A *ᵥ f) a := by
  refine ⟨fun v ↦ ⟨fun ⟨bd, harm⟩ ↦ funext fun x ↦ ?_, ?_⟩, ext_trace P A f⟩
  · exact Matrix.eq_of_harmonic (P := P.toMatrix) (B := (A : Set (Fin (M + 1))))
      (Matrix.mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩) reach harm
      (fun y hy ↦ (ext_harm P A reach f hy).symm)
      (fun a ha ↦ (bd ⟨a, ha⟩).trans (ext_bd P A reach f ⟨a, ha⟩).symm) x
  · rintro rfl; exact ⟨ext_bd P A reach f, fun y hy ↦ (ext_harm P A reach f hy).symm⟩

include reach in
/-- **The induced rows are return laws.** The transition to $b$ is the probability that,
looking from time one onwards, the first visited state in $A$ is $b$. If every outside
state can reach $A$, these probabilities are nonnegative and sum to one.

Source: Levin and Peres,
[Example 13.15, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202). -/
public theorem trace_return (a : A) : (∀ b : A, traceKernel P A a b = law[P, a.val].real
    {w | ∃ n : ℕ, T[A] (shiftPath 1 w) = n ∧ w (1 + n) = b}) ∧
    (∀ b, 0 ≤ traceKernel P A a b) ∧ ∑ b, traceKernel P A a b = 1 := by
  refine ⟨fun b ↦ ?_,
    fun b ↦ sum_nonneg fun y _ ↦ mul_nonneg (P.nonneg _ _) ENNReal.toReal_nonneg, ?_⟩
  · let E := {w : ℕ → Fin (M + 1) | ∃ n : ℕ, T[A] w = n ∧ w n = b}
    have mE : MeasurableSet E := by
      have e : E = ⋃ n : ℕ, ((fun w : ℕ → Fin (M + 1) ↦ w n) ⁻¹' {b.val}) ∩
          ⋂ k, ⋂ (_ : k < n), ((fun w : ℕ → Fin (M + 1) ↦ w k) ⁻¹' (A : Set (Fin (M + 1)))ᶜ) := by
        ext w; simp only [E, Set.mem_ofPred_eq, hittingAfter_coord_eq_coe_iff, Set.mem_iUnion,
          Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
          Set.mem_compl_iff]
        aesop (add safe b.property)
      rw [e]; exact MeasurableSet.iUnion fun n ↦
        ((measurable_pi_apply n) (measurableSet_singleton _)).inter
        (MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
          (measurable_pi_apply k) (Set.toFinite _).measurableSet)
    exact (measureReal_preimage_shiftPath_one P a mE).symm
  · unfold traceKernel; rw [sum_comm]
    simp_rw [← Finset.mul_sum, row P A reach, mul_one]; exact P.row_sum _

include reach in
/-- **Stationary flow on the retained states.** Restricting an invariant vector to $A$
gives an invariant vector for the induced chain if every outside state can reach $A$.
No reversibility or normalization is needed. Thus the conditional
vector is stationary when the original stationary probability gives positive mass to $A$.

Source: proved here by applying stationarity to the entrance probabilities in Levin and
Peres, [Example 13.15, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202);
Theorem 13.16 there uses the reversible case. -/
public theorem trace_invariant (w : Fin (M + 1) → ℝ) (inv : ∀ y, ∑ x, w x * P.prob x y = w y)
    (b : A) : ∑ a : A, w a * traceKernel P A a b = w b := by
  let e x := entrance P A x b
  let D x := w x * (∑ y, P.prob x y * e y) - w x * e x
  have zero : ∑ x, D x = 0 := by
    unfold D; rw [sum_sub_distrib]; simp_rw [Finset.mul_sum, ← mul_assoc]; rw [sum_comm]
    simp_rw [← sum_mul, inv]; exact sub_self _
  have sub : (∑ a : A, D a) = 0 := by
    refine (sum_finset_coe D A).trans ((sum_subset (subset_univ A) (fun x _ hx ↦ ?_)).trans zero)
    change w x * (∑ y, P.prob x y * entrance P A y b) - w x * entrance P A x b = 0
    rw [← (dirichlet P A reach b).1 x hx, sub_self]
  change (∑ a : A, (w a * traceKernel P A a b - w a * entrance P A a b)) = 0 at sub
  rw [sum_sub_distrib, sub_eq_zero] at sub
  simpa only [(dirichlet P A reach b).2, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true] using sub

private lemma green {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {K : Matrix ι ι ℝ}
    (bal : IsDetailedBalance m K) (f g : ι → ℝ) :
    form m (K - 1) f g = ∑ x, m x * f x * (g x - (K *ᵥ g) x) := by
  have rev : IsDetailedBalance m (K - 1) := by
    intro x y; by_cases e : x = y
    · subst y; rfl
    · simpa [sub_apply, Matrix.one_apply, e, Ne.symm e] using bal x y
  rw [form_eq_neg_sum_mul_mulVec rev, sub_mulVec, one_mulVec, ← sum_neg_distrib]
  exact sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring

variable {m : Fin (M + 1) → ℝ} (bal : IsDetailedBalance m P.toMatrix)

include reach bal in
private lemma boundary_flux (g : Fin (M + 1) → ℝ) (f : A → ℝ) :
    form m (P.toMatrix - 1) g (extension P A f) =
      ∑ a : A, m a * g a * (f a - (traceKernel P A *ᵥ f) a) := by
  let F (x : Fin (M + 1)) := m x * g x * (extension P A f x - (P.toMatrix *ᵥ extension P A f) x)
  rw [green bal]; change ∑ x, F x = _
  rw [← sum_subset (f := F) (subset_univ A) (fun x _ h ↦ ?_), ← sum_finset_coe]
  · apply sum_congr rfl; intro a _; dsimp only [F]; rw [ext_bd P A reach, ext_trace]
  · simp [F, ext_harm P A reach f h]

include reach bal in
/-- **Detailed balance survives watching a subset.** For any reversible weights on the full
chain, their unnormalized restriction reverses the law of successive visits to $A$.
Only reachability of $A$ from each outside state is needed.

Source: Levin and Peres,
[Theorem 13.16, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202);
the restriction of reversing measures is also posed in
[Exercise 21.11(a), p. 303](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=319). -/
public theorem trace_reversible : IsDetailedBalance (fun a : A ↦ m a) (traceKernel P A) := by
  intro a b; by_cases eq : a = b
  · subst b; rfl
  let e (j : A) : A → ℝ := Pi.single j 1
  have pairing (i j : A) : form m (P.toMatrix - 1) (extension P A (e i)) (extension P A (e j)) =
      m i * (e j i - traceKernel P A i j) := by
    rw [boundary_flux P A reach bal]; simp_rw [ext_bd P A reach]
    rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hk ↦ ?_)]
    · simp [e, Matrix.col]
    · simp [e, Pi.single_eq_of_ne hk]
  have h := form_comm m (P.toMatrix - 1) (extension P A (e a)) (extension P A (e b))
  rw [pairing, pairing] at h
  simpa [e, Pi.single_eq_of_ne eq, Pi.single_eq_of_ne (Ne.symm eq)] using h

include reach bal in
/-- **Energy of an extension against harmonic data.** If $f,g$ live on $A$ and $v$ agrees
with $g$ there, assume every outside state can reach $A$ and the weights satisfy detailed
balance. The full energy pairing of $v$ with the harmonic extension of $f$ equals the
induced energy pairing of $g,f$, using unnormalized restricted weights on $A$. In
particular an extension vanishing on $A$ is energy-orthogonal to harmonic extensions.

Source: bilinear form of the calculation in Levin and Peres,
[Theorem 13.16, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202),
derived here. -/
public theorem trace_pairing (f g : A → ℝ) (v : Fin (M + 1) → ℝ) (bd : ∀ a : A, v a = g a) :
    form m (P.toMatrix - 1) v (extension P A f) =
      form (fun a : A ↦ m a) (traceKernel P A - 1) g f := by
  rw [boundary_flux P A reach bal, green (trace_reversible P A reach bal)]; simp_rw [bd]

private lemma form_difference {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (K : Matrix ι ι ℝ)
    (rows : ∀ x, ∑ y, K x y = 1) (u v : ι → ℝ) :
    form w (K - 1) (u - v) (u - v) =
      form w (K - 1) u u - 2 * form w (K - 1) u v + form w (K - 1) v v := by
  simp only [form_sub_one w rows, Pi.sub_apply]
  have E (x y : ι) : w x * K x y * (u x - v x - (u y - v y)) * (u x - v x - (u y - v y)) =
      w x * K x y * (u x - u y) * (u x - u y) -
        2 * (w x * K x y * (u x - u y) * (v x - v y)) +
        w x * K x y * (v x - v y) * (v x - v y) := by ring
  simp_rw [E, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]; ring

include reach bal in
/-- **Dirichlet principle for the induced chain.** Suppose every state outside $A$ can
reach $A$ and the weights are nonnegative and satisfy detailed balance. The first-entrance
extension matches the boundary data and minimizes the full-chain energy. Its energy equals
the trace energy with unnormalized restricted weights; the excess of any other extension is
the energy of its difference from the harmonic one.

Source: the energy identity is from Levin and Peres,
[Theorem 13.16, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202);
the exact excess and minimum formulation are derived here by bilinearity. -/
public theorem trace_minimum (hm : ∀ x, 0 ≤ m x) (f : A → ℝ) :
    let u := extension P A f
    let E := form (fun a : A ↦ m a) (traceKernel P A - 1) f f
    (∀ a : A, u a = f a) ∧ form m (P.toMatrix - 1) u u = E ∧ ∀ v : Fin (M + 1) → ℝ,
    (∀ a : A, v a = f a) →
      form m (P.toMatrix - 1) v v = E + form m (P.toMatrix - 1) (v - u) (v - u) ∧
    E ≤ form m (P.toMatrix - 1) v v := by
  intro u E
  have bd := ext_bd P A reach f
  have eu := trace_pairing P A reach bal f f u bd
  refine ⟨bd, eu, fun v hv ↦ ?_⟩
  have mix := trace_pairing P A reach bal f f v hv
  have d := form_difference m P.toMatrix P.row_sum v u
  have pos := form_sub_one_self_nonneg (P := P.toMatrix) hm P.nonneg P.row_sum (v - u)
  change form m (P.toMatrix - 1) u u = E at eu
  change form m (P.toMatrix - 1) v u = E at mix
  constructor <;> linarith

include reach bal in
/-- **Uniqueness of the minimum-energy extension.** Suppose that every outside state can
reach $A$ and has strictly positive weight, with all weights nonnegative and reversible.
An extension of the prescribed boundary data attains the trace energy if and only if it
is the first-entrance harmonic extension. Positivity on the boundary is not required.

Source: derived here from the energy identity in Levin and Peres,
[Theorem 13.16, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202),
by the finite Dirichlet uniqueness principle. -/
public theorem trace_minimizer_iff (hm : ∀ x, 0 ≤ m x) (pos : ∀ x ∉ A, 0 < m x)
    (f : A → ℝ) (v : Fin (M + 1) → ℝ) (bd : ∀ a : A, v a = f a) :
    form m (P.toMatrix - 1) v v = form (fun a : A ↦ m a) (traceKernel P A - 1) f f ↔
      v = extension P A f := by
  have min := trace_minimum P A reach bal hm f
  refine ⟨fun eq ↦ ?_, fun h ↦ h ▸ min.2.1⟩
  let d := v - extension P A f
  have zero : form m (P.toMatrix - 1) d d = 0 := by linarith only [(min.2.2 v bd).1, eq]
  let term (i j : Fin (M + 1)) := m i * P.prob i j * ((d i - d j) * (d i - d j))
  have tpos (i j) : 0 ≤ term i j :=
    mul_nonneg (mul_nonneg (hm i) (P.nonneg i j)) (mul_self_nonneg _)
  rw [form_sub_one (P := P.toMatrix) m P.row_sum] at zero
  have flat : ∑ i, ∑ j, term i j = 0 := by
    have e : (∑ i, ∑ j, term i j) = ∑ i, ∑ j, m i * P.toMatrix i j * (d i - d j) * (d i - d j) := by
      simp [term, StochasticMatrix.toMatrix, mul_assoc]
    rw [e]; linarith only [zero]
  have pair (i j) : term i j = 0 := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ tpos i j)).mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ tpos i j))).mp flat i (mem_univ _))
      j (mem_univ _)
  apply ((harmonic_extension P A reach f).1 v).mp; refine ⟨bd, fun i hi ↦ ?_⟩
  have av : (P.toMatrix *ᵥ d) i = d i := by
    change ∑ j, P.prob i j * d j = d i
    calc
      _ = ∑ j, P.prob i j * d i := by
        apply sum_congr rfl; intro j _; by_cases z : P.prob i j = 0
        · simp [z]
        · have h := (mul_eq_zero.mp (pair i j)).resolve_left (mul_ne_zero (pos i hi).ne' z)
          have same : d i - d j = 0 := (mul_self_eq_zero.mp h)
          rw [sub_eq_zero.mp same]
      _ = _ := by rw [← sum_mul, P.row_sum, one_mul]
  change (P.toMatrix *ᵥ (v - extension P A f)) i = v i - extension P A f i at av
  rw [mulVec_sub, Pi.sub_apply, ext_harm P A reach f hi] at av; linarith

/-- **Conditional stationary weights on the retained states.** Divide each retained
weight by their total. For a probability vector and positive retained mass this gives
the conditional probability vector on $A$.

Source: Levin and Peres,
[proof of Theorem 13.16, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202). -/
@[expose] public def conditioned (m : Fin (M + 1) → ℝ) (A : Finset (Fin (M + 1))) (a : A) : ℝ :=
  m a / ∑ b : A, m b

variable (hm : ∀ x, 0 ≤ m x) (mass : 0 < ∑ a : A, m a)

include hm mass in
/-- **Normalizing a restricted weight vector.** Nonnegative weights with positive mass
on $A$ yield a nonnegative probability vector there, even if the original vector is
not normalized.

Source: normalization in Levin and Peres,
[Theorem 13.16, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202). -/
public theorem conditioned_probability :
    (∀ a, 0 ≤ conditioned m A a) ∧ ∑ a, conditioned m A a = 1 := by
  refine ⟨fun a ↦ div_nonneg (hm _) mass.le, ?_⟩
  unfold conditioned; rw [← sum_div, div_self mass.ne']

private lemma centered_min {ι : Type*} [Fintype ι] (w f : ι → ℝ) (hw : ∑ x, w x = 1) (c : ℝ) :
    weightedVariance w f ≤ ∑ x, w x * (f x - c) ^ 2 := by
  rw [weightedVariance_eq_sum_sq_sub hw]
  have e (x : ι) : w x * (f x - c) ^ 2 =
      w x * f x ^ 2 - (2 * c) * (w x * f x) + w x * c ^ 2 := by ring
  simp_rw [e, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← sum_mul, hw, one_mul]
  linarith only [sq_nonneg ((∑ x, w x * f x) - c)]

include mass in
private lemma weight_cancel (a : A) : (∑ b : A, m b) * conditioned m A a = m a := by
  unfold conditioned; field_simp [mass.ne']

include hm mass in
private lemma variance_restrict (hm1 : ∑ x, m x = 1) (g : Fin (M + 1) → ℝ) :
    (∑ a : A, m a) * weightedVariance (conditioned m A) (fun a : A ↦ g a) ≤
      weightedVariance m g := by
  let c := ∑ x, m x * g x
  have min := centered_min (conditioned m A) (fun a : A ↦ g a)
    (conditioned_probability A hm mass).2 c
  calc
    _ ≤ (∑ b : A, m b) * ∑ a : A, conditioned m A a * (g a - c) ^ 2 :=
      mul_le_mul_of_nonneg_left min mass.le
    _ = ∑ a ∈ A, m a * (g a - c) ^ 2 := by
      rw [Finset.mul_sum, ← sum_finset_coe (fun x ↦ m x * (g x - c) ^ 2) A]
      apply sum_congr rfl; intro a _; rw [← mul_assoc, weight_cancel A mass]
    _ ≤ ∑ x, m x * (g x - c) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ A)
        (fun x _ _ ↦ mul_nonneg (hm _) (sq_nonneg _))
    _ = _ := (weightedVariance_eq_sum_mul_sq_sub_mean _ _ hm1).symm

include reach mass in
private lemma energy_normalize (f : A → ℝ) :
    (∑ b : A, m b) * form (conditioned m A) (traceKernel P A - 1) f f =
      form (fun a : A ↦ m a) (traceKernel P A - 1) f f := by
  have rows := fun a ↦ (trace_return P A reach a).2.2
  rw [form_sub_one _ rows, form_sub_one _ rows, mul_left_comm]; congr 1
  simp_rw [Finset.mul_sum]; apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
  rw [← weight_cancel A mass a]; ring

include reach bal hm mass in
/-- **Poincaré inequality for the induced chain.** For a finite reversible chain with
nonnegative stationary probability weights, the full chain's ordinary spectral gap
is a valid Poincaré constant on $A$ with conditional weights. This statement remains true
when $A$ is a singleton: the conditional variance then vanishes. Every outside state
must reach $A$, and $A$ must have positive mass in the original probability vector.

Source: Levin and Peres,
[Theorem 13.16, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202),
written in the equivalent Poincaré form for a nondegenerate trace. -/
public theorem trace_poincare (hm1 : ∑ x, m x = 1) (f : A → ℝ) :
    spectralGap m hm hm1 P.toMatrix * weightedVariance (conditioned m A) f ≤
      form (conditioned m A) (traceKernel P A - 1) f f := by
  let u := extension P A f
  let γ := spectralGap m hm hm1 P.toMatrix
  have hγ : 0 ≤ γ := spectralGap_nonneg (P := P.toMatrix) hm hm1 P.nonneg P.row_sum
  have var := variance_restrict A hm mass hm1 u
  have bd : (fun a : A ↦ u a) = f := funext (ext_bd P A reach f)
  rw [bd] at var
  have poin := spectralGap_mul_weightedVariance_le (P := P.toMatrix) hm hm1 P.nonneg P.row_sum u
  have E := (trace_minimum P A reach bal hm f).2.1
  change form m (P.toMatrix - 1) u u = _ at E
  rw [E, ← energy_normalize P A reach mass] at poin
  apply le_of_mul_le_mul_left (a := ∑ b : A, m b) _ mass
  rw [mul_left_comm]; exact (mul_le_mul_of_nonneg_left var hγ).trans poin

private lemma has_variance {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) {a b : ι} (ne : a ≠ b) (ha : 0 < w a) (hb : 0 < w b) :
    ∃ f, weightedVariance w f ≠ 0 := by
  classical
  let f : ι → ℝ := Pi.single a 1
  have h : w a < 1 := by
    have e := single_le_sum (f := w) (s := univ.erase a) (fun j _ ↦ hw j)
      (mem_erase.mpr ⟨Ne.symm ne, mem_univ b⟩)
    have s := sum_erase_add univ w (mem_univ a); rw [hw1] at s; linarith
  refine ⟨f, ?_⟩; rw [weightedVariance_eq_sum_sq_sub hw1]
  have s : (∑ x, w x * f x) = w a := by
    rw [sum_eq_single a (fun j _ hj ↦ by simp [f, Pi.single_eq_of_ne hj]) (by simp)]; simp [f]
  have t : (∑ x, w x * f x ^ 2) = w a := by
    rw [sum_eq_single a (fun j _ hj ↦ by simp [f, Pi.single_eq_of_ne hj]) (by simp)]; simp [f]
  rw [s, t]; nlinarith [mul_pos ha (sub_pos.mpr h)]

include reach bal hm in
/-- **Watching a subset cannot decrease the ordinary spectral gap.** Let $P$ be a finite
reversible chain with probability weights $m$. If every outside state can reach $A$ and
$A$ contains two distinct positive-weight states, the first-return chain on $A$, with
conditional weights, has gap at least that of $P$. Two positive states exclude the empty
Rayleigh infimum (which is defined as zero); no laziness assumption or absolute gap is used.

Source: Levin and Peres,
[Theorem 13.16, p. 186](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=202),
for reversible chains; here the accessibility and nondegeneracy assumptions are explicit. -/
public theorem spectralGap_le_trace (hm1 : ∑ x, m x = 1) {a b : A} (ne : a ≠ b)
    (ha : 0 < m a) (hb : 0 < m b) :
    let massPos : 0 < ∑ j : A, m j := ha.trans_le (single_le_sum (fun j _ ↦ hm j.val) (mem_univ a))
    let q := conditioned_probability A hm massPos
    spectralGap m hm hm1 P.toMatrix ≤ spectralGap (conditioned m A) q.1 q.2 (traceKernel P A) := by
  intro massPos q
  exact le_spectralGap q.1 q.2 (has_variance q.1 q.2 ne (div_pos ha massPos) (div_pos hb massPos))
    (trace_poincare P A reach bal hm massPos hm1)

end MathlibExt.Probability.FiniteMarkovChain.Induced
