/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Pi
import MathlibExt.Probability.HoeffdingBernoulliSumAbsTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimum of a random Boolean constraint satisfaction problem

We identify the two signs with bits, with false representing $+1$, so multiplication
of signs becomes exclusive or. For a fixed assignment, random literal signs make the
input to each constraint uniform even after fixing its variable tuple. Independence
across constraints, followed by a union bound over assignments, controls the optimum.
This is a statement about the optimum, not an algorithm for certifying its value.

The statement and terminology follow the roadmap page *Refutation of random constraint
satisfaction problems*. Its bibliography lists the following works; the probability estimate
below is derived here for the independent signed-tuple model.

## References

- [S. R. Allen, R. O'Donnell and D. Witmer, *How to Refute a Random CSP*][allen2015refute]
  (not read; unverified).
- [P. K. Kothari, R. Mori, R. O'Donnell and D. Witmer,
  *Sum of Squares Lower Bounds for Refuting Any CSP*][kothari2017refuting] (not read; unverified).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace RandomCSP

variable {k n m : ℕ}

/-- **Signed constraint.** A constraint is a pair $(v,s)$ with an injective ordered
variable tuple $v:[k]\hookrightarrow[n]$ and a sign vector $s\in\{0,1\}^k$. -/
abbrev Constraint (k n : ℕ) :=
  {v : Fin k → Fin n // Function.Injective v} × (Fin k → Bool)

/-- **Random instance law.** The law on lists of $m$ signed constraints is
$\bigotimes_{j=1}^m \mathrm{Unif}(C_{k,n})$, where $C_{k,n}$ is the finite set of all
signed constraints. This is a probability measure for $k\le n$; repeated draws are allowed. -/
noncomputable def instanceLaw (k n m : ℕ) : Measure (Fin m → Constraint k n) :=
  Measure.pi fun _ => uniformOn Set.univ

/-- **Satisfaction density.** For a Boolean predicate $P$ of arity $k$, its density is
$\rho(P)=|\{z\in\{0,1\}^k:P(z)=1\}|/2^k$. -/
noncomputable def density (P : (Fin k → Bool) → Bool) : ℝ :=
  ((univ.filter fun z => P z).card : ℝ) / 2 ^ k

/-- **Satisfaction indicator.** On assignment $x$ the constraint $(v,s)$ contributes
$1$ if $P((x_{v(i)}\mathbin{\mathrm{xor}}s_i)_{i=1}^k)=1$ and $0$ otherwise. -/
def score (P : (Fin k → Bool) → Bool) (x : Fin n → Bool) (c : Constraint k n) : ℝ :=
  if P (fun i => xor (x (c.1.val i)) (c.2 i)) then 1 else 0

/-- **Optimum satisfaction fraction.** For an instance $I=(c_1,\ldots,c_m)$ its value is
$\operatorname{opt}(I)=\max_x m^{-1}\sum_{j=1}^m \mathbf{1}_{P(c_j(x))}$, with the
empty instance assigned value zero. -/
noncomputable def optimum (P : (Fin k → Bool) → Bool) (I : Fin m → Constraint k n) : ℝ :=
  univ.sup' univ_nonempty fun x : Fin n → Bool => (∑ j, score P x (I j)) / m

/-- **Strong refutation at a given density and accuracy.** For $m(n)=\lceil\Delta n\rceil$,
a procedure $A$ which returns a certificate or declines strongly refutes at tolerance
$\varepsilon$ if $A(I)\ne\bot$ always implies $\operatorname{opt}(I)\le\rho(P)+\varepsilon$
and $\Pr[A(I)\ne\bot]\to1$ as $n\to\infty$. No running-time bound is imposed. -/
def StronglyRefutes (P : (Fin k → Bool) → Bool) (Δ ε : ℝ) {C : Type*}
    (A : (n : ℕ) → (Fin ⌈Δ * n⌉₊ → Constraint k n) → Option C) : Prop :=
  (∀ n I, (A n I).isSome → optimum P I ≤ density P + ε) ∧
    Tendsto (fun n => (instanceLaw k n ⌈Δ * n⌉₊).real {I | (A n I).isSome}) atTop (𝓝 1)

/-- **Support for uniform marginals.** A predicate supports $t$-wise uniformity when a
probability measure $\mu$ on $\{0,1\}^k$ has $\mu(P^{-1}(1))=1$ and, for every
$S\subseteq[k]$ of size at most $t$ and bit pattern $b$, one has
$\mu\{z:z|_S=b|_S\}=2^{-|S|}$. -/
def SupportsUniform (P : (Fin k → Bool) → Bool) (t : ℕ) : Prop :=
  ∃ μ : Measure (Fin k → Bool), IsProbabilityMeasure μ ∧ μ {z | P z} = 1 ∧
    ∀ (S : Finset (Fin k)), S.card ≤ t → ∀ b : Fin k → Bool,
      μ {z | ∀ i ∈ S, z i = b i} = (2 ^ S.card : ENNReal)⁻¹

private def flipSigns (a : Fin k → Bool) : Equiv.Perm (Fin k → Bool) :=
  Function.Involutive.toPerm (fun s i => xor (a i) (s i)) fun s => by
    funext i
    exact (Bool.xor_assoc ..).symm.trans (by simp)

private theorem sum_score (P : (Fin k → Bool) → Bool) (x : Fin n → Bool) :
    ∑ c : Constraint k n, score P x c =
      Fintype.card {v : Fin k → Fin n // Function.Injective v} *
        ((univ.filter fun z => P z).card : ℝ) := by
  rw [Fintype.sum_prod_type]
  have row (v : {v : Fin k → Fin n // Function.Injective v}) :
      ∑ s : Fin k → Bool, score P x (v, s) = ((univ.filter fun z => P z).card : ℝ) := by
    rw [show (∑ s, score P x (v, s)) = ∑ z : Fin k → Bool, if P z then (1 : ℝ) else 0 from
      Equiv.sum_comp (flipSigns (x ∘ v.val)) (fun z => if P z then (1 : ℝ) else 0)]
    simp
  simp [row]

private theorem integral_score (P : (Fin k → Bool) → Bool) (x : Fin n → Bool)
    [Nonempty {v : Fin k → Fin n // Function.Injective v}] :
    ∫ c, score P x c ∂(uniformOn Set.univ) = density P := by
  classical
  rw [integral_fintype .of_finite]
  simp only [measureReal_def, uniformOn_univ, Measure.count_singleton, one_div,
    ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast, smul_eq_mul, ← mul_sum, sum_score,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, density]
  have hpos : (0 : ℝ) < Fintype.card {v : Fin k → Fin n // Function.Injective v} :=
    Nat.cast_pos.mpr Fintype.card_pos
  field_simp

private theorem assignment_tail (P : (Fin k → Bool) → Bool) (x : Fin n → Bool)
    [Nonempty {v : Fin k → Fin n // Function.Injective v}] (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    (instanceLaw k n m).real {I | density P + ε < (∑ j, score P x (I j)) / m} ≤
      2 * Real.exp (-2 * ε ^ 2 * m) := by
  let μ : Measure (Constraint k n) := uniformOn Set.univ
  have hprob : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (uniformOn _))
  have hscore := measurable_of_countable (score P x)
  have hmean (j : Fin m) :
      ∫ I : Fin m → Constraint k n, score P x (I j) ∂(Measure.pi fun _ => μ) = density P :=
    (integral_comp_eval (μ := fun _ : Fin m => μ) (i := j) hscore.aestronglyMeasurable).trans
      (integral_score P x)
  have htail := hoeffding_bernoulli_sum_abs_tail
    (fun (j : Fin m) (I : Fin m → Constraint k n) => score P x (I j)) (density P) ε
    (iIndepFun_pi (μ := fun _ => μ) fun _ => hscore.aemeasurable)
    (fun j => (hscore.comp (measurable_pi_apply j)).aemeasurable)
    (fun j => ae_of_all _ fun I => by simp only [score]; split <;> simp) hmean hε
  change (Measure.pi fun _ : Fin m => μ).real _ ≤ _
  apply le_trans _ htail
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro I hI
  change density P + ε < (∑ j, score P x (I j)) / m at hI
  change ε * m < |(∑ j, score P x (I j)) - m * density P|
  apply lt_of_lt_of_le _ (le_abs_self _)
  have hsum := (lt_div_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m)).mp hI
  linarith

private theorem law_probability (hk : k ≤ n) (m : ℕ) :
    IsProbabilityMeasure (instanceLaw k n m) := by
  have hv : Nonempty {v : Fin k → Fin n // Function.Injective v} :=
    ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  unfold instanceLaw
  infer_instance

/-- **Finite upper tail for the optimum.** For $k\le n$, $m>0$, $m\ge\Delta n$ and
$\varepsilon>0$, the probability of $\operatorname{opt}(I)>\rho(P)+\varepsilon$ is at most
$2(2\exp(-2\varepsilon^2\Delta))^n$. -/
theorem optimum_tail_le (P : (Fin k → Bool) → Bool) (hk : k ≤ n) (hm : 0 < m)
    {Δ ε : ℝ} (hmΔ : Δ * n ≤ m) (hε : 0 < ε) :
    (instanceLaw k n m).real {I | density P + ε < optimum P I} ≤
      2 * (2 * Real.exp (-2 * ε ^ 2 * Δ)) ^ n := by
  have hv : Nonempty {v : Fin k → Fin n // Function.Injective v} :=
    ⟨Fin.castLE hk, Fin.castLE_injective hk⟩
  have hprob := law_probability hk m
  let bad (x : Fin n → Bool) := {I : Fin m → Constraint k n |
    density P + ε < (∑ j, score P x (I j)) / m}
  have union_eq : {I | density P + ε < optimum P I} = ⋃ x, bad x := by
    ext I
    simp [optimum, lt_sup'_iff, bad]
  rw [union_eq]
  calc
    _ ≤ ∑ x, (instanceLaw k n m).real (bad x) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _x : Fin n → Bool, 2 * Real.exp (-2 * ε ^ 2 * m) :=
      sum_le_sum fun x _ => assignment_tail P x hm hε
    _ = 2 * (2 : ℝ) ^ n * Real.exp (-2 * ε ^ 2 * m) := by simp; ring
    _ ≤ 2 * (2 : ℝ) ^ n * Real.exp (n * (-2 * ε ^ 2 * Δ)) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.mpr hmΔ)]
    _ = _ := by rw [Real.exp_nat_mul, mul_pow]; ring

/-- **High-probability optimum bound for random constraints.** For each arity $k\ge0$,
Boolean predicate $P$ and tolerance $\varepsilon>0$, there is a threshold $\Delta_0>0$
such that, for each fixed $\Delta\ge\Delta_0$ and $m=\lceil\Delta n\rceil$ independent
uniform constraints on $n$ variables, $\Pr[\operatorname{opt}(I)\le\rho(P)+\varepsilon]\to1$
as $n\to\infty$. It suffices to consider $n\ge\max(k,1)$, including when $k=0$.

Source: the opening paragraph of *Refutation of random constraint satisfaction problems*,
which cites [Allen, O'Donnell and Witmer, *How to Refute a Random CSP*][allen2015refute]
(not read; unverified) and [Kothari, Mori, O'Donnell and Witmer,
*Sum of Squares Lower Bounds for Refuting Any CSP*][kothari2017refuting] (not read; unverified).
The ceiling convention and the estimate are justified here. -/
theorem tendsto_optimum_le (P : (Fin k → Bool) → Bool) {ε : ℝ} (hε : 0 < ε) :
    ∃ Δ₀ : ℝ, 0 < Δ₀ ∧ ∀ Δ ≥ Δ₀,
      Tendsto (fun n : ℕ => (instanceLaw k n ⌈Δ * n⌉₊).real {I | optimum P I ≤ density P + ε})
        atTop (𝓝 1) := by
  have hsq : 0 < ε ^ 2 := by positivity
  refine ⟨1 / ε ^ 2, by positivity, ?_⟩
  intro Δ hΔ
  have hΔpos : 0 < Δ := lt_of_lt_of_le (by positivity : 0 < 1 / ε ^ 2) hΔ
  have hprod := (div_le_iff₀ hsq).mp hΔ
  have hbase : 2 * Real.exp (-2 * ε ^ 2 * Δ) < 1 := by
    rw [show -2 * ε ^ 2 * Δ = -(2 * ε ^ 2 * Δ) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_lt_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (2 * ε ^ 2 * Δ)]
  let failure (n : ℕ) := (instanceLaw k n ⌈Δ * n⌉₊).real {I | density P + ε < optimum P I}
  have hfail : Tendsto failure atTop (𝓝 0) := by
    apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg)
    · filter_upwards [eventually_ge_atTop (max k 1)] with n hn
      have hkn : k ≤ n := (le_max_left k 1).trans hn
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr ((le_max_right k 1).trans hn)
      exact optimum_tail_le P hkn (Nat.ceil_pos.mpr (mul_pos hΔpos hnpos)) (Nat.le_ceil _) hε
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase).const_mul 2
  apply Tendsto.congr' _ (show Tendsto (fun n => 1 - failure n) atTop (𝓝 1) by
    simpa using tendsto_const_nhds.sub hfail)
  filter_upwards [eventually_ge_atTop k] with n hn
  have hprob := law_probability hn ⌈Δ * n⌉₊
  symm
  exact (show {I | optimum P I ≤ density P + ε} = {I | density P + ε < optimum P I}ᶜ by
    ext I; simp).symm ▸ probReal_compl_eq_one_sub (Set.toFinite _).measurableSet

attribute [inherit_doc density] density.eq_1
attribute [inherit_doc score] score.eq_1
attribute [inherit_doc optimum] optimum.eq_1

end RandomCSP
