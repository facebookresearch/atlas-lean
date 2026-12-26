/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import MathlibExt.Dynamics.QualitativeEquivalence
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import MathlibExt.Algebra.MvPolynomial.TranslationSupport
import MathlibExt.Analysis.ODE.InvariantRegions

/-!
# The quasi-chemical map

A real polynomial vector field $g = (g_1, \dots, g_N)$ on $\mathbb R^N$ is *chemical* when, for
every $i$, each monomial of $g_i$ with nonzero coefficient is nonnegative at every point with
$x_i = 0$ and all other coordinates nonnegative; equivalently, every monomial of $g_i$ with a
negative coefficient contains the variable $x_i$. Given a polynomial vector field $f$, a vector
$T \in \mathbb R^N$ and a parameter $\mu$, the quasi-chemical map replaces each component $f_i$ by
$q_i(x - T / \mu) + (\mu / T_i)\, x_i\, [f_i(x - T / \mu) - q_i(x - T / \mu)]$, for chosen
polynomials $q_i$ whose translates $q_i(x - T / \mu)$ are chemical. For $T_i > 0$ and small
$\mu > 0$ the result is chemical, and the translate $K + T / \mu$ of a compact set $K$ lies in the
closed nonnegative orthant.

## Main definitions

* `IsChemicalMonomial`, `IsChemicalIn`, `IsChemical`: chemical monomials, polynomials and
  polynomial vector fields.
* `quasiChemicalMap`: the quasi-chemical map of $f$ for a translation vector $T$, a parameter
  $\mu$ and polynomials $q_i$.

## Main results

* `isChemicalMonomial_iff`, `isChemicalIn_iff`: a monomial is chemical in the coordinate $i$
  exactly when its coefficient is nonnegative or it contains $x_i$; a polynomial is chemical in
  the coordinate $i$ exactly when each of its monomials with negative coefficient contains $x_i$.
* `isChemical_iff_exists_massActionField`: a polynomial vector field is chemical exactly when it
  is the mass-action field of a reaction network with finitely many reactions and positive rate
  constants.
* `IsChemical.orthant_invariant`: for a chemical field, a solution on a convex time set that is
  nonnegative at some time stays nonnegative at every later time of that set.
* `isChemical_quasiChemicalMap`: the quasi-chemical field is chemical when the translated
  polynomials $q_i(x - T / \mu)$ are chemical, for any real $T$ and $\mu$.
* `totalDegree_quasiChemicalMap_le`: if all $f_i$ and $q_i$ have total degree at most $n$, the
  quasi-chemical field has total degree at most $n + 1$.
* `eval_quasiChemicalMap_add`: for $\mu \ne 0$ and $T_i \ne 0$, in the coordinates
  $z = x - T / \mu$ the $i$th component of the quasi-chemical field is
  $f_i(z) + \mu\,(z_i / T_i)\,(f_i(z) - q_i(z))$.
* `quasiChemicalMap_qualitativelyEquivalent`: if $T_i > 0$ for all $i$, $K$ is compact, $f$ is
  robust on $K$ and the translated $q_i$ are chemical for all small $\mu > 0$, then for all small
  $\mu > 0$ the quasi-chemical field is chemical, $K + T / \mu$ lies in the nonnegative orthant,
  and the quasi-chemical system in $K + T / \mu$ is qualitatively equivalent to $f$ in $K$.
* `quasiChemicalMap_zero`, `quasiChemicalMap_zero_qualitativelyEquivalent`: the special case
  $q = 0$, under the same hypotheses on $T$, $K$ and $f$, with a field of total degree at most
  $n + 1$ when all $f_i$ have total degree at most $n$.
* `quasiChemicalMap_isRobustBifurcation`: if $T_i > 0$ for all $i$, $K$ is compact, $f$ and $q$
  depend continuously differentiably on the parameters, $f$ undergoes a robust bifurcation at
  $\beta^*$ in $K$ and the translated $q_i$ are chemical for all small $\mu > 0$ and all
  parameters, then for all small $\mu > 0$ some parameter $\beta^{**}$ near $\beta^*$ makes the
  quasi-chemical system in $K + T / \mu$ chemical and qualitatively equivalent to $f$ at
  $\beta^*$ in $K$.

## Implementation notes

The state space is `Fin N → ℝ` with its sup norm. A polynomial vector field is a family
`g : Fin N → MvPolynomial (Fin N) ℝ`, and the system it defines is
`fun x i => MvPolynomial.eval x (g i)`. The translate $p(x - c)$ of a polynomial $p$ is
`MvPolynomial.aeval (fun k => X k + C (-c k)) p`, whose total degree is that of $p$
(`MvPolynomial.totalDegree_aeval_X_add_C`). Qualitative equivalence, robustness and robust
bifurcations are those of `MathlibExt.Dynamics.QualitativeEquivalence`, where solutions are
Mathlib's integral curves (`IsIntegralCurveOn`) and a change of time is a strictly increasing map
from one interval onto another.

## References

* [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3)
  (not read; unverified)][plesa2025mappingv3]
* [T. Plesa, *Mapping dynamical systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025))
  (not read; unverified)][plesa2025mapping]
-/

public section

open MvPolynomial Set Filter
open scoped Topology
open MathlibExt.Biology.Dynamics.ComplexBalanced (ReactionNetwork)
open MathlibExt.Dynamics

namespace Domains.Biology.Dynamics.QuasiChemicalMap

variable {N : ℕ}

/-! ### Chemical polynomials and vector fields -/

/-- **Chemical monomial.** Fix a coordinate $i$ of $\mathbb R^N$. A monomial
$\alpha\, x_1^{\nu_1} \cdots x_N^{\nu_N}$, with real coefficient $\alpha$ and exponents
$\nu_1, \dots, \nu_N \in \mathbb N$, is *chemical in the coordinate $i$* when its value is
nonnegative at every point $x \in \mathbb R^N$ with $x_i = 0$ and $x_k \ge 0$ for every $k \ne i$.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Definition 2.2, p. 4) (not read; unverified)][plesa2025mappingv3]; [T. Plesa, *Mapping dynamical
systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025), definition of chemical systems)
(not read; unverified)][plesa2025mapping]. -/
def IsChemicalMonomial (i : Fin N) (ν : Fin N →₀ ℕ) (α : ℝ) : Prop :=
  ∀ x : Fin N → ℝ, x i = 0 → (∀ k ≠ i, 0 ≤ x k) → 0 ≤ eval x (monomial ν α)

-- Unfolds `IsChemicalMonomial`.
theorem isChemicalMonomial_def {i : Fin N} {ν : Fin N →₀ ℕ} {α : ℝ} :
    IsChemicalMonomial i ν α ↔
      ∀ x : Fin N → ℝ, x i = 0 → (∀ k ≠ i, 0 ≤ x k) → 0 ≤ eval x (monomial ν α) :=
  Iff.rfl

/-- **Chemical polynomial.** Fix a coordinate $i$ of $\mathbb R^N$. A real polynomial $p$ in
$x_1, \dots, x_N$ is *chemical in the coordinate $i$* when each of its monomials, that is, each
term $c_\nu x_1^{\nu_1} \cdots x_N^{\nu_N}$ of its expansion with nonzero coefficient $c_\nu$, is
chemical in the coordinate $i$: its value is nonnegative at every point $x$ with $x_i = 0$ and
$x_k \ge 0$ for every $k \ne i$.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Definition 2.2, p. 4) (not read; unverified)][plesa2025mappingv3]; [T. Plesa, *Mapping dynamical
systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025), definition of chemical systems)
(not read; unverified)][plesa2025mapping]. -/
def IsChemicalIn (i : Fin N) (p : MvPolynomial (Fin N) ℝ) : Prop :=
  ∀ ν ∈ p.support, IsChemicalMonomial i ν (p.coeff ν)

-- Unfolds `IsChemicalIn`.
theorem isChemicalIn_def {i : Fin N} {p : MvPolynomial (Fin N) ℝ} :
    IsChemicalIn i p ↔ ∀ ν ∈ p.support, IsChemicalMonomial i ν (p.coeff ν) :=
  Iff.rfl

/-- **Chemical vector field.** A polynomial vector field $g = (g_1, \dots, g_N)$ on
$\mathbb R^N$, whose components are real polynomials in $x_1, \dots, x_N$, is *chemical* when
every component $g_i$ is chemical in the coordinate $i$: each term of $g_i$ with nonzero
coefficient is nonnegative at every point $x$ with $x_i = 0$ and $x_k \ge 0$ for every $k \ne i$.
The system $\dot x = g(x)$ is then called a chemical dynamical system.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Definition 2.2, p. 4) (not read; unverified)][plesa2025mappingv3]; [T. Plesa, *Mapping dynamical
systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025), definition of chemical systems)
(not read; unverified)][plesa2025mapping]. -/
def IsChemical (g : Fin N → MvPolynomial (Fin N) ℝ) : Prop :=
  ∀ i, IsChemicalIn i (g i)

-- Unfolds `IsChemical`.
theorem isChemical_iff {g : Fin N → MvPolynomial (Fin N) ℝ} :
    IsChemical g ↔ ∀ i, IsChemicalIn i (g i) :=
  Iff.rfl

/-- **Chemical monomials.** Fix a coordinate $i$ of $\mathbb R^N$. A monomial
$\alpha\, x_1^{\nu_1} \cdots x_N^{\nu_N}$ with $\alpha \in \mathbb R$ and
$\nu_1, \dots, \nu_N \in \mathbb N$ is nonnegative at every point $x$ with $x_i = 0$ and
$x_k \ge 0$ for every $k \ne i$ (it is chemical in the coordinate $i$) exactly when
$\alpha \ge 0$ or $\nu_i \ge 1$.

Source: derived here, from the definition of chemical monomials in [T. Plesa, *Mapping dynamical
systems into chemical reactions* (arXiv:2406.03473v3, Definition 2.2, p. 4)
(not read; unverified)][plesa2025mappingv3] and [T. Plesa, *Mapping dynamical systems into chemical
reactions* (Nonlinear Dynamics 113(22) (2025), definition of chemical systems)
(not read; unverified)][plesa2025mapping]. The statement is in the ATLAS roadmap page
*Quasi-chemical map preserves robust dynamics*. -/
theorem isChemicalMonomial_iff {i : Fin N} {ν : Fin N →₀ ℕ} {α : ℝ} :
    IsChemicalMonomial i ν α ↔ 0 ≤ α ∨ ν i ≠ 0 := by
  constructor
  · intro h
    by_contra hcon
    rw [not_or, not_le, not_not] at hcon
    obtain ⟨hα, hν⟩ := hcon
    have h1 := h (fun k => if k = i then 0 else 1) (by simp) (fun k hk => by simp [hk])
    rw [eval_monomial, Finsupp.prod, Finset.prod_eq_one] at h1
    · linarith
    · intro k hk
      have hki : k ≠ i := by
        rintro rfl
        exact (Finsupp.mem_support_iff.mp hk) hν
      simp [hki]
  · rintro (hα | hν) x hxi hx
    · rw [eval_monomial]
      refine mul_nonneg hα (Finset.prod_nonneg fun k _ => pow_nonneg ?_ _)
      by_cases hk : k = i
      · rw [hk, hxi]
      · exact hx k hk
    · rw [eval_monomial, Finsupp.prod, Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hν)
        (by rw [hxi, zero_pow hν]), mul_zero]

/-- **Negative monomials contain their own variable.** Fix a coordinate $i$ of $\mathbb R^N$. A
real polynomial $p$ in $x_1, \dots, x_N$ is chemical in the coordinate $i$ (each term of $p$ with
nonzero coefficient is nonnegative at every point $x$ with $x_i = 0$ and $x_k \ge 0$ for every
$k \ne i$) exactly when every term $c_\nu x_1^{\nu_1} \cdots x_N^{\nu_N}$ of $p$ with $c_\nu < 0$
contains $x_i$, that is, has $\nu_i \ge 1$.

Source: derived here, from the definition of chemical polynomials in [T. Plesa, *Mapping dynamical
systems into chemical reactions* (arXiv:2406.03473v3, Definition 2.2, p. 4)
(not read; unverified)][plesa2025mappingv3] and [T. Plesa, *Mapping dynamical systems into chemical
reactions* (Nonlinear Dynamics 113(22) (2025), definition of chemical systems)
(not read; unverified)][plesa2025mapping]. The statement is in the ATLAS roadmap page
*Quasi-chemical map preserves robust dynamics*. -/
theorem isChemicalIn_iff {i : Fin N} {p : MvPolynomial (Fin N) ℝ} :
    IsChemicalIn i p ↔ ∀ ν, p.coeff ν < 0 → ν i ≠ 0 := by
  constructor
  · intro h ν hν
    rcases isChemicalMonomial_iff.mp (h ν (mem_support_iff.mpr hν.ne)) with h' | h'
    · exact absurd h' (not_le.mpr hν)
    · exact h'
  · intro h ν _
    rw [isChemicalMonomial_iff]
    by_cases hν : p.coeff ν < 0
    · exact Or.inr (h ν hν)
    · exact Or.inl (not_lt.mp hν)

-- Chemical in the coordinate `i`: nonnegative coefficients on the monomials without `x_i`.
private lemma isChemicalIn_iff_coeff_nonneg {i : Fin N} {p : MvPolynomial (Fin N) ℝ} :
    IsChemicalIn i p ↔ ∀ ν, ν i = 0 → 0 ≤ p.coeff ν := by
  rw [isChemicalIn_iff]
  refine ⟨fun h ν hν => ?_, fun h ν hν hνi => ?_⟩
  · by_contra hlt
    exact h ν (not_le.mp hlt) hν
  · exact absurd (h ν hνi) (not_le.mpr hν)

-- Adding a multiple of `x_i` keeps a polynomial chemical in the coordinate `i`.
private lemma IsChemicalIn.add_C_mul_X_mul {i : Fin N} {p : MvPolynomial (Fin N) ℝ}
    (hp : IsChemicalIn i p) (h : MvPolynomial (Fin N) ℝ) (c : ℝ) :
    IsChemicalIn i (p + C c * X i * h) := by
  classical
  rw [isChemicalIn_iff_coeff_nonneg] at hp ⊢
  intro ν hν
  have : (C c * X i * h).coeff ν = 0 := by
    rw [mul_assoc, coeff_C_mul, coeff_X_mul']
    simp [hν]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, this, add_zero]
  exact hp ν hν

/-- **Chemical systems stay in the nonnegative orthant.** Let $g = (g_1, \dots, g_N)$ be a
chemical polynomial vector field on $\mathbb R^N$: for every $i$, each term of $g_i$ with nonzero
coefficient is nonnegative at every point $x$ with $x_i = 0$ and $x_k \ge 0$ for every $k \ne i$.
Let $I \subseteq \mathbb R$ be convex and let $x : \mathbb R \to \mathbb R^N$ have derivative
$x'(t) = g(x(t))$ at every $t \in I$. If every coordinate of $x(t_0)$ is nonnegative for some
$t_0 \in I$, then every coordinate of $x(t)$ is nonnegative for every $t \in I$ with $t \ge t_0$.
The existence of solutions is not asserted.

Source: derived here. The statement is in the ATLAS roadmap page
*Quasi-chemical map preserves robust dynamics*, and [T. Plesa, *Mapping dynamical systems into
chemical reactions* (arXiv:2406.03473v3, §2.2, pp. 3–4) (not read; unverified)][plesa2025mappingv3]
presents chemical systems as systems that keep nonnegative states nonnegative. -/
theorem IsChemical.orthant_invariant {g : Fin N → MvPolynomial (Fin N) ℝ} (hg : IsChemical g)
    {I : Set ℝ} (hI : Convex ℝ I) {x : ℝ → Fin N → ℝ}
    (hx : ∀ t ∈ I, HasDerivAt x (fun i => eval (x t) (g i)) t) {t₀ : ℝ} (ht₀ : t₀ ∈ I)
    (h₀ : ∀ i, 0 ≤ x t₀ i) : ∀ t ∈ I, t₀ ≤ t → ∀ i, 0 ≤ x t i := by
  refine MetaMathlibExt.orthant_invariant_of_boundary_nonneg (F := fun y i => eval y (g i)) ?_ ?_
    hI hx ht₀ h₀
  · have : ContDiff ℝ 1 (fun y : Fin N → ℝ => fun i => eval y (g i)) :=
      contDiff_pi.2 fun i => (AnalyticOnNhd.eval_mvPolynomial (g i)).contDiff
    exact this.locallyLipschitz
  · intro y hy i hi
    rw [(g i).as_sum, map_sum]
    exact Finset.sum_nonneg fun ν hν => hg i ν hν y hi fun k _ => hy k

-- The canonical network of a polynomial field: for each term `α x^ν` of `g i`, one reaction
-- from the complex `ν` to `ν` with its `i`th entry raised by one if `α > 0` and lowered by one
-- otherwise.
private noncomputable def canonicalNetwork (g : Fin N → MvPolynomial (Fin N) ℝ) :
    ReactionNetwork (Fin N) ((i : Fin N) × (g i).support) where
  src r := ⇑(r.2 : Fin N →₀ ℕ)
  prod r := Function.update ⇑(r.2 : Fin N →₀ ℕ) r.1
    (if 0 < (g r.1).coeff r.2 then (r.2 : Fin N →₀ ℕ) r.1 + 1 else (r.2 : Fin N →₀ ℕ) r.1 - 1)

-- With the absolute values of the coefficients as rates, the canonical network of a chemical
-- field has that field as its mass-action field.
private lemma massActionField_canonicalNetwork {g : Fin N → MvPolynomial (Fin N) ℝ}
    (hg : IsChemical g) (x : Fin N → ℝ) :
    (canonicalNetwork g).massActionField (fun r => |(g r.1).coeff r.2|) x =
      fun i => eval x (g i) := by
  funext s
  simp only [ReactionNetwork.massActionField, canonicalNetwork]
  rw [Fintype.sum_sigma, Finset.sum_eq_single s]
  · rw [eval_eq', ← Finset.sum_coe_sort (g s).support]
    refine Finset.sum_congr rfl fun ν _ => ?_
    simp only [Function.update_self]
    split_ifs with hc
    · push_cast
      rw [abs_of_pos hc]
      ring
    · rcases (not_lt.mp hc).lt_or_eq with hneg | hzero
      · have hν : (ν : Fin N →₀ ℕ) s ≠ 0 := (isChemicalIn_iff.1 (hg s)) ν hneg
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hν), abs_of_neg hneg]
        push_cast
        ring
      · exact absurd hzero (mem_support_iff.1 ν.2)
  · intro i _ hi
    refine Finset.sum_eq_zero fun ν _ => ?_
    simp [Function.update_of_ne (Ne.symm hi)]
  · intro h
    exact absurd (Finset.mem_univ s) h

-- A mass-action field with nonnegative rate constants is chemical.
private lemma isChemical_of_massActionField {ρ : Type*} [Fintype ρ]
    (R : ReactionNetwork (Fin N) ρ) {k : ρ → ℝ} (hk : ∀ r, 0 ≤ k r)
    {g : Fin N → MvPolynomial (Fin N) ℝ} (hg : ∀ x, R.massActionField k x = fun i => eval x (g i)) :
    IsChemical g := by
  intro s
  set P : MvPolynomial (Fin N) ℝ := ∑ r, C (k r * ((R.prod r s : ℝ) - R.src r s)) *
    monomial (Finsupp.equivFunOnFinite.symm (R.src r)) 1 with hP
  have hPg : P = g s := by
    refine MvPolynomial.funext fun x => ?_
    rw [← congrFun (hg x) s, hP, map_sum]
    simp only [ReactionNetwork.massActionField, map_mul, eval_C, eval_monomial, one_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    ring
  rw [isChemicalIn_iff_coeff_nonneg, ← hPg]
  intro ν hν
  rw [hP, coeff_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [coeff_C_mul, coeff_monomial]
  split_ifs with h
  · have hsrc : R.src r s = 0 := by
      rw [h] at hν
      simpa only [Finsupp.coe_equivFunOnFinite_symm] using hν
    rw [hsrc, Nat.cast_zero, sub_zero, mul_one]
    exact mul_nonneg (hk r) (Nat.cast_nonneg _)
  · rw [mul_zero]

/-- **Chemical vector fields are the mass-action fields.** A polynomial vector field
$g = (g_1, \dots, g_N)$ on $\mathbb R^N$, whose components are real polynomials in
$x_1, \dots, x_N$, is chemical (for every $i$, each term of $g_i$ with nonzero coefficient is
nonnegative at every point $x$ with $x_i = 0$ and $x_k \ge 0$ for every $k \ne i$) exactly when
there are a reaction network with species $1, \dots, N$ and finitely many reactions $r$, each
turning a source complex $s_r \in \mathbb N^N$ into a product complex $p_r \in \mathbb N^N$, and
positive rate constants $k_r$, whose mass-action field

$$x \mapsto \sum_r k_r\, x_1^{s_{r,1}} \cdots x_N^{s_{r,N}}\, (p_r - s_r)$$

equals $g(x)$ at every $x \in \mathbb R^N$.

Source: derived here, for the chemical systems of [T. Plesa, *Mapping dynamical systems into
chemical reactions* (arXiv:2406.03473v3, Definition 2.2, p. 4)
(not read; unverified)][plesa2025mappingv3] and [T. Plesa, *Mapping dynamical systems into chemical
reactions* (Nonlinear Dynamics 113(22) (2025), definition of chemical systems)
(not read; unverified)][plesa2025mapping]. The statement is in the ATLAS roadmap page
*Quasi-chemical map preserves robust dynamics*; the preprint associates a reaction network with
every chemical system (§2.2, p. 4) (not read; unverified) and gives a canonical one (Definition A.6,
p. 22) (not read; unverified). -/
theorem isChemical_iff_exists_massActionField (g : Fin N → MvPolynomial (Fin N) ℝ) :
    IsChemical g ↔ ∃ (ρ : Type) (_ : Fintype ρ) (R : ReactionNetwork (Fin N) ρ) (k : ρ → ℝ),
      (∀ r, 0 < k r) ∧ ∀ x, R.massActionField k x = fun i => eval x (g i) := by
  constructor
  · intro hg
    exact ⟨_, inferInstance, canonicalNetwork g, fun r => |(g r.1).coeff r.2|,
      fun r => abs_pos.2 (mem_support_iff.1 r.2.2), massActionField_canonicalNetwork hg⟩
  · rintro ⟨ρ, _, R, k, hk, hR⟩
    exact isChemical_of_massActionField R (fun r => (hk r).le) hR

/-! ### The quasi-chemical map -/

/-- **Quasi-chemical map.** Let $f = (f_1, \dots, f_N)$ and $q = (q_1, \dots, q_N)$ be polynomial
vector fields on $\mathbb R^N$ (their components are real polynomials in $x_1, \dots, x_N$), let
$T \in \mathbb R^N$ and $\mu \in \mathbb R$. The quasi-chemical map sends $f$ to the polynomial
vector field whose $i$th component is

$$q_i\Big(x - \frac{T}{\mu}\Big) + \frac{\mu}{T_i}\, x_i
  \Big[f_i\Big(x - \frac{T}{\mu}\Big) - q_i\Big(x - \frac{T}{\mu}\Big)\Big],$$

where $x - T / \mu$ is the point with coordinates $x_k - T_k / \mu$. A quotient by zero is read as
$0$: for $\mu = 0$ the shift $T / \mu$ is $0$, and for $T_i = 0$ the factor $\mu / T_i$ is $0$.

Source: introduced here, for the quasi-chemical map of [T. Plesa, *Mapping dynamical systems into
chemical reactions* (arXiv:2406.03473v3, Definition 4.1, (24), p. 10)
(not read; unverified)][plesa2025mappingv3], which is defined there for $T_k > 0$ for all $k$,
$\mu > 0$, and polynomials $q_i$ of degree at most that of $f$ whose translates $q_i(x - T / \mu)$
are chemical for all small $\mu > 0$; the preprint treats $T_i = 0$ separately, taking
$f_i(x - T / \mu)$ as the $i$th component (remark after Definition 4.1, p. 10)
(not read; unverified), while here the quotient $\mu / T_i$ is then read as $0$. The map is also
that of [T. Plesa, *Mapping dynamical systems into chemical reactions*
(Nonlinear Dynamics 113(22) (2025), Section 4) (not read; unverified)][plesa2025mapping]. -/
noncomputable def quasiChemicalMap (f q : Fin N → MvPolynomial (Fin N) ℝ) (T : Fin N → ℝ)
    (μ : ℝ) (i : Fin N) : MvPolynomial (Fin N) ℝ :=
  aeval (fun k => X k + C (-(T k / μ))) (q i) +
    C (μ / T i) * X i *
      (aeval (fun k => X k + C (-(T k / μ))) (f i) - aeval (fun k => X k + C (-(T k / μ))) (q i))

-- Unfolds `quasiChemicalMap`.
theorem quasiChemicalMap_apply (f q : Fin N → MvPolynomial (Fin N) ℝ) (T : Fin N → ℝ) (μ : ℝ)
    (i : Fin N) :
    quasiChemicalMap f q T μ i =
      aeval (fun k => X k + C (-(T k / μ))) (q i) +
        C (μ / T i) * X i *
          (aeval (fun k => X k + C (-(T k / μ))) (f i) -
            aeval (fun k => X k + C (-(T k / μ))) (q i)) := by
  rw [quasiChemicalMap]

/-- **The quasi-chemical field is chemical.** Let $f, q$ be polynomial vector fields on
$\mathbb R^N$, let $T \in \mathbb R^N$ and $\mu \in \mathbb R$, and suppose that for every $i$ the
translated polynomial $x \mapsto q_i(x - T / \mu)$ is chemical in the coordinate $i$: each of its
terms with nonzero coefficient is nonnegative at every point $x$ with $x_i = 0$ and $x_k \ge 0$
for every $k \ne i$. Then the vector field with components
$q_i(x - T / \mu) + (\mu / T_i)\, x_i \,[f_i(x - T / \mu) - q_i(x - T / \mu)]$ is chemical: for
every $i$, each term of its $i$th component with nonzero coefficient is nonnegative at every
point $x$ with $x_i = 0$ and $x_k \ge 0$ for every $k \ne i$. A quotient by zero is read as $0$.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Definition 4.1, p. 10) (not read; unverified)][plesa2025mappingv3], stated there for $T_k > 0$ for
all $k$ and $\mu > 0$; [T. Plesa, *Mapping dynamical systems into chemical reactions*
(Nonlinear Dynamics 113(22) (2025), Section 4) (not read; unverified)][plesa2025mapping]; derived
here for all real $T$ and $\mu$ and polynomials $q_i$ of any degree. -/
theorem isChemical_quasiChemicalMap {f q : Fin N → MvPolynomial (Fin N) ℝ} {T : Fin N → ℝ}
    {μ : ℝ} (hq : IsChemical fun i => aeval (fun k => X k + C (-(T k / μ))) (q i)) :
    IsChemical (quasiChemicalMap f q T μ) :=
  fun i => (hq i).add_C_mul_X_mul _ _

/-- **Degree bound for the quasi-chemical field.** Let $f, q$ be polynomial vector fields on
$\mathbb R^N$ whose components all have total degree at most $n$. Then for every
$T \in \mathbb R^N$ and $\mu \in \mathbb R$ each component
$q_i(x - T / \mu) + (\mu / T_i)\, x_i \,[f_i(x - T / \mu) - q_i(x - T / \mu)]$ of the
quasi-chemical field has total degree at most $n + 1$. A quotient by zero is read as $0$.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Definition 4.1, p. 10) (not read; unverified)][plesa2025mappingv3], stated there for $T_k > 0$ for
all $k$ and $\mu > 0$; [T. Plesa, *Mapping dynamical systems into chemical reactions*
(Nonlinear Dynamics 113(22) (2025), Section 4) (not read; unverified)][plesa2025mapping]; derived
here for all real $T$ and $\mu$. -/
theorem totalDegree_quasiChemicalMap_le {f q : Fin N → MvPolynomial (Fin N) ℝ} {T : Fin N → ℝ}
    {μ : ℝ} {n : ℕ} (hf : ∀ i, (f i).totalDegree ≤ n) (hq : ∀ i, (q i).totalDegree ≤ n)
    (i : Fin N) : (quasiChemicalMap f q T μ i).totalDegree ≤ n + 1 := by
  have hf' := (totalDegree_aeval_X_add_C (f i) fun k => -(T k / μ)).trans_le (hf i)
  have hq' := (totalDegree_aeval_X_add_C (q i) fun k => -(T k / μ)).trans_le (hq i)
  refine (totalDegree_add _ _).trans (max_le (hq'.trans (Nat.le_succ n)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  refine (add_le_add ((totalDegree_mul _ _).trans_eq (by rw [totalDegree_C, totalDegree_X]))
    ((totalDegree_sub _ _).trans (max_le hf' hq'))).trans_eq ?_
  ring

-- The translation identity as an identity of polynomials: substituting `x = z + T / μ` in the
-- `i`th component gives `f i + C (μ / T i) * X i * (f i - q i)`, for `μ ≠ 0` and `T i ≠ 0`.
private lemma aeval_quasiChemicalMap {f q : Fin N → MvPolynomial (Fin N) ℝ} {T : Fin N → ℝ} {μ : ℝ}
    (hμ : μ ≠ 0) {i : Fin N} (hT : T i ≠ 0) :
    aeval (fun k => X k + C (T k / μ)) (quasiChemicalMap f q T μ i) =
      f i + C (μ / T i) * X i * (f i - q i) := by
  have hshift (p : MvPolynomial (Fin N) ℝ) :
      aeval (fun k => X k + C (T k / μ)) (aeval (fun k => X k + C (-(T k / μ))) p) = p := by
    rw [comp_aeval_apply]
    simp only [map_add, aeval_X, aeval_C, algebraMap_eq, map_neg, add_neg_cancel_right,
      aeval_X_left_apply]
  have hC : C (μ / T i) * C (T i / μ) = (1 : MvPolynomial (Fin N) ℝ) := by
    rw [← C_mul, ← C_1]
    congr 1
    field_simp
  simp only [quasiChemicalMap, map_add, map_mul, map_sub, hshift, aeval_C, aeval_X,
    algebraMap_eq]
  linear_combination (f i - q i) * hC

/-- **Translation identity.** Let $f, q$ be polynomial vector fields on $\mathbb R^N$,
$T \in \mathbb R^N$, $\mu \ne 0$ and $T_i \ne 0$. At the point $x = z + T / \mu$, with coordinates
$z_k + T_k / \mu$, the $i$th component
$q_i(x - T / \mu) + (\mu / T_i)\, x_i \,[f_i(x - T / \mu) - q_i(x - T / \mu)]$ of the
quasi-chemical field takes the value $f_i(z) + \mu\, (z_i / T_i)\, [f_i(z) - q_i(z)]$.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Lemma 4.1, (25), p. 10) (not read; unverified)][plesa2025mappingv3], stated there for $T_k > 0$ for
all $k$ and $\mu > 0$; [T. Plesa, *Mapping dynamical systems into chemical reactions*
(Nonlinear Dynamics 113(22) (2025), Section 4) (not read; unverified)][plesa2025mapping]; derived
here for $\mu \ne 0$, $T_i \ne 0$ and polynomials $q_i$ of any degree. -/
theorem eval_quasiChemicalMap_add {f q : Fin N → MvPolynomial (Fin N) ℝ} {T : Fin N → ℝ}
    {μ : ℝ} (hμ : μ ≠ 0) {i : Fin N} (hT : T i ≠ 0) (z : Fin N → ℝ) :
    eval (z + μ⁻¹ • T) (quasiChemicalMap f q T μ i) =
      eval z (f i) + μ * (z i / T i) * (eval z (f i) - eval z (q i)) := by
  have hc : z + μ⁻¹ • T = z + fun k => T k / μ := by
    funext k
    simp [div_eq_inv_mul]
  have hev (p : MvPolynomial (Fin N) ℝ) :
      eval z (aeval (fun k => X k + C (T k / μ)) p) = eval (z + fun k => T k / μ) p := by
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C, algebraMap_eq, eval_C, eval_C]
    | add p r hp hr => rw [map_add, map_add, hp, hr, map_add]
    | mul_X p k hp =>
      rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X, map_add, eval_X, eval_C, Pi.add_apply]
  rw [hc, ← hev, aeval_quasiChemicalMap hμ hT]
  simp only [map_add, map_mul, map_sub, eval_C, eval_X]
  ring

/-- **The quasi-chemical map with $q = 0$.** For a polynomial vector field $f$ on $\mathbb R^N$,
$T \in \mathbb R^N$ and $\mu \in \mathbb R$, the quasi-chemical field of $f$ with $q = 0$ has
$i$th component $(\mu / T_i)\, x_i\, f_i(x - T / \mu)$, where $x - T / \mu$ is the point with
coordinates $x_k - T_k / \mu$ and a quotient by zero is read as $0$.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Theorem 4.2, (26), and its proof, p. 11) (not read; unverified)][plesa2025mappingv3], stated there
for $T_k > 0$ for all $k$ and $\mu > 0$; [T. Plesa, *Mapping dynamical systems into chemical
reactions* (Nonlinear Dynamics 113(22) (2025), Theorem 4.2)
(not read; unverified)][plesa2025mapping]; derived here for all real $T$ and $\mu$. -/
theorem quasiChemicalMap_zero (f : Fin N → MvPolynomial (Fin N) ℝ) (T : Fin N → ℝ) (μ : ℝ)
    (i : Fin N) :
    quasiChemicalMap f 0 T μ i =
      C (μ / T i) * X i * aeval (fun k => X k + C (-(T k / μ))) (f i) := by
  simp [quasiChemicalMap]

/-! ### Robust dynamics under the quasi-chemical map -/

-- For all small `μ > 0`, the translate `K + T / μ` of a compact `K` lies in the orthant.
private lemma exists_image_add_subset_orthant {T : Fin N → ℝ} (hT : ∀ i, 0 < T i)
    {K : Set (Fin N → ℝ)} (hK : IsCompact K) :
    ∃ μ₃ > (0 : ℝ), ∀ μ ∈ Ioo 0 μ₃, (fun y => y + μ⁻¹ • T) '' K ⊆ {x | ∀ i, 0 ≤ x i} := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hev : ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ i, |R| < μ⁻¹ * T i :=
    Filter.eventually_all.2 fun i =>
      (tendsto_inv_nhdsGT_zero.atTop_mul_const (hT i)).eventually_gt_atTop |R|
  obtain ⟨μ₃, hμ₃, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  refine ⟨μ₃, hμ₃, fun μ hμ => ?_⟩
  rintro _ ⟨y, hy, rfl⟩ i
  have h1 := hsub hμ i
  have h2 : |y i| ≤ R := by
    have := (norm_le_pi_norm y i).trans (hR y hy)
    rwa [Real.norm_eq_abs] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [neg_abs_le (y i), le_abs_self R]

/-- **Chemical systems qualitatively equivalent to a robust system.** Let $f$ and $q$ be
polynomial vector fields on $\mathbb R^N$ and let $T \in \mathbb R^N$ have $T_i > 0$ for every
$i$. Let $K \subseteq \mathbb R^N$ be compact and let $\dot y = f(y)$ be robust on $K$: for every
$F : \mathbb R^N \times \mathbb R \to \mathbb R^N$ continuously differentiable on
$\mathbb R^N \times [0, \infty)$ with $F(z, 0) = 0$ for all $z$, the systems
$\dot z = f(z) + F(z, \mu)$ and $\dot y = f(y)$, both in $K$, are qualitatively equivalent for
every $\mu$ in some interval $(0, \mu_0)$. Suppose that for some $\mu_1 > 0$ and every
$\mu \in (0, \mu_1)$, every translated polynomial $q_i(x - T / \mu)$ is chemical in the
coordinate $i$: each of its terms with nonzero coefficient is nonnegative at every point $x$ with
$x_i = 0$ and $x_k \ge 0$ for every $k \ne i$. Then for some $\mu_0 > 0$ and every
$\mu \in (0, \mu_0)$ the following hold, where $g$ is the quasi-chemical field with components

$$g_i(x) = q_i\Big(x - \frac{T}{\mu}\Big) + \frac{\mu}{T_i}\, x_i
  \Big[f_i\Big(x - \frac{T}{\mu}\Big) - q_i\Big(x - \frac{T}{\mu}\Big)\Big].$$

* The field $g$ is chemical: for every $i$, each term of $g_i$ with nonzero coefficient is
  nonnegative at every point $x$ with $x_i = 0$ and $x_k \ge 0$ for every $k \ne i$.
* The set $K + T / \mu = \{y + T / \mu : y \in K\}$ lies in the closed nonnegative orthant.
* The system $\dot x = g(x)$ in $K + T / \mu$ is qualitatively equivalent to $\dot y = f(y)$ in
  $K$: some homeomorphism $\Phi$ of $K + T / \mu$ onto $K$ and its inverse carry the solution
  curves of each system on any interval $I$, after a strictly increasing change of time from $I$
  onto an interval, onto solution curves of the other system, derivatives being taken within the
  time intervals.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Theorem 4.1 and its proof, p. 11) (not read; unverified)][plesa2025mappingv3]; [T. Plesa, *Mapping
dynamical systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025), Theorem 4.1)
(not read; unverified)][plesa2025mapping]; derived here for polynomials $q_i$ of any degree, where
the preprint takes their degree at most that of $f$ (Definition 4.1, p. 10)
(not read; unverified). -/
theorem quasiChemicalMap_qualitativelyEquivalent {f q : Fin N → MvPolynomial (Fin N) ℝ}
    {T : Fin N → ℝ} (hT : ∀ i, 0 < T i) {K : Set (Fin N → ℝ)} (hK : IsCompact K)
    (hf : IsRobust (fun y i => eval y (f i)) K)
    (hq : ∃ μ₁ > 0, ∀ μ ∈ Ioo 0 μ₁,
      IsChemical fun i => aeval (fun k => X k + C (-(T k / μ))) (q i)) :
    ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀, IsChemical (quasiChemicalMap f q T μ) ∧
      (fun y => y + μ⁻¹ • T) '' K ⊆ {x | ∀ i, 0 ≤ x i} ∧
      QualitativelyEquivalent (fun x i => eval x (quasiChemicalMap f q T μ i))
        ((fun y => y + μ⁻¹ • T) '' K) (fun y i => eval y (f i)) K := by
  obtain ⟨μ₁, hμ₁, hq⟩ := hq
  let F : (Fin N → ℝ) → ℝ → Fin N → ℝ :=
    fun z μ i => μ * (z i / T i) * (eval z (f i) - eval z (q i))
  have hFc : ContDiffOn ℝ 1 (Function.uncurry F) (univ ×ˢ Ici 0) := by
    refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
    have hev (p : MvPolynomial (Fin N) ℝ) :
        ContDiff ℝ 1 (fun w : (Fin N → ℝ) × ℝ => eval w.1 p) :=
      (AnalyticOnNhd.eval_mvPolynomial p).contDiff.comp contDiff_fst
    have hi : ContDiff ℝ 1 (fun w : (Fin N → ℝ) × ℝ => w.1 i) := by fun_prop
    exact (contDiff_snd.mul (hi.div_const _)).mul ((hev (f i)).sub (hev (q i)))
  have hF0 : ∀ z, F z 0 = 0 := fun z => by
    funext i
    simp [F]
  obtain ⟨μ₂, hμ₂, hQE⟩ := isRobust_iff.1 hf F hFc hF0
  obtain ⟨μ₃, hμ₃, horth⟩ := exists_image_add_subset_orthant hT hK
  refine ⟨min μ₁ (min μ₂ μ₃), lt_min hμ₁ (lt_min hμ₂ hμ₃), fun μ hμ => ⟨?_, ?_, ?_⟩⟩
  · exact isChemical_quasiChemicalMap (hq μ ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩)
  · exact horth μ ⟨hμ.1, hμ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  · refine (qualitativelyEquivalent_image_add
      (h := fun z => (fun y i => eval y (f i)) z + F z μ) (fun z => ?_) K).trans
      (hQE μ ⟨hμ.1, hμ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
    funext i
    exact eval_quasiChemicalMap_add hμ.1.ne' (hT i).ne' z

/-- **Chemical systems of at most one degree more.** Let $f$ be a polynomial vector field
on $\mathbb R^N$ whose components have total degree at most $n$, and let $T \in \mathbb R^N$ have
$T_i > 0$ for every $i$. Let $K \subseteq \mathbb R^N$ be compact and let $\dot y = f(y)$ be robust
on $K$: for every $F : \mathbb R^N \times \mathbb R \to \mathbb R^N$ continuously differentiable
on $\mathbb R^N \times [0, \infty)$ with $F(z, 0) = 0$ for all $z$, the systems
$\dot z = f(z) + F(z, \mu)$ and $\dot y = f(y)$, both in $K$, are qualitatively equivalent for
every $\mu$ in some interval $(0, \mu_0)$. Then for some $\mu_0 > 0$ and every
$\mu \in (0, \mu_0)$ the field $g$ with components
$g_i(x) = (\mu / T_i)\, x_i\, f_i(x - T / \mu)$ (the quasi-chemical field with $q = 0$) satisfies
the following.

* The field $g$ is chemical: for every $i$, each term of $g_i$ with nonzero coefficient is
  nonnegative at every point $x$ with $x_i = 0$ and $x_k \ge 0$ for every $k \ne i$.
* Every component $g_i$ has total degree at most $n + 1$.
* The set $K + T / \mu = \{y + T / \mu : y \in K\}$ lies in the closed nonnegative orthant.
* The system $\dot x = g(x)$ in $K + T / \mu$ is qualitatively equivalent to $\dot y = f(y)$ in
  $K$: some homeomorphism $\Phi$ of $K + T / \mu$ onto $K$ and its inverse carry the solution
  curves of each system on any interval $I$, after a strictly increasing change of time from $I$
  onto an interval, onto solution curves of the other system, derivatives being taken within the
  time intervals.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Theorem 4.2 and its proof, p. 11) (not read; unverified)][plesa2025mappingv3]; [T. Plesa, *Mapping
dynamical systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025), Theorem 4.2)
(not read; unverified)][plesa2025mapping]. -/
theorem quasiChemicalMap_zero_qualitativelyEquivalent {f : Fin N → MvPolynomial (Fin N) ℝ}
    {n : ℕ} (hn : ∀ i, (f i).totalDegree ≤ n) {T : Fin N → ℝ} (hT : ∀ i, 0 < T i)
    {K : Set (Fin N → ℝ)} (hK : IsCompact K) (hf : IsRobust (fun y i => eval y (f i)) K) :
    ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀, IsChemical (quasiChemicalMap f 0 T μ) ∧
      (∀ i, (quasiChemicalMap f 0 T μ i).totalDegree ≤ n + 1) ∧
      (fun y => y + μ⁻¹ • T) '' K ⊆ {x | ∀ i, 0 ≤ x i} ∧
      QualitativelyEquivalent (fun x i => eval x (quasiChemicalMap f 0 T μ i))
        ((fun y => y + μ⁻¹ • T) '' K) (fun y i => eval y (f i)) K := by
  have h0 : ∀ μ : ℝ, IsChemical fun i : Fin N =>
      aeval (fun k => X k + C (-(T k / μ))) ((0 : Fin N → MvPolynomial (Fin N) ℝ) i) :=
    fun μ i ν hν => by simp at hν
  obtain ⟨μ₀, hμ₀, h⟩ :=
    quasiChemicalMap_qualitativelyEquivalent hT hK hf ⟨1, one_pos, fun μ _ => h0 μ⟩
  exact ⟨μ₀, hμ₀, fun μ hμ =>
    ⟨(h μ hμ).1, totalDegree_quasiChemicalMap_le hn (fun i => by simp), (h μ hμ).2⟩⟩

/-- **Qualitative equivalence at a nearby parameter given a robust bifurcation.** Let
$f(\cdot, \beta)$
and $q(\cdot, \beta)$ be polynomial vector fields on $\mathbb R^N$ depending on parameters
$\beta \in \mathbb R^P$, such that $(y, \beta) \mapsto f(y, \beta)$ and
$(y, \beta) \mapsto q(y, \beta)$ are continuously differentiable. Let $T \in \mathbb R^N$ have
$T_i > 0$ for every $i$, let $K \subseteq \mathbb R^N$ be compact and let $\dot y = f(y, \beta)$
undergo a robust bifurcation at $\beta^*$ in $K$: $\dot y = f(y, \beta^*)$ is not robust on $K$
(for some $F(z, \mu)$ continuously differentiable on $\mathbb R^N \times [0, \infty)$ with
$F(z, 0) = 0$, no interval $(0, \mu_0)$ consists of values $\mu$ making the systems
$\dot z = f(z, \beta^*) + F(z, \mu)$ and $\dot y = f(y, \beta^*)$, both in $K$, qualitatively
equivalent),
and for every $\varepsilon > 0$ and every $F(z, \beta, \mu)$ continuously differentiable on
$\mathbb R^N \times \mathbb R^P \times [0, \infty)$ with $F(z, \beta, 0) = 0$, for all small
$\mu > 0$ some $\beta^{**}$ with $\|\beta^{**} - \beta^*\| < \varepsilon$ makes
$\dot z = f(z, \beta^{**}) + F(z, \beta^{**}, \mu)$ in $K$ qualitatively equivalent to
$\dot y = f(y, \beta^*)$ in $K$. Suppose that for some $\mu_1 > 0$, every $\mu \in (0, \mu_1)$ and
every $\beta$, each translated polynomial $q_i(x - T / \mu, \beta)$ is chemical in the coordinate
$i$ (each term with nonzero coefficient is nonnegative wherever $x_i = 0$ and $x_k \ge 0$ for
$k \ne i$). Let $\varepsilon > 0$. Then for some $\mu_0 > 0$ and every
$\mu \in (0, \mu_0)$ some $\beta^{**}$ with $\|\beta^{**} - \beta^*\| < \varepsilon$ (sup norm)
satisfies the following, where $g$ is the quasi-chemical field with components
$g_i(x) = q_i(x - T / \mu, \beta^{**}) + (\mu / T_i)\, x_i \,[f_i(x - T / \mu, \beta^{**}) -
q_i(x - T / \mu, \beta^{**})]$.

* The field $g$ is chemical: for every $i$, each term of $g_i$ with nonzero coefficient is
  nonnegative at every point $x$ with $x_i = 0$ and $x_k \ge 0$ for every $k \ne i$.
* The set $K + T / \mu = \{y + T / \mu : y \in K\}$ lies in the closed nonnegative orthant.
* The system $\dot x = g(x)$ in $K + T / \mu$ is qualitatively equivalent to
  $\dot y = f(y, \beta^*)$ in $K$: some homeomorphism $\Phi$ of $K + T / \mu$ onto $K$ and its
  inverse carry the solution curves of each system on any interval $I$, after a strictly
  increasing change of time from $I$ onto an interval, onto solution curves of the other system,
  derivatives being taken within the time intervals.

Source: [T. Plesa, *Mapping dynamical systems into chemical reactions* (arXiv:2406.03473v3,
Theorem 4.4 and its proof, p. 13) (not read; unverified)][plesa2025mappingv3]; [T. Plesa, *Mapping
dynamical systems into chemical reactions* (Nonlinear Dynamics 113(22) (2025), Theorem 4.4)
(not read; unverified)][plesa2025mapping]. The conclusion here is the qualitative equivalence of the
two systems at a nearby parameter only, not a robust bifurcation of the transformed family. Joint
continuous differentiability in $(y, \beta)$, assumed here for $f$ and $q$, is the regularity of the
preprint's parametrized systems (system (27), p. 12) (not read; unverified). The quasi-chemical
condition on the $q_i$, which the preprint's Definition 4.1 (p. 10) (not read; unverified) imposes
for one system, is assumed here for all parameters at once; derived here for polynomials $q_i$ of
any degree. -/
theorem quasiChemicalMap_isRobustBifurcation {P : ℕ}
    {f q : (Fin P → ℝ) → Fin N → MvPolynomial (Fin N) ℝ}
    (hfc : ContDiff ℝ 1 fun w : (Fin N → ℝ) × (Fin P → ℝ) => fun i => eval w.1 (f w.2 i))
    (hqc : ContDiff ℝ 1 fun w : (Fin N → ℝ) × (Fin P → ℝ) => fun i => eval w.1 (q w.2 i))
    {T : Fin N → ℝ} (hT : ∀ i, 0 < T i) {K : Set (Fin N → ℝ)} (hK : IsCompact K)
    {β₀ : Fin P → ℝ} (hB : IsRobustBifurcation (fun y β i => eval y (f β i)) β₀ K)
    (hq : ∃ μ₁ > 0, ∀ μ ∈ Ioo 0 μ₁, ∀ β,
      IsChemical fun i => aeval (fun k => X k + C (-(T k / μ))) (q β i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀, ∃ β, dist β β₀ < ε ∧
      IsChemical (quasiChemicalMap (f β) (q β) T μ) ∧
      (fun y => y + μ⁻¹ • T) '' K ⊆ {x | ∀ i, 0 ≤ x i} ∧
      QualitativelyEquivalent (fun x i => eval x (quasiChemicalMap (f β) (q β) T μ i))
        ((fun y => y + μ⁻¹ • T) '' K) (fun y i => eval y (f β₀ i)) K := by
  obtain ⟨μ₁, hμ₁, hq⟩ := hq
  let F : (Fin N → ℝ) → (Fin P → ℝ) → ℝ → Fin N → ℝ :=
    fun z β μ i => μ * (z i / T i) * (eval z (f β i) - eval z (q β i))
  have hFc : ContDiffOn ℝ 1 (fun w : (Fin N → ℝ) × (Fin P → ℝ) × ℝ => F w.1 w.2.1 w.2.2)
      (univ ×ˢ univ ×ˢ Ici 0) := by
    refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
    have hpr : ContDiff ℝ 1 fun w : (Fin N → ℝ) × (Fin P → ℝ) × ℝ => (w.1, w.2.1) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hf' : ContDiff ℝ 1 fun w : (Fin N → ℝ) × (Fin P → ℝ) × ℝ => eval w.1 (f w.2.1 i) :=
      ((contDiff_pi.1 hfc i).comp hpr :)
    have hq' : ContDiff ℝ 1 fun w : (Fin N → ℝ) × (Fin P → ℝ) × ℝ => eval w.1 (q w.2.1 i) :=
      ((contDiff_pi.1 hqc i).comp hpr :)
    have hi : ContDiff ℝ 1 (fun w : (Fin N → ℝ) × (Fin P → ℝ) × ℝ => w.1 i) := by fun_prop
    exact ((contDiff_snd.comp contDiff_snd).mul (hi.div_const _)).mul (hf'.sub hq')
  have hF0 : ∀ z β, F z β 0 = 0 := fun z β => by
    funext i
    simp [F]
  obtain ⟨μ₂, hμ₂, hQE⟩ := (isRobustBifurcation_iff.1 hB).2 ε hε F hFc hF0
  obtain ⟨μ₃, hμ₃, horth⟩ := exists_image_add_subset_orthant hT hK
  refine ⟨min μ₁ (min μ₂ μ₃), lt_min hμ₁ (lt_min hμ₂ hμ₃), fun μ hμ => ?_⟩
  obtain ⟨β, hβ, hβQE⟩ :=
    hQE μ ⟨hμ.1, hμ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  refine ⟨β, hβ, isChemical_quasiChemicalMap (hq μ ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩ β),
    horth μ ⟨hμ.1, hμ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩, ?_⟩
  refine (qualitativelyEquivalent_image_add
    (h := fun z => (fun y i => eval y (f β i)) z + F z β μ) (fun z => ?_) K).trans hβQE
  funext i
  exact eval_quasiChemicalMap_add hμ.1.ne' (hT i).ne' z

end Domains.Biology.Dynamics.QuasiChemicalMap
