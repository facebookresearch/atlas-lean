/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Probability.Statistics.LassoRestrictedEigenvalue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Restricted and sparse eigenvalues of a Gram matrix

For a real $p \times p$ matrix $M$, in the source the empirical Gram matrix
$E_n[f_i f_i'] = \frac1n \sum_{i=1}^n f_i f_i'$ of regressors $f_1, \dots, f_n \in \mathbb{R}^p$,
Belloni, Chen, Chernozhukov and Hansen (§3.1) measure how far $M$ is from being singular on sparse
directions by two moduli:

* `restrictedEigenvalueSq s C M`, the restricted eigenvalue $\kappa_C^2(M)$: the infimum of
  $s\,\delta'M\delta/\|\delta_T\|_1^2$ over the sets $T$ with $|T| \le s$ and the vectors of the
  restricted set `restrictedSet C T`,
  $\Delta_{C,T} = \{\delta \ne 0 : \|\delta_{T^c}\|_1 \le C\|\delta_T\|_1\}$;
* `sparseEigenvalueMin m M` and `sparseEigenvalueMax m M`, the minimal and maximal $m$-sparse
  eigenvalues: the infimum and the supremum of $\delta'M\delta$ over `sparseUnitSphere p m`, the
  unit vectors $\Delta(m) = \{\delta : \|\delta\|_0 \le m,\ \|\delta\|_2 = 1\}$ with at most $m$
  nonzero coordinates.

The source defines the three as a minimum or a maximum. `empiricalGram f` is the Gram matrix
$E_n[f_i f_i']$ itself.

## Main results

* `exists_isMinOn_sparseEigenvalueMin_isMaxOn_sparseEigenvalueMax`: for $m \ge 1$ and $p \ge 1$
  the infimum and the supremum defining the sparse eigenvalues are attained, so they are a
  minimum and a maximum.
* `sparseEigenvalueMin_le_sparseEigenvalueMax`: the minimal sparse eigenvalue is at most the
  maximal one.
* `exists_isMinOn_restrictedEigenvalueSq`: for $s \ge 1$, $p \ge 1$ and $C \ge 0$ the infimum
  defining the restricted eigenvalue is attained.

## Implementation notes

The moduli are defined as an infimum (`sInf`) or a supremum (`sSup`) of a set of real numbers, which
is $0$ when the set is empty; the results above show when they are a minimum or a maximum. The
number of nonzero coordinates $\|\delta\|_0$ is Mathlib's `hammingNorm`, the restricted set is the
cone `LassoRestrictedEigenvalue.cone T C` without the zero vector, and norms are written in
coordinates, $\|\delta\|_2^2 = \sum_j \delta_j^2$ and $\|\delta_T\|_1 = \sum_{j \in T} |\delta_j|$.
The restricted eigenvalue here, normalized by $\|\delta_T\|_1^2$, scaled by $s$ and minimized over
all supports $T$ with $|T| \le s$, is a different quantity from the restricted eigenvalue condition
`LassoRestrictedEigenvalue.RestrictedEigenvalue`, which bounds $\|X\Delta\|_2^2/n$ below by a
multiple of $\|\Delta\|_2^2$ on one cone.

## References

* [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
  instruments with an application to eminent domain*, arXiv:1010.4345v5
  (§3.1, pp. 14–16)][belloni2015optimalinstruments]
-/

@[expose] public section

open Finset Matrix Filter Topology

namespace MathlibExt.Probability.Statistics.HighDimensional

open MathlibExt.Probability.Statistics.LassoRestrictedEigenvalue (cone)

variable {n p : ℕ}

/-- **Empirical Gram matrix.** For vectors $f_1, \dots, f_n \in \mathbb{R}^p$, the real $p \times p$
matrix $E_n[f_i f_i'] = \frac1n \sum_{i=1}^n f_i f_i'$, with entries
$\frac1n \sum_{i=1}^n f_{ij} f_{ik}$; it is the zero matrix when $n = 0$.

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§3.1,
p. 15)][belloni2015optimalinstruments]. -/
noncomputable def empiricalGram (f : Fin n → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i, vecMulVec (f i) (f i)

/-- **Sparse unit vectors.** For integers $p, m \ge 0$, the set
$\Delta(m) = \{\delta \in \mathbb{R}^p : \|\delta\|_0 \le m,\ \|\delta\|_2 = 1\}$ of unit vectors
with at most $m$ nonzero coordinates, where $\|\delta\|_0$ is the number of indices $j$ with
$\delta_j \ne 0$ and $\|\delta\|_2 = (\sum_{j=1}^p \delta_j^2)^{1/2}$.

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§3.1,
p. 15)][belloni2015optimalinstruments]. -/
def sparseUnitSphere (p m : ℕ) : Set (Fin p → ℝ) :=
  {δ | hammingNorm δ ≤ m ∧ ∑ j, δ j ^ 2 = 1}

/-- **Minimal sparse eigenvalue.** For an integer $m \ge 0$ and a real $p \times p$ matrix $M$,
$\phi_{\min}(m)(M)$ is the infimum of $\delta'M\delta = \sum_{j,k} \delta_j M_{jk} \delta_k$ over
the vectors $\delta \in \mathbb{R}^p$ with $\sum_{j=1}^p \delta_j^2 = 1$ and at most $m$ nonzero
coordinates, the set $\Delta(m)$; it is $0$ when $\Delta(m)$ is empty.

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§3.1,
p. 16)][belloni2015optimalinstruments], which defines it as a minimum, for the empirical Gram matrix
$E_n[f_i f_i']$. -/
noncomputable def sparseEigenvalueMin (m : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sInf ((fun δ => δ ⬝ᵥ M *ᵥ δ) '' sparseUnitSphere p m)

/-- **Maximal sparse eigenvalue.** For an integer $m \ge 0$ and a real $p \times p$ matrix $M$,
$\phi_{\max}(m)(M)$ is the supremum of $\delta'M\delta = \sum_{j,k} \delta_j M_{jk} \delta_k$ over
the vectors $\delta \in \mathbb{R}^p$ with $\sum_{j=1}^p \delta_j^2 = 1$ and at most $m$ nonzero
coordinates, the set $\Delta(m)$; it is $0$ when $\Delta(m)$ is empty.

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§3.1,
p. 16)][belloni2015optimalinstruments], which defines it as a maximum, for the empirical Gram matrix
$E_n[f_i f_i']$. -/
noncomputable def sparseEigenvalueMax (m : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sSup ((fun δ => δ ⬝ᵥ M *ᵥ δ) '' sparseUnitSphere p m)

/-- **Restricted set.** For a real number $C$ and a set $T \subseteq \{1, \dots, p\}$, the set
$\Delta_{C,T}$ of the vectors $\delta \in \mathbb{R}^p$ with $\delta \ne 0$ and
$\|\delta_{T^c}\|_1 \le C\|\delta_T\|_1$, where $\|\delta_T\|_1 = \sum_{j \in T} |\delta_j|$ and
$T^c$ is the complement of $T$.

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§3.1,
p. 15)][belloni2015optimalinstruments], which takes $C > 0$. -/
def restrictedSet (C : ℝ) (T : Finset (Fin p)) : Set (Fin p → ℝ) :=
  cone T C \ {0}

/-- **Restricted eigenvalue on sparse supports.** For an integer $s \ge 0$, a real number $C$ and a
real $p \times p$ matrix $M$, $\kappa_C^2(M)$ is the infimum of $s\,\delta'M\delta/\|\delta_T\|_1^2$
over the sets $T \subseteq \{1, \dots, p\}$ with $|T| \le s$ and the vectors $\delta$ of the
restricted set $\Delta_{C,T} = \{\delta \ne 0 : \|\delta_{T^c}\|_1 \le C\|\delta_T\|_1\}$, where
$\delta'M\delta = \sum_{j,k} \delta_j M_{jk} \delta_k$, $\|\delta_T\|_1 = \sum_{j \in T} |\delta_j|$
and $T^c$ is the complement of $T$; it is $0$ when there is no such pair $(T, \delta)$.

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§3.1, (3.12),
p. 15)][belloni2015optimalinstruments], which defines it as a minimum, for the empirical Gram matrix
$E_n[f_i f_i']$, the sparsity $s$ of the approximation and $C > 0$. -/
noncomputable def restrictedEigenvalueSq (s : ℕ) (C : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  sInf {r | ∃ T : Finset (Fin p), #T ≤ s ∧ ∃ δ ∈ restrictedSet C T,
    r = s * (δ ⬝ᵥ M *ᵥ δ) / (∑ j ∈ T, |δ j|) ^ 2}

/-! ### Compactness of the sparse unit vectors -/

/-- The vectors with at most `m` nonzero coordinates form a closed set. -/
private theorem isClosed_setOf_hammingNorm_le (m : ℕ) :
    IsClosed {δ : Fin p → ℝ | hammingNorm δ ≤ m} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro δ hδ
  have hU : ∀ᶠ δ' in 𝓝 δ, ∀ j ∈ ({j | δ j ≠ 0} : Finset (Fin p)), δ' j ≠ 0 := by
    rw [eventually_all_finset]
    intro j hj
    exact (continuous_apply j).continuousAt.eventually_ne (by simpa using hj)
  filter_upwards [hU] with δ' hδ'
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hδ ⊢
  refine lt_of_lt_of_le hδ (card_le_card fun j hj => ?_)
  simpa using hδ' j hj

/-- The sparse unit vectors form a compact set. -/
private theorem isCompact_sparseUnitSphere (p m : ℕ) : IsCompact (sparseUnitSphere p m) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_setOf_hammingNorm_le m).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Fin p → ℝ)) (r := 1)).subset fun δ hδ => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have hj : δ j ^ 2 ≤ 1 := hδ.2 ▸ single_le_sum (fun i _ => sq_nonneg (δ i)) (mem_univ j)
    rw [Real.norm_eq_abs]
    exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

/-- For `m ≥ 1` and `p ≥ 1` some coordinate unit vector is a sparse unit vector. -/
private theorem sparseUnitSphere_nonempty {m : ℕ} (hm : 1 ≤ m) (hp : 0 < p) :
    (sparseUnitSphere p m).Nonempty := by
  refine ⟨Pi.single ⟨0, hp⟩ 1, ?_, ?_⟩
  · refine le_trans ?_ hm
    rw [hammingNorm]
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter, mem_univ, true_and] at ha hb
    rw [Pi.single_apply] at ha hb
    split_ifs at ha hb with h₁ h₂
    · exact h₁.trans h₂.symm
    all_goals simp_all
  · rw [Fintype.sum_eq_single ⟨0, hp⟩ fun j hj => by simp [hj]]
    simp

/-- **Sparse eigenvalues are a minimum and a maximum.** Let $p, m \ge 1$ and let $M$ be a real
$p \times p$ matrix. There are vectors $\delta_-, \delta_+ \in \mathbb{R}^p$ with
$\sum_{j=1}^p \delta_j^2 = 1$ and at most $m$ nonzero coordinates such that
$\delta_-'M\delta_- \le \delta'M\delta \le \delta_+'M\delta_+$ for every such vector $\delta$, where
$\delta'M\delta = \sum_{j,k} \delta_j M_{jk} \delta_k$, and $\phi_{\min}(m)(M) = \delta_-'M\delta_-$
and $\phi_{\max}(m)(M) = \delta_+'M\delta_+$: the infimum and the supremum defining the minimal and
the maximal $m$-sparse eigenvalues are attained.

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§3.1,
p. 16)][belloni2015optimalinstruments], which writes both as a minimum and a maximum; derived
here. -/
theorem exists_isMinOn_sparseEigenvalueMin_isMaxOn_sparseEigenvalueMax {m : ℕ} (hm : 1 ≤ m)
    (hp : 0 < p) (M : Matrix (Fin p) (Fin p) ℝ) :
    ∃ δ₁ ∈ sparseUnitSphere p m, ∃ δ₂ ∈ sparseUnitSphere p m,
      IsMinOn (fun δ => δ ⬝ᵥ M *ᵥ δ) (sparseUnitSphere p m) δ₁ ∧
      IsMaxOn (fun δ => δ ⬝ᵥ M *ᵥ δ) (sparseUnitSphere p m) δ₂ ∧
      sparseEigenvalueMin m M = δ₁ ⬝ᵥ M *ᵥ δ₁ ∧ sparseEigenvalueMax m M = δ₂ ⬝ᵥ M *ᵥ δ₂ := by
  have hK := isCompact_sparseUnitSphere p m
  have hne := sparseUnitSphere_nonempty hm hp
  have hq : Continuous fun δ : Fin p → ℝ => δ ⬝ᵥ M *ᵥ δ :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨δ₁, hδ₁, hmin⟩ := hK.exists_isMinOn hne hq.continuousOn
  obtain ⟨δ₂, hδ₂, hmax⟩ := hK.exists_isMaxOn hne hq.continuousOn
  exact ⟨δ₁, hδ₁, δ₂, hδ₂, hmin, hmax, (hmin.isGLB hδ₁).csInf_eq (hne.image _),
    (hmax.isLUB hδ₂).csSup_eq (hne.image _)⟩

/-- **The minimal sparse eigenvalue is at most the maximal one.** For every integer $m \ge 0$ and
every real $p \times p$ matrix $M$, $\phi_{\min}(m)(M) \le \phi_{\max}(m)(M)$, where both are taken
to be $0$ when no vector $\delta \in \mathbb{R}^p$ with $\sum_{j=1}^p \delta_j^2 = 1$ has at most
$m$ nonzero coordinates.

Source: derived here. -/
theorem sparseEigenvalueMin_le_sparseEigenvalueMax (m : ℕ) (M : Matrix (Fin p) (Fin p) ℝ) :
    sparseEigenvalueMin m M ≤ sparseEigenvalueMax m M := by
  rcases (sparseUnitSphere p m).eq_empty_or_nonempty with h | h
  · simp [sparseEigenvalueMin, sparseEigenvalueMax, h]
  · have hq : Continuous fun δ : Fin p → ℝ => δ ⬝ᵥ M *ᵥ δ :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    have hc := (isCompact_sparseUnitSphere p m).image hq
    exact csInf_le_csSup (h.image _) hc.bddBelow hc.bddAbove

/-! ### The restricted eigenvalue is a minimum -/

/-- The value set whose infimum is the restricted eigenvalue. -/
private def restrictedValues (s : ℕ) (C : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) : Set ℝ :=
  {r | ∃ T : Finset (Fin p), #T ≤ s ∧ ∃ δ ∈ restrictedSet C T,
    r = s * (δ ⬝ᵥ M *ᵥ δ) / (∑ j ∈ T, |δ j|) ^ 2}

/-- The normalized restricted set: `‖δ_T‖₁ = 1` and `‖δ_{Tᶜ}‖₁ ≤ C`. -/
private def normalizedRestrictedSet (C : ℝ) (T : Finset (Fin p)) : Set (Fin p → ℝ) :=
  {δ | ∑ j ∈ T, |δ j| = 1 ∧ ∑ j ∈ Tᶜ, |δ j| ≤ C}

private theorem isCompact_normalizedRestrictedSet (C : ℝ) (T : Finset (Fin p)) :
    IsCompact (normalizedRestrictedSet C T) := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (continuous_finsetSum _ fun j _ => (continuous_apply j).abs)
      continuous_const).inter (isClosed_le (continuous_finsetSum _ fun j _ =>
        (continuous_apply j).abs) continuous_const)
  · refine (Metric.isBounded_closedBall (x := (0 : Fin p → ℝ)) (r := max 1 C)).subset
      fun δ hδ => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_of_le_left zero_le_one)]
    intro j
    rw [Real.norm_eq_abs]
    by_cases hj : j ∈ T
    · exact le_max_of_le_left (hδ.1 ▸ single_le_sum (fun i _ => abs_nonneg (δ i)) hj)
    · exact le_max_of_le_right ((single_le_sum (fun i _ => abs_nonneg (δ i))
        (mem_compl.2 hj)).trans hδ.2)

private theorem restrictedValues_eq (s : ℕ) (C : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    restrictedValues s C M = ⋃ T ∈ ({T | #T ≤ s} : Finset (Finset (Fin p))),
      (fun δ => s * (δ ⬝ᵥ M *ᵥ δ)) '' normalizedRestrictedSet C T := by
  ext r
  simp only [restrictedValues, restrictedSet, normalizedRestrictedSet, Set.mem_ofPred_eq,
    Set.mem_iUnion, Set.mem_image, mem_filter, mem_univ, true_and, exists_prop, Set.mem_sdiff,
    Set.mem_singleton_iff, cone]
  constructor
  · rintro ⟨T, hT, δ, ⟨hcone, hδ⟩, rfl⟩
    set a := ∑ j ∈ T, |δ j| with ha_def
    have ha : 0 < a := by
      refine lt_of_le_of_ne (sum_nonneg fun j _ => abs_nonneg (δ j)) fun h0 => hδ ?_
      have hc : ∑ j ∈ Tᶜ, |δ j| = 0 := le_antisymm (by rw [← h0] at hcone; simpa using hcone)
        (sum_nonneg fun j _ => abs_nonneg _)
      funext j
      by_cases hj : j ∈ T
      · exact abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (δ i)).1
          h0.symm j hj)
      · exact abs_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (δ i)).1
          hc j (mem_compl.2 hj))
    refine ⟨T, hT, a⁻¹ • δ, ⟨?_, ?_⟩, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ha, ← mul_sum,
        ← ha_def]
      exact inv_mul_cancel₀ ha.ne'
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ha, ← mul_sum]
      calc a⁻¹ * ∑ j ∈ Tᶜ, |δ j| ≤ a⁻¹ * (C * a) :=
            mul_le_mul_of_nonneg_left hcone (inv_nonneg.2 ha.le)
        _ = C := by field_simp
    · simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      field_simp
  · rintro ⟨T, hT, δ, ⟨h1, h2⟩, rfl⟩
    refine ⟨T, hT, δ, ⟨by rwa [h1, mul_one], fun h0 => ?_⟩, by rw [h1]; simp⟩
    simp [h0] at h1

/-- **The restricted eigenvalue is a minimum.** Let $s, p \ge 1$, let $C \ge 0$ and let $M$ be a
real $p \times p$ matrix. There are a set $T \subseteq \{1, \dots, p\}$ with $|T| \le s$ and a
vector $\delta$ of the restricted set
$\Delta_{C,T} = \{\delta \ne 0 : \|\delta_{T^c}\|_1 \le C\|\delta_T\|_1\}$ such that
$\kappa_C^2(M) = s\,\delta'M\delta/\|\delta_T\|_1^2$ and
$s\,\delta'M\delta/\|\delta_T\|_1^2 \le s\,\eta'M\eta/\|\eta_{T'}\|_1^2$ for every set $T'$ with
$|T'| \le s$ and every $\eta \in \Delta_{C,T'}$, where
$\delta'M\delta = \sum_{j,k} \delta_j M_{jk} \delta_k$, $\|\delta_T\|_1 = \sum_{j \in T} |\delta_j|$
and $T^c$ is the complement of $T$: the infimum defining the restricted eigenvalue is attained.

Source: [A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, *Sparse models and methods for optimal
instruments with an application to eminent domain*, arXiv:1010.4345v5 (§3.1, (3.12),
p. 15)][belloni2015optimalinstruments], which writes it as a minimum; derived here. -/
theorem exists_isMinOn_restrictedEigenvalueSq {s : ℕ} (hs : 1 ≤ s) (hp : 0 < p) {C : ℝ}
    (hC : 0 ≤ C) (M : Matrix (Fin p) (Fin p) ℝ) :
    ∃ T : Finset (Fin p), #T ≤ s ∧ ∃ δ ∈ restrictedSet C T,
      restrictedEigenvalueSq s C M = s * (δ ⬝ᵥ M *ᵥ δ) / (∑ j ∈ T, |δ j|) ^ 2 ∧
      ∀ T' : Finset (Fin p), #T' ≤ s → ∀ η ∈ restrictedSet C T',
        s * (δ ⬝ᵥ M *ᵥ δ) / (∑ j ∈ T, |δ j|) ^ 2 ≤
          s * (η ⬝ᵥ M *ᵥ η) / (∑ j ∈ T', |η j|) ^ 2 := by
  have hq : Continuous fun δ : Fin p → ℝ => δ ⬝ᵥ M *ᵥ δ :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hK : IsCompact (restrictedValues s C M) := by
    rw [restrictedValues_eq]
    exact (finite_toSet _).isCompact_biUnion fun T _ =>
      (isCompact_normalizedRestrictedSet C T).image (continuous_const.mul hq)
  have hne : (restrictedValues s C M).Nonempty := by
    rw [restrictedValues_eq]
    refine ⟨_, Set.mem_biUnion (x := {⟨0, hp⟩}) (by simpa using hs)
      (Set.mem_image_of_mem _ (x := Pi.single ⟨0, hp⟩ 1) ⟨?_, ?_⟩)⟩
    · simp
    · rw [sum_eq_zero fun j hj => ?_]
      · exact hC
      · rw [Pi.single_eq_of_ne (by simpa using hj), abs_zero]
  obtain ⟨T, hT, δ, hδ, hr⟩ := hK.sInf_mem hne
  refine ⟨T, hT, δ, hδ, hr, fun T' hT' η hη => ?_⟩
  rw [← hr]
  exact csInf_le hK.bddBelow ⟨T', hT', η, hη, rfl⟩

end MathlibExt.Probability.Statistics.HighDimensional
