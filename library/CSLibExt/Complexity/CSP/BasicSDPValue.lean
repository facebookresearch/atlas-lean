/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.CSP.BasicSDP
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The value of the basic SDP relaxation

Let $I$ be an instance of a generalized CSP with payoff functions (`PayoffInstance`), on labels
$[q]$ with $q \ge 1$ and a finite set $V$ of variables. The basic SDP relaxation of $I$ has a vector
$b_{v,a}$ for each variable $v$ and label $a$ and a distribution $\mu_c$ on $[q]^k$ for each
constraint $c$. The vectors reproduce the pair probabilities of $\mu_c$ on every constraint $c$ of
positive probability, and $\sum_a b_{v,a}$ is the same unit vector for every $v$
(`IsBasicSDPSumSolution`). The objective is the expected payoff `sdpObjective` of the local
distributions, and `sdpValue` is its optimal value $\operatorname{sdp}(I)$.

* `isGreatest_sdpValue`: the value is attained, by vectors in $\mathbb{R}^N$ for every
  $N \ge \max(|V| q, 1)$.
* `IsBasicSDPSumSolution.sdpObjective_le_sdpValue`: solutions in every real inner product space have
  objective at most $\operatorname{sdp}(I)$, so the value does not depend on the space.
* `optimum_le_sdpValue`: $\operatorname{opt}(I) \le \operatorname{sdp}(I)$.
* `isBasicSDPSolution_iff_isBasicSDPSumSolution` and `exists_isBasicSDPSolution_iff` compare the
  constraint on the sums with that of `IsBasicSDPSolution`, which asks
  $\langle b_{v,a}, b_0 \rangle = \|b_{v,a}\|^2$ for a unit vector $b_0$. The two are equivalent
  when every variable occurs in a constraint of positive probability, and they always allow the same
  local distributions, hence the same objectives.

## References

* [P. Raghavendra, *Optimal Algorithms and Inapproximability Results for Every CSP?* (STOC 2008)
  (not read; unverified)][raghavendra2008optimal]
* [P. Raghavendra and D. Steurer, *How to Round Any CSP* (FOCS 2009) (not read;
  unverified)][raghavendraSteurer2009round]
-/

@[expose] public section

namespace Cslib.Complexity.CSP.PayoffInstance

open scoped RealInnerProductSpace

section Helpers

variable {q k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- The real masses of a probability mass function on a finite type sum to one. This is
-- `MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one`, kept as a private copy, as in
-- `CSLibExt.Complexity.CSP.BasicSDP`, because that module would bring Gaussian distributions and
-- statistical models into this CSP module.
private theorem sum_toReal (p : PMF (Fin k → Fin q)) : ∑ y, (p y).toReal = 1 := by
  have h : ∑ y, p y = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum fun y _ ↦ p.apply_ne_top y, h, ENNReal.toReal_one]

/-- Pairwise orthogonal vectors have, with their sum, the inner products `‖b a‖ ^ 2`. -/
private theorem inner_sum_of_orthogonal {b : Fin q → E}
    (h : ∀ a a' : Fin q, a ≠ a' → ⟪b a, b a'⟫ = 0) (a : Fin q) :
    ⟪b a, ∑ a', b a'⟫ = ‖b a‖ ^ 2 := by
  rw [inner_sum, Finset.sum_eq_single a (fun a' _ h' ↦ h a a' h'.symm) (by simp),
    real_inner_self_eq_norm_sq]

/-- If the inner products of the vectors `b i a` are the pair probabilities of a distribution `p` on
label tuples, then the vectors of one position are pairwise orthogonal and their squared norms sum
to one. -/
private theorem orthogonal_and_sum_norm_sq {b : Fin k → Fin q → E} {p : PMF (Fin k → Fin q)}
    (h : ∀ i j a a', ⟪b i a, b j a'⟫ = ∑ y with y i = a ∧ y j = a', (p y).toReal) (i : Fin k) :
    (∀ a a', a ≠ a' → ⟪b i a, b i a'⟫ = 0) ∧ ∑ a, ‖b i a‖ ^ 2 = 1 := by
  refine ⟨fun a a' ha ↦ ?_, ?_⟩
  · rw [h, Finset.sum_eq_zero]
    intro y hy
    simp only [Finset.mem_filter] at hy
    exact absurd (hy.2.1.symm.trans hy.2.2) ha
  · simp_rw [← real_inner_self_eq_norm_sq, h, and_self]
    rw [Finset.sum_fiberwise, sum_toReal]

/-- Pairwise orthogonal vectors `b a` whose squared norms sum to one and whose inner products with a
unit vector `e` are `‖b a‖ ^ 2` sum to `e`. -/
private theorem sum_eq_of_inner {b : Fin q → E} {e : E}
    (h : ∀ a a' : Fin q, a ≠ a' → ⟪b a, b a'⟫ = 0) (hs : ∑ a, ‖b a‖ ^ 2 = 1)
    (hb : ∀ a, ⟪b a, e⟫ = ‖b a‖ ^ 2) (he : ‖e‖ = 1) :
    ∑ a, b a = e := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, he, sum_inner]
  simp_rw [hb]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum_of_orthogonal h, hs]
  norm_num

end Helpers

variable {q k : ℕ} {V Λ : Type*} [NeZero q] [Fintype V] [Fintype Λ]
  {payoff : Λ → (Fin k → Fin q) → Set.Icc (0 : ℝ) 1}

/-- **Basic SDP relaxation of a generalized CSP.** Let $I$ be an instance of a generalized CSP with
payoff functions, on labels $[q]$ with $q \ge 1$ and a finite set $V$ of variables. A candidate
solution of its basic SDP relaxation consists of vectors $b_{v,a}$ ($v \in V$, $a \in [q]$) and $e$
in a real inner product space and, for each constraint $c = (\lambda, (c_1, \dots, c_k))$, a
probability distribution $\mu_c$ on $[q]^k$. It is a solution when

* $\langle b_{c_i, a}, b_{c_j, a'} \rangle = \Pr_{y \sim \mu_c}[y_i = a \wedge y_j = a']$ for every
  constraint $c$ of positive probability under $I$, all positions $i, j$ and all labels $a, a'$;
* $\sum_{a} b_{v,a} = e$ for every $v \in V$;
* $\|e\| = 1$.

Its objective is `sdpObjective`, the expectation of $P_\lambda(y)$ when $c$ is drawn from $I$ and
$y$ from $\mu_c$. In place of the second condition, `IsBasicSDPSolution` asks
$\langle b_{v,a}, e \rangle = \|b_{v,a}\|^2$ for all $v$ and $a$; `exists_isBasicSDPSolution_iff`
shows that both allow the same local distributions.

Source: [P. Raghavendra, *Optimal Algorithms and Inapproximability Results for Every CSP?* (STOC
2008) (not read; unverified)][raghavendra2008optimal]; [P. Raghavendra and D. Steurer, *How to Round
Any CSP* (FOCS 2009) (not read; unverified)][raghavendraSteurer2009round]. -/
def IsBasicSDPSumSolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (I : PayoffInstance V payoff) (b : V → Fin q → E) (e : E)
    (μ : Λ × (Fin k → V) → PMF (Fin k → Fin q)) : Prop :=
  (∀ c ∈ I.constraints.support, ∀ (i j : Fin k) (a a' : Fin q),
      ⟪b (c.2 i) a, b (c.2 j) a'⟫ = ∑ y with y i = a ∧ y j = a', (μ c y).toReal) ∧
    (∀ v, ∑ a, b v a = e) ∧ ‖e‖ = 1

/-- **Value of the basic SDP relaxation.** Let $I$ be an instance of a generalized CSP with payoff
functions, on labels $[q]$ with $q \ge 1$ and a finite set $V$ of variables. Its basic SDP value
$\operatorname{sdp}(I)$ is the supremum of the objective
$\mathbb{E}_{c \sim I} \mathbb{E}_{y \sim \mu_c} P_\lambda(y)$, where $P_\lambda$ is the payoff of
the constraint $c$, over all $N \in \mathbb{N}$ and all solutions of the basic SDP relaxation with
vectors in $\mathbb{R}^N$ and local distributions $\mu_c$ on $[q]^k$. It is a maximum, attained in
$\mathbb{R}^N$ for every $N \ge \max(|V| q, 1)$ (`isGreatest_sdpValue`).

Source: [P. Raghavendra, *Optimal Algorithms and Inapproximability Results for Every CSP?* (STOC
2008) (not read; unverified)][raghavendra2008optimal]; [P. Raghavendra and D. Steurer, *How to Round
Any CSP* (FOCS 2009) (not read; unverified)][raghavendraSteurer2009round]. -/
noncomputable def sdpValue (I : PayoffInstance V payoff) : ℝ :=
  sSup {r | ∃ (N : ℕ) (b : V → Fin q → EuclideanSpace ℝ (Fin N)) (e : EuclideanSpace ℝ (Fin N))
    (μ : Λ × (Fin k → V) → PMF (Fin k → Fin q)),
      I.IsBasicSDPSumSolution b e μ ∧ I.sdpObjective μ = r}

section Solutions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {I : PayoffInstance V payoff} {b : V → Fin q → E} {e : E}
  {μ : Λ × (Fin k → V) → PMF (Fin k → Fin q)}

/-- Let `e` be a unit vector and let the vectors `b v a` have the pair probabilities of `μ c` on
every constraint `c` of positive probability and sum to `e` over the labels of each variable of such
a constraint. Then the vectors of the other variables can be replaced so that the result satisfies
both `IsBasicSDPSolution` and `IsBasicSDPSumSolution`, with the same `e` and `μ`. -/
private theorem exists_normalized (he : ‖e‖ = 1)
    (h : ∀ c ∈ I.constraints.support, ∀ (i j : Fin k) (a a' : Fin q),
      ⟪b (c.2 i) a, b (c.2 j) a'⟫ = ∑ y with y i = a ∧ y j = a', (μ c y).toReal)
    (hsum : ∀ c ∈ I.constraints.support, ∀ i, ∑ a, b (c.2 i) a = e) :
    ∃ b' : V → Fin q → E, I.IsBasicSDPSolution b' e μ ∧ I.IsBasicSDPSumSolution b' e μ := by
  classical
  let used (v : V) : Prop := ∃ c ∈ I.constraints.support, ∃ i, c.2 i = v
  let b' (v : V) (a : Fin q) : E := if used v then b v a else if a = 0 then e else 0
  have hb' {c} (hc : c ∈ I.constraints.support) (i a) : b' (c.2 i) a = b (c.2 i) a :=
    ite_eq_left ⟨c, hc, i, rfl⟩
  have hcorr : ∀ c ∈ I.constraints.support, ∀ (i j : Fin k) (a a' : Fin q),
      ⟪b' (c.2 i) a, b' (c.2 j) a'⟫ = ∑ y with y i = a ∧ y j = a', (μ c y).toReal := by
    intro c hc i j a a'
    rw [hb' hc, hb' hc, h c hc]
  refine ⟨b', ⟨hcorr, fun v a ↦ ?_, he⟩, hcorr, fun v ↦ ?_, he⟩
  · by_cases hv : used v
    · obtain ⟨c, hc, i, rfl⟩ := hv
      rw [hb' hc, ← hsum c hc i]
      exact inner_sum_of_orthogonal (orthogonal_and_sum_norm_sq (h c hc) i).1 a
    · by_cases ha : a = 0 <;> simp [b', hv, ha, he]
  · by_cases hv : used v
    · obtain ⟨c, hc, i, rfl⟩ := hv
      simp_rw [hb' hc, hsum c hc i]
    · simp [b', hv]

/-- In a solution in the sense of `IsBasicSDPSolution`, the vectors of a variable that occurs in a
constraint of positive probability sum to the unit vector of the solution. -/
private theorem IsBasicSDPSolution.sum_eq (h : I.IsBasicSDPSolution b e μ)
    {c : Λ × (Fin k → V)} (hc : c ∈ I.constraints.support) (i : Fin k) :
    ∑ a, b (c.2 i) a = e := by
  have h' := orthogonal_and_sum_norm_sq (b := fun i ↦ b (c.2 i)) (h.1 c hc) i
  exact sum_eq_of_inner h'.1 h'.2 (h.2.1 _) h.2.2

/-- **The two forms of the basic SDP constraints agree on used variables.** Let $I$ be an instance
of a generalized CSP with payoff functions, on labels $[q]$ with $q \ge 1$ and a finite set $V$ of
variables, such that every variable occurs in some constraint of positive probability. Then vectors
$b_{v,a}$ and $e$ in a real inner product space and local distributions $\mu_c$ satisfy
`IsBasicSDPSolution`, which asks $\langle b_{v,a}, e \rangle = \|b_{v,a}\|^2$ for all $v$ and $a$,
if and only if they satisfy `IsBasicSDPSumSolution`, which asks $\sum_a b_{v,a} = e$ for all $v$. -/
theorem isBasicSDPSolution_iff_isBasicSDPSumSolution
    (hI : ∀ v, ∃ c ∈ I.constraints.support, ∃ i, c.2 i = v) :
    I.IsBasicSDPSolution b e μ ↔ I.IsBasicSDPSumSolution b e μ := by
  refine ⟨fun h ↦ ⟨h.1, fun v ↦ ?_, h.2.2⟩, fun h ↦ ⟨h.1, fun v a ↦ ?_, h.2.2⟩⟩ <;>
    obtain ⟨c, hc, i, rfl⟩ := hI v
  · exact h.sum_eq hc i
  · have h' := orthogonal_and_sum_norm_sq (b := fun i ↦ b (c.2 i)) (h.1 c hc) i
    rw [← h.2.1 (c.2 i)]
    exact inner_sum_of_orthogonal h'.1 a

/-- **The two forms of the basic SDP allow the same local distributions.** Let $I$ be an instance of
a generalized CSP with payoff functions, on labels $[q]$ with $q \ge 1$ and a finite set $V$ of
variables. Let $e$ be a vector in a real inner product space and let $\mu_c$ be a distribution on
$[q]^k$ for each constraint $c$. Some vectors $b_{v,a}$ in that space make $(b, e, \mu)$ satisfy
`IsBasicSDPSolution` if and only if some vectors make it satisfy `IsBasicSDPSumSolution`. The
objective depends only on $\mu$, so both forms have the same attainable objectives. -/
theorem exists_isBasicSDPSolution_iff (I : PayoffInstance V payoff) (e : E)
    (μ : Λ × (Fin k → V) → PMF (Fin k → Fin q)) :
    (∃ b : V → Fin q → E, I.IsBasicSDPSolution b e μ) ↔
      ∃ b : V → Fin q → E, I.IsBasicSDPSumSolution b e μ := by
  constructor
  · rintro ⟨b, h⟩
    obtain ⟨b', -, hb'⟩ := exists_normalized (I := I) (b := b) (μ := μ) h.2.2 h.1
      fun c hc i ↦ h.sum_eq hc i
    exact ⟨b', hb'⟩
  · rintro ⟨b, h⟩
    obtain ⟨b', hb', -⟩ := exists_normalized (I := I) (b := b) (μ := μ) h.2.2 h.1
      fun c _ i ↦ h.2.1 (c.2 i)
    exact ⟨b', hb'⟩

end Solutions

/-- A real inner product space of finite dimension at most `N` embeds isometrically in `ℝ^N`. -/
private theorem exists_linearIsometry {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {N : ℕ} (h : Module.finrank ℝ S ≤ N) :
    Nonempty (S →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) := by
  let B := stdOrthonormalBasis ℝ S
  let f : S →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    B.toBasis.constr ℝ fun i ↦ EuclideanSpace.single (Fin.castLE h i) 1
  refine ⟨f.isometryOfOrthonormal (v := B.toBasis) (by simp) ?_⟩
  have : f ∘ B.toBasis = (fun i : Fin N ↦ EuclideanSpace.single i (1 : ℝ)) ∘ Fin.castLE h := by
    ext1 i
    simp only [f, Function.comp_apply, Module.Basis.constr_basis]
  rw [this]
  exact EuclideanSpace.orthonormal_single.comp _ (Fin.castLE_injective h)

/-- **Basic SDP solutions embed in Euclidean space.** Let $I$ be an instance of a generalized CSP
with payoff functions, on labels $[q]$ with $q \ge 1$ and a finite set $V$ of variables. If vectors
$b_{v,a}$ and $e$ in a real inner product space and local distributions $\mu_c$ solve the basic SDP
relaxation of $I$ (`IsBasicSDPSumSolution`), then for every $N \ge |V| q$ with $N > 0$ there are
vectors in $\mathbb{R}^N$ that solve it with the same local distributions. -/
theorem IsBasicSDPSumSolution.exists_euclideanSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {I : PayoffInstance V payoff} {b : V → Fin q → E} {e : E}
    {μ : Λ × (Fin k → V) → PMF (Fin k → Fin q)} (h : I.IsBasicSDPSumSolution b e μ) {N : ℕ}
    (hN : Fintype.card V * q ≤ N) (hN₀ : 0 < N) :
    ∃ (b' : V → Fin q → EuclideanSpace ℝ (Fin N)) (e' : EuclideanSpace ℝ (Fin N)),
      I.IsBasicSDPSumSolution b' e' μ := by
  obtain ⟨hcorr, hsum, he⟩ := h
  obtain ⟨S, hS, hSN, hbS, heS⟩ : ∃ S : Submodule ℝ E, FiniteDimensional ℝ S ∧
      Module.finrank ℝ S ≤ N ∧ (∀ v a, b v a ∈ S) ∧ e ∈ S := by
    cases isEmpty_or_nonempty V with
    | inl hV =>
      have he' : e ≠ 0 := by
        rintro rfl
        simp at he
      exact ⟨ℝ ∙ e, inferInstance, (finrank_span_singleton he').trans_le hN₀, hV.elim,
        Submodule.mem_span_singleton_self e⟩
    | inr hV =>
      have hmem v a : b v a ∈ Submodule.span ℝ (Set.range fun p : V × Fin q ↦ b p.1 p.2) :=
        Submodule.subset_span ⟨(v, a), rfl⟩
      refine ⟨_, .span_of_finite ℝ (Set.finite_range _), (finrank_range_le_card _).trans ?_, hmem,
        ?_⟩
      · simpa using hN
      · rw [← hsum hV.some]
        exact Submodule.sum_mem _ fun a _ ↦ hmem _ a
  obtain ⟨L⟩ := exists_linearIsometry hSN
  refine ⟨fun v a ↦ L ⟨b v a, hbS v a⟩, L ⟨e, heS⟩, fun c hc i j a a' ↦ ?_, fun v ↦ ?_, ?_⟩
  · rw [L.inner_map_map, ← hcorr c hc i j a a']
    rfl
  · rw [← map_sum]
    congr 1
    ext
    simp [hsum v]
  · rw [L.norm_map, ← he]
    rfl

/-- The formula of `sdpObjective` for real weights `p c` on label tuples, not only distributions. -/
private noncomputable def weightObjective (I : PayoffInstance V payoff)
    (p : Λ × (Fin k → V) → (Fin k → Fin q) → ℝ) : ℝ :=
  ∑ c, (I.constraints c).toReal * ∑ y, p c y * (payoff c.1 y).val

/-- The solutions of the basic SDP relaxation in `ℝ^N` whose vectors `b v a` have norm at most one,
with the local distributions given by their weights. -/
private noncomputable def boundedSolutions (I : PayoffInstance V payoff) (N : ℕ) :
    Set ((V → Fin q → EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) ×
      (Λ × (Fin k → V) → (Fin k → Fin q) → ℝ)) :=
  ((Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall 0 1) ×ˢ
      (Metric.sphere 0 1 ×ˢ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc 0 1)) ∩
    ((⋂ c ∈ I.constraints.support, ⋂ (i) (j) (a) (a'),
      {z | ⟪z.1 (c.2 i) a, z.1 (c.2 j) a'⟫ = ∑ y with y i = a ∧ y j = a', z.2.2 c y}) ∩
      ((⋂ v, {z | ∑ a, z.1 v a = z.2.1}) ∩ ⋂ c, {z | ∑ y, z.2.2 c y = 1}))

/-- The set `boundedSolutions` is compact. -/
private theorem isCompact_boundedSolutions (I : PayoffInstance V payoff) (N : ℕ) :
    IsCompact (I.boundedSolutions N) := by
  refine IsCompact.inter_right ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1).prod
      ((isCompact_sphere 0 1).prod (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
        isCompact_Icc))
  · refine isClosed_biInter fun c _ ↦ isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_iInter fun a ↦ isClosed_iInter fun a' ↦ isClosed_eq ?_ ?_ <;> fun_prop
  · exact isClosed_iInter fun v ↦ isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun c ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- For `N ≥ |V| q` with `N > 0`, every solution of the basic SDP relaxation, in any real inner
product space, has the objective of some point of `boundedSolutions` in `ℝ^N`. -/
private theorem IsBasicSDPSumSolution.exists_mem_boundedSolutions {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {I : PayoffInstance V payoff}
    {b : V → Fin q → E} {e : E} {μ : Λ × (Fin k → V) → PMF (Fin k → Fin q)}
    (h : I.IsBasicSDPSumSolution b e μ) {N : ℕ} (hN : Fintype.card V * q ≤ N) (hN₀ : 0 < N) :
    ∃ z ∈ I.boundedSolutions N, I.weightObjective z.2.2 = I.sdpObjective μ := by
  classical
  obtain ⟨b₁, e', h₁⟩ := h.exists_euclideanSpace hN hN₀
  obtain ⟨b', hb', h'⟩ := exists_normalized h₁.2.2 h₁.1 fun c _ i ↦ h₁.2.1 (c.2 i)
  refine ⟨(b', e', fun c y ↦ (μ c y).toReal), ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, rfl⟩
  · intro v _ a _
    have h₂ := hb'.2.1 v a
    have h₃ := real_inner_le_norm (b' v a) e'
    rw [h₂, h'.2.2] at h₃
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_nonneg (b' v a)]
  · simpa using h'.2.2
  · exact fun c _ y _ ↦ ⟨ENNReal.toReal_nonneg, by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((μ c).coe_le_one y)⟩
  · simp only [Set.mem_iInter]
    intro c hc i j a a'
    have := h'.1 c hc i j a a'
    simp only [Set.mem_ofPred_eq]
    convert this
  · simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using h'.2.1
  · simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using fun c ↦ sum_toReal (μ c)

/-- The vectors of every point of `boundedSolutions` solve the basic SDP relaxation with some local
distributions of the same objective. -/
private theorem exists_solution_of_mem_boundedSolutions {I : PayoffInstance V payoff} {N : ℕ}
    {z} (hz : z ∈ I.boundedSolutions N) :
    ∃ μ, I.IsBasicSDPSumSolution z.1 z.2.1 μ ∧ I.sdpObjective μ = I.weightObjective z.2.2 := by
  classical
  obtain ⟨⟨-, he, hp⟩, hcorr, hsum, hone⟩ := hz
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hcorr hsum hone
  have hp' c y : 0 ≤ z.2.2 c y := (hp c (Set.mem_univ c) y (Set.mem_univ y)).1
  let μ (c : Λ × (Fin k → V)) : PMF (Fin k → Fin q) :=
    PMF.ofFintype (fun y ↦ ENNReal.ofReal (z.2.2 c y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hp' c y, hone c, ENNReal.ofReal_one])
  have hμ c y : (μ c y).toReal = z.2.2 c y := by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp' c y)]
  refine ⟨μ, ⟨fun c hc i j a a' ↦ ?_, hsum, by simpa using he⟩, ?_⟩
  · simp_rw [hμ]
    convert hcorr c hc i j a a'
  · simp_rw [sdpObjective, weightObjective, hμ]

-- The next two proofs adapt those of the test module `CSLibExtTest.Complexity.CSP.BasicSDP`.
/-- **Integral solution of the basic SDP.** Let $I$ be an instance of a generalized CSP with payoff
functions, on labels $[q]$ with $q \ge 1$ and a finite set $V$ of variables, and let $x : V \to [q]$
be an assignment. The numbers $b_{v,a} = 1$ if $x(v) = a$ and $0$ otherwise, as vectors in
$\mathbb{R}$, with $e = 1$ and, on each constraint, the point mass at the labels that $x$ gives its
positions, solve the basic SDP relaxation of $I$. -/
theorem isBasicSDPSumSolution_integral (I : PayoffInstance V payoff) (x : V → Fin q) :
    I.IsBasicSDPSumSolution (fun v a ↦ if x v = a then (1 : ℝ) else 0) 1
      (fun c ↦ PMF.pure (x ∘ c.2)) := by
  refine ⟨fun c _ i j a a' ↦ ?_, fun v ↦ by simp, by simp⟩
  rw [Real.inner_apply, Finset.sum_filter, Finset.sum_eq_single (x ∘ c.2)]
  · by_cases h₁ : x (c.2 i) = a <;> by_cases h₂ : x (c.2 j) = a' <;> simp [h₁, h₂]
  · intro y _ hy
    simp [PMF.pure_apply, hy]
  · simp

/-- **Objective of the integral solution.** Let $I$ be an instance of a generalized CSP with payoff
functions, on labels $[q]$ with $q \ge 1$ and a finite set $V$ of variables, and let $x : V \to [q]$
be an assignment. The basic SDP objective of the point masses at the labels that $x$ gives the
positions of each constraint is the value of $x$. -/
theorem sdpObjective_integral (I : PayoffInstance V payoff) (x : V → Fin q) :
    I.sdpObjective (fun c ↦ PMF.pure (x ∘ c.2)) = I.value x := by
  classical
  rw [sdpObjective, value_eq_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single (x ∘ c.2)]
  · simp
  · intro y _ hy
    simp [PMF.pure_apply, hy]
  · simp

/-- **Every basic SDP solution is bounded by the value.** Let $I$ be an instance of a generalized
CSP with payoff functions, on labels $[q]$ with $q \ge 1$ and a finite set $V$ of variables. If
vectors in any real inner product space and local distributions $\mu_c$ solve the basic SDP
relaxation of $I$ (`IsBasicSDPSumSolution`), then their objective is at most
$\operatorname{sdp}(I)$. -/
theorem IsBasicSDPSumSolution.sdpObjective_le_sdpValue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {I : PayoffInstance V payoff} {b : V → Fin q → E} {e : E}
    {μ : Λ × (Fin k → V) → PMF (Fin k → Fin q)} (h : I.IsBasicSDPSumSolution b e μ) :
    I.sdpObjective μ ≤ I.sdpValue := by
  obtain ⟨b', e', h'⟩ := h.exists_euclideanSpace (N := Fintype.card V * q + 1) (by lia) (by lia)
  refine le_csSup ⟨1, ?_⟩ ⟨_, b', e', μ, h', rfl⟩
  rintro _ ⟨-, -, -, μ, -, rfl⟩
  exact I.sdpObjective_le_one μ

/-- **The basic SDP value is attained.** Let $I$ be an instance of a generalized CSP with payoff
functions, on labels $[q]$ with $q \ge 1$ and a finite set $V$ of variables, and let $N \ge |V| q$
with $N > 0$. Then $\operatorname{sdp}(I)$ is the greatest objective of a solution of the basic SDP
relaxation of $I$ with vectors in $\mathbb{R}^N$. In particular, a maximizing solution exists and
the value is the same for every such $N$.

Source: the relaxation is that of [P. Raghavendra, *Optimal Algorithms and Inapproximability Results
for Every CSP?* (STOC 2008) (not read; unverified)][raghavendra2008optimal]; [P. Raghavendra and
D. Steurer, *How to Round Any CSP* (FOCS 2009) (not read; unverified)][raghavendraSteurer2009round].
The proof, by compactness of the solutions with bounded vectors, is given here. -/
theorem isGreatest_sdpValue (I : PayoffInstance V payoff) {N : ℕ}
    (hN : Fintype.card V * q ≤ N) (hN₀ : 0 < N) :
    IsGreatest {r | ∃ (b : V → Fin q → EuclideanSpace ℝ (Fin N)) (e : EuclideanSpace ℝ (Fin N))
      (μ : Λ × (Fin k → V) → PMF (Fin k → Fin q)),
        I.IsBasicSDPSumSolution b e μ ∧ I.sdpObjective μ = r} I.sdpValue := by
  have h₀ := I.isBasicSDPSumSolution_integral fun _ ↦ 0
  obtain ⟨z₀, hz₀, -⟩ := h₀.exists_mem_boundedSolutions hN hN₀
  obtain ⟨z, hz, hmax⟩ := (I.isCompact_boundedSolutions N).exists_isMaxOn ⟨z₀, hz₀⟩
    (f := fun z ↦ I.weightObjective z.2.2) (by unfold weightObjective; fun_prop)
  obtain ⟨μ, hμ, hobj⟩ := exists_solution_of_mem_boundedSolutions hz
  refine ⟨⟨_, _, μ, hμ, le_antisymm hμ.sdpObjective_le_sdpValue ?_⟩, ?_⟩
  · refine csSup_le ⟨_, N, _, _, μ, hμ, rfl⟩ ?_
    rintro _ ⟨M, b, e, ν, hν, rfl⟩
    obtain ⟨z', hz', hobj'⟩ := hν.exists_mem_boundedSolutions hN hN₀
    rw [← hobj', hobj]
    exact hmax hz'
  · rintro _ ⟨b, e, ν, hν, rfl⟩
    exact hν.sdpObjective_le_sdpValue

/-- **The basic SDP relaxation bounds the optimum.** For every instance $I$ of a generalized CSP
with payoff functions, on labels $[q]$ with $q \ge 1$ and a finite set $V$ of variables,
$\operatorname{opt}(I) \le \operatorname{sdp}(I)$: the largest value of an assignment is at most the
value of the basic SDP relaxation.

Source: [P. Raghavendra, *Optimal Algorithms and Inapproximability Results for Every CSP?* (STOC
2008) (not read; unverified)][raghavendra2008optimal]; [P. Raghavendra and D. Steurer, *How to Round
Any CSP* (FOCS 2009) (not read; unverified)][raghavendraSteurer2009round]. The proof, by the
integral solution of an optimal assignment, is given here. -/
theorem optimum_le_sdpValue (I : PayoffInstance V payoff) : I.optimum ≤ I.sdpValue := by
  obtain ⟨x, hx⟩ := I.isGreatest_optimum.1
  rw [← hx, ← I.sdpObjective_integral x]
  exact (I.isBasicSDPSumSolution_integral x).sdpObjective_le_sdpValue

/-- **The basic SDP value is at most one.** For every instance $I$ of a generalized CSP with payoff
functions valued in $[0, 1]$, on labels $[q]$ with $q \ge 1$ and a finite set $V$ of variables,
$\operatorname{sdp}(I) \le 1$. -/
theorem sdpValue_le_one (I : PayoffInstance V payoff) : I.sdpValue ≤ 1 := by
  obtain ⟨-, -, μ, -, h⟩ := (I.isGreatest_sdpValue (Nat.le_succ _) (Nat.succ_pos _)).1
  rw [← h]
  exact I.sdpObjective_le_one μ

end Cslib.Complexity.CSP.PayoffInstance
