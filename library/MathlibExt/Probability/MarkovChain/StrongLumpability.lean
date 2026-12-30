/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Algebra.MatrixExponentialIntertwining
public import MathlibExt.Probability.FiniteMarkovChain
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ConditionalExpectation

/-!
# Strong lumpability of finite Markov chains

Let $\varphi : S \to S'$ be a map of finite sets and put $V(x, a) = 1$ if $\varphi(x) = a$ and
$V(x, a) = 0$ otherwise. For square matrices $A$ on $S$ and $B$ on $S'$, the equation $A V = V B$
says that the entries of row $x$ of $A$ over the fiber $\varphi^{-1}(b)$ sum to $B(\varphi(x), b)$
(`StrongLumpability.mul_eq_mul_iff`). For the transition or rate matrix $A$ of a finite Markov
chain and a surjection $\varphi$, the image of the chain is then a Markov chain with matrix $B$:
`strong_lumpability`. In discrete time these are the chains of `IsFiniteMarkovChain`, whose states
are $0, \dots, M$, so the elements of the two sets are numbered there, in any way.

The continuous-time parts are also separate lemmas: `StrongLumpability.ctmcTransition_fiber` for the
transition matrices, `StrongLumpability.map_ctmcPathMeasure` for the law of the image path and
`StrongLumpability.condExp_comp` for its Markov property.
-/

public section

open MeasureTheory Finset Matrix
open scoped NNReal
open MathlibExt.Probability.BlumenthalZeroOne (naturalFiltration measurable_naturalFiltration)
open MathlibExt.Probability.FiniteMarkovChain

namespace ProbabilityTheory.StrongLumpability

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T] {φ : S → T}

-- `A * V = V * B` says that each row of `A`, summed over the fibers of `φ`, is a row of `B`.
theorem mul_eq_mul_iff {A : Matrix S S ℝ} {B : Matrix T T ℝ} :
    (A * Matrix.of fun x a => if φ x = a then (1 : ℝ) else 0) =
        (Matrix.of fun x a => if φ x = a then (1 : ℝ) else 0) * B ↔
      ∀ x b, ∑ y with φ y = b, A x y = B (φ x) b := by
  refine Matrix.ext_iff.symm.trans (forall₂_congr fun x b => ?_)
  simp [Matrix.mul_apply, sum_filter]

private theorem sum_row {A : Matrix S S ℝ} {B : Matrix T T ℝ} (hφ : Function.Surjective φ)
    (h : ∀ x b, ∑ y with φ y = b, A x y = B (φ x) b) {c : ℝ} (hA : ∀ x, ∑ y, A x y = c) (a : T) :
    ∑ b, B a b = c := by
  obtain ⟨x, rfl⟩ := hφ a
  simp_rw [← h, sum_fiberwise, hA]

-- A real matrix on the image that a rate matrix is lumped onto is a rate matrix.
theorem isRateMatrix {Q : Matrix S S ℝ} {Q' : Matrix T T ℝ} (hφ : Function.Surjective φ)
    (hQ : IsRateMatrix Q) (h : ∀ x b, ∑ y with φ y = b, Q x y = Q' (φ x) b) :
    IsRateMatrix Q' := by
  refine ⟨fun a b hab => ?_, sum_row hφ h hQ.sum_row⟩
  obtain ⟨x, rfl⟩ := hφ a
  rw [← h]
  exact sum_nonneg fun y hy => hQ.nonneg_of_ne (by rintro rfl; exact hab (mem_filter.mp hy).2)

-- The transition matrices are lumped as the generators are.
theorem ctmcTransition_fiber [DecidableEq S] {Q : Matrix S S ℝ} {Q' : Matrix T T ℝ}
    (h : ∀ x b, ∑ y with φ y = b, Q x y = Q' (φ x) b) (t : ℝ) :
    ∀ x b, ∑ y with φ y = b, ctmcTransition Q t x y = ctmcTransition Q' t (φ x) b := by
  rw [← mul_eq_mul_iff] at h ⊢
  exact exp_mul_eq_mul_exp_of_mul_eq (by rw [Matrix.smul_mul, h, Matrix.mul_smul])

-- A conditional expectation that is a function of `Y` stays the same for any smaller σ-algebra
-- for which `Y` is measurable.
omit [Fintype S] [Fintype T] [DecidableEq T] in
private theorem condExp_of_le {Ω : Type*} {m₁ m₂ m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] [MeasurableSpace T] [DiscreteMeasurableSpace T] (h₁₂ : m₁ ≤ m₂)
    (h₂ : m₂ ≤ m₀) {F : Ω → ℝ} {Y : Ω → T} (hY : Measurable[m₁] Y) {f : T → ℝ}
    (h : μ[F | m₂] =ᵐ[μ] fun ω => f (Y ω)) : μ[F | m₁] =ᵐ[μ] fun ω => f (Y ω) := by
  have hf : StronglyMeasurable[m₁] fun ω => f (Y ω) :=
    ((Measurable.of_discrete (f := f)).comp hY).stronglyMeasurable
  exact (condExp_condExp_of_le h₁₂ h₂).symm.trans ((condExp_congr_ae h).trans
    (.of_eq (condExp_of_stronglyMeasurable (h₁₂.trans h₂) hf (integrable_condExp.congr h))))

section DiscreteTime

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ 𝒢 : Filtration ℕ m} {M N : ℕ}

private theorem isFiniteMarkovChain_comp {ψ : Fin (M + 1) → Fin (N + 1)} {R : StochasticMatrix M}
    {R' : StochasticMatrix N} (h : ∀ x b, ∑ y with ψ y = b, R.prob x y = R'.prob (ψ x) b)
    {X : ℕ → Ω → Fin (M + 1)} (hX : IsFiniteMarkovChain X R ℱ μ) :
    IsFiniteMarkovChain (fun n ω => ψ (X n ω)) R' ℱ μ := by
  refine ⟨fun n => (measurable_of_countable ψ).comp (hX.adapted n), fun n b => ?_⟩
  have hK (x : Fin (M + 1)) : (finiteChainKernel R x (ψ ⁻¹' {b})).toReal = R'.prob (ψ x) b := by
    have hB : ψ ⁻¹' {b} = ↑(univ.filter fun y => ψ y = b) := by ext; simp
    rw [hB, finiteChainKernel_apply, ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top, ← h]
    exact sum_congr rfl fun y _ => ENNReal.toReal_ofReal (R.nonneg x y)
  have hI : ((ψ ⁻¹' {b}).indicator fun _ => (1 : ℝ)) ∘ X (n + 1) =
      fun ω => if ψ (X (n + 1) ω) = b then (1 : ℝ) else 0 := by
    ext ω; by_cases hb : ψ (X (n + 1) ω) = b <;> simp [hb]
  simpa only [hI, hK] using hX.condExp_indicator (n := n) (B := ψ ⁻¹' {b})

private theorem isFiniteMarkovChain_of_le {Y : ℕ → Ω → Fin (N + 1)} {R : StochasticMatrix N}
    (hY : IsFiniteMarkovChain Y R ℱ μ) (hle : 𝒢 ≤ ℱ) (had : ∀ n, Measurable[𝒢 n] (Y n)) :
    IsFiniteMarkovChain Y R 𝒢 μ :=
  ⟨had, fun n b => condExp_of_le (f := fun a => R.prob a b) (hle n) (ℱ.le n) (had n)
    (hY.markov_prop n b)⟩

end DiscreteTime

section ContinuousTime

omit [Fintype T] in
private theorem sum_prod_fiber {n : ℕ} {A : Fin n → Matrix S S ℝ} {B : Fin n → Matrix T T ℝ}
    (h : ∀ k x b, ∑ y with φ y = b, A k x y = B k (φ x) b) (i : S) (b : Fin n → T) :
    ∑ j : Fin n → S, ∏ k, (if φ (j k) = b k then
        A k ((Fin.cons i j : Fin (n + 1) → S) k.castSucc) (j k) else 0) =
      ∏ k, B k ((Fin.cons (φ i) b : Fin (n + 1) → T) k.castSucc) (b k) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    have hx (x : S) : ∑ j : Fin n → S, ∏ k : Fin n, (if φ (j k) = b k.succ then
        A k.succ ((Fin.cons x j : Fin (n + 1) → S) k.castSucc) (j k) else 0) =
          ∏ k : Fin n, B k.succ ((Fin.cons (φ x) (Fin.tail b) : Fin (n + 1) → T) k.castSucc)
            (b k.succ) :=
      ih (A := fun k => A k.succ) (B := fun k => B k.succ) (fun k => h k.succ) x (Fin.tail b)
    rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.castSucc_zero, ← Fin.succ_castSucc, ← mul_sum, hx, ← h, sum_filter, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    split_ifs with hb
    · rw [hb, Fin.cons_self_tail]
    · simp

variable [DecidableEq S] {Q : Matrix S S ℝ} {Q' : Matrix T T ℝ}

private theorem mulVec_comp (h : ∀ x b, ∑ y with φ y = b, Q x y = Q' (φ x) b) (t : ℝ)
    (g : T → ℝ) (x : S) :
    (ctmcTransition Q t *ᵥ fun y => g (φ y)) x = (ctmcTransition Q' t *ᵥ g) (φ x) := by
  simp only [Matrix.mulVec, dotProduct, ← ctmcTransition_fiber h, sum_mul]
  rw [← sum_fiberwise univ φ]
  exact sum_congr rfl fun b _ => sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

variable [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace T]
  [DiscreteMeasurableSpace T]

private theorem real_fdd (hQ : IsRateMatrix Q) (hQ' : IsRateMatrix Q')
    (h : ∀ x b, ∑ y with φ y = b, Q x y = Q' (φ x) b) (i : S) {n : ℕ} (s : Fin n → ℝ≥0)
    (b : Fin n → T) :
    (ctmcInputMeasure hQ).real {ω | ∀ k, φ (ctmcPath Q i ω (∑ l ∈ Iic k, s l)) = b k} =
      (ctmcInputMeasure hQ').real {ω | ∀ k, ctmcPath Q' (φ i) ω (∑ l ∈ Iic k, s l) = b k} := by
  have hY : Measurable fun ω (k : Fin n) => ctmcPath Q i ω (∑ l ∈ Iic k, s l) :=
    Measurable.of_eval fun k => measurable_ctmcPath i _
  have hs := sum_measureReal_preimage_singleton (μ := ctmcInputMeasure hQ)
    (univ.filter fun j : Fin n → S => ∀ k, φ (j k) = b k)
    fun j _ => hY (measurableSet_singleton j)
  rw [hQ'.ctmcInputMeasure_real_ctmcPath_fdd,
    ← sum_prod_fiber (A := fun k => ctmcTransition Q (s k)) fun k => ctmcTransition_fiber h (s k)]
  simp_rw [prod_ite_zero, ← hQ.ctmcInputMeasure_real_ctmcPath_fdd]
  rw [← sum_filter]
  refine Eq.trans ?_ (hs.symm.trans ?_)
  · congr 1; ext ω; simp
  · refine sum_congr (by ext; simp) fun j _ => ?_
    congr 1; ext ω; simp [funext_iff]

private theorem map_ctmcPath (hQ : IsRateMatrix Q) (hQ' : IsRateMatrix Q')
    (h : ∀ x b, ∑ y with φ y = b, Q x y = Q' (φ x) b) (i : S) :
    (ctmcInputMeasure hQ).map (fun ω t => φ (ctmcPath Q i ω t)) =
      (ctmcInputMeasure hQ').map (fun ω => ctmcPath Q' (φ i) ω) := by
  have hm : Measurable fun ω (t : ℝ≥0) => φ (ctmcPath Q i ω t) :=
    Measurable.of_eval fun t => (Measurable.of_discrete (f := φ)).comp (measurable_ctmcPath i t)
  have hm' : Measurable fun ω => (ctmcPath Q' (φ i) ω : ℝ≥0 → T) :=
    Measurable.of_eval fun t => measurable_ctmcPath (φ i) t
  refine IsProjectiveLimit.unique (P := fun I =>
    ((ctmcInputMeasure hQ').map fun ω => ctmcPath Q' (φ i) ω).map I.restrict) (fun I => ?_)
    fun I => rfl
  refine Measure.ext_of_singleton fun c => ?_
  have hI := I.measurable_restrict (X := fun _ => T) (measurableSet_singleton c)
  rw [Measure.map_apply I.measurable_restrict (measurableSet_singleton c),
    Measure.map_apply I.measurable_restrict (measurableSet_singleton c), Measure.map_apply hm hI,
    Measure.map_apply hm' hI]
  obtain ⟨n, hn⟩ : ∃ n, I.card = n := ⟨_, rfl⟩
  cases n with
  | zero =>
    obtain rfl := card_eq_zero.mp hn
    simp [Set.preimage, Subsingleton.elim _ c]
  | succ n =>
    let e := I.orderIsoOfFin hn
    let s : Fin (n + 1) → ℝ≥0 :=
      Fin.cons ((e 0 : ℝ≥0) + 0) fun j => (e j.succ : ℝ≥0) - e j.castSucc
    have hs (k : Fin (n + 1)) : ∑ l ∈ Iic k, s l = e k :=
      (shifted_prefix_eq (fun k => (e k : ℝ≥0)) (fun _ _ hab => e.monotone hab) 0 k).trans
        (add_zero _)
    have hr := real_fdd hQ hQ' h i s fun k => c (e k)
    simp only [hs] at hr
    have hset (x : ℝ≥0 → T) : I.restrict x = c ↔ ∀ k, x (e k) = c (e k) := by
      rw [funext_iff, e.surjective.forall]; rfl
    simpa only [Set.preimage, Set.mem_singleton_iff, hset, Set.mem_ofPred_eq] using
      (measureReal_eq_measureReal_iff).mp hr

-- The image of the canonical chain of `Q` has the law of the canonical chain of `Q'`, started from
-- the image of the initial law.
theorem map_ctmcPathMeasure (hQ : IsRateMatrix Q) (hQ' : IsRateMatrix Q')
    (h : ∀ x b, ∑ y with φ y = b, Q x y = Q' (φ x) b) (μ : PMF S) :
    (ctmcPathMeasure hQ fun i => (μ i).toReal).map (fun x t => φ (x t)) =
      ctmcPathMeasure hQ' fun a => (μ.map φ a).toReal := by
  have hΦ : Measurable fun (x : ℝ≥0 → S) t => φ (x t) :=
    Measurable.of_eval fun t => (Measurable.of_discrete (f := φ)).comp (measurable_pi_apply t)
  have hp (i : S) : Measurable fun ω => (ctmcPath Q i ω : ℝ≥0 → S) :=
    Measurable.of_eval fun t => measurable_ctmcPath i t
  ext B hB
  rw [ctmcPathMeasure, ctmcPathMeasure, Measure.map_sum hΦ.aemeasurable,
    Measure.sum_apply _ hB, Measure.sum_apply _ hB, tsum_fintype, tsum_fintype]
  have hl (i : S) : ((ENNReal.ofReal (μ i).toReal •
      (ctmcInputMeasure hQ).map fun ω => ctmcPath Q i ω).map fun x t => φ (x t)) B =
        μ i * (ctmcInputMeasure hQ').map (fun ω => ctmcPath Q' (φ i) ω) B := by
    rw [Measure.map_smul _ hΦ.aemeasurable, smul_apply, smul_eq_mul,
      ENNReal.ofReal_toReal (μ.apply_ne_top i), Measure.map_map hΦ (hp i),
      ← map_ctmcPath hQ hQ' h i]
    rfl
  simp_rw [hl, smul_apply, smul_eq_mul, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    PMF.map_apply, tsum_fintype, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

-- The Markov property of the image for its own natural filtration.
theorem condExp_comp [Nonempty S] (hQ : IsRateMatrix Q)
    (h : ∀ x b, ∑ y with φ y = b, Q x y = Q' (φ x) b) (μ : PMF S) (g : T → ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) :
    let ρ := ctmcPathMeasure hQ fun i => (μ i).toReal
    let 𝒢 := naturalFiltration (fun u (x : ℝ≥0 → S) => φ (x u))
      fun u => Measurable.of_discrete.comp (measurable_pi_apply u)
    ρ[fun x => g (φ (x t)) | 𝒢 s] =ᵐ[ρ]
      fun x => (ctmcTransition Q' (t - s : ℝ≥0) *ᵥ g) (φ (x s)) := by
  intro ρ 𝒢
  have hφ (u : ℝ≥0) : Measurable fun x : ℝ≥0 → S => φ (x u) :=
    Measurable.of_discrete.comp (measurable_pi_apply u)
  have hμ : ∑ i, (μ i).toReal = 1 := by
    rw [← ENNReal.toReal_sum fun i _ => μ.apply_ne_top i,
      (tsum_fintype _).symm.trans μ.tsum_coe, ENNReal.toReal_one]
  have : IsProbabilityMeasure ρ := pathMeasure_probability hQ (fun i => (μ i).toReal_nonneg) hμ
  have h1 := hQ.condExp_ctmcPathMeasure μ (fun y => g (φ y)) hst
  simp only [mulVec_comp h] at h1
  exact condExp_of_le (iSup₂_le fun u hu => ((Measurable.of_discrete (f := φ)).comp
    (measurable_naturalFiltration (B := fun u (x : ℝ≥0 → S) => x u) measurable_pi_apply
      hu)).comap_le) (Filtration.le _ s) (measurable_naturalFiltration hφ le_rfl) h1

end ContinuousTime

end ProbabilityTheory.StrongLumpability

namespace ProbabilityTheory

open StrongLumpability

/-- **Strong lumpability onto the image of a finite Markov chain.** Let $S$ and $S'$ be finite
nonempty sets, all of whose subsets are measurable, let $\varphi : S \to S'$ be a map and put
$V(x, a) = \mathbf 1_{\{\varphi(x) = a\}}$.

1. Let $\varphi$ be surjective, let $P$ be a stochastic matrix on $S$ and let $P'$ be a real matrix
    on $S'$ with $P V = V P'$. Then $P'$ is stochastic. If $X$ is a Markov chain with matrix $P$
    with respect to a filtration $(\mathcal F_n)$ on a probability space, with any initial law, then
    $\varphi(X_n)$ is a Markov chain with matrix $P'$, both with respect to $(\mathcal F_n)$ and
    with respect to its own natural filtration. Here the elements of $S$ and of $S'$ are numbered
    $0, \dots, M$ and $0, \dots, N$ in any way, and a sequence in $S$ or $S'$ is a Markov chain with
    a given matrix if its numbers form a finite-state Markov chain whose transition matrix is the
    given one, with its rows and columns numbered in the same way.
2. Let $\varphi$ be surjective, let $Q$ be a rate matrix on $S$ and let $Q'$ be a real matrix on
    $S'$ with $Q V = V Q'$. Then $Q'$ is a rate matrix and $e^{tQ} V = V e^{tQ'}$ for every
    $t \ge 0$. Let $X$ be the canonical chain of $Q$ with initial law $\mu$. Then the path
    $(\varphi(X_t))_{t \ge 0}$ has the law of the canonical chain of $Q'$ whose initial law is the
    image of $\mu$ under $\varphi$. For every $g : S' \to \mathbb R$ and $0 \le s \le t$, almost
    surely

    $$\mathbb E[g(\varphi(X_t)) \mid \sigma(X_u : u \le s)] = (e^{(t-s)Q} V g)(X_s)
      = (e^{(t-s)Q'} g)(\varphi(X_s)),$$

    and the last expression is also the conditional expectation of $g(\varphi(X_t))$ given
    $\sigma(\varphi(X_u) : u \le s)$.
3. Surjectivity cannot be dropped: if $\varphi$ is not surjective and $A V = V B$ for real matrices
    $A$ on $S$ and $B$ on $S'$, then $A V = V B'$ for some real matrix $B'$ on $S'$ that is neither
    stochastic nor a rate matrix. For such a map, parts 1 and 2 apply with $\varphi(S)$ in place of
    $S'$.

Source: derived here. -/
theorem strong_lumpability {S S' : Type*} [Fintype S] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [Fintype S'] [DecidableEq S']
    [MeasurableSpace S'] [DiscreteMeasurableSpace S'] (φ : S → S') :
    let V : Matrix S S' ℝ := Matrix.of fun x a => if φ x = a then 1 else 0
    (Function.Surjective φ →
      (∀ (P : Matrix S S ℝ) (P' : Matrix S' S' ℝ), P ∈ rowStochastic ℝ S → P * V = V * P' →
        P' ∈ rowStochastic ℝ S' ∧
        ∀ {M N : ℕ} (e : S ≃ Fin (M + 1)) (e' : S' ≃ Fin (N + 1)) (R : StochasticMatrix M)
          (R' : StochasticMatrix N), (∀ x y, R.prob (e x) (e y) = P x y) →
          (∀ a b, R'.prob (e' a) (e' b) = P' a b) →
          ∀ {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
            {ℱ : Filtration ℕ m} {X : ℕ → Ω → S},
            IsFiniteMarkovChain (fun n ω => e (X n ω)) R ℱ μ →
            IsFiniteMarkovChain (fun n ω => e' (φ (X n ω))) R' ℱ μ ∧
            ∃ hm : ∀ n, StronglyMeasurable fun ω => e' (φ (X n ω)),
              IsFiniteMarkovChain (fun n ω => e' (φ (X n ω))) R'
                (Filtration.natural (fun n ω => e' (φ (X n ω))) hm) μ) ∧
      ∀ (Q : Matrix S S ℝ) (Q' : Matrix S' S' ℝ) (hQ : IsRateMatrix Q), Q * V = V * Q' →
        ∃ hQ' : IsRateMatrix Q',
          (∀ t : ℝ≥0, ctmcTransition Q t * V = V * ctmcTransition Q' t) ∧
          ∀ μ : PMF S,
            let ρ := ctmcPathMeasure hQ fun i => (μ i).toReal
            ρ.map (fun x u => φ (x u)) = ctmcPathMeasure hQ' (fun a => (μ.map φ a).toReal) ∧
            ∀ (g : S' → ℝ) {s t : ℝ≥0}, s ≤ t →
              (ρ[fun x => g (φ (x t)) | naturalFiltration (fun u x => x u) measurable_pi_apply s]
                =ᵐ[ρ] fun x => (ctmcTransition Q (t - s : ℝ≥0) *ᵥ (V *ᵥ g)) (x s)) ∧
              (∀ i, (ctmcTransition Q (t - s : ℝ≥0) *ᵥ (V *ᵥ g)) i =
                (ctmcTransition Q' (t - s : ℝ≥0) *ᵥ g) (φ i)) ∧
              ∃ hm : ∀ u, Measurable fun x : ℝ≥0 → S => φ (x u),
                ρ[fun x => g (φ (x t)) | naturalFiltration (fun u x => φ (x u)) hm s]
                  =ᵐ[ρ] fun x => (ctmcTransition Q' (t - s : ℝ≥0) *ᵥ g) (φ (x s))) ∧
    (¬ Function.Surjective φ → ∀ (A : Matrix S S ℝ) (B : Matrix S' S' ℝ), A * V = V * B →
      ∃ B' : Matrix S' S' ℝ, A * V = V * B' ∧ B' ∉ rowStochastic ℝ S' ∧ ¬ IsRateMatrix B') := by
  intro V
  have hV (g : S' → ℝ) : V *ᵥ g = fun x => g (φ x) := by
    ext x; simp [V, Matrix.mulVec, dotProduct]
  refine ⟨fun hφ => ⟨fun P P' hP hPV => ?_, fun Q Q' hQ hQV => ?_⟩, fun hφ A B hAB => ?_⟩
  · have h := mul_eq_mul_iff.mp hPV
    have h₀ (a b) : 0 ≤ P' a b := by
      obtain ⟨x, rfl⟩ := hφ a
      rw [← h]
      exact sum_nonneg fun y _ => hP.1 x y
    refine ⟨mem_rowStochastic_iff_sum.mpr ⟨h₀, sum_row hφ h (sum_row_of_mem_rowStochastic hP)⟩,
      fun {M N} e e' R R' hR hR' Ω m μ _ ℱ X hX => ?_⟩
    have hψ (i : Fin (M + 1)) (j : Fin (N + 1)) :
        ∑ k with e' (φ (e.symm k)) = j, R.prob i k = R'.prob (e' (φ (e.symm i))) j := by
      obtain ⟨x, rfl⟩ := e.surjective i
      obtain ⟨b, rfl⟩ := e'.surjective j
      simp [sum_filter, ← e.sum_comp, hR, hR', ← h]
    have hY : IsFiniteMarkovChain (fun n ω => e' (φ (X n ω))) R' ℱ μ := by
      simpa using isFiniteMarkovChain_comp hψ hX
    have hm (n : ℕ) : StronglyMeasurable fun ω => e' (φ (X n ω)) :=
      ((hY.adapted n).mono (ℱ.le n) le_rfl).stronglyMeasurable
    exact ⟨hY, hm, isFiniteMarkovChain_of_le hY
      (fun n => iSup₂_le fun k hk => ((hY.adapted k).mono (ℱ.mono hk) le_rfl).comap_le)
      fun n => (Filtration.stronglyAdapted_natural hm n).measurable⟩
  · have h := mul_eq_mul_iff.mp hQV
    refine ⟨isRateMatrix hφ hQ h, fun t => mul_eq_mul_iff.mpr (ctmcTransition_fiber h t),
      fun μ => ⟨map_ctmcPathMeasure hQ _ h μ, fun g s t hst => ⟨?_, fun i => ?_, ?_⟩⟩⟩
    · rw [hV]
      exact hQ.condExp_ctmcPathMeasure μ (fun y => g (φ y)) hst
    · rw [hV, mulVec_comp h]
    · exact ⟨_, condExp_comp hQ h μ g hst⟩
  · obtain ⟨a, ha⟩ := not_forall.mp hφ
    refine ⟨B.updateRow a (Pi.single a 2), mul_eq_mul_iff.mpr fun x b => ?_, fun hs => ?_,
      fun hs => ?_⟩
    · rw [mul_eq_mul_iff.mp hAB, updateRow_ne fun hx => ha ⟨x, hx⟩]
    · simpa using sum_row_of_mem_rowStochastic hs a
    · simpa using hs.sum_row a

end ProbabilityTheory
