/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ReferenceOutputKL
public import MathlibExt.InformationTheory.FiniteEntropy
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Two parts that must agree, written independently

A teacher writes answers in two parts that must agree, for instance two words or the two halves of
a program. A fast student writes the two parts independently of each other: its law on pairs is a
product $q_1 \otimes q_2$. Trained to imitate the teacher, does it produce answers whose parts
agree? The answer depends on the direction of the divergence. Take a teacher $P$ that chooses
uniformly among $n \ge 2$ agreeing pairs. The product law that minimizes the forward divergence
$\mathrm{KL}(P \parallel q_1 \otimes q_2)$, as maximum likelihood on the answers of the teacher
does, keeps both parts diverse but loses their agreement. Those that minimize the reverse
divergence $\mathrm{KL}(q_1 \otimes q_2 \parallel P)$ keep the agreement but lose the diversity.

Throughout, $\mathrm{KL}$ is the Kullback–Leibler divergence with values in $[0, \infty]$ and the
natural logarithm.

In the statements $\alpha$ is a finite set with $n$ elements in which every singleton is
measurable, $U$ is the uniform law on $\alpha$, $D$ the uniform law on the $n$ pairs $(a, a)$, and,
for $n \ge 2$, $O$ is the uniform law on the $n(n - 1)$ pairs $(a, b)$ with $a \ne b$.

* `forward_diagonal`: for probability measures $q_1, q_2$ on $\alpha$,
  $\mathrm{KL}(D \parallel q_1 \otimes q_2) = \log n + \mathrm{KL}(U \parallel q_1) +
  \mathrm{KL}(U \parallel q_2)$, and $U \otimes U$ gives the agreeing pairs the probability $1/n$.
* `reverse_diagonal`: for probability measures $q_1, q_2$ on $\alpha$,
  $\mathrm{KL}(q_1 \otimes q_2 \parallel D)$ is finite exactly when $q_1 = q_2 = \delta_a$ for some
  $a$; then it equals $\log n$, and the two parts always agree.
* `reverse_noisy`: let $n \ge 2$, $0 \le \varepsilon < 1$ and
  $N_\varepsilon = (1 - \varepsilon) D + \varepsilon O$, a teacher whose parts disagree with
  probability $\varepsilon$. Every probability measure $q$ on $\alpha \times \alpha$ whose parts
  disagree with probability $m$ has
  $\mathrm{KL}(q \parallel N_\varepsilon) \ge m \log(1/\varepsilon) - \log 2$, while
  $\mathrm{KL}(\delta_{(a, a)} \parallel N_\varepsilon) = \log(n / (1 - \varepsilon))$. So every
  $q$ at most as far as a point mass on an agreeing pair, in particular every product law that
  minimizes the reverse divergence, has
  $m \le (\log(2n) - \log(1 - \varepsilon)) / \log(1/\varepsilon)$, which tends to $0$ with
  $\varepsilon$ for fixed $n$. For $\varepsilon = 0$ read $\log(1/\varepsilon)$ and this bound as
  $0$.
* `forward_noisy`: for $n \ge 2$ and $0 \le \varepsilon \le 1$ the marginals of $N_\varepsilon$
  are uniform, so $U \otimes U$ is the only product law that minimizes the forward divergence, at
  finite divergence, and its parts disagree with probability $1 - 1/n$ for every $\varepsilon$.

The divergences are exact, all product laws are allowed and there are no training dynamics. In the
forward direction the closest product law to any law on pairs is the product of its two marginals;
the forward statements compute it, and the probability that its parts agree, for $D$ and
$N_\varepsilon$.

## Implementation notes

The divergence of a law $P$ from a product law is the mutual information plus the two marginal
divergences: the chain rule for composition products, applied to the disintegration of $P$ along
its first coordinate, combined with the identity for the second factor. The lower bound passes to
the law of the event that the parts disagree, by the data-processing inequality, and bounds the
binary entropy by $\log 2$.

## References

* J. Gu, J. Bradbury, C. Xiong, V. O. K. Li and R. Socher, *Non-Autoregressive Neural Machine
  Translation*, ICLR 2018 (not read; unverified).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of 16
  August 2024, §4.1, Theorem 4.3, p. 69 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.InformationTheory.ProductLawDivergence

open MeasureTheory ProbabilityTheory _root_.InformationTheory Finset Real
open scoped ENNReal

-- A space that carries a probability measure is nonempty.
private lemma nonempty_of_isProb {β : Type*} [MeasurableSpace β] (q : Measure β)
    [IsProbabilityMeasure q] : Nonempty β := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := measure_univ (μ := q)
  rw [Set.univ_eq_empty_iff.2 h, measure_empty] at this
  exact zero_ne_one this

-- The divergence from a product law is the divergence from the product of the marginals plus the
-- divergences of the two marginals.
private lemma klDiv_prod_eq_add {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B] (P : Measure (A × B)) [IsProbabilityMeasure P]
    (q₁ : Measure A) (q₂ : Measure B) [IsProbabilityMeasure q₁] [IsProbabilityMeasure q₂] :
    klDiv P (q₁.prod q₂) = klDiv P (P.fst.prod P.snd) + klDiv P.fst q₁ + klDiv P.snd q₂ := by
  -- The two factors are nonempty, since `P` is a probability measure.
  obtain ⟨⟨a₀, b₀⟩⟩ := nonempty_of_isProb P
  have : Nonempty A := ⟨a₀⟩
  have : Nonempty B := ⟨b₀⟩
  -- The chain rule on the first factor.
  have hchain : klDiv P (q₁.prod q₂) = klDiv P.fst q₁ + klDiv P (P.fst.prod q₂) := by
    have hdis : P.fst ⊗ₘ P.condKernel = P := P.disintegrate P.condKernel
    have h := klDiv_compProd_eq_add P.fst q₁ P.condKernel (Kernel.const A q₂)
    rw [Measure.compProd_const, Measure.compProd_const, hdis] at h
    exact h
  -- The reference-output identity on the second factor.
  have hsecond : klDiv P (P.fst.prod q₂) = klDiv P (P.fst.prod P.snd) + klDiv P.snd q₂ :=
    ReferenceOutputKL.klDiv_prod_reference_eq_add (⟨P, inferInstance⟩ : ProbabilityMeasure (A × B))
      q₂
  rw [hchain, hsecond]
  ring

/-! ### Finite spaces -/

section Finite

variable {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]

-- On a finite space, `μ ≪ ν` as soon as `μ` vanishes on every point where `ν` vanishes.
private lemma ac_of_singleton [Finite β] {μ ν : Measure β} (h : ∀ x, ν {x} = 0 → μ {x} = 0) :
    μ ≪ ν := by
  classical
  have := Fintype.ofFinite β
  refine Measure.AbsolutelyContinuous.mk fun t _ ht => ?_
  have ht' : t = ((univ.filter (· ∈ t) : Finset β) : Set β) := by
    ext x
    simp
  rw [ht', ← sum_measure_singleton]
  rw [ht', ← sum_measure_singleton] at ht
  exact sum_eq_zero fun x hx => h x ((sum_eq_zero_iff.1 ht) x hx)

-- The divergence between two probability measures on a finite space, as a finite sum, when the
-- first vanishes wherever the second does.
private lemma klDiv_eq_ofReal_sum [Fintype β] {μ ν : Measure β} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ x, ν {x} = 0 → μ {x} = 0) :
    klDiv μ ν = ENNReal.ofReal (∑ x, μ.real {x} * log (μ.real {x} / ν.real {x})) := by
  have hac := ac_of_singleton h
  rw [← toReal_klDiv_eq_sum hac (by simp),
    ENNReal.ofReal_toReal (klDiv_ne_top hac Integrable.of_finite)]

omit [MeasurableSingletonClass β] in
-- Two finite measures on a finite space with the same real mass at every point are equal.
private lemma ext_real [Finite β] {μ ν : Measure β}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x, μ.real {x} = ν.real {x}) : μ = ν :=
  Measure.ext_iff_singleton.2 fun x =>
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 (h x)

-- The uniform law on a finite set at one point.
private lemma uniformOn_real_singleton (s : Finset β) (x : β) [Decidable (x ∈ s)] :
    (uniformOn (s : Set β)).real {x} = if x ∈ s then 1 / (s.card : ℝ) else 0 := by
  classical
  rw [measureReal_def, ← Finset.coe_singleton, uniformOn_apply_finset]
  split_ifs with hx
  · rw [Finset.inter_singleton_of_mem hx, card_singleton, ENNReal.toReal_div]
    simp
  · rw [Finset.inter_singleton_of_notMem hx]
    simp

-- The divergence of a point mass from a probability measure that charges the point.
private lemma klDiv_dirac [Finite β] {ν : Measure β} [IsProbabilityMeasure ν] (x : β)
    (hx : ν {x} ≠ 0) :
    klDiv (Measure.dirac x) ν = ENNReal.ofReal (-log (ν.real {x})) := by
  classical
  have := Fintype.ofFinite β
  rw [klDiv_eq_ofReal_sum fun y hy => ?_]
  · congr 1
    rw [sum_eq_single x (fun y _ hyx => by simp [measureReal_def, hyx]) (by simp)]
    simp [measureReal_def, log_inv]
  · have hyx : y ≠ x := fun e => hx (e ▸ hy)
    simp [hyx]

-- A probability measure on a finite space that vanishes off a point is the point mass.
private lemma eq_dirac_of [Finite β] {q : Measure β} [IsProbabilityMeasure q] {c : β}
    (h : ∀ x, x ≠ c → q {x} = 0) : q = Measure.dirac c := by
  classical
  have := Fintype.ofFinite β
  have hc : q {c} = 1 := by
    have := sum_measure_singleton (μ := q) (s := univ)
    rw [coe_univ, measure_univ, sum_eq_single c (fun y _ hy => h y hy) (by simp)] at this
    exact this
  refine Measure.ext_iff_singleton.2 fun x => ?_
  by_cases hx : x = c
  · subst hx
    simp [hc]
  · simp [h x hx, hx]

end Finite

/-! ### Two parts that must agree -/

section Agree

variable {α : Type*} [Fintype α]

-- The diagonal pairs, as a finite set.
private lemma diag_eq :
    {p : α × α | p.1 = p.2} = ((univ : Finset α).diag : Set (α × α)) := by
  ext p
  simp [Finset.mem_diag]

-- The off-diagonal pairs, as a finite set.
private lemma offDiag_eq :
    {p : α × α | p.1 ≠ p.2} = ((univ : Finset α).offDiag : Set (α × α)) := by
  ext p
  simp

variable [MeasurableSpace α] [MeasurableSingletonClass α]

-- The uniform law on the diagonal pairs at one pair.
private lemma diag_real [DecidableEq α] (a b : α) :
    (uniformOn {p : α × α | p.1 = p.2}).real {(a, b)} =
      if a = b then 1 / (Fintype.card α : ℝ) else 0 := by
  classical
  rw [diag_eq, uniformOn_real_singleton, Finset.diag_card, card_univ]
  simp only [Finset.mem_diag, mem_univ, true_and, one_div]

-- The uniform law on the off-diagonal pairs at one pair.
private lemma offDiag_real [DecidableEq α] (a b : α) :
    (uniformOn {p : α × α | p.1 ≠ p.2}).real {(a, b)} =
      if a = b then 0 else 1 / ((Fintype.card α : ℝ) * (Fintype.card α - 1)) := by
  classical
  rw [offDiag_eq, uniformOn_real_singleton, Finset.offDiag_card, card_univ]
  by_cases hab : a = b
  · simp [Finset.mem_offDiag, hab]
  · have h1 : 1 ≤ Fintype.card α := Fintype.card_pos_iff.2 ⟨a⟩
    simp only [Finset.mem_offDiag, mem_univ, ne_eq, hab, not_false_eq_true, and_self, ite_true,
      ite_false]
    rw [Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
    ring

-- The uniform law on all points at one point.
private lemma univ_real (a : α) :
    (uniformOn (Set.univ : Set α)).real {a} = 1 / (Fintype.card α : ℝ) := by
  classical
  rw [← Finset.coe_univ, uniformOn_real_singleton, card_univ]
  simp

omit [Fintype α] [MeasurableSingletonClass α] in
-- A product measure at one pair.
private lemma prod_real (μ ν : Measure α) [IsFiniteMeasure ν] (a b : α) :
    (μ.prod ν).real {(a, b)} = μ.real {a} * ν.real {b} := by
  rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
  rfl

-- The first marginal at one point.
private lemma fst_real (P : Measure (α × α)) [IsFiniteMeasure P] (a : α) :
    P.fst.real {a} = ∑ b, P.real {(a, b)} := by
  classical
  rw [measureReal_def, Measure.fst_apply (measurableSet_singleton a), ← measureReal_def]
  have h : Prod.fst ⁻¹' {a} = (((({a} : Finset α) ×ˢ univ) : Finset (α × α)) : Set (α × α)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, coe_product, coe_singleton, coe_univ,
      Set.mem_prod, Set.mem_univ, and_true]
  rw [h, ← sum_measureReal_singleton, sum_product, sum_singleton]

-- The second marginal at one point.
private lemma snd_real (P : Measure (α × α)) [IsFiniteMeasure P] (b : α) :
    P.snd.real {b} = ∑ a, P.real {(a, b)} := by
  classical
  rw [measureReal_def, Measure.snd_apply (measurableSet_singleton b), ← measureReal_def]
  have h : Prod.snd ⁻¹' {b} = (((univ ×ˢ ({b} : Finset α)) : Finset (α × α)) : Set (α × α)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, coe_product, coe_singleton, coe_univ,
      Set.mem_prod, Set.mem_univ, true_and]
  rw [h, ← sum_measureReal_singleton, sum_product]
  simp

omit [Fintype α] in
-- The uniform law on the diagonal pairs is a probability measure when there are points.
private lemma diag_isProb [Finite α] [Nonempty α] :
    IsProbabilityMeasure (uniformOn {p : α × α | p.1 = p.2}) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _)
    ⟨(Classical.arbitrary α, Classical.arbitrary α), rfl⟩

omit [Fintype α] in
-- Both marginals of the uniform law on the diagonal pairs are uniform.
private lemma diag_marginals [Finite α] [Nonempty α] :
    (uniformOn {p : α × α | p.1 = p.2}).fst = uniformOn Set.univ ∧
      (uniformOn {p : α × α | p.1 = p.2}).snd = uniformOn Set.univ := by
  classical
  have := Fintype.ofFinite α
  have := diag_isProb (α := α)
  refine ⟨ext_real fun a => ?_, ext_real fun b => ?_⟩
  · rw [fst_real, univ_real]
    simp [diag_real]
  · rw [snd_real, univ_real]
    simp [diag_real]

-- The uniform law on the diagonal pairs is at divergence `log n` from the product of two
-- uniform laws.
private lemma klDiv_diag_prod [Nonempty α] :
    klDiv (uniformOn {p : α × α | p.1 = p.2})
        ((uniformOn (Set.univ : Set α)).prod (uniformOn Set.univ)) =
      ENNReal.ofReal (log (Fintype.card α)) := by
  classical
  have := diag_isProb (α := α)
  have hn : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  rw [klDiv_eq_ofReal_sum fun x hx => ?_]
  · congr 1
    rw [Fintype.sum_prod_type]
    simp only [diag_real, prod_real, univ_real]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rw [sum_const, card_univ, nsmul_eq_mul]
    have : (1 / (Fintype.card α : ℝ)) / (1 / Fintype.card α * (1 / Fintype.card α)) =
        Fintype.card α := by
      field_simp
    rw [this]
    field_simp
  · exfalso
    obtain ⟨a, b⟩ := x
    have h := congrArg ENNReal.toReal hx
    rw [← measureReal_def, prod_real, univ_real, univ_real, ENNReal.toReal_zero] at h
    have : (0 : ℝ) < 1 / Fintype.card α * (1 / Fintype.card α) := by positivity
    linarith

-- The product of two uniform laws gives the diagonal pairs the mass `1 / n`.
private lemma prod_uniform_diag :
    ((uniformOn (Set.univ : Set α)).prod (uniformOn Set.univ)).real {p | p.1 = p.2} =
      1 / (Fintype.card α : ℝ) := by
  classical
  rcases isEmpty_or_nonempty α with h | h
  · rw [Set.eq_empty_of_isEmpty {p : α × α | p.1 = p.2}, Fintype.card_eq_zero]
    simp
  have hn : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  rw [diag_eq, ← sum_measureReal_singleton]
  have : ∀ p ∈ (univ : Finset α).diag,
      ((uniformOn (Set.univ : Set α)).prod (uniformOn Set.univ)).real {p} =
        1 / (Fintype.card α : ℝ) * (1 / Fintype.card α) := fun p _ => by
    obtain ⟨a, b⟩ := p
    rw [prod_real, univ_real, univ_real]
  rw [sum_congr rfl this, sum_const, Finset.diag_card, card_univ, nsmul_eq_mul]
  field_simp

/-- **The divergence of the uniform law on the agreeing pairs from a product law is $\log n$ plus
the divergences of the uniform law from the two factors; so it is least for two uniform factors,
whose product gives the agreeing pairs the probability $1/n$.** Let $\alpha$ be a finite set with
$n$ elements, carrying a measurable structure in which every singleton is measurable, let $U$ be
the uniform law on $\alpha$ and $D$ the uniform law on the pairs $(a, a)$ of
$\alpha \times \alpha$, and let $\mathrm{KL}$ be the Kullback–Leibler divergence with values in
$[0, \infty]$. For probability measures $q_1$ and $q_2$ on $\alpha$:

1. $\mathrm{KL}(D \parallel q_1 \otimes q_2) = \log n + \mathrm{KL}(U \parallel q_1) +
   \mathrm{KL}(U \parallel q_2)$;
2. $U \otimes U$ gives the set of pairs $(a, a)$ the probability $1/n$.

Source: derived here, except that the product of the two marginal laws is the closest product law:
Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of 16 August
2024, §4.1, Theorem 4.3, p. 69 (not read; unverified). Background: J. Gu, J. Bradbury, C. Xiong, V.
O. K. Li and R. Socher, *Non-Autoregressive Neural Machine Translation*, ICLR 2018 (not read;
unverified). -/
theorem forward_diagonal (q₁ q₂ : Measure α) [IsProbabilityMeasure q₁]
    [IsProbabilityMeasure q₂] :
    klDiv (uniformOn {p : α × α | p.1 = p.2}) (q₁.prod q₂) =
      ENNReal.ofReal (log (Fintype.card α)) + klDiv (uniformOn Set.univ) q₁ +
        klDiv (uniformOn Set.univ) q₂ ∧
    ((uniformOn (Set.univ : Set α)).prod (uniformOn Set.univ)).real {p | p.1 = p.2} =
      1 / (Fintype.card α : ℝ) := by
  have := nonempty_of_isProb q₁
  have := diag_isProb (α := α)
  refine ⟨?_, prod_uniform_diag⟩
  obtain ⟨h1, h2⟩ := diag_marginals (α := α)
  have h := klDiv_prod_eq_add (uniformOn {p : α × α | p.1 = p.2}) q₁ q₂
  rw [h, h1, h2, klDiv_diag_prod]

/-- **Among the product laws, only the point masses on an agreeing pair have a finite divergence
from the uniform law on the agreeing pairs, and it is $\log n$.** Let $\alpha$ be a finite set with
$n$ elements, carrying a measurable structure in which every singleton is measurable, let $U$ be
the uniform law on $\alpha$ and $D$ the uniform law on the pairs $(a, a)$ of
$\alpha \times \alpha$, and let $\mathrm{KL}$ be the Kullback–Leibler divergence with values in
$[0, \infty]$. For probability measures $q_1$ and $q_2$ on $\alpha$:

1. $\mathrm{KL}(q_1 \otimes q_2 \parallel D)$ is finite if and only if $q_1 = q_2 = \delta_a$ for
   some $a \in \alpha$;
2. for every $a \in \alpha$, $\mathrm{KL}(\delta_a \otimes \delta_a \parallel D) = \log n$, and
   $\delta_a \otimes \delta_a$ gives the set of pairs $(b, c)$ with $b \ne c$ measure $0$.

Source: derived here. Background: J. Gu, J. Bradbury, C. Xiong, V. O. K. Li and R. Socher,
*Non-Autoregressive Neural Machine Translation*, ICLR 2018 (not read; unverified). -/
theorem reverse_diagonal (q₁ q₂ : Measure α) [IsProbabilityMeasure q₁]
    [IsProbabilityMeasure q₂] :
    (klDiv (q₁.prod q₂) (uniformOn {p : α × α | p.1 = p.2}) ≠ ⊤ ↔
      ∃ a, q₁ = Measure.dirac a ∧ q₂ = Measure.dirac a) ∧
    ∀ a : α, klDiv ((Measure.dirac a).prod (Measure.dirac a))
          (uniformOn {p : α × α | p.1 = p.2}) = ENNReal.ofReal (log (Fintype.card α)) ∧
      ((Measure.dirac a).prod (Measure.dirac a)) {p : α × α | p.1 ≠ p.2} = 0 := by
  classical
  have := nonempty_of_isProb q₁
  have := diag_isProb (α := α)
  -- The divergence of a point mass on a diagonal pair.
  have hpoint : ∀ a : α, klDiv ((Measure.dirac a).prod (Measure.dirac a))
      (uniformOn {p : α × α | p.1 = p.2}) = ENNReal.ofReal (log (Fintype.card α)) := by
    intro a
    have hD : (uniformOn {p : α × α | p.1 = p.2}) {(a, a)} ≠ 0 := by
      rw [Ne, ← measureReal_eq_zero_iff, diag_real]
      simp [Fintype.card_ne_zero]
    rw [Measure.dirac_prod_dirac, klDiv_dirac _ hD, diag_real]
    simp [log_inv]
  refine ⟨⟨fun hfin => ?_, ?_⟩, fun a => ⟨hpoint a, ?_⟩⟩
  · have hac := (klDiv_ne_top_iff.1 hfin).1
    -- The product gives no mass to an off-diagonal pair.
    have hoff : ∀ a b, a ≠ b → q₁ {a} * q₂ {b} = 0 := by
      intro a b hab
      have hD0 : (uniformOn {p : α × α | p.1 = p.2}) {(a, b)} = 0 := by
        rw [← measureReal_eq_zero_iff, diag_real]
        simp [hab]
      have := hac hD0
      rwa [← Set.singleton_prod_singleton, Measure.prod_prod] at this
    obtain ⟨c, hc⟩ : ∃ c, q₁ {c} ≠ 0 := by
      by_contra h
      push Not at h
      have := sum_measure_singleton (μ := q₁) (s := univ)
      rw [coe_univ, measure_univ, sum_eq_zero (fun x _ => h x)] at this
      exact zero_ne_one this
    have hq₂ : q₂ = Measure.dirac c := eq_dirac_of fun b hb => by
      rcases mul_eq_zero.1 (hoff c b (Ne.symm hb)) with h | h
      · exact absurd h hc
      · exact h
    have hq₁ : q₁ = Measure.dirac c := eq_dirac_of fun a ha => by
      rcases mul_eq_zero.1 (hoff a c ha) with h | h
      · exact h
      · rw [hq₂] at h
        simp at h
    exact ⟨c, hq₁, hq₂⟩
  · rintro ⟨a, rfl, rfl⟩
    rw [hpoint a]
    exact ENNReal.ofReal_ne_top
  · rw [Measure.dirac_prod_dirac, Measure.dirac_apply]
    simp

/-! ### A teacher that is sometimes wrong -/

-- The mixture of the uniform law on the diagonal pairs, with weight `1 - ε`, and of the uniform
-- law on the off-diagonal pairs, with weight `ε`.
@[nolint docBlame]
noncomputable def noisyDiagonal (α : Type*) [MeasurableSpace α] (ε : ℝ) : Measure (α × α) :=
  ENNReal.ofReal (1 - ε) • uniformOn {p : α × α | p.1 = p.2} +
    ENNReal.ofReal ε • uniformOn {p : α × α | p.1 ≠ p.2}

omit [Fintype α] in
-- The uniform law on the off-diagonal pairs is a probability measure when there are two points.
private lemma offDiag_isProb [Finite α] [Nontrivial α] :
    IsProbabilityMeasure (uniformOn {p : α × α | p.1 ≠ p.2}) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  exact isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨(a, b), hab⟩

omit [Fintype α] [MeasurableSingletonClass α] in
-- The real mass of a set under the noisy law.
private lemma noisy_real {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t : Set (α × α)) :
    (noisyDiagonal α ε).real t = (1 - ε) * (uniformOn {p : α × α | p.1 = p.2}).real t +
      ε * (uniformOn {p : α × α | p.1 ≠ p.2}).real t := by
  have h1 : (uniformOn {p : α × α | p.1 = p.2}) t ≠ ⊤ := measure_ne_top _ _
  have h2 : (uniformOn {p : α × α | p.1 ≠ p.2}) t ≠ ⊤ := measure_ne_top _ _
  rw [noisyDiagonal, measureReal_add_apply (by simp [ENNReal.mul_ne_top, h1])
    (by simp [ENNReal.mul_ne_top, h2]), measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal hε0]

omit [Fintype α] in
-- The noisy law is a probability measure.
private lemma noisy_isProb {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) [Finite α] [Nontrivial α] :
    IsProbabilityMeasure (noisyDiagonal α ε) := by
  have := offDiag_isProb (α := α)
  have := diag_isProb (α := α)
  constructor
  simp only [noisyDiagonal, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) hε0, sub_add_cancel, ENNReal.ofReal_one]

omit [Fintype α] in
-- The noisy law gives the off-diagonal pairs the mass `ε` and the diagonal pairs `1 - ε`.
private lemma noisy_off_diag {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) [Finite α] [Nontrivial α] :
    (noisyDiagonal α ε).real {p : α × α | p.1 ≠ p.2} = ε ∧
      (noisyDiagonal α ε).real {p : α × α | p.1 = p.2} = 1 - ε := by
  have := offDiag_isProb (α := α)
  have := diag_isProb (α := α)
  have hdisj : {p : α × α | p.1 = p.2} ∩ {p : α × α | p.1 ≠ p.2} = ∅ := by
    ext p
    simp
  have h1 : (uniformOn {p : α × α | p.1 = p.2}).real {p : α × α | p.1 ≠ p.2} = 0 := by
    rw [measureReal_eq_zero_iff, uniformOn_eq_zero_iff (Set.toFinite _), hdisj]
  have h2 : (uniformOn {p : α × α | p.1 ≠ p.2}).real {p : α × α | p.1 = p.2} = 0 := by
    rw [measureReal_eq_zero_iff, uniformOn_eq_zero_iff (Set.toFinite _), Set.inter_comm, hdisj]
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have h3 : (uniformOn {p : α × α | p.1 ≠ p.2}).real {p : α × α | p.1 ≠ p.2} = 1 := by
    rw [measureReal_def, uniformOn_self (Set.toFinite _) ⟨(a, b), hab⟩, ENNReal.toReal_one]
  have h4 : (uniformOn {p : α × α | p.1 = p.2}).real {p : α × α | p.1 = p.2} = 1 := by
    rw [measureReal_def, uniformOn_self (Set.toFinite _) ⟨(a, a), rfl⟩, ENNReal.toReal_one]
  rw [noisy_real hε0 hε1, noisy_real hε0 hε1, h1, h2, h3, h4]
  constructor <;> ring

-- The noisy law at one pair.
private lemma noisy_real_singleton [DecidableEq α] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (a b : α) :
    (noisyDiagonal α ε).real {(a, b)} = if a = b then (1 - ε) / (Fintype.card α : ℝ)
      else ε / ((Fintype.card α : ℝ) * (Fintype.card α - 1)) := by
  rw [noisy_real hε0 hε1, diag_real, offDiag_real]
  split_ifs <;> ring

/-- **Against a teacher whose parts disagree with probability $\varepsilon$, every law at most as
far in reverse divergence as a point mass on an agreeing pair gives the disagreeing pairs at most
the probability $(\log(2n) - \log(1 - \varepsilon)) / \log(1/\varepsilon)$.** Let $\alpha$ be a
finite set with $n$ elements, carrying a measurable structure in which every singleton is
measurable, let $U$ be the uniform law on $\alpha$ and $D$ the uniform law on the pairs $(a, a)$ of
$\alpha \times \alpha$, and let $\mathrm{KL}$ be the Kullback–Leibler divergence with values in
$[0, \infty]$. Assume $n \ge 2$, let $O$ be the uniform law on the pairs $(a, b)$ with $a \ne b$,
and $N_\varepsilon = (1 - \varepsilon) D + \varepsilon O$. Let $0 \le \varepsilon < 1$, and write
$m(q)$ for the probability that a probability measure $q$ on $\alpha \times \alpha$ gives the pairs
$(a, b)$ with $a \ne b$; read $\log(1/\varepsilon)$ as $0$ when $\varepsilon = 0$, and a quotient
by $0$ as $0$. Then:

1. for every probability measure $q$ on $\alpha \times \alpha$,
   $\mathrm{KL}(q \parallel N_\varepsilon) \ge m(q) \log(1/\varepsilon) - \log 2$;
2. for every $a \in \alpha$,
   $\mathrm{KL}(\delta_{(a, a)} \parallel N_\varepsilon) = \log(n / (1 - \varepsilon))$;
3. for every probability measure $q$ on $\alpha \times \alpha$ and every $a \in \alpha$ with
   $\mathrm{KL}(q \parallel N_\varepsilon) \le
   \mathrm{KL}(\delta_{(a, a)} \parallel N_\varepsilon)$,
   $$m(q) \le \frac{\log(2n) - \log(1 - \varepsilon)}{\log(1/\varepsilon)}.$$

Source: derived here. Background: J. Gu, J. Bradbury, C. Xiong, V. O. K. Li and R. Socher,
*Non-Autoregressive Neural Machine Translation*, ICLR 2018 (not read; unverified). -/
theorem reverse_noisy (hn : 2 ≤ Fintype.card α) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (∀ q : Measure (α × α), IsProbabilityMeasure q →
      ENNReal.ofReal (q.real {p | p.1 ≠ p.2} * log (1 / ε) - log 2) ≤
        klDiv q (noisyDiagonal α ε)) ∧
    (∀ a : α, klDiv (Measure.dirac (a, a)) (noisyDiagonal α ε) =
      ENNReal.ofReal (log (Fintype.card α / (1 - ε)))) ∧
    ∀ q : Measure (α × α), IsProbabilityMeasure q → ∀ a : α,
      klDiv q (noisyDiagonal α ε) ≤ klDiv (Measure.dirac (a, a)) (noisyDiagonal α ε) →
        q.real {p | p.1 ≠ p.2} ≤ (log (2 * Fintype.card α) - log (1 - ε)) / log (1 / ε) := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 hn
  have := noisy_isProb hε0 hε1.le (α := α)
  obtain ⟨hoff, hdiag⟩ := noisy_off_diag hε0 hε1.le (α := α)
  have hn0 : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hn1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos
  -- Item 1: the lower bound, through the law of the event that the parts disagree.
  have item1 : ∀ q : Measure (α × α), IsProbabilityMeasure q →
      ENNReal.ofReal (q.real {p | p.1 ≠ p.2} * log (1 / ε) - log 2) ≤
        klDiv q (noisyDiagonal α ε) := by
    intro q hq
    set m := q.real {p : α × α | p.1 ≠ p.2} with hm
    have hm0 : 0 ≤ m := measureReal_nonneg
    have hm1 : m ≤ 1 := measureReal_le_one
    rcases hε0.lt_or_eq with hε | hε
    swap
    · rw [← hε, div_zero, log_zero, mul_zero, zero_sub,
        ENNReal.ofReal_of_nonpos (neg_nonpos.2 (log_nonneg one_le_two))]
      exact zero_le
    set g : α × α → Bool := fun p => decide (p.1 ≠ p.2) with hg
    have hgm : Measurable g := measurable_of_finite g
    have := (Measure.isProbabilityMeasure_map_iff (μ := q) hgm.aemeasurable).2 hq
    have := (Measure.isProbabilityMeasure_map_iff (μ := noisyDiagonal α ε)
      hgm.aemeasurable).2 inferInstance
    have hpre1 : g ⁻¹' {true} = {p : α × α | p.1 ≠ p.2} := by
      ext p
      simp [hg]
    have hpre0 : g ⁻¹' {false} = {p : α × α | p.1 ≠ p.2}ᶜ := by
      ext p
      simp [hg]
    have hmeas : MeasurableSet {p : α × α | p.1 ≠ p.2} := (Set.toFinite _).measurableSet
    have hmq : ∀ c, (q.map g).real {c} = if c then m else 1 - m := by
      intro c
      rw [measureReal_def, Measure.map_apply hgm (measurableSet_singleton c), ← measureReal_def]
      cases c
      · rw [hpre0, measureReal_compl hmeas, probReal_univ]
        rfl
      · rw [hpre1]
        rfl
    have hmN : ∀ c, ((noisyDiagonal α ε).map g).real {c} = if c then ε else 1 - ε := by
      intro c
      rw [measureReal_def, Measure.map_apply hgm (measurableSet_singleton c), ← measureReal_def]
      cases c
      · rw [hpre0, measureReal_compl hmeas, probReal_univ, hoff]
        rfl
      · rw [hpre1, hoff]
        rfl
    have hkl : klDiv (q.map g) ((noisyDiagonal α ε).map g) =
        ENNReal.ofReal (m * log (m / ε) + (1 - m) * log ((1 - m) / (1 - ε))) := by
      rw [klDiv_eq_ofReal_sum fun c hc => ?_]
      · rw [Fintype.sum_bool, hmq, hmq, hmN, hmN]
        simp only [ite_true, Bool.false_eq_true, ite_false]
      · exfalso
        have h := congrArg ENNReal.toReal hc
        rw [← measureReal_def, hmN, ENNReal.toReal_zero] at h
        cases c
        · simp only [Bool.false_eq_true, ite_false] at h
          linarith
        · simp only [ite_true] at h
          linarith
    refine le_trans ?_ (klDiv_map_le _ _ hgm)
    rw [hkl]
    apply ENNReal.ofReal_le_ofReal
    have hbin := Real.binEntropy_le_log_two (p := m)
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog] at hbin
    have e1 : m * log (m / ε) = m * log m - m * log ε := by
      rcases eq_or_ne m 0 with h | h
      · simp [h]
      · rw [log_div h hε.ne']
        ring
    have e2 : (1 - m) * log ((1 - m) / (1 - ε)) = (1 - m) * log (1 - m) -
        (1 - m) * log (1 - ε) := by
      rcases eq_or_ne (1 - m) 0 with h | h
      · simp [h]
      · rw [log_div h (by linarith)]
        ring
    have hl : log (1 - ε) ≤ 0 := log_nonpos (by linarith) (by linarith)
    have hl' : 0 ≤ (1 - m) * -log (1 - ε) := mul_nonneg (by linarith) (by linarith)
    rw [one_div, log_inv, e1, e2]
    nlinarith
  -- Item 2: the divergence of a point mass on a diagonal pair.
  have item2 : ∀ a : α, klDiv (Measure.dirac (a, a)) (noisyDiagonal α ε) =
      ENNReal.ofReal (log (Fintype.card α / (1 - ε))) := by
    intro a
    have hpos : 0 < (noisyDiagonal α ε).real {(a, a)} := by
      rw [noisy_real_singleton hε0 hε1.le, ite_eq_left_iff.2 (fun h => absurd rfl h)]
      exact div_pos (by linarith) hn0
    have hne : (noisyDiagonal α ε) {(a, a)} ≠ 0 := by
      intro h0
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos
      exact lt_irrefl 0 hpos
    rw [klDiv_dirac _ hne, noisy_real_singleton hε0 hε1.le]
    simp only [ite_true]
    rw [← log_inv, inv_div]
  refine ⟨item1, item2, fun q hq a hle => ?_⟩
  set m := q.real {p : α × α | p.1 ≠ p.2} with hm
  rcases hε0.lt_or_eq with hε | hε
  · have h1 := (item1 q hq).trans (hle.trans (item2 a).le)
    have hlog : 0 ≤ log (Fintype.card α / (1 - ε)) :=
      log_nonneg ((one_le_div (by linarith)).2 (by linarith))
    rw [ENNReal.ofReal_le_ofReal_iff hlog] at h1
    have hL : 0 < log (1 / ε) := log_pos ((one_lt_div hε).2 hε1)
    rw [le_div_iff₀ hL]
    have : log (2 * Fintype.card α) - log (1 - ε) = log (Fintype.card α / (1 - ε)) + log 2 := by
      rw [log_mul two_ne_zero hn0.ne', log_div hn0.ne' (by linarith)]
      ring
    rw [this]
    linarith
  · -- With `ε = 0` a finite divergence forces the parts to agree.
    have hfin : klDiv q (noisyDiagonal α ε) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [item2 a]; exact ENNReal.ofReal_ne_top) hle
    have hac := (klDiv_ne_top_iff.1 hfin).1
    have h0 : (noisyDiagonal α ε) {p : α × α | p.1 ≠ p.2} = 0 := by
      rw [← measureReal_eq_zero_iff, hoff, hε]
    have hq0 : m = 0 := by
      rw [hm, measureReal_def, hac h0, ENNReal.toReal_zero]
    rw [hq0, ← hε, div_zero, log_zero, div_zero]

/-- **Against a teacher whose parts disagree with probability $\varepsilon$, the best forward
product law is the product of two uniform laws for every $\varepsilon$, and its parts disagree with
probability $1 - 1/n$.** Let $\alpha$ be a finite set with $n$ elements, carrying a measurable
structure in which every singleton is measurable, let $U$ be the uniform law on $\alpha$ and $D$
the uniform law on the pairs $(a, a)$ of $\alpha \times \alpha$, and let $\mathrm{KL}$ be the
Kullback–Leibler divergence with values in $[0, \infty]$. Assume $n \ge 2$, let $O$ be the uniform
law on the pairs $(a, b)$ with $a \ne b$, and
$N_\varepsilon = (1 - \varepsilon) D + \varepsilon O$. Let $0 \le \varepsilon \le 1$ and let $q_1$,
$q_2$ be probability measures on $\alpha$. Then:

1. $\mathrm{KL}(N_\varepsilon \parallel q_1 \otimes q_2) = \mathrm{KL}(N_\varepsilon \parallel
   U \otimes U) + \mathrm{KL}(U \parallel q_1) + \mathrm{KL}(U \parallel q_2)$;
2. $\mathrm{KL}(N_\varepsilon \parallel U \otimes U)$ is finite;
3. $U \otimes U$ gives the set of pairs $(a, b)$ with $a \ne b$ the probability $1 - 1/n$.

Source: derived here, except that the product of the two marginal laws is the closest product law:
Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of 16 August
2024, §4.1, Theorem 4.3, p. 69 (not read; unverified). Background: J. Gu, J. Bradbury, C. Xiong, V.
O. K. Li and R. Socher, *Non-Autoregressive Neural Machine Translation*, ICLR 2018 (not read;
unverified). -/
theorem forward_noisy (hn : 2 ≤ Fintype.card α) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (q₁ q₂ : Measure α) [IsProbabilityMeasure q₁] [IsProbabilityMeasure q₂] :
    klDiv (noisyDiagonal α ε) (q₁.prod q₂) =
      klDiv (noisyDiagonal α ε) ((uniformOn Set.univ).prod (uniformOn Set.univ)) +
        klDiv (uniformOn Set.univ) q₁ + klDiv (uniformOn Set.univ) q₂ ∧
    klDiv (noisyDiagonal α ε) ((uniformOn Set.univ).prod (uniformOn Set.univ)) ≠ ⊤ ∧
    ((uniformOn (Set.univ : Set α)).prod (uniformOn Set.univ)).real {p | p.1 ≠ p.2} =
      1 - 1 / (Fintype.card α : ℝ) := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.1 hn
  have := noisy_isProb hε0 hε1 (α := α)
  have hn0 : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hn1 : (Fintype.card α : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hn
    linarith
  -- Both marginals of the noisy law are uniform.
  have hrow : ∀ a : α, ∑ b, (noisyDiagonal α ε).real {(a, b)} = 1 / (Fintype.card α : ℝ) := by
    intro a
    simp only [noisy_real_singleton hε0 hε1]
    have : ∀ b, (if a = b then (1 - ε) / (Fintype.card α : ℝ)
        else ε / ((Fintype.card α : ℝ) * (Fintype.card α - 1))) =
          ε / ((Fintype.card α : ℝ) * (Fintype.card α - 1)) + (if a = b then
            (1 - ε) / (Fintype.card α : ℝ) - ε / ((Fintype.card α : ℝ) * (Fintype.card α - 1))
            else 0) := fun b => by
      split_ifs <;> ring
    rw [sum_congr rfl fun b _ => this b, sum_add_distrib, sum_const, sum_ite_eq, card_univ,
      nsmul_eq_mul]
    simp only [mem_univ, ite_true]
    field_simp
    ring
  have hcol : ∀ b : α, ∑ a, (noisyDiagonal α ε).real {(a, b)} = 1 / (Fintype.card α : ℝ) := by
    intro b
    rw [← hrow b]
    refine sum_congr rfl fun a _ => ?_
    rw [noisy_real_singleton hε0 hε1, noisy_real_singleton hε0 hε1]
    simp only [eq_comm]
  have hfst : (noisyDiagonal α ε).fst = uniformOn Set.univ :=
    ext_real fun a => by rw [fst_real, univ_real, hrow]
  have hsnd : (noisyDiagonal α ε).snd = uniformOn Set.univ :=
    ext_real fun b => by rw [snd_real, univ_real, hcol]
  refine ⟨?_, ?_, ?_⟩
  · have h := klDiv_prod_eq_add (noisyDiagonal α ε) q₁ q₂
    rw [h, hfst, hsnd]
  · refine klDiv_ne_top (ac_of_singleton fun x hx => ?_) Integrable.of_finite
    exfalso
    obtain ⟨a, b⟩ := x
    have h := congrArg ENNReal.toReal hx
    rw [← measureReal_def, prod_real, univ_real, univ_real, ENNReal.toReal_zero] at h
    have : (0 : ℝ) < 1 / Fintype.card α * (1 / Fintype.card α) := by positivity
    linarith
  · have hc : {p : α × α | p.1 ≠ p.2} = {p : α × α | p.1 = p.2}ᶜ := by
      ext p
      simp
    rw [hc, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ, prod_uniform_diag]

end Agree

end MathlibExt.InformationTheory.ProductLawDivergence
