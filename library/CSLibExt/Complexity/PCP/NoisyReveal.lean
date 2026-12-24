/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.PCP.AnchoredGame
public import Cslib.Probability.PMF
public import MathlibExt.InformationTheory.ConditionalMutualInformation
import MathlibExt.Probability.ProbabilityMassFunction.Marginal
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Conditional independence of the noisy reveal in anchored repetition

* `noisyReveal`: for a two-prover game `G` with question types `X` and `Y`, `0 < α < 1` and
  `0 ≤ η ≤ α`, the joint law of Alice's question, Bob's question and `(D, M)` in the noisy reveal
  of the question law `μ` of the `α`-anchored game of `G`.
* `noisyReveal_apply_inl`, `noisyReveal_apply_inr`: its masses.
* `noisyReveal_condIndep_and_law`: under the same hypotheses, the two questions are conditionally
  independent given `(D, M)`, and for each `d` their joint law given `D = d` is `μ`.
* `noisyReveal_finiteConditionalMutualInformation_eq_zero`: the conditional independence clause as
  the vanishing of `InformationTheory.finiteConditionalMutualInformation`.

Conventions: the questions lie in `Option X` and `Option Y`, with the anchor question `⊥` as
`none`. The pair `(D, M)` is one value of `Option X ⊕ Option Y`: `Sum.inl m` when `D = A` and
`M = m`, and `Sum.inr m` when `D = B` and `M = m`, so `D = A` is `Sum.isLeft`. Conditional
statements are multiplied out: for a law `p` of a triple `(U, V, Z)`, `U` and `V` are
conditionally independent given `Z` when `p(u, v, z) p(z) = p(u, z) p(v, z)`, and the law of
`(U, V)` given `Z = z` is `μ` when `p(u, v, z) = p(z) μ(u, v)`.
-/

public section

namespace Cslib.Complexity.PCP.TwoProverGame

open scoped ENNReal

/-! ### Laws on pairs -/

section Pairs

variable {α β : Type*}

private theorem map_swap_apply (ρ : PMF (α × β)) (b : β) (a : α) :
    (ρ.map Prod.swap) (b, a) = ρ (a, b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (a, b)]
  · simp
  · intro t ht
    refine ite_eq_right fun h => ht ?_
    rw [← Prod.swap_swap t, ← h]
    rfl

/-- The law of the second coordinate given that the first is `a`. -/
private noncomputable def condSnd (ρ : PMF (α × β)) (a : α) (h : (ρ.map Prod.fst) a ≠ 0) :
    PMF β :=
  (ρ.filter {t | t.1 = a} (by
    have ha : a ∈ (ρ.map Prod.fst).support := h
    rw [PMF.support_map] at ha
    obtain ⟨t, ht, rfl⟩ := ha
    exact ⟨t, rfl, ht⟩)).map Prod.snd

/-- The law of the first coordinate given that the second is `b`. -/
private noncomputable def condFst (ρ : PMF (α × β)) (b : β) (h : (ρ.map Prod.snd) b ≠ 0) :
    PMF α :=
  (ρ.filter {t | t.2 = b} (by
    have hb : b ∈ (ρ.map Prod.snd).support := h
    rw [PMF.support_map] at hb
    obtain ⟨t, ht, rfl⟩ := hb
    exact ⟨t, rfl, ht⟩)).map Prod.fst

private theorem condSnd_apply [Finite α] [Finite β] (ρ : PMF (α × β)) (a : α)
    (h : (ρ.map Prod.fst) a ≠ 0) (b : β) :
    condSnd ρ a h b = ρ (a, b) / (ρ.map Prod.fst) a := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hsum : ∑' t, ({t : α × β | t.1 = a} : Set (α × β)).indicator ρ t = (ρ.map Prod.fst) a := by
    rw [PMF.map_fst_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp [Set.indicator]
    · intro a' _ ha'
      simp [Set.indicator, ha']
    · simp
  rw [condSnd, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (a, b)]
  · rw [ite_eq_left rfl, PMF.filter_apply, hsum, div_eq_mul_inv,
      Set.indicator_of_mem (show (a, b) ∈ {t : α × β | t.1 = a} from rfl)]
  · intro t _ ht
    by_cases hb : b = t.2
    · rw [ite_eq_left hb, PMF.filter_apply_eq_zero_of_notMem]
      intro hta
      exact ht (Prod.ext hta hb.symm)
    · rw [ite_eq_right hb]
  · simp

private theorem condFst_apply [Finite α] [Finite β] (ρ : PMF (α × β)) (b : β)
    (h : (ρ.map Prod.snd) b ≠ 0) (a : α) :
    condFst ρ b h a = ρ (a, b) / (ρ.map Prod.snd) b := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have hsum : ∑' t, ({t : α × β | t.2 = b} : Set (α × β)).indicator ρ t = (ρ.map Prod.snd) b := by
    rw [PMF.map_snd_apply, tsum_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [Set.indicator]
    · intro b' _ hb'
      simp [Set.indicator, hb']
    · simp
  rw [condFst, PMF.map_apply, tsum_fintype, Finset.sum_eq_single (a, b)]
  · rw [ite_eq_left rfl, PMF.filter_apply, hsum, div_eq_mul_inv,
      Set.indicator_of_mem (show (a, b) ∈ {t : α × β | t.2 = b} from rfl)]
  · intro t _ ht
    by_cases ha : a = t.1
    · rw [ite_eq_left ha, PMF.filter_apply_eq_zero_of_notMem]
      intro htb
      exact ht (Prod.ext ha.symm htb)
    · rw [ite_eq_right ha]
  · simp

end Pairs

/-! ### Independent draws given a common value -/

section Triples

variable {α β γ : Type*}

private theorem bind_map_triple_apply_self (p : PMF α) (q : PMF β) (c : γ) (x : α) (y : β) :
    (p.bind fun a => q.map fun b => (a, b, c)) (x, y, c) = p x * q y := by
  classical
  rw [PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro b hb
      simp [Ne.symm hb]
  · intro a ha
    rw [PMF.map_apply]
    simp [Ne.symm ha]

private theorem bindOnSupport_triple_apply_of_mem (ζ : PMF γ) (f : ∀ c ∈ ζ.support, PMF α)
    (g : ∀ c ∈ ζ.support, PMF β) (x : α) (y : β) {c : γ} (hc : c ∈ ζ.support) :
    (ζ.bindOnSupport fun c hc => (f c hc).bind fun a => (g c hc).map fun b => (a, b, c))
        (x, y, c) = ζ c * (f c hc x * g c hc y) := by
  rw [PMF.bindOnSupport_apply, tsum_eq_single c]
  · have hne : ¬ ζ c = 0 := hc
    rw [dite_eq_right hne]
    exact congrArg (ζ c * ·) (bind_map_triple_apply_self _ _ _ _ _)
  · intro c' hc'
    by_cases h : ζ c' = 0
    · exact mul_eq_zero_of_left h _
    · rw [dite_eq_right h]
      classical
      simp [PMF.bind_apply, PMF.map_apply, Ne.symm hc']

private theorem bindOnSupport_triple_apply_of_notMem (ζ : PMF γ) (f : ∀ c ∈ ζ.support, PMF α)
    (g : ∀ c ∈ ζ.support, PMF β) (x : α) (y : β) {c : γ} (hc : c ∉ ζ.support) :
    (ζ.bindOnSupport fun c hc => (f c hc).bind fun a => (g c hc).map fun b => (a, b, c))
        (x, y, c) = 0 := by
  rw [PMF.bindOnSupport_eq_zero_iff]
  intro c' hc'
  have hne : c' ≠ c := fun h => hc (h ▸ hc')
  classical
  simp [PMF.bind_apply, PMF.map_apply, Ne.symm hne]

private theorem triple_map_third_apply [Fintype α] [Fintype β] [Finite γ]
    (ν : PMF (α × β × γ)) (c : γ) : (ν.map fun t => t.2.2) c = ∑ x, ∑ y, ν (x, y, c) := by
  classical
  have := Fintype.ofFinite γ
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp

private theorem triple_map_fst_third_apply [Finite α] [Fintype β] [Finite γ]
    (ν : PMF (α × β × γ)) (x : α) (c : γ) :
    (ν.map fun t => (t.1, t.2.2)) (x, c) = ∑ y, ν (x, y, c) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite γ
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private theorem triple_map_snd_third_apply [Fintype α] [Finite β] [Finite γ]
    (ν : PMF (α × β × γ)) (y : β) (c : γ) : (ν.map fun t => t.2) (y, c) = ∑ x, ν (x, y, c) := by
  classical
  have := Fintype.ofFinite β
  have := Fintype.ofFinite γ
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- Two values drawn independently given a third are conditionally independent given it. -/
private theorem bindOnSupport_triple_condIndep [Finite α] [Finite β] [Finite γ] (ζ : PMF γ)
    (f : ∀ c ∈ ζ.support, PMF α)
    (g : ∀ c ∈ ζ.support, PMF β) (x : α) (y : β) (c : γ) :
    (ζ.bindOnSupport fun c hc => (f c hc).bind fun a => (g c hc).map fun b => (a, b, c))
          (x, y, c) *
        ((ζ.bindOnSupport fun c hc => (f c hc).bind fun a => (g c hc).map fun b => (a, b, c)).map
          fun t => t.2.2) c =
      ((ζ.bindOnSupport fun c hc => (f c hc).bind fun a => (g c hc).map fun b => (a, b, c)).map
          fun t => (t.1, t.2.2)) (x, c) *
        ((ζ.bindOnSupport fun c hc => (f c hc).bind fun a => (g c hc).map fun b => (a, b, c)).map
          fun t => t.2) (y, c) := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [triple_map_third_apply, triple_map_fst_third_apply, triple_map_snd_third_apply]
  by_cases hc : c ∈ ζ.support
  · simp_rw [bindOnSupport_triple_apply_of_mem _ _ _ _ _ hc]
    have hf : ∑ a, f c hc a = 1 := (tsum_fintype _).symm.trans (f c hc).tsum_coe
    have hg : ∑ b, g c hc b = 1 := (tsum_fintype _).symm.trans (g c hc).tsum_coe
    have h1 : ∑ y', ζ c * (f c hc x * g c hc y') = ζ c * f c hc x := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hg, mul_one]
    have h2 : ∑ x', ζ c * (f c hc x' * g c hc y) = ζ c * g c hc y := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, hf, one_mul]
    have h3 : ∑ x', ∑ y', ζ c * (f c hc x' * g c hc y') = ζ c := by
      calc ∑ x', ∑ y', ζ c * (f c hc x' * g c hc y') = ∑ x', ζ c * f c hc x' :=
            Finset.sum_congr rfl fun x' _ => by rw [← Finset.mul_sum, ← Finset.mul_sum, hg, mul_one]
        _ = ζ c := by rw [← Finset.mul_sum, hf, mul_one]
    rw [h1, h2, h3]
    ring
  · simp_rw [bindOnSupport_triple_apply_of_notMem _ _ _ _ _ hc]
    simp

end Triples

/-! ### The anchored question law -/

section Anchored

variable {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]

private theorem bind_map_pair_apply {γ δ : Type*} (c c' : PMF Bool) (u : Bool → γ) (v : Bool → δ)
    (x : γ) (y : δ) :
    (c.bind fun a => c'.map fun b => (u a, v b)) (x, y) = (c.map u) x * (c'.map v) y := by
  classical
  simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : x = u a <;> by_cases h2 : y = v b <;> simp [h1, h2]

private theorem anchoredGame_questionLaw_apply (G : TwoProverGame X Y A B) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) [Fintype X] [Fintype Y] (x : Option X) (y : Option Y) :
    (G.anchoredGame α hα).questionLaw (x, y) =
      ∑ q, G.questionLaw q * (((anchorCoin α hα).map fun a => if a then none else some q.1) x *
        ((anchorCoin α hα).map fun b => if b then none else some q.2) y) := by
  change (G.questionLaw.bind fun q => (anchorCoin α hα).bind fun a =>
    (anchorCoin α hα).map fun b => (if a then none else some q.1, if b then none else some q.2))
      (x, y) = _
  rw [PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [bind_map_pair_apply]

private theorem anchored_apply_none_left (G : TwoProverGame X Y A B) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (y : Option Y) :
    (G.anchoredGame α hα).questionLaw (none, y) =
      ENNReal.ofReal α * ((G.anchoredGame α hα).questionLaw.map Prod.snd) y := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hnone : ∀ v : X, ((anchorCoin α hα).map fun a => if a then none else some v) none =
      ENNReal.ofReal α := fun v => by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [anchorCoin]
  rw [PMF.map_snd_apply]
  simp_rw [anchoredGame_questionLaw_apply, hnone]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : ∑ x, ((anchorCoin α hα).map fun a => if a then none else some q.1) x = 1 :=
    (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  have h2 : ∑ x, G.questionLaw q *
      (((anchorCoin α hα).map fun a => if a then none else some q.1) x *
        ((anchorCoin α hα).map fun b => if b then none else some q.2) y) =
      G.questionLaw q * ((anchorCoin α hα).map fun b => if b then none else some q.2) y *
        ∑ x, ((anchorCoin α hα).map fun a => if a then none else some q.1) x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h2, h1]
  ring

private theorem anchored_apply_none_right (G : TwoProverGame X Y A B) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x : Option X) :
    (G.anchoredGame α hα).questionLaw (x, none) =
      ENNReal.ofReal α * ((G.anchoredGame α hα).questionLaw.map Prod.fst) x := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hnone : ∀ v : Y, ((anchorCoin α hα).map fun b => if b then none else some v) none =
      ENNReal.ofReal α := fun v => by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp [anchorCoin]
  rw [PMF.map_fst_apply]
  simp_rw [anchoredGame_questionLaw_apply, hnone]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : ∑ y, ((anchorCoin α hα).map fun b => if b then none else some q.2) y = 1 :=
    (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  have h2 : ∑ y, G.questionLaw q *
      (((anchorCoin α hα).map fun a => if a then none else some q.1) x *
        ((anchorCoin α hα).map fun b => if b then none else some q.2) y) =
      G.questionLaw q * ((anchorCoin α hα).map fun a => if a then none else some q.1) x *
        ∑ y, ((anchorCoin α hα).map fun b => if b then none else some q.2) y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [h2, h1]
  ring

private theorem anchored_map_fst_none (G : TwoProverGame X Y A B) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ((G.anchoredGame α hα).questionLaw.map Prod.fst) none = ENNReal.ofReal α := by
  have := Fintype.ofFinite Y
  have h1 : ∑ y, ((G.anchoredGame α hα).questionLaw.map Prod.snd) y = 1 :=
    (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  rw [PMF.map_fst_apply]
  simp_rw [anchored_apply_none_left]
  rw [← Finset.mul_sum, h1, mul_one]

private theorem anchored_map_snd_none (G : TwoProverGame X Y A B) (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    ((G.anchoredGame α hα).questionLaw.map Prod.snd) none = ENNReal.ofReal α := by
  have := Fintype.ofFinite X
  have h1 : ∑ x, ((G.anchoredGame α hα).questionLaw.map Prod.fst) x = 1 :=
    (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  rw [PMF.map_snd_apply]
  simp_rw [anchored_apply_none_right]
  rw [← Finset.mul_sum, h1, mul_one]

end Anchored

/-! ### The steps of the noisy reveal -/

section Steps

/-- The noisy copy of `m`: `m` with probability `1 - η`, the anchor question otherwise. -/
private noncomputable def noisy {α : Type*} (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (m : Option α) :
    PMF (Option α) :=
  (anchorCoin η hη).map fun hide => if hide then none else m

private theorem noisy_apply {α : Type*} [DecidableEq α] (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (m x : Option α) :
    noisy η hη m x =
      (if x = m then ENNReal.ofReal (1 - η) else 0) + if x = none then ENNReal.ofReal η else 0 := by
  rw [noisy, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp only [anchorCoin, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
  rw [add_comm]

/-- The weights of the law of the revealed question. -/
private noncomputable def revealWeight {α : Type*} (ρ₁ : PMF (Option α)) (a η : ℝ)
    (m : Option α) : ℝ≥0∞ :=
  m.elim (ENNReal.ofReal ((a - η) / (1 - η))) fun x => ρ₁ (some x) / ENNReal.ofReal (1 - η)

private theorem revealWeight_sum {α : Type*} [Fintype α] (ρ₁ : PMF (Option α)) {a η : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 a) (h₁ : ρ₁ none = ENNReal.ofReal a) :
    ∑ m, revealWeight ρ₁ a η m = 1 := by
  have hη1 : 0 < 1 - η := by linarith [hη.2, ha.2]
  have hs : ∑ x, ρ₁ (some x) = ENNReal.ofReal (1 - a) := by
    have h : ∑ m, ρ₁ m = 1 := (tsum_fintype _).symm.trans ρ₁.tsum_coe
    rw [Fintype.sum_option, h₁] at h
    rw [ENNReal.ofReal_sub _ ha.1.le, ENNReal.ofReal_one]
    exact ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top (by rw [add_comm]; exact h)
  rw [Fintype.sum_option]
  simp only [revealWeight, Option.elim]
  rw [← ENNReal.sum_div, hs, ← ENNReal.ofReal_div_of_pos hη1,
    ← ENNReal.ofReal_add (div_nonneg (by linarith [hη.2]) hη1.le)
      (div_nonneg (by linarith [ha.2]) hη1.le), ← ENNReal.ofReal_one]
  congr 1
  field_simp
  ring

/-- The law of the revealed question: each question `x ≠ ⊥` with probability `ρ₁(x)/(1 - η)`,
and `⊥` with probability `(a - η)/(1 - η)`. -/
private noncomputable def revealIndex {α : Type*} [Finite α] (ρ₁ : PMF (Option α)) {a η : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 a) (h₁ : ρ₁ none = ENNReal.ofReal a) :
    PMF (Option α) :=
  letI := Fintype.ofFinite α
  PMF.ofFintype (revealWeight ρ₁ a η) (revealWeight_sum ρ₁ ha hη h₁)

private theorem revealIndex_apply {α : Type*} [Finite α] (ρ₁ : PMF (Option α)) {a η : ℝ}
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 a) (h₁ : ρ₁ none = ENNReal.ofReal a)
    (m : Option α) : revealIndex ρ₁ ha hη h₁ m = revealWeight ρ₁ a η m := rfl

private theorem apply_ne_zero_of_revealWeight_ne_zero {α : Type*} (ρ₁ : PMF (Option α))
    {a η : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) (h₁ : ρ₁ none = ENNReal.ofReal a) {m : Option α}
    (hm : revealWeight ρ₁ a η m ≠ 0) : ρ₁ m ≠ 0 := by
  cases m with
  | none =>
    rw [h₁]
    exact (ENNReal.ofReal_pos.mpr ha.1).ne'
  | some x =>
    intro h0
    apply hm
    simp [revealWeight, h0]

/-- Summing the noisy reveal of one player over the revealed question gives back the joint law,
for a law in which the first question is the anchor question with probability `a`,
independently of the second. -/
private theorem core_sum {α β : Type*} [Fintype α] [DecidableEq α] [Finite β]
    (ρ : PMF (Option α × Option β)) {a η : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Icc 0 a) (h₁ : (ρ.map Prod.fst) none = ENNReal.ofReal a)
    (h₂ : ∀ y, ρ (none, y) = ENNReal.ofReal a * (ρ.map Prod.snd) y) (x : Option α)
    (y : Option β) :
    ∑ m, revealWeight (ρ.map Prod.fst) a η m *
        ((if x = m then ENNReal.ofReal (1 - η) else 0) + if x = none then ENNReal.ofReal η else 0) *
        (ρ (m, y) / (ρ.map Prod.fst) m) = ρ (x, y) := by
  have hη1 : 0 < 1 - η := by linarith [hη.2, ha.2]
  have hk0 : ENNReal.ofReal (1 - η) ≠ 0 := (ENNReal.ofReal_pos.mpr hη1).ne'
  have hkt : ENNReal.ofReal (1 - η) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcancel : ∀ (x₀ : α) (c : ℝ≥0∞), (ρ.map Prod.fst) (some x₀) / ENNReal.ofReal (1 - η) * c *
      (ρ (some x₀, y) / (ρ.map Prod.fst) (some x₀)) =
        c * ρ (some x₀, y) / ENNReal.ofReal (1 - η) := by
    intro x₀ c
    by_cases h0 : (ρ.map Prod.fst) (some x₀) = 0
    · have hle : ρ (some x₀, y) ≤ (ρ.map Prod.fst) (some x₀) := by
        have := Fintype.ofFinite β
        rw [PMF.map_fst_apply]
        exact Finset.single_le_sum (f := fun b => ρ (some x₀, b)) (fun _ _ => zero_le)
          (Finset.mem_univ y)
      have : ρ (some x₀, y) = 0 := le_antisymm (h0 ▸ hle) zero_le
      simp [h0, this]
    · rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      calc (ρ.map Prod.fst) (some x₀) * (ENNReal.ofReal (1 - η))⁻¹ * c *
            (ρ (some x₀, y) * ((ρ.map Prod.fst) (some x₀))⁻¹)
          = c * ρ (some x₀, y) * (ENNReal.ofReal (1 - η))⁻¹ *
            ((ρ.map Prod.fst) (some x₀) * ((ρ.map Prod.fst) (some x₀))⁻¹) := by ring
        _ = c * ρ (some x₀, y) * (ENNReal.ofReal (1 - η))⁻¹ := by
            rw [ENNReal.mul_inv_cancel h0 (PMF.apply_ne_top _ _), mul_one]
  rw [Fintype.sum_option]
  cases x with
  | some x₀ =>
    simp only [revealWeight, Option.elim, reduceCtorEq, ↓reduceIte, add_zero, mul_zero, zero_mul,
      zero_add, Option.some.injEq]
    rw [Finset.sum_eq_single x₀]
    · rw [ite_eq_left rfl, hcancel, mul_comm, ENNReal.mul_div_cancel_right hk0 hkt]
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb)]
      simp
    · simp
  | none =>
    simp only [revealWeight, Option.elim, reduceCtorEq, ↓reduceIte, zero_add]
    simp_rw [hcancel]
    have hT := PMF.map_snd_apply ρ y
    rw [Fintype.sum_option, h₂] at hT
    have hone : ENNReal.ofReal (1 - η) + ENNReal.ofReal η = 1 := by
      rw [← ENNReal.ofReal_add hη1.le hη.1, sub_add_cancel, ENNReal.ofReal_one]
    have ha0 : ENNReal.ofReal a ≠ 0 := (ENNReal.ofReal_pos.mpr ha.1).ne'
    rw [hone, mul_one, h₂, h₁, mul_comm (ENNReal.ofReal a), ENNReal.mul_div_cancel_right ha0
      ENNReal.ofReal_ne_top, ← ENNReal.sum_div, ← Finset.mul_sum]
    set T := (ρ.map Prod.snd) y with hTdef
    set S := ∑ x, ρ (some x, y) with hSdef
    have hTt : T ≠ ⊤ := PMF.apply_ne_top _ _
    have hSt : S ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => PMF.apply_ne_top _ _
    have hrel : T.toReal = a * T.toReal + S.toReal := by
      conv_lhs => rw [hT]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTt) hSt, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ha.1.le]
    rw [← ENNReal.ofReal_toReal hTt, ← ENNReal.ofReal_toReal hSt]
    rw [← ENNReal.ofReal_mul (div_nonneg (by linarith [hη.2]) hη1.le), ← ENNReal.ofReal_mul hη.1,
      ← ENNReal.ofReal_div_of_pos hη1,
      ← ENNReal.ofReal_add
        (mul_nonneg (div_nonneg (by linarith [hη.2]) hη1.le) ENNReal.toReal_nonneg)
        (div_nonneg (mul_nonneg hη.1 ENNReal.toReal_nonneg) hη1.le),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hη1.ne']
    linear_combination (-η) * hrel

end Steps

/-! ### The noisy reveal -/

section NoisyReveal

variable {X Y A B : Type*} [Finite X] [Finite Y] [Finite A] [Finite B]

/-- The law of the pair `(D, M)`. -/
private noncomputable def revealPair (G : TwoProverGame X Y A B) (α η : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 α) : PMF (Option X ⊕ Option Y) :=
  (Cslib.Probability.PMF.uniformOfFintype Bool).bind fun d =>
    if d then
      (revealIndex ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw.map Prod.fst) hα hη
        (anchored_map_fst_none G α _)).map Sum.inl
    else
      (revealIndex ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw.map Prod.snd) hα hη
        (anchored_map_snd_none G α _)).map Sum.inr

private theorem revealPair_apply_inl (G : TwoProverGame X Y A B) (α η : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 α) (m : Option X) :
    revealPair G α η hα hη (Sum.inl m) = 2⁻¹ * revealWeight
      ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw.map Prod.fst) α η m := by
  classical
  rw [revealPair, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.map_apply, revealIndex_apply]

private theorem revealPair_apply_inr (G : TwoProverGame X Y A B) (α η : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 α) (m : Option Y) :
    revealPair G α η hα hη (Sum.inr m) = 2⁻¹ * revealWeight
      ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw.map Prod.snd) α η m := by
  classical
  rw [revealPair, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  simp [PMF.map_apply, revealIndex_apply]

private theorem revealPair_support_inl {G : TwoProverGame X Y A B} {α η : ℝ}
    {hα : α ∈ Set.Ioo (0 : ℝ) 1} {hη : η ∈ Set.Icc 0 α} {m : Option X}
    (h : Sum.inl m ∈ (revealPair G α η hα hη).support) :
    ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw.map Prod.fst) m ≠ 0 := by
  have h' : revealPair G α η hα hη (Sum.inl m) ≠ 0 := h
  rw [revealPair_apply_inl] at h'
  exact apply_ne_zero_of_revealWeight_ne_zero _ hα (anchored_map_fst_none G α _)
    (right_ne_zero_of_mul h')

private theorem revealPair_support_inr {G : TwoProverGame X Y A B} {α η : ℝ}
    {hα : α ∈ Set.Ioo (0 : ℝ) 1} {hη : η ∈ Set.Icc 0 α} {m : Option Y}
    (h : Sum.inr m ∈ (revealPair G α η hα hη).support) :
    ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw.map Prod.snd) m ≠ 0 := by
  have h' : revealPair G α η hα hη (Sum.inr m) ≠ 0 := h
  rw [revealPair_apply_inr] at h'
  exact apply_ne_zero_of_revealWeight_ne_zero _ hα (anchored_map_snd_none G α _)
    (right_ne_zero_of_mul h')

/-- Alice's revealed question given `(D, M)`. -/
private noncomputable def revealFst (G : TwoProverGame X Y A B) (α η : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 α) :
    ∀ z ∈ (revealPair G α η hα hη).support, PMF (Option X)
  | Sum.inl m, _ => noisy η ⟨hη.1, hη.2.trans hα.2.le⟩ m
  | Sum.inr m, hz =>
    condFst (G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw m
      (revealPair_support_inr hz)

/-- Bob's revealed question given `(D, M)`. -/
private noncomputable def revealSnd (G : TwoProverGame X Y A B) (α η : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 α) :
    ∀ z ∈ (revealPair G α η hα hη).support, PMF (Option Y)
  | Sum.inl m, hz =>
    condSnd (G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw m
      (revealPair_support_inl hz)
  | Sum.inr m, _ => noisy η ⟨hη.1, hη.2.trans hα.2.le⟩ m

/-- **The noisy reveal of an anchored game.** Let $G$ be a two-prover game with finite sets of
questions and answers for its two players, Alice and Bob, let $0 < \alpha < 1$ and
$0 \le \eta \le \alpha$, and let $\mu$ be the question law of the $\alpha$-anchored game of $G$:
the referee draws the question pair of $G$ and replaces each question, independently of
everything else, by a fresh anchor question $\perp$ with probability $\alpha$. Write $\mu_X$ and
$\mu_Y$ for the laws of Alice's and Bob's questions under $\mu$, $\mu_{Y \mid X}(\cdot \mid m)$
for the law of Bob's question given that Alice's is $m$, and $\mu_{X \mid Y}(\cdot \mid m)$ for
the law of Alice's question given that Bob's is $m$.

The noisy reveal is the joint law of $(X, Y, (D, M))$ drawn as follows. First $D$ is drawn
uniformly from the two players, $A$ for Alice and $B$ for Bob. If $D = A$, then $M$ is each
question $x \ne \perp$ of Alice with probability $\mu_X(x)/(1 - \eta)$, and $\perp$ with
probability $(\alpha - \eta)/(1 - \eta)$; given $M$, independently of each other, $X = M$ with
probability $1 - \eta$ and $X = \perp$ otherwise, and $Y$ is drawn from
$\mu_{Y \mid X}(\cdot \mid M)$. If $D = B$, the players are exchanged: $M$ is each question
$y \ne \perp$ of Bob with probability $\mu_Y(y)/(1 - \eta)$, and $\perp$ with probability
$(\alpha - \eta)/(1 - \eta)$; given $M$, independently of each other, $Y = M$ with probability
$1 - \eta$ and $Y = \perp$ otherwise, and $X$ is drawn from $\mu_{X \mid Y}(\cdot \mid M)$.
Every value that $M$ takes has positive probability under $\mu_X$ when $D = A$, and under
$\mu_Y$ when $D = B$, so these conditional laws are defined; when $\eta = \alpha$, $M$ is never
$\perp$. The pair $(D, M)$ is recorded as one value: $M$ marked as Alice's question when $D = A$
and as Bob's question when $D = B$.

Source: as defined on the repository page [Conditional independence of the noisy reveal in
anchored repetition](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/anchored-parallel-repetition-steps/noisy-reveal-conditional-independence.md),
which gives no full reference and credits M. Bavarian, T. Vidick and H. Yuen, *Anchored Parallel
Repetition for Nonlocal Games*, SIAM Journal on Computing 51(2), 2022 (Section 4.1, Claims 4.1
and 4.2) (not read; unverified). -/
noncomputable def noisyReveal (G : TwoProverGame X Y A B) (α η : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hη : η ∈ Set.Icc 0 α) : PMF (Option X × Option Y × (Option X ⊕ Option Y)) :=
  (revealPair G α η hα hη).bindOnSupport fun z hz =>
    (revealFst G α η hα hη z hz).bind fun x => (revealSnd G α η hα hη z hz).map fun y => (x, y, z)

theorem noisyReveal_apply_inl [DecidableEq X] (G : TwoProverGame X Y A B) {α η : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 α) (x : Option X) (y : Option Y)
    (m : Option X) :
    G.noisyReveal α η hα hη (x, y, Sum.inl m) =
      2⁻¹ * (m.elim (ENNReal.ofReal ((α - η) / (1 - η))) fun x₀ =>
          ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw.map Prod.fst) (some x₀) /
            ENNReal.ofReal (1 - η)) *
        ((if x = m then ENNReal.ofReal (1 - η) else 0) + if x = none then ENNReal.ofReal η else 0) *
        ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw (m, y) /
          ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw.map Prod.fst) m) := by
  by_cases hz : Sum.inl m ∈ (revealPair G α η hα hη).support
  · rw [noisyReveal, bindOnSupport_triple_apply_of_mem _ _ _ _ _ hz, revealPair_apply_inl]
    change 2⁻¹ * revealWeight _ α η m * (noisy η ⟨hη.1, hη.2.trans hα.2.le⟩ m x *
      condSnd _ m (revealPair_support_inl hz) y) = _
    rw [noisy_apply, condSnd_apply]
    simp only [revealWeight]
    ring
  · rw [noisyReveal, bindOnSupport_triple_apply_of_notMem _ _ _ _ _ hz]
    have h0 : revealPair G α η hα hη (Sum.inl m) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hz
    rw [revealPair_apply_inl] at h0
    have hW := (mul_eq_zero.mp h0).resolve_left (by norm_num)
    simp only [revealWeight] at hW
    rw [hW]
    simp

theorem noisyReveal_apply_inr [DecidableEq Y] (G : TwoProverGame X Y A B) {α η : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 α) (x : Option X) (y : Option Y)
    (m : Option Y) :
    G.noisyReveal α η hα hη (x, y, Sum.inr m) =
      2⁻¹ * (m.elim (ENNReal.ofReal ((α - η) / (1 - η))) fun y₀ =>
          ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw.map Prod.snd) (some y₀) /
            ENNReal.ofReal (1 - η)) *
        ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw (x, m) /
          ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw.map Prod.snd) m) *
        ((if y = m then ENNReal.ofReal (1 - η) else 0) +
          if y = none then ENNReal.ofReal η else 0) := by
  by_cases hz : Sum.inr m ∈ (revealPair G α η hα hη).support
  · rw [noisyReveal, bindOnSupport_triple_apply_of_mem _ _ _ _ _ hz, revealPair_apply_inr]
    change 2⁻¹ * revealWeight _ α η m * (condFst _ m (revealPair_support_inr hz) x *
      noisy η ⟨hη.1, hη.2.trans hα.2.le⟩ m y) = _
    rw [noisy_apply, condFst_apply]
    simp only [revealWeight]
    ring
  · rw [noisyReveal, bindOnSupport_triple_apply_of_notMem _ _ _ _ _ hz]
    have h0 : revealPair G α η hα hη (Sum.inr m) = 0 := (PMF.apply_eq_zero_iff _ _).mpr hz
    rw [revealPair_apply_inr] at h0
    have hW := (mul_eq_zero.mp h0).resolve_left (by norm_num)
    simp only [revealWeight] at hW
    rw [hW]
    simp

private theorem map_third_apply {α β γ δ : Type*} [Finite α] [Finite β] [Fintype γ]
    [DecidableEq δ] (ν : PMF (α × β × γ)) (h : γ → δ) (x : α) (y : β) (d : δ) :
    (ν.map fun t => (t.1, t.2.1, h t.2.2)) (x, y, d) =
      ∑ z, if h z = d then ν (x, y, z) else 0 := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
    · refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : h z = d
      · simp [hz]
      · simp [hz, Ne.symm hz]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- **Conditional independence of the noisy reveal in anchored repetition.** Let $G$ be a
two-prover game with finite sets of questions and answers, let $0 < \alpha < 1$ and
$0 \le \eta \le \alpha$, and let $\mu$ be the question law of the $\alpha$-anchored game of $G$, in
which the question pair of $G$ is drawn and each question is replaced, independently of
everything else, by a fresh anchor question $\perp$ with probability $\alpha$. Let $\mu_X$ be the
law of Alice's question under $\mu$, and let $(X, Y, (D, M))$ be drawn from the noisy reveal of
$\mu$: $D$ is uniform on the two players $A$ and $B$; if $D = A$, then $M$ is each question
$x \ne \perp$ of Alice with probability $\mu_X(x)/(1 - \eta)$ and $\perp$ with probability
$(\alpha - \eta)/(1 - \eta)$, and given $M$, independently of each other, $X = M$ with probability
$1 - \eta$ and $X = \perp$ otherwise, while $Y$ is drawn from the law $\mu_{Y \mid X}(\cdot \mid M)$
of Bob's question given that Alice's is $M$; if $D = B$, the same holds with the players
exchanged. Then $X$ and $Y$ are conditionally independent given $(D, M)$:

$$P(X = x, Y = y, (D, M) = z)\, P((D, M) = z) = P(X = x, (D, M) = z)\, P(Y = y, (D, M) = z)$$

for all values $x$, $y$ and $z$. Moreover, for each $d \in \{A, B\}$, the law of $(X, Y)$ given
$D = d$ is $\mu$:

$$P(X = x, Y = y, D = d) = P(D = d)\, \mu(x, y)$$

for all $x$ and $y$.

Source: as stated on the repository page [Conditional independence of the noisy reveal in
anchored repetition](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/entangled-nonlocal-games/anchored-parallel-repetition-steps/noisy-reveal-conditional-independence.md),
which gives no full reference and credits M. Bavarian, T. Vidick and H. Yuen, *Anchored Parallel
Repetition for Nonlocal Games*, SIAM Journal on Computing 51(2), 2022 (Section 4.1, Claims 4.1
and 4.2) (not read; unverified). -/
theorem noisyReveal_condIndep_and_law (G : TwoProverGame X Y A B) {α η : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 α) :
    (∀ x y z, G.noisyReveal α η hα hη (x, y, z) *
          ((G.noisyReveal α η hα hη).map fun t => t.2.2) z =
        ((G.noisyReveal α η hα hη).map fun t => (t.1, t.2.2)) (x, z) *
          ((G.noisyReveal α η hα hη).map fun t => t.2) (y, z)) ∧
      ∀ x y d, ((G.noisyReveal α η hα hη).map fun t => (t.1, t.2.1, t.2.2.isLeft)) (x, y, d) =
        ((G.noisyReveal α η hα hη).map fun t => t.2.2.isLeft) d *
          (G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw (x, y) := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  refine ⟨fun x y z => bindOnSupport_triple_condIndep _ _ _ x y z, ?_⟩
  -- The joint law of `X`, `Y` and `D` is half of `μ` for either value of `D`.
  have hXYD : ∀ x y d,
      ((G.noisyReveal α η hα hη).map fun t => (t.1, t.2.1, t.2.2.isLeft)) (x, y, d) =
        2⁻¹ * (G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw (x, y) := by
    intro x y d
    rw [map_third_apply, Fintype.sum_sum_type]
    cases d with
    | true =>
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true,
        Finset.sum_const_zero, add_zero]
      simp_rw [noisyReveal_apply_inl]
      have hc := core_sum (G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw hα hη
        (anchored_map_fst_none G α _) (anchored_apply_none_left G α _) x y
      simp only [revealWeight] at hc
      rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
    | false =>
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.true_eq_false,
        Finset.sum_const_zero, zero_add]
      simp_rw [noisyReveal_apply_inr]
      have hc := core_sum ((G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw.map
          Prod.swap) hα hη
        (by rw [PMF.map_comp]; exact anchored_map_snd_none G α _)
        (fun b => by rw [map_swap_apply, PMF.map_comp]; exact anchored_apply_none_right G α _ b)
        y x
      simp only [revealWeight, PMF.map_comp, Function.comp_def, Prod.fst_swap] at hc
      simp_rw [map_swap_apply] at hc
      rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      ring
  have hμ : ∑ x, ∑ y, (G.anchoredGame α (Set.Ioo_subset_Icc_self hα)).questionLaw (x, y) = 1 := by
    rw [← Fintype.sum_prod_type]
    exact (tsum_fintype _).symm.trans (PMF.tsum_coe _)
  intro x y d
  have hD : ((G.noisyReveal α η hα hη).map fun t => t.2.2.isLeft) d = 2⁻¹ := by
    have h : ((G.noisyReveal α η hα hη).map fun t => t.2.2.isLeft) =
        ((G.noisyReveal α η hα hη).map fun t => (t.1, t.2.1, t.2.2.isLeft)).map
          fun t => t.2.2 := by
      rw [PMF.map_comp]
      rfl
    rw [h, triple_map_third_apply]
    simp_rw [hXYD, ← Finset.mul_sum]
    rw [hμ, mul_one]
  rw [hXYD, hD]

theorem noisyReveal_finiteConditionalMutualInformation_eq_zero [Fintype X] [Fintype Y]
    (G : TwoProverGame X Y A B) {α η : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hη : η ∈ Set.Icc 0 α) :
    InformationTheory.finiteConditionalMutualInformation (G.noisyReveal α η hα hη) = 0 :=
  (InformationTheory.finiteConditionalMutualInformation_eq_zero_iff _).mpr
    (noisyReveal_condIndep_and_law G hα hη).1

end NoisyReveal

end Cslib.Complexity.PCP.TwoProverGame
