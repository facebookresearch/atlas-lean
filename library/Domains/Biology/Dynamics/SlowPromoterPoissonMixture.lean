/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.StochasticCRNErgodicity
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Data.Fintype.Sum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Poisson-mixture limit under slow promoter kinetics

* `tendsto_stationary_poissonMixture` gives the joint and monomer-marginal limits.
-/

@[expose] public section

namespace WantedExt.Biology.SlowPromoterPoissonMixtureWanted

open Filter Topology Matrix
open MathlibExt.Biology.Dynamics.ComplexBalanced
open MathlibExt.Biology.Dynamics.SystemsBiology (poissonWeight)
open MathlibExt.Biology.Dynamics.StochasticCRNErgodicity (IsStationaryMasterSolution)

/-- Monomer and multimer copy numbers, respectively indexed by `Sum.inl` and `Sum.inr`. -/
abbrev Counts (N : ℕ) := (Fin N ⊕ Fin N) → ℕ

/-- A promoter configuration together with the free molecule counts. -/
abbrev State (N L : ℕ) := Fin L × Counts N

/-- Gene-expression and reversible multimerization parameters, and a finite list of slow
promoter reactions. A binding consumes one indicated multimer; an unbinding releases it.
`production d i` denotes the source's `k_{i d_i}`. -/
structure Network (N L R : ℕ) where
  production : Fin L → Fin N → ℝ
  degradation : Fin N → ℝ
  multimerSize : Fin N → ℕ
  association : Fin N → ℝ
  dissociation : Fin N → ℝ
  source : Fin R → Fin L
  target : Fin R → Fin L
  transcriptionFactor : Fin R → Fin N
  binding : Fin R → Bool
  promoterRate : Fin R → ℝ

namespace Network

/-- Frozen-promoter reactions: birth, death, association and dissociation, in that order. -/
def fastNetwork {N L R : ℕ} (G : Network N L R) :
    ReactionNetwork (Fin N ⊕ Fin N) (Fin N × Fin 4) where
  src r := if r.2 = 0 then 0
    else if r.2 = 1 then Pi.single (Sum.inl r.1) 1
    else if r.2 = 2 then Pi.single (Sum.inl r.1) (G.multimerSize r.1)
    else Pi.single (Sum.inr r.1) 1
  prod r := if r.2 = 0 then Pi.single (Sum.inl r.1) 1
    else if r.2 = 1 then 0
    else if r.2 = 2 then Pi.single (Sum.inr r.1) 1
    else Pi.single (Sum.inl r.1) (G.multimerSize r.1)

/-- Rate constants in the repository's falling-factorial convention. Division by `n!`
converts the source's combinatorial association propensity to this convention. -/
noncomputable def fastRates {N L R : ℕ} (G : Network N L R) (d : Fin L)
    (r : Fin N × Fin 4) : ℝ :=
  if r.2 = 0 then G.production d r.1
  else if r.2 = 1 then G.degradation r.1
  else if r.2 = 2 then G.association r.1 / (G.multimerSize r.1).factorial
  else G.dissociation r.1

/-- The molecule-count part of each binding or unbinding reaction. -/
def slowNetwork {N L R : ℕ} (G : Network N L R) :
    ReactionNetwork (Fin N ⊕ Fin N) (Fin R) where
  src r := if G.binding r then Pi.single (Sum.inr (G.transcriptionFactor r)) 1 else 0
  prod r := if G.binding r then 0 else Pi.single (Sum.inr (G.transcriptionFactor r)) 1

/-- The block-diagonal fast generator, using row rates (source state first). -/
noncomputable def fastGenerator {N L R : ℕ} (G : Network N L R)
    (z w : State N L) : ℝ :=
  if z.1 = w.1 then
    ∑ r, G.fastNetwork.propensity (G.fastRates z.1) r z.2 *
      ((if G.fastNetwork.fire r z.2 = w.2 then 1 else 0) - if z.2 = w.2 then 1 else 0)
  else 0

/-- Slow promoter transitions, including their molecule-count changes and diagonal losses. -/
noncomputable def slowGenerator {N L R : ℕ} (G : Network N L R)
    (z w : State N L) : ℝ :=
  ∑ r, if G.source r = z.1 then
    G.slowNetwork.propensity G.promoterRate r z.2 *
      ((if (G.target r, G.slowNetwork.fire r z.2) = w then 1 else 0) -
        if z = w then 1 else 0)
    else 0

/-- The full generator `Q_fast + ε Q_slow`; the column CME uses its transpose. -/
noncomputable def generator {N L R : ℕ} (G : Network N L R) (ε : ℝ)
    (z w : State N L) : ℝ :=
  G.fastGenerator z w + ε * G.slowGenerator z w

/-- A normalized nonnegative solution of the stationary CME on the countable state space.
`HasSum` requires convergence of each incoming flux sum. -/
def IsStationary {N L R : ℕ} (G : Network N L R) (ε : ℝ) (p : State N L → ℝ) : Prop :=
  (∀ z, 0 ≤ p z) ∧ HasSum p 1 ∧
    ∀ w, HasSum (fun z => p z * G.generator ε z w) 0

/-- One plus the fast and unscaled slow reaction rates, for controlling infinite flux sums. -/
noncomputable def rateWeight {N L R : ℕ} (G : Network N L R) (z : State N L) : ℝ :=
  1 + (∑ r, G.fastNetwork.propensity (G.fastRates z.1) r z.2) +
    ∑ r, if G.source r = z.1 then G.slowNetwork.propensity G.promoterRate r z.2 else 0

/-- Absolute mass with the rate weight; used only for summable families. -/
noncomputable def weightedMass {N L R : ℕ} (G : Network N L R)
    (f : State N L → ℝ) : ℝ :=
  ∑' z, G.rateWeight z * |f z|

/-- Frozen-promoter monomer means `k_{i d_i}/k_{-i}`. -/
noncomputable def proteinMean {N L R : ℕ} (G : Network N L R) (d : Fin L) (i : Fin N) : ℝ :=
  G.production d i / G.degradation i

/-- Frozen-promoter multimer means `β_i (k_{i d_i}/k_{-i})^{n_i}/(n_i! β_{-i})`. -/
noncomputable def multimerMean {N L R : ℕ} (G : Network N L R) (d : Fin L) (i : Fin N) : ℝ :=
  G.association i / ((G.multimerSize i).factorial * G.dissociation i) *
    G.proteinMean d i ^ G.multimerSize i

/-- The joint conditional law, reusing the repository's product-Poisson weights. -/
noncomputable def conditionalLaw {N L R : ℕ} (G : Network N L R)
    (d : Fin L) (x : Counts N) : ℝ :=
  poissonWeight (Sum.elim (G.proteinMean d) (G.multimerMean d)) x

/-- Average the slow generator over the frozen conditional law and all destination counts. -/
noncomputable def reducedGenerator {N L R : ℕ} (G : Network N L R) : Matrix (Fin L) (Fin L) ℝ :=
  fun d e => ∑' x, G.conditionalLaw d x * ∑' y, G.slowGenerator (d, x) (e, y)

end Network

/-- The monomer marginal of a function `p` on states: the sum over promoter configurations and
multimer counts. -/
noncomputable def proteinMarginal {N L : ℕ} (p : State N L → ℝ) (x : Fin N → ℕ) : ℝ :=
  ∑ d, ∑' u : Fin N → ℕ, p (d, Sum.elim x u)

section Helpers

open Finset
open MathlibExt.Biology.Dynamics.StochasticCRNErgodicity
open MathlibExt.Biology.Dynamics.SystemsBiology (propensity fire unfire)

variable {N L R : ℕ} {G : Network N L R}

private noncomputable def means (G : Network N L R) (d : Fin L) : Fin N ⊕ Fin N → ℝ :=
  Sum.elim (G.proteinMean d) (G.multimerMean d)

private theorem means_nonneg (hk : ∀ d i, 0 ≤ G.production d i)
    (hδ : ∀ i, 0 < G.degradation i) (hβ : ∀ i, 0 < G.association i)
    (hβminus : ∀ i, 0 < G.dissociation i) (d : Fin L) (s : Fin N ⊕ Fin N) :
    0 ≤ means G d s := by
  cases s with
  | inl i => exact div_nonneg (hk d i) (hδ i).le
  | inr i =>
    have := hk d i
    have := hδ i
    have := hβ i
    have := hβminus i
    change 0 ≤ G.multimerMean d i
    unfold Network.multimerMean Network.proteinMean
    positivity

private theorem fastRates_nonneg (hk : ∀ d i, 0 ≤ G.production d i)
    (hδ : ∀ i, 0 < G.degradation i) (hβ : ∀ i, 0 < G.association i)
    (hβminus : ∀ i, 0 < G.dissociation i) (d : Fin L) (r : Fin N × Fin 4) :
    0 ≤ G.fastRates d r := by
  have := hk d r.1
  have := hδ r.1
  have := hβ r.1
  have := hβminus r.1
  unfold Network.fastRates
  split_ifs <;> positivity

private theorem prod_pow_single {S : Type*} [Fintype S] [DecidableEq S]
    (c : S → ℝ) (i : S) (n : ℕ) :
    (∏ s, c s ^ Pi.single i n s) = c i ^ n := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro s _ h
    simp [Pi.single_eq_of_ne h]
  · simp

private theorem fast_balanced (hδ : ∀ i, 0 < G.degradation i)
    (hβminus : ∀ i, 0 < G.dissociation i) (d : Fin L) :
    G.fastNetwork.IsComplexBalanced (G.fastRates d) (means G d) := by
  classical
  intro z
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have hm : G.degradation i * G.proteinMean d i = G.production d i := by
    rw [Network.proteinMean, mul_div_cancel₀ _ (hδ i).ne']
  have hu : G.dissociation i * G.multimerMean d i =
      G.association i / (G.multimerSize i).factorial * G.proteinMean d i ^ G.multimerSize i := by
    unfold Network.multimerMean
    have hf : ((G.multimerSize i).factorial : ℝ) ≠ 0 := by positivity
    field_simp [(hβminus i).ne', hf]
  simp [ReactionNetwork.rate, Network.fastNetwork, Network.fastRates, prod_pow_single,
    means, hm, hu]
  abel

private theorem conditional_split (d : Fin L) (x : Counts N) :
    G.conditionalLaw d x =
      poissonWeight (G.proteinMean d) (fun i => x (Sum.inl i)) *
      poissonWeight (G.multimerMean d) (fun i => x (Sum.inr i)) := by
  simp only [Network.conditionalLaw, poissonWeight, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr]

private noncomputable def poissonTerm (c : ℝ) (n : ℕ) : ℝ :=
  c ^ n * Real.exp (-c) / n.factorial

private theorem hasSum_poissonTerm (c : ℝ) : HasSum (poissonTerm c) 1 := by
  have h : HasSum (fun n : ℕ => c ^ n / n.factorial) (Real.exp c) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp c
  convert h.mul_right (Real.exp (-c)) using 1
  · ext n
    unfold poissonTerm
    ring
  · rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

private theorem hasSum_poissonFactorial (c : ℝ) (k : ℕ) :
    HasSum (fun n => poissonTerm c n * ((n.descFactorial k : ℕ) : ℝ)) (c ^ k) := by
  let f : ℕ → ℝ := fun n => poissonTerm c n * (n.descFactorial k : ℝ)
  have h : HasSum (fun n => f (n + k)) (c ^ k) := by
    have h' := (hasSum_poissonTerm c).mul_left (c ^ k)
    rw [mul_one] at h'
    refine h'.congr_fun fun n => ?_
    have hf : (n.factorial : ℝ) * ((n + k).descFactorial k : ℝ) =
        ((n + k).factorial : ℝ) := by
      have hnat := Nat.factorial_mul_descFactorial (Nat.le_add_left k n)
      rw [Nat.add_sub_cancel] at hnat
      exact_mod_cast hnat
    dsimp [f, poissonTerm]
    rw [pow_add, ← hf]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hdesc : ((n + k).descFactorial k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (Nat.descFactorial_pos.2 (Nat.le_add_left k n)))
    field_simp
  have hz : ∑ n ∈ Finset.range k, f n = 0 := Finset.sum_eq_zero fun n hn => by
    simp [f, Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hn)]
  simpa [hz] using (hasSum_nat_add_iff k).1 h

private theorem hasSum_weight_factorial {S : Type*} [Fintype S] {c : S → ℝ}
    (hc : ∀ s, 0 ≤ c s) (a : S → ℕ) :
    HasSum (fun x => poissonWeight c x * ∏ s, ((x s).descFactorial (a s) : ℝ))
      (∏ s, c s ^ a s) := by
  have h := MetaMathlibExt.hasSum_prod_pi
    (f := fun s n => poissonTerm (c s) n * ((n.descFactorial (a s) : ℕ) : ℝ))
    (a := fun s => c s ^ a s)
    (fun s n => by have := hc s; unfold poissonTerm; positivity)
    (fun s => hasSum_poissonFactorial (c s) (a s))
  simpa only [← Finset.prod_mul_distrib, poissonTerm, poissonWeight] using h

private theorem prod_desc_single {S : Type*} [Fintype S] [DecidableEq S]
    (x : S → ℕ) (i : S) (a : ℕ) :
    (∏ s, ((x s).descFactorial ((Pi.single i a : S → ℕ) s) : ℝ)) = (x i).descFactorial a := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro s _ h
    simp [Pi.single_eq_of_ne h]
  · simp

private theorem hasSum_multimer_moment (d : Fin L) (i : Fin N)
    (hc : ∀ s, 0 ≤ means G d s) :
    HasSum (fun x => G.conditionalLaw d x * (x (Sum.inr i) : ℝ)) (G.multimerMean d i) := by
  simpa [Network.conditionalLaw, means, prod_desc_single, prod_pow_single] using
    (hasSum_weight_factorial hc (Pi.single (Sum.inr i) 1))

private theorem hasSum_slow_propensity (d : Fin L) (r : Fin R)
    (hc : ∀ s, 0 ≤ means G d s) :
    HasSum (fun x => G.conditionalLaw d x * G.slowNetwork.propensity G.promoterRate r x)
      (G.promoterRate r *
        if G.binding r then G.multimerMean d (G.transcriptionFactor r) else 1) := by
  have h := (hasSum_weight_factorial hc (G.slowNetwork.src r)).mul_left (G.promoterRate r)
  convert h using 1
  · ext x
    change poissonWeight (means G d) x * _ = _
    unfold ReactionNetwork.propensity
    ring
  · cases hbind : G.binding r <;>
      simp [Network.slowNetwork, hbind, means, prod_pow_single]

private def HasWeightedMass {X : Type*} (W p : X → ℝ) : Prop :=
  Summable (fun x => W x * |p x|)

private theorem weighted_mul {X : Type*} {W p : X → ℝ}
    (hp : HasWeightedMass W p) (a : ℝ) : HasWeightedMass W (fun x => a * p x) := by
  refine (hp.mul_left |a|).congr fun x => ?_
  rw [abs_mul]
  ring

private theorem weighted_sub {X : Type*} {W p q : X → ℝ} (hW : ∀ x, 0 ≤ W x)
    (hp : HasWeightedMass W p) (hq : HasWeightedMass W q) :
    HasWeightedMass W (fun x => p x - q x) :=
  (hp.add hq).of_nonneg_of_le (fun x => mul_nonneg (hW x) (abs_nonneg _)) fun x => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le (p x) 0 (q x) |>.trans_eq (by simp)) (hW x)

private theorem abs_mul_le_weight {X : Type*} {W k p : X → ℝ} {C : ℝ}
    (hk : ∀ x, |k x| ≤ C * W x) (x : X) :
    |p x * k x| ≤ C * (W x * |p x|) := by
  rw [abs_mul]
  calc
    _ ≤ |p x| * (C * W x) := mul_le_mul_of_nonneg_left (hk x) (abs_nonneg _)
    _ = _ := by ring

private theorem summable_pair {X : Type*} {W k p : X → ℝ} {C : ℝ}
    (hp : HasWeightedMass W p) (hk : ∀ x, |k x| ≤ C * W x) :
    Summable (fun x => p x * k x) :=
  summable_abs_iff.1 ((hp.mul_left C).of_nonneg_of_le
    (fun _ => abs_nonneg _) (abs_mul_le_weight (p := p) hk))

private theorem abs_pair_le {X : Type*} {W k p : X → ℝ} {C : ℝ}
    (hp : HasWeightedMass W p) (hk : ∀ x, |k x| ≤ C * W x) :
    |∑' x, p x * k x| ≤ C * ∑' x, W x * |p x| := by
  calc
    _ ≤ ∑' x, |p x * k x| := by simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (summable_abs_iff.2 (summable_pair hp hk) |>.congr
          fun x => (Real.norm_eq_abs _).symm))
    _ ≤ _ := by
      rw [← tsum_mul_left]
      exact (summable_abs_iff.2 (summable_pair hp hk)).tsum_le_tsum
        (abs_mul_le_weight hk) (hp.mul_left C)

private theorem tendsto_pair {X I : Type*} {l : Filter I} {W k q : X → ℝ}
    {p : I → X → ℝ} {C : ℝ} (hq : HasWeightedMass W q)
    (hp : ∀ᶠ i in l, HasWeightedMass W (p i))
    (hd : ∀ᶠ i in l, HasWeightedMass W (fun x => p i x - q x))
    (hk : ∀ x, |k x| ≤ C * W x)
    (h : Tendsto (fun i => ∑' x, W x * |p i x - q x|) l (𝓝 0)) :
    Tendsto (fun i => ∑' x, p i x * k x) l (𝓝 (∑' x, q x * k x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_const_nhds.mul h : Tendsto (fun i => C * _) l (𝓝 0))
  · exact Eventually.of_forall fun _ => dist_nonneg
  · filter_upwards [hp, hd] with i hi hdi
    rw [Real.dist_eq, ← (summable_pair hi hk).tsum_sub (summable_pair hq hk)]
    simpa only [sub_mul] using abs_pair_le hdi hk

private theorem weighted_limit {X : Type*} {W : X → ℝ}
    (hW : ∀ x, 0 ≤ W x) {p : ℝ → X → ℝ} {p₀ p₁ : X → ℝ}
    (h₀ : HasWeightedMass W p₀) (h₁ : HasWeightedMass W p₁)
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasWeightedMass W (p ε))
    (hexp : Asymptotics.IsLittleO (𝓝[>] (0 : ℝ))
      (fun ε => ∑' x, W x * |p ε x - p₀ x - ε * p₁ x|) (fun ε => ε)) :
    Tendsto (fun ε => ∑' x, W x * |p ε x - p₀ x|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hr := hexp.tendsto_zero_of_tendsto hid
  have hm : Tendsto (fun ε : ℝ => |ε| * ∑' x, W x * |p₁ x|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hid.abs.mul (tendsto_const_nhds (x := ∑' x, W x * |p₁ x|))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_add] using hr.add hm)
  · exact Eventually.of_forall fun ε => tsum_nonneg fun x => mul_nonneg (hW x) (abs_nonneg _)
  · filter_upwards [hp] with ε hε
    have hd := weighted_sub hW hε h₀
    have hr' := weighted_sub hW hd (weighted_mul h₁ ε)
    rw [← tsum_mul_left]
    have hmul : Summable (fun x => |ε| * (W x * |p₁ x|)) := h₁.mul_left |ε|
    rw [← hr'.tsum_add hmul]
    apply hd.tsum_le_tsum _ (hr'.add hmul)
    intro x
    simp only [mul_left_comm |ε|, ← abs_mul, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hW x)
    calc
      _ = |(p ε x - p₀ x - ε * p₁ x) + ε * p₁ x| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _

private def hit {X : Type*} [DecidableEq X] (x y : X) : ℝ :=
  if x = y then 1 else 0

private theorem hit_nonneg {X : Type*} [DecidableEq X] (x y : X) : 0 ≤ hit x y := by
  unfold hit
  split_ifs <;> norm_num

private theorem hit_le_one {X : Type*} [DecidableEq X] (x y : X) : hit x y ≤ 1 := by
  unfold hit
  split_ifs <;> norm_num

private theorem hasSum_mul_hit {X : Type*} [DecidableEq X] (a : X) (c : ℝ) :
    HasSum (fun y => c * hit a y) c := by
  simpa only [hit, mul_ite, mul_one, mul_zero] using
    (hasSum_ite_eq' a c)

section Transport

variable {X Y ρ : Type*} [Fintype ρ] [DecidableEq X] [DecidableEq Y]

private noncomputable def eventGain (a : ρ → X → ℝ) (F : ρ → X → X) (x y : X) : ℝ :=
  ∑ r, a r x * hit (F r x) y

private noncomputable def eventLoss (a : ρ → X → ℝ) (x y : X) : ℝ :=
  (∑ r, a r x) * hit x y

private noncomputable def eventFlux (a : ρ → X → ℝ) (F : ρ → X → X) (x y : X) : ℝ :=
  eventGain a F x y - eventLoss a x y

private theorem eventGain_nonneg {a : ρ → X → ℝ} (ha : ∀ r x, 0 ≤ a r x)
    (F : ρ → X → X) (x y : X) : 0 ≤ eventGain a F x y :=
  Finset.sum_nonneg fun r _ => mul_nonneg (ha r x) (hit_nonneg _ _)

private theorem eventLoss_nonneg {a : ρ → X → ℝ} (ha : ∀ r x, 0 ≤ a r x)
    (x y : X) : 0 ≤ eventLoss a x y :=
  mul_nonneg (Finset.sum_nonneg fun r _ => ha r x) (hit_nonneg _ _)

private theorem eventGain_le {a : ρ → X → ℝ} (ha : ∀ r x, 0 ≤ a r x)
    (F : ρ → X → X) (x y : X) : eventGain a F x y ≤ ∑ r, a r x :=
  Finset.sum_le_sum fun r _ => mul_le_of_le_one_right (ha r x) (hit_le_one _ _)

private theorem eventLoss_le {a : ρ → X → ℝ} (ha : ∀ r x, 0 ≤ a r x)
    (x y : X) : eventLoss a x y ≤ ∑ r, a r x :=
  mul_le_of_le_one_right (Finset.sum_nonneg fun r _ => ha r x) (hit_le_one _ _)

private theorem hasSum_eventGain (a : ρ → X → ℝ) (F : ρ → X → X) (x : X) :
    HasSum (eventGain a F x) (∑ r, a r x) :=
  hasSum_sum fun r _ => hasSum_mul_hit (F r x) (a r x)

private theorem abs_eventFlux_le {a : ρ → X → ℝ} (ha : ∀ r x, 0 ≤ a r x)
    (F : ρ → X → X) (x y : X) : |eventFlux a F x y| ≤ ∑ r, a r x := by
  unfold eventFlux
  apply abs_le.2
  constructor
  · linarith [eventGain_nonneg ha F x y, eventLoss_le ha x y]
  · linarith [eventGain_le ha F x y, eventLoss_nonneg ha x y]

omit [DecidableEq X] [DecidableEq Y] in
private theorem summable_matrix {W p : X → ℝ} {K : X → Y → ℝ}
    (hp : HasWeightedMass W p) (hK : ∀ x, Summable (fun y => |K x y|))
    (hbound : ∀ x, (∑' y, |K x y|) ≤ W x) :
    Summable (fun z : X × Y => p z.1 * K z.1 z.2) := by
  apply summable_abs_iff.1
  apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).2
  refine ⟨fun x => ((hK x).mul_left |p x|).congr fun y => (abs_mul _ _).symm, ?_⟩
  apply hp.of_nonneg_of_le
  · exact fun x => tsum_nonneg fun y => abs_nonneg _
  · intro x
    simp only [abs_mul, tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg (p x))).trans_eq (mul_comm _ _)

private theorem hasSum_project_hit (φ : X → Y) (a : X) (e : Y) (c : ℝ) :
    HasSum (fun y => hit (φ y) e * (c * hit a y)) (c * hit (φ a) e) := by
  refine (hasSum_ite_eq' a (c * hit (φ a) e)).congr_fun fun y => ?_
  by_cases h : a = y <;> simp [hit, h, mul_comm c]

private theorem project_flux (a : ρ → X → ℝ) (F : ρ → X → X) (φ : X → Y)
    (x : X) (e : Y) :
    HasSum (fun y => hit (φ y) e * eventFlux a F x y)
      (∑ r, a r x * (hit (φ (F r x)) e - hit (φ x) e)) := by
  have hg := hasSum_sum (s := (Finset.univ : Finset ρ)) fun r _ =>
    hasSum_project_hit φ (F r x) e (a r x)
  have hl := hasSum_project_hit φ x e (∑ r, a r x)
  simpa only [eventFlux, eventGain, eventLoss, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_mul] using hg.sub hl

private theorem sum_projected_flux {a : ρ → X → ℝ} (ha : ∀ r x, 0 ≤ a r x)
    (F : ρ → X → X) (φ : X → Y) {W p : X → ℝ} (hp : HasWeightedMass W p)
    (hW : ∀ x, 2 * (∑ r, a r x) ≤ W x) (e : Y) :
    Summable (fun y => hit (φ y) e * ∑' x, p x * eventFlux a F x y) ∧
    (∑' y, hit (φ y) e * ∑' x, p x * eventFlux a F x y) =
      ∑' x, p x * ∑ r, a r x * (hit (φ (F r x)) e - hit (φ x) e) := by
  have hg (x : X) := hasSum_eventGain a F x
  have hl (x : X) := hasSum_mul_hit x (∑ r, a r x)
  have hrow (x : X) : HasSum (fun y => eventGain a F x y + eventLoss a x y)
      (2 * (∑ r, a r x)) := by
    simpa only [two_mul, eventLoss] using (hg x).add (hl x)
  have hdom (x y : X) : |hit (φ y) e * eventFlux a F x y| ≤
      eventGain a F x y + eventLoss a x y := by
    rw [abs_mul, abs_of_nonneg (hit_nonneg _ _), eventFlux]
    calc
      _ ≤ |eventGain a F x y - eventLoss a x y| :=
        mul_le_of_le_one_left (abs_nonneg _) (hit_le_one _ _)
      _ ≤ _ := by
        simpa only [abs_of_nonneg (eventGain_nonneg ha F x y),
          abs_of_nonneg (eventLoss_nonneg ha x y)] using
          (abs_sub (eventGain a F x y) (eventLoss a x y))
  have hrs (x : X) : Summable fun y => |hit (φ y) e * eventFlux a F x y| :=
    (hrow x).summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hdom x)
  have hM := summable_matrix hp hrs fun x =>
    ((hrs x).tsum_le_tsum (hdom x) (hrow x).summable).trans ((hrow x).tsum_eq ▸ hW x)
  have hm : (fun y => ∑' x, p x * (hit (φ y) e * eventFlux a F x y)) =
      (fun y => hit (φ y) e * ∑' x, p x * eventFlux a F x y) := by
    funext y
    rw [← tsum_mul_left]
    exact tsum_congr fun x => mul_left_comm _ _ _
  refine ⟨hm ▸ hM.prod_symm.prod, ?_⟩
  rw [← hm, hM.tsum_comm]
  exact tsum_congr fun x => ((project_flux a F φ x e).mul_left (p x)).tsum_eq

end Transport

section FastUniqueness

variable {X ρ : Type*} [DecidableEq X] [Fintype ρ]
variable {a : ρ → X → ℝ} {F : ρ → X → X}

private theorem tsum_eventLoss (p : X → ℝ) (a : ρ → X → ℝ) (y : X) :
    (∑' x, p x * eventLoss a x y) = p y * ∑ r, a r y := by
  simp [eventLoss, hit, mul_ite]

private theorem summable_gain (ha : ∀ r x, 0 ≤ a r x) {p : X → ℝ}
    (hp : HasWeightedMass (fun x => ∑ r, a r x) p) (y : X) :
    Summable (fun x => p x * eventGain a F x y) :=
  summable_pair (C := 1) hp fun x => by
    simpa only [one_mul, abs_of_nonneg (eventGain_nonneg ha F x y)] using eventGain_le ha F x y

private theorem flux_eq_gain_sub (ha : ∀ r x, 0 ≤ a r x) {p : X → ℝ}
    (hp : HasWeightedMass (fun x => ∑ r, a r x) p) (y : X) :
    (∑' x, p x * eventFlux a F x y) =
      (∑' x, p x * eventGain a F x y) - p y * ∑ r, a r y := by
  have hl : Summable (fun x => p x * eventLoss a x y) := summable_pair (C := 1) hp fun x => by
    simpa only [one_mul, abs_of_nonneg (eventLoss_nonneg ha x y)] using eventLoss_le ha x y
  simp only [eventFlux, mul_sub, (summable_gain (F := F) ha hp y).tsum_sub hl, tsum_eventLoss]

private theorem absolute_gain_balance (ha : ∀ r x, 0 ≤ a r x) {p : X → ℝ}
    (hp : HasWeightedMass (fun x => ∑ r, a r x) p)
    (heq : ∀ y, (∑' x, p x * eventGain a F x y) = p y * ∑ r, a r y) (y : X) :
    (∑' x, |p x| * eventGain a F x y) = |p y| * ∑ r, a r y := by
  let g : X × X → ℝ := fun z => |p z.1| * eventGain a F z.1 z.2
  have hg₀ (z : X × X) : 0 ≤ g z := mul_nonneg (abs_nonneg _) (eventGain_nonneg ha F _ _)
  have hrow (x : X) : HasSum (fun y => g (x, y)) (|p x| * ∑ r, a r x) :=
    (hasSum_eventGain a F x).mul_left _
  have hout : Summable (fun x => |p x| * ∑ r, a r x) := hp.congr fun _ => mul_comm _ _
  have hg : Summable g := (summable_prod_of_nonneg hg₀).2
    ⟨fun x => (hrow x).summable, hout.congr fun x => (hrow x).tsum_eq.symm⟩
  -- The triangle inequality gives nonnegative defects, and conservation makes their sum zero.
  let defect : X → ℝ := fun y => (∑' x, g (x, y)) - |p y| * ∑ r, a r y
  have hd₀ (y : X) : 0 ≤ defect y := by
    apply sub_nonneg.2
    rw [← abs_of_nonneg (Finset.sum_nonneg fun r _ => ha r y), ← abs_mul, ← heq]
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (eventGain_nonneg ha F _ y), g] using
      (norm_tsum_le_tsum_norm ((summable_abs_iff.2 (summable_gain (F := F) ha hp y)).congr fun x =>
        (Real.norm_eq_abs _).symm))
  have hd : Summable defect := hg.prod_symm.prod.sub hout
  have hzero : ∑' y, defect y = 0 := by
    have hin : Summable (fun y => ∑' x, g (x, y)) := hg.prod_symm.prod
    unfold defect
    rw [hin.tsum_sub hout, hg.tsum_comm]
    simp only [(hrow _).tsum_eq, sub_self]
  have hy := hd.le_tsum y (fun z _ => hd₀ z)
  rw [hzero] at hy
  exact sub_eq_zero.mp (le_antisymm hy (hd₀ y))

private theorem zero_before_firing (ha : ∀ r x, 0 ≤ a r x) {p : X → ℝ}
    (hp : HasWeightedMass (fun x => ∑ r, a r x) p)
    (heq : ∀ y, (∑' x, p x * eventGain a F x y) = p y * ∑ r, a r y)
    (x : X) (r : ρ) (hr : 0 < a r x) (hy : p (F r x) = 0) : p x = 0 := by
  have hg : 0 < eventGain a F x (F r x) := by
    have hle := Finset.single_le_sum (s := (Finset.univ : Finset ρ))
      (f := fun j => a j x * hit (F j x) (F r x))
      (fun j _ => mul_nonneg (ha j x) (hit_nonneg _ _)) (Finset.mem_univ r)
    exact hr.trans_le (by simpa [eventGain, hit] using hle)
  have habs : HasWeightedMass (fun x => ∑ r, a r x) (fun x => |p x|) := by
    simpa only [HasWeightedMass, abs_abs] using hp
  have hsum := summable_gain (F := F) ha habs (F r x)
  have hz := absolute_gain_balance ha hp heq (F r x)
  rw [hy, abs_zero, zero_mul] at hz
  have hm := hsum.le_tsum x (fun z _ => mul_nonneg (abs_nonneg _) (eventGain_nonneg ha F z _))
  rw [hz] at hm
  have hm₀ := le_antisymm hm (mul_nonneg (abs_nonneg (p x)) (eventGain_nonneg ha F x _))
  exact abs_eq_zero.1 ((mul_eq_zero.mp hm₀).resolve_right hg.ne')

end FastUniqueness

private noncomputable def fastRate (G : Network N L R) (r : Fin N × Fin 4)
    (z : State N L) : ℝ :=
  G.fastNetwork.propensity (G.fastRates z.1) r z.2

private noncomputable def slowRate (G : Network N L R) (r : Fin R) (z : State N L) : ℝ :=
  if G.source r = z.1 then G.slowNetwork.propensity G.promoterRate r z.2 else 0

private def fastFire (G : Network N L R) (r : Fin N × Fin 4) (z : State N L) : State N L :=
  (z.1, G.fastNetwork.fire r z.2)

private def slowFire (G : Network N L R) (r : Fin R) (z : State N L) : State N L :=
  (G.target r, G.slowNetwork.fire r z.2)

private theorem fastGenerator_eq (z w : State N L) :
    G.fastGenerator z w = eventFlux (fastRate G) (fastFire G) z w := by
  by_cases h : z.1 = w.1 <;>
    simp [Network.fastGenerator, eventFlux, eventGain, eventLoss, fastRate, fastFire, hit, h,
      Prod.ext_iff, mul_sub, Finset.sum_sub_distrib]

private theorem slowGenerator_eq (z w : State N L) :
    G.slowGenerator z w = eventFlux (slowRate G) (slowFire G) z w := by
  unfold Network.slowGenerator eventFlux eventGain eventLoss
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : G.source r = z.1 <;>
    by_cases hw : (G.target r, G.slowNetwork.fire r z.2) = w <;>
      simp [slowRate, slowFire, hit, h, hw, mul_sub]

private theorem slowRate_nonneg (hα : ∀ r, 0 ≤ G.promoterRate r) (r : Fin R) (z : State N L) :
    0 ≤ slowRate G r z := by
  unfold slowRate
  split_ifs
  · exact G.slowNetwork.propensity_nonneg hα r z.2
  · exact le_rfl

private theorem rateWeight_eq (z : State N L) :
    G.rateWeight z = 1 + (∑ r, fastRate G r z) + ∑ r, slowRate G r z := rfl

private noncomputable def averagedRate (G : Network N L R) (d : Fin L) (r : Fin R) : ℝ :=
  G.promoterRate r * if G.binding r then G.multimerMean d (G.transcriptionFactor r) else 1

private noncomputable def slowBlock (G : Network N L R) (z : State N L) (e : Fin L) : ℝ :=
  ∑ r, slowRate G r z * (hit (G.target r) e - hit z.1 e)

private theorem hasSum_slowBlock_row (z : State N L) (e : Fin L) :
    HasSum (fun y => G.slowGenerator z (e, y)) (slowBlock G z e) := by
  have h (r : Fin R) :
      HasSum (fun y : Counts N =>
        slowRate G r z * (hit (slowFire G r z) (e, y) - hit z (e, y)))
        (slowRate G r z * (hit (G.target r) e - hit z.1 e)) := by
    have hi (w : State N L) :
        HasSum (fun y : Counts N => slowRate G r z * hit w (e, y))
          (slowRate G r z * hit w.1 e) := by
      by_cases he : w.1 = e
      · simpa [hit, Prod.ext_iff, he] using hasSum_mul_hit w.2 (slowRate G r z)
      · simp [hit, Prod.ext_iff, he]
    simpa only [mul_sub, slowFire, Prod.fst] using (hi (slowFire G r z)).sub (hi z)
  refine (hasSum_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin R))) => h r).congr_fun fun y => ?_
  simp only [slowGenerator_eq, eventFlux, eventGain, eventLoss, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul]

private theorem hasSum_averaged (d e : Fin L) (hc : ∀ s, 0 ≤ means G d s) :
    HasSum (fun x => G.conditionalLaw d x * slowBlock G (d, x) e)
      (∑ r, if G.source r = d then averagedRate G d r * (hit (G.target r) e - hit d e) else 0) := by
  have hr (r : Fin R) :
      HasSum (fun x => G.conditionalLaw d x *
        (slowRate G r (d, x) * (hit (G.target r) e - hit d e)))
        (if G.source r = d then averagedRate G d r * (hit (G.target r) e - hit d e) else 0) := by
    by_cases he : G.source r = d
    · simpa only [slowRate, Prod.fst, ite_eq_left he, averagedRate, mul_assoc] using
        (hasSum_slow_propensity d r hc).mul_right (hit (G.target r) e - hit d e)
    · simp [slowRate, he]
  simpa only [slowBlock, Finset.mul_sum] using
    (hasSum_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin R))) => hr r)

private theorem reduced_eq (d e : Fin L) (hc : ∀ s, 0 ≤ means G d s) :
    G.reducedGenerator d e =
      ∑ r, if G.source r = d then averagedRate G d r * (hit (G.target r) e - hit d e) else 0 := by
  simp only [Network.reducedGenerator, (hasSum_slowBlock_row _ _).tsum_eq]
  exact (hasSum_averaged d e hc).tsum_eq

private theorem reduced_isRateMatrix (hc : ∀ d s, 0 ≤ means G d s)
    (hα : ∀ r, 0 ≤ G.promoterRate r) :
    ProbabilityTheory.IsRateMatrix G.reducedGenerator := by
  constructor
  · intro d e hde
    rw [reduced_eq d e (hc d)]
    apply Finset.sum_nonneg
    intro r _
    split_ifs with h
    · rw [show hit d e = 0 by simp [hit, hde], sub_zero]
      refine mul_nonneg (mul_nonneg (hα r) ?_) (hit_nonneg _ _)
      split_ifs
      · exact hc d (Sum.inr (G.transcriptionFactor r))
      · exact zero_le_one
    · exact le_rfl
  · intro d
    simp only [fun e => reduced_eq d e (hc d)]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : G.source r = d
    · simp only [hr, ite_true, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simp [hit]
    · simp [hr]

private theorem reaction_gain {S ρ : Type*} [Fintype S] [Fintype ρ]
    [DecidableEq (S → ℕ)] (A : ReactionNetwork S ρ) (κ : ρ → ℝ)
    {p : (S → ℕ) → ℝ} (hκ : ∀ r, 0 ≤ κ r)
    (hp : HasWeightedMass (fun x => ∑ r, A.propensity κ r x) p) (y : S → ℕ) :
    (∑' x, p x * eventGain (A.propensity κ) A.fire x y) =
      ∑ r ∈ Finset.univ.filter (fun r => A.prod r ≤ y),
        p (A.unfire r y) * A.propensity κ r (A.unfire r y) := by
  classical
  have hs (r : ρ) : Summable fun x => p x * (A.propensity κ r x * hit (A.fire r x) y) :=
    summable_pair (C := 1) hp fun x => by
      rw [one_mul, abs_of_nonneg (mul_nonneg (A.propensity_nonneg hκ r x) (hit_nonneg _ _))]
      exact (mul_le_of_le_one_right (A.propensity_nonneg hκ r x) (hit_le_one _ _)).trans
        (Finset.single_le_sum (fun j _ => A.propensity_nonneg hκ j x) (Finset.mem_univ r))
  simp only [eventGain, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun r _ => hs r), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  have ht (x : S → ℕ) : p x * (A.propensity κ r x * hit (A.fire r x) y) =
      if A.prod r ≤ y then
        if x = A.unfire r y then p (A.unfire r y) * A.propensity κ r (A.unfire r y) else 0
      else 0 := by
    by_cases hsrc : A.src r ≤ x
    · have hf := fire_eq_iff A (x := y) hsrc
      by_cases hprod : A.prod r ≤ y <;> by_cases h : x = A.unfire r y <;>
        simp_all [hit]
    · by_cases hprod : A.prod r ≤ y
      · by_cases h : x = A.unfire r y
        · subst x
          simp [hprod, A.propensity_eq_zero_of_not_le hsrc]
        · simp [hprod, h, A.propensity_eq_zero_of_not_le hsrc]
      · simp [hprod, A.propensity_eq_zero_of_not_le hsrc]
  simp only [ht]
  split_ifs with h
  · simp
  · simp

private noncomputable def countMeasure (G : Network N L R) (x : Counts N) : ℕ :=
  ∑ i : Fin N, (x (Sum.inl i) + (G.multimerSize i + 1) * x (Sum.inr i))

private theorem fast_step (hδ : ∀ i, 0 < G.degradation i)
    (hβminus : ∀ i, 0 < G.dissociation i) (d : Fin L) (x : Counts N) (hx : x ≠ 0) :
    ∃ r, 0 < G.fastNetwork.propensity (G.fastRates d) r x ∧
      countMeasure G (G.fastNetwork.fire r x) < countMeasure G x := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, 0 < x s := by
    by_contra! h
    exact hx (funext fun s => Nat.eq_zero_of_le_zero (h s))
  cases s with
  | inl i =>
    refine ⟨(i, 1), ?_, ?_⟩
    · simpa [ReactionNetwork.propensity, Network.fastNetwork, Network.fastRates, prod_desc_single]
        using mul_pos (hδ i) (Nat.cast_pos.mpr hs : 0 < (x (Sum.inl i) : ℝ))
    · unfold countMeasure
      apply Finset.sum_lt_sum
      · intro j _
        by_cases h : j = i
        · subst j
          simp [ReactionNetwork.fire, Network.fastNetwork]
        · have hl : (Sum.inl j : Fin N ⊕ Fin N) ≠ Sum.inl i := fun he => h (Sum.inl.inj he)
          simp [ReactionNetwork.fire, Network.fastNetwork, Pi.single_eq_of_ne hl]
      · refine ⟨i, Finset.mem_univ i, ?_⟩
        simp [ReactionNetwork.fire, Network.fastNetwork]
        omega
  | inr i =>
    refine ⟨(i, 3), ?_, ?_⟩
    · simpa [ReactionNetwork.propensity, Network.fastNetwork, Network.fastRates, prod_desc_single]
        using mul_pos (hβminus i) (Nat.cast_pos.mpr hs : 0 < (x (Sum.inr i) : ℝ))
    · unfold countMeasure
      have hlt : x (Sum.inl i) + G.multimerSize i +
          (G.multimerSize i + 1) * (x (Sum.inr i) - 1) <
          x (Sum.inl i) + (G.multimerSize i + 1) * x (Sum.inr i) := by
        have hsplit : x (Sum.inr i) = x (Sum.inr i) - 1 + 1 := by omega
        conv_rhs => rw [hsplit, Nat.mul_add, Nat.mul_one]
        omega
      apply Finset.sum_lt_sum
      · intro j _
        by_cases h : j = i
        · subst j
          simpa [ReactionNetwork.fire, Network.fastNetwork] using hlt.le
        · have hl : (Sum.inl j : Fin N ⊕ Fin N) ≠ Sum.inl i := fun he => h (Sum.inl.inj he)
          have hr : (Sum.inr j : Fin N ⊕ Fin N) ≠ Sum.inr i := fun he => h (Sum.inr.inj he)
          simp [ReactionNetwork.fire, Network.fastNetwork, Pi.single_eq_of_ne hl,
            Pi.single_eq_of_ne hr]
      · exact ⟨i, Finset.mem_univ i, by
          simpa [ReactionNetwork.fire, Network.fastNetwork] using hlt⟩

private theorem fast_slice_unique (d : Fin L) (hδ : ∀ i, 0 < G.degradation i)
    (hβminus : ∀ i, 0 < G.dissociation i) (hc : ∀ s, 0 ≤ means G d s)
    (hk : ∀ r, 0 ≤ G.fastRates d r) {p : Counts N → ℝ}
    (hp : HasWeightedMass (fun x => ∑ r, G.fastNetwork.propensity (G.fastRates d) r x) p)
    (hz : ∀ y, (∑' x, p x *
      eventFlux (G.fastNetwork.propensity (G.fastRates d)) G.fastNetwork.fire x y) = 0) :
    ∀ x, p x = (∑' y, p y) * G.conditionalLaw d x := by
  classical
  let q := G.conditionalLaw d
  let a := G.fastNetwork.propensity (G.fastRates d)
  let F := G.fastNetwork.fire
  have ha := G.fastNetwork.propensity_nonneg hk
  have hq₀ : ∀ x, 0 ≤ q x := poissonWeight_nonneg hc
  have hq₁ : HasSum q 1 := hasSum_poissonWeight hc
  have hqpos : 0 < q 0 := by
    dsimp [q, Network.conditionalLaw, poissonWeight]
    exact Finset.prod_pos fun s _ => by simp [Real.exp_pos]
  have hq : HasWeightedMass (fun x => ∑ r, a r x) q := by
    have hr (r : Fin N × Fin 4) : Summable fun x => q x * a r x := by
      refine ((hasSum_weight_factorial hc (G.fastNetwork.src r)).summable.mul_left
        (G.fastRates d r)).congr fun x => ?_
      change G.fastRates d r * (q x * _) = q x * _
      unfold a ReactionNetwork.propensity
      ring
    refine (summable_sum fun r (_ : r ∈ (Finset.univ : Finset (Fin N × Fin 4))) =>
      hr r).congr fun x => ?_
    rw [← Finset.mul_sum, abs_of_nonneg (hq₀ x), mul_comm]
  have hpstat (y : Counts N) : (∑' x, p x * eventGain a F x y) = p y * ∑ r, a r y :=
    sub_eq_zero.mp ((flux_eq_gain_sub ha hp y).symm.trans (hz y))
  have hqstat (y : Counts N) : (∑' x, q x * eventGain a F x y) = q y * ∑ r, a r y :=
    (reaction_gain G.fastNetwork (G.fastRates d) hk hq y).trans
      ((isStationaryMasterSolution_poissonWeight G.fastNetwork (fast_balanced hδ hβminus d)) y).symm
  -- The all-zero state has positive Poisson mass even when some means vanish.
  let c := p 0 / q 0
  let f : Counts N → ℝ := fun x => p x - c * q x
  have hf : HasWeightedMass (fun x => ∑ r, a r x) f :=
    weighted_sub (fun x => Finset.sum_nonneg fun r _ => ha r x) hp (weighted_mul hq c)
  have hfstat (y : Counts N) : (∑' x, f x * eventGain a F x y) = f y * ∑ r, a r y := by
    simp only [f, sub_mul, mul_assoc c]
    rw [(summable_gain ha hp y).tsum_sub ((summable_gain ha hq y).mul_left c),
      tsum_mul_left, hpstat, hqstat]
  have hf₀ : f 0 = 0 := by simp [f, c, hqpos.ne']
  have hzero (x : Counts N) : f x = 0 := by
    induction x using (measure (countMeasure G)).wf.induction with
    | h x ih =>
      by_cases hx : x = 0
      · rwa [hx]
      · obtain ⟨r, hr, hlt⟩ := fast_step hδ hβminus d x hx
        exact zero_before_firing ha hf hfstat x r hr (ih (F r x) hlt)
  have hpeq (x : Counts N) : p x = c * q x := sub_eq_zero.mp (hzero x)
  have hsum : (∑' x, p x) = c := by
    rw [tsum_congr hpeq, tsum_mul_left, hq₁.tsum_eq, mul_one]
  rw [hsum]
  exact hpeq

private theorem slowBlock_bound (ha : ∀ r z, 0 ≤ slowRate G r z)
    (z : State N L) (e : Fin L) :
    |slowBlock G z e| ≤ ∑ r, slowRate G r z := by
  unfold slowBlock
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro r _
  rw [abs_mul, abs_of_nonneg (ha r z)]
  apply mul_le_of_le_one_right (ha r z)
  apply abs_le.2
  constructor <;> linarith [hit_nonneg (G.target r) e, hit_le_one (G.target r) e,
    hit_nonneg z.1 e, hit_le_one z.1 e]

private theorem stationary_slowBlock (hfast : ∀ r z, 0 ≤ fastRate G r z)
    (hslow : ∀ r z, 0 ≤ slowRate G r z) {p : State N L → ℝ} {ε : ℝ}
    (hε : ε ≠ 0) (hp : HasWeightedMass G.rateWeight p)
    (hstat : G.IsStationary ε p) (e : Fin L) :
    (∑' z, p z * slowBlock G z e) = 0 := by
  have hp' : HasWeightedMass (fun z => 2 * G.rateWeight z) p :=
    (hp.mul_left 2).congr fun z => (mul_assoc _ _ _).symm
  have hfbound (z : State N L) : 2 * (∑ r, fastRate G r z) ≤ 2 * G.rateWeight z := by
    rw [rateWeight_eq]
    have := Finset.sum_nonneg fun r (_ : r ∈ (Finset.univ : Finset (Fin R))) => hslow r z
    linarith
  have hsbound (z : State N L) : 2 * (∑ r, slowRate G r z) ≤ 2 * G.rateWeight z := by
    rw [rateWeight_eq]
    have := Finset.sum_nonneg fun r
      (_ : r ∈ (Finset.univ : Finset (Fin N × Fin 4))) => hfast r z
    linarith
  obtain ⟨hf, hfzero⟩ := sum_projected_flux hfast (fastFire G) Prod.fst hp' hfbound e
  obtain ⟨hs, hseq⟩ := sum_projected_flux hslow (slowFire G) Prod.fst hp' hsbound e
  have hcols (w : State N L) :
      (∑' z, p z * eventFlux (fastRate G) (fastFire G) z w) +
        ε * (∑' z, p z * eventFlux (slowRate G) (slowFire G) z w) = 0 := by
    have hF := summable_pair (C := 1) hp fun z => by
      rw [one_mul]
      linarith [abs_eventFlux_le hfast (fastFire G) z w, hsbound z, hfbound z]
    have hS := summable_pair (C := 1) hp fun z => by
      rw [one_mul]
      linarith [abs_eventFlux_le hslow (slowFire G) z w, hsbound z]
    rw [← tsum_mul_left, ← hF.tsum_add (hS.mul_left ε)]
    refine ((hstat.2.2 w).congr_fun fun z => ?_).tsum_eq
    simp only [Network.generator, fastGenerator_eq, slowGenerator_eq]
    ring
  -- The fast reactions preserve the promoter, so their projected flux vanishes.
  have heq := hf.tsum_add (hs.mul_left ε)
  simp only [fastFire, sub_self, mul_zero, Finset.sum_const_zero, tsum_zero] at hfzero
  change (∑' y, hit y.1 e * ∑' z, p z * eventFlux (slowRate G) (slowFire G) z y) =
    ∑' z, p z * slowBlock G z e at hseq
  rw [tsum_mul_left, hfzero, zero_add, hseq] at heq
  have hz : (∑' y, (hit y.1 e * (∑' z, p z * eventFlux (fastRate G) (fastFire G) z y) +
      ε * (hit y.1 e * ∑' z, p z * eventFlux (slowRate G) (slowFire G) z y))) = 0 := by
    calc
      _ = ∑' y : State N L, (0 : ℝ) := tsum_congr fun y => by
        rw [mul_left_comm ε, ← mul_add, hcols y, mul_zero]
      _ = 0 := tsum_zero
  exact (mul_eq_zero.mp (heq.symm.trans hz)).resolve_left hε

private theorem slice_flux (d : Fin L) (p : State N L → ℝ) (y : Counts N) :
    (∑' z, p z * G.fastGenerator z (d, y)) =
      ∑' x, p (d, x) * eventFlux (G.fastNetwork.propensity (G.fastRates d))
        G.fastNetwork.fire x y := by
  let j : Counts N → State N L := fun x => (d, x)
  have hj : Function.Injective j := fun _ _ h => congrArg Prod.snd h
  have hsub : Function.support (fun z => p z * G.fastGenerator z (d, y)) ⊆ Set.range j := by
    rintro ⟨e, x⟩ hx
    by_cases h : e = d
    · exact ⟨x, by simp [j, h]⟩
    · exact False.elim (hx (by simp [Network.fastGenerator, h]))
  rw [← hj.tsum_eq hsub]
  apply tsum_congr
  intro x
  simp [j, fastGenerator_eq, eventFlux, eventGain, eventLoss, fastRate, fastFire, hit]

private theorem marginal_eq_pair {p : State N L → ℝ} (hp : Summable p) (x : Fin N → ℕ) :
    proteinMarginal p x =
      ∑' z : State N L, p z * hit (fun i => z.2 (Sum.inl i)) x := by
  classical
  have hs : Summable (fun z : State N L => p z * hit (fun i => z.2 (Sum.inl i)) x) := by
    have hw : HasWeightedMass (fun _ => 1) p := by
      simpa [HasWeightedMass] using summable_abs_iff.2 hp
    exact summable_pair (C := 1) hw fun z => by
      simpa only [abs_of_nonneg (hit_nonneg _ _), one_mul] using hit_le_one
        (fun i => z.2 (Sum.inl i)) x
  rw [hs.tsum_prod, tsum_fintype, proteinMarginal]
  apply Finset.sum_congr rfl
  intro d _
  let j : (Fin N → ℕ) → Counts N := Sum.elim x
  have hj : Function.Injective j := fun u v h => funext fun i => congrFun h (Sum.inr i)
  have he (w : Counts N) (hw : (fun i => w (Sum.inl i)) = x) :
      j (fun i => w (Sum.inr i)) = w := by
    funext s
    cases s with
    | inl i => exact (congrFun hw i).symm
    | inr i => rfl
  have hsub : Function.support (fun w : Counts N =>
      p (d, w) * hit (fun i => w (Sum.inl i)) x) ⊆ Set.range j := by
    intro w hw
    by_cases h : (fun i => w (Sum.inl i)) = x
    · exact ⟨_, he w h⟩
    · exact False.elim (hw (by simp [hit, h]))
  rw [← hj.tsum_eq hsub]
  simp [j, hit]

private theorem fastSlow_limit (haf : ∀ r z, 0 ≤ fastRate G r z)
    (has : ∀ r z, 0 ≤ slowRate G r z)
    {p : ℝ → State N L → ℝ} {p₀ p₁ : State N L → ℝ}
    (h₀ : HasWeightedMass G.rateWeight p₀) (h₁ : HasWeightedMass G.rateWeight p₁)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hstat : ∀ ε ∈ Set.Ioo 0 ε₀, G.IsStationary ε (p ε))
    (hp : ∀ ε ∈ Set.Ioo 0 ε₀, HasWeightedMass G.rateWeight (p ε))
    (hexp : Asymptotics.IsLittleO (𝓝[>] (0 : ℝ))
      (fun ε => G.weightedMass (fun z => p ε z - p₀ z - ε * p₁ z)) (fun ε => ε)) :
    (∀ z, 0 ≤ p₀ z) ∧ HasSum p₀ 1 ∧
    (∀ w, (∑' z, p₀ z * G.fastGenerator z w) = 0) ∧
    (∀ e, (∑' z, p₀ z * slowBlock G z e) = 0) ∧
    Tendsto (fun ε => ∑' z, |p ε z - p₀ z|) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∀ x, Tendsto (fun ε => proteinMarginal (p ε) x) (𝓝[>] (0 : ℝ))
      (𝓝 (proteinMarginal p₀ x))) := by
  classical
  have hf₀ (z : State N L) : 0 ≤ ∑ r, fastRate G r z := Finset.sum_nonneg fun r _ => haf r z
  have hs₀ (z : State N L) : 0 ≤ ∑ r, slowRate G r z := Finset.sum_nonneg fun r _ => has r z
  have hW (z : State N L) : 1 ≤ G.rateWeight z := by
    rw [rateWeight_eq]
    linarith [hf₀ z, hs₀ z]
  have hW₀ (z : State N L) : 0 ≤ G.rateWeight z := (zero_le_one : (0 : ℝ) ≤ 1).trans (hW z)
  have hI : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Set.Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  have hpe := hI.mono fun ε hε => hp ε hε
  have hd := hpe.mono fun _ hε => weighted_sub hW₀ hε h₀
  have hlim := weighted_limit hW₀ h₀ h₁ hpe hexp
  have hpair (k : State N L → ℝ) (hk : ∀ z, |k z| ≤ G.rateWeight z) :=
    tendsto_pair (C := 1) h₀ hpe hd (fun z => by simpa only [one_mul] using hk z) hlim
  have hs {f : State N L → ℝ} (hf : HasWeightedMass G.rateWeight f) : Summable f := by
    simpa only [mul_one] using summable_pair (k := fun _ => 1) (C := 1) hf
      fun z => by simpa only [abs_one, one_mul] using hW z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have hz := hpair (fun w => hit w z) fun w => by
      rw [abs_of_nonneg (hit_nonneg _ _)]
      exact (hit_le_one _ _).trans (hW w)
    simp only [hit, mul_ite, mul_one, mul_zero, tsum_ite_eq] at hz
    exact ge_of_tendsto hz (hI.mono fun ε hε => (hstat ε hε).1 z)
  · have hone := hpair (fun _ => 1) fun z => by simpa only [abs_one] using hW z
    simp only [mul_one] at hone
    have hh : Tendsto (fun ε => ∑' z, p ε z) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      tendsto_const_nhds.congr' (hI.mono fun ε hε => ((hstat ε hε).2.1.tsum_eq).symm)
    exact (tendsto_nhds_unique hone hh) ▸ (hs h₀).hasSum
  · intro w
    have hfbound (z : State N L) : |G.fastGenerator z w| ≤ G.rateWeight z := by
      rw [fastGenerator_eq, rateWeight_eq]
      linarith [abs_eventFlux_le haf (fastFire G) z w, hs₀ z]
    have hsbound (z : State N L) : |G.slowGenerator z w| ≤ G.rateWeight z := by
      rw [slowGenerator_eq, rateWeight_eq]
      linarith [abs_eventFlux_le has (slowFire G) z w, hf₀ z]
    have hf := hpair (G.fastGenerator · w) hfbound
    have hsl := hpair (G.slowGenerator · w) hsbound
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have hsum := hf.add (hid.mul hsl)
    have hzero : Tendsto (fun ε => (∑' z, p ε z * G.fastGenerator z w) +
        ε * ∑' z, p ε z * G.slowGenerator z w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hI] with ε hε
      have hF := summable_pair (C := 1) (hp ε hε) fun z => by
        simpa only [one_mul] using hfbound z
      have hS := summable_pair (C := 1) (hp ε hε) fun z => by
        simpa only [one_mul] using hsbound z
      rw [← tsum_mul_left, ← hF.tsum_add (hS.mul_left ε)]
      have hcol : HasSum (fun z => p ε z * G.fastGenerator z w +
          ε * (p ε z * G.slowGenerator z w)) 0 := by
        refine ((hstat ε hε).2.2 w).congr_fun fun z => ?_
        unfold Network.generator
        ring
      exact hcol.tsum_eq.symm
    exact tendsto_nhds_unique (by simpa only [zero_mul, add_zero] using hsum) hzero
  · intro e
    have hsl := hpair (slowBlock G · e) fun z =>
      (slowBlock_bound has z e).trans (by
        rw [rateWeight_eq]
        linarith [hf₀ z])
    exact tendsto_nhds_unique hsl (tendsto_const_nhds.congr' (hI.mono fun ε hε =>
      (stationary_slowBlock haf has hε.1.ne' (hp ε hε) (hstat ε hε) e).symm))
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact Eventually.of_forall fun _ => tsum_nonneg fun _ => abs_nonneg _
    · filter_upwards [hd] with ε hε
      have ha : Summable fun z => |p ε z - p₀ z| := summable_abs_iff.2 (hs hε)
      exact ha.tsum_le_tsum (fun z => le_mul_of_one_le_left (abs_nonneg _) (hW z)) hε
  · intro x
    have hm := hpair (fun z => hit (fun i => z.2 (Sum.inl i)) x) fun z => by
      rw [abs_of_nonneg (hit_nonneg _ _)]
      exact (hit_le_one _ _).trans (hW z)
    rw [← marginal_eq_pair (hs h₀)] at hm
    exact hm.congr' (hpe.mono fun ε hε => (marginal_eq_pair (hs hε) x).symm)

private theorem mixture_marginal (p : State N L → ℝ) (weights : Fin L → ℝ)
    (hp : ∀ z, p z = weights z.1 * G.conditionalLaw z.1 z.2)
    (hc : ∀ d s, 0 ≤ means G d s) (x : Fin N → ℕ) :
    proteinMarginal p x = ∑ d, weights d * poissonWeight (G.proteinMean d) x := by
  unfold proteinMarginal
  apply Finset.sum_congr rfl
  intro d _
  have h : HasSum (fun u : Fin N → ℕ => p (d, Sum.elim x u))
      (weights d * poissonWeight (G.proteinMean d) x) := by
    have hc' (i : Fin N) : 0 ≤ G.multimerMean d i := hc d (Sum.inr i)
    have hs := (hasSum_poissonWeight hc').mul_left
      (weights d * poissonWeight (G.proteinMean d) x)
    rw [mul_one] at hs
    refine hs.congr_fun fun u => ?_
    rw [hp, conditional_split]
    simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc]
  exact h.tsum_eq

private theorem mixture_stationary (hfast : ∀ r z, 0 ≤ fastRate G r z)
    (hslow : ∀ r z, 0 ≤ slowRate G r z)
    (hc : ∀ d s, 0 ≤ means G d s)
    (hk : ∀ d r, 0 ≤ G.fastRates d r)
    (hδ : ∀ i, 0 < G.degradation i) (hβminus : ∀ i, 0 < G.dissociation i)
    (p : State N L → ℝ) (hp : HasWeightedMass G.rateWeight p)
    (hp₀ : ∀ z, 0 ≤ p z) (hp₁ : HasSum p 1)
    (hf : ∀ w, (∑' z, p z * G.fastGenerator z w) = 0)
    (hs : ∀ e, (∑' z, p z * slowBlock G z e) = 0) :
    ∃ weights : Fin L → ℝ, (∀ d, 0 ≤ weights d) ∧ (∑ d, weights d = 1) ∧
      weights ᵥ* G.reducedGenerator = 0 ∧
      (∀ z, p z = weights z.1 * G.conditionalLaw z.1 z.2) := by
  classical
  let weights : Fin L → ℝ := fun d => ∑' x : Counts N, p (d, x)
  have hF (z : State N L) : (∑ r, fastRate G r z) ≤ G.rateWeight z := by
    rw [rateWeight_eq]
    have := Finset.sum_nonneg fun r (_ : r ∈ (Finset.univ : Finset (Fin R))) => hslow r z
    linarith
  have hS (z : State N L) : (∑ r, slowRate G r z) ≤ G.rateWeight z := by
    rw [rateWeight_eq]
    have := Finset.sum_nonneg fun r
      (_ : r ∈ (Finset.univ : Finset (Fin N × Fin 4))) => hfast r z
    linarith
  have hpeq (z : State N L) : p z = weights z.1 * G.conditionalLaw z.1 z.2 := by
    obtain ⟨d, x⟩ := z
    have hslice : HasWeightedMass (fun x => ∑ r, fastRate G r (d, x))
        (fun x => p (d, x)) := by
      apply (hp.prod_factor d).of_nonneg_of_le
      · exact fun x => mul_nonneg (Finset.sum_nonneg fun r _ => hfast r _) (abs_nonneg _)
      · exact fun x => mul_le_mul_of_nonneg_right (hF (d, x)) (abs_nonneg _)
    exact fast_slice_unique d hδ hβminus (hc d) (hk d) hslice
        (fun y => (slice_flux d p y).symm.trans (hf (d, y))) x
  refine ⟨weights, fun d => tsum_nonneg fun x => hp₀ (d, x), ?_, ?_, hpeq⟩
  · have h := hp₁.summable.tsum_prod
    rw [hp₁.tsum_eq, tsum_fintype] at h
    exact h.symm
  · funext e
    change (∑ d, weights d * G.reducedGenerator d e) = 0
    have hsum := summable_pair (C := 1) hp fun z => by
      rw [one_mul]
      exact (slowBlock_bound hslow z e).trans (hS z)
    have hzero := hs e
    rw [hsum.tsum_prod, tsum_fintype] at hzero
    calc
      _ = ∑ d, ∑' x : Counts N, p (d, x) * slowBlock G (d, x) e := by
        apply Finset.sum_congr rfl
        intro d _
        rw [reduced_eq d e (hc d)]
        have h := (hasSum_averaged d e (hc d)).mul_left (weights d)
        refine (h.congr_fun fun x => ?_).tsum_eq.symm
        rw [hpeq]
        simp only [mul_assoc]
      _ = 0 := hzero

end Helpers

open MathlibExt.Biology.Dynamics.StochasticCRNErgodicity
  (poissonWeight_nonneg hasSum_poissonWeight isStationaryMasterSolution_poissonWeight) in
/-- **Poisson-mixture limit under slow promoter kinetics.** For at least one gene and
nonempty promoter configurations, monomer production is nonnegative, degradation and both
multimerization rates are positive, and multimer sizes are positive integers. Slow reactions
change promoter configuration, bind or release one transcription-factor multimer, and have
nonnegative rates. Zero production is allowed, giving degenerate Poisson components.

Assume a unique stationary CME law for every sufficiently small positive `ε` and the
first-order expansion of Eq. (8). Here that expansion is explicitly interpreted in
rate-weighted ℓ¹: its coefficients and stationary laws have summable rate-weighted absolute
mass, and the remainder is `o(ε)` in that mass. The existence of the expansion is a
hypothesis.

The frozen law is the product of independent monomer and multimer Poisson laws. The joint
stationary law converges in ℓ¹, and its monomer marginal converges pointwise, to the mixture
whose probability weights are stationary for the averaged finite promoter chain. Each
binding reaction averages to `α` times its conditional multimer mean; unbinding averages
to its constant rate. All generators use row rates.

Source: M. A. Al-Radhawi, D. Del Vecchio and E. D. Sontag,
"Multi-modality in gene regulatory networks with slow promoter kinetics",
PLoS Computational Biology 15 (2019), e1006784, Propositions 1–2, Theorem 3,
Corollary 4 and Eqs. (2)–(12), https://doi.org/10.1371/journal.pcbi.1006784. -/
public theorem tendsto_stationary_poissonMixture
    {N L R : ℕ} (hN : 0 < N) (hL : 0 < L) (G : Network N L R)
    (hk : ∀ d i, 0 ≤ G.production d i) (hδ : ∀ i, 0 < G.degradation i)
    (hβ : ∀ i, 0 < G.association i) (hβminus : ∀ i, 0 < G.dissociation i)
    (hn : ∀ i, 0 < G.multimerSize i)
    (hα : ∀ r, 0 ≤ G.promoterRate r) (hchange : ∀ r, G.source r ≠ G.target r)
    (pε : ℝ → State N L → ℝ) (p₀ p₁ : State N L → ℝ)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hstationary : ∀ ε ∈ Set.Ioo 0 ε₀, G.IsStationary ε (pε ε))
    (hunique : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ p, G.IsStationary ε p → p = pε ε)
    (hcoefficients : Summable (fun z => G.rateWeight z * |p₀ z|) ∧
      Summable (fun z => G.rateWeight z * |p₁ z|))
    (hstationary_moments : ∀ ε ∈ Set.Ioo 0 ε₀,
      Summable (fun z => G.rateWeight z * |pε ε z|))
    (hexpansion : Asymptotics.IsLittleO (𝓝[>] (0 : ℝ))
      (fun ε => G.weightedMass (fun z => pε ε z - p₀ z - ε * p₁ z)) (fun ε => ε)) :
    (∀ d, (∀ x, 0 ≤ G.conditionalLaw d x) ∧ HasSum (G.conditionalLaw d) 1 ∧
      IsStationaryMasterSolution G.fastNetwork (G.fastRates d) (G.conditionalLaw d) ∧
      (∀ x, G.conditionalLaw d x =
        poissonWeight (G.proteinMean d) (fun i => x (Sum.inl i)) *
        poissonWeight (G.multimerMean d) (fun i => x (Sum.inr i)))) ∧
    (∀ d i, HasSum (fun x => G.conditionalLaw d x * (x (Sum.inr i) : ℝ))
      (G.multimerMean d i)) ∧
    (∀ d r, HasSum
      (fun x => G.conditionalLaw d x * G.slowNetwork.propensity G.promoterRate r x)
      (G.promoterRate r * if G.binding r then G.multimerMean d (G.transcriptionFactor r) else 1)) ∧
    ProbabilityTheory.IsRateMatrix G.reducedGenerator ∧
    (∀ d e, G.reducedGenerator d e =
      ∑ r, if G.source r = d then
        (G.promoterRate r *
          (if G.binding r then G.multimerMean d (G.transcriptionFactor r) else 1)) *
          ((if G.target r = e then 1 else 0) - if d = e then 1 else 0)
        else 0) ∧
    ∃ weights : Fin L → ℝ,
      (∀ d, 0 ≤ weights d) ∧ (∑ d, weights d = 1) ∧
      weights ᵥ* G.reducedGenerator = 0 ∧
      (∀ z, p₀ z = weights z.1 * G.conditionalLaw z.1 z.2) ∧
      Tendsto (fun ε => ∑' z, |pε ε z - weights z.1 * G.conditionalLaw z.1 z.2|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ x, Tendsto (fun ε => proteinMarginal (pε ε) x) (𝓝[>] (0 : ℝ))
        (𝓝 (∑ d, weights d * poissonWeight (G.proteinMean d) x)))
    := by
  classical
  -- The flux argument also covers empty index types, zero sizes and promoter self-transitions.
  -- It applies to any stationary family with the stated expansion.
  have _ := hN
  have _ := hL
  have _ := hn
  have _ := hchange
  have _ := hunique
  have hc := means_nonneg hk hδ hβ hβminus
  have hr := fastRates_nonneg hk hδ hβ hβminus
  have hf (r : Fin N × Fin 4) (z : State N L) : 0 ≤ fastRate G r z :=
    G.fastNetwork.propensity_nonneg (hr z.1) r z.2
  have hs := slowRate_nonneg hα
  obtain ⟨hp₀, hp₁, hfast, hslow, hjoint, hmarginal⟩ :=
    fastSlow_limit hf hs hcoefficients.1 hcoefficients.2 hε₀ hstationary
      hstationary_moments hexpansion
  obtain ⟨weights, hw₀, hw₁, hwstat, hpeq⟩ :=
    mixture_stationary hf hs hc hr hδ hβminus p₀ hcoefficients.1 hp₀ hp₁ hfast hslow
  refine ⟨?_, fun d i => hasSum_multimer_moment d i (hc d),
    fun d r => hasSum_slow_propensity d r (hc d), reduced_isRateMatrix hc hα,
    fun d e => reduced_eq d e (hc d), weights, hw₀, hw₁, hwstat, hpeq, ?_, ?_⟩
  · intro d
    refine ⟨poissonWeight_nonneg (hc d),
      hasSum_poissonWeight (hc d),
      ?_, conditional_split d⟩
    exact isStationaryMasterSolution_poissonWeight G.fastNetwork (fast_balanced hδ hβminus d)
  · have he (ε : ℝ) : (∑' z, |pε ε z - p₀ z|) =
        ∑' z, |pε ε z - weights z.1 * G.conditionalLaw z.1 z.2| :=
      tsum_congr fun z => congrArg (fun a => |pε ε z - a|) (hpeq z)
    exact hjoint.congr he
  · intro x
    rw [← mixture_marginal p₀ weights hpeq hc]
    exact hmarginal x

end WantedExt.Biology.SlowPromoterPoissonMixtureWanted
