/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Asymmetric
public import MathlibExt.InformationTheory.ConditionalMutualInformation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open InformationTheory Real

private lemma pmf_sum {T : Type*} [Fintype T] (p : PMF T) : ∑ t, (p t).toReal = 1 := by
  have one := p.tsum_coe
  rw [tsum_fintype] at one
  rw [← ENNReal.toReal_sum (fun t _ => PMF.apply_ne_top p t), one, ENNReal.toReal_one]

private lemma entropy_bound {T : Type*} [Fintype T] (p : PMF T) (r : T → ℝ)
    (nn : ∀ t, 0 ≤ r t) (norm : ∑ t, r t ≤ 1) (pos : ∀ t, 0 < (p t).toReal → 0 < r t) :
    shannonEntropy p * log 2 ≤ -(∑ t, (p t).toReal * log (r t)) := by
  have point (t) :
      (p t).toReal * log (r t) - (p t).toReal * log (p t).toReal ≤ r t - (p t).toReal := by
    rcases (ENNReal.toReal_nonneg : 0 ≤ (p t).toReal).eq_or_lt with e | h
    · simp [← e, nn]
    · have lt := log_le_sub_one_of_pos (div_pos (pos t h) h)
      rw [log_div (pos t h).ne' h.ne'] at lt
      have q := mul_le_mul_of_nonneg_right lt h.le
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ h.ne', one_mul] at q
      linarith
  have h := sum_le_sum (s := univ) (fun t _ => point t)
  rw [sum_sub_distrib, sum_sub_distrib, pmf_sum] at h
  rw [shannonEntropy_mul_log_two]; linarith

-- Conditional information of a deterministic observation is bounded by any receiver-dependent
-- code weight of total mass at most one, evaluated at the actual observation.
private lemma code_bound {Ω X Y T : Type*} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype T]
    (p : PMF Ω) (x : Ω → X) (y : Ω → Y) (t : Ω → T) (length : Ω → ℕ)
    (xyinj : Function.Injective fun u => (x u, y u)) (K : Y → T → ℝ) (nn : ∀ v u, 0 ≤ K v u)
    (norm : ∀ v, ∑ u, K v u = 1) (actual : ∀ ω, K (y ω) (t ω) = (1 / 2 : ℝ) ^ length ω) :
    finiteConditionalMutualInformation (p.map fun ω => (x ω, t ω, y ω)) ≤
      ∑ ω, (p ω).toReal * length ω := by
  let Q := p.map (fun ω => (t ω,y ω))
  let v := p.map y
  let ref (z : T × Y) := (v z.2).toReal * K z.2 z.1
  have refnorm : ∑ z, ref z = 1 := by
    rw [Fintype.sum_prod_type_right]; simp only [ref, ← mul_sum, norm, mul_one, pmf_sum]
  have refpos (z) (h : 0 < (Q z).toReal) : 0 < ref z := by
    have hz : z ∈ Q.support := (Q.mem_support_iff z).mpr (fun e => by simp [e] at h)
    obtain ⟨ω,hω,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have m : 0 < (p ω).toReal :=
      ENNReal.toReal_pos ((p.mem_support_iff ω).mp hω) (PMF.apply_ne_top _ _)
    dsimp [ref]; rw [actual]
    exact mul_pos (m.trans_le (toReal_le_map_apply p y ω)) (by positivity)
  have e := entropy_bound Q ref (fun z => mul_nonneg ENNReal.toReal_nonneg (nn _ _))
    refnorm.le refpos
  rw [← sum_toReal_mul_comp p (fun ω => (t ω,y ω)) (fun z => log (ref z))] at e
  have point (ω) : (p ω).toReal * log (ref (t ω,y ω)) =
      (p ω).toReal * log (v (y ω)).toReal - ((p ω).toReal * length ω) * log 2 := by
    rcases (ENNReal.toReal_nonneg : 0 ≤ (p ω).toReal).eq_or_lt with z | h
    · simp [← z]
    · have h' := h.trans_le (toReal_le_map_apply p y ω)
      dsimp [ref]
      rw [actual, log_mul h'.ne' (by positivity), log_pow, log_div (by norm_num) (by norm_num),
        log_one]; ring
  simp_rw [point] at e
  rw [sum_sub_distrib, ← sum_mul] at e
  have ly := sum_mul_log_map p y
  change (∑ ω, (p ω).toReal * log (v (y ω)).toReal) = _ at ly
  rw [ly] at e
  have inj : Function.Injective (fun ω => (x ω,t ω,y ω)) := fun u w h =>
    xyinj (congrArg (fun z : X × T × Y => (z.1,z.2.2)) h)
  rw [finiteConditionalMutualInformation_eq]; simp only [PMF.map_comp, Function.comp_def]
  rw [shannonEntropy_map_of_injective _ _ xyinj, shannonEntropy_map_of_injective _ _ inj]
  change shannonEntropy p + shannonEntropy Q - shannonEntropy p - shannonEntropy v ≤ _
  apply (mul_le_mul_iff_left₀ (log_pos one_lt_two)).mp
  linarith

private def simulate {X Y : Type*} (a : (X → Bool) → Bool → ℝ) (b : (Y → Bool) → Bool → ℝ) :
    Protocol X Y → List Bool → ℝ
  | .output _, l => if l = [] then 1 else 0
  | .alice _ _ _, [] | .bob _ _ _, [] => 0
  | .alice f L R, h::s => a f h * simulate a b (if h then R else L) s
  | .bob f L R, h::s => b f h * simulate a b (if h then R else L) s

private lemma sim_nonneg {X Y : Type*} {a : (X → Bool) → Bool → ℝ} {b : (Y → Bool) → Bool → ℝ}
    (ha : ∀ f h, 0 ≤ a f h) (hb : ∀ f h, 0 ≤ b f h) (p : Protocol X Y) (s) :
    0 ≤ simulate a b p s := by
  induction p generalizing s with
  | output v => cases s <;> simp [simulate]
  | alice f L R hl hr => cases s with
    | nil => exact le_rfl
    | cons c s => cases c
                  · exact mul_nonneg (ha f false) (hl _)
                  · exact mul_nonneg (ha f true) (hr _)
  | bob f L R hl hr => cases s with
    | nil => exact le_rfl
    | cons c s => cases c
                  · exact mul_nonneg (hb f false) (hl _)
                  · exact mul_nonneg (hb f true) (hr _)

private lemma sim_total {X Y : Type*} {a : (X → Bool) → Bool → ℝ} {b : (Y → Bool) → Bool → ℝ}
    (ha : ∀ f, a f false + a f true = 1) (hb : ∀ f, b f false + b f true = 1) (p : Protocol X Y) :
    ∑ s ∈ p.leaves, simulate a b p s = 1 := by
  have dis (L R : Protocol X Y) : Disjoint
      (L.leaves.map ⟨List.cons false,List.cons_injective⟩)
      (R.leaves.map ⟨List.cons true,List.cons_injective⟩) := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨v,_,rfl⟩ := mem_map.mp hs
    obtain ⟨w,_,h⟩ := mem_map.mp ht
    change true :: w = false :: v at h
    exact Bool.noConfusion (List.cons.inj h).1
  induction p with
  | output v => simp [Protocol.leaves,simulate]
  | alice f L R hl hr | bob f L R hl hr =>
    simp only [Protocol.leaves, sum_union (dis L R), sum_map, Function.Embedding.coeFn_mk,
      simulate, Bool.false_eq_true, ite_false, ite_true, ← mul_sum, hl,hr,mul_one]
    first | exact ha f | exact hb f

private noncomputable def fair {U : Type*} (_ : U → Bool) (_ : Bool) : ℝ := 1 / 2
private def known {U : Type*} (u : U) (f : U → Bool) (h : Bool) : ℝ := if f u = h then 1 else 0

private lemma sim_actual {X Y : Type*} (p : Protocol X Y) (x : X) (y : Y) :
    simulate fair (known y) p (p.transcript x y) = (1 / 2 : ℝ) ^ (p.bitsSent x y).1 ∧
    simulate (known x) fair p (p.transcript x y) = (1 / 2 : ℝ) ^ (p.bitsSent x y).2 := by
  induction p with
  | output v => simp [Protocol.transcript, Protocol.bitsSent,simulate]
  | alice f L R hl hr => cases h : f x <;>
      simp [Protocol.transcript, Protocol.bitsSent, h, simulate, known, fair, hl, hr, pow_succ,
        mul_comm]
  | bob f L R hl hr => cases h : f y <;>
      simp [Protocol.transcript, Protocol.bitsSent, h, simulate, known, fair, hl, hr, pow_succ,
        mul_comm]

private lemma fk {U : Type*} (f : U → Bool) : fair f false + fair f true = 1 := by norm_num [fair]
private lemma kk {U : Type*} (u : U) (f : U → Bool) : known u f false + known u f true = 1 := by
    cases h : f u <;> simp [known,h]
private lemma fnn {U : Type*} (f : U → Bool) (h) : 0 ≤ fair f h := by norm_num [fair]
private lemma knn {U : Type*} (u : U) (f : U → Bool) (h) : 0 ≤ known u f h := by
  dsimp [known]; split <;> norm_num

/-- **Directional information cost of a deterministic protocol.** Under any finite joint law of
inputs $X,Y$, let $M$ be the transcript. Then $I(X;M\mid Y)$ is at most Alice's expected number
of communicated bits, and $I(Y;M\mid X)$ is at most Bob's. Information is in bits and the two
expected lengths refer to the actual runs, not the maximum depth.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity and Applications*](https://doi.org/10.1017/9781108671644).
M. M. Prabhakaran and V. M. Prabhakaran,
[*Tension Bounds for Information Complexity*](https://arxiv.org/abs/1408.6285v1), §2, p. 5,
and §4, Lemma 1, p. 8, bound each directional information cost by the expected communication
in that direction. The deterministic finite-law case is proved here. -/
theorem information_le_expected_bits {X Y : Type*} [Fintype X] [Fintype Y]
    (P : Protocol X Y) (μ : PMF (X × Y)) :
    let M := fun z : X × Y => (⟨P.transcript z.1 z.2, P.transcript_mem_leaves z.1 z.2⟩ : P.leaves)
    finiteConditionalMutualInformation (μ.map fun z => (z.1,M z,z.2)) ≤
      ∑ z, (μ z).toReal * (P.bitsSent z.1 z.2).1 ∧
    finiteConditionalMutualInformation (μ.map fun z => (z.2,M z,z.1)) ≤
      ∑ z, (μ z).toReal * (P.bitsSent z.1 z.2).2 := by
  classical
  intro M
  constructor
  · exact code_bound μ Prod.fst Prod.snd M _ (fun _ _ h => h)
      (fun y t => simulate fair (known y) P t.val) (fun y t => sim_nonneg fnn (knn y) P _)
      (fun y => by rw [sum_coe_sort]; exact sim_total fk (kk y) P)
      (fun z => (sim_actual P z.1 z.2).1)
  · exact code_bound μ Prod.snd Prod.fst M _ Prod.swap_injective
      (fun x t => simulate (known x) fair P t.val) (fun x t => sim_nonneg (knn x) fnn P _)
      (fun x => by rw [sum_coe_sort]; exact sim_total (kk x) fk P)
      (fun z => (sim_actual P z.1 z.2).2)

end MathlibExt.Computability.CommunicationComplexity
