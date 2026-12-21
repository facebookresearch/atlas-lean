/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.AdmixtureGraph
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit

/-!
# Repeated pulses of donor ancestry

The distinguished edge is the one from the oldest donor node to the root, not an edge
chosen separately for each pulse. The limit concerns just its weight; it does not specify
branch lengths, genealogies or a limit of the drift model. The upward ranks are 0 at the
root, `2 * i + 1` at donor `i` and `2 * i + 2` at recipient `i`: every parent has lower rank.

## References

For background only: [B. M. Peter, *Publications* (selected-paper note on
*Admixture, Population Structure, and F-Statistics*)][peterAdmixtureNote].
The repeated-pulse construction and the limit are derived here.
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.Biology.PopulationGenetics.RepeatedPulses

local notation "Nodes" t:max => Option (Fin (t + 1) ⊕ Fin (t + 1))

/-- **Admixture graph of repeated pulses.** For $t\in\mathbb N$ and $m\in[0,1]$, the nodes
are the root $R$ and distinct recipients $A_i$ and donors $B_i$ for $0\le i\le t$.
The root has no parent. Both $A_0$ and $B_0$ have sole parent $R$ with proportion one.
For $1\le i\le t$, the sole parent of $B_i$ is $B_{i-1}$ with proportion one, and the
parents of $A_i$ are $A_{i-1}$ and $B_i$ with proportions $1-m$ and $m$, respectively.
Both parents remain listed at either endpoint of $[0,1]$. All other proportions are zero. -/
noncomputable def pulseGraph (t : ℕ) (m : Set.Icc (0 : ℝ) 1) : AdmixtureGraph (Nodes t) :=
  let A : Fin (t + 1) → Nodes t := fun i => some (.inl i)
  let B : Fin (t + 1) → Nodes t := fun i => some (.inr i)
  let par : Nodes t → Finset (Nodes t)
    | none => ∅
    | some (.inl i) => Fin.cases {none} (fun j => {A j.castSucc, B j.succ}) i
    | some (.inr i) => Fin.cases {none} (fun j => {B j.castSucc}) i
  let prop : Nodes t → Nodes t → ℝ
    | none, _ => 0
    | some (.inl i), y => Fin.cases (if y = none then 1 else 0)
        (fun j => if y = A j.castSucc then 1 - m.val else if y = B j.succ then m.val else 0) i
    | some (.inr i), y => Fin.cases (if y = none then 1 else 0)
        (fun j => if y = B j.castSucc then 1 else 0) i
  let rank : Nodes t → ℕ
    | none => 0
    | some (.inl i) => 2 * i.val + 2
    | some (.inr i) => 2 * i.val + 1
  { root := none
    parents := par
    prop := prop
    parents_root := rfl
    card_parents := by
      rintro (_ | (i | i)) hx
      · exact (hx rfl).elim
      · cases i using Fin.cases <;> simp [par, A, B]
      · cases i using Fin.cases <;> simp [par]
    prop_nonneg := by
      rintro (_ | (i | i)) y
      · exact le_rfl
      · cases i using Fin.cases <;> simp only [prop, Fin.cases_zero, Fin.cases_succ] <;>
          split_ifs <;> simp [m.property.1, m.property.2]
      · cases i using Fin.cases <;> simp only [prop, Fin.cases_zero, Fin.cases_succ] <;>
          split_ifs <;> simp
    prop_eq_zero := by
      rintro (_ | (i | i)) y hy
      · rfl
      · cases i using Fin.cases <;> simp [par] at hy <;> simp_all [prop]
      · cases i using Fin.cases <;> simp [par] at hy <;> simp_all [prop]
    sum_prop := by
      rintro (_ | (i | i)) hx
      · exact (hx rfl).elim
      · cases i using Fin.cases <;> simp [par, prop, A, B]
      · cases i using Fin.cases <;> simp [par, prop]
    wf := by
      refine Subrelation.wf (r := fun y x => rank y < rank x) ?_ (measure rank).wf
      rintro y (_ | (i | i)) h
      · simp [par] at h
      · cases i using Fin.cases with
        | zero => simp [par] at h; subst y; simp [rank]
        | succ j =>
          simp only [par, Fin.cases_succ, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> simp [rank, A, B]
      · cases i using Fin.cases <;> simp [par] at h <;> subst y <;> simp [rank, B] }

/-- **Donor-edge weight after repeated pulses.** For $t\in\mathbb N$ and $m\in[0,1]$,
$w_t(m)$ is the lineage weight from the terminal recipient $A_t$ of the edge $(B_0,R)$
in the repeated-pulse graph, in child-to-parent order. -/
noncomputable def donorWeight (t : ℕ) (m : Set.Icc (0 : ℝ) 1) : ℝ :=
  (pulseGraph t m).weight (some (.inl (Fin.last t)))
    ⟨(some (.inr 0), none), by simp [pulseGraph]⟩

/-- **Exact donor ancestry and its constant-rate limit.** For every $t\in\mathbb N$ and
$m\in[0,1]$, $w_t(m)$ equals the probability of visiting $B_0$ from $A_t$ and equals
$1-(1-m)^t$, including $w_0(m)=0$. For every real $\mu,s\ge 0$ there is a proportion
$p\in[0,1]$ with $p=1-e^{-\mu s}$ and $w_1(p)=p$ such that, along integers $K>\mu$,
$w_{\lfloor Ks\rfloor}(\mu/K)$ tends to $p$ as $K$ tends to infinity. -/
theorem donorWeight_eq_and_tendsto :
    (∀ (t : ℕ) (m : Set.Icc (0 : ℝ) 1),
      donorWeight t m = (pulseGraph t m).visit (some (.inl (Fin.last t))) (some (.inr 0)) ∧
      donorWeight t m = 1 - (1 - m.val) ^ t) ∧
    ∀ (μ s : ℝ) (hμ : 0 ≤ μ), 0 ≤ s →
      ∃ p : Set.Icc (0 : ℝ) 1, p.val = 1 - Real.exp (-μ * s) ∧ donorWeight 1 p = p.val ∧
        Tendsto (fun K : {n : ℕ // μ < (n : ℝ)} =>
          donorWeight ⌊(K.val : ℝ) * s⌋₊
            ⟨μ / K.val, div_nonneg hμ (Nat.cast_nonneg _),
              (div_le_one (hμ.trans_lt K.property)).mpr K.property.le⟩) atTop (𝓝 p.val) := by
  have hw : ∀ (t : ℕ) (m : Set.Icc (0 : ℝ) 1),
      donorWeight t m = (pulseGraph t m).visit (some (.inl (Fin.last t))) (some (.inr 0)) ∧
      donorWeight t m = 1 - (1 - m.val) ^ t := by
    intro t m
    let G := pulseGraph t m
    let A : Fin (t + 1) → Nodes t := fun i => some (.inl i)
    let B : Fin (t + 1) → Nodes t := fun i => some (.inr i)
    have he : donorWeight t m = G.visit (A (Fin.last t)) (B 0) := by
      change G.visit (A (Fin.last t)) (B 0) * G.prop (B 0) none = _
      rw [show G.prop (B 0) none = 1 by simp [G, B, pulseGraph], mul_one]
    -- Once the lineage enters the donor chain it must visit its oldest node.
    have hb (i : Fin (t + 1)) : G.visit (B i) (B 0) = 1 := by
      induction i using Fin.induction with
      | zero => exact G.visit_self _
      | succ j ih =>
        rw [G.visit_eq, ite_eq_right (show B j.succ ≠ B 0 by simp [B]),
          show G.parents (B j.succ) = {B j.castSucc} by simp [G, B, pulseGraph],
          Finset.sum_singleton, ih, mul_one]
        simp [G, pulseGraph, B]
    -- Keep the target B₀ fixed as the starting recipient advances through the graph.
    have ha (i : Fin (t + 1)) : G.visit (A i) (B 0) = 1 - (1 - m.val) ^ i.val := by
      induction i using Fin.induction with
      | zero =>
        have hr : G.visit none (B 0) = 0 := G.visit_eq_zero_of_mem_parents
          (by simp [G, B, pulseGraph])
        rw [G.visit_eq, ite_eq_right (show A 0 ≠ B 0 by simp [A, B]),
          show G.parents (A 0) = {none} by simp [G, A, pulseGraph], Finset.sum_singleton, hr]
        simp
      | succ j ih =>
        rw [G.visit_eq, ite_eq_right (show A j.succ ≠ B 0 by simp [A, B]),
          show G.parents (A j.succ) = {A j.castSucc, B j.succ} by simp [G, pulseGraph, A, B],
          Finset.sum_pair (by simp [A, B]), ih, hb,
          show G.prop (A j.succ) (A j.castSucc) = 1 - m.val by simp [G, pulseGraph, A],
          show G.prop (A j.succ) (B j.succ) = m.val by simp [G, pulseGraph, A, B]]
        simp only [Fin.val_castSucc, Fin.val_succ, pow_succ]
        ring
    exact ⟨he, he.trans (ha (Fin.last t))⟩
  refine ⟨hw, ?_⟩
  intro μ s hμ hs
  have hsign := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) hs
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 - Real.exp (-μ * s),
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr hsign), sub_le_self _ (Real.exp_pos _).le⟩
  refine ⟨p, rfl, by rw [(hw 1 p).2, pow_one, sub_sub_cancel], ?_⟩
  have hf : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    (tendsto_nat_floor_mul_div_atTop hs).comp tendsto_natCast_atTop_atTop
  have hpow := NormedSpace.tendsto_one_add_inv_smul_pow (Y := fun _ => -μ)
    (m := fun n => ⌊s * n⌋₊) tendsto_const_nhds hf
  have hp : Tendsto (fun n : ℕ => (1 - μ / (n : ℝ)) ^ ⌊(n : ℝ) * s⌋₊) atTop
      (𝓝 (Real.exp (-μ * s))) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul, inv_mul_eq_div, neg_div, sub_eq_add_neg,
      mul_comm s] using hpow
  -- Restrict the scalar limit to the cofinal set of admissible graph indices.
  have hk : Tendsto (fun K : {n : ℕ // μ < (n : ℝ)} => K.val) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt μ
    let k : {n : ℕ // μ < (n : ℝ)} := ⟨max n b, hn.trans_le (Nat.cast_le.mpr (le_max_left _ _))⟩
    exact (eventually_ge_atTop k).mono fun _ h => le_trans (le_max_right n b) h
  exact (tendsto_const_nhds.sub (hp.comp hk)).congr fun K => ((hw _ _).2).symm

end MathlibExt.Biology.PopulationGenetics.RepeatedPulses
