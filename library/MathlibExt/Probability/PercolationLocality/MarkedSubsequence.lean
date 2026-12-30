/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.BallRestriction
public import MathlibExt.Probability.PercolationLocality.ClosedWalkBall
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Constructions

/-! # Subsequential compactness for finite marks on locally converging graphs -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted Filter Topology

private theorem color_subsequence {I A : Type*} [Countable I] [Finite A] (c : ℕ → I → A) :
    ∃ (m : I → A) (s : ℕ → ℕ), StrictMono s ∧ ∀ F : Finset I,
      ∀ᶠ n in atTop, ∀ i ∈ F, c (s n) i = m i := by
  let colorTopology : TopologicalSpace A := ⊥
  let discreteColors : DiscreteTopology A := ⟨rfl⟩
  obtain ⟨m, s, hmono, ht⟩ := CompactSpace.tendsto_subseq c
  refine ⟨m, s, hmono, fun F => ?_⟩
  apply (eventually_all_finset F).2
  intro i _
  exact (tendsto_pi_nhds.mp ht i) (IsOpen.mem_nhds (isOpen_discrete ({m i} : Set A)) rfl)

private theorem increasing_majorant (N : ℕ → ℕ) : ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, N n ≤ f n := by
  let f : ℕ → ℕ := Nat.rec (N 0) fun i a => max (a + 1) (N (i + 1))
  refine ⟨f, strictMono_nat_of_lt_succ (fun i => ?_), ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self (f i)) (le_max_left _ _)
  · intro n
    cases n with
    | zero => exact le_rfl
    | succ i => exact le_max_right _ _

/-- **Finite marks have a local limit along a subsequence.** Fix roots in connected graphs
converging locally to a connected countable locally finite graph. If each ordered pair of
vertices carries a colour from a fixed finite alphabet $A$, some subsequence converges as rooted
marked graphs to a marking of that same limit graph. No invariance of the marks is required.

Source: Local proof for local limits with modular edge labels; see [T. Hutchcroft, *Locality of
the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem exists_marked_subsequence {V : ℕ → Type*} {W A : Type*} [Countable W] [Finite A]
    {Gs : ∀ n, SimpleGraph (V n)} {G : SimpleGraph W} [G.LocallyFinite]
    (hconn : ∀ n, (Gs n).Connected) (hc : G.Connected) (hloc : ConvergesLocally Gs G)
    (base : ∀ n, V n) (o : W) (marks : ∀ n, V n → V n → A) :
    ∃ (m : W → W → A) (s : ℕ → ℕ), StrictMono s ∧ ∀ r : ℕ, ∀ᶠ k in atTop,
      ∃ e : ball (Gs (s k)) (base (s k)) r ≃g ball G o r,
        (e ⟨base (s k), by simp⟩ : W) = o ∧ ∀ x y, marks (s k) x.val y.val = m (e x) (e y) := by
  classical
  choose N hN using hloc
  obtain ⟨j, hj, hjN⟩ := increasing_majorant N
  choose e he using fun r => hN r (j r) (hjN r) (base (j r)) o
  let c (r : ℕ) (xy : W × W) : A :=
    if hx : G.dist o xy.1 ≤ r then if hy : G.dist o xy.2 ≤ r then
      marks (j r) ((e r).symm ⟨xy.1, hx⟩).val ((e r).symm ⟨xy.2, hy⟩).val
    else marks 0 (base 0) (base 0) else marks 0 (base 0) (base 0)
  obtain ⟨m, s, hs, hsC⟩ := color_subsequence c
  refine ⟨fun x y => m (x, y), j ∘ s, hj.comp hs, fun r => ?_⟩
  let B := closedWalkBall G o r
  filter_upwards [hsC (B ×ˢ B), hs.tendsto_atTop (eventually_ge_atTop r)] with k hk hr
  change r ≤ s k at hr
  let b := restrictBallIso (hconn _) hc hr (e (s k)) (he (s k))
  refine ⟨b, he (s k), fun x y => ?_⟩
  let X := e (s k) ⟨x.val, x.property.trans hr⟩
  let Y := e (s k) ⟨y.val, y.property.trans hr⟩
  have memB (z : {v // G.dist o v ≤ r}) : z.val ∈ B := by
    change z.val ∈ (closedWalkBall G o r : Set W)
    rw [coe_closedWalkBall G hc]
    exact z.property
  have hxy : (X.val, Y.val) ∈ B ×ˢ B := Finset.mem_product.mpr ⟨memB (b x), memB (b y)⟩
  have hcol := hk (X.val, Y.val) hxy
  simp only [c, dite_eq_left X.property, dite_eq_left Y.property] at hcol
  change marks (j (s k)) ((e (s k)).symm (e (s k) ⟨x.val, x.property.trans hr⟩)).val
      ((e (s k)).symm (e (s k) ⟨y.val, y.property.trans hr⟩)).val = m (X.val, Y.val) at hcol
  change marks (j (s k)) x.val y.val = m (X.val, Y.val)
  simpa only [RelIso.symm_apply_apply] using hcol

end MathlibExt.Probability.PercolationLocality
