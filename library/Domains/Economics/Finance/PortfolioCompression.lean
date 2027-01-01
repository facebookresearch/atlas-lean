/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.PaymentEquilibrium
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Portfolio compression in a payment network

Rows list debts and columns list claims. Compression lowers both totals by the same amount.
-/

@[expose] public section

noncomputable section

namespace Domains.Economics.Finance.FinancialNetwork.PortfolioCompression

open Finset
open scoped NNReal

/-- A nominal liabilities matrix with nonnegative entries and no self-debt. -/
structure Network (ι : Type*) where
  /-- Amount owed by the first institution to the second. -/
  X : ι → ι → ℝ
  /-- No institution owes itself. -/
  diag : ∀ i, X i i = 0
  /-- Nominal debts are nonnegative. -/
  nonneg : ∀ i j, 0 ≤ X i j

variable {ι : Type*}

/-- The directed edges of the liabilities network are precisely its positive entries. -/
def Network.edges (N : Network ι) : Set (ι × ι) := {e | 0 < N.X e.1 e.2}

/-- A conservative compression cycle visits distinct institutions along positive liabilities,
including the edge from the last institution back to the first. -/
structure Cycle (N : Network ι) (n : ℕ) [NeZero n] where
  /-- Distinct institutions in cyclic order. -/
  node : Fin n ↪ ι
  /-- Every successor pair is an edge. -/
  link : ∀ t, (node t, node (finRotate n t)) ∈ N.edges

/-- Scaling by the nonnegative price `V` gives payment obligations.
Scaling by the nonnegative margin rate `J` gives the matrix of initial margins. -/
def Network.scale (N : Network ι) (rate : ℝ≥0) : Network ι where
  X i j := rate * N.X i j
  diag i := by rw [N.diag, mul_zero]
  nonneg i j := mul_nonneg rate.coe_nonneg (N.nonneg i j)

variable [Fintype ι]

/-- Total obligations of a debtor, the sum of its row. -/
def Network.debt (N : Network ι) (i : ι) := ∑ j, N.X i j

/-- Total claims of a creditor, the sum of its column. -/
def Network.claims (N : Network ι) (i : ι) := ∑ j, N.X j i

/-- A row sum agrees with `totalObligation` at zero outside debt. -/
theorem Network.debt_eq [DecidableEq ι] (N : Network ι) (i : ι) :
    N.debt i = totalObligation 0 N.X i := by
  simp [debt, totalObligation, sum_erase_eq_sub (mem_univ i), N.diag]

/-- Column sums agree with `interbankLiabilities` since the diagonal vanishes. -/
theorem Network.claims_eq [DecidableEq ι] (N : Network ι) (i : ι) :
    N.claims i = interbankLiabilities N.X i := by
  simp [claims, interbankLiabilities, sum_erase_eq_sub (mem_univ i), N.diag]

/-- A valuation with `k ≥ 0` takes values in the unit interval and pays in full from `1 + k`.
Its restriction below that threshold is nondecreasing and right-continuous. -/
structure Valuation where
  /-- Default threshold as a multiple of debt. -/
  k : ℝ
  /-- The threshold multiple is nonnegative. -/
  nonneg : 0 ≤ k
  /-- Fraction of obligations paid as a function of assets divided by obligations. -/
  value : ℝ → ℝ
  /-- Payments range from zero to full payment. -/
  bounds : ∀ y, value y ∈ Set.Icc (0 : ℝ) 1
  /-- Full payment includes equality at the threshold. -/
  full : ∀ y, 1 + k ≤ y → value y = 1
  /-- Monotonicity of the lower branch. -/
  mono : MonotoneOn value (Set.Iio (1 + k))
  /-- Right continuity at every point of the lower branch. -/
  right : ∀ y < 1 + k, ContinuousWithinAt value (Set.Ici y) y

/-- The zero-threshold valuation clipping the asset ratio to the unit interval. -/
def clipped : Valuation where
  k := 0
  nonneg := le_rfl
  value y := min 1 (max y 0)
  bounds y := ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩
  full y h := min_eq_left ((show 1 ≤ y by simpa using h).trans (le_max_left _ _))
  mono _ _ _ _ h := min_le_min le_rfl (max_le_max h le_rfl)
  right _ _ := (continuous_const.min (continuous_id.max continuous_const)).continuousWithinAt

/-- For debt d ≥ 0, the zero-threshold valuation `clipped` gives payment min d (max (e + d) 0). -/
theorem clipped_payment (e d : ℝ) (hd : 0 ≤ d) :
    d * clipped.value ((e + d) / d) = min d (max (e + d) 0) := by
  rcases hd.eq_or_lt with rfl | h
  · exact (zero_mul _).trans (min_eq_left (le_max_right _ _)).symm
  · change d * min 1 (max ((e + d) / d) 0) = _
    rw [mul_min_of_nonneg _ _ h.le, mul_max_of_nonneg _ _ h.le, mul_one, mul_zero,
      mul_div_cancel₀ _ h.ne']

/-- A payment system consists of obligations and nonnegative liquidity buffers. -/
structure System (ι : Type*) where
  /-- Payment obligations. -/
  L : Network ι
  /-- Liquidity available at each node. -/
  b : ι → ℝ≥0

namespace System

variable (P : System ι)

/-- Equity update using only institutions with strictly positive debt as payers. -/
def phi (v : Valuation) (E : ι → ℝ) (i : ι) : ℝ :=
  P.b i + (∑ j with 0 < P.L.debt j,
    P.L.X j i * v.value ((E j + P.L.debt j) / P.L.debt j)) - P.L.debt i

/-- A re-evaluated equity is a fixed point between the no-payment and full-payment
bounds on each institution's assets less its obligations. -/
def IsEquity (v : Valuation) (E : ι → ℝ) : Prop :=
  (∀ i, E i ∈ Set.Icc ((P.b i : ℝ) - P.L.debt i)
    (P.b i + P.L.claims i - P.L.debt i)) ∧ P.phi v E = E

/-- At the zero-threshold clipped valuation, the total payments from any re-evaluated
equity form an Eisenberg–Noe clearing vector with the buffers as outside assets,
zero outside obligations and zero shocks. -/
theorem isClearingVector [DecidableEq ι] {E : ι → ℝ} (h : P.IsEquity clipped E) :
    IsClearingVector (fun i => P.b i) 0 0 P.L.X
      (fun i => min (P.L.debt i) (max (E i + P.L.debt i) 0)) := by
  have hd (j : ι) : 0 ≤ P.L.debt j := sum_nonneg fun i _ => P.L.nonneg j i
  intro i
  refine ⟨le_min (hd i) (le_max_right _ _), ?_⟩
  rw [← P.L.debt_eq, Pi.zero_apply, sub_zero]
  apply congrArg (min (P.L.debt i))
  apply congrArg (fun y : ℝ => max y 0)
  have he := congrFun h.2 i
  unfold phi at he
  rw [← sub_eq_iff_eq_add.mp he, sum_filter]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  rw [relativeLiability, ← P.L.debt_eq, ← clipped_payment _ _ (hd j)]
  by_cases hji : j = i
  · subst j; simp [P.L.diag]
  rw [ite_eq_right hji]
  rcases (hd j).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [ite_eq_left hp, ← mul_assoc, div_mul_cancel₀ _ hp.ne']

/-- Greatest re-evaluated equities in the componentwise order. -/
def Greatest (v : Valuation) := {E // IsGreatest {e | P.IsEquity v e} E}

variable {P} {Q : System ι} {v : Valuation}

/-- A node defaults strictly below the threshold times its own total obligations. -/
def Greatest.defaults (g : P.Greatest v) : Set ι := {i | g.val i < v.k * P.L.debt i}

/-- Compression reduces systemic risk if each default after compression was already
a default before it, using the greatest equities in the two systems. -/
def ReducesRisk (before : P.Greatest v) (after : Q.Greatest v) : Prop :=
  after.defaults ⊆ before.defaults

/-- Compression is harmful if an institution defaults only after compression. -/
def Harmful (before : P.Greatest v) (after : Q.Greatest v) : Prop :=
  ∃ i ∈ after.defaults, i ∉ before.defaults

/-- By `Set.not_subset`, compression is harmful exactly when it fails to reduce risk. -/
theorem harmful_iff (before : P.Greatest v) (after : Q.Greatest v) :
    Harmful before after ↔ ¬ ReducesRisk before after := Set.not_subset.symm

end System

/-- Obligations at price `V` with the original liquidity buffers. -/
def Network.payments (N : Network ι) (V : ℝ≥0) (b : ι → ℝ≥0) : System ι := ⟨N.scale V, b⟩

namespace Cycle

variable {N : Network ι} {n : ℕ} [NeZero n] (C : Cycle N n)

/-- An edge runs from a cycle node to its cyclic successor. -/
def HasEdge (i j : ι) : Prop := ∃ t, C.node t = i ∧ C.node (finRotate n t) = j

/-- The smallest liability on the cycle. -/
def capacity : ℝ := univ.inf' univ_nonempty fun t => N.X (C.node t) (C.node (finRotate n t))

omit [Fintype ι] in
/-- The minimum liability is positive by `Finset.lt_inf'_iff` and the positive cycle edges. -/
theorem capacity_pos : 0 < C.capacity := by
  rw [capacity, lt_inf'_iff]
  exact fun t _ => C.link t

omit [Fintype ι] in
/-- Each institution on the cycle has exactly one outgoing and one incoming cycle edge. -/
theorem unique_edges {i : ι} (hi : i ∈ Set.range C.node) :
    (∃! j, C.HasEdge i j) ∧ (∃! j, C.HasEdge j i) := by
  obtain ⟨t, rfl⟩ := hi
  constructor
  · refine ⟨_, ⟨t, rfl, rfl⟩, ?_⟩
    rintro _ ⟨s, h, rfl⟩
    rw [C.node.injective h]
  · refine ⟨_, ⟨(finRotate n).symm t, rfl, by simp⟩, ?_⟩
    rintro _ ⟨s, rfl, h⟩
    rw [← C.node.injective h, Equiv.symm_apply_apply]

variable (μ : Set.Ioc 0 C.capacity)

open Classical in
/-- Subtract the positive amount `μ` on every cycle edge, up to and including the capacity.
All other entries stay fixed. The result still has zero diagonal and nonnegative entries. -/
def compressed : Network ι where
  X i j := N.X i j - if C.HasEdge i j then μ.val else 0
  diag i := by
    have h : ¬ C.HasEdge i i := by
      rintro ⟨t, ht, ht'⟩
      have hpos : 0 < N.X (C.node t) (C.node (finRotate n t)) := C.link t
      rw [ht, ht', N.diag] at hpos
      exact lt_irrefl _ hpos
    rw [ite_eq_right h, N.diag, sub_zero]
  nonneg i j := by
    apply sub_nonneg.mpr
    split
    · next h =>
      obtain ⟨t, rfl, rfl⟩ := h
      exact μ.property.2.trans (inf'_le _ (mem_univ t))
    · exact N.nonneg i j

open Classical in
/-- The common drop in claims and debts is `μ` on the cycle and zero elsewhere. -/
def dropAt (i : ι) : ℝ := if i ∈ Set.range C.node then μ.val else 0

open Classical in
private lemma sum_drop (i : ι) (p : ι → Prop)
    (onCycle : i ∈ Set.range C.node → ∃! j, p j)
    (endpoint : ∀ j, p j → i ∈ Set.range C.node) :
    (∑ j, if p j then μ.val else 0) = C.dropAt μ i := by
  unfold dropAt
  split
  · next h =>
    obtain ⟨j, hj, unique⟩ := onCycle h
    rw [sum_eq_single j, ite_eq_left hj]
    · exact fun a _ hne => ite_eq_right fun ha => hne (unique a ha)
    · simp
  · next h => exact sum_eq_zero fun j _ => ite_eq_right fun hj => h (endpoint j hj)

/-- Every institution on the cycle loses `μ` in both claims and liabilities, while both
sums stay unchanged off the cycle. Each net position is preserved.

Source: L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”,
*Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>;
published open-access version in the LSE repository:
<https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>:
Section 2 (Definition 2.1 of a conservative compression network cycle and the $\mu$-compressed
liabilities matrix), Section 3 (Definitions 3.1–3.5 of payment obligations, initial margins,
liquidity buffers and their compressed versions, Definition 3.6 of the valuation function and
the re-evaluated equity, Definition 3.10 of default and Definition 3.11 of when compression
reduces systemic risk or is harmful) (not read; unverified). -/
theorem conservation (i : ι) :
    (C.compressed μ).debt i = N.debt i - C.dropAt μ i ∧
    (C.compressed μ).claims i = N.claims i - C.dropAt μ i ∧
    (∑ j, ((C.compressed μ).X j i - (C.compressed μ).X i j)) =
      ∑ j, (N.X j i - N.X i j) := by
  classical
  have out : (C.compressed μ).debt i = N.debt i - C.dropAt μ i := by
    simp only [Network.debt, compressed, sum_sub_distrib]
    rw [C.sum_drop μ i (C.HasEdge i) (fun h => (C.unique_edges h).1)
      (fun _ ⟨t, h, _⟩ => ⟨t, h⟩)]
  have inc : (C.compressed μ).claims i = N.claims i - C.dropAt μ i := by
    simp only [Network.claims, compressed, sum_sub_distrib]
    rw [C.sum_drop μ i (fun j => C.HasEdge j i) (fun h => (C.unique_edges h).2)
      (fun _ ⟨t, _, h⟩ => ⟨_, h⟩)]
  refine ⟨out, inc, ?_⟩
  rw [sum_sub_distrib, sum_sub_distrib]
  change (C.compressed μ).claims i - (C.compressed μ).debt i = N.claims i - N.debt i
  rw [inc, out, sub_sub_sub_cancel_right]

open Classical in
/-- At price `V` and initial margin rate `J`, compression releases `J * μ` at each
cycle node. A fraction `γ` in the closed unit interval becomes liquid. -/
def payments (V J : ℝ≥0) (γ : Set.Icc (0 : ℝ) 1) (b : ι → ℝ≥0) : System ι where
  L := (C.compressed μ).scale V
  b i := if i ∈ Set.range C.node then
    b i + ⟨γ.val, γ.property.1⟩ * J * ⟨μ.val, μ.property.1.le⟩ else b i

end Cycle

end Domains.Economics.Finance.FinancialNetwork.PortfolioCompression
