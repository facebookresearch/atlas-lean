/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SocialChoiceMonotonicity
public import MathlibExt.GameTheory.MechanismDesign.TaxationPrinciple
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-! # Cyclic monotonicity and implementability

Rochet's characterization (J.-C. Rochet, *A necessary and sufficient condition for
rationalizability in a quasi-linear context*, J. Math. Econ. 16(2) (1987), 191–200), in the
form restated as Theorem 1 in §2 of I. Ashlagi, M. Braverman, A. Hassidim, and D. Monderer,
*Monotonicity and implementability*, Econometrica 78(5) (2010), 1749–1772.

When an agent whose valuation is `b` considers reporting `a`, incentive compatibility gives
`p b - p a ≤ b (f b) - b (f a)`: the edge from `a` to `b` is weighted by the valuation `b` at
its end.

Taking infima over finite paths works even on infinite report domains: the direct edge back
to the anchor bounds all path costs from below. No minimizing path need be attained.
On finite report domains, testing cycles of length at most the number of reports suffices.

An alternative can itself be a lottery over finitely many outcomes, with each valuation giving
its expected value, as in Ashlagi et al.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.SocialChoiceMonotonicity

open scoped BigOperators
open Taxation

/-- The costs of the finite paths from `a` to `b` when the edge from `x` to `y` costs `w x y`:
the sums `∑ⱼ w (c j) (c (j + 1))` over sequences `c 0 = a, …, c n = b`. Vertices may repeat, and
the path with no edges from `a` to itself costs `0`. -/
def pathCosts {T : Type*} (w : T → T → ℝ) (a b : T) : Set ℝ :=
  {d | ∃ (n : ℕ) (c : Fin (n + 1) → T), c 0 = a ∧ c (Fin.last n) = b ∧
    d = ∑ j : Fin n, w (c j.castSucc) (c j.succ)}

private theorem sum_snoc_cost {T : Type*} (w : T → T → ℝ) {n : ℕ}
    (c : Fin (n + 1) → T) (b : T) :
    ∑ j : Fin (n + 1),
      w (Fin.snoc (α := fun _ ↦ T) c b j.castSucc) (Fin.snoc (α := fun _ ↦ T) c b j.succ) =
      (∑ j : Fin n, w (c j.castSucc) (c j.succ)) + w (c (Fin.last n)) b := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_last]

/-- If `d` is the cost of a path from `a` to `b`, then `d + w b c` is the cost of a path from
`a` to `c`. -/
theorem pathCosts_snoc {T : Type*} {w : T → T → ℝ} {a b c : T} {d : ℝ}
    (hd : d ∈ pathCosts w a b) : d + w b c ∈ pathCosts w a c := by
  obtain ⟨n, p, hp₀, hp₁, rfl⟩ := hd
  refine ⟨n + 1, Fin.snoc p c, ?_, Fin.snoc_last .., ?_⟩
  · simpa only [Fin.snoc_apply_zero] using hp₀
  · rw [sum_snoc_cost, hp₁]

/-- The path costs from `a` to `b` are never empty. -/
theorem pathCosts_nonempty {T : Type*} (w : T → T → ℝ) (a b : T) :
    (pathCosts w a b).Nonempty := by
  have hzero : 0 ∈ pathCosts w a a := ⟨0, fun _ ↦ a, rfl, rfl, by simp⟩
  exact ⟨0 + w a b, pathCosts_snoc hzero⟩

/-- **Return-edge bound.** If every closed path costs at least `0`, every path from `a` to `b`
costs at least `-w b a`, the negative of the cost of the edge from `b` back to `a`. -/
theorem neg_le_of_mem_pathCosts {T : Type*} {w : T → T → ℝ}
    (h : ∀ (n : ℕ) (c : Fin (n + 1) → T), c (Fin.last n) = c 0 →
      0 ≤ ∑ j : Fin n, w (c j.castSucc) (c j.succ)) {a b : T} {d : ℝ}
    (hd : d ∈ pathCosts w a b) : -w b a ≤ d := by
  obtain ⟨n, c, hc₀, hc₁, hd'⟩ := pathCosts_snoc (c := a) hd
  have hw := h n c (hc₁.trans hc₀.symm)
  linarith only [hd', hw]

/-- If every closed path costs at least `0`, the path costs from `a` to `b` are bounded below. -/
theorem pathCosts_bddBelow {T : Type*} {w : T → T → ℝ}
    (h : ∀ (n : ℕ) (c : Fin (n + 1) → T), c (Fin.last n) = c 0 →
      0 ≤ ∑ j : Fin n, w (c j.castSucc) (c j.succ)) (a b : T) :
    BddBelow (pathCosts w a b) :=
  ⟨-w b a, fun _ hd ↦ neg_le_of_mem_pathCosts h hd⟩

/-- If every closed path costs at least `0`, the infimum of the path costs from `a` to `c` is at
most the infimum of the path costs from `a` to `b` plus `w b c`. Neither infimum need be
attained. -/
theorem sInf_pathCosts_le_add {T : Type*} {w : T → T → ℝ}
    (h : ∀ (n : ℕ) (c : Fin (n + 1) → T), c (Fin.last n) = c 0 →
      0 ≤ ∑ j : Fin n, w (c j.castSucc) (c j.succ)) (a b c : T) :
    sInf (pathCosts w a c) ≤ sInf (pathCosts w a b) + w b c := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (pathCosts_nonempty w a b) fun d hd ↦ ?_
  rw [sub_le_iff_le_add]
  exact csInf_le (pathCosts_bddBelow h a c) (pathCosts_snoc hd)

-- If every closed path costs at least `0`, the infima of the path costs from an anchor are a
-- potential `p` with `p b - p a ≤ w a b` for every edge.
theorem pathPotential {T : Type*} (w : T → T → ℝ) (anchor : T)
    (h : ∀ (n : ℕ) (c : Fin (n + 1) → T), c (Fin.last n) = c 0 →
      0 ≤ ∑ j : Fin n, w (c j.castSucc) (c j.succ)) :
    ∃ p : T → ℝ, ∀ a b, p b - p a ≤ w a b :=
  ⟨fun b ↦ sInf (pathCosts w anchor b), fun a b ↦
    sub_le_iff_le_add'.2 (sInf_pathCosts_le_add h anchor a b)⟩

variable {ι A : Type*} [DecidableEq ι] {V : ι → Set (A → ℝ)}
variable {f : (∀ i, V i) → A}

private theorem exists_slice_potential (h : IsCyclicallyMonotone f) (i : ι)
    (others : OtherReports (fun j ↦ ↥(V j)) i) :
    ∃ p : V i → ℝ, ∀ a b : V i,
      p b - p a ≤ b.val (f (reportProfile others b)) - b.val (f (reportProfile others a)) := by
  cases isEmpty_or_nonempty (V i) with
  | inl hempty => exact ⟨fun _ ↦ 0, fun a _ ↦ hempty.elim a⟩
  | inr hnonempty =>
    obtain ⟨anchor⟩ := hnonempty
    apply pathPotential _ anchor
    intro n c hc
    simpa only [update_reportProfile] using h i (reportProfile others anchor) n c hc

/-- A cyclically monotone social choice rule has real payments making truthful reporting
dominant. -/
theorem IsCyclicallyMonotone.exists_dsic (h : IsCyclicallyMonotone f) :
    ∃ p : (∀ i, V i) → ι → ℝ,
      IsDominantStrategyIncentiveCompatible (quasilinearUtility (fun _ r ↦ r.val))
        (fun b ↦ (f b, p b)) := by
  let q i others := Classical.choose (exists_slice_potential h i others)
  let p (v : ∀ i, V i) (i : ι) := q i (fun j _ ↦ v j) (v i)
  refine ⟨p, fun i v a ↦ ?_⟩
  let others : OtherReports (fun j ↦ ↥(V j)) i := fun j _ ↦ v j
  have hother : (fun j hj ↦ Function.update v i a j : OtherReports (fun j ↦ ↥(V j)) i) =
      others := by
    funext j hj
    exact Function.update_of_ne hj a v
  change (v i).val (f (Function.update v i a)) - p (Function.update v i a) i ≤
    (v i).val (f v) - p v i
  have hp := Classical.choose_spec (exists_slice_potential h i others) a (v i)
  rw [reportProfile_eq_update, reportProfile_eq_update, Function.update_eq_self] at hp
  change q i others (v i) - q i others a ≤ _ at hp
  simp only [p, hother, Function.update_self]
  linarith only [hp]

/-- A social choice rule that some quasilinear payments implement in dominant strategies is
cyclically monotone. -/
theorem isCyclicallyMonotone_of_dsic {p : (∀ i, V i) → ι → ℝ}
    (h : IsDominantStrategyIncentiveCompatible (quasilinearUtility (fun _ r ↦ r.val))
      (fun b ↦ (f b, p b))) : IsCyclicallyMonotone f := by
  intro i v n c hc
  let q (j : Fin (n + 1)) := p (Function.update v i (c j)) i
  have hstep (j : Fin n) : q j.succ - q j.castSucc ≤
      (c j.succ).val (f (Function.update v i (c j.succ))) -
        (c j.succ).val (f (Function.update v i (c j.castSucc))) := by
    have hj := h i (Function.update v i (c j.succ)) (c j.castSucc)
    simp only [quasilinearUtility, Function.update_idem, Function.update_self] at hj
    dsimp only [q]
    linarith only [hj]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hstep j)
  rw [Finset.sum_sub_distrib] at hsum
  have hlast : q (Fin.last n) = q 0 := congrArg (fun a ↦ p (Function.update v i a) i) hc
  have hs := Fin.sum_univ_succ q
  have hp := Fin.sum_univ_castSucc q
  linarith only [hsum, hlast, hs, hp]

/-- **Rochet's theorem.** A social choice rule on arbitrary admissible valuation domains is
cyclically monotone exactly when some quasilinear payments implement it in dominant strategies
(Rochet 1987; Ashlagi et al. 2010, §2, Theorem 1). -/
theorem isCyclicallyMonotone_iff_exists_dsic :
    IsCyclicallyMonotone f ↔ ∃ p : (∀ i, V i) → ι → ℝ,
      IsDominantStrategyIncentiveCompatible (quasilinearUtility (fun _ r ↦ r.val))
        (fun b ↦ (f b, p b)) :=
  ⟨IsCyclicallyMonotone.exists_dsic, fun ⟨_, hp⟩ ↦ isCyclicallyMonotone_of_dsic hp⟩

/-- A social choice rule on arbitrary admissible valuation domains is cyclically monotone
exactly when some payments give it taxation menus: at each fixed profile of the other agents'
reports, the agent pays a price that depends only on the outcome, and each report's outcome
maximizes that report's value minus price among the outcomes the agent can reach. -/
theorem isCyclicallyMonotone_iff_exists_taxationMenus :
    IsCyclicallyMonotone f ↔ ∃ p : (∀ i, V i) → ι → ℝ,
      HasTaxationMenus (fun _ r ↦ r.val) f p := by
  simp only [isCyclicallyMonotone_iff_exists_dsic, taxationPrinciple_iff]

private def splice {T : Type*} (g : ℕ → T) (i j : ℕ) (r : ℕ) : T :=
  if r < i then g r else g (r + j)

private theorem splice_prefix {T : Type*} {g : ℕ → T} {i j r : ℕ}
    (h : g i = g (i + j)) (hr : r ≤ i) : splice g i j r = g r := by
  rcases lt_or_eq_of_le hr with hlt | rfl
  · simp [splice, hlt]
  · simpa [splice] using h.symm

private theorem splice_suffix {T : Type*} (g : ℕ → T) (i j r : ℕ) :
    splice g i j (i + r) = g (i + j + r) := by
  have h : ¬ i + r < i := by omega
  simp [splice, h, Nat.add_right_comm]

private theorem sum_splice {T : Type*} (w : T → T → ℝ) (g : ℕ → T) (i j k : ℕ)
    (h : g i = g (i + j)) :
    (∑ r ∈ Finset.range (i + j + k), w (g r) (g (r + 1))) =
      (∑ r ∈ Finset.range j, w (g (i + r)) (g (i + (r + 1)))) +
        ∑ r ∈ Finset.range (i + k), w (splice g i j r) (splice g i j (r + 1)) := by
  have hpre : (∑ r ∈ Finset.range i, w (splice g i j r) (splice g i j (r + 1))) =
      ∑ r ∈ Finset.range i, w (g r) (g (r + 1)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hri := Finset.mem_range.mp hr
    rw [splice_prefix h (by omega), splice_prefix h (by omega)]
  rw [Finset.sum_range_add _ i k, Finset.sum_range_add _ (i + j) k,
    Finset.sum_range_add _ i j, hpre]
  simp only [Nat.add_assoc, splice_suffix]
  ac_rfl

-- Every closed path costs at least `0` when every closed path through distinct vertices does: a
-- closed path with a repeated vertex splits into two shorter closed paths.
theorem nonneg_of_injective_cycles {T : Type*} (w : T → T → ℝ)
    (h : ∀ (n : ℕ) (g : ℕ → T), g n = g 0 → Function.Injective (fun a : Fin n ↦ g a.val) →
      0 ≤ ∑ r ∈ Finset.range n, w (g r) (g (r + 1))) :
    ∀ (n : ℕ) (g : ℕ → T), g n = g 0 → 0 ≤ ∑ r ∈ Finset.range n, w (g r) (g (r + 1)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro g hg
    by_cases hinj : Function.Injective (fun a : Fin n ↦ g a.val)
    · exact h n g hg hinj
    obtain ⟨a, b, hab, heq⟩ : ∃ a b : Fin n, a < b ∧ g a.val = g b.val := by
      obtain ⟨a, b, heq, hne⟩ := Function.not_injective_iff.mp hinj
      exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ ⟨a, b, hlt, heq⟩)
        (fun hlt ↦ ⟨b, a, hlt, heq.symm⟩)
    let i := a.val
    let j := b.val - a.val
    let k := n - b.val
    have hlt : a.val < b.val := hab
    have hb : i + j = b.val := by
      dsimp [i, j]
      omega
    have hn' : i + j + k = n := by
      dsimp [k]
      omega
    have hloop : g i = g (i + j) := by
      simpa only [hb] using heq
    have hj : j < n := by
      dsimp [j]
      omega
    have hik : i + k < n := by
      dsimp [i, k]
      omega
    have hmid := ih j hj (fun r ↦ g (i + r))
      (by simpa only [Nat.add_zero] using hloop.symm)
    have hout := ih (i + k) hik (splice g i j) (by
      rw [splice_suffix, splice_prefix hloop (Nat.zero_le i), hn', hg])
    rw [← hn', sum_splice w g i j k hloop]
    exact add_nonneg hmid hout

private theorem nonneg_of_short_cycles {T : Type*} [Fintype T] (w : T → T → ℝ)
    (h : ∀ (n : ℕ), n ≤ Fintype.card T → ∀ g : ℕ → T, g n = g 0 →
      0 ≤ ∑ r ∈ Finset.range n, w (g r) (g (r + 1))) :
    ∀ (n : ℕ) (g : ℕ → T), g n = g 0 → 0 ≤ ∑ r ∈ Finset.range n, w (g r) (g (r + 1)) :=
  nonneg_of_injective_cycles w fun n g hg hinj ↦
    h n (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj) g hg

/-- On finite report domains, a social choice rule is cyclically monotone exactly when, for
each agent `i` and fixed reports of the others, every cycle of at most `Fintype.card (V i)`
steps through `i`'s reports satisfies the cyclic monotonicity inequality: its gains sum to a
nonnegative number. -/
theorem isCyclicallyMonotone_iff_bounded_cycles [∀ i, Fintype (V i)] :
    IsCyclicallyMonotone f ↔
      ∀ i (v : ∀ j, V j) (n : ℕ), n ≤ Fintype.card (V i) →
        ∀ c : Fin (n + 1) → V i, c (Fin.last n) = c 0 →
          0 ≤ ∑ j : Fin n, ((c j.succ).val (f (Function.update v i (c j.succ))) -
            (c j.succ).val (f (Function.update v i (c j.castSucc)))) := by
  refine ⟨fun h i v n _ c hc ↦ h i v n c hc, fun h i v n c hc ↦ ?_⟩
  let w (a b : V i) := b.val (f (Function.update v i b)) - b.val (f (Function.update v i a))
  have hshort (m : ℕ) (hm : m ≤ Fintype.card (V i)) (g : ℕ → V i) (hg : g m = g 0) :
      0 ≤ ∑ r ∈ Finset.range m, w (g r) (g (r + 1)) := by
    rw [Finset.sum_range]
    exact h i v m hm (fun j ↦ g j.val) hg
  let g (r : ℕ) : V i := if hr : r < n + 1 then c ⟨r, hr⟩ else c 0
  have hval (j : Fin (n + 1)) : g j.val = c j := dite_eq_left j.isLt
  have hg : g n = g 0 := (hval (Fin.last n)).trans (hc.trans (hval 0).symm)
  have hn := nonneg_of_short_cycles w hshort n g hg
  rw [Finset.sum_range] at hn
  change 0 ≤ ∑ j : Fin n, w (g j.castSucc.val) (g j.succ.val) at hn
  simpa only [hval] using hn

end MathlibExt.GameTheory.MechanismDesign.SocialChoiceMonotonicity
