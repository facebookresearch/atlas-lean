/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.EdmondsKarp
public import MathlibExt.Combinatorics.Graph.MaxFlowMinCut
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Preflows, valid labelings, push and relabel

On `Fin n` with natural capacities, `IsPreflow` requires an integral arc matrix to respect
capacity bounds and have nonnegative net inflow off the source. `IsValidLabeling` requires
natural heights `n` at the source and `0` at the sink and a drop of at most one across a
positive residual arc. `IsActive` picks out nonterminals with positive net inflow.
`IsLegalMove` combines these conditions with the guards and updates for `Move.push` and
`Move.relabel`.

A preflow weakens conservation away from the terminals in the real
`MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted.IsFeasibleFlow` model and also
requires nonnegative excess at the sink when the sink is distinct from the source. The residual
graph is the Edmonds–Karp residual graph of the signed difference of the two opposing arc
flows. A push realizes the signed update by canceling reverse flow first and then adding any
remainder to the forward entry.
This permits simultaneous flow in both directions, unlike the antisymmetric representation
in Goldberg and Tarjan. Unlike the loopless networks of Cormen et al., §26.1, this dense
model allows self-loops. A self-loop cancels from net inflow and cannot be an admissible
push, but a positive residual self-loop contributes its vertex's old height to the relabel
minimum. Heights are natural numbers, so an empty minimum does not give an infinite label;
the relabel requires an attaining neighbor. No initialization, scheduling, invariant
preservation, or complexity claim is made here.

## References

* Andrew V. Goldberg and Robert E. Tarjan, *A New Approach to the Maximum-Flow Problem*,
  Journal of the ACM 35(4) (1988), 921–940, §2, eq. (4) and Fig. 1 (pp. 924–925).
* Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms*, 3rd ed., MIT Press, 2009, §§26.1 and 26.4.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.PushRelabel

open EdmondsKarp (Flow residualGraph residualGraph_edge_iff)
open scoped BigOperators

variable {n : ℕ}

private def excess (f : Flow n) (u : Fin n) : ℤ :=
  (∑ v, f v u) - ∑ v, f u v

private def residual (c : Fin n → Fin n → ℕ) (f : Flow n) (u v : Fin n) : ℤ :=
  (c u v : ℤ) - f u v + f v u

private theorem edge_iff (c : Fin n → Fin n → ℕ) (f : Flow n) (u v : Fin n) :
    (residualGraph c (fun i j => f i j - f j i)).Edge u v ↔ 0 < residual c f u v := by
  rw [residualGraph_edge_iff]
  unfold residual
  omega

public section

/-- **Integral preflow.** For natural capacities `c` and integer arc entries `f` on `Fin n`,
every entry of `f` lies between zero and the corresponding capacity, and the total inflow
minus the total outflow is nonnegative at every vertex other than the source `s`. -/
def IsPreflow (c : Fin n → Fin n → ℕ) (s : Fin n) (f : Flow n) : Prop :=
  (∀ u v, 0 ≤ f u v ∧ f u v ≤ (c u v : ℤ)) ∧
    ∀ u, u ≠ s → 0 ≤ excess f u

/-- **Valid height labeling.** With natural capacities `c`, integer arc entries `f`, and
terminals `s,t` on `Fin n`, the natural heights `h` satisfy `h s = n`, `h t = 0`, and
`h u ≤ h v + 1` on every pair with positive `c(u,v) - f(u,v) + f(v,u)`. This imposes no
preflow condition on `f`. A self-loop's height inequality is automatic, and equal terminals
cannot have a valid labeling. -/
def IsValidLabeling (c : Fin n → Fin n → ℕ) (s t : Fin n) (f : Flow n) (h : Fin n → ℕ) : Prop :=
  h s = n ∧ h t = 0 ∧
    ∀ u v, (residualGraph c (fun i j => f i j - f j i)).Edge u v → h u ≤ h v + 1

/-- **Active vertex.** For an integer arc matrix on `Fin n`, a vertex is active when it is
neither terminal and its total inflow exceeds its total outflow. There is no capacity,
preflow, or height condition in this predicate. -/
def IsActive (s t : Fin n) (f : Flow n) (u : Fin n) : Prop :=
  u ≠ s ∧ u ≠ t ∧ 0 < excess f u

/-- **Push–relabel move data.** On `Fin n`, a push records its two endpoints, integer amount,
Boolean saturation flag, and resulting integer arc matrix. A relabel records its vertex and
resulting natural height function. This type imposes no legality conditions. -/
inductive Move (n : ℕ) where
  /-- **Push data.** A proposed push from `u` to `v` with amount `d`, saturation flag
  `saturating`, and new arc matrix `g`. The current heights are left unchanged. -/
  | push (u v : Fin n) (d : ℤ) (saturating : Bool) (g : Flow n)
  /-- **Relabel data.** A proposed relabel of `u` with new height function `k`.
  The current arc matrix is left unchanged. -/
  | relabel (u : Fin n) (k : Fin n → ℕ)

/-- **Preflows, valid labelings, push and relabel.** Let `c` be a natural capacity matrix on
`Fin n`, `s,t` its terminals, `f` an integer arc matrix, and `h` a natural height function.
Both moves require a preflow (`0 ≤ f ≤ c` entrywise and nonnegative net inflow off `s`), a
valid labeling (`h s = n`, `h t = 0`, and a drop of at most one on each residual arc), and an
active origin (neither terminal, with positive net inflow). The residual capacity is
`r(u,v) = c(u,v) - f(u,v) + f(v,u)`; a pair is residual exactly when `r(u,v) > 0`.

* `Move.push u v d b g` requires a residual arc from `u` to `v` and `h u = h v + 1`.
  The amount `d` is the minimum of `u`'s net inflow and `r(u,v)`. The flag `b` is true
  exactly when `d = r(u,v)`. The new matrix `g` subtracts `min d (f v u)` from the reverse
  entry and adds the remaining amount to the forward entry; all other entries and all
  heights are unchanged.
* `Move.relabel u k` requires no outgoing residual arc with a one-unit height drop. It
  sets `k u` to one more than the least old height of an outgoing residual neighbor,
  leaving the other heights and the flow unchanged. There is no relabel if the outgoing
  residual neighborhood is empty.

A self-loop cancels from net inflow; it is residual exactly when its diagonal capacity is
positive. It cannot be used for a push, but contributes its vertex's old height to the
relabel minimum when residual. Equal terminals admit no move because they admit no valid
labeling.

See Goldberg and Tarjan, *A New Approach to the Maximum-Flow Problem*, §2, eq. (4) and Fig. 1
(pp. 924–925). This version uses integral arc flows and finite heights. -/
structure IsLegalMove (c : Fin n → Fin n → ℕ) (s t : Fin n) (f : Flow n) (h : Fin n → ℕ)
    (move : Move n) : Prop where
  /-- **Initial preflow.** The input arc matrix satisfies the capacity and excess bounds. -/
  preflow : IsPreflow c s f
  /-- **Initial labeling.** The input heights are valid for the input arc matrix. -/
  valid : IsValidLabeling c s t f h
  /-- **Active origin.** The vertex the proposed move operates on is active. -/
  active : match move with
    | .push u _ _ _ _ => IsActive s t f u
    | .relabel u _ => IsActive s t f u
  /-- **Local guard and update.** A push follows a residual arc down one unit in height and
  has the prescribed amount, saturation flag and arc update. A relabel has no such arc and
  changes only its origin's height to one more than the least old residual-neighbor height. -/
  update :
    let edge := (residualGraph c (fun u v => f u v - f v u)).Edge
    match move with
    | .push u v d saturating g =>
      let r := (c u v : ℤ) - f u v + f v u
      let cancel := min d (f v u)
      edge u v ∧ h u = h v + 1 ∧ d = min ((∑ w, f w u) - ∑ w, f u w) r ∧
        (saturating = true ↔ d = r) ∧
        ∀ i j, g i j = if (i, j) = (v, u) then f i j - cancel
          else if (i, j) = (u, v) then f i j + (d - cancel) else f i j
    | .relabel u k =>
      (∀ v, edge u v → h u ≠ h v + 1) ∧ (∀ v, v ≠ u → k v = h v) ∧
        ∃ v, edge u v ∧ k u = h v + 1 ∧ ∀ w, edge u w → h v ≤ h w

/-- **Integral preflow criterion.** For natural capacities `c` and integer entries `f` on
`Fin n`, `f` is a preflow from `s` exactly when every entry is in `[0,c(u,v)]` and inflow is
at least outflow at every vertex other than `s`. -/
theorem isPreflow_iff {c : Fin n → Fin n → ℕ} {s : Fin n} {f : Flow n} :
    IsPreflow c s f ↔ (∀ u v, 0 ≤ f u v ∧ f u v ≤ (c u v : ℤ)) ∧
      ∀ u, u ≠ s → (∑ v, f u v) ≤ ∑ v, f v u := by
  simp only [IsPreflow, excess, sub_nonneg]

open MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted (IsFeasibleFlow) in
/-- **Conserved preflows and feasible flows.** Let `c` be a natural capacity matrix, `f` an
integer arc matrix, and `s ≠ t` distinct terminals on `Fin n`. The matrix `f` is a preflow
whose inflow equals its outflow at each nonterminal vertex if and only if the entrywise real
casts of `c` and `f` give a feasible `s`–`t` flow whose sink inflow is at least its sink
outflow (equivalently, the integer sink excess is nonnegative). The capacity diagonal need
not vanish. -/
theorem isPreflow_and_conserved_iff_isFeasibleFlow {c : Fin n → Fin n → ℕ}
    {s t : Fin n} {f : Flow n} (hst : s ≠ t) :
    (IsPreflow c s f ∧ ∀ v, v ≠ s → v ≠ t → (∑ u, f u v) = ∑ u, f v u) ↔
      IsFeasibleFlow (fun u v => (c u v : ℝ)) s t (fun u v => (f u v : ℝ)) ∧
        (∑ u, f t u) ≤ ∑ u, f u t := by
  rw [isPreflow_iff]
  constructor
  · rintro ⟨⟨hb, he⟩, hc⟩
    refine ⟨⟨fun u v => ?_, fun u v => ?_, fun v hs ht => ?_⟩, he t hst.symm⟩
    · change (0 : ℝ) ≤ (f u v : ℝ)
      exact_mod_cast (hb u v).1
    · change (f u v : ℝ) ≤ (c u v : ℝ)
      exact_mod_cast (hb u v).2
    · change (∑ u, (f u v : ℝ)) = ∑ u, (f v u : ℝ)
      rw [← Int.cast_sum, ← Int.cast_sum, hc v hs ht]
  · rintro ⟨⟨hn, hb, hc⟩, he⟩
    have hcons (v : Fin n) (hs : v ≠ s) (ht : v ≠ t) : (∑ u, f u v) = ∑ u, f v u := by
      have hv := hc v hs ht
      change (∑ u, (f u v : ℝ)) = ∑ u, (f v u : ℝ) at hv
      rw [← Int.cast_sum, ← Int.cast_sum] at hv
      exact_mod_cast hv
    refine ⟨⟨fun u v => ⟨?_, ?_⟩, fun v hs => ?_⟩, hcons⟩
    · have hv := hn u v
      change (0 : ℝ) ≤ (f u v : ℝ) at hv
      exact_mod_cast hv
    · have hv := hb u v
      change (f u v : ℝ) ≤ (c u v : ℝ) at hv
      exact_mod_cast hv
    · by_cases ht : v = t
      · subst v
        exact he
      · exact (hcons v hs ht).ge

/-- **Valid-labeling criterion.** For natural capacities `c` and arbitrary integer arc
entries `f` on `Fin n`, the natural heights `h` are valid exactly when they are `n` at `s`,
zero at `t`, and satisfy `h(u) ≤ h(v) + 1` whenever unused forward capacity plus reverse
flow is positive. -/
theorem isValidLabeling_iff {c : Fin n → Fin n → ℕ} {s t : Fin n} {f : Flow n} {h : Fin n → ℕ} :
    IsValidLabeling c s t f h ↔ h s = n ∧ h t = 0 ∧
      ∀ u v, 0 < (c u v : ℤ) - f u v + f v u → h u ≤ h v + 1 := by
  simp only [IsValidLabeling, edge_iff, residual]

/-- **Active-vertex criterion.** For any integer arc matrix on `Fin n`, a vertex is active
exactly when it differs from both terminals and its outflow is strictly less than its inflow. -/
theorem isActive_iff {s t u : Fin n} {f : Flow n} :
    IsActive s t f u ↔ u ≠ s ∧ u ≠ t ∧ (∑ v, f u v) < ∑ v, f v u := by
  simp only [IsActive, excess, sub_pos]

/-- **Push criterion.** For natural capacities `c`, integer arc entries `f`, and natural
heights `h` on `Fin n`, a push is legal exactly when `f` is a preflow, `h` is valid, its
origin `u` is active, its combined residual capacity `r` to `v` is positive, and the height
drops by one. The amount `d` is the smaller of the net inflow at `u` and `r`, and the
saturation flag is true exactly when `d = r`. The resulting arc matrix cancels `min d (f v u)`
on the reverse entry, adds the remainder on the forward entry, and leaves every other entry
unchanged. The move does not change the heights. -/
theorem isLegalMove_push_iff {c : Fin n → Fin n → ℕ} {s t u v : Fin n} {f g : Flow n}
    {h : Fin n → ℕ} {d : ℤ} {saturating : Bool} :
    IsLegalMove c s t f h (.push u v d saturating g) ↔
      let r := (c u v : ℤ) - f u v + f v u
      let cancel := min d (f v u)
      IsPreflow c s f ∧ IsValidLabeling c s t f h ∧ IsActive s t f u ∧
        0 < r ∧ h u = h v + 1 ∧ d = min ((∑ w, f w u) - ∑ w, f u w) r ∧
        (saturating = true ↔ d = r) ∧
        ∀ i j, g i j = if (i, j) = (v, u) then f i j - cancel
          else if (i, j) = (u, v) then f i j + (d - cancel) else f i j := by
  constructor
  · intro step
    refine ⟨step.preflow, step.valid, step.active, ?_⟩
    simpa only [edge_iff, residual] using step.update
  · rintro ⟨hp, hv, ha, hu⟩
    refine { preflow := hp, valid := hv, active := ha, update := ?_ }
    simpa only [edge_iff, residual] using hu

/-- **Amount and saturation of a legal push.** On a natural-capacity network on `Fin n`
with integer arc entries and natural heights, if a push from `u` to `v` is legal, its amount
is the minimum of the net inflow at `u` and the combined residual capacity to `v`. Its
saturation flag is true exactly when that amount equals the combined residual capacity. -/
theorem push_amount_and_saturation {c : Fin n → Fin n → ℕ} {s t u v : Fin n} {f g : Flow n}
    {h : Fin n → ℕ} {d : ℤ} {saturating : Bool}
    (step : IsLegalMove c s t f h (.push u v d saturating g)) :
    let r := (c u v : ℤ) - f u v + f v u
    d = min ((∑ w, f w u) - ∑ w, f u w) r ∧ (saturating = true ↔ d = r) := by
  obtain ⟨_, _, _, _, _, amount, saturated, _⟩ := isLegalMove_push_iff.mp step
  exact ⟨amount, saturated⟩

/-- **Relabel criterion.** For natural capacities `c`, integer arc entries `f`, and natural
heights `h` on `Fin n`, a relabel at `u` is legal exactly when `f` is a preflow, `h` is valid,
`u` is active, and there is no residual arc from `u` that drops by one in height. All heights
other than `u` are unchanged, and the new height at `u` is one more than the old height of
an attaining neighbor whose height is no greater than that of any outgoing residual neighbor.
In particular, a positive residual loop at `u` includes the old height `h u` in that comparison,
and an empty outgoing residual neighborhood admits no relabel. The move does not change the flow. -/
theorem isLegalMove_relabel_iff {c : Fin n → Fin n → ℕ} {s t u : Fin n} {f : Flow n}
    {h k : Fin n → ℕ} :
    IsLegalMove c s t f h (.relabel u k) ↔
      let edge := fun i j => 0 < (c i j : ℤ) - f i j + f j i
      IsPreflow c s f ∧ IsValidLabeling c s t f h ∧ IsActive s t f u ∧
        (∀ v, edge u v → h u ≠ h v + 1) ∧ (∀ v, v ≠ u → k v = h v) ∧
        ∃ v, edge u v ∧ k u = h v + 1 ∧ ∀ w, edge u w → h v ≤ h w := by
  constructor
  · intro step
    refine ⟨step.preflow, step.valid, step.active, ?_⟩
    simpa only [edge_iff, residual] using step.update
  · rintro ⟨hp, hv, ha, hu⟩
    refine { preflow := hp, valid := hv, active := ha, update := ?_ }
    simpa only [edge_iff, residual] using hu

end

end Cslib.Algorithms.Lean.PushRelabel
