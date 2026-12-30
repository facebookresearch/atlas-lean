/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.CycleInventoryTransport.Moves
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exact integer inventory transport on a toll-weighted cycle

Unlike on a tree, a vertex's balance does not determine the traffic across any one cycle
edge. The missing degree of freedom is a constant integer circulation. Its optimum is a
weighted median of the prefix imbalances. Choose an observed median to leave one edge
unused and realize the signed flow as unit moves with inventory on hand at every source.
-/

public section

namespace Cslib.Algorithms.Lean.CycleInventoryTransport

open Finset

variable {n : ℕ}

/-- **Prefix inventory imbalance before a site.** In the fixed cyclic labeling, sum the
starting inventory minus the required inventory over all strictly earlier sites. This
indexes the edge entering the site, so the prefix on the wraparound edge is zero.

Source: Delon, Rabin and Gousseau, [§2.2.3, (12)](https://arxiv.org/pdf/0906.5499v3#page=5),
for cumulative differences of circular histograms; the incoming-edge convention is used here. -/
@[expose] def imbalance (a b : Fin (n + 3) → ℕ) (i : Fin (n + 3)) : ℤ :=
  ∑ j ∈ univ.filter (· < i), ((a j : ℤ) - b j)

private lemma advance {a b : Fin (n + 3) → ℕ} (same : ∑ i, a i = ∑ i, b i) (i : Fin (n + 3)) :
    imbalance a b (i+1) = imbalance a b i + ((a i : ℤ) - b i) := by
  let S := univ.filter (· < i); have out : i ∉ S := by simp [S]
  have add := sum_insert (f := fun j => (a j : ℤ) - b j) out
  by_cases last : i = Fin.last (n+2)
  · have full : insert i S = univ := by
      ext j; simp only [S,mem_insert,mem_univ,mem_filter,true_and,iff_true]
      have := Fin.le_last j; exact le_iff_lt_or_eq.mp (last ▸ this) |>.symm
    rw [full,sum_sub_distrib] at add
    have z : ∑ j, (a j : ℤ) = ∑ j, (b j : ℤ) := by
      rw [← Nat.cast_sum,← Nat.cast_sum,same]
    rw [z,sub_self] at add; have next : i + 1 = 0 := last ▸ Fin.last_add_one _
    rw [next]; simp only [imbalance]; simp [S] at add ⊢; omega
  · have step : (i+1).val = i.val + 1 := by rw [Fin.val_add_one,ite_eq_right last]
    have extend : univ.filter (· < i+1) = insert i S := by
      ext j; simp only [S,mem_filter,mem_univ,true_and,mem_insert]
      change j.val < (i+1).val ↔ j = i ∨ j.val < i.val
      rw [step,Fin.ext_iff]; omega
    unfold imbalance; rw [extend,add,add_comm]

/-- **All balanced flows differ by a constant integer circulation.** At equal total
inventory the feasible signed flows on the original incoming edges are exactly the prefix
imbalances shifted by one integer. Both directions enforce the wraparound equation.

Source: the free offset in Delon et al., [§2.2.2, (10)](https://arxiv.org/pdf/0906.5499v3#page=5).
The integral conservation characterization is proved here. -/
theorem balanced_iff {a b : Fin (n + 3) → ℕ} (same : ∑ i, a i = ∑ i, b i) (f : Fin (n + 3) → ℤ) :
    Balanced a b f ↔ ∃ z : ℤ, ∀ i, f i = imbalance a b i - z := by
  constructor
  · intro h; refine ⟨imbalance a b 0 - f 0,?_⟩; intro i
    induction i using Fin.induction with
    | zero => omega
    | succ j ih =>
      have p := advance same j.castSucc; have eq := h j.castSucc
      rw [Fin.coeSucc_eq_succ] at p eq; omega
  · rintro ⟨z,eq⟩ i; rw [eq i,eq (i+1),advance same]; omega

private theorem totals {a b : Fin (n + 3) → ℕ} {f} (bal : Balanced a b f) :
    ∑ i, a i = ∑ i, b i := by
  have eq := sum_congr (s₂ := univ) rfl (fun i _ => bal i)
  have perm : (∑ i, f (i+1)) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight (1 : Fin (n + 3))) f
  simp only [sum_add_distrib,perm,add_left_inj] at eq; rw [← Nat.cast_sum,← Nat.cast_sum] at eq
  exact Int.ofNat_inj.mp eq

/-- **Optimal signed traffic on each original edge.** Subtract a toll-weighted median
from every prefix imbalance. When the inventory totals agree, this chooses the best
circulation offset. It leaves a zero edge even when all edge tolls vanish.

Source: Delon et al., [§§2.2.2–2.2.3, (10)–(12)](https://arxiv.org/pdf/0906.5499v3#page=5),
for the circular median formula, with arbitrary nonnegative integer edge tolls here. -/
@[expose] def traffic (a b w : Fin (n + 3) → ℕ) (i : Fin (n + 3)) : ℤ :=
  imbalance a b i - median (imbalance a b) w

/-- **The chosen circulation minimizes cost globally.** When the starting and target
inventories have equal totals, its traffic satisfies every site balance, has a zero edge
and costs no more than any other integer flow satisfying those same balances.

Source: Delon et al., [§2.2.2, (10)](https://arxiv.org/pdf/0906.5499v3#page=5). The result
here specializes the median principle to integer flows and edge tolls. -/
theorem traffic_spec (a b w : Fin (n + 3) → ℕ) (same : ∑ i, a i = ∑ i, b i) :
    Balanced a b (traffic a b w) ∧ (∃ j, traffic a b w j = 0) ∧
      ∀ f, Balanced a b f → charge w (traffic a b w) ≤ charge w f := by
  obtain ⟨⟨j,hj⟩,minim⟩ := median_spec (imbalance a b) w
  refine ⟨(balanced_iff same _).mpr ⟨_,fun _ => rfl⟩,⟨j,sub_eq_zero.mpr hj⟩,?_⟩
  intro f bal; obtain ⟨z,eq⟩ := (balanced_iff same f).mp bal
  rw [funext eq]; exact minim z

/-- **Minimum toll and a funded unit transfer script.** For equal-total natural
inventories return the minimum paid toll and an attaining sequence of moves on the cycle.
Reject unequal totals. The toll of an edge can be zero; no transfer borrows inventory.

Source: Delon et al., [§2.2.3, (12)–(13)](https://arxiv.org/pdf/0906.5499v3#page=5),
for the circular distance formula. The integer script reconstruction is proved here. -/
def solve (a b w : Fin (n + 3) → ℕ) : Option (ℤ × List (Move n)) :=
  if ∑ i, a i = ∑ i, b i then
    let f := traffic a b w
    some (charge w f,realize a f)
  else none

/-- **Attainment and exact optimality against arbitrary funded scripts.** On success
the returned script replays to the desired inventory and pays exactly the globally least
bill. On rejection no script on the original cycle can reach that inventory.

Source: Delon et al., [§2.2.2–3, (10)–(13)](https://arxiv.org/pdf/0906.5499v3#page=5), for
the cumulative objective. The comparison with every operational unit script is proved here. -/
theorem solve_spec (a b w : Fin (n + 3) → ℕ) :
    match solve a b w with
    | none => (∑ i, a i) ≠ ∑ i, b i ∧ ∀ xs, replay a xs ≠ some b
    | some (k,xs) => replay a xs = some b ∧ bill w xs = k ∧
        IsLeast {v | ∃ ys, replay a ys = some b ∧ bill w ys = v} k := by
  by_cases same : ∑ i, a i = ∑ i, b i
  · simp only [solve,ite_eq_left same]
    obtain ⟨bal,cut,minimum⟩ := traffic_spec a b w same
    obtain ⟨plays,cost⟩ := realize_spec a b _ w bal cut
    refine ⟨plays,cost,⟨_,plays,cost⟩,?_⟩; rintro _ ⟨ys,ok,rfl⟩
    obtain ⟨f,h,lower⟩ := replay_lower w ok; exact (minimum f h).trans lower
  · simp only [solve,ite_eq_right same]; refine ⟨same,?_⟩; intro xs ok
    obtain ⟨f,bal,_⟩ := replay_lower w ok; exact same (totals bal)

/-- **The returned script really cuts the cycle.** One original edge is not used in
either direction by any move of a successful optimal script, even if its toll is zero.

Source: Delon et al., [§2.2.3, (13)](https://arxiv.org/pdf/0906.5499v3#page=5), for a
cut attaining the circle minimum. The certificate for the actual moves is proved here. -/
theorem unused_edge {a b w : Fin (n + 3) → ℕ} {k xs} (ok : solve a b w = some (k, xs)) :
    ∃ i, ∀ e ∈ xs, e.1 ≠ i := by
  rw [solve] at ok; split at ok
  next same =>
    obtain ⟨bal,⟨j,hj⟩,_⟩ := traffic_spec a b w same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    exact ⟨j,realize_avoids bal hj⟩
  next => contradiction

/-- **Rejection is exactly unequal inventory totals.** On a cycle a funded script exists
between any two nonnegative integral inventories of the same total, at any edge tolls.

Source: Delon et al., [§2.2.3](https://arxiv.org/pdf/0906.5499v3#page=5), compare equal-mass
histograms; the finite integer feasibility equivalence is proved here. -/
theorem solve_eq_none_iff (a b w : Fin (n + 3) → ℕ) :
    solve a b w = none ↔ (∑ i, a i) ≠ ∑ i, b i := by
  simp [solve]

end Cslib.Algorithms.Lean.CycleInventoryTransport
