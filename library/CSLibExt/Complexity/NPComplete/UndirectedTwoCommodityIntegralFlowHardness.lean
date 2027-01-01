/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# UNDIRECTED TWO-COMMODITY INTEGRAL FLOW is NP-complete

INSTANCE: a graph `G = (V, E)`, specified vertices `s₁`, `s₂`, `t₁`, `t₂`, a capacity
`c(e) ∈ ℤ⁺` for each `e ∈ E`, and requirements `R₁, R₂ ∈ ℤ⁺`. QUESTION: are there two flow
functions `f₁, f₂ : {(u, v), (v, u) : {u, v} ∈ E} → ℤ₀⁺` such that, for each `{u, v} ∈ E`,
`f₁(u, v) + f₁(v, u) + f₂(u, v) + f₂(v, u) ≤ c({u, v})`, each `fᵢ` is conserved at every vertex
other than `sᵢ` and `tᵢ`, and the net flow of `fᵢ` into `tᵢ` is at least `Rᵢ`, for `i = 1, 2`?

The vertices are `0, ..., n - 1`. Each edge is a record `(u, v, c)`: the edge `{u, v}` with
capacity `c`; there are no self-loops and at most one record per unordered pair. Commodity `i`
is the triple `(sᵢ, tᵢ, Rᵢ)`. A flow is a function `f : Fin n → Fin n → ℕ` (integral and
nonnegative) on ordered pairs. Each commodity's flow is checked with `IsFeasibleFlow` from
`MathlibExt.Combinatorics.Graph.MaxFlowMinCut` against the symmetric capacity `capacity`
(`c({u, v})` on both orientations of an edge, `0` elsewhere), so it vanishes off the two
orientations of the edges and is conserved at every vertex other than its own source and sink.
The joint capacity condition and the requirement on the net flow into `tᵢ` are stated directly.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction from SAT (`Cslib.CookLevin.satDec`).
Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlowMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow

open BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction
open Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private abbrev Bits := List Bool
private abbrev Edges := List (ℕ × ℕ)
private abbrev Table := ℕ → ℕ × ℕ
private abbrev Input := UndirectedTwoCommodityIntegralFlowInstance

private inductive Site
  | a | b | c | d
  | top (j : ℕ) | bot (j : ℕ)
  | pre (i j : ℕ) | post (i j : ℕ)
  deriving DecidableEq

private inductive Wire
  | red | blue
  | start (i : ℕ) | finish (i : ℕ)
  | bar (i j : ℕ) | link (i j : ℕ)
  | feed (j : ℕ) | drain (j : ℕ)
  | enter (j : ℕ) (side : Bool) | leave (j : ℕ) (side : Bool)
  deriving DecidableEq

open Site Wire

private def endPt (e : Table) (j : ℕ) (side : Bool) := if side then (e j).2 else (e j).1

private def ends (m : ℕ) (e : Table) : Wire → Site × Site
  | red => (a, b)
  | blue => (c, d)
  | start i => (a, pre i 0)
  | finish i => (pre i m, b)
  | bar i j => (pre i j, post i j)
  | link i j => (post i j, pre i (j + 1))
  | feed j => (c, top j)
  | drain j => (bot j, d)
  | enter j s => (top j, pre (endPt e j s) j)
  | leave j s => (post (endPt e j s) j, bot j)

private def gates (j : ℕ) : List Wire :=
  [feed j, drain j, enter j false, enter j true, leave j false, leave j true]

private def wires (n m : ℕ) : List Wire :=
  [red, blue] ++ (List.range n).flatMap (fun i => [start i, finish i]) ++
    (List.range m).flatMap (fun j => gates j ++
      (List.range n).flatMap (fun i => [bar i j, link i j]))

private def label (n m : ℕ) : Site → ℕ
  | a => 0 | b => 1 | c => 2 | d => 3
  | top j => 4 + 2 * j
  | bot j => 5 + 2 * j
  | pre i j => 4 + 2 * m + 2 * (n * j + i)
  | post i j => 5 + 2 * m + 2 * (n * j + i)

private def size (n m : ℕ) := 4 + 2 * m + 2 * (n * (m + 1))

private def record (n m : ℕ) (e : Table) (w : Wire) : ℕ × ℕ × ℕ :=
  (label n m (ends m e w).1, label n m (ends m e w).2, 1)

private def network (k n m : ℕ) (e : Table) : Input :=
  (size n m, (wires n m).map (record n m e), (0, 1, k + 1), (2, 3, m + 1))

private def Valid (n m : ℕ) (e : Table) := ∀ j < m, (e j).1 < (e j).2 ∧ (e j).2 < n

private def Independent (k n m : ℕ) (e : Table) :=
  ∃ s : Finset ℕ, s ⊆ Finset.range n ∧ k ≤ s.card ∧
    ∀ j < m, (e j).1 ∉ s ∨ (e j).2 ∉ s

private def work (m : ℕ) (e : Table) (f : Wire → ℤ) (p : Site → ℤ) (w : Wire) :=
  f w * (p (ends m e w).2 - p (ends m e w).1)

private def Balance (n m : ℕ) (e : Table) (f : Wire → ℤ) (s t : Site) (r : ℤ) :=
  ∀ p : Site → ℤ, ((wires n m).map (work m e f p)).sum = r * (p t - p s)

private def Routing (k n m : ℕ) (e : Table) :=
  ∃ (f g : Wire → ℤ) (r q : ℤ), (k : ℤ) + 1 ≤ r ∧ (m : ℤ) + 1 ≤ q ∧
    (∀ w ∈ wires n m, |f w| + |g w| ≤ 1) ∧ Balance n m e f a b r ∧ Balance n m e g c d q

private theorem range_sum (n : ℕ) (f : ℕ → List ℤ) :
    ((List.range n).flatMap f).sum = ∑ i ∈ Finset.range n, (f i).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem wire_sum (n m : ℕ) (z : Wire → ℤ) :
    ((wires n m).map z).sum = z red + z blue +
      (∑ i ∈ Finset.range n, (z (start i) + z (finish i))) +
      ∑ j ∈ Finset.range m, (z (feed j) + z (drain j) +
        (z (enter j false) + z (enter j true)) + (z (leave j false) + z (leave j true)) +
        ∑ i ∈ Finset.range n, (z (bar i j) + z (link i j))) := by
  simp only [wires, List.map_append, List.sum_append, List.map_flatMap, range_sum]
  simp [gates, add_assoc]

private def horiz (s : Finset ℕ) : Wire → ℤ
  | red => 1
  | start i | finish i | bar i _ | link i _ => if i ∈ s then 1 else 0
  | _ => 0

private def vert (e : Table) (pick : ℕ → Bool) : Wire → ℤ
  | blue | feed _ | drain _ => 1
  | enter j t | leave j t => if t = pick j then 1 else 0
  | bar i j => if i = endPt e j (pick j) then 1 else 0
  | _ => 0

private theorem horiz_balance {n : ℕ} (m : ℕ) (e : Table) (s : Finset ℕ)
    (hs : s ⊆ Finset.range n) : Balance n m e (horiz s) a b (s.card + 1) := by
  intro p
  rw [wire_sum]
  simp only [work, horiz, ends, one_mul, zero_mul, zero_add, add_zero, ite_mul]
  simp only [ite_add_ite, add_zero]
  rw [Finset.sum_comm (s := Finset.range m), add_assoc, ← Finset.sum_add_distrib]
  have h (i : ℕ) :
      (if i ∈ s then p (pre i 0) - p a + (p b - p (pre i m)) else 0) +
        (∑ j ∈ Finset.range m, if i ∈ s then
          p (post i j) - p (pre i j) + (p (pre i (j + 1)) - p (post i j)) else 0) =
      if i ∈ s then p b - p a else 0 := by
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte, show ∀ j, p (post i j) - p (pre i j) +
          (p (pre i (j + 1)) - p (post i j)) = p (pre i (j + 1)) - p (pre i j) from
        fun j => by omega, Finset.sum_range_sub (fun j => p (pre i j))]
      omega
    · simp [hi]
  simp_rw [h]
  rw [← Finset.sum_filter, show (Finset.range n).filter (· ∈ s) = s by
    ext i; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun hi => hs hi]
  simp [add_mul, add_comm, mul_sub]
  omega

private theorem vert_balance {n m : ℕ} {e : Table} (he : Valid n m e) (pick : ℕ → Bool) :
    Balance n m e (vert e pick) c d (m + 1) := by
  intro p
  rw [wire_sum]
  simp only [work, vert, ends, one_mul, zero_mul, zero_add, add_zero, Finset.sum_const_zero,
    ite_mul, Finset.sum_ite_eq', Finset.mem_range]
  rw [Finset.sum_eq_card_nsmul (b := p d - p c)]
  · simp [add_mul, add_comm]
  intro j hj
  have := he j (Finset.mem_range.mp hj)
  cases hp : pick j <;> simp [endPt, this.2, this.1.trans this.2] <;> omega

private theorem route_of_independent {k n m : ℕ} {e : Table} (he : Valid n m e)
    (h : Independent k n m e) : Routing k n m e := by
  obtain ⟨s, hn, hk, hs⟩ := h
  let pick (j : ℕ) := decide ((e j).1 ∈ s)
  have free (j : ℕ) (hj : j < m) : endPt e j (pick j) ∉ s := by
    by_cases h : (e j).1 ∈ s
    · simpa [endPt, pick, h] using (hs j hj).resolve_left (not_not.mpr h)
    · simp [endPt, pick, h]
  refine ⟨horiz s, vert e pick, s.card + 1, m + 1, by omega, le_rfl, ?_,
    horiz_balance m e s hn, vert_balance he pick⟩
  intro w hw
  cases w <;> simp [horiz, vert] <;> split <;> simp
  all_goals
    simp [wires, gates] at hw
    grind

private def atSite (v u : Site) : ℤ := if u = v then 1 else 0

private theorem balance_at {n m : ℕ} {e : Table} {s t v : Site} {r : ℤ} {f : Wire → ℤ}
    (hf : Balance n m e f s t r) (hs : s ≠ v) (ht : t ≠ v) :
    ((wires n m).map (work m e f (atSite v))).sum = 0 := by
  rw [hf]
  simp [atSite, hs, ht]

private theorem sum_marked {m j : ℕ} (hj : j < m) (p : ℕ → Prop) [DecidablePred p]
    (f : ℕ → ℤ) :
    (∑ x ∈ Finset.range m, if p x then if x = j then f x else 0 else 0) =
      if p j then f j else 0 := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj) (by
    intro k _ hk; simp [hk])]
  simp

private theorem at_pre {n m : ℕ} {e : Table} {s t : Site} {r : ℤ} {f : Wire → ℤ}
    (hf : Balance n m e f s t r) {i j : ℕ} (hi : i < n) (hj : j < m)
    (hs : s ≠ pre i j) (ht : t ≠ pre i j) :
    f (bar i j) = (if j = 0 then f (start i) else f (link i (j - 1))) +
      (if (e j).1 = i then f (enter j false) else 0) +
      (if (e j).2 = i then f (enter j true) else 0) := by
  have h := balance_at hf hs ht
  have hne := hj.ne'
  cases j with
  | zero =>
    simp [wire_sum, work, ends, atSite, endPt, hi, hj, hne, ite_and, mul_ite, sum_marked hj,
      Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
    simp only [↓reduceIte]; omega
  | succ j =>
    simp [wire_sum, work, ends, atSite, endPt, hi, hj, hne, ite_and, mul_ite, sum_marked hj,
      Finset.sum_add_distrib, Finset.sum_neg_distrib,
      show j < m by omega] at h
    simp; omega

private theorem at_post {n m : ℕ} {e : Table} {s t : Site} {r : ℤ} {f : Wire → ℤ}
    (hf : Balance n m e f s t r) {i j : ℕ} (hi : i < n) (hj : j < m)
    (hs : s ≠ post i j) (ht : t ≠ post i j) :
    f (bar i j) = f (link i j) + (if (e j).1 = i then f (leave j false) else 0) +
      (if (e j).2 = i then f (leave j true) else 0) := by
  have h := balance_at hf hs ht
  simp [wire_sum, work, ends, atSite, endPt, hi, hj, ite_and, mul_ite, sum_marked hj,
    Finset.sum_add_distrib, Finset.sum_neg_distrib] at h
  omega

private theorem at_top {n m : ℕ} {e : Table} {s t : Site} {r : ℤ} {f : Wire → ℤ}
    (hf : Balance n m e f s t r) {j : ℕ} (hj : j < m)
    (hs : s ≠ top j) (ht : t ≠ top j) :
    f (enter j false) + f (enter j true) = f (feed j) := by
  have h := balance_at hf hs ht
  simp [wire_sum, work, ends, atSite, hj, mul_ite, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at h
  omega

private theorem at_bot {n m : ℕ} {e : Table} {s t : Site} {r : ℤ} {f : Wire → ℤ}
    (hf : Balance n m e f s t r) {j : ℕ} (hj : j < m)
    (hs : s ≠ bot j) (ht : t ≠ bot j) :
    f (leave j false) + f (leave j true) = f (drain j) := by
  have h := balance_at hf hs ht
  simp [wire_sum, work, ends, atSite, hj, mul_ite, Finset.sum_add_distrib,
    Finset.sum_neg_distrib] at h
  omega

private theorem unit_bounds {x y : ℤ} (h : |x| + |y| ≤ 1) :
    x ≤ 1 ∧ y ≤ 1 ∧ (x = 1 → y = 0) ∧ (y = 1 → x = 0) := by
  have := le_abs_self x
  have := neg_le_abs x
  have := le_abs_self y
  have := neg_le_abs y
  omega

private theorem all_full {m : ℕ} (f : ℕ → ℤ) (h : ∀ j < m, f j ≤ 1)
    (ht : (m : ℤ) ≤ ∑ j ∈ Finset.range m, f j) : ∀ j < m, f j = 1 := by
  have hh : ∀ j ∈ Finset.range m, f j ≤ (1 : ℤ) := fun j hj => h j (Finset.mem_range.mp hj)
  have eq := (Finset.sum_eq_sum_iff_of_le hh).mp
    ((Finset.sum_le_sum hh).antisymm (by simpa using ht))
  exact fun j hj => eq j (Finset.mem_range.mpr hj)

private theorem no_turn {x y u v : ℤ} (hx : |x| + |u| ≤ 1) (hy : |y| + |v| ≤ 1)
    (hf : x + y = 0) (hg : u + v = 1) : x = 0 ∧ y = 0 := by
  obtain ⟨_, _, _, hu⟩ := unit_bounds hx
  obtain ⟨_, _, _, hv⟩ := unit_bounds hy
  omega

private theorem independent_of_route {k n m : ℕ} {e : Table} (he : Valid n m e)
    (h : Routing k n m e) : Independent k n m e := by
  obtain ⟨f, g, r, q, hr, hq, hcap, hf, hg⟩ := h
  have hblue := (unit_bounds (hcap blue (by simp [wires]))).2.1
  have src := hg (atSite c)
  have dst := hg (atSite d)
  simp [wire_sum, work, ends, atSite, Finset.sum_neg_distrib] at src dst
  have feeds := all_full (m := m) (fun j => g (feed j))
    (fun j hj => (unit_bounds (hcap _ (by simp [wires, gates, hj]))).2.1) (by omega)
  have drains := all_full (m := m) (fun j => g (drain j))
    (fun j hj => (unit_bounds (hcap _ (by simp [wires, gates, hj]))).2.1) (by omega)
  have entry (j : ℕ) (hj : j < m) : f (enter j false) = 0 ∧ f (enter j true) = 0 := by
    have h₀ := (unit_bounds (hcap (feed j) (by simp [wires, gates, hj]))).2.2.2 (feeds j hj)
    exact no_turn (hcap _ (by simp [wires, gates, hj])) (hcap _ (by simp [wires, gates, hj]))
      ((at_top hf hj (by simp) (by simp)).trans h₀)
      ((at_top hg hj (by simp) (by simp)).trans (feeds j hj))
  have exit (j : ℕ) (hj : j < m) : f (leave j false) = 0 ∧ f (leave j true) = 0 := by
    have h₀ := (unit_bounds (hcap (drain j) (by simp [wires, gates, hj]))).2.2.2 (drains j hj)
    exact no_turn (hcap _ (by simp [wires, gates, hj])) (hcap _ (by simp [wires, gates, hj]))
      ((at_bot hf hj (by simp) (by simp)).trans h₀)
      ((at_bot hg hj (by simp) (by simp)).trans (drains j hj))
  have track (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < m) :
      f (bar i j) = f (start i) ∧ f (link i j) = f (start i) := by
    induction j with
    | zero =>
      have p := at_pre hf hi hj (by simp) (by simp)
      have q' := at_post hf hi hj (by simp) (by simp)
      simp [(entry _ hj).1, (entry _ hj).2, (exit _ hj).1, (exit _ hj).2] at p q'
      omega
    | succ j ih =>
      have p := at_pre hf hi hj (by simp) (by simp)
      have q' := at_post hf hi hj (by simp) (by simp)
      simp [(entry _ hj).1, (entry _ hj).2, (exit _ hj).1, (exit _ hj).2] at p q'
      have := ih (by omega)
      omega
  let s := (Finset.range n).filter fun i => f (start i) = 1
  refine ⟨s, Finset.filter_subset _ _, ?_, ?_⟩
  · have src' := hf (atSite a)
    simp [wire_sum, work, ends, atSite, Finset.sum_neg_distrib] at src'
    have := (unit_bounds (hcap red (by simp [wires]))).1
    have upper : (∑ i ∈ Finset.range n, f (start i)) ≤ (s.card : ℤ) := by
      unfold s
      rw [← Finset.sum_boole]
      refine Finset.sum_le_sum fun i hi => ?_
      have := (unit_bounds (hcap (start i) (by simp [wires, Finset.mem_range.mp hi]))).1
      split <;> omega
    omega
  · intro j hj
    have occupied (i : ℕ) (hi : i ∈ s) :
        (if (e j).1 = i then g (enter j false) else 0) +
          (if (e j).2 = i then g (enter j true) else 0) = 0 := by
      obtain ⟨hi', hstart⟩ := Finset.mem_filter.mp hi
      have hin := Finset.mem_range.mp hi'
      have hbar := (unit_bounds (hcap (bar i j) (by simp [wires, gates, hin, hj]))).2.2.1
        ((track i hin j hj).1.trans hstart)
      have hp := at_pre hg hin hj (by simp) (by simp)
      have hprev : (if j = 0 then g (start i) else g (link i (j - 1))) = 0 := by
        split
        · exact (unit_bounds (hcap _ (by simp [wires, hin]))).2.2.1 hstart
        · exact (unit_bounds (hcap _ (by simp [wires, gates, hin, show j - 1 < m by omega]))).2.2.1
            ((track i hin (j - 1) (by omega)).2.trans hstart)
      omega
    by_contra! hbad
    have h₁ := occupied _ hbad.1
    have h₂ := occupied _ hbad.2
    have h₃ := at_top hg hj (by simp) (by simp)
    have := feeds j hj
    have := (he j hj).1
    omega

/-! ### The labelled simple graph -/

private def inside (n m : ℕ) : Site → Prop
  | a | b | c | d => True
  | top j | bot j => j < m
  | pre i j | post i j => i < n ∧ j ≤ m

private theorem bounds {n m : ℕ} {v : Site} (hv : inside n m v) : label n m v < size n m := by
  cases v <;> simp only [inside, label, size] at * <;> try omega
  all_goals
    have h := Nat.mul_le_mul_left n hv.2
    rw [Nat.mul_succ]
    omega

private theorem row_inj {n i j u v : ℕ} (hi : i < n) (hu : u < n)
    (h : n * j + i = n * v + u) : i = u ∧ j = v := by
  rcases lt_trichotomy j v with hj | rfl | hj
  · have h₁ := Nat.mul_le_mul_left n (show j + 1 ≤ v from hj)
    rw [Nat.mul_succ] at h₁
    omega
  · omega
  · have h₁ := Nat.mul_le_mul_left n (show v + 1 ≤ j from hj)
    rw [Nat.mul_succ] at h₁
    omega

private theorem label_inj {n m : ℕ} {x y : Site} (hx : inside n m x) (hy : inside n m y)
    (h : label n m x = label n m y) : x = y := by
  cases x <;> cases y <;> simp [inside, label] at * <;> try omega
  all_goals
    rename_i i j u v
    exact row_inj (j := j) (v := v) hx.1 hy.1 (by omega)

private theorem end_bounds {n m : ℕ} {e : Table} (he : Valid n m e) {w : Wire}
    (hw : w ∈ wires n m) : inside n m (ends m e w).1 ∧ inside n m (ends m e w).2 := by
  cases w <;> simp [wires, gates] at hw <;> simp [ends, inside] <;> try omega
  all_goals
    rename_i j s
    have := he j (by grind)
    unfold endPt
    split <;> omega

private theorem wires_nodup (n m : ℕ) : (wires n m).Nodup := by
  have distinct {f : ℕ → List Wire} {k : ℕ} (hd : ∀ i, (f i).Nodup)
      (hj : ∀ i j, i ≠ j → (f i).Disjoint (f j)) : ((List.range k).flatMap f).Nodup := by
    rw [List.nodup_flatMap]
    exact ⟨fun i _ => hd i, List.Pairwise.imp (fun {i j} hij => hj i j hij) List.nodup_range⟩
  unfold wires
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨by simp, distinct (by simp) ?_, ?_⟩, distinct ?_ ?_, ?_⟩
  · intro i j hij
    simp [List.disjoint_left, hij]
  · simp; grind
  · intro j
    rw [List.nodup_append]
    exact ⟨by simp [gates], distinct (by simp) (by
      intro i u h; simp [List.disjoint_left, h]), by simp [gates]; grind⟩
  · intro i j hij
    rw [List.disjoint_left]
    intro w
    cases w <;> simp [gates] <;> grind
  · intro u hu v hv h
    subst v
    cases u <;> simp [gates] at hu hv

private theorem ends_inj {n m : ℕ} {e : Table} (he : Valid n m e) {w z : Wire}
    (hw : w ∈ wires n m) (h : ends m e w = ends m e z) : w = z := by
  cases w <;> cases z <;> simp [ends] at h ⊢ <;> try grind
  all_goals
    simp [wires, gates] at hw
    grind [Valid, endPt]

private theorem no_reverse (m : ℕ) (e : Table) (w z : Wire) :
    ends m e w ≠ (ends m e z).swap := by
  cases w <;> cases z <;> simp [ends] <;> omega

private abbrev V (n m : ℕ) := Fin (size n m)

private def node (n m : ℕ) (v : Site) : V n m :=
  ⟨label n m v % size n m, Nat.mod_lt _ (by unfold size; omega)⟩

private theorem node_val {n m : ℕ} {v : Site} (hv : inside n m v) :
    (node n m v).val = label n m v := Nat.mod_eq_of_lt (bounds hv)

private theorem node_inj (n m : ℕ) : Set.InjOn (node n m) {v | inside n m v} := by
  intro x hx y hy h
  exact label_inj hx hy ((node_val hx).symm.trans ((congrArg Fin.val h).trans (node_val hy)))

private def arc (n m : ℕ) (e : Table) (w : Wire) : V n m × V n m :=
  (node n m (ends m e w).1, node n m (ends m e w).2)

private theorem arc_inj {n m : ℕ} {e : Table} (he : Valid n m e) :
    Set.InjOn (arc n m e) ↑(wires n m).toFinset := by
  intro w hw z hz h
  have hw' := List.mem_toFinset.mp hw
  obtain ⟨ha, hb⟩ := end_bounds he hw'
  obtain ⟨hc, hd⟩ := end_bounds he (List.mem_toFinset.mp hz)
  exact ends_inj he hw' (Prod.ext (node_inj n m ha hc (congrArg Prod.fst h))
    (node_inj n m hb hd (congrArg Prod.snd h)))

private theorem arc_disjoint {n m : ℕ} {e : Table} (he : Valid n m e) {w z : Wire}
    (hw : w ∈ (wires n m).toFinset) (hz : z ∈ (wires n m).toFinset) :
    arc n m e w ≠ (arc n m e z).swap := by
  intro h
  obtain ⟨ha, hb⟩ := end_bounds he (List.mem_toFinset.mp hw)
  obtain ⟨hc, hd⟩ := end_bounds he (List.mem_toFinset.mp hz)
  exact no_reverse m e w z (Prod.ext (node_inj n m ha hd (congrArg Prod.fst h))
    (node_inj n m hb hc (congrArg Prod.snd h)))

private def names {N : ℕ} (p : Fin N × Fin N) := (p.1.val, p.2.val)

private theorem names_inj {N : ℕ} : Function.Injective (names (N := N)) := by
  rintro ⟨u,v⟩ ⟨x,y⟩ h
  simpa [names, Fin.val_inj] using h

private theorem endpoints_eq {n m : ℕ} {e : Table} (he : Valid n m e) (k : ℕ) :
    endpoints (network k n m e) = (wires n m).map (names ∘ arc n m e) := by
  simp only [endpoints, network, List.map_map]
  refine List.map_congr_left fun w hw => ?_
  obtain ⟨ha, hb⟩ := end_bounds he hw
  simp only [Function.comp_apply, names, arc, record, node_val ha, node_val hb]

private theorem graph_ok {n m : ℕ} {e : Table} (he : Valid n m e) (k : ℕ) :
    WellFormed (network k n m e) := by
  rw [WellFormed, endpoints_eq he]
  refine ⟨⟨(wires_nodup n m).map_on ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro w hw z hz h
    exact arc_inj he (List.mem_toFinset.mpr hw) (List.mem_toFinset.mpr hz) (names_inj h)
  · intro p hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    have hw' := List.mem_toFinset.mpr hw
    refine ⟨(arc n m e w).1.isLt, (arc n m e w).2.isLt, ?_, ?_⟩
    · intro h
      exact arc_disjoint he hw' hw' (Prod.ext (Fin.ext h) (Fin.ext h.symm))
    · intro h
      obtain ⟨z, hz, h⟩ := List.mem_map.mp h
      exact arc_disjoint he (List.mem_toFinset.mpr hz) hw' (names_inj h)
  · simp [network, record]
  · simp [network, size]; omega
  · simp [network, size]; omega

private def both (n m : ℕ) (e : Table) :=
  (wires n m).toFinset.image (arc n m e) ∪ (wires n m).toFinset.image (Prod.swap ∘ arc n m e)

private theorem both_iff {n m : ℕ} {e : Table} (he : Valid n m e) (k : ℕ) (u v : V n m) :
    (u, v) ∈ both n m e ↔ (u.val, v.val) ∈ endpoints (network k n m e) ∨
      (v.val, u.val) ∈ endpoints (network k n m e) := by
  rw [endpoints_eq he]
  simp [both, Function.comp_def, Prod.ext_iff, names, Fin.ext_iff, and_comm]

private theorem adjacent {k n m : ℕ} {e : Table} (he : Valid n m e) {u v : V n m}
    (h : (u, v) ∈ both n m e) : (Graph (network k n m e)).Adj u v := by
  have hh := (both_iff he k u v).mp h
  refine ⟨?_, hh⟩
  intro h'
  subst v
  exact ((graph_ok he k).1.2 _ (hh.elim id id)).2.2.1 rfl

private theorem unit_capacity {n m : ℕ} {e : Table} (he : Valid n m e) (k : ℕ) (u v : V n m) :
    capacity (network k n m e) u v = if (u, v) ∈ both n m e then 1 else 0 := by
  let i := network k n m e
  let P (x : ℕ × ℕ × ℕ) := decide ((x.1 = u.val ∧ x.2.1 = v.val) ∨
    (x.1 = v.val ∧ x.2.1 = u.val))
  have hits : (u, v) ∈ both n m e ↔ ∃ x ∈ i.2.1, P x := by
    rw [both_iff he k]
    simp only [endpoints, List.mem_map, Prod.mk.injEq, P, decide_eq_true_eq, i,
      and_or_left, exists_or]
  change ((i.2.1.find? P).map (fun x => x.2.2)).getD 0 = _
  cases h : i.2.1.find? P with
  | none =>
    have hn := List.find?_eq_none.mp h
    rw [ite_eq_right (fun he' => by obtain ⟨x,hx,hp⟩ := hits.mp he'; exact hn x hx hp)]
    rfl
  | some x =>
    have hx := List.mem_of_find?_eq_some h
    rw [ite_eq_left (hits.mpr ⟨x, hx, List.find?_some h⟩)]
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    rfl

/-! ### Net flow and the incidence identity -/

private def net {N : ℕ} (F : Fin N → Fin N → ℕ) (u : Fin N) : ℤ :=
  (∑ v, (F v u : ℤ)) - ∑ v, (F u v : ℤ)

private def netWork {N : ℕ} (F : Fin N → Fin N → ℕ) (p : Fin N → ℤ) :=
  ∑ v, net F v * p v

private theorem netWork_eq {N : ℕ} (F : Fin N → Fin N → ℕ) (p : Fin N → ℤ) :
    netWork F p = ∑ x : Fin N × Fin N, (F x.1 x.2 : ℤ) * (p x.2 - p x.1) := by
  simp only [netWork, net, Fintype.sum_prod_type, sub_mul, Finset.sum_mul, mul_sub,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => (F j i : ℤ) * p i)]

private theorem netWork_delta {N : ℕ} (F : Fin N → Fin N → ℕ) (v : Fin N) :
    netWork F (fun u => if u = v then 1 else 0) = net F v := by
  simp [netWork, mul_ite]

private theorem netWork_of_conserved {N : ℕ} (F : Fin N → Fin N → ℕ) {s t : Fin N}
    (hc : ∀ v, v ≠ s → v ≠ t → net F v = 0) (p : Fin N → ℤ) :
    netWork F p = net F t * (p t - p s) := by
  have hz : (∑ v, net F v) = 0 := by
    simp only [net, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr Finset.sum_comm
  have diff : netWork F p = ∑ v, net F v * (p v - p s) := by
    rw [netWork]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  rw [diff]
  refine Finset.sum_eq_single_of_mem t (Finset.mem_univ t) ?_
  intro v _ hvt
  by_cases hvs : v = s
  · simp [hvs]
  · simp [hc v hvs hvt]

private def projected {n m : ℕ} (e : Table) (F : V n m → V n m → ℕ) (w : Wire) : ℤ :=
  let z := arc n m e w
  (F z.1 z.2 : ℤ) - F z.2 z.1

private def Represents {n m : ℕ} (e : Table) (F : V n m → V n m → ℕ) (f : Wire → ℤ) :=
  (∀ u v, (u, v) ∉ both n m e → F u v = 0) ∧
    ∀ w ∈ (wires n m).toFinset, projected e F w = f w

private theorem incidence {n m : ℕ} {e : Table} (he : Valid n m e)
    {F : V n m → V n m → ℕ} {f : Wire → ℤ} (hF : Represents e F f) (p : V n m → ℤ) :
    netWork F p = ((wires n m).map (work m e f (p ∘ node n m))).sum := by
  let S := (wires n m).toFinset
  let A := arc n m e
  let B := Prod.swap ∘ A
  let H (x : V n m × V n m) := (F x.1 x.2 : ℤ) * (p x.2 - p x.1)
  have hdis : Disjoint (S.image A) (S.image B) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, hz'⟩ := Finset.mem_image.mp hy
    exact arc_disjoint he hw hz hz'.symm
  have hB : Set.InjOn B ↑S := fun _ hw _ hz h => arc_inj he hw hz (Prod.swap_injective h)
  have restrict : (∑ x ∈ S.image A ∪ S.image B, H x) = netWork F p := by
    rw [netWork_eq]
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    rintro ⟨u,v⟩ _ h
    exact show (F u v : ℤ) * (p v - p u) = 0 by rw [hF.1 u v h]; simp
  rw [← restrict, Finset.sum_union hdis, Finset.sum_image (arc_inj he), Finset.sum_image hB,
    ← Finset.sum_add_distrib, ← List.sum_toFinset _ (wires_nodup n m)]
  refine Finset.sum_congr rfl fun w hw => ?_
  change (F (A w).1 (A w).2 : ℤ) * (p (A w).2 - p (A w).1) +
      (F (A w).2 (A w).1 : ℤ) * (p (A w).1 - p (A w).2) = f w * (p (A w).2 - p (A w).1)
  rw [← hF.2 w hw, projected]
  change _ = ((F (A w).1 (A w).2 : ℤ) - F (A w).2 (A w).1) * _
  ring

private theorem commodity_iff {k n m : ℕ} {e : Table} (he : Valid n m e)
    {F : V n m → V n m → ℕ} {f : Wire → ℤ} (hF : Represents e F f)
    {s t : Site} (hs : inside n m s) (ht : inside n m t) (hst : s ≠ t) (demand : ℕ) :
    CommodityFlow (network k n m e) (label n m s, label n m t, demand) F ↔
    (∀ u v, F u v ≤ capacity (network k n m e) u v) ∧
      ∃ r : ℤ, (demand : ℤ) ≤ r ∧ Balance n m e f s t r := by
  let x := node n m s
  let y := node n m t
  have hxy : x ≠ y := fun h => hst (node_inj n m hs ht h)
  have hx : (⟨label n m s, bounds hs⟩ : V n m) = x := Fin.ext (node_val hs).symm
  have hy : (⟨label n m t, bounds ht⟩ : V n m) = y := Fin.ext (node_val ht).symm
  have castNet (v : V n m) : (net F v : ℝ) =
      (∑ u, (F u v : ℝ)) - ∑ w, (F v w : ℝ) := by simp [net]
  constructor
  · rintro ⟨_, _, ⟨_, cap, cons⟩, req⟩
    refine ⟨fun u v => (Nat.cast_le (α := ℝ)).mp (cap u v), net F y, ?_, ?_⟩
    · rw [← Int.cast_le (R := ℝ), castNet, Int.cast_natCast, ← hy]
      exact req
    have hc (v : V n m) (hvs : v ≠ x) (hvt : v ≠ y) : net F v = 0 := by
      rw [← Int.cast_inj (α := ℝ), castNet, Int.cast_zero, sub_eq_zero]
      rw [← hx] at hvs
      rw [← hy] at hvt
      exact cons v hvs hvt
    intro p
    let _ : Nonempty Site := ⟨a⟩
    let inv := Function.invFunOn (node n m) {v | inside n m v}
    have hi {v : Site} (hv : inside n m v) : inv (node n m v) = v :=
      (node_inj n m).leftInvOn_invFunOn hv
    have law := netWork_of_conserved F hc (p ∘ inv)
    rw [incidence he hF] at law
    simp only [Function.comp_apply, x, y, hi hs, hi ht] at law
    refine Eq.trans ?_ law
    congr 1
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨h₁,h₂⟩ := end_bounds he hw
    simp only [work, Function.comp_apply, hi h₁, hi h₂]
  · rintro ⟨cap, r, hr, bal⟩
    have law (p : V n m → ℤ) : netWork F p = r * (p y - p x) := by
      rw [incidence he hF, bal]; rfl
    have delta (v : V n m) : net F v = r * ((if y = v then 1 else 0) -
        (if x = v then 1 else 0)) := (netWork_delta F v).symm.trans (law _)
    refine ⟨bounds hs, bounds ht, ⟨fun _ _ => by positivity,
      fun u v => (Nat.cast_le (α := ℝ)).mpr (cap u v), ?_⟩, ?_⟩
    · intro v hv hw
      change V n m at v
      change v ≠ (⟨label n m s, bounds hs⟩ : V n m) at hv
      change v ≠ (⟨label n m t, bounds ht⟩ : V n m) at hw
      rw [hx] at hv
      rw [hy] at hw
      have hz : net F v = 0 := by simp [delta, hw.symm, hv.symm]
      exact sub_eq_zero.mp ((castNet v).symm.trans (by simp [hz]))
    · have hz : net F y = r := by simp [delta, hxy]
      have hz' : (demand : ℝ) ≤ (net F y : ℝ) := by rw [hz]; exact_mod_cast hr
      rw [castNet, ← hy] at hz'
      exact hz'

private theorem realise {n m : ℕ} {e : Table} (he : Valid n m e) (f : Wire → ℤ) :
    ∃ F : V n m → V n m → ℕ, Represents e F f ∧
      ∀ w ∈ (wires n m).toFinset, let z := arc n m e w
        F z.1 z.2 + F z.2 z.1 = (f w).natAbs := by
  let A := arc n m e
  let S := (wires n m).toFinset
  let val (p : V n m × V n m) (w : Wire) :=
    (if A w = p then (f w).toNat else 0) + (if (A w).swap = p then (-f w).toNat else 0)
  let F (u v : V n m) := ∑ w ∈ S, val (u, v) w
  have onArc (w : Wire) (hw : w ∈ S) :
      F (A w).1 (A w).2 = (f w).toNat ∧ F (A w).2 (A w).1 = (-f w).toNat := by
    change (∑ z ∈ S, val (A w) z) = _ ∧ (∑ z ∈ S, val (A w).swap z) = _
    have ne (z : Wire) (hz : z ∈ S) (hzw : z ≠ w) : A z ≠ A w :=
      fun h => hzw (arc_inj he hz hw h)
    have diff (u v : Wire) (hu : u ∈ S) (hv : v ∈ S) : A u ≠ (A v).swap :=
      arc_disjoint he hu hv
    constructor
    · rw [Finset.sum_eq_single_of_mem w hw]
      · simp [val, (diff w w hw hw).symm]
      · intro z hz hzw
        simp [val, ne z hz hzw, (diff w z hw hz).symm]
    · rw [Finset.sum_eq_single_of_mem w hw]
      · simp [val, diff w w hw hw]
      · intro z hz hzw
        have h : (A z).swap ≠ (A w).swap := fun h => ne z hz hzw (Prod.swap_injective h)
        simp only [val, ite_eq_right (diff z w hz hw), ite_eq_right h, add_zero]
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro u v hn
    apply Finset.sum_eq_zero
    intro w hw
    have h₁ : A w ≠ (u, v) := fun h => hn (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨w, hw, h⟩))
    have h₂ : (A w).swap ≠ (u, v) := fun h => hn (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨w, hw, h⟩))
    simp [val, h₁, h₂]
  · intro w hw
    change (F (A w).1 (A w).2 : ℤ) - F (A w).2 (A w).1 = f w
    rw [(onArc w hw).1, (onArc w hw).2, Int.toNat_sub_toNat_neg]
  · intro w hw
    change F (A w).1 (A w).2 + F (A w).2 (A w).1 = _
    rw [(onArc w hw).1, (onArc w hw).2, Int.toNat_add_toNat_neg_eq_natAbs]

private theorem read_flow {k n m : ℕ} {e : Table} (he : Valid n m e)
    {F : V n m → V n m → ℕ} {s t : Site} (hs : inside n m s) (ht : inside n m t)
    (hst : s ≠ t) {r : ℕ}
    (h : CommodityFlow (network k n m e) (label n m s, label n m t, r) F) :
    ∃ q : ℤ, (r : ℤ) ≤ q ∧ Balance n m e (projected e F) s t q := by
  have repr : Represents e F (projected e F) := by
    refine ⟨?_, fun _ _ => rfl⟩
    intro u v hn
    obtain ⟨_, _, ⟨_, hc, _⟩, _⟩ := h
    have bound : F u v ≤ capacity (network k n m e) u v := (Nat.cast_le (α := ℝ)).mp (hc u v)
    rw [unit_capacity he, ite_eq_right hn] at bound
    exact Nat.eq_zero_of_le_zero bound
  exact ((commodity_iff he repr hs ht hst r).mp h).2

private theorem network_iff {k n m : ℕ} {e : Table} (he : Valid n m e) :
    (WellFormed (network k n m e) ∧ UndirectedTwoCommodityIntegralFlowFeasible (network k n m e)) ↔
      Routing k n m e := by
  have ha : inside n m a := trivial
  have hb : inside n m b := trivial
  have hc : inside n m c := trivial
  have hd : inside n m d := trivial
  constructor
  · rintro ⟨_, F, G, hcap, hF, hG⟩
    change V n m → V n m → ℕ at F G
    obtain ⟨r, hr, hf⟩ := read_flow (k := k) he ha hb (by decide) (F := F) (r := k + 1) hF
    obtain ⟨q, hq, hg⟩ := read_flow (k := k) he hc hd (by decide) (F := G) (r := m + 1) hG
    refine ⟨projected e F, projected e G, r, q, by omega, by omega, ?_, hf, hg⟩
    intro w hw
    let z := arc n m e w
    have hz : (z.1, z.2) ∈ both n m e := Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨w, List.mem_toFinset.mpr hw, rfl⟩)
    have h : F z.1 z.2 + F z.2 z.1 + G z.1 z.2 + G z.2 z.1 ≤ capacity (network k n m e) z.1 z.2 :=
      hcap z.1 z.2 (adjacent he hz)
    rw [unit_capacity he, ite_eq_left hz] at h
    change |(F z.1 z.2 : ℤ) - F z.2 z.1| + |(G z.1 z.2 : ℤ) - G z.2 z.1| ≤ 1
    rw [abs_eq_max_neg, abs_eq_max_neg]
    omega
  · rintro ⟨f, g, r, q, hr, hq, cap, hf, hg⟩
    obtain ⟨F, hF, loadF⟩ := realise he f
    obtain ⟨G, hG, loadG⟩ := realise he g
    have load (u v : V n m) : F u v + F v u + G u v + G v u ≤ capacity (network k n m e) u v := by
      rw [unit_capacity he]
      have bound (w : Wire) (hw : w ∈ (wires n m).toFinset) :
          let z := arc n m e w
          F z.1 z.2 + F z.2 z.1 + (G z.1 z.2 + G z.2 z.1) ≤ 1 := by
        change _ + (_ + _) ≤ _
        rw [loadF w hw, loadG w hw]
        have hh := cap w (List.mem_toFinset.mp hw)
        rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hh
        omega
      split
      · rename_i h
        rcases Finset.mem_union.mp h with h | h <;>
          obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp h <;>
          have hh := bound w hw
        · rw [heq] at hh
          dsimp at hh
          omega
        · have h' : arc n m e w = (v, u) := congrArg Prod.swap heq
          rw [h'] at hh
          dsimp at hh
          omega
      · rename_i h
        have h' : (v, u) ∉ both n m e := by
          rw [both_iff he k] at h ⊢
          exact fun h₀ => h h₀.symm
        rw [hF.1 _ _ h, hF.1 _ _ h', hG.1 _ _ h, hG.1 _ _ h']
    refine ⟨graph_ok he k, F, G, fun u v _ => load u v, ?_, ?_⟩
    · exact (commodity_iff (k := k) he hF ha hb (by decide) (k + 1)).mpr
        ⟨fun u v => by have := load u v; omega, r, by omega, hf⟩
    · exact (commodity_iff (k := k) he hG hc hd (by decide) (m + 1)).mpr
        ⟨fun u v => by have := load u v; omega, q, by omega, hg⟩

private def table (es : Edges) : Table := fun j => es.getD j (0, 0)

private theorem independent_iff {k n : ℕ} {bs : Bits} (hb : bs.length = (pairs n).length) :
    indSetDec (encodeKG k n bs) = true ↔
      Independent k n (edgesOfBits n bs).length (table (edgesOfBits n bs)) := by
  rw [indSetDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s.image Fin.val, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr v.isLt
    · rw [Finset.card_image_of_injective _ Fin.val_injective, hs.card_eq]
    · intro j hj
      unfold table
      rw [List.getD_eq_getElem _ _ hj]
      by_contra! h
      obtain ⟨u, hu, he₁⟩ := Finset.mem_image.mp h.1
      obtain ⟨v, hv, he₂⟩ := Finset.mem_image.mp h.2
      have hmem : (u.val, v.val) ∈ edgesOfBits n bs := by
        rw [he₁, he₂]
        exact List.getElem_mem hj
      have hlt : u.val < v.val := (edge_increasing hmem).1
      have hne : u ≠ v := fun h => hlt.ne (congrArg Fin.val h)
      exact hs.isIndepSet hu hv hne ⟨hne, (mem_edges hb hlt v.isLt).mp hmem⟩
  · rintro ⟨s, hn, hk, hs⟩
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hk
    let f : {x // x ∈ t} → Fin n := fun x => ⟨x.1, Finset.mem_range.mp (hn (hts x.2))⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg Fin.val h)
    refine ⟨t.attach.image f, ?_, by rw [Finset.card_image_of_injective _ hf,
      Finset.card_attach, ht]⟩
    have aux {i j : Fin n} (hi : i.val ∈ s) (hj : j.val ∈ s) (hij : i.val < j.val)
        (ha : (toGraph n bs).Adj i j) : False := by
      obtain ⟨q, hq, he⟩ := List.mem_iff_getElem.mp ((mem_edges hb hij j.isLt).mpr ha.2)
      have h := hs q hq
      rw [table, List.getD_eq_getElem _ _ hq, he] at h
      exact h.elim (· hi) (· hj)
    intro i hi j hj hne ha
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact aux (hts u.2) (hts v.2) h ha
    · exact aux (hts v.2) (hts u.2) h ha.symm

private theorem valid_table (n : ℕ) (bs : Bits) :
    Valid n (edgesOfBits n bs).length (table (edgesOfBits n bs)) := by
  intro j hj
  unfold table
  rw [List.getD_eq_getElem _ _ hj]
  exact edge_increasing (List.getElem_mem hj)

/-! ### Generating the network on bit strings -/

private def headerStep : Bool → Bool → Bool × Bits
  | true, true => (true, [true, true])
  | true, false => (false, [false])
  | false, x => (false, [x])

private def header := scan headerStep (fun _ => []) true

private theorem header_eq (n : ℕ) (x : Bits) :
    header (List.replicate n true ++ false :: x) = delimit (List.replicate n true) ++ x := by
  have rest : scan headerStep (fun _ => []) false x = x := by
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, headerStep, ih]
  induction n with
  | zero => simp [header, scan, headerStep, rest, delimit]
  | succ n ih => simpa [header, scan, headerStep, List.replicate_succ, delimit] using ih

private def readEdges (s : Bits) (j : ℕ) : ℕ × ℕ :=
  let p := frameAt (encodeNat j) s
  (decodeNat (firstFrame p), decodeNat (afterFrame p))

private theorem readEdges_eq (es : Edges) : readEdges (bitEncode es) = table es := by
  funext j
  change readEdges ((es.map bitEncode).map delimit).flatten j = _
  simp only [readEdges, frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat, table]
  by_cases h : j < es.length
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map,
      List.getD_eq_getElem _ _ h]
    change (decodeNat (firstFrame (delimit (encodeNat es[j].1) ++ encodeNat es[j].2)),
      decodeNat (afterFrame (delimit (encodeNat es[j].1) ++ encodeNat es[j].2))) = _
    rw [firstFrame_delimit, afterFrame_delimit, decode_encodeNat, decode_encodeNat]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
    rfl

private abbrev Binary (f : Bits → ℕ) := IsPolyTime fun s => encodeNat (f s)

private theorem countBinary {n : Bits → ℕ} (h : PolyCount n) : Binary n := h.binary

private theorem Binary.add {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary fun x => f x + g x := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

private theorem Binary.mul {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    Binary fun x => f x * g x := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

private theorem constB (n : ℕ) : Binary fun _ => n := polyConst _

private theorem polyRecord {f g : Bits → ℕ} (hf : Binary f) (hg : Binary g) :
    IsPolyTime fun s => delimit (bitEncode (f s, g s, (1 : ℕ))) :=
  (polyPack hf (polyPack hg (polyConst (bitEncode (1 : ℕ))))).comp polyDelimit

private def block (n m : ℕ) (es : Bits) (w : Wire) :=
  delimit (bitEncode (record n m (readEdges es) w))

private theorem block_row {n m i j : Bits → ℕ} (hn : PolyCount n) (hm : PolyCount m)
    (hi : Binary i) (hj : PolyCount j) :
    Binary (fun s => label (n s) (m s) (pre (i s) (j s))) ∧
    Binary (fun s => label (n s) (m s) (post (i s) (j s))) := by
  have x := (constB 2).mul ((countBinary (hn.mul hj)).add hi)
  have y := countBinary ((PolyCount.const 2).mul hm)
  exact ⟨((constB 4).add y).add x, ((constB 5).add y).add x⟩

private theorem polyGates {n m j : Bits → ℕ} {es : Bits → Bits} (hn : PolyCount n)
    (hm : PolyCount m) (hj : PolyCount j) (he : IsPolyTime es) :
    IsPolyTime fun s => (gates (j s)).flatMap (block (n s) (m s) (es s)) := by
  have hs := polyFrameAt hj.binary he
  have h₁ : Binary (fun s => (readEdges (es s) (j s)).1) := by
    have h := polyEncodeAdd (hs.comp polyFirstFrame) (polyConst (encodeNat 0))
    simpa only [Binary, readEdges, BinaryNatEncoding.bitEncode_nat, Function.comp_def,
      decode_encodeNat, Nat.add_zero] using h
  have h₂ : Binary (fun s => (readEdges (es s) (j s)).2) := by
    have h := polyEncodeAdd (hs.comp polyAfterFrame) (polyConst (encodeNat 0))
    simpa only [Binary, readEdges, BinaryNatEncoding.bitEncode_nat, Function.comp_def,
      decode_encodeNat, Nat.add_zero] using h
  have u := (constB 4).add ((constB 2).mul (countBinary hj))
  have v := (constB 5).add ((constB 2).mul (countBinary hj))
  obtain ⟨x, y⟩ := block_row hn hm h₁ hj
  obtain ⟨z, t⟩ := block_row hn hm h₂ hj
  simp only [gates, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyAppend (polyRecord (constB 2) u) (polyAppend (polyRecord v (constB 3))
    (polyAppend (polyRecord u x) (polyAppend (polyRecord u z)
      (polyAppend (polyRecord y v) (polyRecord t v)))))

private theorem countAfter {n : Bits → ℕ} (hn : PolyCount n) :
    PolyCount (fun s => n (afterFrame s)) := polyAfterFrame.comp hn

private theorem polyGrid {n m j : Bits → ℕ} {es : Bits → Bits} (hn : PolyCount n)
    (hm : PolyCount m) (hj : PolyCount j) :
    IsPolyTime fun s => (List.range (n s)).flatMap fun i =>
      block (n s) (m s) (es s) (bar i (j s)) ++ block (n s) (m s) (es s) (link i (j s)) := by
  apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange (f := fun s i =>
    block (n s) (m s) (es s) (bar i (j s)) ++ block (n s) (m s) (es s) (link i (j s))) hn
  have hi := countBinary (PolyCount.length polyFirstFrame)
  obtain ⟨x, y⟩ := block_row (countAfter hn) (countAfter hm) hi (countAfter hj)
  have z := (block_row (countAfter hn) (countAfter hm) hi
    ((countAfter hj).add (PolyCount.const 1))).1
  exact polyAppend (polyRecord x y) (polyRecord y z)

private theorem polyNetwork {k n m : Bits → ℕ} {es : Bits → Bits} (hk : PolyCount k)
    (hn : PolyCount n) (hm : PolyCount m) (he : IsPolyTime es) :
    IsPolyTime fun s => bitEncode (network (k s) (n s) (m s) (readEdges (es s))) := by
  have hs := (((PolyCount.const 4).add ((PolyCount.const 2).mul hm)).add
    ((PolyCount.const 2).mul (hn.mul (hm.add (PolyCount.const 1))))).binary
  have rows : IsPolyTime fun s => (List.range (n s)).flatMap fun i =>
      block (n s) (m s) (es s) (start i) ++ block (n s) (m s) (es s) (finish i) := by
    apply Cslib.Complexity.PolynomialEncoding.polyFlatMapRange (f := fun s i =>
      block (n s) (m s) (es s) (start i) ++ block (n s) (m s) (es s) (finish i)) hn
    have r {j : Bits → ℕ} (hj : PolyCount j) := block_row (countAfter hn) (countAfter hm)
      (countBinary (PolyCount.length polyFirstFrame)) hj
    exact polyAppend (polyRecord (constB 0) (r (PolyCount.const 0)).1)
      (polyRecord (r (countAfter hm)).1 (constB 1))
  have cols := Cslib.Complexity.PolynomialEncoding.polyFlatMapRange (f := fun s j =>
    (gates j).flatMap (block (n s) (m s) (es s)) ++ (List.range (n s)).flatMap fun i =>
      block (n s) (m s) (es s) (bar i j) ++ block (n s) (m s) (es s) (link i j)) hm
    (polyAppend (polyGates (countAfter hn) (countAfter hm) (PolyCount.length polyFirstFrame)
      (polyAfterFrame.comp he)) (polyGrid (countAfter hn) (countAfter hm)
        (PolyCount.length polyFirstFrame)))
  have arcs : IsPolyTime fun s => bitEncode ((wires (n s) (m s)).map
      (record (n s) (m s) (readEdges (es s)))) := by
    simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map,
      wires, List.flatMap_append, List.flatMap_assoc, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    exact polyAppend (polyAppend (polyConst (delimit (bitEncode ((0 : ℕ), (1 : ℕ), (1 : ℕ))) ++
      delimit (bitEncode ((2 : ℕ), (3 : ℕ), (1 : ℕ))))) rows) cols
  exact polyPack hs (polyPack arcs (polyPack
    (polyPack (polyConst (bitEncode (0 : ℕ))) (polyPack (polyConst (bitEncode (1 : ℕ)))
      (hk.add (PolyCount.const 1)).binary))
    (polyPack (polyConst (bitEncode (2 : ℕ))) (polyPack (polyConst (bitEncode (3 : ℕ)))
      (hm.add (PolyCount.const 1)).binary))))

private theorem emitter : ∃ emit : Bits → Bits, IsPolyTime emit ∧
    ∀ k n bs, bs.length = (pairs n).length →
      emit (encodeKG k n bs) = bitEncode (network k n (edgesOfBits n bs).length
        (table (edgesOfBits n bs))) := by
  let edges (x : Bits) := firstFrame (afterFrame (cliqueToDensest x))
  have hu : IsPolyTime header := polyScan _ _ _
  have he : IsPolyTime edges := (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  have hmark : IsPolyTime (fun x => frameMarks (edges x)) := he.comp (polyScan marksStep _ false)
  refine ⟨_, polyNetwork (PolyCount.length (hu.comp polyFirstFrame))
    (PolyCount.length (((hu.comp polyAfterFrame).comp hu).comp polyFirstFrame))
    (PolyCount.length hmark) he, ?_⟩
  intro k n bs hb
  have hy : cliqueToDensest (encodeKG k n bs) = delimit (encodeNat n) ++
      (delimit (bitEncode (edgesOfBits n bs)) ++ bitEncode (k, k.choose 2)) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    rfl
  have count (es : Edges) : (frameMarks (bitEncode es)).length = es.length := by
    change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
    simp only [frameMarks_frames, List.length_replicate, List.length_map]
  simp only [Function.comp_apply, edges, hy, firstFrame_delimit, afterFrame_delimit,
    count, readEdges_eq]
  simp only [encodeKG, header_eq, firstFrame_delimit, afterFrame_delimit, List.length_replicate]

private theorem shaped (x : Bits) : ∃ k n bs, flipKG (reduceClique x) = encodeKG k n bs ∧
    bs.length = (pairs n).length := by
  unfold reduceClique
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact ⟨1, 0, [], rfl, rfl⟩
  | some φ =>
    simp only [toClique, flipKG, decodeKG_encodeKG]
    exact ⟨_, _, _, rfl, by simp [cliqueBits]⟩

/-- **SAT reduces to UNDIRECTED TWO-COMMODITY INTEGRAL FLOW.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND39]; Even, Itai, and Shamir
(1976). -/
public theorem satDec_polyManyOneRed_undirectedTwoCommodityIntegralFlow :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec undirectedTwoCommodityIntegralFlowDec := by
  obtain ⟨emit, hp, he⟩ := emitter
  refine ⟨emit ∘ flipKG ∘ reduceClique, (isPolyTime_reduceClique.comp isPolyTime_flipKG).comp hp,
    fun x => ?_⟩
  rw [satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG]
  obtain ⟨k, n, bs, hx, hb⟩ := shaped x
  rw [Bool.eq_iff_iff]
  simp only [Function.comp_apply, hx, he k n bs hb, independent_iff hb,
    undirectedTwoCommodityIntegralFlowDec, bitDecode_bitEncode, decide_eq_true_eq,
    network_iff (valid_table n bs)]
  exact ⟨route_of_independent (valid_table n bs), independent_of_route (valid_table n bs)⟩

end MetaMathlibExt.Complexity.NPComplete.UndirectedTwoCommodityIntegralFlow
