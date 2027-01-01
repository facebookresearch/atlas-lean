/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MetricTSP
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.NumberTheory.Harmonic.Defs
import CSLibExt.Algorithms.Lean.Approximation.MetricTSPMatching
import CSLibExt.Algorithms.Lean.Approximation.SetCover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Order
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joining each new point to its nearest earlier point

**Question.** Points of a metric space arrive one at a time, and each new point must be joined
at once to the points already there. The greedy rule joins it to its nearest earlier point. How
much more than an optimal network can the total length be?

The points arrive in the order of a list $V = (v_0, \dots, v_{n-1})$ of $n$ points, with distances
$d$ that are symmetric, zero on the diagonal, nonnegative and satisfy the triangle inequality.
Each new point $v_i$ pays its distance to its nearest earlier point, $\min_{j < i} d(v_j, v_i)$,
and the first point pays $0$. $H_n = 1 + 1/2 + \dots + 1/n$ is the $n$-th harmonic number.

* `greedyCost`: the total payment of the points of a list, in its order.
* `greedyCost_le_harmonic_mul_tourCost`: for such distances, distinct points and every closed tour
  through them, the greedy cost is at most $H_n - 1$ times the cost of the tour.
* `greedyCost_le_two_harmonic_mul_weight`: for such distances, distinct points and every tree
  spanning them, in particular a minimum one, the greedy cost is at most $2(H_n - 1)$ times the
  weight of the tree.
* `dyadicOrder`, `greedyCost_dyadicOrder`: on the real line, the $2^k + 1$ points $0$, $1$, then
  the odd multiples of $1/2$, $1/4$, …, $1/2^k$, each level from left to right, have greedy cost
  exactly $1 + k/2$, while the tour through them from left to right and back costs $2$.

**Reading.** The greedy network is never longer than $H_n - 1$ times a closed tour, and
$H_n - 1 \le \ln n$ by Mathlib's `harmonic_le_one_add_log`. On the dyadic points, with
$n = 2^k + 1$, its ratio to the tour from left to right and back is
$1/2 + k/4 = 1/2 + \log_2(n - 1)/4$.

## References

* M. Imase and B. M. Waxman, *Dynamic Steiner tree problem*, SIAM Journal on Discrete Mathematics
  4 (1991).
-/

@[expose] public section

open Finset Cslib.Algorithms.Lean.MetricTSP

namespace Cslib.Algorithms.Lean.Online.GreedyConnection

variable {α : Type*}

/-- **Cost of joining each new point to its nearest earlier point.** For distances $d$ on a set
and a list $V = (v_0, \dots, v_{n-1})$ of points, given in their order of arrival, the point $v_i$
pays its distance to its nearest earlier point, the infimum of $d(v_j, v_i)$ over $j < i$; an
infimum over no earlier point is $0$ by Lean's convention, so the first point pays $0$. The greedy
cost is the total payment

$$\sum_{i < n} \min_{j < i} d(v_j, v_i).$$

Source: introduced here. -/
noncomputable def greedyCost (d : α → α → ℝ) (V : List α) : ℝ :=
  ∑ a : Fin V.length, ⨅ b : Fin a, d V[(b : ℕ)] V[(a : ℕ)]

/-! ### A bound on sums of values from the number of larger values -/

-- If each value is at most `T` over one more than the number of values at least as large, the
-- sum of `m` values is at most `T (H_{m+1} - 1)`.
private theorem sum_le_harmonic {ι : Type*} (a : ι → ℝ) (T : ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∀ s : Finset ι, (∀ i ∈ s, ((#{j ∈ s | a i ≤ a j} : ℝ) + 1) * a i ≤ T) →
      ∑ i ∈ s, a i ≤ ((harmonic (#s + 1) : ℝ) - 1) * T := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i₀, hi₀, hmin⟩ := s.exists_min_image a hne
    have hcount : #{j ∈ s | a i₀ ≤ a j} = #s := by
      rw [filter_true_of_mem fun j hj => hmin j hj]
    have h₀ := hs i₀ hi₀
    rw [hcount] at h₀
    set s' := s.erase i₀ with hs'
    have hcard : #s' + 1 = #s := card_erase_add_one hi₀
    have hsub : s' ⊂ s := erase_ssubset hi₀
    have ih' := ih s' hsub fun i hi => by
      have hi' : i ∈ s := mem_of_mem_erase hi
      refine le_trans ?_ (hs i hi')
      refine mul_le_mul_of_nonneg_right ?_ (ha i)
      have : #{j ∈ s' | a i ≤ a j} ≤ #{j ∈ s | a i ≤ a j} :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      exact_mod_cast Nat.add_le_add_right this 1
    rw [hcard] at ih'
    rw [← add_sum_erase s a hi₀]
    have hpos : (0 : ℝ) < #s + 1 := by positivity
    have hle : a i₀ ≤ T / (#s + 1) := by
      rw [le_div_iff₀ hpos]
      linarith
    have hH : (harmonic (#s + 1) : ℝ) = harmonic #s + 1 / (#s + 1) := by
      rw [harmonic_succ]
      push_cast
      ring
    rw [hH]
    have : ((harmonic #s : ℝ) + 1 / (#s + 1) - 1) * T =
        ((harmonic #s : ℝ) - 1) * T + T / (#s + 1) := by ring
    linarith

/-! ### Payments of the points -/

section Payments

variable {d : α → α → ℝ} {V : List α}

-- A point pays at most its distance to each earlier point.
private theorem payment_le (i : Fin V.length) (j : Fin i) :
    ⨅ j : Fin i, d V[(j : ℕ)] V[(i : ℕ)] ≤ d V[(j : ℕ)] V[(i : ℕ)] :=
  ciInf_le (Finite.bddBelow_range _) j

-- Payments are nonnegative for nonnegative distances.
private theorem payment_nonneg (hd : ∀ x y, 0 ≤ d x y) (i : Fin V.length) :
    0 ≤ ⨅ j : Fin i, d V[(j : ℕ)] V[(i : ℕ)] :=
  Real.iInf_nonneg fun _ => hd _ _

-- The first point pays nothing.
private theorem payment_zero (i : Fin V.length) (hi : (i : ℕ) = 0) :
    ⨅ j : Fin i, d V[(j : ℕ)] V[(i : ℕ)] = 0 := by
  have : IsEmpty (Fin i) := by rw [hi]; infer_instance
  exact Real.iInf_of_isEmpty _

end Payments

/-! ### Tours through points that are far apart -/

-- A walk whose consecutive points are distinct points of a set at pairwise distance at least `c`
-- costs at least `c` per step.
private theorem length_mul_le_pathFrom {d : α → α → ℝ} {c : ℝ} {L : List α}
    (hL : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → c ≤ d u v) :
    ∀ (M : List α) (x : α), x ∈ L → (∀ y ∈ M, y ∈ L) → M.Nodup → M.head? ≠ some x →
      M.length * c ≤ pathFrom d x M
  | [], x, _, _, _, _ => by simp [pathFrom]
  | y :: M, x, hx, hM, hnd, hhead => by
    have hxy : x ≠ y := fun h => hhead (by simp [h])
    have hy : y ∈ L := hM y (by simp)
    have hrec := length_mul_le_pathFrom hL M y hy (fun z hz => hM z (by simp [hz]))
      (List.nodup_cons.1 hnd).2 (by
        intro h
        exact (List.nodup_cons.1 hnd).1 (List.mem_of_mem_head? h))
    simp only [List.length_cons, pathFrom]
    have := hL x hx y hy hxy
    push_cast
    linarith

-- A closed tour through at least two distinct points at pairwise distance at least `c` costs at
-- least `c` times the number of points.
private theorem length_mul_le_tourCost {d : α → α → ℝ} {c : ℝ} {L : List α} (hnd : L.Nodup)
    (h2 : 2 ≤ L.length) (hL : ∀ u ∈ L, ∀ v ∈ L, u ≠ v → c ≤ d u v) :
    L.length * c ≤ tourCost d L := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, L = x :: t := by
    cases L with
    | nil => simp at h2
    | cons x t => exact ⟨x, t, rfl⟩
  obtain ⟨y, t', rfl⟩ : ∃ y t', t = y :: t' := by
    cases t with
    | nil => simp at h2
    | cons y t' => exact ⟨y, t', rfl⟩
  have hx : x ∉ y :: t' := (List.nodup_cons.1 hnd).1
  have hnd' : (y :: t' ++ [x]).Nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_cons.1 hnd).2, List.nodup_singleton x, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    rintro rfl
    exact hx (hb ▸ ha)
  have h := length_mul_le_pathFrom hL (y :: t' ++ [x]) x (by simp)
    (fun z hz => by
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hz ⊢
      tauto) hnd' (by
      intro hh
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
      exact hx (by simp [hh]))
  have hlen : (((x :: y :: t').length : ℕ) : ℝ) = (((y :: t' ++ [x]).length : ℕ) : ℝ) := by simp
  rw [hlen]
  exact h

/-! ### The bound against tours -/

/-- **For distances that are symmetric, zero on the diagonal, nonnegative and satisfy the triangle
inequality, every list of n distinct points and every closed tour through them, the total
distance from each new point to its nearest earlier point is at most H_n − 1 times the cost of
the tour, H_n being the n-th harmonic number.** Let $d$ be such distances and let
$V = (v_0, \dots, v_{n-1})$ be a list of distinct points, given in their order of arrival. Each
point $v_i$ pays $\min_{j < i} d(v_j, v_i)$, and the first point pays $0$. Let $H$ be a closed
tour through the points of $V$, a permutation of the list $V$, with cost the sum of the
distances between consecutive points of $H$ and from its last point back to its first. Then

$$\sum_{i < n} \min_{j < i} d(v_j, v_i) \le (H_n - 1)\, \mathrm{cost}(H),$$

where $H_n = 1 + 1/2 + \dots + 1/n$. For $n = 0$ both sides are $0$.

Source: M. Imase and B. M. Waxman, *Dynamic Steiner tree problem*, SIAM Journal on Discrete
Mathematics 4 (1991), in substance; the bound against tours with the constant $H_n - 1$ is derived
here. -/
theorem greedyCost_le_harmonic_mul_tourCost {d : α → α → ℝ} (hd : IsMetricCost d)
    {V H : List α} (hH : IsTour V H) :
    greedyCost d V ≤ ((harmonic V.length : ℝ) - 1) * tourCost d H := by
  classical
  obtain ⟨hV, hperm⟩ := hH
  rcases Nat.eq_zero_or_pos V.length with h0 | hpos
  · have hVnil : V = [] := List.length_eq_zero_iff.1 h0
    subst hVnil
    have hHnil : H = [] := List.Perm.eq_nil hperm
    subst hHnil
    simp [greedyCost, tourCost]
  have hHnd : H.Nodup := hperm.nodup_iff.2 hV
  let a : Fin V.length → ℝ := fun i => ⨅ j : Fin i, d V[(j : ℕ)] V[(i : ℕ)]
  let i₀ : Fin V.length := ⟨0, hpos⟩
  -- The payers: every point but the first.
  let s : Finset (Fin V.length) := univ.erase i₀
  have hsum : greedyCost d V = ∑ i ∈ s, a i := by
    rw [greedyCost, ← add_sum_erase univ _ (mem_univ i₀)]
    have : a i₀ = 0 := payment_zero i₀ rfl
    simp only [a] at this
    rw [this, zero_add]
  have hcard : #s + 1 = V.length := by
    have := card_erase_of_mem (mem_univ i₀)
    rw [card_univ, Fintype.card_fin] at this
    simp only [s]
    omega
  have hinj : Function.Injective fun j : Fin V.length => V[(j : ℕ)] := by
    intro j j' h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hV).1 h)
  -- Points paying at least as much as a payer, with the first point, are far apart.
  have hkey : ∀ i ∈ s, ((#{j ∈ s | a i ≤ a j} : ℝ) + 1) * a i ≤ tourCost d H := by
    intro i hi
    have hi0 : i ≠ i₀ := (mem_erase.1 hi).1
    let S : Finset (Fin V.length) := insert i₀ {j ∈ s | a i ≤ a j}
    have h0S : i₀ ∉ ({j ∈ s | a i ≤ a j} : Finset (Fin V.length)) := by
      simp [s]
    have hSc : #S = #{j ∈ s | a i ≤ a j} + 1 := card_insert_of_notMem h0S
    -- The points of `S`, listed in the order of the tour.
    let P : Finset α := S.image fun j : Fin V.length => V[(j : ℕ)]
    have hPc : #P = #S := card_image_of_injective _ hinj
    let W := H.filter fun x => x ∈ P
    have hWsub : W.Sublist H := List.filter_sublist
    have hWnd : W.Nodup := hHnd.sublist hWsub
    have hWmem : ∀ x, x ∈ W ↔ x ∈ P := by
      intro x
      simp only [W, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
      intro hx
      obtain ⟨j, -, rfl⟩ := mem_image.1 hx
      exact hperm.mem_iff.2 (List.getElem_mem _)
    have hWlen : W.length = #S := by
      rw [← hPc, ← List.toFinset_card_of_nodup hWnd]
      congr 1
      ext x
      simp [hWmem]
    -- The later of two points of `S` pays at least the payment of `i`.
    have hlate : ∀ p q : Fin V.length, q ∈ S → (p : ℕ) < q → a i ≤ d V[(p : ℕ)] V[(q : ℕ)] := by
      intro p q hq hpq
      have hq' : q ∈ ({j ∈ s | a i ≤ a j} : Finset (Fin V.length)) := by
        rcases mem_insert.1 hq with h | h
        · exact absurd (by rw [h]) (Nat.pos_iff_ne_zero.1 (lt_of_le_of_lt (Nat.zero_le _) hpq))
        · exact h
      exact (mem_filter.1 hq').2.trans (payment_le q ⟨p, hpq⟩)
    have hfar : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → a i ≤ d u v := by
      intro u hu v hv huv
      obtain ⟨j, hj, rfl⟩ := mem_image.1 ((hWmem u).1 hu)
      obtain ⟨j', hj', rfl⟩ := mem_image.1 ((hWmem v).1 hv)
      have hjj : (j : ℕ) ≠ j' := fun h => huv (by rw [Fin.ext h])
      rcases lt_or_gt_of_ne hjj with h | h
      · exact hlate j j' hj' h
      · rw [hd.symm]
        exact hlate j' j hj h
    have h2 : 2 ≤ W.length := by
      rw [hWlen, hSc]
      have : 1 ≤ #{j ∈ s | a i ≤ a j} := card_pos.2 ⟨i, mem_filter.2 ⟨hi, le_rfl⟩⟩
      omega
    have hW := length_mul_le_tourCost hWnd h2 hfar
    have hWH := tourCost_le_tourCost_of_sublist hd.nonneg hd.triangle hWsub
    rw [hWlen, hSc] at hW
    push_cast at hW
    linarith
  have h := sum_le_harmonic a _ (fun i => payment_nonneg hd.nonneg i) s hkey
  rw [hcard] at h
  rw [hsum]
  exact h

/-- **For distances that are symmetric, zero on the diagonal, nonnegative and satisfy the triangle
inequality, every list of n distinct points and every tree spanning them, in particular a minimum
spanning tree, the total distance from each new point to its nearest earlier point is at most
2(H_n − 1) times the weight of the tree.** Let $d$ be
distances that are symmetric, zero on the diagonal, nonnegative and satisfy the triangle
inequality, and let $V = (v_0, \dots, v_{n-1})$ be a list of distinct points in their order of
arrival. Let $T$ be a rooted tree whose vertices are the points of $V$, each once, with weight
$w(T)$ the total distance along its edges. Then

$$\sum_{i < n} \min_{j < i} d(v_j, v_i) \le 2 (H_n - 1)\, w(T).$$

Source: M. Imase and B. M. Waxman, *Dynamic Steiner tree problem*, SIAM Journal on Discrete
Mathematics 4 (1991), in substance; the bound against spanning trees with the constant
$2(H_n - 1)$ is derived here. -/
theorem greedyCost_le_two_harmonic_mul_weight {d : α → α → ℝ} (hd : IsMetricCost d) {V : List α}
    {r : α} {F : Forest α} (hT : IsSpanning V r F) :
    greedyCost d V ≤ 2 * ((harmonic V.length : ℝ) - 1) * F.weight d r := by
  have hH : IsTour V (r :: F.preorder) := ⟨hT.1, hT.2⟩
  have h1 := greedyCost_le_harmonic_mul_tourCost hd hH
  have h2 := tourCost_preorder_le hd r F
  rw [two_nsmul] at h2
  have hlen : 1 ≤ V.length := by
    rw [← hT.2.length_eq]
    simp
  have hHn : (1 : ℝ) ≤ harmonic V.length := by
    have h1 := Cslib.Algorithms.Lean.TimeM.harmonic_le_harmonic hlen
    have h0 : harmonic 1 = 1 := by simp [harmonic]
    rw [h0] at h1
    exact_mod_cast h1
  calc greedyCost d V ≤ ((harmonic V.length : ℝ) - 1) * tourCost d (r :: F.preorder) := h1
    _ ≤ ((harmonic V.length : ℝ) - 1) * (F.weight d r + F.weight d r) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = 2 * ((harmonic V.length : ℝ) - 1) * F.weight d r := by ring

/-! ### Points of the unit interval in dyadic order -/

/-- **Dyadic order of points of the unit interval.** For $k \in \mathbb{N}$, the list of the
$2^k + 1$ reals $0$, $1$, then the odd multiples of $1/2$, $1/4$, …, $1/2^k$, each level from
left to right: after the points of order $k$ come the points $(2m + 1)/2^{k+1}$ for
$m = 0, 1, \dots, 2^k - 1$.

Source: introduced here. -/
noncomputable def dyadicOrder : ℕ → List ℝ
  | 0 => [0, 1]
  | k + 1 => dyadicOrder k ++ (List.range (2 ^ k)).map fun m : ℕ => (2 * m + 1 : ℝ) / 2 ^ (k + 1)

-- One more point pays its distance to its nearest earlier point.
private theorem greedyCost_append_singleton (d : α → α → ℝ) (L : List α) (x : α) :
    greedyCost d (L ++ [x]) = greedyCost d L + ⨅ j : Fin L.length, d L[(j : ℕ)] x := by
  have hlen : L.length + 1 = (L ++ [x]).length := by simp
  rw [greedyCost, ← Fin.sum_congr' _ hlen, Fin.sum_univ_castSucc, greedyCost]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    refine iInf_congr fun j => ?_
    have hj : (j : ℕ) < L.length := lt_trans j.isLt i.isLt
    simp [List.getElem_append_left hj]
  · refine iInf_congr fun j => ?_
    simp [List.getElem_append_left]

-- An infimum over a nonempty list that is attained.
private theorem iInf_eq_of_attained {d : α → α → ℝ} {L : List α} {x : α} {c : ℝ}
    (hne : L ≠ []) (hle : ∀ y ∈ L, c ≤ d y x) (hat : ∃ y ∈ L, d y x = c) :
    ⨅ j : Fin L.length, d L[(j : ℕ)] x = c := by
  have : Nonempty (Fin L.length) := ⟨⟨0, List.length_pos_iff.2 hne⟩⟩
  obtain ⟨y, hy, hyc⟩ := hat
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
  refine le_antisymm ?_ (le_ciInf fun j => hle _ (List.getElem_mem _))
  rw [← hyc]
  exact ciInf_le (Finite.bddBelow_range _) (⟨j, hj⟩ : Fin L.length)

-- The points of the dyadic order of `k` are the multiples of `1/2^k` in `[0, 1]`.
private theorem mem_dyadicOrder {y : ℝ} :
    ∀ k : ℕ, y ∈ dyadicOrder k ↔ ∃ a : ℕ, a ≤ 2 ^ k ∧ y = a / 2 ^ k
  | 0 => by
    simp only [dyadicOrder, List.mem_cons, List.not_mem_nil, or_false, pow_zero, div_one]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by norm_num, by norm_num⟩
      · exact ⟨1, le_rfl, by norm_num⟩
    · rintro ⟨a, ha, rfl⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 ha with rfl | rfl <;> simp
  | k + 1 => by
    rw [dyadicOrder, List.mem_append, mem_dyadicOrder k, List.mem_map]
    have hpos : (0 : ℝ) < 2 ^ k := by positivity
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨m, hm, rfl⟩)
      · refine ⟨2 * a, by rw [pow_succ]; omega, ?_⟩
        push_cast
        rw [pow_succ]
        field_simp
      · refine ⟨2 * m + 1, ?_, by push_cast; rfl⟩
        have := List.mem_range.1 hm
        rw [pow_succ]
        omega
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, rfl | rfl⟩ := Nat.even_or_odd' b
      · left
        refine ⟨a, by rw [pow_succ] at hb; omega, ?_⟩
        push_cast
        rw [pow_succ]
        field_simp
      · right
        refine ⟨a, List.mem_range.2 ?_, by push_cast; rfl⟩
        rw [pow_succ] at hb
        omega

-- The dyadic order lists distinct points.
private theorem nodup_dyadicOrder : ∀ k : ℕ, (dyadicOrder k).Nodup
  | 0 => by simp [dyadicOrder]
  | k + 1 => by
    rw [dyadicOrder, List.nodup_append]
    refine ⟨nodup_dyadicOrder k, (List.nodup_range).map fun m m' h => ?_, ?_⟩
    · have hpos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
      rw [div_left_inj₀ hpos.ne'] at h
      exact_mod_cast (by linarith : (m : ℝ) = m')
    · intro y hy z hz hyz
      obtain ⟨a, -, rfl⟩ := (mem_dyadicOrder k).1 hy
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hz
      have hpos : (0 : ℝ) < 2 ^ k := by positivity
      rw [pow_succ, div_eq_div_iff hpos.ne' (by positivity)] at hyz
      have : (2 * a : ℝ) = 2 * m + 1 := by
        have h2 : (a : ℝ) * (2 ^ k * 2) = (2 * a) * 2 ^ k := by ring
        rw [h2] at hyz
        exact mul_right_cancel₀ hpos.ne' hyz
      have : 2 * a = 2 * m + 1 := by exact_mod_cast this
      omega

-- The distance between two different multiples of `1/2^(k+1)`.
private theorem le_abs_div_sub {b c : ℕ} (k : ℕ) (hbc : b ≠ c) :
    1 / 2 ^ (k + 1) ≤ |(b : ℝ) / 2 ^ (k + 1) - c / 2 ^ (k + 1)| := by
  have hpos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  rw [← sub_div, abs_div, abs_of_pos hpos]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  rcases Nat.lt_or_gt_of_ne hbc with h | h
  · have : (b : ℝ) + 1 ≤ c := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]
    linarith
  · have : (c : ℝ) + 1 ≤ b := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    linarith

-- Adding the first `m` points of a level costs `m/2^(k+1)`.
private theorem greedyCost_level (k : ℕ) :
    ∀ m ≤ 2 ^ k, greedyCost (fun x y : ℝ => |x - y|)
        (dyadicOrder k ++ (List.range m).map fun m : ℕ => (2 * m + 1 : ℝ) / 2 ^ (k + 1)) =
      greedyCost (fun x y : ℝ => |x - y|) (dyadicOrder k) + m / 2 ^ (k + 1)
  | 0, _ => by simp
  | m + 1, hm => by
    set Lm := dyadicOrder k ++ (List.range m).map fun m : ℕ => (2 * m + 1 : ℝ) / 2 ^ (k + 1)
      with hLm
    set x : ℝ := (2 * m + 1 : ℝ) / 2 ^ (k + 1) with hx
    have hlist : dyadicOrder k ++ (List.range (m + 1)).map
        (fun m : ℕ => (2 * m + 1 : ℝ) / 2 ^ (k + 1)) = Lm ++ [x] := by
      rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc]
    have hzero : (0 : ℝ) ∈ dyadicOrder k := (mem_dyadicOrder k).2 ⟨0, by positivity, by simp⟩
    have hle : ∀ y ∈ Lm, 1 / 2 ^ (k + 1) ≤ (fun a b : ℝ => |a - b|) y x := by
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨a, -, rfl⟩ := (mem_dyadicOrder k).1 hy
        have := le_abs_div_sub k (b := 2 * a) (c := 2 * m + 1) (by omega)
        convert this using 2
        · push_cast
          rw [pow_succ]
          field_simp
        · push_cast; rfl
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hy
        have := le_abs_div_sub k (b := 2 * m' + 1) (c := 2 * m + 1)
          (by have := List.mem_range.1 hm'; omega)
        convert this using 2 <;> push_cast <;> rfl
    have hat : ∃ y ∈ Lm, (fun a b : ℝ => |a - b|) y x = 1 / 2 ^ (k + 1) := by
      refine ⟨m / 2 ^ k, List.mem_append_left _ ((mem_dyadicOrder k).2 ⟨m, by omega, rfl⟩), ?_⟩
      simp only [hx]
      rw [pow_succ, show (m : ℝ) / 2 ^ k = 2 * m / (2 ^ k * 2) by field_simp, ← sub_div,
        show (2 * m : ℝ) - (2 * m + 1) = -1 by ring, abs_div, abs_neg, abs_one,
        abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k * 2)]
    have hne : Lm ≠ [] := List.ne_nil_of_mem (List.mem_append_left _ hzero)
    have key := iInf_eq_of_attained (d := fun a b : ℝ => |a - b|) (x := x)
      (c := 1 / 2 ^ (k + 1)) hne hle hat
    have hsnoc := greedyCost_append_singleton (fun a b : ℝ => |a - b|) Lm x
    rw [key, greedyCost_level k m (by omega)] at hsnoc
    rw [hlist, hsnoc]
    push_cast
    ring

-- The dyadic order of `k` has greedy cost `1 + k/2`.
private theorem greedyCost_dyadicOrder_eq :
    ∀ k : ℕ, greedyCost (fun x y : ℝ => |x - y|) (dyadicOrder k) = 1 + k / 2
  | 0 => by
    have h : dyadicOrder 0 = ([] ++ [(0 : ℝ)]) ++ [1] := rfl
    rw [h, greedyCost_append_singleton, greedyCost_append_singleton]
    have h1 : ⨅ j : Fin ([] ++ [(0 : ℝ)]).length, |([] ++ [(0 : ℝ)])[(j : ℕ)] - 1| = 1 := by
      refine iInf_eq_of_attained (d := fun a b : ℝ => |a - b|) (L := [] ++ [(0 : ℝ)]) (x := 1)
        (by simp) (fun y hy => by simp at hy; simp [hy]) ⟨0, by simp⟩
    have : IsEmpty (Fin ([] : List ℝ).length) := inferInstanceAs (IsEmpty (Fin 0))
    rw [h1, Real.iInf_of_isEmpty]
    simp [greedyCost]
  | k + 1 => by
    have h := greedyCost_level k (2 ^ k) le_rfl
    rw [dyadicOrder, h, greedyCost_dyadicOrder_eq k, pow_succ]
    have hpos : (0 : ℝ) < 2 ^ k := by positivity
    push_cast
    field_simp
    ring

-- The walk from `0` along the multiples `1/N, 2/N, …, M/N` costs `M/N` and ends at `M/N`.
private theorem pathFrom_range (N : ℕ) :
    ∀ M : ℕ, pathFrom (fun x y : ℝ => |x - y|) ((0 : ℕ) / N : ℝ)
        ((List.range M).map fun m => ((m + 1 : ℕ) : ℝ) / N) = M / N ∧
      ((List.range M).map fun m => ((m + 1 : ℕ) : ℝ) / N).getLastD ((0 : ℕ) / N : ℝ) = M / N
  | 0 => by simp [pathFrom]
  | M + 1 => by
    obtain ⟨h1, h2⟩ := pathFrom_range N M
    rw [List.range_succ, List.map_append, List.map_singleton, pathFrom_append, h1, h2]
    refine ⟨?_, by simp⟩
    simp only [pathFrom, add_zero]
    rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    push_cast
    rw [show (M : ℝ) - (M + 1) = -1 by ring, abs_neg, abs_one]
    ring

/-- **The 2^k + 1 points 0, 1, then the odd multiples of 1/2, 1/4, …, 1/2^k of the real line,
each level from left to right, have greedy cost exactly 1 + k/2, while the tour through them from
left to right and back costs 2.** For $k \in \mathbb{N}$, let the points $0$, $1$, then the odd
multiples of $1/2$, of $1/4$, …, of $1/2^k$ arrive in this order, each level from left to right,
with the distance $|x - y|$. Joining each new point to its nearest earlier point costs exactly
$1 + k/2$: the point $1$ pays $1$, and each of the $2^{\ell - 1}$ points of level $\ell$ pays
$1/2^\ell$. The list of the multiples $0, 1/2^k, 2/2^k, \dots, 1$ of $1/2^k$ is a closed tour
through the same points, and it costs $2$.

Source: derived here. -/
theorem greedyCost_dyadicOrder (k : ℕ) :
    greedyCost (fun x y : ℝ => |x - y|) (dyadicOrder k) = 1 + k / 2 ∧
      IsTour (dyadicOrder k) ((List.range (2 ^ k + 1)).map fun m : ℕ => (m : ℝ) / 2 ^ k) ∧
      tourCost (fun x y : ℝ => |x - y|)
        ((List.range (2 ^ k + 1)).map fun m : ℕ => (m : ℝ) / 2 ^ k) = 2 := by
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨greedyCost_dyadicOrder_eq k, ⟨nodup_dyadicOrder k, ?_⟩, ?_⟩
  · refine (List.perm_ext_iff_of_nodup ((List.nodup_range).map fun m m' h => ?_)
      (nodup_dyadicOrder k)).2 fun y => ?_
    · rw [div_left_inj₀ hpos.ne'] at h
      exact_mod_cast h
    · rw [mem_dyadicOrder k, List.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, Nat.lt_succ_iff.1 (List.mem_range.1 ha), rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, List.mem_range.2 (Nat.lt_succ_of_le ha), rfl⟩
  · have hN : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; rfl
    obtain ⟨h1, h2⟩ := pathFrom_range (2 ^ k) (2 ^ k)
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [tourCost]
    have hfun : ((fun m : ℕ => (m : ℝ) / 2 ^ k) ∘ Nat.succ) =
        fun m : ℕ => ((m + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
      funext m
      simp [hN]
    rw [hfun, pathFrom_append, show ((0 : ℕ) : ℝ) / 2 ^ k = ((0 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) by
      rw [hN], h1, h2]
    simp only [pathFrom, add_zero]
    rw [div_self (by positivity)]
    norm_num

end Cslib.Algorithms.Lean.Online.GreedyConnection
