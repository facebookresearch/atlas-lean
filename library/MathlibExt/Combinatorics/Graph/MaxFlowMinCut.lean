/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section
namespace MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted

/-! # Max-flow min-cut theorem

Proves the finite directed max-flow min-cut theorem with explicit definitions of
feasible flow, conservation, flow value, and cut capacity. For symmetric real capacities,
the cut identities also support maximum adjacency in undirected graphs; the monotonicity
of the singleton deficit additionally assumes nonnegative capacities.

## References

* L. R. Ford, Jr. and D. R. Fulkerson, *Maximal Flow Through a Network*, Canadian Journal of
  Mathematics 8 (1956), 399–404, Theorem 1 (p. 400).
* Mechthild Stoer and Frank Wagner, *A Simple Min-Cut Algorithm*, Journal of the ACM 44(4)
  (1997), 585–591, §2, `MinimumCutPhase`, for the total weight from a vertex to a set.
-/

/-- **Feasible flow.** Let $V$ be a finite set, $c : V \times V \to \mathbb{R}$ a capacity
function and $s, t \in V$. A function $f : V \times V \to \mathbb{R}$ is a feasible $s$-$t$ flow
for $c$ if $0 \le f(u, v) \le c(u, v)$ for all $u, v \in V$ and $f$ is conserved at every vertex
$v \ne s, t$, that is, $\sum_{u \in V} f(u, v) = \sum_{w \in V} f(v, w)$. -/
def IsFeasibleFlow {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) (f : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ f u v) ∧
  (∀ u v, f u v ≤ cap u v) ∧
  (∀ v, v ≠ s → v ≠ t → ∑ u : V, f u v = ∑ w : V, f v w)

/-- **Flow value.** For a finite set $V$, a vertex $s \in V$ and a function
$f : V \times V \to \mathbb{R}$, the value of $f$ is its net outflow from the source $s$,
$\sum_{v \in V} f(s, v) - \sum_{u \in V} f(u, s)$. -/
def flowValue {V : Type*} [Fintype V] [DecidableEq V]
    (s : V) (f : V → V → ℝ) : ℝ :=
  (∑ v : V, f s v) - ∑ u : V, f u s

/-- **Source–sink cut.** For a finite set $V$ and vertices $s, t \in V$, an $s$-$t$ cut is a
subset $S \subseteq V$ with $s \in S$ and $t \notin S$. -/
def IsSTCut {V : Type*} [Fintype V] [DecidableEq V]
    (s t : V) (S : Finset V) : Prop :=
  s ∈ S ∧ t ∉ S

/-- On a finite vertex type with decidable equality, a finset `S` is an `s`-`t` cut exactly when
`s ∈ S` and `t ∉ S`. -/
theorem isSTCut_iff {V : Type*} [Fintype V] [DecidableEq V] {s t : V} {S : Finset V} :
    IsSTCut s t S ↔ s ∈ S ∧ t ∉ S := Iff.rfl

/-- **Cut capacity.** Let $V$ be a finite set and $c : V \times V \to \mathbb{R}$ a capacity
function. The capacity of a subset $S \subseteq V$ is the total capacity of the arcs leaving $S$,
$\sum_{u \in S} \sum_{v \in V \setminus S} c(u, v)$. -/
def cutCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ (Finset.univ : Finset V) \ S, cap u v

section

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Capacity of a singleton cut.** For a finite vertex type `V` with decidable equality,
any real capacity function `w : V → V → ℝ`, and a vertex `x`, the capacity of `{x}` is the
sum of the capacities of the arcs from `x` to every vertex other than `x`. -/
theorem cutCapacity_singleton (w : V → V → ℝ) (x : V) :
    cutCapacity w {x} = ∑ v ∈ univ \ {x}, w x v := by
  simp only [cutCapacity, sum_singleton]

/-- **Complementary cuts of a symmetric capacity function.** For a finite vertex type `V`
with decidable equality, if the real capacities satisfy `w u v = w v u` for every pair of
vertices, the cut capacity of any subset `S` equals that of its complement. The weights
need not be nonnegative. -/
theorem cutCapacity_compl_of_symmetric {w : V → V → ℝ}
    (hsym : ∀ u v, w u v = w v u) (S : Finset V) :
    cutCapacity w S = cutCapacity w (univ \ S) := by
  simp only [cutCapacity, sdiff_sdiff_self_left, univ_inter]
  calc
    (∑ u ∈ S, ∑ v ∈ univ \ S, w u v) = ∑ v ∈ univ \ S, ∑ u ∈ S, w u v := sum_comm
    _ = ∑ v ∈ univ \ S, ∑ u ∈ S, w v u :=
      sum_congr rfl fun v _ => sum_congr rfl fun u _ => hsym u v

/-- **Cut capacity of an insertion minus the singleton cut.** Let `V` be a finite type with
decidable equality, `w : V → V → ℝ` a symmetric real capacity function, `S` a subset of `V`,
and `x ∉ S`. The capacity of `S ∪ {x}` minus that of `{x}` is the capacity of `S` minus twice
the total weight from `x` to `S`. Signed weights are allowed. -/
theorem cutCapacity_insert_sub_singleton {w : V → V → ℝ}
    (hsym : ∀ u v, w u v = w v u) {S : Finset V} {x : V} (hx : x ∉ S) :
    cutCapacity w (insert x S) - cutCapacity w {x} =
      cutCapacity w S - 2 * ∑ v ∈ S, w x v := by
  let C := univ \ insert x S
  have hxC : x ∉ C := by simp [C]
  have hS : univ \ S = insert x C := by
    ext v
    by_cases hv : v = x
    · subst v
      simp [hx]
    · simp [C, hv]
  have hX : univ \ {x} = S ∪ C := by
    ext v
    by_cases hv : v = x
    · subst v
      simp [hx, hxC]
    · by_cases hmem : v ∈ S <;> simp [C, hv, hmem]
  have hdisj : Disjoint S C := disjoint_left.mpr fun v hv => by simp [C, hv]
  calc
    cutCapacity w (insert x S) - cutCapacity w {x} =
        (∑ v ∈ C, w x v) + (∑ u ∈ S, ∑ v ∈ C, w u v) -
          ((∑ v ∈ S, w x v) + ∑ v ∈ C, w x v) := by
      rw [cutCapacity_singleton, hX, sum_union hdisj]
      simp only [cutCapacity, sum_insert hx]
      rfl
    _ = cutCapacity w S - 2 * ∑ v ∈ S, w x v := by
      rw [cutCapacity, hS]
      simp_rw [sum_insert hxC]
      rw [sum_add_distrib]
      have hswap : (∑ v ∈ S, w v x) = ∑ v ∈ S, w x v :=
        sum_congr rfl fun v _ => hsym v x
      rw [hswap]
      linarith only

/-- **The singleton deficit of a cut is monotone.** Let `V` be a finite vertex type with
decidable equality and `w : V → V → ℝ` a symmetric capacity function with nonnegative entries.
For every `x : V`, the sum of the capacities of `S` and `{x}` minus the capacity of `S ∪ {x}`
is monotone under inclusion on subsets `S` not containing `x`. -/
theorem cutCapacity_singleton_deficit_mono {w : V → V → ℝ}
    (hsym : ∀ u v, w u v = w v u) (hw : ∀ u v, 0 ≤ w u v) (x : V) :
    MonotoneOn (fun S : Finset V =>
      cutCapacity w S + cutCapacity w {x} - cutCapacity w (insert x S)) {S | x ∉ S} := by
  intro S hxS T hxT hST
  have hsum : (∑ v ∈ S, w x v) ≤ ∑ v ∈ T, w x v :=
    sum_le_sum_of_subset_of_nonneg hST fun v _ _ => hw x v
  linarith only [cutCapacity_insert_sub_singleton hsym hxS,
    cutCapacity_insert_sub_singleton hsym hxT, hsum]

end

/-- **Flow across a cut.** Let $V$ be a finite set, $s, t \in V$, and
$f : V \times V \to \mathbb{R}$ a function conserved at every vertex $v \ne s, t$, that is,
$\sum_{u \in V} f(u, v) = \sum_{w \in V} f(v, w)$; no sign or capacity condition is imposed. Then
for every subset $S \subseteq V$ with $s \in S$ and $t \notin S$, the flow value
$\sum_{v \in V} f(s, v) - \sum_{u \in V} f(u, s)$ of $f$ equals
$\sum_{u \in S} \sum_{v \in V \setminus S} f(u, v) -
\sum_{u \in S} \sum_{v \in V \setminus S} f(v, u)$, the flow leaving $S$ minus the flow
entering $S$. -/
theorem cutFlow_eq {V : Type*} [Fintype V] [DecidableEq V]
    (s t : V) (f : V → V → ℝ)
    (hcons : ∀ v, v ≠ s → v ≠ t → ∑ u : V, f u v = ∑ w : V, f v w)
    (S : Finset V) (hs : s ∈ S) (ht : t ∉ S) :
    flowValue s f = (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v) -
      (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f v u) := by
  have hsplit_out : ∀ v : V, (∑ w : V, f v w) =
      (∑ w ∈ S, f v w) + ∑ w ∈ Finset.univ \ S, f v w := by
    intro v
    have h := Finset.sum_sdiff (Finset.subset_univ S) (f := fun w => f v w)
    rw [add_comm]
    exact h.symm
  have hsplit_in : ∀ v : V, (∑ u : V, f u v) =
      (∑ u ∈ S, f u v) + ∑ u ∈ Finset.univ \ S, f u v := by
    intro v
    have h := Finset.sum_sdiff (Finset.subset_univ S) (f := fun u => f u v)
    rw [add_comm]
    exact h.symm
  have hrest : ∑ v ∈ S.erase s, ((∑ w : V, f v w) - (∑ u : V, f u v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    rw [Finset.mem_erase] at hv
    exact sub_eq_zero.mpr (hcons v hv.1 (fun heq => ht (heq ▸ hv.2))).symm
  have hsum : ∑ v ∈ S, ((∑ w : V, f v w) - (∑ u : V, f u v)) = flowValue s f := by
    rw [← Finset.add_sum_erase S _ hs, hrest, add_zero]
    rfl
  have hexpand : ∑ v ∈ S, ((∑ w : V, f v w) - (∑ u : V, f u v)) =
      ((∑ v ∈ S, ∑ w ∈ S, f v w) + (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v)) -
      ((∑ v ∈ S, ∑ u ∈ S, f u v) + (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f v u)) := by
    have h1 : ∀ v : V, ((∑ w : V, f v w) - (∑ u : V, f u v)) =
        ((∑ w ∈ S, f v w) + ∑ w ∈ Finset.univ \ S, f v w) -
        ((∑ u ∈ S, f u v) + ∑ u ∈ Finset.univ \ S, f u v) := by
      intro v
      rw [hsplit_out v, hsplit_in v]
    rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_sub_distrib]
    congr 1 <;> rw [Finset.sum_add_distrib]
  have hSS : (∑ v ∈ S, ∑ w ∈ S, f v w) = (∑ v ∈ S, ∑ u ∈ S, f u v) := Finset.sum_comm
  rw [hexpand, hSS, add_sub_add_left_eq_sub] at hsum
  exact hsum.symm

/-- **Weak duality for flows and cuts.** Let $V$ be a finite set, $c : V \times V \to \mathbb{R}$
a capacity function and $s, t \in V$. If $f$ is a feasible $s$-$t$ flow for $c$ and $S$ is an
$s$-$t$ cut, then the flow value of $f$ is at most the capacity of $S$ for $c$. -/
theorem flowValue_le_cutCapacity {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) (f : V → V → ℝ)
    (hf : IsFeasibleFlow cap s t f) (S : Finset V) (hS : IsSTCut s t S) :
    flowValue s f ≤ cutCapacity cap S := by
  obtain ⟨hs, ht⟩ := hS
  rw [cutFlow_eq s t f hf.2.2 S hs ht]
  obtain ⟨h0, hcaple, hcons⟩ := hf
  unfold cutCapacity
  have hle : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v) ≤
      ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v := by
    apply Finset.sum_le_sum
    intro u _
    apply Finset.sum_le_sum
    intro v _
    exact hcaple u v
  have hnn : 0 ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f v u := by
    apply Finset.sum_nonneg
    intro u _
    apply Finset.sum_nonneg
    intro v _
    exact h0 v u
  linarith

/-- The feasible set is compact (closed subset of a product of intervals). -/
private theorem feasible_isCompact {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) :
    IsCompact {f : V → V → ℝ | IsFeasibleFlow cap s t f} := by
  have hE : IsCompact (Set.pi Set.univ
      (fun u : V => Set.pi Set.univ (fun v : V => Set.Icc 0 (cap u v)))) :=
    isCompact_univ_pi (fun u => isCompact_univ_pi (fun v => isCompact_Icc))
  have hC : IsClosed (⋂ v : V, ⋂ _ : v ≠ s, ⋂ _ : v ≠ t,
      {f : V → V → ℝ | (∑ u : V, f u v) = ∑ w : V, f v w}) := by
    apply isClosed_iInter
    intro v
    apply isClosed_iInter
    intro _
    apply isClosed_iInter
    intro _
    apply isClosed_eq
    · exact continuous_finsetSum Finset.univ
        (fun u _ => (continuous_apply v).comp (continuous_apply u))
    · exact continuous_finsetSum Finset.univ
        (fun w _ => (continuous_apply w).comp (continuous_apply v))
  have hsub : {f : V → V → ℝ | IsFeasibleFlow cap s t f} =
      (Set.pi Set.univ (fun u : V => Set.pi Set.univ (fun v : V => Set.Icc 0 (cap u v)))) ∩
      (⋂ v : V, ⋂ _ : v ≠ s, ⋂ _ : v ≠ t,
        {f : V → V → ℝ | (∑ u : V, f u v) = ∑ w : V, f v w}) := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ,
      forall_true_left, Set.mem_Icc, Set.mem_iInter]
    constructor
    · rintro ⟨h0, hle, hcons⟩
      exact ⟨fun u v => ⟨h0 u v, hle u v⟩, fun v hvs hvt => hcons v hvs hvt⟩
    · rintro ⟨h0le, hcons⟩
      exact ⟨fun u v => (h0le u v).1, fun u v => (h0le u v).2,
        fun v hvs hvt => hcons v hvs hvt⟩
  rw [hsub]
  exact hE.inter_right hC

/-- The flow value is continuous in the flow. -/
private theorem continuous_flowValue {V : Type*} [Fintype V] [DecidableEq V] (s : V) :
    Continuous (fun f : V → V → ℝ => flowValue s f) := by
  unfold flowValue
  apply Continuous.sub
  · exact continuous_finsetSum Finset.univ
      (fun v _ => (continuous_apply v).comp (continuous_apply s))
  · exact continuous_finsetSum Finset.univ
      (fun u _ => (continuous_apply s).comp (continuous_apply u))

/-- A maximal feasible flow exists. -/
private theorem exists_max_flow {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (hcap : ∀ u v, 0 ≤ cap u v) (s t : V) :
    ∃ f : V → V → ℝ, IsFeasibleFlow cap s t f ∧
      ∀ f' : V → V → ℝ, IsFeasibleFlow cap s t f' → flowValue s f' ≤ flowValue s f := by
  have hne : {f : V → V → ℝ | IsFeasibleFlow cap s t f}.Nonempty := by
    refine ⟨0, fun u v => le_refl 0, fun u v => hcap u v, fun v _ _ => by simp⟩
  obtain ⟨f, hmem, hmax⟩ :=
    (feasible_isCompact cap s t).exists_isMaxOn hne (continuous_flowValue s).continuousOn
  exact ⟨f, hmem, fun f' hf' => hmax hf'⟩

/-- Vertices reachable from `s` along residual edges (the future min cut). -/
private def ReachableFrom {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s : V) (f : V → V → ℝ) (a : V) : Prop :=
  ∃ (k : ℕ) (w : ℕ → V), w 0 = s ∧
    (∀ i, i < k → f (w i) (w (i + 1)) < cap (w i) (w (i + 1)) ∨ 0 < f (w (i + 1)) (w i)) ∧
    w k = a

/-- A residual step extends a residual walk. -/
private theorem reachable_extend {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s : V) (f : V → V → ℝ) (u w : V)
    (hu : ReachableFrom cap s f u)
    (huw : f u w < cap u w ∨ 0 < f w u) :
    ReachableFrom cap s f w := by
  obtain ⟨k, v, h0v, hstepv, hkv⟩ := hu
  refine ⟨k + 1, Function.update v (k + 1) w, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (show (0 : ℕ) ≠ k + 1 by omega)]
    exact h0v
  · intro i hi
    rcases eq_or_lt_of_le (show i ≤ k by omega) with heq | hlt
    · rw [heq]
      have e1 : Function.update v (k + 1) w k = v k :=
        Function.update_of_ne (show k ≠ k + 1 by omega) _ _
      have e2 : Function.update v (k + 1) w (k + 1) = w := Function.update_self _ _ _
      rw [e1, e2, hkv]
      exact huw
    · have e1 : Function.update v (k + 1) w i = v i :=
        Function.update_of_ne (show i ≠ k + 1 by omega) _ _
      have e2 : Function.update v (k + 1) w (i + 1) = v (i + 1) :=
        Function.update_of_ne (show i + 1 ≠ k + 1 by omega) _ _
      rw [e1, e2]
      exact hstepv i hlt
  · exact Function.update_self _ _ _

/-- Augmenting along a residual walk strictly increases the flow value. -/
private theorem exists_augmenting_flow {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (s t : V) (hst : s ≠ t)
    (f : V → V → ℝ) (hf : IsFeasibleFlow cap s t f)
    (n : ℕ) (vv : ℕ → V) (hstart : vv 0 = s)
    (hstep : ∀ i, i < n →
      f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1)) ∨
      0 < f (vv (i + 1)) (vv i))
    (hend : vv n = t) :
    ∃ f' : V → V → ℝ, IsFeasibleFlow cap s t f' ∧ flowValue s f < flowValue s f' := by
  classical
  obtain ⟨h0, hle, hcons⟩ := hf
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact absurd (hstart.symm.trans hend) hst
    · exact hpos
  have hnpos : n ≠ 0 := by omega
  let forward (i : ℕ) := f (vv i) (vv (i + 1)) < cap (vv i) (vv (i + 1))
  let gap (i : ℕ) :=
    if forward i then cap (vv i) (vv (i + 1)) - f (vv i) (vv (i + 1))
    else f (vv (i + 1)) (vv i)
  have hgap_pos : ∀ i, i < n → 0 < gap i := by
    intro i hi
    unfold gap
    split
    · exact sub_pos.mpr ‹forward i›
    · exact (hstep i hi).resolve_left ‹¬ forward i›
  have hIm_nonempty : (Finset.image gap (Finset.range n)).Nonempty := by
    rw [Finset.image_nonempty, Finset.nonempty_range_iff]
    exact hnpos
  set m : ℝ := (Finset.image gap (Finset.range n)).min' hIm_nonempty with hm
  have hm_pos : 0 < m := by
    obtain ⟨i, hi, hmi⟩ := Finset.mem_image.mp (Finset.min'_mem _ hIm_nonempty)
    have hpos := hgap_pos i (Finset.mem_range.mp hi)
    rw [hm, ← hmi]
    exact hpos
  have hm_le : ∀ i, i ∈ Finset.range n → m ≤ gap i := by
    intro i hi
    rw [hm]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem gap hi)
  set δ : ℝ := m / ((n : ℝ) + 1) with hδ
  have hδ_pos : 0 < δ := by
    simp only [hδ]
    exact div_pos hm_pos (by positivity)
  have hfrac : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    exact le_add_of_nonneg_right zero_le_one
  have hnnδ : (n : ℝ) * δ ≤ m := by
    calc (n : ℝ) * δ = m * ((n : ℝ) / ((n : ℝ) + 1)) := by simp only [hδ]; ring
      _ ≤ m * 1 := mul_le_mul_of_nonneg_left hfrac (le_of_lt hm_pos)
      _ = m := mul_one m
  let increase (i : ℕ) (a b : V) := vv i = a ∧ vv (i + 1) = b ∧ forward i
  let cancel (i : ℕ) (a b : V) := vv i = b ∧ vv (i + 1) = a ∧ ¬ forward i
  let d (i : ℕ) (a b : V) :=
    (if increase i a b then δ else 0) - (if cancel i a b then δ else 0)
  let Δ (a b : V) := ∑ i ∈ Finset.range n, d i a b
  let f' (a b : V) := f a b + Δ a b
  -- Sending flow forward and cancelling reverse flow give the same net outflow per step.
  have hbal : ∀ c, (∑ b, Δ c b) - (∑ u, Δ u c) =
      (if vv 0 = c then δ else (0 : ℝ)) - (if vv n = c then δ else 0) := by
    intro c
    simp only [Δ, Finset.sum_comm (s := Finset.univ)]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_range_sub' (fun i => if vv i = c then δ else 0) n]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : forward i <;> simp [d, increase, cancel, hi, ite_and, neg_add_eq_sub]
  -- Even if the walk repeats an arc, the total change is at most the smallest gap.
  have hΔ : ∀ a b, |Δ a b| ≤ m := by
    intro a b
    calc
      |Δ a b| ≤ ∑ i ∈ Finset.range n, |d i a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range n, δ := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold d
        split_ifs <;> simp [abs_of_pos hδ_pos, hδ_pos.le]
      _ ≤ m := by simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hnnδ
  have hle' : ∀ a b, f' a b ≤ cap a b := by
    intro a b
    by_cases hF : ∃ i ∈ Finset.range n, increase i a b
    · obtain ⟨i, hi, rfl, rfl, hlt⟩ := hF
      apply add_le_of_le_sub_left
      refine (abs_le.mp (hΔ _ _)).2.trans ?_
      simpa only [gap, ite_eq_left hlt] using hm_le i hi
    · refine (add_le_of_nonpos_right ?_).trans (hle a b)
      refine Finset.sum_nonpos fun i hi => ?_
      have hni : ¬ increase i a b := fun h => hF ⟨i, hi, h⟩
      simp only [d, ite_eq_right hni, zero_sub, neg_nonpos]
      split
      · exact hδ_pos.le
      · exact le_rfl
  have h0' : ∀ a b, 0 ≤ f' a b := by
    intro a b
    by_cases hB : ∃ i ∈ Finset.range n, cancel i a b
    · obtain ⟨i, hi, rfl, rfl, hback⟩ := hB
      apply neg_le_iff_add_nonneg'.mp
      refine le_trans (neg_le_neg ?_) (abs_le.mp (hΔ _ _)).1
      simpa only [gap, ite_eq_right hback] using hm_le i hi
    · refine add_nonneg (h0 a b) (Finset.sum_nonneg fun i hi => ?_)
      have hni : ¬ cancel i a b := fun h => hB ⟨i, hi, h⟩
      simp only [d, ite_eq_right hni, sub_zero]
      split
      · exact hδ_pos.le
      · exact le_rfl
  have hcons' : ∀ a, a ≠ s → a ≠ t → (∑ u, f' u a) = ∑ w, f' a w := by
    intro a has hat
    have hbal_a := hbal a
    simp [hstart, hend, has.symm, hat.symm, sub_eq_zero] at hbal_a
    simp only [f', Finset.sum_add_distrib, hcons a has hat, hbal_a]
  have hval : flowValue s f < flowValue s f' := by
    have hbal_s := hbal s
    simp [hstart, hend, hst.symm] at hbal_s
    simp only [flowValue, f', Finset.sum_add_distrib, add_sub_add_comm, hbal_s]
    exact lt_add_of_pos_right _ hδ_pos
  exact ⟨f', ⟨h0', hle', hcons'⟩, hval⟩

/--
**Max-flow min-cut theorem.** Let $V$ be a finite set, $c : V \times V \to \mathbb{R}$ a capacity
function with $c(u, v) \ge 0$ for all $u, v \in V$, and $s, t \in V$ with $s \ne t$. Then there is
a feasible $s$-$t$ flow $f$ for $c$ whose value is at least the value of every feasible $s$-$t$
flow for $c$ and at most the capacity of every $s$-$t$ cut, and there is an $s$-$t$ cut whose
capacity equals the value of $f$. In other words, the maximum value of a feasible $s$-$t$ flow
equals the minimum capacity of an $s$-$t$ cut.

Proves `Wanted` entry `max_flow_min_cut`.

Source: L. R. Ford and D. R. Fulkerson, Canad. J. Math. 8 (1956), 399-404, DOI
10.4153/CJM-1956-045-5.
-/
theorem max_flow_min_cut
    {V : Type*} [Fintype V] [DecidableEq V]
    (cap : V → V → ℝ) (hcap : ∀ u v, 0 ≤ cap u v)
    (s t : V) (hst : s ≠ t) :
    ∃ f : V → V → ℝ, IsFeasibleFlow cap s t f ∧
      (∀ f' : V → V → ℝ, IsFeasibleFlow cap s t f' → flowValue s f' ≤ flowValue s f) ∧
      (∀ S : Finset V, IsSTCut s t S → flowValue s f ≤ cutCapacity cap S) ∧
      ∃ S : Finset V, IsSTCut s t S ∧ flowValue s f = cutCapacity cap S := by
  obtain ⟨f, hf, hmax⟩ := exists_max_flow cap hcap s t
  have ⟨h0, hle, hcons⟩ := hf
  classical
  set S : Finset V := Finset.univ.filter (ReachableFrom cap s f) with hS
  have hsS : s ∈ S := by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, fun _ => s, rfl, fun i hi => absurd hi (by omega), rfl⟩
  have htS : t ∉ S := by
    intro ht
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨k, w, h0w, hstepw, hkw⟩ := ht
    obtain ⟨f', hff', hlt⟩ := exists_augmenting_flow cap s t hst f hf k w h0w hstepw hkw
    exact (not_lt.mpr (hmax f' hff')) hlt
  have hsat : ∀ u ∈ S, ∀ w ∈ Finset.univ \ S, f u w = cap u w ∧ f w u = 0 := by
    intro u hu w hw
    have huR : ReachableFrom cap s f u := by
      simpa only [hS, Finset.mem_filter, Finset.mem_univ, true_and] using hu
    have hne : u ≠ w := by
      intro heq
      rw [← heq] at hw
      exact (Finset.mem_sdiff.mp hw).2 hu
    constructor
    · by_contra hcon
      have hlt : f u w < cap u w := lt_of_le_of_ne (hle u w) hcon
      have hRw : ReachableFrom cap s f w := reachable_extend cap s f u w huR (Or.inl hlt)
      have hmem : w ∈ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hRw
      exact (Finset.mem_sdiff.mp hw).2 hmem
    · by_contra hcon
      have hpos : 0 < f w u := lt_of_le_of_ne' (h0 w u) hcon
      have hRw : ReachableFrom cap s f w := reachable_extend cap s f u w huR (Or.inr hpos)
      have hmem : w ∈ S := by
        simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hRw
      exact (Finset.mem_sdiff.mp hw).2 hmem
  have heq : flowValue s f = cutCapacity cap S := by
    have hcf := cutFlow_eq s t f hf.2.2 S hsS htS
    rw [hcf]
    unfold cutCapacity
    have hfwd : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f u v) =
        ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, cap u v := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro w hw
      exact (hsat u hu w hw).1
    have hbwd : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, f v u) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      apply Finset.sum_eq_zero
      intro w hw
      exact (hsat u hu w hw).2
    rw [hfwd, hbwd, sub_zero]
  exact ⟨f, hf, hmax, fun S' hS' => flowValue_le_cutCapacity cap s t f hf S' hS', S, ⟨hsS, htS⟩,
    heq⟩

end MathlibExt.Combinatorics.Graph.MaxFlowMinCutWanted
