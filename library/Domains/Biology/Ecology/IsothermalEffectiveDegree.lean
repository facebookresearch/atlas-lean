/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simpson degree and effective degree of an isothermal graph

A weighted graph on a finite vertex set `V` is given by its weight matrix `W`, with
`w_ij = W i j`. In Allen, Lippner and Nowak (2019) the graph is connected and isothermal, with the
normalization `∑_j w_ij = 1` at every vertex `i`: the weights are symmetric and nonnegative, and the
weights out of each vertex are a probability distribution over its neighbours, the vertices joined
to it by an edge of positive weight.

`effectiveDegree` defines, in its `where` clause, the Simpson degree `κ_i = (∑_j w_ij²)⁻¹` of a
vertex, the coalescence times `τ_ij` and the remeeting times `τ_i = 1 + ∑_j w_ij τ_ij`, and then the
effective degree `κ̃ = (∑_i τ_i) / ∑_i τ_i κ_i⁻¹`.

## Main results

* `simpsonDegree_spec`: `κ_i` is the inverse probability that two neighbours drawn
  independently coincide; it is at most the number of neighbours `k_i`, with equality exactly when
  all edges at `i` have equal weight.
* `coalescenceTime_spec`: on a connected isothermal graph the coalescence-time equations have
  exactly one solution, which is nonnegative.
* `sum_remeetingTime_eq_card_sq`: `∑_i τ_i = N²`, so `κ̃ = N² / ∑_i τ_i κ_i⁻¹`.
* `effectiveDegree_mem_Icc`: `κ̃` lies between the least and the greatest Simpson degree.
* `effectiveDegree_of_isRegularOfDegree`: on an unweighted `k`-regular graph, `κ_i = k` and
  `κ̃ = k`.

## References

* B. Allen, G. Lippner and M. A. Nowak, *Evolutionary games on isothermal graphs*,
  Nat. Commun. 10 (2019), 5107, Eqs. (1), (3), (16), (18) and (19),
  <https://doi.org/10.1038/s41467-019-13006-7>.
-/

@[expose] public section

open Finset

namespace Domains.Biology.Ecology.IsothermalEffectiveDegree

variable {V : Type*} [Fintype V]

/-- **Simpson degree and effective degree of a weight matrix** (Allen, Lippner and Nowak 2019,
Eqs. (1) and (3)). Let $W$ be the weight matrix of a weighted graph on a finite vertex set $V$,
with entries $w_{ij}$. In the source the graph is connected and isothermal:
$w_{ij} = w_{ji} \ge 0$, $w_{ii} = 0$, $\sum_j w_{ij} = 1$ for every vertex $i$, and the edges of
positive weight form a connected graph. The definitions apply to every real matrix, with Lean's
conventions $0^{-1} = 0$ and $x / 0 = 0$: a vertex whose weights all vanish has $\kappa_i = 0$, and
$\tilde\kappa = 0$ when $\sum_i \tau_i \kappa_i^{-1} = 0$; neither case arises in the source's
setting. The results about the definitions state their hypotheses. The page [Simpson degree and
effective degree of an isothermal
graph](evolutionary-games-on-isothermal-graphs/simpson-degree-and-effective-degree.md) states the
definitions in the source's setting, with the source's claims about them.

* The **Simpson degree** of a vertex $i$ is $\kappa_i = \bigl(\sum_j w_{ij}^2\bigr)^{-1}$
  (`simpsonDegree`).
* The **coalescence times** $\tau_{ij}$ solve $\tau_{ii} = 0$ and
  $\tau_{ij} = 1 + \tfrac12 \sum_k (w_{ik} \tau_{jk} + w_{jk} \tau_{ik})$ for $i \ne j$
  (`IsCoalescenceTime`, the source's Eq. (16)). `coalescenceTime` is the solution when these
  equations have exactly one, as they have on a connected isothermal graph
  (`coalescenceTime_spec`), and $0$ otherwise.
* The **remeeting time** of a vertex $i$ is $\tau_i = 1 + \sum_j w_{ij} \tau_{ij}$
  (`remeetingTime`, the source's Eq. (18)).
* The **effective degree** is the $\tau$-weighted harmonic average of the Simpson degrees,
  $\tilde\kappa = \bigl(\sum_i \tau_i\bigr) / \sum_i \tau_i \kappa_i^{-1}$.

In the source, $\tau_{ij}$ is the expected time until two random walks started at $i$ and $j$
meet, where in each step one of the two walks, chosen with probability $\tfrac12$, moves from its
vertex $u$ to a vertex $v$ with probability $w_{uv}$, and $\tau_i$ is the expected remeeting time
of two such walks started at $i$; the source computes both from the equations above, which define
them here.

Source: B. Allen, G. Lippner and M. A. Nowak, "Evolutionary games on isothermal graphs",
Nat. Commun. 10 (2019) 5107, Eqs. (1), (3), (16) and (18). -/
noncomputable def effectiveDegree (W : Matrix V V ℝ) : ℝ :=
  (∑ i, remeetingTime W i) / ∑ i, remeetingTime W i * (simpsonDegree W i)⁻¹
where
  /-- The **Simpson degree** `κ_i = (∑_j w_ij²)⁻¹` of the vertex `i`. -/
  simpsonDegree (W : Matrix V V ℝ) (i : V) : ℝ := (∑ j, W i j ^ 2)⁻¹
  /-- `τ` solves the **coalescence-time equations** of `W`: `τ_ii = 0` for every vertex `i`, and
  `τ_ij = 1 + ½ ∑_k (w_ik τ_jk + w_jk τ_ik)` for all vertices `i ≠ j`. -/
  IsCoalescenceTime (W : Matrix V V ℝ) (τ : V → V → ℝ) : Prop :=
    (∀ i, τ i i = 0) ∧ ∀ i j, i ≠ j → τ i j = 1 + (∑ k, (W i k * τ j k + W j k * τ i k)) / 2
  /-- The **coalescence times** `τ_ij` of `W`: the solution of the coalescence-time equations when
  they have exactly one, and `0` otherwise. -/
  coalescenceTime (W : Matrix V V ℝ) : V → V → ℝ :=
    open Classical in
    if h : ∃! τ, IsCoalescenceTime W τ then h.exists.choose else 0
  /-- The **remeeting time** `τ_i = 1 + ∑_j w_ij τ_ij` of the vertex `i`. -/
  remeetingTime (W : Matrix V V ℝ) (i : V) : ℝ := 1 + ∑ j, W i j * coalescenceTime W i j

open effectiveDegree

namespace effectiveDegree

variable {W : Matrix V V ℝ}

-- A solution of the coalescence-time equations is symmetric.
theorem IsCoalescenceTime.symm {τ : V → V → ℝ} (hτ : IsCoalescenceTime W τ) (i j : V) :
    τ i j = τ j i := by
  by_cases hij : i = j
  · rw [hij]
  · rw [hτ.2 i j hij, hτ.2 j i (Ne.symm hij)]
    have : ∑ k, (W i k * τ j k + W j k * τ i k) = ∑ k, (W j k * τ i k + W i k * τ j k) :=
      Finset.sum_congr rfl fun k _ => add_comm _ _
    rw [this]

-- A solution of the coalescence-time equations of a nonnegative matrix with row sums `1` is
-- nonnegative: at a negative minimum off the diagonal, the equation would give a larger value.
theorem IsCoalescenceTime.nonneg (hnonneg : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, ∑ j, W i j = 1)
    {τ : V → V → ℝ} (hτ : IsCoalescenceTime W τ) (i j : V) : 0 ≤ τ i j := by
  by_contra! hneg
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image (Finset.univ : Finset (V × V))
    (fun p => τ p.1 p.2) ⟨(i, j), Finset.mem_univ _⟩
  have hmin (a b : V) : τ p.1 p.2 ≤ τ a b := hp (a, b) (Finset.mem_univ _)
  have hlt : τ p.1 p.2 < 0 := (hmin i j).trans_lt hneg
  have hne : p.1 ≠ p.2 := by
    intro h
    rw [h, hτ.1] at hlt
    exact lt_irrefl 0 hlt
  have hlow (a b : V) : τ p.1 p.2 ≤ ∑ k, W a k * τ b k :=
    calc τ p.1 p.2 = ∑ k, W a k * τ p.1 p.2 := by rw [← Finset.sum_mul, hrow, one_mul]
      _ ≤ ∑ k, W a k * τ b k :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hmin b k) (hnonneg a k)
  have h := hτ.2 p.1 p.2 hne
  rw [Finset.sum_add_distrib] at h
  linarith [hlow p.1 p.2, hlow p.2 p.1]

-- Off the diagonal, a solution of the coalescence-time equations of a nonnegative matrix with
-- row sums `1` is at least `1`.
theorem IsCoalescenceTime.one_le (hnonneg : ∀ i j, 0 ≤ W i j) (hrow : ∀ i, ∑ j, W i j = 1)
    {τ : V → V → ℝ} (hτ : IsCoalescenceTime W τ) {i j : V} (hij : i ≠ j) : 1 ≤ τ i j := by
  rw [hτ.2 i j hij]
  have : 0 ≤ ∑ k, (W i k * τ j k + W j k * τ i k) := Finset.sum_nonneg fun k _ =>
    add_nonneg (mul_nonneg (hnonneg i k) (hτ.nonneg hnonneg hrow j k))
      (mul_nonneg (hnonneg j k) (hτ.nonneg hnonneg hrow i k))
  linarith

/-- **Maximum principle.** On a connected isothermal graph, a function on pairs of vertices that
vanishes on the diagonal and satisfies the homogeneous coalescence-time equations off it is
nonpositive. At a positive maximum the equation at `(u, v)` forces the maximum at `(k, v)` for
every neighbour `k` of `u`, and a walk from `u` to `v` carries it to `(v, v)`. -/
private theorem le_zero_of_harmonic (hnonneg : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hrow : ∀ i, ∑ j, W i j = 1) (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected)
    {δ : V → V → ℝ} (hdiag : ∀ i, δ i i = 0)
    (hoff : ∀ i j, i ≠ j → δ i j = (∑ k, (W i k * δ j k + W j k * δ i k)) / 2) (i j : V) :
    δ i j ≤ 0 := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun p => δ p.1 p.2) Finset.univ_nonempty
  have hmax (a b : V) : δ a b ≤ δ p.1 p.2 := hp (a, b) (Finset.mem_univ _)
  have hsymmδ (a b : V) : δ a b = δ b a := by
    by_cases hab : a = b
    · rw [hab]
    · rw [hoff a b hab, hoff b a (Ne.symm hab)]
      have : ∑ k, (W a k * δ b k + W b k * δ a k) = ∑ k, (W b k * δ a k + W a k * δ b k) :=
        Finset.sum_congr rfl fun k _ => add_comm _ _
      rw [this]
  have hstep (u v : V) (huv : u ≠ v) (hu : δ u v = δ p.1 p.2) (k : V) (hk : 0 < W u k) :
      δ k v = δ p.1 p.2 := by
    have hle (a b : V) : ∑ l, W a l * δ b l ≤ δ p.1 p.2 :=
      calc ∑ l, W a l * δ b l ≤ ∑ l, W a l * δ p.1 p.2 :=
            Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hmax b l) (hnonneg a l)
        _ = δ p.1 p.2 := by rw [← Finset.sum_mul, hrow, one_mul]
    have h := hoff u v huv
    rw [Finset.sum_add_distrib] at h
    have h1 : ∑ l, W u l * δ v l = δ p.1 p.2 := by linarith [hle u v, hle v u]
    have hsum : ∑ l, W u l * (δ p.1 p.2 - δ v l) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hrow, one_mul, h1, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
      mul_nonneg (hnonneg u l) (sub_nonneg.mpr (hmax v l))).mp hsum k (Finset.mem_univ k)
    have hvk : δ p.1 p.2 - δ v k = 0 := (mul_eq_zero.mp hterm).resolve_left hk.ne'
    rw [hsymmδ k v]
    linarith
  have hwalk (u v : V) (q : (SimpleGraph.fromRel fun i j => 0 < W i j).Walk u v) :
      δ u v = δ p.1 p.2 → δ v v = δ p.1 p.2 := by
    induction q with
    | nil => exact id
    | @cons a b c hadj q ih =>
      intro ha
      by_cases hac : a = c
      · subst hac
        exact ha
      · apply ih
        have hpos : 0 < W a b := by
          rcases (SimpleGraph.fromRel_adj _ a b).mp hadj with ⟨-, h | h⟩
          · exact h
          · have h' : 0 < W b a := h
            rwa [hsymm.apply a b] at h'
        exact hstep a c hac ha b hpos
  by_contra! hpos
  have hM : 0 < δ p.1 p.2 := hpos.trans_le (hmax i j)
  have hne : p.1 ≠ p.2 := by
    intro h
    rw [h, hdiag] at hM
    exact lt_irrefl 0 hM
  obtain ⟨q⟩ := hconn.preconnected p.1 p.2
  have h := hwalk p.1 p.2 q rfl
  rw [hdiag] at h
  linarith

/-- The linear map `L` whose equation `L τ = b`, with `b_ii = 0` and `b_ij = 1` for `i ≠ j`, is
the system of coalescence-time equations. -/
private noncomputable def coalescenceMap [DecidableEq V] (W : Matrix V V ℝ) :
    (V → V → ℝ) →ₗ[ℝ] (V → V → ℝ) where
  toFun τ i j := if i = j then τ i j else τ i j - (∑ k, (W i k * τ j k + W j k * τ i k)) / 2
  map_add' σ τ := by
    funext i j
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · have : ∑ k, (W i k * (σ j k + τ j k) + W j k * (σ i k + τ i k)) =
          ∑ k, (W i k * σ j k + W j k * σ i k) + ∑ k, (W i k * τ j k + W j k * τ i k) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]
      ring
  map_smul' c τ := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rfl
    · have : ∑ k, (W i k * (c * τ j k) + W j k * (c * τ i k)) =
          c * ∑ k, (W i k * τ j k + W j k * τ i k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]
      ring

-- On a connected isothermal graph the coalescence-time equations have exactly one solution.
-- Uniqueness is the maximum principle `le_zero_of_harmonic`, applied to the difference of two
-- solutions and to its negative; existence follows, as an injective linear endomorphism of the
-- finite-dimensional space `V → V → ℝ` is surjective.
theorem existsUnique_isCoalescenceTime (hnonneg : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hrow : ∀ i, ∑ j, W i j = 1) (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) :
    ∃! τ, IsCoalescenceTime W τ := by
  classical
  have hharm {δ : V → V → ℝ} (hdiag : ∀ i, δ i i = 0)
      (hoff : ∀ i j, i ≠ j → δ i j = (∑ k, (W i k * δ j k + W j k * δ i k)) / 2) : δ = 0 := by
    funext i j
    refine le_antisymm (le_zero_of_harmonic hnonneg hsymm hrow hconn hdiag hoff i j) ?_
    have := le_zero_of_harmonic hnonneg hsymm hrow hconn (δ := fun a b => -δ a b)
      (fun a => by simp [hdiag a]) (fun a b hab => by
        rw [hoff a b hab, ← neg_div, ← Finset.sum_neg_distrib]
        exact congrArg (· / 2) (Finset.sum_congr rfl fun k _ => by ring)) i j
    simpa using this
  have hinj : Function.Injective (coalescenceMap W) := by
    refine (injective_iff_map_eq_zero (coalescenceMap W)).mpr fun δ hδ => ?_
    have hval (i j : V) : coalescenceMap W δ i j = 0 := by rw [hδ]; rfl
    refine hharm (fun i => by simpa [coalescenceMap] using hval i i) fun i j hij => ?_
    have := hval i j
    simp only [coalescenceMap, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte] at this
    linarith
  obtain ⟨τ, hτ⟩ := LinearMap.injective_iff_surjective.mp hinj (fun i j => if i = j then 0 else 1)
  have hval (i j : V) : coalescenceMap W τ i j = if i = j then 0 else 1 := by rw [hτ]
  have hsol : IsCoalescenceTime W τ := by
    refine ⟨fun i => by simpa [coalescenceMap] using hval i i, fun i j hij => ?_⟩
    have := hval i j
    simp only [coalescenceMap, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte] at this
    linarith
  refine ⟨τ, hsol, fun σ hσ => ?_⟩
  have h := hharm (δ := fun a b => σ a b - τ a b) (fun a => by simp [hσ.1 a, hsol.1 a])
    (fun a b hab => by
      show σ a b - τ a b = (∑ k, (W a k * (σ b k - τ b k) + W b k * (σ a k - τ a k))) / 2
      rw [hσ.2 a b hab, hsol.2 a b hab]
      have : ∑ k, (W a k * (σ b k - τ b k) + W b k * (σ a k - τ a k)) =
          ∑ k, (W a k * σ b k + W b k * σ a k) - ∑ k, (W a k * τ b k + W b k * τ a k) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]
      ring)
  funext a b
  have := congrFun (congrFun h a) b
  simp only [Pi.zero_apply] at this
  linarith

-- On a connected isothermal graph, `coalescenceTime W` solves the coalescence-time equations.
theorem isCoalescenceTime_coalescenceTime (hnonneg : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hrow : ∀ i, ∑ j, W i j = 1) (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) :
    IsCoalescenceTime W (coalescenceTime W) := by
  have h := existsUnique_isCoalescenceTime hnonneg hsymm hrow hconn
  unfold coalescenceTime
  split
  · next h' => exact h'.exists.choose_spec
  · next h' => exact absurd h h'

-- **Sum of the remeeting times of any solution** (Allen, Lippner and Nowak 2019, Eq. (19)).
-- For a symmetric matrix with row sums `1`, any solution `τ` of the coalescence-time equations has
-- `∑_i (1 + ∑_j w_ij τ_ij) = N²`. Summing the equations over all pairs, with their defect
-- `-(1 + ∑_k w_ik τ_ik)` on the diagonal, the coalescence-time terms cancel, as the column sums of
-- the matrix are `1` too.
theorem IsCoalescenceTime.sum_remeeting_eq_card_sq (hsymm : W.IsSymm) (hrow : ∀ i, ∑ j, W i j = 1)
    {τ : V → V → ℝ} (hτ : IsCoalescenceTime W τ) :
    ∑ i, (1 + ∑ j, W i j * τ i j) = (Fintype.card V : ℝ) ^ 2 := by
  classical
  have hcol (k : V) : ∑ i, W i k = 1 := by
    rw [← hrow k]
    exact Finset.sum_congr rfl fun i _ => hsymm.apply k i
  have he (i j : V) : τ i j - 1 - (∑ k, (W i k * τ j k + W j k * τ i k)) / 2 =
      if i = j then -(1 + ∑ k, W i k * τ i k) else 0 := by
    split_ifs with hij
    · subst hij
      rw [hτ.1 i]
      have : ∑ k, (W i k * τ i k + W i k * τ i k) = 2 * ∑ k, W i k * τ i k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]
      ring
    · rw [hτ.2 i j hij]
      ring
  have hA : ∑ i, ∑ j, ∑ k, W i k * τ j k = ∑ i, ∑ j, τ i j := by
    calc ∑ i, ∑ j, ∑ k, W i k * τ j k = ∑ i, ∑ k, W i k * ∑ j, τ j k := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k, (∑ i, W i k) * ∑ j, τ j k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ i, ∑ j, τ i j := by
          simp only [hcol, one_mul]
          exact Finset.sum_comm
  have hB : ∑ i, ∑ j, ∑ k, W j k * τ i k = ∑ i, ∑ j, τ i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, hcol, one_mul]
  have htot : ∑ i, ∑ j, (τ i j - 1 - (∑ k, (W i k * τ j k + W j k * τ i k)) / 2) =
      ∑ i, -(1 + ∑ k, W i k * τ i k) := by
    simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hlhs : ∑ i, ∑ j, (τ i j - 1 - (∑ k, (W i k * τ j k + W j k * τ i k)) / 2) =
      ∑ i, ∑ j, τ i j - (Fintype.card V : ℝ) ^ 2 -
        (∑ i, ∑ j, ∑ k, W i k * τ j k + ∑ i, ∑ j, ∑ k, W j k * τ i k) / 2 := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  rw [hlhs, hA, hB, Finset.sum_neg_distrib] at htot
  linarith

-- On a connected isothermal graph the remeeting times are at least `1`.
theorem one_le_remeetingTime (hnonneg : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hrow : ∀ i, ∑ j, W i j = 1) (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected)
    (i : V) : 1 ≤ remeetingTime W i := by
  have hτ := isCoalescenceTime_coalescenceTime hnonneg hsymm hrow hconn
  rw [remeetingTime]
  have : 0 ≤ ∑ j, W i j * coalescenceTime W i j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hnonneg i j) (hτ.nonneg hnonneg hrow i j)
  linarith

end effectiveDegree

/-- **Simpson degree and number of neighbours.** Let `i` be a vertex whose edge weights
`w_ij = W i j` are nonnegative and sum to `1`, let `κ_i = (∑_j w_ij²)⁻¹` be its Simpson degree, and
let `k_i = #{j | 0 < w_ij}` be its number of neighbours. Then

* `κ_i⁻¹ = ∑_{j, l} [j = l] w_ij w_il` is the probability that two neighbours, drawn independently
  with probability `w_ij` each, coincide;
* `κ_i ≤ k_i`;
* `κ_i = k_i` exactly when all edges at `i` have equal weight (`w_ij = w_il` whenever `0 < w_ij`
  and `0 < w_il`);
* and `κ_i < k_i` otherwise.

Source: B. Allen, G. Lippner and M. A. Nowak, "Evolutionary games on isothermal graphs",
Nat. Commun. 10 (2019) 5107, Results, "Model", Eq. (1) and the text after it. -/
theorem simpsonDegree_spec [DecidableEq V] {W : Matrix V V ℝ} {i : V}
    (hnonneg : ∀ j, 0 ≤ W i j) (hrow : ∑ j, W i j = 1) :
    (simpsonDegree W i)⁻¹ = (∑ j, ∑ l, if j = l then W i j * W i l else 0) ∧
      simpsonDegree W i ≤ #{j | 0 < W i j} ∧
      (simpsonDegree W i = #{j | 0 < W i j} ↔
        ∀ j l, 0 < W i j → 0 < W i l → W i j = W i l) ∧
      ((¬ ∀ j l, 0 < W i j → 0 < W i l → W i j = W i l) →
        simpsonDegree W i < #{j | 0 < W i j}) := by
  set s : Finset V := {j | 0 < W i j} with hs
  have hmem (j : V) : j ∈ s ↔ 0 < W i j := by simp [hs]
  have hsum : ∑ j ∈ s, W i j = 1 := by
    rw [hs, Finset.sum_filter_of_ne fun j _ hj => lt_of_le_of_ne (hnonneg j) (Ne.symm hj), hrow]
  have hsq : ∑ j, W i j ^ 2 = ∑ j ∈ s, W i j ^ 2 := by
    rw [hs, Finset.sum_filter_of_ne fun j _ hj =>
      lt_of_le_of_ne (hnonneg j) (Ne.symm (pow_ne_zero_iff two_ne_zero |>.mp hj))]
  have hne : s.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  have hk : (0 : ℝ) < #s := by exact_mod_cast Finset.card_pos.mpr hne
  have hcent : ∑ j ∈ s, (W i j - (#s : ℝ)⁻¹) ^ 2 = ∑ j ∈ s, W i j ^ 2 - (#s : ℝ)⁻¹ := by
    have h (j : V) : (W i j - (#s : ℝ)⁻¹) ^ 2 =
        W i j ^ 2 - 2 * (#s : ℝ)⁻¹ * W i j + ((#s : ℝ)⁻¹) ^ 2 := by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
      Finset.sum_const, nsmul_eq_mul]
    field_simp
    ring
  have hκ : simpsonDegree W i = (∑ j ∈ s, W i j ^ 2)⁻¹ := by rw [simpsonDegree, hsq]
  have hlow : (#s : ℝ)⁻¹ ≤ ∑ j ∈ s, W i j ^ 2 := by
    have : 0 ≤ ∑ j ∈ s, (W i j - (#s : ℝ)⁻¹) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    linarith
  have hle : simpsonDegree W i ≤ #s := by
    have := inv_anti₀ (inv_pos.mpr hk) hlow
    rwa [inv_inv, ← hκ] at this
  have hiff : simpsonDegree W i = #s ↔ ∀ j l, 0 < W i j → 0 < W i l → W i j = W i l := by
    rw [hκ, inv_eq_iff_eq_inv]
    refine (sub_eq_zero.symm).trans ?_
    rw [← hcent, Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _]
    constructor
    · intro h j l hj hl
      have hj' := pow_eq_zero_iff two_ne_zero |>.mp (h j ((hmem j).mpr hj))
      have hl' := pow_eq_zero_iff two_ne_zero |>.mp (h l ((hmem l).mpr hl))
      linarith
    · intro h j hj
      obtain ⟨j₀, hj₀⟩ := hne
      have hc (l : V) (hl : l ∈ s) : W i l = W i j₀ :=
        h l j₀ ((hmem l).mp hl) ((hmem j₀).mp hj₀)
      have hcard : (#s : ℝ) * W i j₀ = 1 := by
        rw [← hsum, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
      have hw : W i j₀ = (#s : ℝ)⁻¹ := by
        field_simp
        linarith
      rw [hc j hj, hw, sub_self, sq, mul_zero]
  refine ⟨?_, hle, hiff, fun h => lt_of_le_of_ne hle fun heq => h (hiff.mp heq)⟩
  rw [simpsonDegree, inv_inv]
  simp [sq]

/-- **Coalescence times on a connected isothermal graph.** Let the weights `w_ij = W i j` be
symmetric and nonnegative, with `∑_j w_ij = 1` for every vertex `i`, and let the edges of positive
weight form a connected graph. Then the coalescence-time equations `τ_ii = 0` and
`τ_ij = 1 + ½ ∑_k (w_ik τ_jk + w_jk τ_ik)` for `i ≠ j` have exactly one solution,
`coalescenceTime W`. It is symmetric (`τ_ij = τ_ji`) and nonnegative, `τ_ij ≥ 1` for `i ≠ j`, and
every remeeting time `τ_i = 1 + ∑_j w_ij τ_ij` is at least `1`.

Source: B. Allen, G. Lippner and M. A. Nowak, "Evolutionary games on isothermal graphs",
Nat. Commun. 10 (2019) 5107, Methods, "Coalescence and remeeting times", Eqs. (16) and (18),
which give the equations; the source does not state the other claims. -/
theorem coalescenceTime_spec {W : Matrix V V ℝ} (hnonneg : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (hrow : ∀ i, ∑ j, W i j = 1) (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) :
    (∀ τ, IsCoalescenceTime W τ ↔ τ = coalescenceTime W) ∧
      (∀ i j, coalescenceTime W i j = coalescenceTime W j i) ∧
      (∀ i j, 0 ≤ coalescenceTime W i j) ∧
      (∀ i j, i ≠ j → 1 ≤ coalescenceTime W i j) ∧
      ∀ i, 1 ≤ remeetingTime W i := by
  have hτ := isCoalescenceTime_coalescenceTime hnonneg hsymm hrow hconn
  refine ⟨fun τ => ⟨fun h => ?_, fun h => h ▸ hτ⟩, hτ.symm, hτ.nonneg hnonneg hrow,
    fun i j hij => hτ.one_le hnonneg hrow hij, one_le_remeetingTime hnonneg hsymm hrow hconn⟩
  exact (existsUnique_isCoalescenceTime hnonneg hsymm hrow hconn).unique h hτ

/-- **Sum of the remeeting times.** On a connected isothermal graph with `N` vertices (weights
`w_ij = w_ji ≥ 0` with `∑_j w_ij = 1` for every vertex `i`, whose edges of positive weight form a
connected graph), the remeeting times sum to `∑_i τ_i = N²`, so the effective degree is
`κ̃ = N² / ∑_i τ_i κ_i⁻¹`.

Source: B. Allen, G. Lippner and M. A. Nowak, "Evolutionary games on isothermal graphs",
Nat. Commun. 10 (2019) 5107, Methods, Eq. (19), and Results, "Condition for success", Eq. (3). -/
theorem sum_remeetingTime_eq_card_sq {W : Matrix V V ℝ} (hnonneg : ∀ i j, 0 ≤ W i j)
    (hsymm : W.IsSymm) (hrow : ∀ i, ∑ j, W i j = 1)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) :
    ∑ i, remeetingTime W i = (Fintype.card V : ℝ) ^ 2 ∧
      effectiveDegree W =
        (Fintype.card V : ℝ) ^ 2 / ∑ i, remeetingTime W i * (simpsonDegree W i)⁻¹ := by
  have hsum : ∑ i, remeetingTime W i = (Fintype.card V : ℝ) ^ 2 :=
    (isCoalescenceTime_coalescenceTime hnonneg hsymm hrow hconn).sum_remeeting_eq_card_sq hsymm hrow
  exact ⟨hsum, by rw [effectiveDegree, hsum]⟩

/-- **The effective degree lies between the extreme Simpson degrees.** On a connected isothermal
graph (weights `w_ij = w_ji ≥ 0` with `∑_j w_ij = 1` for every vertex `i`, whose edges of positive
weight form a connected graph, so that there is a vertex), the effective degree
`κ̃ = (∑_i τ_i) / ∑_i τ_i κ_i⁻¹` lies between the least and the greatest Simpson degree:
`⨅ i, κ_i ≤ κ̃ ≤ ⨆ i, κ_i`. It is a weighted harmonic average of the Simpson degrees, whose
weights, the remeeting times `τ_i`, are positive (`coalescenceTime_spec`).

Source: B. Allen, G. Lippner and M. A. Nowak, "Evolutionary games on isothermal graphs",
Nat. Commun. 10 (2019) 5107, Results, "Random isothermal graphs". -/
theorem effectiveDegree_mem_Icc {W : Matrix V V ℝ} (hnonneg : ∀ i j, 0 ≤ W i j)
    (hsymm : W.IsSymm) (hrow : ∀ i, ∑ j, W i j = 1)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected) :
    effectiveDegree W ∈ Set.Icc (⨅ i, simpsonDegree W i) (⨆ i, simpsonDegree W i) := by
  have : Nonempty V := hconn.nonempty
  have hτ (i : V) : 0 < remeetingTime W i :=
    one_pos.trans_le (one_le_remeetingTime hnonneg hsymm hrow hconn i)
  have hκ (i : V) : 0 < simpsonDegree W i := by
    rw [simpsonDegree]
    apply inv_pos.mpr
    obtain ⟨j, hj⟩ : ∃ j, 0 < W i j := by
      by_contra! h
      have : ∑ j, W i j ≤ 0 := Finset.sum_nonpos fun j _ => h j
      linarith [hrow i]
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j, Finset.mem_univ _, pow_pos hj 2⟩
  have hD : 0 < ∑ i, remeetingTime W i * (simpsonDegree W i)⁻¹ :=
    Finset.sum_pos (fun i _ => mul_pos (hτ i) (inv_pos.mpr (hκ i))) Finset.univ_nonempty
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := simpsonDegree W)
  obtain ⟨i₁, hi₁⟩ := exists_eq_ciSup_of_finite (f := simpsonDegree W)
  rw [effectiveDegree, Set.mem_Icc, ← hi₀, ← hi₁, le_div_iff₀ hD, div_le_iff₀ hD,
    Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    have h0 : simpsonDegree W i₀ ≤ simpsonDegree W i := by
      rw [hi₀]
      exact ciInf_le (Finite.bddBelow_range _) i
    calc simpsonDegree W i₀ * (remeetingTime W i * (simpsonDegree W i)⁻¹) =
          remeetingTime W i * (simpsonDegree W i₀ / simpsonDegree W i) := by ring
      _ ≤ remeetingTime W i * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one (hκ i)).mpr h0) (hτ i).le
      _ = remeetingTime W i := mul_one _
  · refine Finset.sum_le_sum fun i _ => ?_
    have h1 : simpsonDegree W i ≤ simpsonDegree W i₁ := by
      rw [hi₁]
      exact le_ciSup (Finite.bddAbove_range _) i
    calc remeetingTime W i = remeetingTime W i * 1 := (mul_one _).symm
      _ ≤ remeetingTime W i * (simpsonDegree W i₁ / simpsonDegree W i) :=
          mul_le_mul_of_nonneg_left ((one_le_div (hκ i)).mpr h1) (hτ i).le
      _ = simpsonDegree W i₁ * (remeetingTime W i * (simpsonDegree W i)⁻¹) := by ring

/-- **Effective degree of an unweighted regular graph.** Let `G` be a connected `k`-regular simple
graph on a finite vertex set, weighted isothermally: `w_ij = 1/k` when `i` and `j` are adjacent and
`w_ij = 0` otherwise. Then every vertex has Simpson degree `κ_i = k`, and the effective degree is
`κ̃ = k`. For `k ≥ 1` this weighting is isothermal, as in the source. For `k = 0` the graph is a
single vertex with `W = 0`, which is not isothermal, and both equalities hold only by Lean's
conventions `0⁻¹ = 0` and `x / 0 = 0`.

Source: B. Allen, G. Lippner and M. A. Nowak, "Evolutionary games on isothermal graphs",
Nat. Commun. 10 (2019) 5107, Results, "Condition for success", the text after Eq. (3), and
Fig. 2b. -/
theorem effectiveDegree_of_isRegularOfDegree (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (hconn : G.Connected) {W : Matrix V V ℝ}
    (hW : ∀ i j, W i j = if G.Adj i j then (k : ℝ)⁻¹ else 0) :
    (∀ i, simpsonDegree W i = k) ∧ effectiveDegree W = k := by
  have hsum (i : V) (c : ℝ) : ∑ j, (if G.Adj i j then c else 0) = k * c := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree, hreg.degree_eq, nsmul_eq_mul]
  have hκ (i : V) : simpsonDegree W i = k := by
    rw [simpsonDegree]
    have : ∑ j, W i j ^ 2 = ∑ j, (if G.Adj i j then ((k : ℝ)⁻¹) ^ 2 else 0) :=
      Finset.sum_congr rfl fun j _ => by rw [hW]; split_ifs <;> simp
    rw [this, hsum]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have : (k : ℝ) ≠ 0 := by positivity
      field_simp
  refine ⟨hκ, ?_⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [effectiveDegree, hκ, hk]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpos (i j : V) : 0 < W i j ↔ G.Adj i j := by
    rw [hW]
    split_ifs with h <;> simp [h, hk']
  have hnonneg (i j : V) : 0 ≤ W i j := by
    rw [hW]
    split_ifs <;> positivity
  have hsymm : W.IsSymm := Matrix.IsSymm.ext fun i j => by simp only [hW, G.adj_comm]
  have hrow (i : V) : ∑ j, W i j = 1 := by
    simp only [hW]
    rw [hsum]
    field_simp
  have hG : (SimpleGraph.fromRel fun i j => 0 < W i j) = G := by
    ext i j
    simp only [SimpleGraph.fromRel_adj, hpos]
    exact ⟨fun ⟨_, h⟩ => h.elim id G.adj_symm, fun h => ⟨G.ne_of_adj h, Or.inl h⟩⟩
  obtain ⟨hs, he⟩ := sum_remeetingTime_eq_card_sq hnonneg hsymm hrow (hG ▸ hconn)
  have : Nonempty V := hconn.nonempty
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
    have := Fintype.card_pos (α := V)
    positivity
  rw [he]
  simp only [hκ]
  rw [← Finset.sum_mul, hs]
  field_simp

end Domains.Biology.Ecology.IsothermalEffectiveDegree
