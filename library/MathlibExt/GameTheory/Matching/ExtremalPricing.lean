/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import MathlibExt.Combinatorics.Matching.AssignmentDuality
import Mathlib.Tactic

/-!
# Lowest and highest envy-free prices in a square assignment market

**For nonnegative valuations, envy-free prices have simultaneous extrema and realize a closed
interval of rents.**
Each buyer receives one item. Prices and assigned net utilities must both be nonnegative;
there is no fixed row sum or prescribed total rent. The feasible price set is closed under
coordinatewise minimum, maximum and convex combination. Its least price vector has a zero
coordinate in a nonempty market. Convex interpolation realizes every total rent between the
two simultaneous extrema, but not necessarily every vector between them coordinate by coordinate.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.2.1, Lemma 17.2.4 and Corollary 17.2.5,
pp. 301–302, and §17.3, pp. 304–305, give the demand, lattice, lowest-price normalization
and rent interpolation. The book also proves that envy-free prices exist for nonnegative
valuations: Theorem 17.1.1 with Remarks 17.1.2(2), p. 299, gives a minimum cover, and
Lemma 17.2.2, p. 301, shows that the prices of a minimum cover are envy-free. The proof below
reaches existence by another route, through integer assignment duality on finer grids and a
limit. The compactness of the envy-free price set is proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.ExtremalPricing

open Finset Filter Set
open scoped Topology

variable {I : Type*}

/-- **A perfect assignment supported by nonnegative prices.**
For a square real valuation table $V$, item prices $p$ support a bijection $M$ if every
price is nonnegative and, for each buyer, the assigned net value is nonnegative and at
least the net value of every alternative item. Indifference and zero surplus are allowed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.2.1 and Lemma 17.2.2, p. 301, specify
demand and its connection to perfect assignments; the support predicate is encoded here. -/
structure Supports (V : I → I → ℝ) (p : I → ℝ) (M : Equiv.Perm I) : Prop where
  price : ∀ j, 0 ≤ p j
  afford : ∀ i, p (M i) ≤ V i (M i)
  demand : ∀ i j, V i j - p j ≤ V i (M i) - p (M i)

/-- **Feasible prices for a square market.**
A real price vector is feasible exactly when some bijection assigns every buyer an
affordable item maximizing its valuation minus the item's price. There is no constraint
fixing the sum of prices or requiring a zero-priced item for every feasible vector.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Definition 17.2.1, p. 301, defines envy-freeness by
perfect matching in the demand graph; nonnegative prices follow the book's convention in
Lemma 17.2.2, p. 301. -/
def prices (V : I → I → ℝ) : Set (I → ℝ) := {p | ∃ M, Supports V p M}

private theorem graph_closed [Finite I] : IsClosed
    {z : (I → I → ℝ) × (I → ℝ) | z.2 ∈ prices z.1} := by
  classical
  change IsClosed {z : (I → I → ℝ) × (I → ℝ) | ∃ M, Supports z.1 z.2 M}
  rw [ofPred_exists]; apply isClosed_iUnion_of_finite; intro M
  have eq : {z : (I → I → ℝ) × (I → ℝ) | Supports z.1 z.2 M} =
      {z | ∀ j, 0 ≤ z.2 j} ∩ {z | ∀ i, z.2 (M i) ≤ z.1 i (M i)} ∩
      {z | ∀ i j, z.1 i j - z.2 j ≤ z.1 i (M i) - z.2 (M i)} := by
    ext z; exact ⟨fun h => ⟨⟨h.price, h.afford⟩, h.demand⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩
  rw [eq]; refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  all_goals simp only [ofPred_forall]; repeat' (apply isClosed_iInter; intro _)
  all_goals apply isClosed_le <;> fun_prop

variable [Fintype I]

private theorem bounds {V : I → I → ℝ} (pos : ∀ i j, 0 ≤ V i j) {p : I → ℝ}
    (hp : p ∈ prices V) : p ∈ Icc 0 (fun j => ∑ i, V i j) := by
  obtain ⟨M, h⟩ := hp
  refine ⟨h.price, fun j => ?_⟩
  have ir := h.afford (M.symm j); rw [M.apply_symm_apply] at ir
  exact ir.trans (single_le_sum (fun i _ => pos i j) (mem_univ _))

-- Shift an integer assignment dual so its cheapest item costs zero. Comparing every buyer
-- with that item gives nonnegative assigned surplus; tightness gives the demand inequalities.
omit [Fintype I] in
private theorem int_exists [Finite I] [Nonempty I] (v : I → I → ℤ) (pos : ∀ i j, 0 ≤ v i j) :
    ∃ p, p ∈ prices (fun i j => (v i j : ℝ)) := by
  let := Fintype.ofFinite I
  classical
  obtain ⟨k, _, top⟩ := exists_max_image (univ : Finset (I × I)) (fun ij => v ij.1 ij.2)
    univ_nonempty
  let K := v k.1 k.2
  obtain ⟨u, w, M, cover, tight⟩ := Equiv.Perm.exists_int_assignment_dual
    (fun _ _ : I => True) (fun i j => K - v i j)
    (fun i j _ => sub_nonneg.mpr (top (i, j) (mem_univ _)))
    ⟨Equiv.refl _, fun _ => trivial⟩
  obtain ⟨b, _, largest⟩ := exists_max_image univ w univ_nonempty
  refine ⟨fun j => ((w b - w j : ℤ) : ℝ), M, ?_, ?_, ?_⟩
  · intro j; exact_mod_cast (sub_nonneg.mpr (largest j (mem_univ j)))
  · intro i; exact_mod_cast (show w b - w (M i) ≤ v i (M i) by
      linarith [cover i b trivial, (tight i).2, pos i b])
  · intro i j; exact_mod_cast (show v i j - (w b - w j) ≤ v i (M i) - (w b - w (M i)) by
      linarith [cover i j trivial, (tight i).2])

omit [Fintype I] in
private theorem scaled {V : I → I → ℝ} {p : I → ℝ} (hp : p ∈ prices V) {k : ℝ} (hk : 0 ≤ k) :
    (fun j => p j * k) ∈ prices (fun i j => V i j * k) := by
  obtain ⟨M, h⟩ := hp
  refine ⟨M, fun j => mul_nonneg (h.price j) hk,
    fun i => mul_le_mul_of_nonneg_right (h.afford i) hk,
    fun i j => ?_⟩
  simpa only [sub_mul] using mul_le_mul_of_nonneg_right (h.demand i j) hk

-- Round values down on grids of mesh 1/(n+1). Prices for all these grids share one compact
-- box. The closed support graph passes the limit without fixing the approximating matching.
omit [Fintype I] in
private theorem nonempty_prices [Finite I] (V : I → I → ℝ) (pos : ∀ i j, 0 ≤ V i j) :
    (prices V).Nonempty := by
  let := Fintype.ofFinite I
  classical
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨0, Equiv.refl _, fun j => isEmptyElim j, fun i => isEmptyElim i,
      fun i => isEmptyElim i⟩
  | inr _ =>
    let k (n : ℕ) : ℝ := n + 1
    let v (n : ℕ) (i j : I) := ⌊V i j * k n⌋
    let W (n : ℕ) (i j : I) : ℝ := (v n i j : ℝ) * (1 / k n)
    have hk (n : ℕ) : 0 < k n := by dsimp [k]; positivity
    have exists_p (n : ℕ) : (prices (W n)).Nonempty := by
      obtain ⟨q, hq⟩ := int_exists (v n) fun i j =>
        Int.floor_nonneg.mpr (mul_nonneg (pos i j) (hk n).le)
      exact ⟨_, scaled hq (one_div_nonneg.mpr (hk n).le)⟩
    choose p hp using exists_p
    have below n i j : W n i j ≤ V i j := by
      dsimp [W, v]; rw [← div_eq_mul_one_div, div_le_iff₀ (hk n)]; exact Int.floor_le _
    have within n i j : V i j - 1 / k n ≤ W n i j := by
      dsimp [W, v]; rw [← div_eq_mul_one_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ (hk n)]
      exact (Int.lt_floor_add_one _).le
    have box n : p n ∈ Icc 0 (fun j => ∑ i, V i j) := by
      have hn i j : 0 ≤ W n i j := by
        have h : 0 ≤ v n i j := Int.floor_nonneg.mpr (mul_nonneg (pos i j) (hk n).le)
        exact mul_nonneg (by exact_mod_cast h) (one_div_nonneg.mpr (hk n).le)
      have h := bounds hn (hp n)
      exact ⟨h.1, fun j => (h.2 j).trans (sum_le_sum fun i _ => below n i j)⟩
    obtain ⟨limit, _, f, hf, conv⟩ := isCompact_Icc.tendsto_subseq box
    have approx : Tendsto W atTop (𝓝 V) := by
      apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds
        (fun n => within n i j) (fun n => below n i j)
      simpa [k] using (tendsto_const_nhds (x := V i j)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact ⟨limit, graph_closed.mem_of_tendsto ((approx.comp hf.tendsto_atTop).prodMk_nhds conv)
      (.of_forall (fun n => hp (f n)))⟩

private theorem sum_net (V : I → I → ℝ) (p : I → ℝ) (M : Equiv.Perm I) :
    ∑ i, (V i (M i) - p (M i)) = (∑ i, V i (M i)) - ∑ j, p j := by
  rw [sum_sub_distrib, Equiv.sum_comp]

private theorem welfare_max {V : I → I → ℝ} {p : I → ℝ} {M : Equiv.Perm I}
    (hp : Supports V p M) (N : Equiv.Perm I) : (∑ i, V i (N i)) ≤ ∑ i, V i (M i) := by
  have h := sum_le_sum (s := Finset.univ) (fun i _ => hp.demand i (N i))
  simpa only [sum_net, sub_le_sub_iff_right] using h

private theorem transfer {V : I → I → ℝ} {p : I → ℝ} {M N : Equiv.Perm I} (hp : Supports V p M)
    (best : (∑ i, V i (M i)) ≤ ∑ i, V i (N i)) : Supports V p N := by
  have sumEq : (∑ i, (V i (N i) - p (N i))) = ∑ i, (V i (M i) - p (M i)) := by
    simp only [sum_net]; rw [le_antisymm best (welfare_max hp N)]
  have eq := (sum_eq_sum_iff_of_le (fun i _ => hp.demand i (N i))).mp sumEq
  refine ⟨hp.price, fun i => ?_, fun i j => (hp.demand i j).trans_eq (eq i (mem_univ _)).symm⟩
  have := eq i (mem_univ _); linarith [hp.afford i]

/-- **One optimal assignment works for every feasible price vector.**
For finitely many buyers and the same number of items, suppose a real price vector is
feasible. A perfect matching is supported at these prices exactly when it maximizes total
valuation among all bijections. This includes ties among welfare-maximizing assignments.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Corollary 17.2.3, p. 301, gives this demand-graph
criterion. We prove it by summing net-value inequalities and canceling total prices. -/
theorem supports_iff_max {V : I → I → ℝ} {p : I → ℝ} (hp : p ∈ prices V) (N : Equiv.Perm I) :
    Supports V p N ↔ ∀ M : Equiv.Perm I, (∑ i, V i (M i)) ≤ ∑ i, V i (N i) := by
  obtain ⟨M, h⟩ := hp; exact ⟨welfare_max, fun best => transfer h (best M)⟩

omit [Fintype I] in
/-- **Feasible prices are closed under both pointwise lattice operations.**
In any finite square real market take two nonnegative price vectors admitting individually
rational demand matchings. Both their coordinatewise minimum and their coordinatewise
maximum admit demand matchings.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Lemma 17.2.4, pp. 301–302, states the two closure
properties and argues using tight covers. We verify the inequalities on a common matching. -/
theorem min_max_prices [Finite I] {V : I → I → ℝ} {p q : I → ℝ}
    (hp : p ∈ prices V) (hq : q ∈ prices V) :
    (p ⊓ q) ∈ prices V ∧ (p ⊔ q) ∈ prices V := by
  let := Fintype.ofFinite I
  obtain ⟨M, h⟩ := hp
  have k := (supports_iff_max hq M).mpr (welfare_max h)
  constructor
  · refine ⟨M, fun j => le_min (h.price j) (k.price j),
      fun i => (min_le_left ..).trans (h.afford i),
      fun i j => ?_⟩
    change V i j - min (p j) (q j) ≤ V i (M i) - min (p (M i)) (q (M i))
    rcases le_total (p j) (q j) with le | le
    · rw [min_eq_left le]; linarith [h.demand i j, min_le_left (p (M i)) (q (M i))]
    · rw [min_eq_right le]; linarith [k.demand i j, min_le_right (p (M i)) (q (M i))]
  · refine ⟨M, fun j => (h.price j).trans (le_max_left ..),
      fun i => max_le (h.afford i) (k.afford i), fun i j => ?_⟩
    change V i j - max (p j) (q j) ≤ V i (M i) - max (p (M i)) (q (M i))
    rcases le_total (p (M i)) (q (M i)) with le | le
    · rw [max_eq_right le]; linarith [k.demand i j, le_max_right (p j) (q j)]
    · rw [max_eq_left le]; linarith [h.demand i j, le_max_left (p j) (q j)]

omit [Fintype I] in
/-- **Every convex interpolation of two feasible prices is feasible.**
In a finite square real market, two feasible price vectors and nonnegative real weights
summing to one produce a feasible weighted average.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.3, pp. 304–305, invokes convexity and interpolates
lowest and highest prices. We prove convexity directly with the common matching. -/
theorem convex_prices [Finite I] (V : I → I → ℝ) : Convex ℝ (prices V) := by
  let := Fintype.ofFinite I
  intro p hp q hq a b ha hb hab
  obtain ⟨M, h⟩ := hp
  have k := (supports_iff_max hq M).mpr (welfare_max h)
  refine ⟨M, fun j => add_nonneg (mul_nonneg ha (h.price j)) (mul_nonneg hb (k.price j)), ?_, ?_⟩
  · intro i; change a * p _ + b * q _ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left (h.afford i) ha,
      mul_le_mul_of_nonneg_left (k.afford i) hb, congrArg (· * V i (M i)) hab]
  · intro i j; change V i j - (a * p j + b * q j) ≤ V i (M i) - (a * p _ + b * q _)
    nlinarith only [mul_le_mul_of_nonneg_left (h.demand i j) ha,
      mul_le_mul_of_nonneg_left (k.demand i j) hb, congrArg (· * V i (M i)) hab,
      congrArg (· * V i j) hab]

omit [Fintype I] in
/-- **Both simultaneous price extrema exist and are supported.**
For any finite square matrix of nonnegative real valuations the feasible prices have a
least element and a greatest element in the product order. These are attainable vectors,
not merely separate coordinate bounds. The empty market has its unique empty vector.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Lemma 17.2.4 and Corollary 17.2.5, pp. 301–302,
and Corollary 17.2.9, p. 304, concern simultaneous extremes. We prove attainment by a
closed bounded price set and extremizing the sum; no deletion-value formula is assumed. -/
theorem extrema [Finite I] (V : I → I → ℝ) (pos : ∀ i j, 0 ≤ V i j) :
    ∃ lo hi, IsLeast (prices V) lo ∧ IsGreatest (prices V) hi := by
  let := Fintype.ofFinite I
  classical
  have compact : IsCompact (prices V) := isCompact_Icc.of_isClosed_subset
    (graph_closed.preimage (show Continuous (fun p : I → ℝ => (V, p)) by fun_prop))
    (fun _ hp => bounds pos hp)
  have con : Continuous (fun p : I → ℝ => ∑ j, p j) :=
    continuous_finsetSum _ (fun _ _ => by fun_prop)
  obtain ⟨lo, hlo, least⟩ := compact.exists_isMinOn (nonempty_prices V pos) con.continuousOn
  obtain ⟨hi, hhi, great⟩ := compact.exists_isMaxOn (nonempty_prices V pos) con.continuousOn
  refine ⟨lo, hi, ⟨hlo, ?_⟩, hhi, ?_⟩
  · intro q hq j; by_contra! h
    have strict : (∑ i, (lo ⊓ q) i) < ∑ i, lo i := sum_lt_sum (fun i _ => min_le_left ..)
      ⟨j, mem_univ _, (min_le_right ..).trans_lt h⟩
    exact strict.not_ge (least ((min_max_prices hlo hq).1))
  · intro q hq j; by_contra! h
    have strict : (∑ i, hi i) < ∑ i, (hi ⊔ q) i := sum_lt_sum (fun i _ => le_max_left ..)
      ⟨j, mem_univ _, h.trans_le (le_max_right ..)⟩
    exact strict.not_ge (great ((min_max_prices hhi hq).2))

omit [Fintype I] in
/-- **The lowest feasible vector has a zero-priced item in every nonempty market.**
Take a least feasible price vector in a nonempty finite square market. Some item costs
zero: otherwise subtracting the smallest price from every item would preserve demand and
individual rationality, and would strictly reduce every price. This is not imposed on other
feasible vectors.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Corollary 17.2.5(ii), p. 302, gives the zero minimum
and its uniform-shift proof, verified here. -/
theorem lowest_has_zero [Finite I] [Nonempty I] {V : I → I → ℝ} {lo : I → ℝ}
    (h : IsLeast (prices V) lo) :
    ∃ j, lo j = 0 := by
  let := Fintype.ofFinite I
  classical
  obtain ⟨j, _, small⟩ := exists_min_image univ lo univ_nonempty
  obtain ⟨M, hm⟩ := h.1
  have shifted : (fun z => lo z - lo j) ∈ prices V := by
    refine ⟨M, fun z => sub_nonneg.mpr (small z (mem_univ _)), fun i => ?_, fun i k => ?_⟩
    · linarith [hm.afford i, hm.price j]
    · linarith [hm.demand i k]
  exact ⟨j, le_antisymm (by simpa using h.2 shifted j) (hm.price j)⟩

/-- **Extremizing the sum of prices characterizes each extremal vector.**
In a finite square market with nonnegative real valuations, a feasible vector is least
coordinatewise exactly when it minimizes total price, and greatest exactly when it
maximizes total price.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Corollary 17.2.5(i), p. 302, identifies the lowest
vector using its sum. The paired minimum and maximum equivalences are proved here. -/
theorem total_extremizes {V : I → I → ℝ} (pos : ∀ i j, 0 ≤ V i j) {p : I → ℝ}
    (hp : p ∈ prices V) :
    (IsLeast (prices V) p ↔ IsMinOn (fun q => ∑ j, q j) (prices V) p) ∧
    (IsGreatest (prices V) p ↔ IsMaxOn (fun q => ∑ j, q j) (prices V) p) := by
  obtain ⟨lo, hi, hl, hh⟩ := extrema V pos
  constructor
  · refine ⟨fun h q hq => sum_le_sum fun j _ => h.2 hq j, fun h => ?_⟩
    have le := hl.2 hp
    have eq := (sum_eq_sum_iff_of_le (fun j _ => le j)).mp
      (le_antisymm (sum_le_sum fun j _ => le j) (h hl.1))
    exact (show lo = p from funext fun j => eq j (mem_univ _)) ▸ hl
  · refine ⟨fun h q hq => sum_le_sum fun j _ => h.2 hq j, fun h => ?_⟩
    have le := hh.2 hp
    have eq := (sum_eq_sum_iff_of_le (fun j _ => le j)).mp
      (le_antisymm (sum_le_sum fun j _ => le j) (h hh.1))
    exact (show hi = p from funext fun j => (eq j (mem_univ _)).symm) ▸ hh

omit [Fintype I] in
private theorem image_interval [Finite I] {V : I → I → ℝ} {lo hi : I → ℝ}
    (low : IsLeast (prices V) lo)
    (high : IsGreatest (prices V) hi) (f : (I → ℝ) →ₗ[ℝ] ℝ) (inc : Monotone f) :
    f '' prices V = Set.Icc (f lo) (f hi) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩; exact ⟨inc (low.2 hp), inc (high.2 hp)⟩
  · exact ((convex_prices V).linear_image f).ordConnected.out
      (mem_image_of_mem _ low.1) (mem_image_of_mem _ high.1)

/-- **The feasible total rents and individual item prices fill their closed intervals.**
Given the least and greatest prices of a finite square market, a real total rent can be
divided envy-freely exactly when it lies between the two sums, including both endpoints.
Likewise each single item's prices attain every intermediate value, separately. This is
not a Cartesian-product description of all feasible vectors. If the endpoints coincide,
the interval consists of the one realizable value.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §17.3, pp. 304–305, describes the rent interval and its
linear interpolation. The set equality and corresponding single-coordinate intervals are
proved here under the nonnegative price and net-utility conventions. -/
theorem rent_interval {V : I → I → ℝ} {lo hi : I → ℝ} (low : IsLeast (prices V) lo)
    (high : IsGreatest (prices V) hi) :
    (fun p : I → ℝ => ∑ j, p j) '' prices V = Set.Icc (∑ j, lo j) (∑ j, hi j) ∧
    ∀ j, (fun p : I → ℝ => p j) '' prices V = Set.Icc (lo j) (hi j) := by
  let total : (I → ℝ) →ₗ[ℝ] ℝ := ∑ j : I, LinearMap.proj j
  have eq (p : I → ℝ) : total p = ∑ j, p j := by simp [total, LinearMap.sum_apply]
  constructor
  · have key := image_interval low high total (fun p q le => by
      simp only [eq]; exact sum_le_sum fun j _ => le j)
    simpa only [show (total : (I → ℝ) → ℝ) = _ from funext eq, eq] using key
  · intro j; exact image_interval low high (LinearMap.proj j) (fun _ _ h => h j)

end MathlibExt.GameTheory.Matching.ExtremalPricing
