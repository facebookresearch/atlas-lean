/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.OptimisticOptimization.ExplorationTree
public import CSLibExt.MachineLearning.OptimisticOptimization.HierarchicalPartition
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sequential online optimization

Sequential online optimization maximizes a function `f` on a set `X` with a hierarchical
partition of `X` (`HierarchicalPartition`), without knowing how smooth `f` is around its maximum.
With a parameter `m`, it opens the root cell and then, for `h = 1, …, m` in this order, the
`⌊m / h⌋` cells of depth `h` with the largest values of `f` at their centers among the evaluated
cells of depth `h`, the children of the cells opened at depth `h - 1`; opening a cell evaluates `f`
at the centers of its children. It returns an evaluated center of largest value.

* `IsRun.loss_le_of_mul_numAbove_le`: if `x⋆` is a point such that `f ≥ f(x⋆) - δ_h` on the cell of
  depth `h` that contains `x⋆`, and if at every depth `1 ≤ h ≤ H` at most `m / h` cells of depth `h`
  have a center of value at least `f(x⋆) - δ_h`, then the returned center `x̂` has `f(x⋆) - f(x̂) ≤
  δ_{H+1}`; the run opens at most `1 + m (1 + log m)` cells.
* `IsRun.loss_le_of_numAbove_le_rpow`: with `δ_h = ν ρ^h` and at most `C ρ^{-d h}` such cells at
  depth `h`, the bound is `ν ρ^{⌊m / C⌋ + 1}` when `d = 0`, and `ν ((C / m) (1 + log (m / C) / (d
  log (1 / ρ))))^{1 / d}` when `d > 0` and `m ≥ C`.

A run is given by the sets `O h` of cells opened at depth `h` and the returned cell (`IsRun`), so
the results hold for every way of breaking ties.

## References

* [P. L. Bartlett, V. Gabillon and M. Valko, *A simple parameter-free and adaptive approach to
  optimization under a minimal local smoothness assumption*][bartlett2019simple]
-/

@[expose] public section

namespace Cslib.MachineLearning.SequentialOnlineOptimization

open Finset Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} {K : ℕ}

-- The cells evaluated when the cells of `O` are opened: their children.
@[nolint docBlame]
def children (O : Finset (Node K)) : Finset (Node K) :=
  O.biUnion fun c => univ.image c.child

-- A run with parameter `m`: `O 0` is the root; for `1 ≤ h ≤ m`, `O h` is a set of `⌊m / h⌋`
-- evaluated cells of depth `h` (all of them if there are fewer) of largest center values; the
-- returned cell `r` is an evaluated cell of largest center value.
@[nolint docBlame]
structure IsRun (P : HierarchicalPartition X K) (f : X → ℝ) (m : ℕ) (O : ℕ → Finset (Node K))
    (r : Node K) : Prop where
  zero : O 0 = {Node.root}
  subset : ∀ h < m, O (h + 1) ⊆ children (O h)
  card : ∀ h < m, (O (h + 1)).card = min (m / (h + 1)) (children (O h)).card
  top : ∀ h < m, ∀ c ∈ O (h + 1), ∀ c' ∈ children (O h), c' ∉ O (h + 1) →
    f (P.center c'.1 c'.2) ≤ f (P.center c.1 c.2)
  mem : ∃ h ≤ m, r ∈ children (O h)
  max : ∀ h ≤ m, ∀ c ∈ children (O h), f (P.center c.1 c.2) ≤ f (P.center r.1 r.2)

-- The number of cells of depth `h` whose center has value at least `v`.
@[nolint docBlame]
noncomputable def numAbove (P : HierarchicalPartition X K) (f : X → ℝ) (h : ℕ) (v : ℝ) : ℕ :=
  (univ.filter fun i : Fin (K ^ h) => v ≤ f (P.center h i)).card

variable {P : HierarchicalPartition X K} {f : X → ℝ}

-- Membership in `children`.
private theorem mem_children {O : Finset (Node K)} {c : Node K} :
    c ∈ children O ↔ ∃ d ∈ O, ∃ k, d.child k = c := by
  simp [children]

-- The opened cells of depth `h` have depth `h`.
private theorem IsRun.fst_eq {m : ℕ} {O : ℕ → Finset (Node K)} {r : Node K}
    (hrun : IsRun P f m O r) : ∀ h ≤ m, ∀ c ∈ O h, c.1 = h
  | 0, _, c, hc => by rw [hrun.zero, mem_singleton] at hc; rw [hc]; rfl
  | h + 1, hh, c, hc => by
    obtain ⟨d, hd, k, rfl⟩ := mem_children.1 (hrun.subset h (by omega) hc)
    rw [Node.fst_child, hrun.fst_eq h (by omega) d hd]

-- A point of a cell lies in the cell of one of its children.
private theorem exists_child_mem (c : Node K) {x : X} (hx : x ∈ P.cell c.1 c.2) :
    ∃ k, x ∈ P.cell (c.child k).1 (c.child k).2 := by
  rw [← P.iUnion_children c.1 c.2, Set.mem_iUnion] at hx
  exact hx

-- The cell of `x⋆` makes the count at least `1`.
private theorem one_le_numAbove {xs : X} {δ : ℕ → ℝ}
    (hxs : ∀ h i, xs ∈ P.cell h i → ∀ x ∈ P.cell h i, f xs - δ h ≤ f x) (h : ℕ) :
    1 ≤ numAbove P f h (f xs - δ h) := by
  obtain ⟨i, hi, -⟩ := P.existsUnique_mem_cell h xs
  refine card_pos.2 ⟨i, ?_⟩
  simp only [mem_filter, mem_univ, true_and]
  exact hxs h i hi _ (P.center_mem h i)

-- Opened cells of depth `h + 1` of value at least `v`, together with one more evaluated cell of
-- value at least `v`, are at most `numAbove` many.
private theorem card_insert_le_numAbove {m h : ℕ} {O : ℕ → Finset (Node K)} {r : Node K}
    (hrun : IsRun P f m O r) (hh : h < m) {v : ℝ} {c' : Node K} (hc' : c' ∈ children (O h))
    (hv : ∀ c ∈ insert c' (O (h + 1)), v ≤ f (P.center c.1 c.2)) :
    (insert c' (O (h + 1))).card ≤ numAbove P f (h + 1) v := by
  classical
  have hdepth : ∀ c ∈ insert c' (O (h + 1)), c.1 = h + 1 := by
    intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · obtain ⟨d, hd, k, rfl⟩ := mem_children.1 hc'
      rw [Node.fst_child, hrun.fst_eq h hh.le d hd]
    · exact hrun.fst_eq (h + 1) hh c hc
  have hsub : insert c' (O (h + 1)) ⊆ (univ.filter fun i : Fin (K ^ (h + 1)) =>
      v ≤ f (P.center (h + 1) i)).image (Sigma.mk (h + 1)) := by
    intro c hc
    obtain ⟨d, i⟩ := c
    have hd : d = h + 1 := hdepth _ hc
    subst hd
    exact mem_image.2 ⟨i, by simpa using hv _ hc, rfl⟩
  exact (card_le_card hsub).trans card_image_le

/-! ### The cell of `x⋆` is opened -/

-- If `h N_h ≤ m` for every `1 ≤ h ≤ H`, the cell of depth `H` that contains `x⋆` is opened.
private theorem exists_mem_open {m : ℕ} {O : ℕ → Finset (Node K)} {r : Node K}
    (hrun : IsRun P f m O r) {xs : X} {δ : ℕ → ℝ}
    (hxs : ∀ h i, xs ∈ P.cell h i → ∀ x ∈ P.cell h i, f xs - δ h ≤ f x) {H : ℕ}
    (hN : ∀ h, 1 ≤ h → h ≤ H → h * numAbove P f h (f xs - δ h) ≤ m) :
    H ≤ m ∧ ∃ c ∈ O H, xs ∈ P.cell c.1 c.2 := by
  induction H with
  | zero => exact ⟨Nat.zero_le _, Node.root, by rw [hrun.zero]; exact mem_singleton_self _,
      by rw [show P.cell Node.root.1 Node.root.2 = Set.univ from P.cell_zero _]
         exact Set.mem_univ _⟩
  | succ H ih =>
    obtain ⟨-, c, hc, hxc⟩ := ih fun h h1 hh => hN h h1 (by omega)
    have hm : H + 1 ≤ m := by
      have h1 := hN (H + 1) (by omega) le_rfl
      have h2 := one_le_numAbove hxs (H + 1)
      nlinarith
    refine ⟨hm, ?_⟩
    obtain ⟨k, hk⟩ := exists_child_mem (P := P) c hxc
    set c' := c.child k
    have hc' : c' ∈ children (O H) := mem_children.2 ⟨c, hc, k, rfl⟩
    have hc1 : c'.1 = H + 1 := by
      simp only [c', Node.fst_child, hrun.fst_eq H (by omega) c hc]
    have hvc' : f xs - δ (H + 1) ≤ f (P.center c'.1 c'.2) := by
      rw [← congrArg δ hc1]
      exact hxs _ _ hk _ (P.center_mem _ _)
    by_contra hnot
    have hc'O : c' ∉ O (H + 1) := fun h => hnot ⟨c', h, hk⟩
    -- all `⌊m / (H + 1)⌋` opened cells have values at least that of `c'`
    have hcard : (O (H + 1)).card = m / (H + 1) := by
      have h1 := hrun.card H (by omega)
      have h2 : (O (H + 1)).card < (children (O H)).card :=
        card_lt_card ⟨hrun.subset H (by omega), fun h => hc'O (h hc')⟩
      omega
    have hle := card_insert_le_numAbove hrun (by omega) hc' (v := f xs - δ (H + 1))
      (fun c hc => by
        rcases mem_insert.1 hc with rfl | hc
        · exact hvc'
        · exact hvc'.trans (hrun.top H (by omega) c hc c' hc' hc'O))
    rw [card_insert_of_notMem hc'O, hcard] at hle
    have hH := hN (H + 1) (by omega) le_rfl
    have : m < (H + 1) * (m / (H + 1) + 1) := Nat.lt_mul_div_succ m (Nat.succ_pos H)
    nlinarith

/-- **Sequential online optimization finds a point within $\delta_{H+1}$ of $f(x^\star)$ when few
cells look near-optimal.** Let $X$ be a set with a hierarchical partition with branching factor $K$:
for every depth $h \ge 0$ and every $0 \le i < K^h$, a cell $X_{h,i}$ and a center
$x_{h,i} \in X_{h,i}$, such that $X_{0,0} = X$ and the cells of the $K$ children $(h + 1, K i + k)$,
$0 \le k < K$, of each cell $(h, i)$ are pairwise disjoint with union $X_{h,i}$. Let
$f : X \to \mathbb{R}$ and let $m \ge 0$ be an integer. Opening a cell means evaluating $f$ at the
centers of its children. A run of sequential online optimization with parameter $m$ opens the root
$(0, 0)$; then, for $h = 1, \dots, m$ in this order, among the evaluated cells of depth $h$, the
children of the cells opened at depth $h - 1$, it opens $\lfloor m / h \rfloor$ cells with the
largest values of $f$ at their centers, or all of them if there are fewer, ties being broken in any
way; it returns a cell with the largest center value among the cells evaluated during the run, and
$\hat x$ denotes its center. Let $x^\star \in X$ and let $\delta_0, \delta_1, \dots$ be real numbers
such that $f(x) \ge f(x^\star) - \delta_h$ for every depth $h$ and every $x$ in the cell of depth
$h$ that contains $x^\star$, and let $N_h$ be the number of cells of depth $h$ whose center
$x_{h,i}$ satisfies $f(x_{h,i}) \ge f(x^\star) - \delta_h$. Then:

1. for every integer $H \ge 0$ such that $h N_h \le m$ for every $1 \le h \le H$,
   $f(x^\star) - f(\hat x) \le \delta_{H+1}$;
2. if $O_h$ is the set of cells opened at depth $h$, the number of openings satisfies
   $\sum_{h=0}^{m} |O_h| \le 1 + \sum_{h=1}^{m} \lfloor m / h \rfloor \le 1 + m (1 + \log m)$,
   with $\log 0 = 0$;
3. if $m = \lfloor n / (1 + \log n) \rfloor$ for an integer $n \ge 0$, then
   $1 + m (1 + \log m) \le n + 1$.

When $f$ attains its maximum at $x^\star$, the left side of item 1 is the loss of the run, the
maximum of $f$ minus $f(\hat x)$.

Source: [P. L. Bartlett, V. Gabillon and M. Valko, *A simple parameter-free and adaptive approach to
optimization under a minimal local smoothness assumption* (Section 3.1, Figure 1; Section 3.2, Lemma
4, and its proof in Appendix A)][bartlett2019simple] (read: Sections 1 to 3 and Appendix A). The
algorithm is their SequOOL of Figure 1, with a parameter $m$ in place of
$h_{\max} = \lfloor n / \overline{\log}\, n \rfloor$, where
$\overline{\log}\, n = \sum_{t=1}^{n} 1/t$. Item 1 is by the argument of the proof of Lemma 4, which
shows, depth by depth, that the cell of depth $h$ containing a global maximizer is opened when at
most $\lfloor m / h \rfloor$ cells of depth $h$ have a supremum of $f$ at least
$f(x^\star) - 3 \nu \rho^h$, for $\delta_h = \nu \rho^h$; the lemma states this under the bound
$C \rho^{-d h}$ on these numbers. Item 2 is the count of openings in Section 3.1, there with
$\overline{\log}\, m$ in place of $1 + \log m$. Derived here: any numbers $\delta_h$, the count of
the cells by the values at their centers, any point $x^\star$ in place of a global maximizer, the
condition checked at each depth, and item 3. -/
theorem IsRun.loss_le_of_mul_numAbove_le {m : ℕ} {O : ℕ → Finset (Node K)} {r : Node K}
    (hrun : IsRun P f m O r) {xs : X} {δ : ℕ → ℝ}
    (hxs : ∀ h i, xs ∈ P.cell h i → ∀ x ∈ P.cell h i, f xs - δ h ≤ f x) :
    (∀ H, (∀ h, 1 ≤ h → h ≤ H → h * numAbove P f h (f xs - δ h) ≤ m) →
      f xs - f (P.center r.1 r.2) ≤ δ (H + 1)) ∧
    (∑ h ∈ range (m + 1), ((O h).card : ℝ)) ≤ 1 + ∑ h ∈ range m, ((m / (h + 1) : ℕ) : ℝ) ∧
    1 + ∑ h ∈ range m, ((m / (h + 1) : ℕ) : ℝ) ≤ 1 + m * (1 + Real.log m) ∧
    ∀ n : ℕ, m = ⌊(n : ℝ) / (1 + Real.log n)⌋₊ → 1 + m * (1 + Real.log m) ≤ n + 1 := by
  refine ⟨fun H hN => ?_, ?_, ?_, fun n hmn' => ?_⟩
  · obtain ⟨hHm, c, hc, hxc⟩ := exists_mem_open hrun hxs hN
    obtain ⟨k, hk⟩ := exists_child_mem (P := P) c hxc
    have h1 := hxs _ _ hk _ (P.center_mem _ _)
    have h2 := hrun.max H hHm (c.child k) (mem_children.2 ⟨c, hc, k, rfl⟩)
    have h3 : (c.child k).1 = H + 1 := by rw [Node.fst_child, hrun.fst_eq H hHm c hc]
    rw [congrArg δ h3] at h1
    linarith
  · rw [sum_range_succ', hrun.zero, card_singleton, Nat.cast_one, add_comm]
    refine add_le_add_right (sum_le_sum fun h hh => ?_) _
    rw [hrun.card h (mem_range.1 hh)]
    exact_mod_cast min_le_left _ _
  · suffices h : ∑ h ∈ range m, ((m / (h + 1) : ℕ) : ℝ) ≤ m * (1 + Real.log m) by linarith
    calc ∑ h ∈ range m, ((m / (h + 1) : ℕ) : ℝ) ≤ ∑ h ∈ range m, (m : ℝ) * (1 / (h + 1)) :=
          sum_le_sum fun h _ => by
            rw [mul_one_div]
            exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := m) (n := h + 1))
      _ = m * harmonic m := by
          rw [← mul_sum]
          congr 1
          simp [harmonic]
      _ ≤ m * (1 + Real.log m) :=
          mul_le_mul_of_nonneg_left (harmonic_le_one_add_log m) (Nat.cast_nonneg m)
  · rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0]; simp
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by
      rw [h] at hmn'
      simp at hmn'
      omega
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hmle : (m : ℝ) ≤ n / (1 + Real.log n) := by
      rw [hmn']; exact Nat.floor_le (by positivity)
    have hmn : (m : ℝ) ≤ n := hmle.trans (div_le_self (by positivity) (by linarith))
    have hlog : Real.log m ≤ Real.log n :=
      Real.log_le_log (by exact_mod_cast hpos) hmn
    have : (m : ℝ) * (1 + Real.log n) ≤ n := by
      rwa [le_div_iff₀ (by linarith)] at hmle
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

/-! ### Rates -/

/-- **Sequential online optimization adapts to the near-optimality dimension.** Let $X$ be a set
with a hierarchical partition with branching factor $K$: for every depth $h \ge 0$ and every
$0 \le i < K^h$, a cell $X_{h,i}$ and a center $x_{h,i} \in X_{h,i}$, such that $X_{0,0} = X$ and
the cells of the $K$ children $(h + 1, K i + k)$, $0 \le k < K$, of each cell $(h, i)$ are pairwise
disjoint with union $X_{h,i}$. Let $f : X \to \mathbb{R}$ and let $m \ge 0$ be an integer. Opening a
cell means evaluating $f$ at the centers of its children. A run of sequential online optimization
with parameter $m$ opens the root $(0, 0)$; then, for $h = 1, \dots, m$ in this order, among the
evaluated cells of depth $h$, the children of the cells opened at depth $h - 1$, it opens
$\lfloor m / h \rfloor$ cells with the largest values of $f$ at their centers, or all of them if
there are fewer, ties being broken in any way; it returns a cell with the largest center value among
the cells evaluated during the run, and $\hat x$ denotes its center. Let $x^\star \in X$ and
$\nu, \rho, C$ be real numbers such that $f(x) \ge f(x^\star) - \nu \rho^h$ for every depth $h$ and
every $x$ in the cell of depth $h$ that contains $x^\star$, and let $N_h$ be the number of cells of
depth $h$ whose center $x_{h,i}$ satisfies $f(x_{h,i}) \ge f(x^\star) - \nu \rho^h$.

1. If $N_h \le C$ for every $h \ge 1$, then
   $f(x^\star) - f(\hat x) \le \nu \rho^{\lfloor m / C \rfloor + 1}$, and, if moreover
   $0 < \rho \le 1$, then $f(x^\star) - f(\hat x) \le \nu \rho^{m / C}$.
2. If $d > 0$, $0 < \rho < 1$, $C \le m$ and $N_h \le C \rho^{-d h}$ for every $h \ge 1$, then
   $$f(x^\star) - f(\hat x) \le \nu \Bigl(\frac{C}{m} \Bigl(1 + \frac{\log (m / C)}
   {d \log (1 / \rho)}\Bigr)\Bigr)^{1 / d}.$$

When $f$ attains its maximum at $x^\star$, the left sides are the loss of the run, the maximum of
$f$ minus $f(\hat x)$.

Source: [P. L. Bartlett, V. Gabillon and M. Valko, *A simple parameter-free and adaptive approach to
optimization under a minimal local smoothness assumption* (Section 3.2, Theorem 5 and Corollary 6,
and the proof of Theorem 5 in Appendix A)][bartlett2019simple] (read: Sections 1 to 3 and Appendix
A). Item 1 is by the argument of the proof of Theorem 5 for $d = 0$, which gives the bound
$\nu \rho^{\lfloor m / C \rfloor + 1} \le \nu \rho^{m / C}$ for $C > 1$, a global maximizer
$x^\star$ and the cells counted by the supremum of $f$ on them, at least
$f(x^\star) - 3 \nu \rho^h$, at every depth $h \ge 0$. For $d > 0$ the source states its bound with
the Lambert function $W$, as $\nu e^{-W(d \log (1/\rho)\, m / C) / d}$, and Corollary 6 bounds this
by $\nu (\tilde n / \log \tilde n)^{-1/d}$ with $\tilde n = d \log (1/\rho)\, m / C$, for
$\tilde n > e$. Derived here: item 2, by the largest $H$ with $C h \rho^{-d h} \le m$ for every
$1 \le h \le H$, the count of the cells by the values at their centers, and any point $x^\star$ in
place of a global maximizer. -/
theorem IsRun.loss_le_of_numAbove_le_rpow {m : ℕ} {O : ℕ → Finset (Node K)} {r : Node K}
    (hrun : IsRun P f m O r) {xs : X} {ν ρ : ℝ}
    (hxs : ∀ h i, xs ∈ P.cell h i → ∀ x ∈ P.cell h i, f xs - ν * ρ ^ h ≤ f x) (C : ℝ) :
    ((∀ h, 1 ≤ h → (numAbove P f h (f xs - ν * ρ ^ h) : ℝ) ≤ C) →
      f xs - f (P.center r.1 r.2) ≤ ν * ρ ^ (⌊m / C⌋₊ + 1) ∧
      (0 < ρ → ρ ≤ 1 → f xs - f (P.center r.1 r.2) ≤ ν * ρ ^ ((m : ℝ) / C))) ∧
    ∀ d : ℝ, 0 < d → 0 < ρ → ρ < 1 → C ≤ m →
      (∀ h, 1 ≤ h → (numAbove P f h (f xs - ν * ρ ^ h) : ℝ) ≤ C * ρ ^ (-(d * h))) →
      f xs - f (P.center r.1 r.2) ≤
        ν * ((C / m) * (1 + Real.log (m / C) / (d * Real.log (1 / ρ)))) ^ (1 / d) := by
  have hcore := (hrun.loss_le_of_mul_numAbove_le hxs).1
  have hν : 0 ≤ ν := by
    obtain ⟨i, hi, -⟩ := P.existsUnique_mem_cell 0 xs
    have := hxs 0 i hi xs hi
    simpa using this
  have hN1 : ∀ h, (1 : ℝ) ≤ numAbove P f h (f xs - ν * ρ ^ h) := fun h => by
    exact_mod_cast one_le_numAbove (δ := fun h => ν * ρ ^ h) hxs h
  refine ⟨fun hC => ?_, fun d hd hρ0 hρ1 hCm hC => ?_⟩
  · -- `N_h ≤ C`: take `H = ⌊m / C⌋`
    have hC1 : 1 ≤ C := (hN1 1).trans (hC 1 le_rfl)
    have hCpos : 0 < C := by linarith
    have h1 := hcore ⌊m / C⌋₊ fun h h1 hh => by
      have hh' : (h : ℝ) ≤ m / C := (Nat.cast_le.2 hh).trans (Nat.floor_le (by positivity))
      have : (h : ℝ) * C ≤ m := by rwa [le_div_iff₀ hCpos] at hh'
      have h2 := hC h h1
      have : (h : ℝ) * numAbove P f h (f xs - ν * ρ ^ h) ≤ m := by nlinarith
      exact_mod_cast this
    refine ⟨h1, fun hρ0 hρ1 => h1.trans (mul_le_mul_of_nonneg_left ?_ hν)⟩
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 ?_
    push_cast
    exact (Nat.lt_floor_add_one _).le
  · -- `N_h ≤ C ρ^{-dh}`: take the largest `H` with `C h ρ^{-dh} ≤ m` for all `h ≤ H`
    have hlogρ : 0 < Real.log (1 / ρ) := Real.log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
    have hg : ∀ h : ℕ, 1 ≤ h → (1 : ℝ) ≤ C * ρ ^ (-(d * h)) := fun h h1 =>
      (hN1 h).trans (hC h h1)
    have hCpos : 0 < C := by
      have := hg 1 le_rfl
      rw [Nat.cast_one] at this
      by_contra hneg
      push Not at hneg
      have : C * ρ ^ (-(d * 1)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hneg (Real.rpow_nonneg hρ0.le _)
      linarith
    have hmpos : (0 : ℝ) < m := hCpos.trans_le hCm
    classical
    set Q : ℕ → Prop := fun H => ∀ h, 1 ≤ h → h ≤ H → C * h * ρ ^ (-(d * h)) ≤ m with hQ
    set H := Nat.findGreatest Q m with hH
    have hQH : Q H := Nat.findGreatest_spec (P := Q) (Nat.zero_le m) (fun h h1 h0 => by omega)
    have hHm : H ≤ m := Nat.findGreatest_le m
    -- `H + 1` violates the condition
    have hviol : (m : ℝ) < C * (H + 1) * ρ ^ (-(d * (H + 1))) := by
      by_contra hle
      push Not at hle
      have hQ1 : Q (H + 1) := fun h h1 hh => by
        rcases Nat.lt_or_ge h (H + 1) with hlt | hge
        · exact hQH h h1 (by omega)
        · have : h = H + 1 := by omega
          subst this
          push_cast
          exact hle
      have hH1m : H + 1 ≤ m := by
        have h1 := hQ1 (H + 1) (by omega) le_rfl
        have h2 := hg (H + 1) (by omega)
        have : ((H + 1 : ℕ) : ℝ) ≤ m := by
          calc ((H + 1 : ℕ) : ℝ) = (H + 1 : ℕ) * 1 := by ring
            _ ≤ (H + 1 : ℕ) * (C * ρ ^ (-(d * (H + 1 : ℕ)))) :=
                mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
            _ = C * (H + 1 : ℕ) * ρ ^ (-(d * (H + 1 : ℕ))) := by ring
            _ ≤ m := h1
        exact_mod_cast this
      exact Nat.findGreatest_is_greatest (P := Q) (Nat.lt_succ_self H) hH1m hQ1
    -- the bound with `H`
    have h1 := hcore H fun h h1 hh => by
      have h2 := hC h h1
      have h3 := hQH h h1 hh
      have : (h : ℝ) * numAbove P f h (f xs - ν * ρ ^ h) ≤ m := by
        calc (h : ℝ) * numAbove P f h (f xs - ν * ρ ^ h) ≤ h * (C * ρ ^ (-(d * h))) :=
              mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
          _ = C * h * ρ ^ (-(d * h)) := by ring
          _ ≤ m := h3
      exact_mod_cast this
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hν)
    -- `ρ^{H+1} ≤ ((C / m)(1 + log(m / C) / (d log(1 / ρ))))^{1/d}`
    have hHlog : (H : ℝ) ≤ Real.log (m / C) / (d * Real.log (1 / ρ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hmC : 1 ≤ (m : ℝ) / C := by rwa [le_div_iff₀ hCpos, one_mul]
      rcases Nat.eq_zero_or_pos H with h0 | hpos
      · rw [h0]; simpa using Real.log_nonneg hmC
      have h3 := hQH H hpos le_rfl
      have h4 : ρ ^ (-(d * H)) ≤ m / C := by
        rw [le_div_iff₀ hCpos]
        have : (1 : ℝ) ≤ H := by exact_mod_cast hpos
        nlinarith [Real.rpow_nonneg hρ0.le (-(d * H))]
      have h5 := Real.log_le_log (Real.rpow_pos_of_pos hρ0 _) h4
      rw [Real.log_rpow hρ0, one_div, Real.log_inv] at *
      nlinarith
    have hpow : ρ ^ (H + 1) = (ρ ^ (d * (H + 1))) ^ (1 / d) := by
      rw [← Real.rpow_mul hρ0.le, mul_comm d, mul_assoc, mul_one_div_cancel hd.ne', mul_one]
      norm_cast
    rw [hpow]
    refine Real.rpow_le_rpow (Real.rpow_nonneg hρ0.le _) ?_ (by positivity)
    have h6 : ρ ^ (d * (H + 1)) < C * (H + 1) / m := by
      rw [lt_div_iff₀ hmpos]
      have hinv : ρ ^ (-(d * (H + 1))) * ρ ^ (d * (H + 1)) = 1 := by
        rw [← Real.rpow_add hρ0]; simp
      have hpos' : 0 < ρ ^ (d * (H + 1)) := Real.rpow_pos_of_pos hρ0 _
      have h7 := mul_lt_mul_of_pos_right hviol hpos'
      rw [mul_assoc (C * _), hinv, mul_one] at h7
      linarith
    calc ρ ^ (d * (H + 1)) ≤ C * (H + 1) / m := h6.le
      _ ≤ C / m * (1 + Real.log (m / C) / (d * Real.log (1 / ρ))) := by
          have e : C / m * (1 + Real.log (m / C) / (d * Real.log (1 / ρ))) =
              C * (1 + Real.log (m / C) / (d * Real.log (1 / ρ))) / m := by ring
          rw [e, div_le_div_iff_of_pos_right hmpos]
          nlinarith

end Cslib.MachineLearning.SequentialOnlineOptimization
