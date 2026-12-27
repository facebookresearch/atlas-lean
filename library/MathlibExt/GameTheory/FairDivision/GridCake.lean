/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.CutAndChoose
public import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Least envy on a prescribed grid of cake cuts

Two people share the unit interval. Only one cut may be made, and it must be a specified grid
node. Both assignments of its left and right pieces are available. Values sum to one for each
person. A search for the first node where either left value reaches one half suffices: compare
that node with its predecessor. In particular the error depends on the *smaller* of the two
players' masses of one grid cell, not on the total number of grid cells.

On odd equal grids with both players valuing length, the least worst envy equals the mass
$1/N$ of one cell (`uniform_odd`), so the cell-mass bound of `measure_grid` cannot be improved
by a constant factor there. In `concentrated_middle` the valuation varies with $N$ (half the
mass uniform over the cake, half uniform over the middle cell), so the mesh alone cannot give
a vanishing bound independent of the valuations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.1, p. 194 and Definition 11.1.6, p. 195, give the
normalized interval model and additive envy tolerance. Theorem 11.1.7, pp. 196–197, gives a
fine-mesh guarantee at fully labeled simplices; Corollary 11.1.8 gives unrestricted existence
under strictly increasing continuous cumulative values. The finite two-player optimum, its
search and the sharp grid error below are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.GridCake

open RobertsonWebb

/-- **Worst envy for an oriented two-piece allocation.**
At one cut, let $u,v$ be the players' values of the left piece; their right values are
$1-u,1-v$. If the flag is true the first player receives the left piece; otherwise the second
player does. Take the largest of zero and each player's excess value for the other piece.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Definition 11.1.6, p. 195, compares every player's values
for their own and another piece. The two-orientation numerical loss is defined here. -/
def envy (firstLeft : Bool) (u v : ℝ) : ℝ :=
  if firstLeft then max 0 (max (1 - 2 * u) (2 * v - 1))
  else max 0 (max (1 - 2 * v) (2 * u - 1))

/-- **Best achievable envy at one cut.**
For left-piece values $u,v$ and complementary right-piece values, use the larger left value
for the left recipient and the smaller for the right recipient, and take the largest of zero,
one minus twice the larger left value, and twice the smaller left value minus one. `at_cut`
shows that this is the least worst envy over the two assignments.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Definition 11.1.6, p. 195, defines approximate envy.
This score and its optimality for two players at a prescribed cut are developed here. -/
def gap (u v : ℝ) : ℝ := max 0 (max (1 - 2 * max u v) (2 * min u v - 1))

/-- **Orientation and exact feasibility at a grid node.**
For normalized left values $u,v$, assigning the left piece to a player valuing it more (to the
first if tied) minimizes worst envy at this cut. The minimum is zero exactly when one half is
between the two left values, inclusively. Equality at a median can therefore yield no envy.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.1, p. 194 and Definition 11.1.6, p. 195, give the
valuation and envy conventions. This exact fixed-cut criterion is proved here. -/
theorem at_cut (u v : ℝ) : envy (decide (v ≤ u)) u v = gap u v ∧
    (∀ b, gap u v ≤ envy b u v) ∧ (gap u v = 0 ↔ min u v ≤ 1 / 2 ∧ 1 / 2 ≤ max u v) := by
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : v ≤ u
    · simp [envy, gap, h]
    · simp [envy, gap, h, max_eq_right (le_of_not_ge h), min_eq_left (le_of_not_ge h)]
  · intro b; cases b <;> apply max_le_max le_rfl <;> apply max_le_max <;>
      linarith [le_max_left u v, le_max_right u v, min_le_left u v, min_le_right u v]
  · unfold gap; rw [max_eq_left_iff, max_le_iff]; constructor <;> rintro ⟨h, k⟩ <;>
      constructor <;> linarith

/-- **Bisection on a finite list of cut indices.**
Given a Boolean threshold test on natural indices, a round budget and lower and upper indices,
return a lower endpoint. Stop on exhaustion or when at most one cell remains. Otherwise test
the floor midpoint and keep the half with false lower and true upper endpoint. The recursion
uses at most one midpoint test per round and no calls to a continuous cut oracle.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Theorem 11.1.7, pp. 196–197, relates subdivision size
to envy. This two-player search on prescribed nodes is defined here. -/
def bracket (hit : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi => if hi ≤ lo + 1 then lo else
      let mid := (lo + hi) / 2
      if hit mid then bracket hit fuel lo mid else bracket hit fuel mid hi

private lemma bracket_spec (hit : ℕ → Bool) (fuel : ℕ) (lo hi : ℕ) (lt : lo < hi)
    (width : hi ≤ lo + 2 ^ fuel) (hl : hit lo = false) (hh : hit hi = true) :
    let k := bracket hit fuel lo hi
    lo ≤ k ∧ k < hi ∧ hit k = false ∧ hit (k + 1) = true := by
  induction fuel generalizing lo hi with
  | zero =>
    have eq : hi = lo + 1 := by simp at width; omega
    subst hi; exact ⟨le_rfl, lt, hl, hh⟩
  | succ n ih =>
    rw [bracket]; split
    · have eq : hi = lo + 1 := by omega
      subst hi; exact ⟨le_rfl, lt, hl, hh⟩
    · dsimp only; rw [pow_succ] at width
      split
      next yes =>
        obtain ⟨a, b, c, d⟩ := ih lo ((lo + hi) / 2) (by omega) (by omega) hl yes
        exact ⟨a, by omega, c, d⟩
      next no =>
        obtain ⟨a, b, c, d⟩ := ih ((lo + hi) / 2) hi (by omega) (by omega)
          (Bool.eq_false_iff.mpr no) hh
        exact ⟨by omega, b, c, d⟩

private lemma on_left {u v : ℝ} (h : max u v ≤ 1 / 2) : gap u v = 1 - 2 * max u v := by
  have ord := (min_le_left u v).trans (le_max_left u v)
  unfold gap
  rw [max_eq_left (by linarith : 2 * min u v - 1 ≤ 1 - 2 * max u v),
    max_eq_right (by linarith : 0 ≤ 1 - 2 * max u v)]

private lemma on_right {u v : ℝ} (h : 1 / 2 ≤ max u v) : gap u v = max 0 (2 * min u v - 1) := by
  unfold gap; rw [← max_assoc, max_eq_left (by linarith : 1 - 2 * max u v ≤ 0)]

private lemma cell_bound {a b c d : ℝ} (ac : a ≤ c) (bd : b ≤ d)
    (lo : max a b < 1 / 2) (hi : 1 / 2 ≤ max c d) :
    min (gap a b) (gap c d) ≤ min (c - a) (d - b) := by
  rw [on_left lo.le, on_right hi]
  by_cases h : 2 * min c d - 1 ≤ 0
  · rw [max_eq_left h]
    exact (min_le_right ..).trans (le_min (sub_nonneg.mpr ac) (sub_nonneg.mpr bd))
  · rw [max_eq_right (le_of_not_ge h)]
    have x := min_le_left (1 - 2 * max a b) (2 * min c d - 1)
    have y := min_le_right (1 - 2 * max a b) (2 * min c d - 1)
    apply le_min <;> linarith [min_le_left c d, min_le_right c d, le_max_left a b, le_max_right a b]

/-- **Global minimax envy is attained at one of two neighboring cuts.**
On grid nodes $0,\ldots,N$, let $f,g$ be the players' nondecreasing left values. Suppose
neither reaches one half at $k$, but at least one reaches it at $k+1\le N$. The least worst
envy over *every* allowed cut and both assignments equals the smaller of the two fixed-cut
gaps at those neighbors. This minimum is at most the smaller of the two players' values for
the crossing cell. There is no strict-preference or positive-density requirement.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Theorem 11.1.7, pp. 196–197, gives a sufficient mesh
condition for approximate envy-freeness. The exact grid optimum and cell bound are proved here. -/
theorem best_neighbors (f g : ℕ → ℝ) {N k : ℕ} (hk : k < N)
    (hf : MonotoneOn f (Set.Iic N)) (hg : MonotoneOn g (Set.Iic N))
    (lo : max (f k) (g k) < 1 / 2) (hi : 1 / 2 ≤ max (f (k + 1)) (g (k + 1))) :
    let e := fun j => gap (f j) (g j)
    IsLeast {z | ∃ j ≤ N, ∃ b, z = envy b (f j) (g j)} (min (e k) (e (k + 1))) ∧
      min (e k) (e (k + 1)) ≤ min (f (k + 1) - f k) (g (k + 1) - g k) := by
  dsimp only
  have km : k ∈ Set.Iic N := hk.le
  have sm : k + 1 ∈ Set.Iic N := hk
  refine ⟨⟨?_, ?_⟩, cell_bound (hf km sm (by omega)) (hg km sm (by omega)) lo hi⟩
  · rcases le_total (gap (f k) (g k)) (gap (f (k + 1)) (g (k + 1))) with h | h
    · rw [min_eq_left h]; exact ⟨k, hk.le, _, (at_cut ..).1.symm⟩
    · rw [min_eq_right h]; exact ⟨k + 1, hk, _, (at_cut ..).1.symm⟩
  · rintro z ⟨j, hj, b, rfl⟩; apply le_trans _ ((at_cut ..).2.1 b)
    by_cases left : j ≤ k
    · apply (min_le_left ..).trans; rw [on_left lo.le]
      have mono := max_le_max (hf hj km left) (hg hj km left)
      exact (by linarith : 1 - 2 * max (f k) (g k) ≤ 1 - 2 * max (f j) (g j)).trans
        ((le_max_left ..).trans (le_max_right ..))
    · apply (min_le_right ..).trans
      have mono := min_le_min (hf sm hj (by omega)) (hg sm hj (by omega))
      rw [on_right hi]; apply max_le_max le_rfl; apply le_trans _ (le_max_right ..); linarith

/-- **Finding the sharp grid certificate by bisection.**
For two normalized nondecreasing cumulative tables on nodes $0,\ldots,N$, both zero at the
start and one at the end, bisect on whether either left value has reached one half. With
$\lceil\log_2 N\rceil$ rounds the search returns a cell index $k<N$. The smaller of the best
achievable envies at the nodes $k$ and $k+1$ is the least worst envy over all nodes $j\le N$
and both orientations, and it is at most the smaller of the two players' masses of that cell,
$\min(f(k+1)-f(k),\,g(k+1)-g(k))$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Theorem 11.1.7, pp. 196–197, uses nearby favorite
pieces. This finite two-player search and its certificate are proved here. -/
theorem grid_optimum (f g : ℕ → ℝ) {N : ℕ} (hn : 0 < N)
    (hf : MonotoneOn f (Set.Iic N)) (hg : MonotoneOn g (Set.Iic N))
    (start : f 0 = 0 ∧ g 0 = 0) (stop : f N = 1 ∧ g N = 1) :
    let k := bracket (fun j => decide (1 / 2 ≤ max (f j) (g j))) (Nat.clog 2 N) 0 N
    let e := fun j => gap (f j) (g j)
    k < N ∧ IsLeast {z | ∃ j ≤ N, ∃ b, z = envy b (f j) (g j)} (min (e k) (e (k + 1))) ∧
      min (e k) (e (k + 1)) ≤ min (f (k + 1) - f k) (g (k + 1) - g k) := by
  let hit := fun j => decide (1 / 2 ≤ max (f j) (g j))
  have first : hit 0 = false := by norm_num [hit, start.1, start.2]
  have last : hit N = true := by norm_num [hit, stop.1, stop.2]
  obtain ⟨_, hk, lo, hi⟩ := bracket_spec hit (Nat.clog 2 N) 0 N hn
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) N) first last
  exact ⟨hk, best_neighbors f g hk hf hg (by simpa [hit] using lo) (by simpa [hit] using hi)⟩

/-- **A minimizing grid node and assignment.**
Given two normalized cumulative tables on $N+1$ ordered cut nodes with $N>0$, bisect on the
half-value threshold, then compare the optimal envy at the two endpoints of the resulting
cell. Pick the left endpoint in an envy tie. At the selected node give the left piece to the
player assigning it the larger value, giving it to the first player in a value tie. Return
the index and a Boolean indicating whether the first player receives the left piece.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Theorem 11.1.7, pp. 196–197, extracts approximate
allocations from fine subdivisions. The fixed-grid choice and tie conventions are defined here. -/
noncomputable def selectCut (f g : ℕ → ℝ) (N : ℕ) : ℕ × Bool :=
  let k := bracket (fun j => decide (1 / 2 ≤ max (f j) (g j))) (Nat.clog 2 N) 0 N
  let j := if gap (f k) (g k) ≤ gap (f (k + 1)) (g (k + 1)) then k else k + 1
  (j, decide (g j ≤ f j))

/-- **The returned allocation minimizes envy over all grid allocations.**
On a nonempty grid of cells with nondecreasing left-value tables normalized to zero and one
at its endpoints, the selected index is a valid cut. Its assigned worst envy is no larger
than at *any* admissible grid node with either orientation, including an alternative
orientation at the same node. The comparison uses exact table values.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Theorem 11.1.7, pp. 196–197, is a qualitative mesh
result. Global optimality of the specific grid allocation returned here is proved here. -/
theorem selectCut_spec (f g : ℕ → ℝ) {N : ℕ} (hn : 0 < N)
    (hf : MonotoneOn f (Set.Iic N)) (hg : MonotoneOn g (Set.Iic N))
    (s : f 0 = 0 ∧ g 0 = 0) (t : f N = 1 ∧ g N = 1) :
    let (j, b) := selectCut f g N
    j ≤ N ∧ ∀ i ≤ N, ∀ c, envy b (f j) (g j) ≤ envy c (f i) (g i) := by
  let k := bracket (fun i => decide (1 / 2 ≤ max (f i) (g i))) (Nat.clog 2 N) 0 N
  let e := fun i => gap (f i) (g i)
  obtain ⟨hk, best, _⟩ := grid_optimum f g hn hf hg s t
  have bound (i) (hi : i ≤ N) (c) : min (e k) (e (k + 1)) ≤ envy c (f i) (g i) :=
    best.2 ⟨i, hi, c, rfl⟩
  change (let j := if e k ≤ e (k + 1) then k else k + 1
          j ≤ N ∧ ∀ i ≤ N, ∀ c, envy (decide (g j ≤ f j)) (f j) (g j) ≤ envy c (f i) (g i))
  by_cases h : e k ≤ e (k + 1)
  · simp only [h, ↓reduceIte, (at_cut ..).1]
    exact ⟨Nat.le_of_lt hk, fun i hi c => by simpa only [min_eq_left h] using bound i hi c⟩
  · simp only [h, ↓reduceIte, (at_cut ..).1]
    exact ⟨hk, fun i hi c => by simpa only [min_eq_right (le_of_not_ge h)] using bound i hi c⟩

private lemma mass_mono (V : RWValuation) : Monotone (V.eval 0) := by
  have := V.probability
  exact fun _ _ h => MeasureTheory.measureReal_mono (Set.Ioc_subset_Ioc_right h)

/-- **Envy from the values of the actual two pieces.**
Cut the unit interval at $x\in[0,1]$ for two nonatomic probability valuations. The score
computed from left values is exactly the largest of zero and the two differences between
other-piece and own-piece values, with the left piece evaluated on $[0,x]$ and the right on
$(x,1]$. Either orientation is allowed, including a cut at an endpoint.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.1, p. 194, uses cumulative probabilities for interval
values; Definition 11.1.6, p. 195, gives the envy comparison. This identity is proved here. -/
theorem piece_envy (U V : RWValuation) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (b : Bool) :
    envy b (U.eval 0 x) (V.eval 0 x) =
      (if b then max 0 (max (U.eval x 1 - U.measure.real (Set.Icc 0 x))
                            (V.measure.real (Set.Icc 0 x) - V.eval x 1))
       else max 0 (max (V.eval x 1 - V.measure.real (Set.Icc 0 x))
                       (U.measure.real (Set.Icc 0 x) - U.eval x 1))) := by
  have right (W : RWValuation) : W.eval x 1 = 1 - W.eval 0 x := by
    have h := W.eval_add_eval h0 h1; rw [W.eval_zero_one] at h; linarith
  rw [U.measureReal_Icc, V.measureReal_Icc, right U, right V]
  cases b <;> simp only [envy, Bool.false_eq_true, ↓reduceIte] <;> congr 2 <;> ring

/-- **Least envy on a physical grid for two probability valuations.**
Let the grid be nondecreasing, starting at zero and ending at one after $N>0$ cells. Give each
player a probability measure on the unit cake with no point masses. There is a cell $k<N$
such that the smaller of the best achievable envies at its two endpoints is the least worst
envy over all grid cuts and both orientations. This minimum is at most the smaller player's
mass of this cell, with its left endpoint excluded and right endpoint included.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §11.1, p. 194, models interval values by differences of
continuous cumulative probabilities. This two-player local mass certificate for the finite-mesh
question of Theorem 11.1.7, pp. 196–197, is proved here. -/
theorem measure_grid (U V : RWValuation) (cuts : ℕ → ℝ) {N : ℕ} (hn : 0 < N)
    (hm : MonotoneOn cuts (Set.Iic N)) (h0 : cuts 0 = 0) (h1 : cuts N = 1) :
    let f := fun j => U.eval 0 (cuts j); let g := fun j => V.eval 0 (cuts j)
    ∃ k < N, let z := min (gap (f k) (g k)) (gap (f (k + 1)) (g (k + 1)))
             IsLeast {e | ∃ j ≤ N, ∃ b, e = envy b (f j) (g j)} z ∧
               z ≤ min (U.eval (cuts k) (cuts (k + 1))) (V.eval (cuts k) (cuts (k + 1))) := by
  let f := fun j => U.eval 0 (cuts j); let g := fun j => V.eval 0 (cuts j)
  obtain ⟨hk, best, bound⟩ := grid_optimum f g hn
    (fun _ hx _ hy h => mass_mono U (hm hx hy h)) (fun _ hx _ hy h => mass_mono V (hm hx hy h))
    (by simp [f, g, h0, RWValuation.eval]) (by simp [f, g, h1, RWValuation.eval_zero_one])
  let k := bracket (fun j => decide (1 / 2 ≤ max (f j) (g j))) (Nat.clog 2 N) 0 N
  have valid : k < N := hk
  have start : 0 ≤ cuts k := h0 ▸ hm (Nat.zero_le N) valid.le (Nat.zero_le k)
  have step : cuts k ≤ cuts (k + 1) := hm valid.le valid (Nat.le_succ k)
  have diff (W : RWValuation) : W.eval 0 (cuts (k + 1)) - W.eval 0 (cuts k) =
      W.eval (cuts k) (cuts (k + 1)) := by linarith [W.eval_add_eval start step]
  refine ⟨k, valid, best, ?_⟩
  change _ ≤ min (f (k + 1) - f k) (g (k + 1) - g k) at bound
  simpa only [f, g, diff] using bound

/-- **A modulus for just one player controls envy on the grid.**
For normalized nonatomic cake valuations on a grid spanning the unit interval, let each cell
have length at most $h$. Suppose the first player's value of an interval of length $s$ is at
most $\omega(s)$, with $\omega$ nondecreasing. Some grid cut and orientation then have worst
envy at most $\omega(h)$, without any modulus assumption on the other player.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Theorem 11.1.7, pp. 196–197, invokes uniform continuity
for all players. The two-player estimate using one player's modulus is proved here. -/
theorem modulus_bound (U V : RWValuation) (cuts : ℕ → ℝ) {N : ℕ} (hn : 0 < N)
    (hm : MonotoneOn cuts (Set.Iic N)) (h0 : cuts 0 = 0) (h1 : cuts N = 1)
    (ω : ℝ → ℝ) (inc : Monotone ω) (mass : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → U.eval a b ≤ ω (b - a))
    {h : ℝ} (mesh : ∀ j < N, cuts (j + 1) - cuts j ≤ h) :
    ∃ j ≤ N, ∃ b, envy b (U.eval 0 (cuts j)) (V.eval 0 (cuts j)) ≤ ω h := by
  obtain ⟨k, hk, ⟨⟨j, hj, b, eq⟩, _⟩, bound⟩ := measure_grid U V cuts hn hm h0 h1
  refine ⟨j, hj, b, eq ▸ ?_⟩
  exact bound.trans ((min_le_left ..).trans ((mass _ _
    (h0 ▸ hm (Nat.zero_le N) hk.le (Nat.zero_le k)) (hm hk.le hk (Nat.le_succ k))
    (h1 ▸ hm hk (show N ≤ N from le_rfl) hk)).trans (inc (mesh k hk))))

open MeasureTheory Set in
/-- **Least envy on odd equal grids for length.**
Give both players ordinary length on the unit interval and allow cuts only at the $N+1$ evenly
spaced nodes $j/N$. For every odd $N=2m+1$ the least worst envy over all these cuts and both
orientations is exactly $1/N$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Theorem 11.1.7, pp. 196–197, gives a sufficient mesh size,
not a grid lower bound. This odd-grid length example and its exact optimum are proved here. -/
theorem uniform_odd (m : ℕ) : ∃ V : RWValuation, V.measure = volume.restrict (Icc 0 1) ∧
    let N := 2 * m + 1
    let f := fun j : ℕ => V.eval 0 ((j : ℝ) / N)
    IsLeast {z | ∃ j ≤ N, ∃ b, z = envy b (f j) (f j)} (1 / (N : ℝ)) := by
  let V : RWValuation := {
    measure := volume.restrict (Icc 0 1)
    probability := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
    supported := by simp [Measure.restrict_apply, measurableSet_Icc.compl]
    nullSingleton := inferInstance }
  refine ⟨V, rfl, ?_⟩
  have len {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : V.eval 0 x = x := by
    change ((volume.restrict (Icc (0 : ℝ) 1)) (Ioc 0 x)).toReal = x
    have sub : Ioc 0 x ⊆ Icc (0 : ℝ) 1 := fun z hz => ⟨hz.1.le, hz.2.trans hx'⟩
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr sub,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hx]
  let N := 2 * m + 1
  let D : ℝ := N
  let f := fun j : ℕ => V.eval 0 ((j : ℝ) / D)
  have hd : D = 2 * (m : ℝ) + 1 := by simp [D, N]
  have pos : 0 < D := by rw [hd]; positivity
  have val (j : ℕ) (hj : j ≤ N) : f j = (j : ℝ) / D :=
    len (div_nonneg (Nat.cast_nonneg _) pos.le)
      ((div_le_one pos).mpr (by dsimp [D]; exact_mod_cast hj))
  have mono : MonotoneOn f (Iic N) := by
    intro i hi j hj le; rw [val _ hi, val _ hj]
    exact div_le_div_of_nonneg_right (by exact_mod_cast le) pos.le
  have hN : m < N := by dsimp [N]; omega
  have low : f m < 1 / 2 := by rw [val _ hN.le, div_lt_div_iff₀ pos (by norm_num)]; linarith
  have high : 1 / 2 ≤ f (m + 1) := by
    rw [val _ hN, div_le_div_iff₀ (by norm_num) pos, Nat.cast_succ]; linarith
  have best := (best_neighbors f f hN mono mono (by simpa using low) (by simpa using high)).1
  have left : gap (f m) (f m) = 1 / D := by
    rw [on_left (by simpa using low.le), max_self, val _ hN.le]; field_simp; linarith
  have right : gap (f (m + 1)) (f (m + 1)) = 1 / D := by
    rw [on_right (by simpa using high), min_self, max_eq_right (by linarith), val _ hN,
      Nat.cast_succ]; field_simp; linarith
  dsimp only at best; rw [left, right, min_self] at best; exact best

/-- **A strictly increasing value with envy above one half at every odd-grid cut.**
For each odd number $N=2m+1$ of equal grid cells there is a continuous strictly increasing
normalized cumulative value on the unit interval such that, if both players have that value,
every grid cut in either orientation has worst envy greater than $1/2$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Theorem 11.1.7 and its proof, pp. 196–197, choose a mesh
using continuity of the given valuations. The family excluding a valuation-independent mesh
guarantee for prescribed grid cuts is constructed here. -/
theorem concentrated_middle (m : ℕ) : let N := 2 * m + 1
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 1) ∧ StrictMonoOn F (Set.Icc 0 1) ∧ F 0 = 0 ∧
      F 1 = 1 ∧ ∀ j : ℕ, j ≤ N → ∀ b, 1 / 2 < envy b (F (j / (N : ℝ))) (F (j / (N : ℝ))) := by
  let D := 2 * (m : ℝ) + 1
  let t := fun x : ℝ => min 1 (max 0 (D * x - m))
  let F := fun x : ℝ => (x + t x) / 2
  have pos : 0 < D := by dsimp [D]; positivity
  have mt : Monotone t := fun x y h => min_le_min_left _
    (max_le_max_left _ (sub_le_sub_right (mul_le_mul_of_nonneg_left h pos.le) _))
  have strict : StrictMono F := fun x y h => by
    dsimp only [F]; linarith [mt h.le]
  have end₁ : 1 ≤ D - m := by dsimp [D]; linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ⟨F, (show Continuous F by dsimp [F, t]; fun_prop).continuousOn, strict.strictMonoOn _,
    ?_, ?_, ?_⟩
  · simp [F, t]
  · simp [F, t, max_eq_right (zero_le_one.trans end₁), min_eq_left end₁]
  · intro j _ b
    have cast : ((2 * m + 1 : ℕ) : ℝ) = D := by simp [D]
    rw [cast]; apply lt_of_lt_of_le _ ((at_cut ..).2.1 b)
    have mul : D * ((j : ℝ) / D) = j := by field_simp
    rw [gap, max_self, min_self]
    by_cases side : j ≤ m
    · apply lt_of_lt_of_le _ ((le_max_left ..).trans (le_max_right ..))
      have a : (j : ℝ) - m ≤ 0 := sub_nonpos.mpr (by exact_mod_cast side)
      have x : (j : ℝ) / D < 1 / 2 := by
        apply (div_lt_div_iff₀ pos (by norm_num)).mpr; dsimp [D]; linarith
      simp only [F, t, mul, max_eq_left a, min_eq_right zero_le_one, add_zero]; linarith
    · apply lt_of_lt_of_le _ ((le_max_right ..).trans (le_max_right ..))
      have a : (m : ℝ) + 1 ≤ j := by exact_mod_cast (show m + 1 ≤ j by omega)
      have e : 1 ≤ (j : ℝ) - m := by linarith
      have x : 1 / 2 < (j : ℝ) / D := by
        apply (div_lt_div_iff₀ (by norm_num) pos).mpr; dsimp [D]; linarith
      simp only [F, t, mul, max_eq_right (zero_le_one.trans e), min_eq_left e]; linarith

end MathlibExt.GameTheory.FairDivision.GridCake
