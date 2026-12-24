/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Perfect matchings of the Aztec dragon

`aztecDragonCount_holds` proves that `dragonGraph n` has `2 ^ (n * (n + 1))` perfect matchings.
In diagonal coordinates each edge has a unique position in a square array. The proof groups
these positions into two-by-two blocks and sums the weights of the choices in each block.
Complementing the incidences at the four vertices of each block reduces the order of the
diamond by one. The weights return to Ciucu's matrix after four reductions.

## References

* J. Propp, *Twenty open problems in enumeration of matchings* (1998), arXiv:math/9801060,
  Problem 15.
* M. Ciucu, *Perfect matchings and perfect powers*, J. Algebraic Combin. 17 (2003), 335-375,
  arXiv:math/0501521, Section 7, (7.1) and Theorem 7.1.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record UM-00800344, `AMR-122-0015`), CC BY 4.0.


## Attribution
Source: J. Propp, Twenty open problems in enumeration of matchings (1998), arXiv:math/9801060,
Problem 15. UnsolvedMath record UM-00800344 (`AMR-122-0015`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.AztecDragonPowerOfTwoAMR122Problem0015Wanted

/-- **Cells of the Aztec diamond.** For $m \in \mathbb{N}$, the cells of the Aztec diamond region of
order $m$ are the pairs of integers $(i, j)$ with $|2i + 1| + |2j + 1| \le 2m$. The pair $(i, j)$
stands for the unit square with lower-left corner $(i, j)$ and center $(i + \frac12, j + \frac12)$,
so the condition says that this center satisfies $|i + \frac12| + |j + \frac12| \le m$.

The Aztec diamond graph $AD_m$ has these $2m(m + 1)$ cells as vertices and joins two cells when
they share a side. -/
abbrev AztecCell (m : ℕ) : Type :=
  {c : ℤ × ℤ // |2 * c.1 + 1| + |2 * c.2 + 1| ≤ 2 * (m : ℤ)}

/-- **Ciucu's weight matrix for the Aztec dragon.** Ciucu's periodic weight matrix of Section 7 (the
display before (7.1)) is the $4 \times 4$ matrix with natural number entries, rows and columns
indexed by $0, 1, 2, 3$,

$$A = \begin{pmatrix}1 & 1 & 1 & 1\\1 & 0 & 1 & 1\\0 & 1 & 1 & 1\\1 & 1 & 1 & 1\end{pmatrix}.$$

Its two zero entries, in positions $(1, 1)$ and $(2, 0)$, delete edges of the Aztec diamond
graph. -/
def ciucuMatrix : Matrix (Fin 4) (Fin 4) ℕ :=
  !![1, 1, 1, 1; 1, 0, 1, 1; 0, 1, 1, 1; 1, 1, 1, 1]

/-- **Row index of an edge of the Aztec diamond.** For $m \in \mathbb{N}$ and pairs of integers
$c = (c_1, c_2)$ and $d = (d_1, d_2)$, put $X = c_1 + d_1 + 1$ and $Y = c_2 + d_2 + 1$, the
doubled coordinates of the center of the edge joining $c$ and $d$. The row index of this edge is
$\lfloor (X + Y + 2m - 1) / 2 \rfloor$, so the rows of the $2m \times 2m$ array of edge centers of
the Aztec diamond graph $AD_m$ are the diagonals $X + Y = \mathrm{const}$, numbered
$0, \dots, 2m - 1$. -/
def edgeRow (m : ℕ) (c d : ℤ × ℤ) : ℤ :=
  ((c.1 + d.1 + 1) + (c.2 + d.2 + 1) + 2 * m - 1) / 2

/-- **Column index of an edge of the Aztec diamond.** For $m \in \mathbb{N}$ and pairs of integers
$c = (c_1, c_2)$ and $d = (d_1, d_2)$, put $X = c_1 + d_1 + 1$ and $Y = c_2 + d_2 + 1$, the
doubled coordinates of the center of the edge joining $c$ and $d$. The column index of this edge is
$\lfloor (X - Y + 2m - 1) / 2 \rfloor$, so the columns of the array of edge centers of the Aztec
diamond graph $AD_m$ are the diagonals $X - Y = \mathrm{const}$, numbered $0, \dots, 2m - 1$. -/
def edgeCol (m : ℕ) (c d : ℤ × ℤ) : ℤ :=
  ((c.1 + d.1 + 1) - (c.2 + d.2 + 1) + 2 * m - 1) / 2

/-- **Ciucu's periodic weight.** For $m \in \mathbb{N}$ and pairs of integers $c$ and $d$, let
$r$ and $s$ be the row and column indices of the pair $(c, d)$ in the array of edge centers of the
Aztec diamond graph $AD_m$. The weight $\mathrm{wt}_A(c, d)$ is the entry of Ciucu's matrix $A$ in
row $r \bmod 4$ and column $s \bmod 4$; that is, $A$ is placed in a corner of the array and
repeated with period $4$ in both directions (Ciucu's Definition 3.3). -/
def ciucuWeight (m : ℕ) (c d : ℤ × ℤ) : ℕ :=
  ciucuMatrix ⟨(edgeRow m c d % 4).toNat % 4, Nat.mod_lt _ (Nat.succ_pos 3)⟩
    ⟨(edgeCol m c d % 4).toNat % 4, Nat.mod_lt _ (Nat.succ_pos 3)⟩

/-- **The Aztec dragon graph.** For $n \in \mathbb{N}$, the dragon graph of order $n$ is the graph
on the cells of the Aztec diamond of order $2n$ in which two cells $c$ and $d$ are adjacent when
they share a side (their coordinates differ by $1$ in exactly one place) and the edge joining them
has weight $\mathrm{wt}_A(c, d) = 1$ under Ciucu's periodic weight. It is the spanning subgraph of
the Aztec diamond graph $AD_{2n}$ obtained by deleting the edges of weight $0$; Ciucu's (7.1)
shows that its perfect matchings are equinumerous with the tilings of the Aztec dragon $R_n$. -/
def dragonGraph (n : ℕ) : SimpleGraph (AztecCell (2 * n)) :=
  SimpleGraph.fromRel fun c d =>
    |c.1.1 - d.1.1| + |c.1.2 - d.1.2| = 1 ∧ ciucuWeight (2 * n) c.1 d.1 = 1

/-- **Propp's Aztec dragon count.** The statement that for every natural number $n$ the dragon
graph of order $n$ (the spanning subgraph of the Aztec diamond graph $AD_{2n}$ that keeps exactly
the edges of weight $1$ under Ciucu's periodic weight $\mathrm{wt}_A$) has exactly $2^{n(n+1)}$
perfect matchings. This is Propp's Problem 15 in the form of Ciucu's (7.1) and Theorem 7.1 at
$a = 1$. -/
def aztecDragonCount : Prop :=
  ∀ n : ℕ, Nat.card {M : (dragonGraph n).Subgraph // M.IsPerfectMatching} = 2 ^ (n * (n + 1))

-- A tile records four edge choices in row-major order. The two row sums and two column
-- sums count their incidences at the four vertices shared with neighboring blocks.
private abbrev Tile := Bool × Bool × Bool × Bool
private abbrev Ports := ℕ × ℕ × ℕ × ℕ
private abbrev Block (m : ℕ) := Fin m × Fin m
private abbrev Grid (m : ℕ) := Block m → Tile
private abbrev Board := ℤ → ℤ → Bool
private abbrev Weight := ℤ → ℤ → ℚ

private def blank : Tile := (false, false, false, false)

private def degrees (t : Tile) : Ports :=
  (t.1.toNat + t.2.1.toNat, t.2.2.1.toNat + t.2.2.2.toNat,
    t.1.toNat + t.2.2.1.toNat, t.2.1.toNat + t.2.2.2.toNat)

private def mask (b : Bool) (s : Tile) : Ports :=
  ((s.1 ^^ b).toNat, (s.2.1 ^^ b).toNat, (s.2.2.1 ^^ b).toNat, (s.2.2.2 ^^ b).toNat)

private lemma mask_inj (b : Bool) : Function.Injective (mask b) := by
  rintro ⟨a, c, d, e⟩ ⟨f, g, h, k⟩
  have eq (x y : Bool) : (x ^^ b).toNat = (y ^^ b).toNat ↔ x = y := by
    cases x <;> cases y <;> cases b <;> decide
  simp [mask, eq]

private def pick (x : ℚ) (a : Bool) : ℚ := if a then x else 1

private def cost (x y z w : ℚ) (t : Tile) : ℚ :=
  pick x t.1 * pick y t.2.1 * (pick z t.2.2.1 * pick w t.2.2.2)

private def localSum (x y z w : ℚ) (p : Ports) : ℚ :=
  ∑ t : Tile, if degrees t = p then cost x y z w t else 0

-- Complementing the four ports interchanges an empty block with the two full matchings.
private lemma renew (a b c d e f g h k : ℚ)
    (hk : a * d + b * c = k) (hl : e * h + f * g = 1 / k)
    (ha : k * h = a) (hb : k * g = b) (hc : k * f = c) (hd : k * e = d)
    (hn : k ≠ 0) (s : Tile) :
    localSum a b c d (mask false s) = k * localSum e f g h (mask true s) := by
  have he : k * (e * h + f * g) = 1 := by rw [hl, one_div, mul_inv_cancel₀ hn]
  rcases s with ⟨u, v, r, t⟩
  cases u <;> cases v <;> cases r <;> cases t <;>
    simp [localSum, Fintype.sum_prod_type, mask, degrees, cost, pick,
      hk, ha, hb, hc, hd, he]

variable {m : ℕ}

private def readAt {α : Type} (x : α) (f : Block m → α) (i j : ℤ) : α :=
  if h : 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < m then
    f (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩)
  else x

private def board (f : Grid m) : Board := fun r s =>
  let t := readAt blank f (r / 2) (s / 2)
  if r % 2 = 0 then if s % 2 = 0 then t.1 else t.2.1
  else if s % 2 = 0 then t.2.2.1 else t.2.2.2

private def cut (m : ℕ) (X : Board) : Grid m := fun p =>
  let i : ℤ := 2 * p.1.val
  let j : ℤ := 2 * p.2.val
  (X i j, X i (j + 1), X (i + 1) j, X (i + 1) (j + 1))

private lemma board_cut (X : Board) (r s : ℤ) :
    board (cut m X) r s =
      if 0 ≤ r ∧ r < 2 * (m : ℤ) ∧ 0 ≤ s ∧ s < 2 * (m : ℤ) then X r s else false := by
  simp only [board, readAt, cut, blank]
  split_ifs <;> simp only <;> first | omega | congr 1 <;> omega

private lemma block_read (f : Grid m) (i j : ℤ) :
    (board f (2 * i) (2 * j), board f (2 * i) (2 * j + 1), board f (2 * i + 1) (2 * j),
      board f (2 * i + 1) (2 * j + 1)) = readAt blank f i j := by
  simp [board, show ∀ x : ℤ, (2 * x + 1) / 2 = x from fun x => by omega,
    show ∀ x : ℤ, (2 * x + 1) % 2 = 1 from fun x => by omega]

private lemma cut_board (f : Grid m) : cut m (board f) = f := by
  funext p
  unfold cut
  dsimp only
  rw [block_read]
  simp [readAt, p.1.isLt, p.2.isLt]

private lemma outside (f : Grid m) (r s : ℤ)
    (h : ¬ (0 ≤ r ∧ r < 2 * (m : ℤ) ∧ 0 ≤ s ∧ s < 2 * (m : ℤ))) :
    board f r s = false := by
  simpa [cut_board, h] using (board_cut (m := m) (board f) r s)

private def hits (X : Board) (r s : ℤ) : ℕ :=
  (X (r - 1) (s - 1)).toNat + (X (r - 1) s).toNat + ((X r (s - 1)).toNat + (X r s).toNat)

-- With b = false every vertex of the diamond needs one incident edge. With b = true
-- the boundary vertices need none, so deleting the border leaves a smaller diamond.
private def demand (m : ℕ) (b : Bool) (r s : ℤ) : ℕ :=
  if (b.toNat : ℤ) ≤ r ∧ r ≤ 2 * (m : ℤ) - b.toNat ∧
    (b.toNat : ℤ) ≤ s ∧ s ≤ 2 * (m : ℤ) - b.toNat then 1 else 0

private def Valid (m : ℕ) (b : Bool) (X : Board) : Prop :=
  ∀ r s : ℤ, r % 2 ≠ s % 2 → hits X r s = demand m b r s

private def port (f : Block m → Ports) := readAt (0, 0, 0, 0) f

private def Fits (b : Bool) (f : Block m → Ports) : Prop :=
  ∀ i j : ℤ,
    (port f (i - 1) j).2.1 + (port f i j).1 = demand m b (2 * i) (2 * j + 1) ∧
    (port f i (j - 1)).2.2.2 + (port f i j).2.2.1 = demand m b (2 * i + 1) (2 * j)

private lemma valid_iff (b : Bool) (f : Grid m) :
    Valid m b (board f) ↔ Fits b (degrees ∘ f) := by
  have hp (i j : ℤ) : port (degrees ∘ f) i j =
      degrees (board f (2 * i) (2 * j), board f (2 * i) (2 * j + 1),
        board f (2 * i + 1) (2 * j), board f (2 * i + 1) (2 * j + 1)) := by
    rw [block_read]
    unfold port readAt
    split <;> rfl
  have hv (i j : ℤ) : (port (degrees ∘ f) (i - 1) j).2.1 + (port (degrees ∘ f) i j).1 =
      hits (board f) (2 * i) (2 * j + 1) := by
    simp [hp, degrees, hits, show 2 * (i - 1) + 1 = 2 * i - 1 by omega]
  have hh (i j : ℤ) : (port (degrees ∘ f) i (j - 1)).2.2.2 +
      (port (degrees ∘ f) i j).2.2.1 = hits (board f) (2 * i + 1) (2 * j) := by
    simp [hp, degrees, hits, show 2 * (j - 1) + 1 = 2 * j - 1 by omega, add_add_add_comm]
  simp only [Fits, hv, hh]
  constructor
  · exact fun h i j => ⟨h _ _ (by omega), h _ _ (by omega)⟩
  · intro h r s hrs
    rcases h (r / 2) (s / 2) with ⟨h₁, h₂⟩
    by_cases hr : r % 2 = 0
    · rwa [show 2 * (r / 2) = r by omega, show 2 * (s / 2) + 1 = s by omega] at h₁
    · rwa [show 2 * (r / 2) + 1 = r by omega, show 2 * (s / 2) = s by omega] at h₂

private def inside (m : ℕ) (i j : ℤ) : ℕ :=
  if 0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < m then 1 else 0

-- At an interior vertex two blocks meet, so complementing both contributions preserves
-- their sum of one. At a boundary vertex the sole contribution changes from one to zero.
private lemma complement (s : Grid m) :
    Fits true (mask true ∘ s) ↔ Fits false (mask false ∘ s) := by
  have pair (i j : ℤ) :
      let a := port (mask true ∘ s) i j
      let b := port (mask false ∘ s) i j
      let c := inside m i j
      a.1 + b.1 = c ∧ a.2.1 + b.2.1 = c ∧ a.2.2.1 + b.2.2.1 = c ∧
        a.2.2.2 + b.2.2.2 = c := by
    have aux (x : Bool) : (x ^^ true).toNat + (x ^^ false).toNat = 1 := by
      cases x <;> rfl
    simp only [port, readAt, inside]
    split <;> simp only [Function.comp_apply, mask, aux, and_self, add_zero]
  unfold Fits
  refine forall_congr' fun i => forall_congr' fun j => ?_
  have hv : inside m (i - 1) j + inside m i j =
      demand m true (2 * i) (2 * j + 1) + demand m false (2 * i) (2 * j + 1) := by
    simp [inside, demand]
    split_ifs <;> omega
  have hh : inside m i (j - 1) + inside m i j =
      demand m true (2 * i + 1) (2 * j) + demand m false (2 * i + 1) (2 * j) := by
    simp [inside, demand]
    split_ifs <;> omega
  have h := pair i j
  have h₁ := (pair (i - 1) j).2.1
  have h₂ := (pair i (j - 1)).2.2.2
  dsimp only at h
  omega

private lemma represent {b : Bool} {f : Block m → Ports} (h : Fits b f) :
    ∃ s : Grid m, f = mask b ∘ s := by
  have bit (x : ℕ) (hx : x ≤ 1) : ∃ y : Bool, x = (y ^^ b).toNat := by
    use (decide (x = 1) ^^ b)
    rcases show x = 0 ∨ x = 1 by omega with rfl | rfl <;> cases b <;> rfl
  suffices ∀ p, ∃ t, f p = mask b t by
    choose s hs using this
    exact ⟨s, funext hs⟩
  rintro ⟨i, j⟩
  have h₁ := h i j
  have h₂ := (h (i.val + 1) j).1
  have h₃ := (h i (j.val + 1)).2
  have hp : port f i j = f (i, j) := by simp [port, readAt, i.isLt, j.isLt]
  simp only [add_sub_cancel_right, hp] at h₁ h₂ h₃
  have le (r s : ℤ) : demand m b r s ≤ 1 := by unfold demand; split <;> omega
  have bound {a c : ℕ} {r s : ℤ} (ha : a + c = demand m b r s) :
      a ≤ 1 ∧ c ≤ 1 := by have := le r s; omega
  obtain ⟨u, hu⟩ := bit _ (bound h₁.1).2
  obtain ⟨v, hv⟩ := bit _ (bound h₂).1
  obtain ⟨w, hw⟩ := bit _ (bound h₁.2).2
  obtain ⟨x, hx⟩ := bit _ (bound h₃).1
  exact ⟨(u, v, w, x), Prod.ext hu (Prod.ext hv (Prod.ext hw hx))⟩

private def price (W : Weight) (p : Block m) : Tile → ℚ :=
  let r : ℤ := 2 * p.1.val
  let s : ℤ := 2 * p.2.val
  cost (W r s) (W r (s + 1)) (W (r + 1) s) (W (r + 1) (s + 1))

private def total (W : Weight) (f : Grid m) : ℚ := ∏ p, price W p (f p)

open scoped Classical in
private noncomputable def partition (m : ℕ) (b : Bool) (W : Weight) : ℚ :=
  ∑ f : Grid m, if Valid m b (board f) then total W f else 0

private def fiber (W : Weight) (p : Block m) (b : Bool) (s : Tile) : ℚ :=
  ∑ t : Tile, if degrees t = mask b s then price W p t else 0

-- Group configurations by their incidence data. Once these are fixed, the weighted
-- sum factors into independent choices of edges in each block.
open scoped Classical in
private lemma factor (m : ℕ) (b : Bool) (W : Weight) :
    partition m b W = ∑ s : Grid m, if Fits false (mask false ∘ s) then
      ∏ p, fiber W p b (s p) else 0 := by
  have key (s : Grid m) : (∏ p, fiber W p b (s p)) =
      ∑ f : Grid m, if degrees ∘ f = mask b ∘ s then total W f else 0 := by
    unfold fiber
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [Fintype.prod_ite_zero]
    simp only [total, funext_iff, Function.comp_apply]
  simp only [key, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have link (s : Grid m) (hs : degrees ∘ f = mask b ∘ s) :
      Valid m b (board f) ↔ Fits false (mask false ∘ s) := by
    rw [valid_iff, hs]
    cases b
    · rfl
    · exact complement s
  by_cases h : Valid m b (board f)
  · obtain ⟨s, hs⟩ := represent ((valid_iff b f).mp h)
    rw [Finset.sum_eq_single s]
    · simp [hs, (link s hs).mp h, h]
    · intro t _ ht
      have ne : degrees ∘ f ≠ mask b ∘ t := fun ht' =>
        ht (funext fun p => mask_inj b (congrFun (ht'.symm.trans hs) p))
      simp [ne]
    · simp
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro s _
    split_ifs with h₁ h₂
    · exact (h ((link s h₂).mpr h₁)).elim
    all_goals rfl

private def shift {α : Type} (X : ℤ → ℤ → α) (r s : ℤ) := X (r + 1) (s + 1)

private def back (X : Board) (r s : ℤ) := X (r - 1) (s - 1)

private lemma shift_valid (X : Board) :
    Valid (m + 1) true X ↔ Valid m false (shift X) := by
  have eq (r s : ℤ) : hits (shift X) r s = hits X (r + 1) (s + 1) := by
    simp [hits, shift]
  have dem (r s : ℤ) : demand m false r s = demand (m + 1) true (r + 1) (s + 1) := by
    simp [demand]
    split_ifs <;> omega
  simp only [Valid, eq, dem]
  constructor
  · exact fun h r s hrs => h _ _ (by omega)
  · intro h r s hrs
    simpa using h (r - 1) (s - 1) (by omega)

private lemma border {X : Board} (h : Valid (m + 1) true X)
    (r s : ℤ) (ho : ¬ (1 ≤ r ∧ r ≤ 2 * (m : ℤ) ∧ 1 ≤ s ∧ s ≤ 2 * (m : ℤ))) :
    X r s = false := by
  have z (u v : ℤ) (hp : u % 2 ≠ v % 2)
      (hz : u ≤ 0 ∨ 2 * (m : ℤ) + 2 ≤ u ∨ v ≤ 0 ∨ 2 * (m : ℤ) + 2 ≤ v) :
      hits X u v = 0 := by
    rw [h u v hp]
    simp [demand]
    omega
  obtain ⟨u, v, hu, hv, he⟩ : ∃ u v, (u = r ∨ u = r + 1) ∧ (v = s ∨ v = s + 1) ∧
      hits X u v = 0 := by
    have H : r ≤ 0 ∨ 2 * (m : ℤ) < r ∨ s ≤ 0 ∨ 2 * (m : ℤ) < s := by omega
    rcases H with hr | hr | hs | hs
    · exact ⟨r, if r % 2 = s % 2 then s + 1 else s, .inl rfl, by split <;> omega,
        z _ _ (by split <;> omega) (by omega)⟩
    · exact ⟨r + 1, if (r + 1) % 2 = s % 2 then s + 1 else s, .inr rfl, by split <;> omega,
        z _ _ (by split <;> omega) (by omega)⟩
    · exact ⟨if r % 2 = s % 2 then r + 1 else r, s, by split <;> omega, .inl rfl,
        z _ _ (by split <;> omega) (by omega)⟩
    · exact ⟨if r % 2 = (s + 1) % 2 then r + 1 else r, s + 1, by split <;> omega, .inr rfl,
        z _ _ (by split <;> omega) (by omega)⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp [hits] at he <;> tauto

private lemma crop {f : Grid (m + 1)} (hf : Valid (m + 1) true (board f)) :
    board (cut m (shift (board f))) = shift (board f) := by
  funext r s
  rw [board_cut]
  split
  · rfl
  · exact (border hf _ _ (by omega)).symm

private lemma pad (g : Grid m) : board (cut (m + 1) (back (board g))) = back (board g) := by
  funext r s
  rw [board_cut]
  split
  · rfl
  · exact (outside g _ _ (by omega)).symm

private def pairs (m : ℕ) (f : ℤ → ℚ) : ℚ :=
  ∏ i : Fin m, f (2 * i.val) * f (2 * i.val + 1)

private lemma move_pairs (f : ℤ → ℚ) (h : f 0 = 1) (k : f (2 * (m : ℤ) + 1) = 1) :
    pairs (m + 1) f = pairs m (fun i => f (i + 1)) := by
  simp only [pairs, Finset.prod_mul_distrib]
  rw [Fin.prod_univ_succ (fun i : Fin (m + 1) => f (2 * i.val)),
    Fin.prod_univ_castSucc (fun i : Fin (m + 1) => f (2 * i.val + 1))]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.cast_zero, mul_zero, Fin.val_succ,
    Nat.cast_add, Nat.cast_one, Fin.val_castSucc, Fin.val_last, h, k, mul_add, mul_one, one_mul,
    add_assoc, one_add_one_eq_two]
  rw [mul_comm]

private lemma total_pairs (W : Weight) (f : Grid m) :
    total W f = pairs m (fun r => pairs m fun s => pick (W r s) (board f r s)) := by
  unfold total
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only [pairs]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have e := congrFun (cut_board f) (i, j)
  rw [← e]
  rfl

private lemma move_total (W : Weight) {f : Grid (m + 1)} (hf : Valid (m + 1) true (board f)) :
    total W f = total (shift W) (cut m (shift (board f))) := by
  rw [total_pairs, total_pairs, crop hf, move_pairs]
  · apply congrArg (pairs m)
    funext i
    exact move_pairs (fun s => pick (W (i + 1) s) (board f (i + 1) s))
      (by rw [border hf _ _ (by omega)]; rfl) (by rw [border hf _ _ (by omega)]; rfl)
  all_goals simp [pairs, fun s => border hf 0 s (by omega), pick,
    fun s => border hf (2 * (m : ℤ) + 1) s (by omega)]

private lemma shrink (m : ℕ) (W : Weight) :
    partition (m + 1) true W = partition m false (shift W) := by
  classical
  unfold partition
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  apply Finset.sum_bij' (fun f _ => cut m (shift (board f)))
    (fun g _ => cut (m + 1) (back (board g)))
  · intro f hf
    have h := (Finset.mem_filter.mp hf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [crop h]; exact (shift_valid _).mp h⟩
  · intro g hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [pad, shift_valid, show shift (back (board g)) = board g by funext i j; simp [shift, back]]
    exact (Finset.mem_filter.mp hg).2
  · intro f hf
    rw [crop (Finset.mem_filter.mp hf).2,
      show back (shift (board f)) = board f by funext i j; simp [shift, back], cut_board]
  · intro g _
    rw [pad, show shift (back (board g)) = board g by funext i j; simp [shift, back], cut_board]
  · exact fun _ hf => move_total W (Finset.mem_filter.mp hf).2

private def idx (x : ℤ) : Fin 4 := ⟨(x % 4).toNat % 4, by omega⟩

-- Successive weight arrays, with the shift from deleting the outer border included.
private def table : Fin 4 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![fun i j => (ciucuMatrix i j : ℚ),
    !![1, 1 / 2, 1 / 2, 1; 1, 1 / 2, 1 / 2, 1; 0, 1 / 2, 1 / 2, 1; 1, 1 / 2, 1 / 2, 0],
    !![1, 1, 1 / 2, 1 / 2; 2, 0, 1, 1; 0, 2, 1, 1; 1, 1, 1 / 2, 1 / 2],
    !![1 / 2, 1 / 2, 1 / 2, 1 / 2; 1 / 2, 1 / 2, 1 / 2, 1 / 2; 0, 1, 1, 1; 1, 1, 1, 0]]

private def wt (k : Fin 4) : Weight := fun r s => table k (idx r) (idx s)

private def multiplier (k : Fin 4) (i j : ℕ) : ℚ :=
  ![if j % 2 = 0 then 1 else 2, if i % 2 = 0 then 1 else 1 / 2,
    if j % 2 = 0 then 2 else 1, if i % 2 = 0 then 1 / 2 else 1] k

private def compatible (a b c d e f g h k : ℚ) : Prop :=
  a * d + b * c = k ∧ e * h + f * g = 1 / k ∧ k * h = a ∧ k * g = b ∧
    k * f = c ∧ k * e = d ∧ k ≠ 0

private lemma periodic (k : Fin 4) (i j : ℕ) :
    let r : ℤ := 2 * i
    let s : ℤ := 2 * j
    let W := wt k
    let V := wt (k + 1)
    compatible (W r s) (W r (s + 1)) (W (r + 1) s) (W (r + 1) (s + 1))
      (V (r - 1) (s - 1)) (V (r - 1) s) (V r (s - 1)) (V r s) (multiplier k i j) := by
  have parity (n : ℕ) :
      (n % 2 = 0 ∧ idx (2 * n) = 0 ∧ idx (2 * n + 1) = 1 ∧ idx (2 * n - 1) = 3) ∨
      (n % 2 = 1 ∧ idx (2 * n) = 2 ∧ idx (2 * n + 1) = 3 ∧ idx (2 * n - 1) = 1) := by
    simp only [Fin.ext_iff, idx]
    change (n % 2 = 0 ∧ _ = 0 ∧ _ = 1 ∧ _ = 3) ∨ (n % 2 = 1 ∧ _ = 2 ∧ _ = 3 ∧ _ = 1)
    omega
  dsimp only [wt, multiplier]
  rcases parity i with ⟨hi, ia, ib, ic⟩ | ⟨hi, ia, ib, ic⟩ <;>
    rcases parity j with ⟨hj, ja, jb, jc⟩ | ⟨hj, ja, jb, jc⟩ <;>
    simp only [hi, hj, ia, ib, ic, ja, jb, jc] <;>
    fin_cases k <;> unfold compatible <;> decide +kernel

private def scale (m : ℕ) (k : Fin 4) : ℚ :=
  ∏ p : Block m, multiplier k p.1.val p.2.val

private lemma step (m : ℕ) (k : Fin 4) :
    partition (m + 1) false (wt k) =
      scale (m + 1) k * partition m false (wt (k + 1)) := by
  let V : Weight := fun r s => wt (k + 1) (r - 1) (s - 1)
  have eq : shift V = wt (k + 1) := by funext r s; simp [shift, V]
  rw [← eq, ← shrink, factor, factor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split
  · unfold scale
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    obtain ⟨ha, hb, hc, hd, he, hf, hg⟩ := periodic k p.1 p.2
    unfold fiber price
    simp only [V, add_sub_cancel_right]
    exact renew _ _ _ _ _ _ _ _ _ ha hb hc hd he hf hg (s p)
  · simp

private lemma even_prod (n : ℕ) (a b : ℚ) :
    (∏ i : Fin (2 * n), if i.val % 2 = 0 then a else b) = (a * b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Fin.prod_univ_castSucc,
      Fin.prod_univ_castSucc, pow_succ]
    simp only [Fin.val_last, Fin.val_castSucc, ih, show (2 * n + 1) % 2 = 1 by omega,
      show 2 * n % 2 = 0 by omega]
    simp [mul_assoc]

private lemma odd_prod (n : ℕ) (a b : ℚ) :
    (∏ i : Fin (2 * n + 1), if i.val % 2 = 0 then a else b) = (a * b) ^ n * a := by
  rw [Fin.prod_univ_castSucc]
  simp [even_prod]

private lemma scales (n : ℕ) :
    scale (2 * n) 0 = 2 ^ (n * (2 * n)) ∧ scale (2 * n) 2 = 2 ^ (n * (2 * n)) ∧
    scale (2 * n + 1) 1 = (1 / 2 : ℚ) ^ (n * (2 * n + 1)) ∧
    scale (2 * n + 1) 3 = (1 / 2 : ℚ) ^ ((n + 1) * (2 * n + 1)) := by
  have cols (m : ℕ) (g : Fin m → ℚ) :
      (∏ p : Block m, g p.2) = (∏ j, g j) ^ m := by simp [Fintype.prod_prod_type]
  have rows (m : ℕ) (g : Fin m → ℚ) :
      (∏ p : Block m, g p.1) = (∏ i, g i) ^ m := by
    simp [Fintype.prod_prod_type, Finset.prod_pow]
  unfold scale
  change (∏ p : Block (2 * n), if p.2.val % 2 = 0 then 1 else (2 : ℚ)) = _ ∧
    (∏ p : Block (2 * n), if p.2.val % 2 = 0 then 2 else (1 : ℚ)) = _ ∧
    (∏ p : Block (2 * n + 1), if p.1.val % 2 = 0 then 1 else (1 / 2 : ℚ)) = _ ∧
    (∏ p : Block (2 * n + 1), if p.1.val % 2 = 0 then (1 / 2 : ℚ) else 1) = _
  rw [cols _ (fun j => if j.val % 2 = 0 then 1 else 2),
    cols _ (fun j => if j.val % 2 = 0 then 2 else 1),
    rows _ (fun i => if i.val % 2 = 0 then 1 else 1 / 2),
    rows _ (fun i => if i.val % 2 = 0 then 1 / 2 else 1)]
  simp only [even_prod, odd_prod, one_mul, mul_one, ← pow_succ, ← pow_mul, and_self]

private lemma empty_partition (W : Weight) : partition 0 false W = 1 := by
  have h (f : Grid 0) : Valid 0 false (board f) := by
    intro r s hrs
    have e (i j : ℤ) := outside f i j (by omega)
    simp [hits, e, demand]
    omega
  simp [partition, h, total]

-- Two steps exchange arrays 0 and 2. Proving the two counts together gives an
-- induction on the dragon order, which is half the order of the diamond.
private lemma powers (n : ℕ) :
    partition (2 * n) false (wt 0) = 2 ^ (n * (n + 1)) ∧
    partition (2 * n) false (wt 2) = 2 ^ (n * n) := by
  induction n with
  | zero => simp [empty_partition]
  | succ n ih =>
    have e (a b c d : ℕ) (h : a + c = b + d) :
        (2 : ℚ) ^ a * ((1 / 2) ^ b * 2 ^ c) = 2 ^ d := by
      rw [one_div, inv_pow, mul_left_comm, ← pow_add, h, pow_add,
        inv_mul_cancel_left₀ (by norm_num)]
    have s := scales (n + 1)
    have t := scales n
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega] at s
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, step, step, step _ 2, step _ (2 + 1)]
    change scale _ 0 * (scale _ 1 * partition (2 * n) false (wt 2)) = _ ∧
      scale _ 2 * (scale _ 3 * partition (2 * n) false (wt 0)) = _
    rw [s.1, t.2.2.1, ih.2, s.2.1, t.2.2.2, ih.1]
    constructor <;> apply e <;> ring

-- In diagonal coordinates, vertices have opposite parities and edges are unit boxes.
private def row (c : AztecCell m) : ℤ := c.val.1 + c.val.2 + 1 + m
private def col (c : AztecCell m) : ℤ := c.val.1 - c.val.2 + m

private def vertex (m : ℕ) (u v : ℤ) : Prop :=
  (0 ≤ u ∧ u ≤ 2 * (m : ℤ) ∧ 0 ≤ v ∧ v ≤ 2 * (m : ℤ)) ∧ u % 2 ≠ v % 2

private lemma vertex_of (c : AztecCell m) : vertex m (row c) (col c) := by
  have hc := c.property
  simp only [abs_eq_max_neg] at hc
  unfold vertex row col
  omega

private lemma cell_of {u v : ℤ} (hv : vertex m u v) :
    ∃ c : AztecCell m, row c = u ∧ col c = v := by
  let x := (u + v - 1) / 2 - m
  let y := (u - v - 1) / 2
  unfold vertex at hv
  refine ⟨⟨(x, y), ?_⟩, ?_⟩
  · dsimp [x, y]
    simp only [abs_eq_max_neg]
    omega
  · dsimp [row, col, x, y]
    omega

private def box (m : ℕ) (p : ℤ × ℤ) : Prop :=
  0 ≤ p.1 ∧ p.1 < 2 * (m : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < 2 * (m : ℤ)

private def near (u v : ℤ) (p : ℤ × ℤ) : Prop :=
  (p.1 = u - 1 ∨ p.1 = u) ∧ (p.2 = v - 1 ∨ p.2 = v)

private def side (c d : AztecCell m) : Prop :=
  |c.val.1 - d.val.1| + |c.val.2 - d.val.2| = 1

private def loc (c d : AztecCell m) : ℤ × ℤ :=
  (edgeRow m c.val d.val, edgeCol m c.val d.val)

private lemma loc_comm (c d : AztecCell m) : loc c d = loc d c := by
  unfold loc edgeRow edgeCol
  congr 1 <;> omega

private lemma side_comm (c d : AztecCell m) : side c d ↔ side d c := by
  unfold side
  rw [abs_sub_comm c.val.1, abs_sub_comm c.val.2]

private lemma side_coords {c d : AztecCell m} (h : side c d) :
    (row c = row d + 1 ∨ row d = row c + 1) ∧
    (col c = col d + 1 ∨ col d = col c + 1) ∧
    row c + row d = 2 * (loc c d).1 + 1 ∧ col c + col d = 2 * (loc c d).2 + 1 := by
  unfold side at h
  simp only [abs_eq_max_neg] at h
  dsimp [row, col, loc, edgeRow, edgeCol]
  omega

private lemma loc_spec {c d : AztecCell m} (h : side c d) :
    box m (loc c d) ∧ near (row c) (col c) (loc c d) := by
  have := side_coords h
  have h₁ := (vertex_of c).1
  have h₂ := (vertex_of d).1
  unfold box near
  omega

private lemma cell_eq {c d : AztecCell m} (h : row c = row d) (k : col c = col d) :
    c = d := by
  unfold row at h
  unfold col at k
  exact Subtype.ext (Prod.ext (by omega) (by omega))

private lemma other {a b c : AztecCell m} (h : side a b) (k : side a c)
    (e : loc a b = loc a c) : b = c := by
  have h₁ := side_coords h
  have h₂ := side_coords k
  rw [e] at h₁
  exact cell_eq (by omega) (by omega)

private lemma endpoint {a b c : AztecCell m} (h : side a b)
    (hc : near (row c) (col c) (loc a b)) : c = a ∨ c = b := by
  have hs := side_coords h
  have ha := (vertex_of a).2
  have hx := (vertex_of c).2
  unfold near at hc
  by_cases he : row c = row a
  · left
    exact cell_eq he (by omega)
  · right
    exact cell_eq (by omega) (by omega)

private lemma neighbor (c : AztecCell m) {p : ℤ × ℤ}
    (hp : box m p) (hn : near (row c) (col c) p) :
    ∃ d, side c d ∧ loc c d = p := by
  have hc := (vertex_of c).2
  unfold box at hp
  unfold near at hn
  obtain ⟨d, hd, he⟩ := cell_of (m := m) (u := 2 * p.1 + 1 - row c) (v := 2 * p.2 + 1 - col c)
    (by unfold vertex; omega)
  have h : side c d := by
    unfold side
    simp only [abs_eq_max_neg]
    unfold row at *
    unfold col at *
    omega
  have := side_coords h
  exact ⟨d, h, Prod.ext (by omega) (by omega)⟩

private lemma edge_of {p : ℤ × ℤ} (hp : box m p) :
    ∃ c d : AztecCell m, side c d ∧ loc c d = p := by
  unfold box at hp
  obtain ⟨c, hu, hv⟩ := cell_of (m := m) (u := p.1)
    (v := if p.1 % 2 = p.2 % 2 then p.2 + 1 else p.2) (by unfold vertex; split <;> omega)
  exact ⟨c, neighbor c hp (by unfold near; rw [hu, hv]; split <;> omega)⟩

private lemma one_hit (X : Board) (u v : ℤ) :
    hits X u v = 1 ↔ ∃! p : ℤ × ℤ, near u v p ∧ X p.1 p.2 = true := by
  let f (i : ℤ) (b : Bool) := if b then i else i - 1
  let g (b : Bool × Bool) := (f u b.1, f v b.2)
  have hg (p : ℤ × ℤ) : near u v p ↔ ∃ b, g b = p := by
    constructor
    · rintro ⟨a | a, b | b⟩
      · exact ⟨(false, false), Prod.ext a.symm b.symm⟩
      · exact ⟨(false, true), Prod.ext a.symm b.symm⟩
      · exact ⟨(true, false), Prod.ext a.symm b.symm⟩
      · exact ⟨(true, true), Prod.ext a.symm b.symm⟩
    · rintro ⟨⟨a, b⟩, rfl⟩
      cases a <;> cases b <;> simp [near, g, f]
  have inj : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> simp [g, f] <;> omega
  let S := Finset.univ.filter fun b => X (g b).1 (g b).2 = true
  have cnt : S.card = hits X u v := by
    unfold S
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp [g, f, hits, Bool.toNat, add_comm, add_left_comm,
      Bool.cond_eq_ite]
  rw [← cnt, Finset.card_eq_one]
  have mem (b) : b ∈ S ↔ X (g b).1 (g b).2 = true := by simp [S]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨g b, ⟨(hg _).mpr ⟨b, rfl⟩, (mem b).mp (by simp [hb])⟩, ?_⟩
    rintro p ⟨hp, hx⟩
    obtain ⟨a, rfl⟩ := (hg p).mp hp
    have ha := (mem a).mpr hx
    rw [hb, Finset.mem_singleton] at ha
    rw [ha]
  · rintro ⟨p, ⟨hp, hx⟩, hu⟩
    obtain ⟨a, rfl⟩ := (hg p).mp hp
    refine ⟨a, Finset.ext fun b => ?_⟩
    rw [Finset.mem_singleton, mem]
    exact ⟨fun h => inj (hu _ ⟨(hg _).mpr ⟨b, rfl⟩, h⟩), fun e => e.symm ▸ hx⟩

private def Link (f : Grid m) (c d : AztecCell m) : Prop :=
  side c d ∧ board f (loc c d).1 (loc c d).2 = true

private lemma selected {f : Grid m} {p : ℤ × ℤ} (h : board f p.1 p.2 = true) :
    box m p := by
  by_contra hn
  rw [outside f _ _ hn] at h
  contradiction

private lemma link_unique (f : Grid m) (c : AztecCell m) :
    hits (board f) (row c) (col c) = 1 ↔ ∃! d, Link f c d := by
  rw [one_hit]
  constructor
  · rintro ⟨p, ⟨hp, hx⟩, hu⟩
    obtain ⟨d, hd, rfl⟩ := neighbor c (selected hx) hp
    refine ⟨d, ⟨hd, hx⟩, fun e he => other he.1 hd ?_⟩
    exact hu _ ⟨(loc_spec he.1).2, he.2⟩
  · rintro ⟨d, ⟨hd, hx⟩, hu⟩
    refine ⟨loc c d, ⟨(loc_spec hd).2, hx⟩, ?_⟩
    rintro p ⟨hp, hy⟩
    obtain ⟨e, he, rfl⟩ := neighbor c (selected hy) hp
    rw [hu e ⟨he, hy⟩]

private lemma matching_iff (f : Grid m) :
    Valid m false (board f) ↔ ∀ c, ∃! d, Link f c d := by
  simp only [← link_unique]
  constructor
  · intro h c
    obtain ⟨⟨a, b, d, e⟩, hp⟩ := vertex_of c
    rw [h _ _ hp]
    simp [demand, a, b, d, e]
  · intro h u v hp
    by_cases hv : vertex m u v
    · obtain ⟨c, rfl, rfl⟩ := cell_of hv
      rcases hv.1 with ⟨a, b, d, e⟩
      rw [h]
      simp [demand, a, b, d, e]
    · unfold vertex at hv
      rw [hits, outside f (u - 1) (v - 1) (by omega), outside f (u - 1) v (by omega),
        outside f u (v - 1) (by omega), outside f u v (by omega)]
      simp [demand]
      omega

private def Allowed (f : Grid m) : Prop :=
  ∀ r s, board f r s = true → ciucuMatrix (idx r) (idx s) = 1

open scoped Classical in
private lemma pairs_indicator (P : ℤ → Prop) (m : ℕ) :
    pairs m (fun r => if P r then 1 else 0) =
      if ∀ r : ℤ, 0 ≤ r → r < 2 * (m : ℤ) → P r then 1 else 0 := by
  unfold pairs
  have mul (a b : Prop) : (if a then 1 else 0 : ℚ) * (if b then 1 else 0) =
      if a ∧ b then 1 else 0 := by split_ifs <;> simp_all
  simp only [mul, Fintype.prod_ite_zero, Finset.prod_const_one]
  have eq : (∀ i : Fin m, P (2 * i.val) ∧ P (2 * i.val + 1)) ↔
      ∀ r : ℤ, 0 ≤ r → r < 2 * (m : ℤ) → P r := by
    constructor
    · intro h r h₁ h₂
      have he := h ⟨(r / 2).toNat, by omega⟩
      dsimp only at he
      rcases show r = 2 * ((r / 2).toNat : ℤ) ∨ r = 2 * ((r / 2).toNat : ℤ) + 1 by omega with e | e
      · exact e.symm ▸ he.1
      · exact e.symm ▸ he.2
    · exact fun h i => ⟨h _ (by omega) (by omega), h _ (by omega) (by omega)⟩
  simp only [eq]

open scoped Classical in
private lemma weight_indicator (f : Grid m) :
    total (wt 0) f = if Allowed f then 1 else 0 := by
  let P (r s : ℤ) := board f r s = true → ciucuMatrix (idx r) (idx s) = 1
  have bits (i j : Fin 4) : ciucuMatrix i j = 0 ∨ ciucuMatrix i j = 1 := by
    fin_cases i <;> fin_cases j <;> decide
  rw [total_pairs]
  have inner (r : ℤ) : pairs m (fun s => pick (wt 0 r s) (board f r s)) =
      if ∀ s : ℤ, 0 ≤ s → s < 2 * (m : ℤ) → P r s then 1 else 0 := by
    rw [← pairs_indicator (P r) m]
    apply congrArg (pairs m)
    funext s
    change pick (ciucuMatrix (idx r) (idx s) : ℚ) (board f r s) = _
    unfold P
    rcases bits (idx r) (idx s) with h | h <;> cases he : board f r s <;> simp [h, pick]
  simp only [inner]
  rw [pairs_indicator (fun r => ∀ s : ℤ, 0 ≤ s → s < 2 * (m : ℤ) → P r s)]
  have eq : (∀ r : ℤ, 0 ≤ r → r < 2 * (m : ℤ) →
      ∀ s : ℤ, 0 ≤ s → s < 2 * (m : ℤ) → P r s) ↔ Allowed f := by
    constructor
    · intro h r s he
      obtain ⟨a, b, c, d⟩ := selected (p := (r, s)) he
      exact h r a b s c d he
    · exact fun h r _ _ s _ _ => h r s
  simp only [eq]

variable {n : ℕ}

private lemma graph_adj (c d : AztecCell (2 * n)) :
    (dragonGraph n).Adj c d ↔ side c d ∧
      ciucuMatrix (idx (loc c d).1) (idx (loc c d).2) = 1 := by
  rw [dragonGraph, SimpleGraph.fromRel_adj]
  change (c ≠ d ∧ ((side c d ∧ ciucuMatrix (idx (loc c d).1) (idx (loc c d).2) = 1) ∨
    (side d c ∧ ciucuMatrix (idx (loc d c).1) (idx (loc d c).2) = 1))) ↔ _
  rw [loc_comm d c, side_comm d c, or_self, and_iff_right_of_imp]
  intro h e
  subst d
  simpa [side] using h.1

private abbrev Pattern (n : ℕ) :=
  {f : Grid (2 * n) // Valid (2 * n) false (board f) ∧ Allowed f}

private abbrev Matching (n : ℕ) :=
  {M : (dragonGraph n).Subgraph // M.IsPerfectMatching}

private def toMatching (f : Pattern n) : Matching n :=
  ⟨{ verts := Set.univ
     Adj := Link f.val
     adj_sub := fun {c d} h => (graph_adj c d).mpr ⟨h.1, f.property.2 _ _ h.2⟩
     edge_vert := fun _ => Set.mem_univ _
     symm := by
       constructor
       intro c d h
       unfold Link
       rw [side_comm d c, loc_comm d c]
       exact h },
    fun {c} _ => (matching_iff f.val).mp f.property.1 c, fun c => Set.mem_univ c⟩

open scoped Classical in
private noncomputable def drawing (M : Matching n) : Board := fun r s =>
  decide (∃ c d, M.val.Adj c d ∧ loc c d = (r, s))

private lemma drawn (M : Matching n) (p : ℤ × ℤ) :
    board (cut (2 * n) (drawing M)) p.1 p.2 = true ↔
      ∃ c d, M.val.Adj c d ∧ loc c d = p := by
  rw [board_cut]
  split
  · simp [drawing]
  · rename_i h
    refine iff_of_false (by decide) ?_
    rintro ⟨c, d, he, rfl⟩
    exact h (loc_spec ((graph_adj c d).mp (M.val.adj_sub he)).1).1

private lemma recover (M : Matching n) (c d : AztecCell (2 * n)) :
    Link (cut (2 * n) (drawing M)) c d ↔ M.val.Adj c d := by
  rw [Link, drawn]
  constructor
  · rintro ⟨hs, a, b, hab, he⟩
    have h := ((graph_adj a b).mp (M.val.adj_sub hab)).1
    have hn := (loc_spec hs).2
    rw [← he] at hn
    rcases endpoint h hn with rfl | rfl
    · rwa [← other h hs he]
    · rw [loc_comm] at he
      rw [← other ((side_comm _ _).mp h) hs he]
      exact hab.symm
  · exact fun h => ⟨((graph_adj c d).mp (M.val.adj_sub h)).1, c, d, h, rfl⟩

private noncomputable def toPattern (M : Matching n) : Pattern n := by
  refine ⟨cut (2 * n) (drawing M), (matching_iff _).mpr ?_, ?_⟩
  · intro c
    simp only [recover]
    exact M.property.1 (M.property.2 c)
  · intro r s h
    obtain ⟨c, d, he, eq⟩ := (drawn M (r, s)).mp h
    have hw := ((graph_adj _ _).mp (M.val.adj_sub he)).2
    rw [eq] at hw
    exact hw

-- Read selected positions as graph edges, and draw a matching by marking its edge centers.
private noncomputable def correspondence (n : ℕ) : Pattern n ≃ Matching n where
  toFun := toMatching
  invFun := toPattern
  left_inv f := by
    apply Subtype.ext
    change cut _ (drawing (toMatching f)) = f.val
    have eq : board (cut (2 * n) (drawing (toMatching f))) = board f.val := by
      funext r s
      by_cases hb : box (2 * n) (r, s)
      · obtain ⟨c, d, hs, he⟩ := edge_of hb
        have e := recover (toMatching f) c d
        change Link _ c d ↔ Link f.val c d at e
        unfold Link at e
        rw [he, and_iff_right hs, and_iff_right hs] at e
        exact Bool.eq_iff_iff.mpr e
      · rw [outside _ r s hb, outside _ r s hb]
    exact (cut_board _).symm.trans ((congrArg (cut (2 * n)) eq).trans (cut_board _))
  right_inv M := by
    refine Subtype.ext (SimpleGraph.Subgraph.ext ?_ ?_)
    · exact Set.ext fun c => iff_of_true (Set.mem_univ _) (M.property.2 c)
    · exact funext fun c => funext fun d => propext (recover M c d)

private lemma count_eq (n : ℕ) :
    partition (2 * n) false (wt 0) = (Nat.card (Matching n) : ℚ) := by
  classical
  rw [← Nat.card_congr (correspondence n), Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← Finset.sum_boole]
  unfold partition
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [weight_indicator]
  split_ifs <;> tauto

/--
**Perfect matchings of the Aztec dragon graph (Ciucu, Wieland).** For every natural number $n$,
the dragon graph of order $n$ (the spanning subgraph of the Aztec diamond graph $AD_{2n}$ that
keeps exactly the edges of weight $1$ under Ciucu's periodic weight $\mathrm{wt}_A$) has exactly
$2^{n(n+1)}$ perfect matchings.

Ciucu proves that the number of perfect matchings of $AD_{2n}$ with the periodic weight
$\mathrm{wt}_A$ is $2^{n(n+1)}$ (Theorem 7.1 at $a = 1$) and, by his identification (7.1) of these
matchings with the tilings of the Aztec dragon $R_n$, that $R_n$ has $2^{n(n+1)}$ tilings
(Corollary 7.2), as Propp's Problem 15 asks.

Source: J. Propp, Twenty open problems in enumeration
of matchings (1998), arXiv:math/9801060, Problem 15; resolution: M. Ciucu, Perfect matchings and
perfect powers, J. Algebraic Combin. 17 (2003), 335-375, arXiv:math/0501521, Section 7 (The Aztec
dragon): (7.1) M(R_n) = M(AD_2n; wt_A) for the displayed 4 × 4 matrix A; Theorem 7.1, M(AD_2n; wt_B)
= (1 + a²)^(n(n+1)), where B at a = 1 is A; Corollary 7.2, T(R_n) = 2^(n(n+1)); Ciucu calls it an
ex-conjecture of Propp first proved by B. Wieland (unpublished; Propp's progress report
arXiv:math/9904150, Problem 15: 'Ben Wieland solved this problem'),
https://arxiv.org/abs/math/0501521.
-/
public theorem aztecDragonCount_holds : aztecDragonCount := by
  intro n
  have h := (count_eq n).symm.trans (powers n).1
  exact_mod_cast h

end MathlibExt.Combinatorics.AztecDragonPowerOfTwoAMR122Problem0015Wanted
