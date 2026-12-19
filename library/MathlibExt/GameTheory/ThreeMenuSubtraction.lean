/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Bitwise
public import MathlibExt.GameTheory.SubtractionGame
public import MathlibExt.GameTheory.SpragueGrundyValues
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Tactic

/-!
# Three heaps with different subtraction menus

**Exact component values and a winning opening from three hundreds.**
On each turn one heap is reduced. The allowed removals are $1,3,4$ in the first heap,
$2,4,6$ in the second, and all amounts from one to twenty in the third. For arbitrary heap
sizes their nimbers are periodic, and the nimber of the sum is their bitwise xor. With one
hundred counters in each heap, removing fourteen from the third is a winning move.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.4, p. 32, specifies the menus and asks who wins
from three heaps of size one hundred. The general formulas and winning opening are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.ThreeMenuSubtraction

open Finset MetaMathlibExt MetaMathlibExt.SpragueGrundy
open SubtractionGame (game mem_game_moves)

private abbrev Cert (G : ImpartialGame) (v : G.Pos → ℕ) := ∀ p,
  (∀ q ∈ G.moves p, v q ≠ v p) ∧ ∀ t < v p, ∃ q ∈ G.moves p, v q = t

private theorem identifies {G : ImpartialGame} {v : G.Pos → ℕ} (c : Cert G v) (p : G.Pos) :
    SpragueGrundy.Equiv { G with start := p } (nimHeap (v p)) := by
  induction p using (wfRel G).induction with
  | h p ih =>
    obtain ⟨a, ha⟩ := sprague_grundy { G with start := p }
    suffices a = v p by rwa [← this]
    obtain ⟨skip, hit⟩ := spragueGrundyValue_eq_mex_options _ _ ha
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · obtain ⟨q, m, eq⟩ := (c p).2 a lt
      exact skip q m (eq ▸ ih q m)
    · obtain ⟨q, m, eq⟩ := hit (v p) gt
      exact (c p).1 q m ((equiv_nimHeap_iff_eq_of_equiv_nimHeap (ih q m) _).mp eq).symm

private theorem sum_cert {G H : ImpartialGame} {u : G.Pos → ℕ} {v : H.Pos → ℕ}
    (cg : Cert G u) (ch : Cert H v) : Cert (gameSum G H) (fun p => u p.1 ^^^ v p.2) := by
  rintro ⟨a, b⟩
  constructor
  · intro q hm eq
    rcases (mem_gameSum_moves_iff G H a b q).mp hm with ⟨j, m, rfl⟩ | ⟨j, m, rfl⟩
    · exact (cg a).1 j m (by simpa using congrArg (· ^^^ v b) eq)
    · exact (ch b).1 j m (by simpa using congrArg (u a ^^^ ·) eq)
  · intro t lt
    rcases Nat.lt_xor_cases lt with h | h
    · obtain ⟨j, m, e⟩ := (cg a).2 _ h
      refine ⟨(j, b), (mem_gameSum_moves_iff ..).mpr (Or.inl ⟨j, m, rfl⟩), ?_⟩
      simp [e]
    · obtain ⟨j, m, e⟩ := (ch b).2 _ h
      refine ⟨(a, j), (mem_gameSum_moves_iff ..).mpr (Or.inr ⟨j, m, rfl⟩), ?_⟩
      simp [e, Nat.xor_comm t (u a)]

private def AtHeap (S : Finset ℕ) (f : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ s ∈ S, 0 < s → s ≤ n → f (n - s) ≠ f n) ∧
    ∀ t < f n, ∃ s ∈ S, 0 < s ∧ s ≤ n ∧ f (n - s) = t

private theorem from_heap {S : Finset ℕ} {f : ℕ → ℕ} (h : ∀ n, AtHeap S f n) (start : ℕ) :
    Cert (game S start) f := by
  intro n
  constructor
  · intro q hq
    obtain ⟨s, mem, pos, le, rfl⟩ := mem_game_moves.mp hq
    exact (h n).1 s mem pos le
  · intro t lt
    obtain ⟨s, mem, pos, le, eq⟩ := (h n).2 t lt
    exact ⟨n - s, mem_game_moves.mpr ⟨s, mem, pos, le, rfl⟩, eq⟩

/-- **Seven-residue value for removals of one, three or four.**
For a natural heap size $n$, return the entry at index $n\bmod 7$ (counting from zero) of
$(0,1,0,1,2,3,2)$. This is the nimber for the first menu, including the small heaps where
some of the listed subtractions do not fit.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.4, p. 32, supplies the first menu and asks the
outcome of the three-heap sum; the residue formula is derived here. -/
def firstValue (n : ℕ) : ℕ :=
  match n % 7 with
  | 0 | 2 => 0
  | 1 | 3 => 1
  | 5 => 3
  | _ => 2

private theorem period (n : ℕ) : firstValue (n + 7) = firstValue n := by simp [firstValue]

-- The largest move is four. At every heap of size eleven or more, translating down seven
-- preserves the entire legal menu, not only its residue classes. Thus eleven finite mex
-- certificates imply the infinite sequence; heaps 0,1,2,3 are checked with truncated menus.
private theorem first_heap (n : ℕ) : AtHeap {1, 3, 4} firstValue n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 11
    · have window : ∀ i : Fin 11, AtHeap {1, 3, 4} firstValue i := by
        unfold AtHeap; decide
      exact window ⟨n, small⟩
    · have hn : firstValue n = firstValue (n - 7) := by
        simpa only [show n - 7 + 7 = n by omega] using period (n - 7)
      have shift (s : ℕ) (h : s ∈ ({1, 3, 4} : Finset ℕ)) :
          firstValue (n - s) = firstValue (n - 7 - s) := by
        have le : s ≤ 4 := by simp only [mem_insert, mem_singleton] at h; omega
        simpa only [show n - 7 - s + 7 = n - s by omega] using period (n - 7 - s)
      have H := ih (n - 7) (by omega)
      constructor
      · intro s h pos le; rw [hn, shift s h]
        apply H.1 s h pos; simp only [mem_insert, mem_singleton] at h; omega
      · intro t lt; obtain ⟨s, h, pos, le, eq⟩ := H.2 t (hn ▸ lt)
        exact ⟨s, h, pos, by omega,(shift s h).trans eq⟩

private abbrev multiples (d k : ℕ) := (Icc 1 k).image (d * ·)

-- Working in blocks of d counters reduces a multiple-of-d move to a subtraction in the
-- quotient. With cap k, moving changes the quotient modulo k+1 and can hit any lower residue.
private theorem scaled_heap (d k : ℕ) (hd : 0 < d) (n : ℕ) :
    AtHeap (multiples d k) (fun x => (x / d) % (k + 1)) n := by
  constructor
  · intro s hs _ le
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hs
    obtain ⟨pos, cap⟩ := mem_Icc.mp hj
    have hjn : j ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (Nat.mul_comm j d ▸ le)
    dsimp; rw [Nat.sub_mul_div]
    intro eq
    have congr : (n / d - j) + j ≡ (n / d - j) + 0 [MOD k + 1] := by
      simpa only [Nat.ModEq, Nat.sub_add_cancel hjn, Nat.add_zero] using eq.symm
    have dv := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) congr)
    exact (Nat.not_succ_le_self k) ((Nat.le_of_dvd pos dv).trans cap)
  · intro t ht
    let u := n / d
    let r := u % (k + 1)
    change t < r at ht
    have hr : r ≤ u := Nat.mod_le ..
    have bound : r < k + 1 := Nat.mod_lt _ (by omega)
    let j := r - t
    have hj : j ∈ Icc 1 k := mem_Icc.mpr ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩
    have hjn : j ≤ n / d := by change j ≤ u; dsimp [j]; omega
    have legal : d * j ≤ n := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hjn
    refine ⟨d * j, mem_image.mpr ⟨j, hj, rfl⟩, Nat.mul_pos hd (mem_Icc.mp hj).1, legal, ?_⟩
    dsimp; rw [Nat.sub_mul_div]
    have div := Nat.mod_add_div u (k + 1)
    change r + (k + 1) * (u / (k + 1)) = u at div
    have e : u - j = t + (k + 1) * (u / (k + 1)) := by dsimp [j]; omega
    change (u - j) % (k + 1) = t
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ht.trans bound)]

/-- **Nimber for bounded removals in multiples of a fixed step.**
Choose a positive step $d$ and a natural cap $k$. From a heap of any natural size $n$ one
may remove $d,2d,\ldots,kd$, provided enough counters remain. Its value in normal play is
the Nim heap of size $\lfloor n/d\rfloor\bmod(k+1)$. In particular $k=0$ permits no moves.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.4, p. 32, gives two particular menus. This
formula for all positive steps and natural caps, including the empty menu, is proved here. -/
theorem scaled_nimber (d k n : ℕ) (hd : 0 < d) :
    SpragueGrundy.Equiv (game ((Icc 1 k).image (d * ·)) n) (nimHeap ((n / d) % (k + 1))) :=
  identifies (from_heap (scaled_heap d k hd) n) n

/-- **The disjunctive sum with three subtraction menus.**
Given natural heap sizes $a,b,c$, a move changes one heap only. Its removal must fit the heap
and must lie in $\{1,3,4\}$, $\{2,4,6\}$ or $\{1,\ldots,20\}$ according to the chosen heap,
in that order. An empty heap is allowed and a player without a move loses.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.4, p. 32, supplies these three rules and asks
who wins from one hundred per heap. Their composition using game sums is encoded here. -/
noncomputable abbrev threeGame (a b c : ℕ) : ImpartialGame :=
  gameSum (game {1, 3, 4} a) (gameSum (game {2, 4, 6} b) (game (Icc 1 20) c))

private abbrev v (p : ℕ × ℕ × ℕ) := firstValue p.1 ^^^ ((p.2.1 / 2) % 4 ^^^ p.2.2 % 21)

private theorem three_cert (a b c : ℕ) : Cert (threeGame a b c) v := by
  have B := from_heap (scaled_heap 2 3 (by decide)) b
  have C := from_heap (scaled_heap 1 20 (by decide)) c
  rw [show multiples 2 3 = {2, 4, 6} by decide] at B
  rw [show multiples 1 20 = Icc 1 20 by decide] at C
  simpa only [Nat.div_one] using sum_cert (from_heap first_heap a) (sum_cert B C)

/-- **Exact nimber of the three-heap sum.**
For natural heap sizes $a,b,c$ and the respective legal removal menus $\{1,3,4\}$,
$\{2,4,6\}$ and $\{1,\ldots,20\}$, the starting game is equivalent in every disjunctive
sum to the Nim heap of size $A(a)\oplus(\lfloor b/2\rfloor\bmod 4)\oplus(c\bmod 21)$.
Here $A$ repeats $0,1,0,1,2,3,2$ from index zero, and $\oplus$ denotes bitwise exclusive or.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.4, p. 32, asks for a single starting outcome;
the full nimber formula for all three heap sizes is derived here. -/
theorem three_nimber (a b c : ℕ) : SpragueGrundy.Equiv (threeGame a b c)
    (nimHeap (firstValue a ^^^ ((b / 2) % 4 ^^^ c % 21))) :=
  identifies (three_cert a b c) (threeGame a b c).start

/-- **Nimber of the single heap with moves one, three and four.**
For every natural initial heap $n$, its normal-play value with allowed removals $1,3,4$ is
that of a Nim heap of size $A(n)$, where $A$ repeats $0,1,0,1,2,3,2$ starting at index zero.
Removals larger than the current heap are never legal.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.4, p. 32, specifies this as one of three menus.
The single-heap value for every starting size is proved here. -/
theorem first_nimber (n : ℕ) : SpragueGrundy.Equiv (game {1, 3, 4} n) (nimHeap (firstValue n)) :=
  identifies (from_heap first_heap n) n

private theorem isP_cert {G : ImpartialGame} {f : G.Pos → ℕ} (c : Cert G f) (p : G.Pos) :
    IsP G p ↔ f p = 0 := by
  induction p using (wfRel G).induction with
  | h p ih =>
    rw [isP_iff]
    constructor
    · intro no
      by_contra ne
      obtain ⟨q, m, zero⟩ := (c p).2 0 (Nat.pos_of_ne_zero ne)
      exact no q m ((ih q m).mpr zero)
    · intro zero q m hp
      exact (c p).1 q m (((ih q m).mp hp).trans zero.symm)

/-- **The only winning opening from three heaps of size one hundred.**
With the respective subtraction menus $\{1,3,4\}$, $\{2,4,6\}$ and $\{1,\ldots,20\}$,
the position $(100,100,100)$ is winning for the player to move. A triple of natural sizes
is a legal opening that leaves a losing turn for the opponent if and only if the triple is
$(100,100,86)$. Thus the unique winning opening takes fourteen counters from the third heap.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft (13 December 2016), Exercise 1.4, p. 32, asks for the winning player at this
position. The unique winning opening and its losing-follower certificate are proved here. -/
theorem winning_opening : let G := threeGame 100 100 100
    ¬ IsP G G.start ∧ ∀ q : ℕ × ℕ × ℕ, q ∈ G.moves G.start ∧ IsP G q ↔ q = (100, 100, 86) := by
  let G := threeGame 100 100 100
  change ¬ IsP G G.start ∧ ∀ q : G.Pos, q ∈ G.moves G.start ∧ IsP G q ↔ q = (100, 100, 86)
  have label (q : G.Pos) : IsP G q ↔ v q = 0 := isP_cert (three_cert 100 100 100) q
  constructor
  · rw [label]; decide
  · intro q; rw [label]; constructor
    · rintro ⟨move, zero⟩
      rcases (mem_gameSum_moves_iff ..).mp move with ⟨a, _, rfl⟩ | ⟨bc, m, rfl⟩
      · -- Changing the first heap would require its value to be eighteen.
        change v (a, 100, 100) = 0 at zero
        simp only [v, show (100 / 2 % 4 ^^^ 100 % 21 : ℕ) = 18 by decide +kernel] at zero
        have impossible := Nat.xor_eq_zero_iff.mp zero
        unfold firstValue at impossible; split at impossible <;> omega
      · rcases (mem_gameSum_moves_iff ..).mp m with ⟨b, _, rfl⟩ | ⟨c, mc, rfl⟩
        · -- The second component is always below four, never sixteen.
          change v (100, b, 100) = 0 at zero
          simp only [v, show firstValue 100 = 0 by decide, show 100 % 21 = 16 by decide] at zero
          rw [Nat.zero_xor, Nat.xor_eq_zero_iff] at zero; omega
        · -- Among the accessible third heaps, 80 through 99, only 86 is 2 modulo 21.
          change v (100, 100, c) = 0 at zero
          simp only [v, show firstValue 100 = 0 by decide, show 100 / 2 % 4 = 2 by decide] at zero
          rw [Nat.zero_xor, Nat.xor_eq_zero_iff] at zero
          obtain ⟨s, hs, _, _, eq⟩ := mem_game_moves.mp mc
          obtain ⟨_, cap⟩ := mem_Icc.mp hs
          change 100 - s = c at eq
          rw [← eq] at zero ⊢
          have e : 100 - s = 86 := by omega
          exact congrArg (fun x : ℕ => (100, 100, x)) e
    · rintro rfl
      refine ⟨(mem_gameSum_moves_iff ..).mpr (Or.inr ⟨(100, 86), ?_, rfl⟩), by decide⟩
      exact (mem_gameSum_moves_iff ..).mpr (Or.inr ⟨86, mem_game_moves.mpr
        ⟨14, by decide, by decide, by decide, rfl⟩, rfl⟩)

end MathlibExt.GameTheory.ThreeMenuSubtraction
