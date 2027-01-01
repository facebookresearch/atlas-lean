/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Dichromatic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circular colorings and cycle imbalance

Fix integers `p ≥ 2*q > 0`. An oriented edge imposes an integer height rise between `q` and
`p - q`. The obstruction to these difference inequalities is exactly a simple cycle with too
few edges in one of its two directions. Reducing feasible heights modulo `p` gives colors.
-/
namespace SimpleGraph.CircularImbalance
open Finset
variable {V : Type*} {G : SimpleGraph V}

/-- **Permitted circular separation.** Two representatives on the integer circle of length
`p` leave at least `q` slots in both directions. This uses no division or rounding.

Source: Hong-Gwa Yeh, [*Circular colorings, orientations, and weighted digraphs*, §1, p. 2](https://arxiv.org/pdf/math/0701117#page=2), definition of a `(k,d)`-coloring. -/
@[expose] public def Separated (p q x y : ℕ) : Prop :=
  (x + q ≤ y ∧ y + q ≤ x + p) ∨ (y + q ≤ x ∧ x + q ≤ y + p)

/-- **Circular colorability at an integer ratio.** Assign residues `0,…,p−1` to vertices so
that adjacent residues have circular separation at least `q`. No coprimality of `p,q` is needed.

Source: Yeh, [§1, p. 2](https://arxiv.org/pdf/math/0701117#page=2). -/
@[expose] public def CircularColorable (G : SimpleGraph V) (p q : ℕ) : Prop :=
  ∃ c : V → Fin p, ∀ ⦃x y⦄, G.Adj x y → Separated p q (c x).val (c y).val

/-- **Forward count along a traversal.** Count the darts of a Mathlib walk aligned with the chosen
table; for an orientation, traversing the same edge in reverse exchanges forward and backward.

Source: Yeh, [§1, pp. 1–2](https://arxiv.org/pdf/math/0701117#page=2), for the two traversal counts. -/
@[expose] public def forward (D : V → V → Bool) {x y} (w : G.Walk x y) : ℕ :=
  (w.darts.filter fun d => D d.fst d.snd).length

/-- **Cycle imbalance bound.** On every ordinary simple cycle, in either traversal, `q` times
the length is at most `p` times the smaller of the forward and backward counts. This form
never divides by zero, and rules out a consistently directed cycle when `q > 0`.

Source: Yeh, [§1, pp. 2–4](https://arxiv.org/pdf/math/0701117#page=4), for `τ(C,ω)`; Yeh reports the
all-cycle condition of Goddyn, Tarsi and Zhang for acyclic orientations. -/
@[expose] public def Balanced (G : SimpleGraph V) (D : V → V → Bool) (p q : ℕ) : Prop :=
  ∀ x (w : G.Walk x x), w.IsCycle →
    q * w.length ≤ p * min (forward D w) (w.length - forward D w)

private lemma rev_edge {D : V → V → Bool} (ori : G.IsOrientation fun x y => D x y) {x y}
    (h : G.Adj x y) : D y x = !(D x y) := by
  have eq := ori.2 x y h; cases h₁ : D x y <;> cases h₂ : D y x <;> simp_all

private lemma fcons (D : V → V → Bool) {x y z} (h : G.Adj x y) (w : G.Walk y z) :
    forward D (w.cons h) = (if D x y then 1 else 0) + forward D w := by
  cases eq : D x y <;> simp [forward, Walk.darts_cons, eq, Nat.add_comm]

private lemma flen (D : V → V → Bool) {x y} (w : G.Walk x y) : forward D w ≤ w.length := by
  simpa [forward] using List.length_filter_le (fun d : G.Dart => D d.fst d.snd) w.darts

private lemma freverse {D : V → V → Bool} (ori : G.IsOrientation fun x y => D x y) {x y}
    (w : G.Walk x y) : forward D w.reverse = w.length - forward D w := by
  have h (l : List G.Dart) : ((l.map Dart.symm).filter fun d => D d.fst d.snd).length +
      (l.filter fun d => D d.fst d.snd).length = l.length := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      have rev := rev_edge ori d.adj
      cases eq : D d.fst d.snd <;> simp_all <;> omega
  have eq := h w.darts
  simp only [forward, Walk.darts_reverse, List.filter_reverse,
    List.length_reverse, ← w.length_darts]; omega

/-- **Signed step constraint.** Traversing an oriented edge requires height increment at
least `q`; traversing it backward requires increment at least `q-p`. The two inequalities on
a single edge are exactly the lower and upper bounds on its oriented height rise.

Source: Yeh, [§2, p. 4](https://arxiv.org/pdf/math/0701117#page=4), weight `c − rT`, scaled to integral parameters. -/
@[expose] public def step (D : V → V → Bool) (p q : ℕ) (x y : V) : ℤ :=
  if D x y then (q : ℤ) else (q : ℤ) - p

private def weight (f : V → V → ℤ) {x y : V} : G.Walk x y → ℤ
  | .nil => 0
  | .cons (v := z) _ w => f x z + weight f w

private lemma append_weight (f : V → V → ℤ) {x y z} (u : G.Walk x y) (v : G.Walk y z) :
    weight f (u.append v) = weight f u + weight f v := by
  induction u with
  | nil => simp [weight]
  | cons _ _ ih => simp [weight, ih, add_assoc]

private lemma score (D : V → V → Bool) (p q : ℕ) {x y} (w : G.Walk x y) :
    weight (step D p q) w = (q : ℤ) * w.length - (p : ℤ) * (w.length - forward D w : ℕ) := by
  induction w with
  | nil => simp [weight, forward]
  | @cons x y z h w ih =>
    have le := flen D w; rw [weight, ih, fcons, Walk.length_cons]; unfold step
    cases eq : D x y
    · simp only [Bool.false_eq_true, ite_false, zero_add, Nat.cast_add, Nat.cast_one]
      rw [show w.length + 1 - forward D w = (w.length - forward D w) + 1 by omega,
        Nat.cast_add, Nat.cast_one]; ring
    · simp only [ite_true, Nat.cast_add, Nat.cast_one]
      rw [show w.length + 1 - (1 + forward D w) = w.length - forward D w by omega]; ring

private lemma cost_le {f : V → V → ℤ} {h : V → ℤ}
    (valid : ∀ ⦃x y⦄, G.Adj x y → h x + f x y ≤ h y) {x y} (w : G.Walk x y) :
    h x + weight f w ≤ h y := by
  induction w with
  | nil => simp [weight]
  | cons edge _ ih => have := valid edge; simp only [weight]; omega

private lemma bound_of_height {D : V → V → Bool} {p q : ℕ} (ori : G.IsOrientation fun x y => D x y)
    {h : V → ℤ} (valid : ∀ ⦃x y⦄, G.Adj x y → h x + step D p q x y ≤ h y) :
    Balanced G D p q := by
  have back {x} (w : G.Walk x x) : q * w.length ≤ p * (w.length - forward D w) := by
    have le := cost_le valid w; rw [score] at le; exact_mod_cast (show (q : ℤ) * w.length ≤
      (p : ℤ) * (w.length - forward D w : ℕ) by omega)
  intro x w _; have rev := back w.reverse; rw [Walk.length_reverse, freverse ori] at rev
  have le := flen D w; rw [show w.length - (w.length - forward D w) = forward D w by omega] at rev
  rcases le_total (forward D w) (w.length - forward D w) with h | h
  · rwa [min_eq_left h]
  · simpa [min_eq_right h] using back w

private lemma nonpos_cycle {D : V → V → Bool} {p q : ℕ} (bal : Balanced G D p q) {x}
    {w : G.Walk x x} (cyc : w.IsCycle) : weight (step D p q) w ≤ 0 := by
  rw [score, sub_nonpos]
  exact_mod_cast (bal x w cyc).trans (Nat.mul_le_mul_left _ (min_le_right ..))

private lemma backtrack {D : V → V → Bool} {p q : ℕ} (hp : 2 * q ≤ p)
    (ori : G.IsOrientation fun x y => D x y) {x y} (h : G.Adj x y) :
    step D p q x y + step D p q y x ≤ 0 := by
  rw [step, step, rev_edge ori h]; cases D x y <;> simp <;> omega

-- Close a simple path by a single edge. A closed traversal with fewer than three edges is
-- an immediate reversal; it is deliberately not fed to the simple-cycle hypothesis.
private lemma close_path {f : V → V → ℤ}
    (two : ∀ ⦃x y⦄, G.Adj x y → f x y + f y x ≤ 0)
    (cycle : ∀ x (w : G.Walk x x), w.IsCycle → weight f w ≤ 0)
    {x y} (h : G.Adj x y) (u : G.Walk y x) (path : u.IsPath) : weight f (u.cons h) ≤ 0 := by
  by_cases long : 3 ≤ (u.cons h).length
  · apply cycle; apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    exact ⟨by simpa using path, long⟩
  · cases u with
    | nil => exact (h.ne rfl).elim
    | cons edge rest =>
      have zero : rest.length = 0 := by simp only [Walk.length_cons] at long; omega
      obtain rfl := Walk.eq_of_length_eq_zero zero
      have hz := Walk.length_eq_zero_iff.mp zero; cases hz
      simpa [weight] using two h

private lemma simplify_walk {f : V → V → ℤ}
    (two : ∀ ⦃x y⦄, G.Adj x y → f x y + f y x ≤ 0)
    (cycle : ∀ x (w : G.Walk x x), w.IsCycle → weight f w ≤ 0) {x y} (w : G.Walk x y) :
    ∃ s : G.Walk x y, s.IsPath ∧ weight f w ≤ weight f s := by
  classical
  induction w with
  | nil => exact ⟨.nil, by simp, le_rfl⟩
  | @cons x y z edge w ih =>
    obtain ⟨s, path, le⟩ := ih; by_cases mem : x ∈ s.support
    · let u := s.takeUntil x mem; let v := s.dropUntil x mem
      have drop := close_path (f := f) (fun {_ _} h => two h) cycle edge u (path.takeUntil mem)
      have eq : weight f u + weight f v = weight f s := (append_weight ..).symm.trans
        (congrArg (weight f) (s.take_spec mem))
      refine ⟨v, path.dropUntil mem, ?_⟩; simp only [weight] at drop ⊢; omega
    · exact ⟨s.cons edge, (Walk.cons_isPath_iff ..).mpr ⟨path, mem⟩, by simp only [weight]; omega⟩


/-- **Bounded integral walk scores.** Starting at `x`, maximize the signed step sum over
walks of at most `n` edges. The empty walk contributes zero. Negative candidate scores can
therefore be truncated at zero. This relaxation works on disconnected graphs as well.

Source: Yeh, [§2, p. 4](https://arxiv.org/pdf/math/0701117#page=4), for the signed weights; this bounded dynamic program is derived here. -/
@[expose] public def best [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : V → V → Bool)
    (p q : ℕ) : ℕ → V → ℕ
  | 0, _ => 0
  | n + 1, x => univ.sup fun y =>
      if G.Adj x y then (step D p q x y + best G D p q n y).toNat else 0

private lemma major [Fintype V] [DecidableRel G.Adj] (D : V → V → Bool) (p q : ℕ) (n : ℕ)
    {x y} (w : G.Walk x y) (len : w.length ≤ n) : weight (step D p q) w ≤ best G D p q n x := by
  induction n generalizing x y with
  | zero => have hz := Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len); cases hz; rfl
  | succ n ih =>
    cases w with
    | nil => simp [weight]
    | @cons x z y e w =>
      have h := ih w (by simpa only [Walk.length_cons, Nat.succ_le_succ_iff] using len)
      have ge := le_sup (s := (univ : Finset V)) (f := fun y => if G.Adj x y then
        (step D p q x y + best G D p q n y).toNat else 0) (mem_univ z)
      change _ ≤ best G D p q (n + 1) x at ge; rw [ite_eq_left e] at ge
      simp only [weight]; omega

private lemma attain [Fintype V] [DecidableRel G.Adj] (D : V → V → Bool) (p q n : ℕ) (x : V) :
    ∃ y, ∃ w : G.Walk x y, w.length ≤ n ∧ weight (step D p q) w = best G D p q n x := by
  induction n generalizing x with
  | zero => exact ⟨x, .nil, le_rfl, rfl⟩
  | succ n ih =>
    by_cases zero : best G D p q (n + 1) x = 0
    · exact ⟨x, .nil, Nat.zero_le _, by simp [weight, zero]⟩
    obtain ⟨z, _, eq⟩ := exists_mem_eq_sup univ ⟨x, mem_univ _⟩ (fun y => if G.Adj x y then
      (step D p q x y + best G D p q n y).toNat else 0)
    change best G D p q (n + 1) x = _ at eq
    by_cases e : G.Adj x z
    · rw [ite_eq_left e] at eq; obtain ⟨y, w, len, score'⟩ := ih z
      refine ⟨y, w.cons e, by simpa using len, ?_⟩; rw [weight, score']; omega
    · exact (zero (by simpa [e] using eq)).elim

/-- **Height recovered from an orientation.** On a finite graph, negate each vertex's optimum
starting score with budget `|V|−1`. If the table is an orientation of the graph, `2*q ≤ p` and all
simple cycles satisfy the imbalance bound, no better score requires repeated vertices, and one
finite height vector satisfies all the edge constraints.

Source: Yeh, [§2, pp. 4–7](https://arxiv.org/pdf/math/0701117#page=4), for the difference inequalities and reduction modulo the circumference; this recovery method is derived here. -/
@[expose] public def height [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → V → Bool) (p q : ℕ) (x : V) : ℤ := -(best G D p q (Fintype.card V - 1) x : ℤ)

/-- **Simple-cycle feasibility implies local difference inequalities.** For an orientation of a
finite graph with `2*q ≤ p` whose simple cycles all satisfy the imbalance bound, the recovered
height satisfies the lower bound on every directed traversal. Backtracks cost `2q-p ≤ 0`; ordinary
simple cycles are the only other obstructions.

Source: Yeh, [§1, pp. 2–4 and §2, p. 4](https://arxiv.org/pdf/math/0701117#page=4); the bounded-walk extraction is proved here. -/
public theorem height_valid [Fintype V] [DecidableRel G.Adj] {D : V → V → Bool} {p q : ℕ}
    (hp : 2 * q ≤ p) (ori : G.IsOrientation fun x y => D x y) (bal : Balanced G D p q)
    {x y} (edge : G.Adj x y) : height G D p q x + step D p q x y ≤ height G D p q y := by
  obtain ⟨z, w, _, val⟩ := attain (G := G) D p q (Fintype.card V - 1) y
  obtain ⟨s, path, red⟩ := simplify_walk (f := step D p q) (fun {_ _} e => backtrack hp ori e)
    (fun _ _ cyc => nonpos_cycle bal cyc) (w.cons edge)
  have len := path.length_lt; have upper := major D p q (Fintype.card V - 1) s (by omega)
  rw [weight, val] at red; unfold height; omega

/-- **Integer potential criterion for an orientation.** For an orientation of a finite graph and
`2*q ≤ p`, the all-cycle imbalance bound holds if and only if there is a single integer potential
that rises by between `q` and `p−q` on each oriented edge. The potential need not already lie in
the color range.

Source: Yeh, [§1, pp. 2–4 and §2, pp. 4–7](https://arxiv.org/pdf/math/0701117#page=4), for the orientation condition and signed weights. -/
public theorem potential_iff [Finite V] {D : V → V → Bool} {p q : ℕ} (hp : 2 * q ≤ p)
    (ori : G.IsOrientation fun x y => D x y) : Balanced G D p q ↔
      ∃ H : V → ℤ, ∀ ⦃x y⦄, D x y = true → (q : ℤ) ≤ H y - H x ∧ H y - H x ≤ (p : ℤ) - q := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · intro bal; refine ⟨height G D p q, fun {x y} d => ?_⟩
    have e := ori.1 x y d; have v := height_valid hp ori bal e
    have u := height_valid hp ori bal e.symm
    simp only [step, rev_edge ori e, d, Bool.not_true, ite_true,
      Bool.false_eq_true, ite_false] at v u
    omega
  · rintro ⟨H, valid⟩; apply bound_of_height ori (h := H); intro x y e
    cases eq : D x y
    · have v := valid (show D y x = true by simp [rev_edge ori e, eq]); simp [step, eq]; omega
    · have v := valid eq; simp [step, eq]; omega

private lemma residue_gap {p q : ℕ} (hp : 0 < p) {x y : ℤ}
    (lo : (q : ℤ) ≤ y - x) (hi : y - x ≤ (p : ℤ) - q) (pos : 0 < q) :
    Separated p q (x % p).toNat (y % p).toNat := by
  let d := y - x; let s := x % p
  have sp : 0 ≤ s := Int.emod_nonneg _ (by omega)
  have sl : s < p := Int.emod_lt_of_pos _ (by omega)
  have ry : y % p = (s + d) % p := by rw [Int.emod_add_emod]; congr 1; dsimp [d]; omega
  change Separated p q s.toNat _; rw [ry]; unfold Separated
  by_cases small : s + d < p
  · rw [Int.emod_eq_of_lt (by dsimp [d]; omega) small]; left; dsimp [d] at *; omega
  · have wrapped : (s + d) % p = s + d - p := by
      calc
        _ = ((s + d - p) + p) % p := by rw [sub_add_cancel]
        _ = (s + d - p) % p := Int.add_emod_right ..
        _ = _ := Int.emod_eq_of_lt (by omega) (by dsimp [d]; omega)
    rw [wrapped]; right; dsimp [d] at *; omega

/- **Reducing an integral height to a circular color.** The canonical representative of
an integer modulo a positive circumference, including for negative recovered heights.

Source: Yeh, [§2, pp. 4–6](https://arxiv.org/pdf/math/0701117#page=6), for reduction of a potential modulo the circumference. -/
/-- **Recovering a circular coloring from a fixed cycle certificate.** Reduce the bounded
integer heights modulo `p`. The result has the requested circular separation on every edge;
reducing modulo `p` is not required to preserve the linear order of the heights.

Source: Yeh, [§2, pp. 4–7](https://arxiv.org/pdf/math/0701117#page=4), for the potential and modular construction. -/
public theorem recover [Fintype V] [DecidableRel G.Adj] {D : V → V → Bool} {p q : ℕ}
    (hq : 0 < q) (hp : 2 * q ≤ p) (ori : G.IsOrientation fun x y => D x y)
    (bal : Balanced G D p q) {x y} (edge : G.Adj x y) :
    Separated p q (height G D p q x % p).toNat (height G D p q y % p).toNat := by
  have one := height_valid hp ori bal edge; have two := height_valid hp ori bal edge.symm
  rw [step] at one two; rw [rev_edge ori edge] at two
  cases eq : D x y
  · simp [eq] at one two
    have h := residue_gap (p := p) (q := q) (by omega) (x := height G D p q y)
      (y := height G D p q x) (by omega) (by omega) hq
    exact h.elim Or.inr Or.inl
  · simp [eq] at one two
    exact residue_gap (p := p) (q := q) (by omega) (x := height G D p q x)
      (y := height G D p q y) (by omega) (by omega) hq

/-- **Circular coloring by cycle imbalance.** For `p ≥ 2q` and `q > 0`, a finite simple
graph has a circular `(p,q)`-coloring exactly when it has an orientation such that every
simple cycle `C` satisfies `q * |C| ≤ p * min(forward, backward)`. The graph need not be
connected, and the orientation is not assumed to come from a coloring.

Source: Yeh, [§1, pp. 2–4 and §2, pp. 6–7](https://arxiv.org/pdf/math/0701117#page=4): Corollary 3
(credited to Zhu) gives sufficiency for any orientation, Yeh reports the Goddyn–Tarsi–Zhang
sufficient condition for acyclic orientations, and Theorem 1's proof telescopes the converse.
This equivalence for arbitrary orientations and all simple cycles is derived here. -/
public theorem circular_iff [Finite V] {p q : ℕ} (hq : 0 < q) (hp : 2 * q ≤ p) :
    CircularColorable G p q ↔ ∃ D : V → V → Bool,
      (G.IsOrientation fun x y => D x y) ∧ Balanced G D p q := by
  classical
  constructor
  · rintro ⟨c, ok⟩; let D (x y : V) := decide (G.Adj x y ∧ c x < c y)
    have ori : G.IsOrientation fun x y => D x y := by
      constructor
      · intro x y d; exact (of_decide_eq_true d).1
      · intro x y e; have gap := ok e; simp only [D, decide_eq_true_eq, e, e.symm, true_and]
        rcases gap with g | g <;> change _ < _ ∧ _ ∨ _ < _ ∧ _ <;> simp only [Fin.lt_def] <;> omega
    refine ⟨D, ori, (potential_iff hp ori).mpr ⟨fun x => (c x).val, ?_⟩⟩
    intro x y d; obtain ⟨edge, lt⟩ := of_decide_eq_true d; have gap := ok edge
    change (c x).val < (c y).val at lt; dsimp only; rcases gap with g | g <;> omega
  · rintro ⟨D, ori, bal⟩; let _ := Fintype.ofFinite V
    exact ⟨fun x => ⟨(height G D p q x % p).toNat, by
      have := Int.emod_lt_of_pos (height G D p q x) (show (0 : ℤ) < p by omega)
      omega⟩,
      fun {_ _} edge => recover hq hp ori bal edge⟩


/-- **Orientation certificate check without cycle enumeration.** Check that the table really
orients the input graph and that its recovered heights satisfy all local constraints. This
finite test neither guesses a coloring nor enumerates simple cycles.

Source: Yeh, [§1, pp. 2–4 and §2, p. 4](https://arxiv.org/pdf/math/0701117#page=4); the local test and bounded relaxation are derived here. -/
@[expose] public def check [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : V → V → Bool) (p q : ℕ) : Bool := decide
  ((∀ x y, D x y = true → G.Adj x y) ∧ (∀ x y, G.Adj x y → D y x = !(D x y)) ∧
    ∀ x y, G.Adj x y → height G D p q x + step D p q x y ≤ height G D p q y)

/-- **Soundness and completeness of orientation checking.** On a finite graph with `2*q ≤ p`,
acceptance means that the table is an orientation and that it obeys the bound on every simple
cycle. Under these conditions a failed check on a table that is already an orientation certifies
the existence of an offending cycle.

Source: Yeh, [§1, pp. 2–4](https://arxiv.org/pdf/math/0701117#page=4), for the cycle bound; the equivalence with this test is proved here. -/
public theorem check_spec [Fintype V] [DecidableRel G.Adj] (D : V → V → Bool) {p q : ℕ}
    (hp : 2 * q ≤ p) : check G D p q = true ↔
      (G.IsOrientation fun x y => D x y) ∧ Balanced G D p q := by
  rw [check, decide_eq_true_eq]; constructor
  · rintro ⟨sub, opp, localOk⟩
    have ori : G.IsOrientation fun x y => D x y := by
      refine ⟨sub, fun x y e => ?_⟩; dsimp only; rw [opp x y e]; cases D x y <;> simp
    exact ⟨ori, bound_of_height ori (h := height G D p q) (fun {_ _} => localOk _ _)⟩
  · rintro ⟨ori, bal⟩
    exact ⟨ori.1, fun _ _ e => rev_edge ori e, fun _ _ e => height_valid hp ori bal e⟩

/-- **Ordinary coloring is unit separation.** Circular `(p,1)`-colorability is precisely
Mathlib `p`-colorability: distinct residues are at distance at least one in both directions.

Source: Yeh, [§1, p. 2](https://arxiv.org/pdf/math/0701117#page=2), for the integer definition and its relation to ordinary coloring. -/
public theorem unit_gap (G : SimpleGraph V) (p : ℕ) : CircularColorable G p 1 ↔ G.Colorable p := by
  have iff (x y : Fin p) : Separated p 1 x.val y.val ↔ x ≠ y := by
    simp only [Separated, ne_eq, Fin.ext_iff]; have := x.isLt; have := y.isLt; omega
  constructor
  · rintro ⟨c, ok⟩; exact ⟨Coloring.mk c (fun {_ _} e => (iff ..).mp (ok e))⟩
  · rintro ⟨c⟩; exact ⟨c, fun {_ _} e => (iff ..).mpr (c.valid e)⟩

/-- **Cycle-length lower bound.** On a simple cycle of length `m`, the smaller traversal
count is at most `⌊m/2⌋`. Thus a single odd cycle can exclude a ratio strictly above two,
without examining any particular orientation.

Source: Yeh, [§1, pp. 2–4](https://arxiv.org/pdf/math/0701117#page=4), for the two traversal counts; the bound follows by forgetting the orientation. -/
public theorem cycle_obstruction [Finite V] {p q : ℕ} (hq : 0 < q) (hp : 2 * q ≤ p)
    (color : CircularColorable G p q) {x} {w : G.Walk x x} (cyc : w.IsCycle) :
    q * w.length ≤ p * (w.length / 2) := by
  obtain ⟨D, _, bal⟩ := (circular_iff hq hp).mp color; have le := flen D w
  exact (bal x w cyc).trans (Nat.mul_le_mul_left _ (by omega))

private abbrev pairRatio (z : ℕ × ℕ) : ℚ := (z.1 : ℚ) / z.2
private abbrev counts (D : V → V → Bool) {x y : V} (w : G.Walk x y) : ℕ × ℕ :=
  (w.length, min (forward D w) (w.length - forward D w))
private lemma ratio_le {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) :
    pairRatio (a, b) ≤ pairRatio (c, d) ↔ d * a ≤ c * b := by
  change (a : ℚ) / b ≤ c / d ↔ _
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd), mul_comm (d : ℕ)]
  exact_mod_cast Iff.rfl

private lemma tighten [Finite V] {D : V → V → Bool} {p q : ℕ} (hq : 0 < q) (hp : 2 * q ≤ p)
    (bal : Balanced G D p q) : ∃ a b : ℕ, 0 < b ∧ 2 * b ≤ a ∧ a ≤ max 2 (Nat.card V) ∧
      Balanced G D a b ∧ pairRatio (a, b) ≤ pairRatio (p, q) ∧
      ((a, b) = (2, 1) ∨ ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ counts D w = (a, b)) := by
  classical
  let N := Nat.card V
  let S := insert (2, 1) (((range (N + 1)) ×ˢ (range (N + 1))).filter fun z =>
    ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ counts D w = z)
  have mem {x} {w : G.Walk x x} (cyc : w.IsCycle) : counts D w ∈ S := by
    have len := cyc.length_le_natCard
    apply mem_insert_of_mem; apply mem_filter.mpr; refine ⟨mem_product.mpr ⟨?_, ?_⟩, x, w, cyc, rfl⟩
    · apply mem_range.mpr; change w.length < N + 1; omega
    · apply mem_range.mpr; change min _ _ < N + 1; have := flen D w; omega
  have pos {x} {w : G.Walk x x} (cyc : w.IsCycle) : 0 < (counts D w).2 := by
    have cond := bal x w cyc; have L := cyc.three_le_length
    by_contra! zero; have z : (counts D w).2 = 0 := by omega
    change q * w.length ≤ p * (counts D w).2 at cond; rw [z, mul_zero] at cond
    exact (not_le_of_gt (Nat.mul_pos hq (by omega))) cond
  obtain ⟨⟨a, b⟩, inS, mx⟩ := exists_max_image S pairRatio (insert_nonempty ..)
  have cases' : (a, b) = (2, 1) ∨ ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ counts D w = (a, b) :=
    by
      rcases mem_insert.mp inS with eq | h
      · exact Or.inl eq
      · obtain ⟨_, w⟩ := mem_filter.mp h; exact Or.inr w
  have hb : 0 < b := by
    rcases cases' with eq | ⟨x, w, cyc, eq⟩
    · have z : b = 1 := congrArg Prod.snd eq; omega
    · have z : (counts D w).2 = b := congrArg Prod.snd eq; exact z ▸ pos cyc
  have lower := (ratio_le (by decide : 0 < 1) hb).mp (mx (2, 1) (mem_insert_self ..))
  refine ⟨a, b, hb, by omega,?_,?_,?_, cases'⟩
  · rcases cases' with h | ⟨x, w, cyc, eq⟩
    · have z : a = 2 := congrArg Prod.fst h; omega
    · have z : w.length = a := congrArg Prod.fst eq; have := cyc.length_le_natCard; omega
  · intro x w cyc; exact (ratio_le (pos cyc) hb).mp (mx (counts D w) (mem cyc))
  · rcases cases' with h | ⟨x, w, cyc, eq⟩
    · rw [h]; exact (ratio_le (by decide) hq).mpr (by omega)
    · rw [← eq]; exact (ratio_le (pos cyc) hq).mpr (bal x w cyc)


/-- **Increasing the circular ratio preserves colorability.** For admissible parameters,
colorability depends on their ratio, not on a particular representation of the fraction.
The same orientation certificate works after increasing `p/q`.

Source: Yeh, [§1, p. 2](https://arxiv.org/pdf/math/0701117#page=2), for the ratio interpretation; the proof transports the cycle inequalities. -/
public theorem ratio_mono [Finite V] {p q r s : ℕ} (hq : 0 < q) (hp : 2 * q ≤ p)
    (hs : 0 < s) (hr : 2 * s ≤ r) (le : p * s ≤ r * q) (ok : CircularColorable G p q) :
    CircularColorable G r s := by
  obtain ⟨D, ori, bal⟩ := (circular_iff hq hp).mp ok
  apply (circular_iff hs hr).mpr; refine ⟨D, ori, fun x w cyc => ?_⟩
  let m := min (forward D w) (w.length - forward D w)
  have u := Nat.mul_le_mul_left s (bal x w cyc); have v := Nat.mul_le_mul_right m le
  apply Nat.le_of_mul_le_mul_left _ hq
  calc
    q * (s * w.length) = s * (q * w.length) := by ring
    _ ≤ s * (p * m) := u
    _ = p * s * m := by ring
    _ ≤ r * q * m := v
    _ = q * (r * m) := by ring

/-- **Feasible circular ratios at least two.** The rational ratios `p/q` of circular
colorings, restricted to `p ≥ 2q` and `q > 0`. On graphs with an edge the first restriction
is automatic. On an edgeless graph the least ratio in this restricted set is two.

Source: Yeh, [§1, p. 2](https://arxiv.org/pdf/math/0701117#page=2), for circular chromatic number via feasible ratios. -/
@[expose] public def ratios (G : SimpleGraph V) : Set ℚ :=
  {t | ∃ p q : ℕ, 0 < q ∧ 2 * q ≤ p ∧ CircularColorable G p q ∧ (p : ℚ) / q = t}

/-- **Attainment and a tight cycle at the optimum.** For a finite graph, among admissible ratios
there is a least one `a/b` with `a ≤ max(2, |V|)`. It comes with a single orientation meeting
every cycle bound. Either the pair is `(2,1)`, or an actual simple cycle has length `a` and
smaller directional count `b`, attaining the worst ratio for that orientation. No division by a
zero cycle count or convention for the maximum over an empty cycle family is needed.

Source: Yeh, [§1, pp. 2–4 and §2, p. 7](https://arxiv.org/pdf/math/0701117#page=7), for the circular ratio and the orientation minimum of cycle maxima; the finite integer certificate is derived here. -/
public theorem optimal_ratio [Finite V] (G : SimpleGraph V) : ∃ (a b : ℕ) (D : V → V → Bool),
    0 < b ∧ 2 * b ≤ a ∧ a ≤ max 2 (Nat.card V) ∧ (G.IsOrientation fun x y => D x y) ∧
    Balanced G D a b ∧ IsLeast (ratios G) ((a : ℚ) / b) ∧
    ((a, b) = (2, 1) ∨ ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ w.length = a ∧
      min (forward D w) (w.length - forward D w) = b) := by
  classical
  let _ := Fintype.ofFinite V
  let N := max 2 (Nat.card V)
  let tight (D : V → V → Bool) (z : ℕ × ℕ) := z = (2, 1) ∨
    ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧ counts D w = z
  let S := ((range (N + 1)) ×ˢ (range (N + 1))).filter fun z : ℕ × ℕ =>
    0 < z.2 ∧ 2 * z.2 ≤ z.1 ∧ ∃ D : V → V → Bool, (G.IsOrientation fun x y => D x y) ∧
      Balanced G D z.1 z.2 ∧ tight D z
  have shrink {p q : ℕ} (hq : 0 < q) (hp : 2 * q ≤ p) (col : CircularColorable G p q) :
      ∃ z ∈ S, pairRatio z ≤ pairRatio (p, q) := by
    obtain ⟨D, ori, bal⟩ := (circular_iff hq hp).mp col
    obtain ⟨a, b, pos, lo, cap, good, le, wit⟩ := tighten hq hp bal; change a ≤ N at cap
    exact ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),
      mem_range.mpr (by dsimp; omega)⟩, pos, lo, D, ori, good, wit⟩, le⟩
  have start : CircularColorable G N 1 := (unit_gap ..).mpr (G.colorable_of_fintype.mono
    (by simp [N, Nat.card_eq_fintype_card]))
  obtain ⟨z, mem, _⟩ := shrink (by decide : 0 < 1) (by simp [N]) start
  obtain ⟨⟨a, b⟩, ab, small⟩ := exists_min_image S pairRatio ⟨z, mem⟩
  obtain ⟨inside, pos, lo, D, ori, bal, wit⟩ := mem_filter.mp ab
  have aa := mem_range.mp (mem_product.mp inside).1
  refine ⟨a, b, D, pos, lo, by change a ≤ N; exact Nat.le_of_lt_succ aa, ori, bal, ⟨?_,?_⟩,?_⟩
  · exact ⟨a, b, pos, lo,(circular_iff pos lo).mpr ⟨D, ori, bal⟩, rfl⟩
  · rintro t ⟨p, q, hq, hp, col, rfl⟩; obtain ⟨s, sm, le⟩ := shrink hq hp col
    exact (small s sm).trans le
  · rcases wit with eq | ⟨x, w, cyc, eq⟩
    · exact Or.inl eq
    · exact Or.inr ⟨x, w, cyc, congrArg Prod.fst eq, congrArg Prod.snd eq⟩


/-- **Exact circular threshold for odd cycles.** For the cycle on `2k+3` vertices the least
admissible circular ratio is `(2k+3)/(k+1)`. Necessity counts the two directions of its
canonical cycle. Sufficiency uses alternating color representatives and ratio monotonicity.

Source: Yeh, [§1, p. 2](https://arxiv.org/pdf/math/0701117#page=2), for circular coloring and cycle counts; this sharp family is derived here. -/
public theorem odd_cycle_iff (k : ℕ) {p q : ℕ} (hq : 0 < q) (hp : 2 * q ≤ p) :
    CircularColorable (cycleGraph (2 * k + 3)) p q ↔ (2 * k + 3) * q ≤ p * (k + 1) := by
  constructor
  · intro ok
    have le := cycle_obstruction hq hp ok (cycleGraph.isCycle_cycle (n := 2 * k))
    rw [cycleGraph.length_cycle, show (2 * k + 3) / 2 = k + 1 by omega] at le
    simpa [Nat.mul_comm] using le
  · intro le; apply ratio_mono (q := k + 1) (p := 2 * k + 3) (by omega) (by omega) hq hp le
    let N := 2 * k + 3
    let c (i : Fin N) : Fin N := ⟨if i.val % 2 = 0 then i.val / 2 else i.val / 2 + k + 2,
      by have := i.isLt; dsimp [N] at *; split <;> omega⟩
    refine ⟨c, fun {i j} adj => ?_⟩
    have gap {i j : Fin N} (h : (j - i).val = 1) : Separated N (k + 1) (c i).val (c j).val := by
      have hi := i.isLt; have hj := j.isLt
      by_cases ord : i ≤ j
      · rw [Fin.sub_val_of_le ord] at h; change i.val ≤ j.val at ord
        simp only [c, N, Separated] at *; split_ifs <;> omega
      · have lt : j < i := lt_of_not_ge ord
        rw [Fin.coe_sub_iff_lt.mpr lt] at h; change j.val < i.val at lt
        simp only [c, N, Separated] at *; split_ifs <;> omega
    rcases cycleGraph_adj'.mp adj with h | h
    · exact (gap h).elim Or.inr Or.inl
    · exact gap h

end SimpleGraph.CircularImbalance
