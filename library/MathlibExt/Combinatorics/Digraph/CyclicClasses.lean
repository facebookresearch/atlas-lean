/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.FrobeniusNumber
public import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Cyclic classes of strongly connected directed graphs

A walk is a Mathlib `Quiver.Path`: it can repeat vertices and arcs. The arithmetic of return
lengths gives the period and the tail of every length spectrum. Finiteness is needed for a
single threshold for all ordered pairs, not for the individual spectra.
-/
namespace Quiver.CyclicClasses

universe u v
variable {V : Type u} [Quiver.{v} V]

/-- **Walk-length spectrum.** The natural numbers attained by directed walks from `x` to `y`.
The empty walk contributes zero when the endpoints coincide.

Source: Stefan Kiefer and Andrew Ryzhikov, [*The complexity of computing the period and the exponent of a digraph*, §1, p. 2](https://arxiv.org/pdf/2408.05762v1#page=2), for the walk convention. -/
@[expose] public def spectrum (x y : V) : Set ℕ := {n | ∃ p : Path x y, p.length = n}

/-- **Return period at a vertex.** The gcd of all closed directed walk lengths at the vertex.
Zero does not affect the gcd. In particular the period is zero, not one, at a vertex with no
positive-length return.

Source: Kiefer–Ryzhikov, [§1, p. 2](https://arxiv.org/pdf/2408.05762v1#page=2), for the closed-walk gcd in a strongly connected digraph; independence of the base vertex is proved below. -/
public noncomputable def period (x : V) : ℕ := Nat.setGcd (spectrum x x)

private lemma divides {x : V} (p : Path x x) : period x ∣ p.length :=
  Nat.setGcd_dvd_of_mem (s := spectrum x x) ⟨p, rfl⟩

/-- **Positivity of the return period.** A positive return exists precisely when the gcd is
positive. A loopless singleton has return gcd zero; its eventual Boolean table is empty
and has least positive shift one. These are distinct notions in this degenerate case.

Source: Kiefer–Ryzhikov, [§1, p. 2](https://arxiv.org/pdf/2408.05762v1#page=2); this also specifies the degenerate case. -/
public theorem period_pos_iff (x : V) : 0 < period x ↔ ∃ p : Path x x, 0 < p.length := by
  constructor
  · intro pos
    obtain ⟨_, ⟨p, rfl⟩, ne⟩ := Nat.exists_ne_zero_of_setGcd_ne_zero (s := spectrum x x) pos.ne'
    exact ⟨p, Nat.pos_of_ne_zero ne⟩
  · rintro ⟨p, pos⟩; exact Nat.pos_of_dvd_of_pos (divides p) pos

private lemma transports {x y : V} (p : Path x y) (q : Path y x) : period x ∣ period y := by
  apply Nat.dvd_setGcd_iff.mpr
  rintro _ ⟨c, rfl⟩
  have h := divides ((p.comp c).comp q)
  have h' := divides (p.comp q)
  simp only [Path.length_comp] at h h'
  exact (Nat.dvd_add_iff_right h').mpr (by simpa [Nat.add_right_comm] using h)

/-- **Independence of the base vertex.** All vertices of a strongly connected graph have the
same return period. It is enough to have a walk in each direction between the two vertices.

Source: Kiefer–Ryzhikov, [§1, p. 2](https://arxiv.org/pdf/2408.05762v1#page=2), for the graph period; transport follows by adjoining the two connecting walks. -/
public theorem period_eq {x y : V} (p : Path x y) (q : Path y x) : period x = period y :=
  Nat.dvd_antisymm (transports p q) (transports q p)

/-- **Global closed-walk gcd.** The period at a chosen root is the gcd of the lengths of all
closed walks in the strongly connected graph, even when their base vertices differ.

Source: Kiefer–Ryzhikov, [§1, p. 2](https://arxiv.org/pdf/2408.05762v1#page=2). -/
public theorem period_eq_global (h : IsStronglyConnected V) (r : V) :
    period r = Nat.setGcd {n | ∃ x : V, n ∈ spectrum x x} := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_setGcd_iff.mpr
    rintro _ ⟨x, p, rfl⟩; rw [period_eq (h r x).some (h x r).some]; exact divides p
  · exact Nat.setGcd_mono (s := spectrum r r) (t := {n | ∃ x : V, n ∈ spectrum x x})
      fun _ hn => ⟨r, hn⟩

private lemma path_cast {x y : V} (p q : Path x y) (back : Path y x) :
    (p.length : ZMod (period x)) = q.length := by
  have a := (ZMod.natCast_eq_zero_iff ..).mpr (divides (p.comp back))
  have b := (ZMod.natCast_eq_zero_iff ..).mpr (divides (q.comp back))
  simp only [Path.length_comp, Nat.cast_add] at a b
  exact add_right_cancel (a.trans b.symm)

/-- **Cyclic class relative to a root.** Label a vertex by the length modulo the period of a
walk to it from `r`. All such walks give the same label. When the period is positive the
codomain is the finite cyclic group of that order.

Source: Kiefer–Ryzhikov, [§3.1, Proposition 3.2, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5). -/
public noncomputable def phase (h : IsStronglyConnected V) (r x : V) : ZMod (period r) :=
  ((h r x).some.length : ℕ)

private lemma at_path (h : IsStronglyConnected V) {r x : V} (p : Path r x) :
    phase h r x = p.length := path_cast _ p (h x r).some

private lemma root_zero (h : IsStronglyConnected V) (r : V) : phase h r r = 0 := by
  simpa using at_path h (Path.nil : Path r r)

/-- **Walks advance the cyclic class by their length.** Every walk from `x` to `y` has
length in the one residue class given by the difference between their labels.

Source: Kiefer–Ryzhikov, [§3.1, Proposition 3.2, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5), by composing its arc condition. -/
public theorem walk_phase (h : IsStronglyConnected V) (r : V) {x y : V} (p : Path x y) :
    phase h r y = phase h r x + p.length := by
  let q := (h r x).some
  rw [at_path h (q.comp p), at_path h q, Path.length_comp, Nat.cast_add]

/-- **Arcs advance exactly one cyclic class.** The fibers of the phase map form the cyclic
partition: each directed arc goes from one fiber to its successor modulo the period.

Source: Kiefer–Ryzhikov, [§3.1, Proposition 3.2, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5). -/
public theorem arc_phase (h : IsStronglyConnected V) (r : V) {x y : V} (e : x ⟶ y) :
    phase h r y = phase h r x + 1 := by simpa using walk_phase h r e.toPath

private lemma outgoing (h : IsStronglyConnected V) (r : V) (pos : 0 < period r) (x : V) :
    ∃ y : V, Nonempty (x ⟶ y) := by
  rw [period_eq (h r x).some (h x r).some] at pos
  obtain ⟨p, hp⟩ := (period_pos_iff x).mp pos
  obtain ⟨y, e, _, _, _⟩ := p.eq_toPath_comp_of_length_eq_succ (n := p.length - 1) (by omega)
  exact ⟨y, ⟨e⟩⟩

/-- **Every cyclic class is occupied.** If there is a positive return, every element of the
cyclic group occurs as a phase. Thus the partition has precisely the period's number of
nonempty parts, not merely at most that many.

Source: Kiefer–Ryzhikov, [§3.1, Proposition 3.2, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5). -/
public theorem phase_surjective (h : IsStronglyConnected V) (r : V) (pos : 0 < period r) :
    Function.Surjective (phase h r) := by
  have all (k : ℕ) : ∃ x : V, k ∈ spectrum r x := by
    induction k with
    | zero => exact ⟨r, Path.nil, rfl⟩
    | succ k ih =>
      obtain ⟨x, p, len⟩ := ih
      obtain ⟨y, ⟨e⟩⟩ := outgoing h r pos x
      exact ⟨y, p.cons e, by simp [len]⟩
  let _ : NeZero (period r) := ⟨pos.ne'⟩
  intro z; obtain ⟨x, p, len⟩ := all z.val
  exact ⟨x, by rw [at_path h p, len, ZMod.natCast_zmod_val]⟩

private lemma closed_tail (r : V) : ∃ B, ∀ n ≥ B, period r ∣ n → n ∈ spectrum r r := by
  let S : AddSubmonoid ℕ :=
    { carrier := spectrum r r
      zero_mem' := ⟨Path.nil, rfl⟩
      add_mem' := by rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩; exact ⟨p.comp q, Path.length_comp ..⟩ }
  obtain ⟨B, bound⟩ := Nat.exists_mem_closure_of_ge (spectrum r r)
  exact ⟨B, fun n hn dvd => (AddSubmonoid.closure_le.mpr (le_refl (S : Set ℕ))) (bound n hn dvd)⟩

/-- **Eventual walk lengths between two vertices.** Beyond a threshold, a length is attained
if and only if its residue is the difference of the cyclic classes. Necessity holds even
below that threshold. Sufficiency uses that sufficiently large multiples of the closed-walk
gcd are sums of return lengths.

Source: Kiefer–Ryzhikov, [§1–2.1, pp. 2–3](https://arxiv.org/pdf/2408.05762v1#page=2), for the period of exact-length reachability, and [Proposition 3.2, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5), for the partition. The exact residue criterion is derived here. -/
public theorem eventual_spectrum (h : IsStronglyConnected V) (r x y : V) :
    ∃ B, ∀ n ≥ B, n ∈ spectrum x y ↔ phase h r y = phase h r x + n := by
  let p := (h x y).some
  obtain ⟨B, bound⟩ := closed_tail x
  refine ⟨B + p.length, fun n hn => ⟨?_, ?_⟩⟩
  · rintro ⟨q, rfl⟩; exact walk_phase h r q
  · intro eq
    have same := add_left_cancel ((walk_phase h r p).symm.trans eq)
    have dvd := (Nat.modEq_iff_dvd' (by omega : p.length ≤ n)).mp
      ((ZMod.natCast_eq_natCast_iff ..).mp same)
    rw [period_eq (h r x).some (h x r).some] at dvd
    obtain ⟨q, len⟩ := bound (n - p.length) (by omega) dvd
    exact ⟨q.comp p, by rw [Path.length_comp, len]; omega⟩

/-- **One threshold for all ordered pairs.** In a finite strongly connected graph, from one
common length onward the entire exact-length reachability relation is determined by the
cyclic classes. The theorem does not assert a numerical bound on the first such length.

Source: Kiefer–Ryzhikov, [§2.1, p. 3](https://arxiv.org/pdf/2408.05762v1#page=3), for eventual repetition of Boolean adjacency powers; [Proposition 3.2, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5), for the partition. -/
public theorem uniform_spectrum [Finite V] (h : IsStronglyConnected V) (r : V) :
    ∃ B, ∀ n ≥ B, ∀ x y, n ∈ spectrum x y ↔ phase h r y = phase h r x + n := by
  classical
  let _ := Fintype.ofFinite V
  choose b hb using eventual_spectrum h r
  let B := Finset.univ.sup fun z : V × V => b z.1 z.2
  refine ⟨B, fun n ge x y => hb x y n ((Finset.le_sup (f := fun z : V × V => b z.1 z.2)
    (Finset.mem_univ (x, y))).trans ge)⟩


private lemma transport_label {k : ℕ} {f : V → ZMod k}
    (advance : ∀ {x y : V}, (x ⟶ y) → f y = f x + 1) {x y : V} (p : Path x y) :
    f y = f x + p.length := by
  induction p with
  | nil => simp
  | cons p e ih => rw [advance e, ih]; simp [add_assoc]

/-- **Classification of cyclic labelings.** A labeling modulo `k` that advances by one on
every arc exists exactly when `k` divides the return period. The criterion characterizes all
possible positive class moduli, not only the largest one. With modulus zero the target
is the integers; that case describes an integer labeling rather than a finite cyclic partition.

Source: Kiefer–Ryzhikov, [§3.1, proof of Lemma 3.3, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5). -/
public theorem labeling_iff (h : IsStronglyConnected V) (r : V) (k : ℕ) :
    (∃ f : V → ZMod k, ∀ {x y : V}, (x ⟶ y) → f y = f x + 1) ↔ k ∣ period r := by
  constructor
  · rintro ⟨f, step⟩; apply Nat.dvd_setGcd_iff.mpr; rintro _ ⟨p, rfl⟩
    apply (ZMod.natCast_eq_zero_iff ..).mp
    exact add_left_cancel ((transport_label step p).symm.trans (add_zero (f r)).symm)
  · intro dvd
    let f (x : V) : ZMod k := ((h r x).some.length : ℕ)
    refine ⟨f, fun {x y} e => ?_⟩
    have eq := path_cast (h r y).some ((h r x).some.cons e) (h y r).some
    have co := (ZMod.natCast_eq_natCast_iff ..).mpr
      (((ZMod.natCast_eq_natCast_iff ..).mp eq).of_dvd dvd)
    simpa [f] using co

/-- **Uniqueness up to rotation.** Every labeling by the period that advances by one on
each arc is the canonical cyclic partition translated by its value at the root. In
particular it determines precisely the same equivalence relation on vertices.

Source: Kiefer–Ryzhikov, [§3.1, Proposition 3.2, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5); uniqueness follows by transporting the root label along a walk. -/
public theorem phase_rigidity (h : IsStronglyConnected V) (r : V) {f : V → ZMod (period r)}
    (step : ∀ {x y : V}, (x ⟶ y) → f y = f x + 1) (x : V) :
    f x = f r + phase h r x := transport_label step (h r x).some

/-- **All eventual periods of exact-length reachability.** Shifting the length by `k`
preserves the entire reachability relation from some uniform threshold onward if and only if
`k` is a multiple of the return period. Thus the gcd is the *least* positive eventual period,
not just a period. A positive closed walk is essential for the converse.

Source: Kiefer–Ryzhikov, [§1 and §2.1, pp. 1–3](https://arxiv.org/pdf/2408.05762v1#page=3), for the period of Boolean adjacency powers. -/
public theorem eventual_shift_iff [Finite V] (h : IsStronglyConnected V) (r : V)
    (pos : 0 < period r) (k : ℕ) :
    (∃ B, ∀ n ≥ B, ∀ x y : V, n ∈ spectrum x y ↔ n + k ∈ spectrum x y) ↔ period r ∣ k := by
  obtain ⟨T, tail⟩ := uniform_spectrum h r
  constructor
  · rintro ⟨B, shift⟩
    let n := (T + B) * period r
    have ge : T + B ≤ n := Nat.le_mul_of_pos_right _ pos
    have zero : (n : ZMod (period r)) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr (dvd_mul_left ..)
    have cycle := (tail n (by omega) r r).mpr (by simp [zero])
    obtain ⟨q, len⟩ := (shift n (by omega) r r).mp cycle
    have dvd := divides q; rw [len] at dvd
    exact (Nat.dvd_add_iff_right (show period r ∣ n from dvd_mul_left ..)).mpr dvd
  · intro dvd; refine ⟨T, fun n ge x y => ?_⟩
    rw [tail n ge, tail (n + k) (by omega), Nat.cast_add, (ZMod.natCast_eq_zero_iff ..).mpr dvd,
      add_zero]

/-- **Primitive digraph criterion.** In a finite strongly connected graph, period one is
equivalent to the existence of walks of every sufficiently large length between *every*
ordered pair, with one common threshold. Mere existence of arbitrarily long walks would
not suffice.

Source: Kiefer–Ryzhikov, [§1, pp. 1–2](https://arxiv.org/pdf/2408.05762v1#page=2), for period one and primitivity; the all-length tail follows from the class criterion. -/
public theorem primitive_iff [Finite V] (h : IsStronglyConnected V) (r : V) :
    period r = 1 ↔ ∃ B, ∀ n ≥ B, ∀ x y : V, n ∈ spectrum x y := by
  constructor
  · intro one; obtain ⟨B, spec⟩ := uniform_spectrum h r
    have ss : Subsingleton (ZMod (period r)) := one ▸ inferInstanceAs (Subsingleton (ZMod 1))
    exact ⟨B, fun n ge x y => (spec n ge x y).mpr (ss.elim ..)⟩
  · rintro ⟨B, all⟩; obtain ⟨p, len⟩ := all B le_rfl r r
    obtain ⟨q, len'⟩ := all (B + 1) (by omega) r r
    have a := divides p; have b := divides q; rw [len] at a; rw [len'] at b
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right a).mpr b)

end Quiver.CyclicClasses

namespace Digraph.CyclicClasses

open Quiver Quiver.CyclicClasses Finset
variable {V : Type*} (G : Digraph V)

/-- **Arrow quiver of a directed graph.** Use Mathlib's directed path and strong-connectivity
types on a specific `Digraph`, without installing a global quiver instance on its vertices.
The lift only packages the adjacency proof as a type of arrows.

Source: Kiefer–Ryzhikov, [§1, p. 2](https://arxiv.org/pdf/2408.05762v1#page=2), for the directed walk convention. -/
public abbrev arrows : Quiver.{0} V := ⟨fun x y => PLift (G.Adj x y)⟩

/-- **Exact-length reachability test.** Compute whether an `n`-arc walk connects two vertices
by splitting off the last arc. At length zero this is equality, not adjacency.

Source: Kiefer–Ryzhikov, [§1 and §2.1, pp. 1–3](https://arxiv.org/pdf/2408.05762v1#page=3), for exact-length reachability and Boolean adjacency powers. -/
@[expose] public def reaches [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ℕ → V → V → Bool
  | 0, x, y => decide (x = y)
  | k + 1, x, y => decide (∃ z, reaches k x z = true ∧ G.Adj z y)

section FiniteGraph
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
local notation "Spec" => @spectrum V (arrows G)
local notation "Strong" => @IsStronglyConnected V (arrows G)
local notation "Walk" => @Path V (arrows G)
local notation "Per" => @period V (arrows G)

/-- **Correctness of exact-length reachability.** The Boolean test accepts precisely the
lengths of actual Mathlib directed paths in the graph's arrow quiver.

Source: Kiefer–Ryzhikov, [§1, pp. 1–2](https://arxiv.org/pdf/2408.05762v1#page=2); the recurrence is verified by decomposing the final step. -/
public theorem reaches_iff (n : ℕ) (x y : V) : reaches G n x y = true ↔ n ∈ Spec x y := by
  let _ : Quiver.{0} V := arrows G
  induction n generalizing y with
  | zero =>
    simp only [reaches, decide_eq_true_eq]; constructor
    · rintro rfl; exact ⟨.nil, rfl⟩
    · rintro ⟨p, len⟩; exact p.eq_of_length_zero len
  | succ n ih =>
    simp only [reaches, decide_eq_true_eq]; constructor
    · rintro ⟨z, reach, adj⟩; obtain ⟨p, len⟩ := (ih z).mp reach
      exact ⟨p.cons ⟨adj⟩, by simp [len]⟩
    · rintro ⟨p, len⟩; cases p with
      | nil => simp at len
      | @cons z y p e => exact ⟨z, (ih z).mpr ⟨p, Nat.succ.inj len⟩, e.down⟩

private def ball (r : V) (n : ℕ) : Finset V :=
  univ.filter fun y => (List.range (n + 1)).any (fun k => reaches G k r y)

private lemma in_ball (r x : V) (n : ℕ) :
    x ∈ ball G r n ↔ ∃ p : Walk r x, @Path.length V (arrows G) r x p ≤ n := by
  let _ : Quiver.{0} V := arrows G
  simp only [ball, mem_filter, mem_univ, true_and, List.any_eq_true, List.mem_range,
    reaches_iff, spectrum,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨k, lt, p, rfl⟩; exact ⟨p, by omega⟩
  · rintro ⟨p, le⟩; exact ⟨_, by omega, p, rfl⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma bounded (h : Strong) (r x : V) :
    ∃ p : Walk r x, @Path.length V (arrows G) r x p < Fintype.card V := by
  let _ : Quiver.{0} V := arrows G
  classical
  have growth (n : ℕ) : ball G r n = univ ∨ n < (ball G r n).card := by
    induction n with
    | zero => exact Or.inr (card_pos.mpr ⟨r, (in_ball ..).mpr ⟨.nil, le_rfl⟩⟩)
    | succ n ih =>
      have sub : ball G r n ⊆ ball G r (n + 1) := fun z hz => by
        obtain ⟨p, len⟩ := (in_ball ..).mp hz; exact (in_ball ..).mpr ⟨p, by omega⟩
      by_cases eq : ball G r n = ball G r (n + 1)
      · left; apply eq_univ_of_forall; intro z
        obtain ⟨q⟩ := h r z; induction q with
        | nil => exact (in_ball ..).mpr ⟨.nil, by simp⟩
        | cons p e ih =>
          rw [← eq] at ih; obtain ⟨a, len⟩ := (in_ball ..).mp ih
          exact (in_ball ..).mpr ⟨a.cons e, by simp; omega⟩
      · right; have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, eq⟩)
        rcases ih with full | lt'
        · exact (eq (full.trans (eq_univ_of_forall fun v => sub (full ▸ mem_univ v)).symm)).elim
        · omega
  let N := Fintype.card V
  have pos : 0 < N := Fintype.card_pos_iff.mpr ⟨r⟩
  have full : ball G r (N - 1) = univ := by
    rcases growth (N - 1) with full | lt
    · exact full
    · apply eq_univ_of_card; have le := (ball G r (N - 1)).card_le_univ; change _ ≤ N at le; omega
  obtain ⟨p, len⟩ := (in_ball G r x _).mp (full ▸ mem_univ x); exact ⟨p, by omega⟩

/-- **Rooted walk depth for computing the period.** Return the shortest length below the
vertex count witnessing reachability from `r` to `x`, with default zero when none exists.
In a strongly connected graph the default is never needed, even at the root.

Source: Kiefer–Ryzhikov, [§1, p. 2](https://arxiv.org/pdf/2408.05762v1#page=2), for walks; this finite depth construction is derived here. -/
@[expose] public def depth (r x : V) : ℕ :=
  let s := (range (Fintype.card V)).filter fun n => reaches G n r x
  if h : s.Nonempty then s.min' h else 0

private lemma depth_witness (h : Strong) (r x : V) :
    depth G r x ∈ Spec r x := by
  let _ : Quiver.{0} V := arrows G
  obtain ⟨p, len⟩ := bounded G h r x
  let s := (range (Fintype.card V)).filter fun n => reaches G n r x
  have ok : s.Nonempty := ⟨p.length, mem_filter.mpr ⟨mem_range.mpr len,
    (reaches_iff ..).mpr ⟨p, rfl⟩⟩⟩
  have eq : depth G r x = s.min' ok := dite_eq_left ok
  rw [eq]; exact (reaches_iff ..).mp ((mem_filter (p := fun n => reaches G n r x = true)).mp
    (s.min'_mem ok)).2

/-- **Finite arc-discrepancy gcd.** Given depths, take the gcd of the absolute differences
between `depth u + 1` and `depth v` over all arcs `u → v`. In a strongly connected digraph,
if each depth is the length of a walk from the same root, this gives its return period.
Reachability from the root alone does not suffice.

Source: Kiefer–Ryzhikov, [§3.1, proof of Lemma 3.3, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5), for the cyclic-label divisibility criterion; the discrepancy formula is derived here. -/
@[expose] public def arcGcd (d : V → ℕ) : ℕ :=
  (univ.filter fun z : V × V => G.Adj z.1 z.2).gcd
    fun z => ((d z.2 : ℤ) - ((d z.1 + 1 : ℕ) : ℤ)).natAbs

omit [DecidableEq V] in
private lemma discrepancy (d : V → ℕ) (k : ℕ) : k ∣ arcGcd G d ↔
    ∀ u v : V, G.Adj u v → ((d v : ℕ) : ZMod k) = d u + 1 := by
  simp only [arcGcd, Finset.dvd_gcd_iff, mem_filter, mem_univ, true_and, Prod.forall,
    ← Int.natCast_dvd, ← Nat.modEq_iff_dvd, ← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_add_one]
  constructor <;> intro p u v adj <;> exact (p u v adj).symm

omit [DecidableEq V] in
/-- **Correctness of the arc-discrepancy gcd.** The gcd over finitely many arcs agrees
with the return-walk gcd in a strongly connected digraph for *any* attainable rooted depths.
A shortest path tree is not required.

Source: Kiefer–Ryzhikov, [§3.1, proof of Lemma 3.3, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5), for the positive-divisor labeling criterion; the finite gcd identity follows here by
telescoping along walks. -/
public theorem arcGcd_eq (h : Strong) (r : V) (d : V → ℕ)
    (realized : ∀ x, d x ∈ Spec r x) : arcGcd G d = Per r := by
  let _ : Quiver.{0} V := arrows G
  apply Nat.dvd_antisymm
  · apply (labeling_iff h r _).mp; refine ⟨fun x => (d x : ZMod _), fun {u v} e => ?_⟩
    exact (discrepancy G d _).mp dvd_rfl u v e.down
  · apply (discrepancy G d _).mpr
    intro u v adj; obtain ⟨p, len⟩ := realized u; obtain ⟨q, len'⟩ := realized v
    simpa [len, len'] using path_cast q (p.cons (⟨adj⟩ : u ⟶ v)) (h v r).some

/-- **Executable period of a strongly connected digraph.** Compute rooted depths and take
their arc-discrepancy gcd. This is an exact evaluator, not a claim to implement a logarithmic
space algorithm or to attain an optimal running time.

Source: Kiefer–Ryzhikov, [§1 and §3.1, pp. 2, 5](https://arxiv.org/pdf/2408.05762v1#page=5), for the graph period and its cyclic labelings; this evaluator is derived here. -/
@[expose] public def computePeriod (r : V) : ℕ := arcGcd G (depth G r)

/-- **The finite period evaluator equals the return period.** At every root of a strongly
connected graph the executable computation returns precisely the common closed-walk gcd.

Source: Kiefer–Ryzhikov, [§3.1, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5), for the period computation problem; correctness of this evaluator is proved here. -/
public theorem computePeriod_spec (h : Strong) (r : V) :
    computePeriod G r = Per r := arcGcd_eq G h r _ (depth_witness G h r)


/-- **Testing strong connectivity by bounded walks.** For each ordered pair, test for an
attainable length strictly below the vertex count. This finite test also handles a single
vertex with no loop: strong connectivity holds there, but the return period is zero.

Source: Kiefer–Ryzhikov, [§1, p. 2](https://arxiv.org/pdf/2408.05762v1#page=2), for strong connectivity; the length bound follows by growth of reachable vertex sets. -/
@[expose] public def strongCheck : Bool := decide (∀ r x : V,
  (List.range (Fintype.card V)).any (fun k => reaches G k r x) = true)

/-- **Correctness of bounded strong-connectivity testing.** The finite check is equivalent
to Mathlib's `Quiver.IsStronglyConnected` for the arrow quiver of this graph.

Source: Kiefer–Ryzhikov, [§1, p. 2](https://arxiv.org/pdf/2408.05762v1#page=2), for the reachability definition. -/
public theorem strongCheck_spec : strongCheck G = true ↔ Strong := by
  let _ : Quiver.{0} V := arrows G
  simp only [strongCheck, decide_eq_true_eq, List.any_eq_true, List.mem_range, reaches_iff]
  constructor
  · intro ok r x; obtain ⟨_, _, p, _⟩ := ok r x; exact ⟨p⟩
  · intro h r x; obtain ⟨p, len⟩ := bounded G h r x; exact ⟨_, len, p, rfl⟩

/-- **Executable cyclic-class table.** From a root, reduce every shortest directed walk
depth modulo the computed period. In a strongly connected graph these residues are precisely
the cyclic class labels, including when different vertices have the same label.

Source: Kiefer–Ryzhikov, [§3.1, Proposition 3.2, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5); the finite table is derived here. -/
@[expose] public def classIndex (r x : V) : ℕ := depth G r x % computePeriod G r

/-- **Correctness of the cyclic-class table.** The residue at a vertex equals the
canonical root-normalized label, so the finite table can be used without choosing paths.

Source: Kiefer–Ryzhikov, [§3.1, Proposition 3.2, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5). -/
public theorem classIndex_spec (h : Strong) (r x : V) :
    classIndex G r x = (@phase V (arrows G) h r x).val := by
  let _ : Quiver.{0} V := arrows G
  obtain ⟨p, len⟩ := depth_witness G h r x
  rw [at_path h p, len, ZMod.val_natCast, classIndex, computePeriod_spec G h r]

/-- **Eventual reachability from a finite table.** One threshold works simultaneously for
all ordered pairs. Beyond it, an exact-length walk exists if and only if the source class
plus the length, reduced modulo the computed period, equals the target class. Computing the
threshold itself is not required by the criterion.

Source: Kiefer–Ryzhikov, [§2.1, p. 3 and Proposition 3.2, p. 5](https://arxiv.org/pdf/2408.05762v1#page=5); this computable residue test follows from the uniform spectrum theorem. -/
public theorem eventual_table (h : Strong) (r : V) : ∃ B, ∀ n ≥ B, ∀ x y,
    reaches G n x y = true ↔
      classIndex G r y = (classIndex G r x + n) % computePeriod G r := by
  let _ : Quiver.{0} V := arrows G
  obtain ⟨B, bound⟩ := uniform_spectrum h r
  refine ⟨B, fun n ge x y => ?_⟩
  obtain ⟨p, len⟩ := depth_witness G h r x
  obtain ⟨q, len'⟩ := depth_witness G h r y
  rw [reaches_iff, bound n ge x y, at_path h p, at_path h q, len, len', ← Nat.cast_add,
    ZMod.natCast_eq_natCast_iff', classIndex, classIndex, computePeriod_spec G h r,
    Nat.mod_add_mod]

end FiniteGraph
end Digraph.CyclicClasses
