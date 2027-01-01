/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import MathlibExt.Dynamics.FiniteTransformationPowers

/-!
# Minimum-cost redirection of a finite successor map to a prescribed root

Each vertex has one outgoing pointer. Changing its target costs a nonnegative amount
that depends on the source vertex only. A repair must fix the given root and make it
reachable from every vertex. Distinct cycles are indexed by their vertex sets, including
singletons. The cycle containing the root, if any, is not charged twice.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.PointerRepair

open Finset Function

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Successor orbit of a vertex in a finite map.** Enumerate the first `|V|` iterates,
including the starting vertex at time zero. This finite set already contains every
later iterate.

Source: Doré, Formenti, Porreca and Riva, [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3),
for finite functional graphs, cycles and transients. -/
def orbit (f : V → V) (x : V) : Finset V := (range (Fintype.card V)).image fun i => f^[i] x

omit [DecidableEq V] in
private lemma shorten (f : V → V) (x : V) (n : ℕ) :
    ∃ k < Fintype.card V, f^[k] x = f^[n] x := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases short : n < Fintype.card V
    · exact ⟨n,short,rfl⟩
    · let seq (i : Fin (n + 1)) := f^[i.val] x
      obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (f := seq)
        (by simp only [Fintype.card_fin]; omega)
      have reduce {i j : Fin (n + 1)} (lt : i < j) (eq : seq i = seq j) :
          ∃ k < Fintype.card V, f^[k] x = f^[n] x := by
        have h := congrArg (f^[n - j.val]) eq
        change f^[n - j.val] (f^[i.val] x) = f^[n - j.val] (f^[j.val] x) at h
        rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at h
        have order : i.val < j.val := lt
        rw [show n - j.val + j.val = n by omega] at h
        obtain ⟨k,hk,h'⟩ := ih (n - j.val + i.val) (by omega)
        exact ⟨k,hk,h'.trans h⟩
      rcases lt_or_gt_of_ne ne with lt | gt
      · exact reduce lt eq
      · exact reduce gt eq.symm

/-- **The bounded orbit enumerator captures exactly reachability by iteration.** It
works for periodic starting points and for starting points on an incoming tree.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for the cycle and
transient decomposition. The finite bound is verified here. -/
theorem mem_orbit_iff {f : V → V} {x y : V} : y ∈ orbit f x ↔ ∃ n : ℕ, f^[n] x = y := by
  constructor
  · intro h; obtain ⟨i,_,eq⟩ := mem_image.mp h; exact ⟨i,eq⟩
  · rintro ⟨n,rfl⟩; obtain ⟨i,hi,eq⟩ := shorten f x n
    exact mem_image.mpr ⟨i,mem_range.mpr hi,eq⟩

private lemma self_mem (f : V → V) (x : V) : x ∈ orbit f x := mem_orbit_iff.mpr ⟨0,rfl⟩
private lemma next_mem (f : V → V) (x : V) : f x ∈ orbit f x := mem_orbit_iff.mpr ⟨1,rfl⟩
private lemma nested {f : V → V} {x y : V} (hy : y ∈ orbit f x) : orbit f y ⊆ orbit f x := by
  obtain ⟨i,rfl⟩ := mem_orbit_iff.mp hy
  intro z hz; obtain ⟨j,rfl⟩ := mem_orbit_iff.mp hz
  exact mem_orbit_iff.mpr ⟨j + i, Function.iterate_add_apply ..⟩

/-- **Distinct directed cycles as vertex sets.** Enumerate forward orbits and keep
those which are the full orbit of each of their members. A loop contributes one
singleton; starting a traversal at a different vertex on the same cycle contributes
no extra term.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for cycles of a
successor map as sets of its periodic vertices along a single orbit. -/
def cycles (f : V → V) : Finset (Finset V) :=
  (univ.image (orbit f)).filter fun C => ∀ v ∈ C, orbit f v = C

private lemma cycle_info {f : V → V} {C : Finset V} (h : C ∈ cycles f) :
    C.Nonempty ∧ ∀ v ∈ C, orbit f v = C := by
  obtain ⟨src,all⟩ := mem_filter.mp h
  obtain ⟨x,_,rfl⟩ := mem_image.mp src; exact ⟨⟨x,self_mem f x⟩,all⟩

private lemma forward_closed {f : V → V} {C : Finset V} (h : C ∈ cycles f) {v : V} (hv : v ∈ C) :
    f v ∈ C := (cycle_info h).2 v hv ▸ next_mem f v

/-- **The enumerated cycles are exactly Mathlib periodic orbits, as vertex sets.**
A set appears once if and only if it consists of the vertices of `periodicOrbit f x`
for a periodic starting point `x`. Nonperiodic tails are excluded even though their
forward orbits contain a cycle.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for cycles as
sets of the successive iterates of a periodic point. -/
theorem mem_cycles_iff_periodicOrbit {f : V → V} {C : Finset V} : C ∈ cycles f ↔
    ∃ x ∈ periodicPts f, ∀ y, y ∈ C ↔ y ∈ periodicOrbit f x := by
  constructor
  · intro hc
    obtain ⟨⟨x,hx⟩,all⟩ := cycle_info hc
    have eq := all x hx
    have back : x ∈ orbit f (f x) := (all _ (forward_closed hc hx)).symm ▸ hx
    obtain ⟨m,hm⟩ := mem_orbit_iff.mp back
    have periodic : x ∈ periodicPts f := mk_mem_periodicPts (Nat.succ_pos m) (show
      f^[m + 1] x = x by rw [iterate_succ_apply]; exact hm)
    exact ⟨x,periodic,fun y => by rw [← eq, mem_orbit_iff, mem_periodicOrbit_iff periodic]⟩
  · rintro ⟨x,hx,all⟩
    have eq : C = orbit f x := by
      ext y; rw [all,mem_periodicOrbit_iff hx,mem_orbit_iff]
    subst C; refine mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x),?_⟩
    intro y hy; obtain ⟨m,rfl⟩ := mem_orbit_iff.mp hy
    have py := mk_mem_periodicPts (minimalPeriod_pos_of_mem_periodicPts hx)
      ((isPeriodicPt_minimalPeriod f x).apply_iterate m)
    ext z; rw [mem_orbit_iff,← mem_periodicOrbit_iff py,periodicOrbit_apply_iterate_eq hx,
      mem_periodicOrbit_iff hx,mem_orbit_iff]

private lemma reach_cycle (f : V → V) (x : V) : ∃ C ∈ cycles f, C ⊆ orbit f x := by
  let y := f^[Fintype.card V] x
  have py : y ∈ periodicPts f := iterate_card_mem_periodicPts f x
  have cy : orbit f y ∈ cycles f := mem_cycles_iff_periodicOrbit.mpr
    ⟨y,py,fun _ => mem_orbit_iff.trans (mem_periodicOrbit_iff py).symm⟩
  exact ⟨orbit f y,cy,nested (mem_orbit_iff.mpr ⟨Fintype.card V,rfl⟩)⟩

/-- **A legal rooted repair.** The root points to itself and each vertex reaches it
after finitely many applications of the new successor map. No original edges besides
unchanged pointers are required to remain.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for the underlying
iteration model. The prescribed-root repair problem is formulated and solved here. -/
def Rooted (r : V) (g : V → V) : Prop := g r = r ∧ ∀ x, ∃ n : ℕ, g^[n] x = r

/-- **Finite validation of a proposed repair.** After checking the root's own pointer,
it suffices to inspect the first `|V|` iterates from each vertex. This tests all
vertices, not just those originally on a cycle.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for iteration in
a finite functional graph. The bounded repair test is proved here. -/
theorem rooted_iff_orbit (r : V) (g : V → V) :
    Rooted r g ↔ g r = r ∧ ∀ x, r ∈ orbit g x := by simp only [Rooted, mem_orbit_iff]

/-- **A redirectable set must hit each cycle away from the root.** A rooted repair
must edit the root itself if its old pointer was not a self-loop. In every original
cycle omitting the root, some member must change its outgoing pointer.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for the cycle
structure. The necessary edit conditions are proved here. -/
theorem Rooted.must_edit {f g : V → V} {r : V} (ok : Rooted r g) :
    (f r ≠ r → g r ≠ f r) ∧ ∀ C ∈ cycles f, r ∉ C → ∃ v ∈ C, g v ≠ f v := by
  refine ⟨fun ne => by rw [ok.1]; exact ne.symm, ?_⟩
  intro C hc away; by_contra! same
  obtain ⟨x,hx⟩ := (cycle_info hc).1
  have stays (n : ℕ) : g^[n] x ∈ C := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [Function.iterate_succ_apply', same _ ih]; exact forward_closed hc ih
  obtain ⟨n,hn⟩ := ok.2 x
  exact away (hn ▸ stays n)

/-- **Direct pointer redirection to a prescribed root.** Send the root and all selected
vertices to `r` and leave the remaining pointers unchanged.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for successor maps.
This direct repair construction is proved here. -/
def redirect (f : V → V) (r : V) (S : Finset V) (x : V) : V :=
  if x = r ∨ x ∈ S then r else f x

/-- **Hitting the off-root cycles suffices for direct repair.** Choosing any one
member of every original cycle avoiding `r` is enough, even if the root originally
lay strictly outside all cycles.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for finite orbits.
The direct redirection theorem is proved here. -/
theorem rooted_redirect {f : V → V} {r : V} {S : Finset V}
    (hit : ∀ C ∈ cycles f, r ∉ C → ∃ v ∈ C, v ∈ S) : Rooted r (redirect f r S) := by
  let g := redirect f r S
  have follow (n : ℕ) (x : V) (endAt : f^[n] x = r ∨ f^[n] x ∈ S) : ∃ m : ℕ, g^[m] x = r := by
    induction n generalizing x with
    | zero => exact ⟨1, ite_eq_left endAt⟩
    | succ n ih =>
      by_cases stop : x = r ∨ x ∈ S
      · exact ⟨1,ite_eq_left stop⟩
      · have cont : g x = f x := ite_eq_right stop
        obtain ⟨m,hm⟩ := ih (f x) (by simpa only [Function.iterate_succ_apply] using endAt)
        exact ⟨m + 1, by rw [Function.iterate_succ_apply,cont]; exact hm⟩
  refine ⟨by simp [redirect],?_⟩
  intro x; obtain ⟨C,hc,accessible⟩ := reach_cycle f x
  by_cases hr : r ∈ C
  · obtain ⟨n,hn⟩ := mem_orbit_iff.mp (accessible hr)
    exact follow n x (Or.inl hn)
  · obtain ⟨y,hy,chosen⟩ := hit C hc hr
    obtain ⟨n,hn⟩ := mem_orbit_iff.mp (accessible hy)
    exact follow n x (Or.inr (hn ▸ chosen))

/-- **Exact feasibility for an allowed set of editable sources.** There is a rooted
repair that leaves all pointers outside `S` untouched if and only if `S` includes the
root when its pointer must change and hits every off-root cycle. Membership in `S`
permits, but does not force, an edit.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for the functional
graph model. The edit-set characterization is proved here. -/
theorem exists_repair_iff {f : V → V} {r : V} (S : Finset V) :
    (∃ g, Rooted r g ∧ ∀ x ∉ S, g x = f x) ↔
      (f r ≠ r → r ∈ S) ∧ ∀ C ∈ cycles f, r ∉ C → ∃ x ∈ C, x ∈ S := by
  constructor
  · rintro ⟨g,ok,agree⟩
    have edits := ok.must_edit (f := f)
    refine ⟨fun h => by by_contra no; exact (edits.1 h) (agree r no),?_⟩
    intro C hc away; obtain ⟨x,hx,ne⟩ := edits.2 C hc away
    exact ⟨x,hx,by by_contra no; exact ne (agree _ no)⟩
  · rintro ⟨root,hit⟩; refine ⟨redirect f r S,rooted_redirect hit,?_⟩
    intro x outside; by_cases eq : x = r
    · subst x; simp [redirect,not_not.mp (fun h => outside (root h))]
    · simp [redirect,eq,outside]

/-- **Cycles that do not contain the prescribed root.** A nontrivial cycle through `r`
is broken by changing the root’s pointer to a self-loop.
An existing self-loop at the root stays unchanged. If `r` is transient, even the cycle
it eventually reaches is included here.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for transient and
cyclic vertices. The repair accounting is proved here. -/
def awayCycles (f : V → V) (r : V) := (cycles f).filter fun C => r ∉ C

/-- **Sources of an actual pointer change.** A pointer already equal to its requested
target is not charged, even if it occurs in a redirection instruction.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for modeling a
functional digraph by its successor map. The edit objective is defined here. -/
def edits (f g : V → V) := univ.filter fun x => g x ≠ f x

private lemma mem_edits {f g : V → V} {x : V} : x ∈ edits f g ↔ g x ≠ f x := by simp [edits]

private def rootEdit (f : V → V) (r : V) : Finset V := if f r = r then ∅ else {r}

private lemma pick_inj {f : V → V} {r : V} {p : Finset V → V}
    (good : ∀ C ∈ awayCycles f r, p C ∈ C) : Set.InjOn p (awayCycles f r : Set (Finset V)) := by
  intro C hc D hd eq
  have a := (cycle_info (mem_filter.mp hc).1).2 _ (good _ hc)
  have b := (cycle_info (mem_filter.mp hd).1).2 _ (good _ hd)
  exact a.symm.trans (eq ▸ b)

private lemma root_not_image {f : V → V} {r : V} {p : Finset V → V}
    (good : ∀ C ∈ awayCycles f r, p C ∈ C) : r ∉ (awayCycles f r).image p := by
  rintro h; obtain ⟨C,hc,eq⟩ := mem_image.mp h
  exact (mem_filter.mp hc).2 (eq ▸ good C hc)

private lemma edit_away {f : V → V} {r : V} {g : V → V} (ok : Rooted r g)
    {C : Finset V} (hc : C ∈ awayCycles f r) : ∃ x ∈ C, x ∈ edits f g := by
  obtain ⟨v,hv,ne⟩ := (ok.must_edit (f := f)).2 _ (mem_filter.mp hc).1 (mem_filter.mp hc).2
  exact ⟨v,hv,mem_edits.mpr ne⟩

/-- **Independent cycle choices are simultaneously realizable.** Redirect exactly one
chosen member of each off-root cycle to `r` and set `r` to itself. The actual changes
are precisely those chosen sources together with `r` if it was not fixed. This does
not assume the choices are cheapest.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for cycle structure.
Exact realization of the chosen edit sources is proved here. -/
theorem prescribed_repair {f : V → V} {r : V} (p : Finset V → V)
    (good : ∀ C ∈ awayCycles f r, p C ∈ C) :
    let S := (awayCycles f r).image p
    Rooted r (redirect f r S) ∧ edits f (redirect f r S) = (if f r = r then ∅ else {r}) ∪ S := by
  let S := (awayCycles f r).image p
  change Rooted r (redirect f r S) ∧ edits f (redirect f r S) = rootEdit f r ∪ S
  constructor
  · apply rooted_redirect; intro C hc away
    have mem : C ∈ awayCycles f r := mem_filter.mpr ⟨hc,away⟩
    exact ⟨p C,good _ mem,mem_image_of_mem _ mem⟩
  · have rootOut := root_not_image good
    ext x; rw [mem_edits, mem_union]
    by_cases xr : x = r
    · subst x; by_cases fixed : f r = r <;> simp [redirect,rootEdit,S,rootOut,fixed,Ne.symm]
    · by_cases inside : x ∈ S
      · obtain ⟨C,hc,eq⟩ := mem_image.mp inside
        have nx : f x ≠ r := fun bad => (mem_filter.mp hc).2
          (bad ▸ forward_closed (mem_filter.mp hc).1 (eq ▸ good C hc))
        simp [redirect,inside,nx.symm]
      · by_cases fixed : f r = r <;> simp [redirect,rootEdit,fixed,xr,inside]

variable {W : Type*} [AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]

/-- **Total cost of modifying a successor map.** Sum the source costs once over
vertices where the new pointer differs. The cost is independent of the replacement
target and does not count steps spent following pointers.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for successor maps.
The source-priced repair model and optimum are formalized here. -/
def repairCost (c : V → W) (f g : V → V) : W := ∑ x ∈ edits f g, c x

/-- **Cheapest edit on a cycle.** Take the minimum vertex cost; the zero convention
for an empty input never applies to a cycle in `cycles`.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for cycles as
nonempty vertex sets. The minimum represents a repair cost, not a cycle length. -/
def cyclePrice (c : V → W) (C : Finset V) : W := if h : C.Nonempty then C.inf' h c else 0

/-- **Cost of repairing the root and one source on each off-root cycle.** Pay the root
charge exactly when its pointer changes, then add the minimum source price on each original
cycle not containing the root. This is the minimum over all rooted maps when source prices
are nonnegative. With signed prices, an extra edit may lower the cost.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for original cycles.
The weighted optimum formula is proved here. -/
def repairValue (c : V → W) (f : V → V) (r : V) : W :=
  (if f r = r then 0 else c r) + ∑ C ∈ awayCycles f r, cyclePrice c C

omit [LinearOrder W] [IsOrderedAddMonoid W] in
private lemma sum_sources {f : V → V} {r : V} {p : Finset V → V}
    (good : ∀ C ∈ awayCycles f r, p C ∈ C) (c : V → W) :
    ∑ x ∈ rootEdit f r ∪ (awayCycles f r).image p, c x =
      (if f r = r then 0 else c r) + ∑ C ∈ awayCycles f r, c (p C) := by
  have d : Disjoint (rootEdit f r) ((awayCycles f r).image p) := by
    by_cases h : f r = r <;> simp [rootEdit,h,root_not_image good]
  rw [sum_union d,sum_image (pick_inj good)]; by_cases h : f r = r <;> simp [rootEdit,h]

omit [IsOrderedAddMonoid W] in
/-- **Any choices among cheapest vertices realize the displayed repair value.**
Select independently on each cycle avoiding the root, including ties across or within
cycles. The resulting direct repair attains the formula without editing a transient
non-root vertex. No sign hypothesis is needed for this cost identity alone.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for cycle structure.
Simultaneous attainment of the prescribed prices is proved here. -/
theorem cost_of_cheapest_choices {f : V → V} {r : V} (c : V → W) (p : Finset V → V)
    (good : ∀ C ∈ awayCycles f r, p C ∈ C)
    (cheap : ∀ C ∈ awayCycles f r, c (p C) = cyclePrice c C) :
    let g := redirect f r ((awayCycles f r).image p)
    Rooted r g ∧ repairCost c f g = repairValue c f r := by
  obtain ⟨rooted,ed⟩ := prescribed_repair p good
  refine ⟨rooted,?_⟩
  change ∑ x ∈ edits f _, c x = _; rw [ed]
  change ∑ x ∈ rootEdit f r ∪ (awayCycles f r).image p, c x = _
  rw [sum_sources good,repairValue]; exact congrArg (_ + ·) (sum_congr rfl cheap)

/-- **Minimum cost of repair to a prescribed root.** For nonnegative source prices,
the formula is attained by sending any cheapest vertex of each off-root cycle straight
to the root. Every rooted map, including repairs which redirect through intermediate
vertices, costs at least this value.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for the functional
graph decomposition. The independent-cycle optimization and the root charge are proved here. -/
theorem isLeast_repairCost (c : V → W) (nonneg : ∀ x, 0 ≤ c x) (f : V → V) (r : V) :
    IsLeast {z : W | ∃ g, Rooted r g ∧ repairCost c f g = z} (repairValue c f r) := by
  classical
  have choice (C : Finset V) (hc : C ∈ awayCycles f r) : ∃ x ∈ C, c x = cyclePrice c C := by
    have non := (cycle_info (mem_filter.mp hc).1).1
    obtain ⟨v,hv,eq⟩ := exists_mem_eq_inf' non c; exact ⟨v,hv,by simp [cyclePrice,non,eq]⟩
  let p (C : Finset V) := if h : C ∈ awayCycles f r then (choice C h).choose else r
  have good (C) (hc : C ∈ awayCycles f r) : p C ∈ C := by
    simpa only [p,dite_eq_left hc] using (choice C hc).choose_spec.1
  have val (C) (hc : C ∈ awayCycles f r) : c (p C) = cyclePrice c C := by
    simpa only [p,dite_eq_left hc] using (choice C hc).choose_spec.2
  obtain ⟨rooted,price⟩ := cost_of_cheapest_choices c p good val
  constructor
  · exact ⟨_,rooted,price⟩
  · rintro _ ⟨g,ok,rfl⟩
    let b (C : Finset V) := if h : C ∈ awayCycles f r then (edit_away ok h).choose else r
    have hb (C) (hc : C ∈ awayCycles f r) : b C ∈ C ∧ b C ∈ edits f g := by
      simpa only [b,dite_eq_left hc] using (edit_away ok hc).choose_spec
    have low (C) (hc : C ∈ awayCycles f r) : cyclePrice c C ≤ c (b C) := by
      have non := (cycle_info (mem_filter.mp hc).1).1
      simpa only [cyclePrice,dite_eq_left non] using inf'_le c (hb C hc).1
    have sub : rootEdit f r ∪ (awayCycles f r).image b ⊆ edits f g := by
      intro x hx; rcases mem_union.mp hx with h | h
      · by_cases fixed : f r = r
        · simp [rootEdit,fixed] at h
        · have eq : x = r := by simpa [rootEdit,fixed] using h
          subst x; exact mem_edits.mpr ((ok.must_edit (f := f)).1 fixed)
      · obtain ⟨C,hc,rfl⟩ := mem_image.mp h; exact (hb _ hc).2
    have hi := sum_le_sum_of_subset_of_nonneg (f := c) sub (fun x _ _ => nonneg x)
    rw [sum_sources (fun C h => (hb C h).1)] at hi
    exact (add_le_add_right (sum_le_sum low) _).trans hi

/-- **Fewest changed pointers at unit cost.** Count one per original off-root cycle,
plus one if the root's pointer itself needs changing. In particular a root on a
nontrivial cycle pays once, not once for its pointer and again for that cycle.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for functional
cycles. The attained edit-cardinality formula is proved here. -/
theorem isLeast_edit_card (f : V → V) (r : V) :
    IsLeast {n : ℕ | ∃ g, Rooted r g ∧ (edits f g).card = n}
      ((if f r = r then 0 else 1) + (awayCycles f r).card) := by
  have h := isLeast_repairCost (fun _ : V => (1 : ℕ)) (by simp) f r
  have const (C : Finset V) (hc : C ∈ awayCycles f r) : cyclePrice (fun _ => (1 : ℕ)) C = 1 := by
    have non := (cycle_info (mem_filter.mp hc).1).1
    simp [cyclePrice,non]
  have total : (∑ C ∈ awayCycles f r, cyclePrice (fun _ => (1 : ℕ)) C) = (awayCycles f r).card := by
    rw [sum_congr rfl const]; simp
  simpa only [repairCost,repairValue,total,sum_const,smul_eq_mul,mul_one] using h

section Executable

variable {U : Type*} [Fintype U] [LinearOrder U]

/-- **Choose a cheapest cycle vertex deterministically.** Use the least vertex among
those attaining minimum price. A supplied fallback handles empty inputs only and is
never used on a genuine directed cycle.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for cycle vertex
sets; this tie-breaking implementation is supplied here. -/
def cheapest (c : U → W) (fallback : U) (C : Finset U) : U :=
  if h : C.Nonempty then
    let low := C.inf' h c
    (C.filter (fun x => c x = low)).min' (by
      obtain ⟨v,hv,eq⟩ := exists_mem_eq_inf' h c; exact ⟨v,mem_filter.mpr ⟨hv,eq.symm⟩⟩)
  else fallback

omit [Fintype U] [IsOrderedAddMonoid W] in
private lemma cheapest_spec (c : U → W) (r : U) (C : Finset U) (h : C.Nonempty) :
    cheapest c r C ∈ C ∧ c (cheapest c r C) = cyclePrice c C := by
  obtain ⟨v,hv,eq⟩ := exists_mem_eq_inf' h c
  let winners := C.filter (fun x => c x = C.inf' h c)
  have ex : winners.Nonempty := ⟨v,mem_filter.mpr ⟨hv,eq.symm⟩⟩
  simpa only [cheapest,cyclePrice,dite_eq_left h] using
    (mem_filter.mp (min'_mem winners ex))

/-- **Executable repair by redirecting cycle minima.** Fix the root and redirect one
cheapest vertex on every original cycle avoiding it to the root. Break ties by choosing
the least vertex. The result minimizes total repair cost for nonnegative source prices.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for cycles and
transients. This finite-set repair algorithm is constructed and proved optimal here. -/
def optimalRepair (c : U → W) (f : U → U) (r : U) : U → U :=
  redirect f r ((awayCycles f r).image (cheapest c r))

/-- **Correctness of the optimal repair for nonnegative prices.** Every vertex eventually
reaches the fixed root. For nonnegative source prices, the cost of the returned map is
the minimum among all maps rooted there.

Source: Doré et al., [§2, p. 3](https://arxiv.org/pdf/2208.08310v4#page=3), for the functional
graph model. Global optimality for nonnegative source prices is proved here. -/
theorem optimalRepair_spec (c : U → W) (nonneg : ∀ x, 0 ≤ c x) (f : U → U) (r : U) :
    let g := optimalRepair c f r
    Rooted r g ∧ repairCost c f g = repairValue c f r ∧
      ∀ h, Rooted r h → repairCost c f g ≤ repairCost c f h := by
  obtain ⟨rooted,val⟩ := cost_of_cheapest_choices c (cheapest c r)
    (fun C hc => (cheapest_spec c r C (cycle_info (mem_filter.mp hc).1).1).1)
    (fun C hc => (cheapest_spec c r C (cycle_info (mem_filter.mp hc).1).1).2) (f := f) (r := r)
  exact ⟨rooted,val,fun h hh => val.trans_le ((isLeast_repairCost c nonneg f r).2 ⟨h,hh,rfl⟩)⟩

end Executable

end Cslib.Algorithms.Lean.PointerRepair
