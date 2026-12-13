/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! Canonical endpoints and the two-chain obstruction for finite interval orders. -/

namespace SimpleGraph.FishburnIntervalOrders
open Finset Function
variable {V : Type*} {r : V → V → Prop}

/-- **Closed interval representation of a strict order.** Each assigned interval
is nonempty. The first element precedes the second exactly when its right endpoint
is strictly smaller than the other's left endpoint. Touching is incomparability.

Source: Biró, Kézdy and Lehel, [*The length polyhedron of an interval order*, §§1.1–1.2, pp. 1–3](https://arxiv.org/pdf/2410.21468v1#page=3). -/
@[expose] public def Represents {T : Type*} [LinearOrder T] (r : V → V → Prop) (l h : V → T) :=
    (∀ v, l v ≤ h v) ∧ ∀ x y, r x y ↔ h x < l y

/-- **Incomparable distinct vertices.** The two vertices are different and neither
direction of the strict relation holds. Distinctness matters for induced witnesses.

Source: Fiori-Carones and Marcone, [*Uniquely orderable interval graphs*, §2, Def. 2.1, p. 3](https://arxiv.org/pdf/2101.09111v2#page=3), incomparability. -/
@[expose] public def Apart (r : V → V → Prop) (x y : V) := x ≠ y ∧ ¬r x y ∧ ¬r y x

/-- **An induced 2+2 with named endpoints.** There are two increasing pairs and
all four cross pairs are incomparable; two disjoint chains with extra cross
comparabilities are not an obstruction.

Source: Biró et al., [§1.2, p. 3](https://arxiv.org/pdf/2410.21468v1#page=3), forbidden four-element subposet. -/
@[expose] public def TwoTwo (r : V → V → Prop) (a b c d : V) :=
    r a b ∧ r c d ∧ Apart r a c ∧ Apart r a d ∧ Apart r b c ∧ Apart r b d

/-- **No induced two disjoint two-chains.** This is an obstruction condition on
the strict relation, not the assertion that the whole poset is itself a chain.

Source: Biró et al., [§1.2, p. 3](https://arxiv.org/pdf/2410.21468v1#page=3), Ducamp–Falmagne and Fishburn. -/
@[expose] public def Free (r : V → V → Prop) := ¬∃ a b c d, TwoTwo r a b c d
private lemma irre [IsStrictOrder V r] (v : V) : ¬r v v := Std.Irrefl.irrefl v
private lemma tr [IsStrictOrder V r] {x y z : V} (a : r x y) (b : r y z) : r x z :=
    IsTrans.trans x y z a b
private lemma raw [IsStrictOrder V r] {a b c d : V} (ab : r a b) (cd : r c d) (ad : ¬r a d) (cb :
    ¬r c b) : TwoTwo r a b c d := by
  refine ⟨ab, cd, ⟨?_, fun ac => ad (tr ac cd), fun ca => cb (tr ca ab)⟩, ⟨?_, ad, fun da => cb
    (tr (tr cd da) ab)⟩, ⟨?_, fun bc => ad (tr (tr ab bc) cd), cb⟩, ⟨?_, fun bd => ad (tr ab bd),
      fun db => cb (tr cd db)⟩⟩
  · rintro rfl; exact cb ab
  · rintro rfl; exact cb (tr cd ab)
  · rintro rfl; exact ad (tr ab cd)
  · rintro rfl; exact ad ab
private lemma represented_free {T : Type*} [LinearOrder T] {l h : V → T} (rep :
    Represents r l h) : Free r := by
  rintro ⟨a, b, c, d, ab, cd, _, ad, bc, _⟩
  have u := (rep.2 _ _).mp ab; have v := (rep.2 _ _).mp cd
  rcases le_total (l b) (l d) with bd | db
  · exact ad.2.1 ((rep.2 _ _).mpr (u.trans_le bd))
  · exact bc.2.2 ((rep.2 _ _).mpr (v.trans_le db))

section Finite
variable [Fintype V] [DecidableEq V] (r : V → V → Prop) [DecidableRel r]

/-- **Strict predecessor set of a vertex.** Multiplicities of equal predecessor
sets are ignored when levels are counted; labels themselves are retained.

Source: Biró et al., [§1.2, p. 3](https://arxiv.org/pdf/2410.21468v1#page=3), sets `D(z)`. -/
@[expose] public def pred (x : V) := univ.filter fun y => r y x
omit [DecidableEq V] in
private lemma mem_pred {x y : V} : x ∈ pred r y ↔ r x y := by simp [pred]

/-- **Distinct predecessor levels.** Their number, the magnitude of an interval
order, will be the exact number of endpoint positions needed in a representation.

Source: Biró et al., [§1.2, pp. 3–4](https://arxiv.org/pdf/2410.21468v1#page=3), magnitude. -/
@[expose] public def levels : Finset (Finset V) := univ.image (pred r)
private lemma belongs (x : V) : pred r x ∈ levels r := mem_image_of_mem _ (mem_univ _)

/-- **Linearly nested predecessor sets.** Any two actual predecessor sets are
comparable by inclusion, with equality allowed.

Source: Biró et al., [§1.2, p. 3](https://arxiv.org/pdf/2410.21468v1#page=3). -/
@[expose] public def Nested := ∀ x y : V, pred r x ⊆ pred r y ∨ pred r y ⊆ pred r x

omit [DecidableEq V] in
/-- **Predecessor chain criterion.** Let `r` be a strict partial order. Two incomparable strict
predecessor sets $\{y\mid y<x\}$ produce an explicit induced 2+2 by taking one element from each set
difference. Conversely the two top elements of any induced 2+2 have incomparable strict predecessor
sets.

Source: Biró et al., [§1.2, p. 3](https://arxiv.org/pdf/2410.21468v1#page=3). -/
public theorem nested_iff [IsStrictOrder V r] : Nested r ↔ Free r := by
  constructor
  · rintro nest ⟨a, b, c, d, ab, cd, _, ad, bc, _⟩; rcases nest b d with le | le
    · exact ad.2.1 ((mem_pred r).mp (le ((mem_pred r).mpr ab)))
    · exact bc.2.2 ((mem_pred r).mp (le ((mem_pred r).mpr cd)))
  · intro free b d
    by_contra! no
    obtain ⟨a, am, ao⟩ := not_subset.mp no.1; obtain ⟨c, cm, co⟩ := not_subset.mp no.2
    exact free ⟨a, b, c, d, raw ((mem_pred r).mp am) ((mem_pred r).mp cm) (mt (mem_pred r).mpr ao)
      (mt (mem_pred r).mpr co)⟩
private lemma compare_levels (nest : Nested r) {A B : Finset V} (am : A ∈ levels r) (bm :
    B ∈ levels r) : A ⊆ B ∨ B ⊆ A := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp am; obtain ⟨y, _, rfl⟩ := mem_image.mp bm; exact nest x y

/-- **Canonical left endpoint.** Count distinct predecessor sets strictly below this vertex's
predecessor set. When the predecessor sets form a chain, this gives consecutive integer levels
even when predecessor sets have very different cardinalities or several vertices have the same
predecessors.

Source: Biró et al., [§1.2 and §2, pp. 3–5](https://arxiv.org/pdf/2410.21468v1#page=5), canonical natural representation. -/
@[expose] public def left (x : V) := ((levels r).filter fun A => A ⊂ pred r x).card

/-- **Canonical right endpoint.** In the chain of levels those not containing
`x` form an initial segment. Its last index is the number of such levels minus one;
at least its own down-set omits `x` in a strict order.

Source: Biró et al., [§1.2 and §2, pp. 3–5](https://arxiv.org/pdf/2410.21468v1#page=5), canonical natural representation. -/
@[expose] public def right (x : V) := ((levels r).filter fun A => x ∉ A).card - 1
private lemma left_lt {x y : V} (sub : pred r x ⊂ pred r y) : left r x < left r y := by
  apply card_lt_card
  apply ssubset_of_subset_of_ne (fun A m => mem_filter.mpr ⟨(mem_filter.mp m).1,
    (mem_filter.mp m).2.trans sub⟩)
  intro eq
  have m : pred r x ∈ (levels r).filter (fun A => A ⊂ pred r y) := mem_filter.mpr ⟨belongs r _, sub⟩
  rw [← eq] at m; exact (mem_filter.mp m).2.false
private lemma order_left (nest : Nested r) (x y : V) :
    left r x ≤ left r y ↔ pred r x ⊆ pred r y := by
  constructor
  · intro le; rcases nest x y with xy | yx; · exact xy
    by_contra no
    have lt := left_lt r (ssubset_of_subset_of_ne yx (fun eq => no (eq ▸ Subset.rfl))); omega
  · intro sub
    exact card_le_card (fun A m => mem_filter.mpr ⟨(mem_filter.mp m).1, lt_of_lt_of_le
      (mem_filter.mp m).2 sub⟩)
private lemma left_bound (v : V) : left r v < (levels r).card := by
  apply card_lt_card; apply ssubset_of_subset_of_ne (filter_subset ..); intro eq
  have m := belongs r v; rw [← eq] at m; exact (mem_filter.mp m).2.false
private lemma miss_pos [IsStrictOrder V r] (x : V) : 0 <
    ((levels r).filter fun A => x ∉ A).card := card_pos.mpr ⟨pred r x, mem_filter.mpr
      ⟨belongs r _, mt (mem_pred r).mp (irre x)⟩⟩
private lemma separation [IsStrictOrder V r] (nest : Nested r) (x y : V) :
    r x y ↔ right r x < left r y := by
  let D := pred r y
  let M := (levels r).filter fun A => x ∉ A; let B := (levels r).filter fun A => A ⊂ D
  -- The levels omitting x are the initial segment whose final index is right x.
  have pos : 0 < M.card := miss_pos r x
  constructor
  · intro xy; have xd := (mem_pred r).mpr xy
    have sub : M ⊆ B := by
      intro A am; obtain ⟨al, ax⟩ := mem_filter.mp am; have no : ¬D ⊆ A := fun da => ax (da xd)
      exact mem_filter.mpr ⟨al, ssubset_of_subset_of_ne ((compare_levels r nest al
        (belongs r y)).resolve_right no) (fun eq => no (eq ▸ Subset.rfl))⟩
    have c := card_le_card sub; change M.card - 1 < B.card; omega
  · intro gap; by_contra xy; have out : x ∉ D := mt (mem_pred r).mp xy
    have sub : B ⊆ M := fun A m => mem_filter.mpr ⟨(mem_filter.mp m).1, fun xm => out
      ((mem_filter.mp m).2.subset xm)⟩
    have dm : D ∈ M := mem_filter.mpr ⟨belongs r _, out⟩
    have full : B ⊂ M := ssubset_of_subset_of_ne sub (fun eq => (mem_filter.mp (show D ∈ B from
      eq ▸ dm)).2.false)
    have c := card_lt_card full; change M.card - 1 < B.card at gap; omega

/-- **Canonical integer interval representation.** On a 2+2-free strict finite
poset these computed endpoints represent exactly the input relation, including its
incomparable pairs. No search over interval assignments occurs.

Source: Biró et al., [§1.2 and §2, pp. 3–5](https://arxiv.org/pdf/2410.21468v1#page=5). -/
public theorem canonical [IsStrictOrder V r] (free : Free r) : Represents r (left r) (right r) := by
  have nest := (nested_iff r).mpr free
  exact ⟨fun x => le_of_not_gt (mt (separation r nest x x).mpr (irre x)), separation r nest⟩
end Finite

private lemma real_of_nat (r : V → V → Prop) {l h : V → ℕ} (rep : Represents r l h) :
    Represents r (fun x => (l x : ℝ)) (fun x => (h x : ℝ)) := by
  constructor
  · intro v; change (l v : ℝ) ≤ (h v : ℝ); exact_mod_cast rep.1 v
  · intro x y
    exact (rep.2 x y).trans (by exact_mod_cast Iff.rfl : h x < l y ↔ (h x : ℝ) < (l y : ℝ))

/-- **Fishburn's finite 2+2 theorem.** A strict partial order admits closed real
intervals with the exact strict-separation relation if and only if it has no induced
pair of disjoint two-chains. There is no nonemptiness hypothesis on the vertex type.

Source: P. C. Fishburn, *Intransitive indifference with unequal indifference intervals* (not read; unverified); Biró et al., [§1.2, p. 3](https://arxiv.org/pdf/2410.21468v1#page=3), also crediting Ducamp and Falmagne. -/
public theorem fishburn [Finite V] (r : V → V → Prop) [IsStrictOrder V r] : (∃ l h :
    V → ℝ, Represents r l h) ↔ Free r := by
  classical
  let _ := Fintype.ofFinite V; refine ⟨fun ⟨_, _, rep⟩ => represented_free rep, ?_⟩
  intro free; exact ⟨_, _, real_of_nat r (canonical r free)⟩

section Magnitude
variable [Fintype V] [DecidableEq V] (r : V → V → Prop) [DecidableRel r]
omit [DecidableEq V] in
private lemma level_image {T : Type*} [LinearOrder T] {l h : V → T} (rep : Represents r l h) (v :
    V) : (univ.filter fun u => h u < l v) = pred r v := by
  ext u; simp [pred, rep.2]

/-- **Endpoint lower bound for every representation.** Different predecessor
sets require different left endpoint values, even over an arbitrary linear order.
In particular the number of distinct endpoints in any real model is at least
the number of distinct strict predecessor sets.

Source: Biró et al., [§1.2, pp. 3–4](https://arxiv.org/pdf/2410.21468v1#page=3), citing Greenough's magnitude theorem. -/
public theorem magnitude_le {T : Type*} [LinearOrder T] {l h : V → T} (rep : Represents r l h) :
    (levels r).card ≤ (univ.image l).card := by
  let cut (t : T) := univ.filter fun u => h u < t
  have sub : levels r ⊆ (univ.image l).image cut := by
    intro A m
    obtain ⟨v, _, rfl⟩ := mem_image.mp m
    exact mem_image.mpr ⟨l v, mem_image_of_mem l (mem_univ _), level_image r rep v⟩
  exact (card_le_card sub).trans card_image_le
private lemma right_bound [IsStrictOrder V r] (x : V) : right r x < (levels r).card := by
  have le := card_le_card (filter_subset (fun A => x ∉ A) (levels r))
  have pos := miss_pos r x; unfold right; omega
private lemma left_onto [IsStrictOrder V r] (free : Free r) : univ.image (left r) = range
    (levels r).card := by
  apply eq_of_subset_of_card_le
  · intro t tm; obtain ⟨v, _, rfl⟩ := mem_image.mp tm; exact mem_range.mpr (left_bound r v)
  · rw [card_range]; exact magnitude_le r (canonical r free)
private lemma right_onto [IsStrictOrder V r] (free : Free r) : univ.image (right r) = range
    (levels r).card := by
  ext i; rw [mem_range]; constructor
  · intro m; obtain ⟨u, _, rfl⟩ := mem_image.mp m; exact right_bound r u
  · intro ib; have lift (t : ℕ) (tk : t < (levels r).card) : ∃ v, left r v = t := by
      obtain ⟨v, _, eq⟩ := mem_image.mp (show t ∈ univ.image (left r) from
        left_onto r free ▸ mem_range.mpr tk)
      exact ⟨v, eq⟩
    obtain ⟨x, lx⟩ := lift i ib; have rep := canonical r free
    by_cases room : i + 1 < (levels r).card
    · obtain ⟨y, ly⟩ := lift _ room; have lt : left r x < left r y := by omega
      have no : ¬pred r y ⊆ pred r x := fun sub => lt.not_ge ((order_left r
        ((nested_iff r).mpr free) y x).mpr sub)
      obtain ⟨v, vy, vx⟩ := not_subset.mp no
      have low := le_of_not_gt (mt (rep.2 v x).mpr (mt (mem_pred r).mpr vx))
      have high := (rep.2 v y).mp ((mem_pred r).mp vy)
      exact mem_image.mpr ⟨v, mem_univ _, by omega⟩
    · have le := rep.1 x; have lt := right_bound r x; exact mem_image.mpr ⟨x, mem_univ _, by omega⟩

/-- **The canonical representation has no wasted levels.** For a strict order with
no induced 2+2 and with `m` distinct strict predecessor sets, each number from `0` through `m−1`
occurs both as a left endpoint and as a right endpoint. For the empty order all three sets are
empty. Combined with the lower bound, `m` is the exact minimum number of distinct endpoint
values in any interval model.

Source: Biró et al., [§2, Lemma 2.1, p. 5](https://arxiv.org/pdf/2410.21468v1#page=5), Greenough's canonical representation. -/
public theorem canonical_levels [IsStrictOrder V r] (free : Free r) :
    univ.image (left r) = range (levels r).card ∧ univ.image (right r) = range (levels r).card :=
      ⟨left_onto r free, right_onto r free⟩

/-- **Pointwise minimality among nonnegative integral representations.** No
vertex can start or end at a smaller natural coordinate in any other model on the
same labels. The qualification on the coordinate domain matters: arbitrary real
models may be translated.

Source: Biró et al., [§2, Prop. 2.3, p. 6](https://arxiv.org/pdf/2410.21468v1#page=6), minimal canonical endpoints. -/
public theorem canonical_min [IsStrictOrder V r] {l h : V → ℕ} (rep : Represents r l h) :
    (∀ x, left r x ≤ l x) ∧ ∀ x, right r x ≤ h x := by
  have free := represented_free rep; have model := canonical r free
  let cut (t : ℕ) := univ.filter fun u => h u < t
  have low (x : V) : left r x ≤ l x := by
    have sub : ((levels r).filter fun A => A ⊂ pred r x) ⊆ (range (l x)).image cut := by
      intro A am; obtain ⟨al, ss⟩ := mem_filter.mp am; obtain ⟨y, _, eq⟩ := mem_image.mp al; subst A
      have lt : l y < l x := by
        by_contra! le
        apply ss.not_ge
        intro v vm
        exact (mem_pred r).mpr ((rep.2 _ _).mpr (((rep.2 _ _).mp ((mem_pred r).mp vm)).trans_le le))
      exact mem_image.mpr ⟨l y, mem_range.mpr lt, level_image r rep y⟩
    exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))
  refine ⟨low, ?_⟩; intro x
  have mem : right r x ∈ univ.image (left r) := left_onto r free ▸ mem_range.mpr (right_bound r x)
  obtain ⟨y, _, eq⟩ := mem_image.mp mem
  have no : ¬r x y := fun xy => ((model.2 x y).mp xy).ne eq.symm
  have le := le_of_not_gt (mt (rep.2 x y).mpr no); exact eq ▸ (low y).trans le
/-- **Exact minimum number of distinct real endpoints.** For a finite strict order without an
induced 2+2, minimize over every closed real model of the fixed labeled order, counting the union
of its starts and ends. The bound is attained, including with zero endpoints on the empty type.

Source: Biró et al., [§1.2, pp. 3–4 and Lemma 2.1, p. 5](https://arxiv.org/pdf/2410.21468v1#page=5), magnitude of an interval order. -/
public theorem least_endpoints [IsStrictOrder V r] (free : Free r) :
    IsLeast {k : ℕ | ∃ l h : V → ℝ, Represents r l h ∧ ((univ.image l) ∪ (univ.image h)).card =
      k} (levels r).card := by
  classical
  constructor
  · refine ⟨_, _, real_of_nat r (canonical r free), ?_⟩
    have castImage (f : V → ℕ) : univ.image (fun v => (f v : ℝ)) =
      (univ.image f).image (fun i : ℕ => (i : ℝ)) := by
      rw [image_image]; rfl
    rw [castImage, castImage, left_onto r free, right_onto r free, union_self,
      card_image_of_injective _ (Nat.cast_injective (R := ℝ)), card_range]
  · rintro k ⟨l, h, rep, eq⟩
    rw [← eq]; exact (magnitude_le r rep).trans (card_le_card subset_union_left)

end Magnitude


/-- **All induced two-chain witnesses of a finite relation.** For a strict partial order each tuple
lists four distinct vertices in two increasing chains. For an arbitrary input relation this
scan tests only the displayed comparisons; it does not check irreflexivity or transitivity.

Source: Biró et al., [§1.2, p. 3](https://arxiv.org/pdf/2410.21468v1#page=3); the finite witness scan is derived here. -/
@[expose] public def forbidden [Fintype V] [DecidableEq V] (r : V → V → Prop) [DecidableRel r] :
    Finset (V × V × V × V) := by
  letI (a b c d : V) : Decidable (TwoTwo r a b c d) := by unfold TwoTwo Apart; infer_instance
  exact univ.filter fun (a, b, c, d) => decide (TwoTwo r a b c d)

/-- **Exactness of the induced-order obstruction scan.** An empty result rules
out every induced 2+2; nonempty results give directly checkable comparison witnesses, on four
distinct labels for strict orders.

Source: Biró et al., [§1.2, p. 3](https://arxiv.org/pdf/2410.21468v1#page=3). -/
public theorem forbidden_empty [Fintype V] [DecidableEq V] (r : V → V → Prop) [DecidableRel r] :
    forbidden r = ∅ ↔ Free r := by
  have mem (a b c d : V) : (a, b, c, d) ∈ forbidden r ↔ TwoTwo r a b c d := by simp [forbidden]
  constructor
  · rintro eq ⟨a, b, c, d, two⟩; have m := (mem ..).mpr two; rw [eq] at m; exact notMem_empty _ m
  · intro free
    apply eq_empty_of_forall_notMem; rintro ⟨a, b, c, d⟩ m; exact free ⟨a, b, c, d, (mem ..).mp m⟩

/-- **Recognize a finite interval order and return its labeled endpoints.** Check
strictness, transitivity, and nested strict predecessor sets. A relation with a loop or a missing
transitive pair is not accepted just because it has no induced 2+2.

Source: Biró et al., [§1.2, p. 3](https://arxiv.org/pdf/2410.21468v1#page=3); validates the hypotheses of the order characterization. -/
@[expose] public def endpoints? [Fintype V] [DecidableEq V] (r : V → V → Prop) [DecidableRel r] :
    Option (V → ℕ × ℕ) := by
  letI : Decidable (Nested r) := by unfold Nested; infer_instance
  exact if (∀ v, ¬r v v) ∧ (∀ x y z, r x y → r y z → r x z) ∧
    Nested r then some (fun x => (left r x, right r x)) else none

/-- **Graph-independent soundness and completeness of the order checker.** It
accepts precisely the relations representable by strict separation of nonempty
closed real intervals. When it accepts, the returned integer endpoints represent
the same relation.

Source: Biró et al., [§1.2, p. 3](https://arxiv.org/pdf/2410.21468v1#page=3); certificate specification derived here. -/
public theorem endpoints?_spec [Fintype V] [DecidableEq V] (r : V → V → Prop) [DecidableRel r] :
    ((endpoints? r).isSome = true ↔ ∃ l h : V → ℝ, Represents r l h) ∧ ∀ f, endpoints? r =
      some f → Represents r (fun x => (f x).1) (fun x => (f x).2) := by
  have fromRep {l h : V → ℝ} (rep : Represents r l h) : IsStrictOrder V r := {
    irrefl := fun x xy => (rep.1 x).not_gt ((rep.2 x x).mp xy)
    trans := fun x y z xy yz => (rep.2 x z).mpr (((rep.2 x y).mp xy).trans_le (rep.1 y) |>.trans
      ((rep.2 y z).mp yz)) }
  unfold endpoints?; split
  · rename_i good
    obtain ⟨irr, trans, nest⟩ := good
    let _ : IsStrictOrder V r := {irrefl := irr, trans := trans}
    have can := canonical r ((nested_iff r).mp nest)
    exact ⟨⟨fun _ => ⟨_, _, real_of_nat r can⟩, fun _ => rfl⟩, fun _ eq => Option.some.inj eq ▸ can⟩
  · rename_i bad; constructor
    · constructor
      · intro e; cases e
      · rintro ⟨l, h, rep⟩
        let inst := fromRep rep
        exact (bad ⟨fun v => irre v, fun _ _ _ => tr, (nested_iff r).mpr
          (represented_free rep)⟩).elim
    · intro _ e; cases e

/-- **Uniqueness on the shortest consecutive grid.** If a natural representation
uses only coordinates from `0` through `m−1`, then both its endpoint functions
agree pointwise with the canonical ones. Vertex labels need not be distinguished
by their intervals; elements with identical order profiles may coincide.

Source: Biró et al., [§2, Lemma 2.1, p. 5](https://arxiv.org/pdf/2410.21468v1#page=5), uniqueness of the magnitude representation. -/
public theorem canonical_unique [Fintype V] [DecidableEq V] (r :
    V → V → Prop) [DecidableRel r] [IsStrictOrder V r] {l h : V →
      ℕ} (rep : Represents r l h) (small : ∀ v, h v < (levels r).card) : l = left r ∧ h =
        right r := by
  have free := represented_free rep
  have nest := (nested_iff r).mpr free; have floor := canonical_min r rep
  let m := (levels r).card; have lift (i : ℕ) (im : i < m) : ∃ v, left r v = i := by
    obtain ⟨v, _, eq⟩ := mem_image.mp (show i ∈ univ.image (left r) from
      left_onto r free ▸ mem_range.mpr im)
    exact ⟨v, eq⟩
  have upper (k : ℕ) (x : V) (kx : m - left r x = k) : l x ≤ left r x := by
    induction k using Nat.strong_induction_on generalizing x with
    | ind k ih =>
      by_cases more : left r x + 1 < m
      · obtain ⟨y, eq⟩ := lift _ more
        have next := ih (m - left r y) (by omega) y rfl
        have strict : l x < l y := by
          by_contra! bad
          have sub : pred r y ⊆ pred r x := fun v vm => (mem_pred r).mpr ((rep.2 _ _).mpr
            (((rep.2 _ _).mp ((mem_pred r).mp vm)).trans_le bad))
          have le := (order_left r nest y x).mpr sub; omega
        omega
      · have le := (rep.1 x).trans_lt (small x); change l x < m at le; omega
  have eq : l = left r := funext (fun x => le_antisymm (upper _ x rfl) (floor.1 x))
  refine ⟨eq, funext ?_⟩; intro x; refine le_antisymm ?_ (floor.2 x)
  by_cases more : right r x + 1 < m
  · obtain ⟨y, ey⟩ := lift _ more
    have xy := ((canonical r free).2 x y).mpr (show right r x < left r y by omega)
    have bound := (rep.2 x y).mp xy; rw [eq, ey] at bound; omega
  · have bound : h x < m := small x; omega

end SimpleGraph.FishburnIntervalOrders
