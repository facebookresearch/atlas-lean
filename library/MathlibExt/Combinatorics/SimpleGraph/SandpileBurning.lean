/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Sandpile
public import MathlibExt.Combinatorics.SimpleGraph.SpanningTreePolytope
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Fin

/-!
# The Majumdar–Dhar burning bijection

On stable input the sink burns alone at time zero. Each subsequent round burns all
remaining non-sinks whose heights are at least their degrees into the unburnt set.
The raw iteration also accepts arbitrary integer heights: unstable vertices can leave with
the sink, and vertices can remain when the burn stalls.

At a vertex burning at time `k+1`, the height lies in a half-open interval: its lower
endpoint counts edges to its own or later layers and its width counts edges to layer
`k`. The offset selects a parent using the fixed order of *that vertex*. On recurrent input
the selected edges decrease the level and span a tree; conversely the distances and actual
selected parent of an edge-ID tree recover the heights. `burningEquiv` packages these
inverse maps; `toTree?` and `fromTree?` validate their inputs and evaluate finitely.

Here recurrence always means the existing `Sandpile.IsRecurrent` predicate (stability
and absence of forbidden subconfigurations), not a separate dynamical assertion. Járai,
[*Sandpile models*, §4.1, pp. 21–24](https://arxiv.org/pdf/1401.0354v3#page=21), treats a
connected multigraph and credits the bijection to Majumdar and Dhar. Here the ambient
graph need not be connected: in that case there are neither recurrent inputs nor spanning trees.
-/
namespace SimpleGraph.EdgeIndexedMultigraph.Burning
open Finset Function Sandpile
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable (M : EdgeIndexedMultigraph V E) (s : V)

/-- **Incident edge identities into a vertex set.** Each parallel edge from `v`
to a vertex of `A` occurs separately. Looplessness makes the neighbor fibers disjoint.

Source: Antal A. Járai, [*Sandpile models*, §4.1, pp. 21–22](https://arxiv.org/pdf/1401.0354v3#page=21), degrees in a vertex subset. -/
@[expose] public def into (v : V) (A : Finset V) : Finset E :=
  A.biUnion fun w => univ.filter fun e => M.ends e = s(v, w)
omit [Fintype V] in
private lemma mem_into {v A e} : e ∈ into M v A ↔ ∃ w ∈ A, M.ends e = s(v, w) := by simp [into]
omit [Fintype V] [DecidableEq V] in
private lemma other_unique {v w u : V} (e : s(v, w) = s(v, u)) : w = u := by
  rcases Sym2.eq_iff.mp e with a | a
  · exact a.2
  · exact a.2.trans a.1
omit [Fintype V] in
private lemma into_card (v : V) (A : Finset V) :
    (into M v A).card = ∑ w ∈ A, M.edgeMultiplicity v w := by
  unfold into; rw [card_biUnion]; · rfl
  intro u _ w _ ne; apply Finset.disjoint_left.mpr; intro e a b
  exact ne (other_unique ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2))
private lemma into_full (v : V) : (into M v univ).card = M.degree v := by
  classical
  rw [← M.filter_inc_card v]; congr 1; ext e
  simp only [mem_into, mem_filter, mem_univ, true_and, Inc, Sym2.mem_iff_exists]
omit [Fintype V] in
private lemma into_non (A : Finset (NonSink s)) (v : NonSink s) :
    (into M v.val (A.image Subtype.val)).card = M.degreeWithin s A v := by
  rw [into_card, sum_image Subtype.val_injective.injOn]; rfl
omit [Fintype V] in
private lemma into_mono {A B : Finset V} (h : A ⊆ B) (v : V) : into M v A ⊆ into M v B := by
  intro e m; obtain ⟨w, k, eq⟩ := (mem_into M).mp m; exact (mem_into M).mpr ⟨w, h k, eq⟩

/-- **Parallel burning rounds.** `remaining 0` contains every vertex, including
the sink. One step removes the sink and all eligible non-sinks; on stable input
only the sink leaves at the first step. On recurrent input a vertex at depth `k`
in the encoded tree belongs to `remaining k` but not to `remaining (k+1)`.

Source: Járai, [§4.1, p. 21](https://arxiv.org/pdf/1401.0354v3#page=21), Dhar's burning algorithm, with the initial sink removal included as a step. -/
@[expose] public def remaining (c : NonSink s → ℤ) : ℕ → Finset V
  | 0 => univ
  | n + 1 =>
    let A := remaining c n
    A.filter fun v => if h : v = s then False else c ⟨v, h⟩ < ((into M v A).card : ℤ)
private lemma rem_sub (c) (n : ℕ) : remaining M s c (n + 1) ⊆ remaining M s c n := filter_subset ..
private lemma rem_anti (c) {i j : ℕ} (le : i ≤ j) : remaining M s c j ⊆ remaining M s c i := by
  induction le with | refl => rfl | step _ ih => exact (rem_sub M s c _).trans ih
private lemma rem_non (c) (n : ℕ) (v : NonSink s) : v.val ∈ remaining M s c (n + 1) ↔
    v.val ∈ remaining M s c n ∧ c v < ((into M v.val (remaining M s c n)).card : ℤ) := by
  simp [remaining, v.prop]
private lemma sink_out (c) (n : ℕ) : s ∉ remaining M s c (n + 1) := by simp [remaining]
private lemma drop (c) (rec : IsRecurrent M s c) (n : ℕ) (non : (remaining M s c n).Nonempty) :
    (remaining M s c (n + 1)).card < (remaining M s c n).card := by
  classical
  let A := remaining M s c n; apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨rem_sub M s c n, ?_⟩; intro eq
  have ns : s ∉ A := by change s ∉ remaining M s c n; rw [← eq]; exact sink_out M s c n
  let B := univ.filter fun v : NonSink s => v.val ∈ A
  have im : B.image Subtype.val = A := by
    ext v; constructor
    · intro k; obtain ⟨u, h, rfl⟩ := mem_image.mp k; exact (mem_filter.mp h).2
    · intro m; exact mem_image.mpr ⟨⟨v, fun h => ns (h ▸ m)⟩, mem_filter.mpr ⟨mem_univ _, m⟩, rfl⟩
  apply rec.2 B; refine ⟨?_, ?_⟩
  · obtain ⟨v, m⟩ := non; exact ⟨⟨v, fun h => ns (h ▸ m)⟩, mem_filter.mpr ⟨mem_univ _, m⟩⟩
  · intro v h; have m := (mem_filter.mp h).2
    have atNext : v.val ∈ remaining M s c (n + 1) := eq ▸ m
    rw [← into_non M s B v, im]; exact ((rem_non M s c n v).mp atNext).2
private lemma exhausted (c) (rec : IsRecurrent M s c) : remaining M s c (Fintype.card V) = ∅ := by
  have count (n : ℕ) : (remaining M s c n).card ≤ Fintype.card V - n := by
    induction n with
    | zero => simp [remaining]
    | succ n ih =>
      rcases (remaining M s c n).eq_empty_or_nonempty with eq | non
      · have sub := rem_sub M s c n; rw [eq, subset_empty] at sub; simp [sub]
      · have := drop M s c rec n non; omega
  exact card_eq_zero.mp (by have := count (Fintype.card V); omega)

/-- **Last surviving level within a bound.** Given a bound `n`, return the greatest
index at most `n` for which the vertex is still in the remaining set. This is zero if it
left at the first step and is `n` if it still remains at the bound.

Source: Járai, [§4.1, p. 21](https://arxiv.org/pdf/1401.0354v3#page=21); bounded iteration of the burning rounds. -/
@[expose] public def age (c : NonSink s → ℤ) (v : V) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if v ∈ remaining M s c (n + 1) then n + 1 else age c v n
private lemma age_le (c v n) : age M s c v n ≤ n := by
  induction n with | zero => rfl | succ n ih => rw [age]; split <;> omega
private lemma age_mem (c v n i) (le : i ≤ n) : i ≤ age M s c v n ↔ v ∈ remaining M s c i := by
  induction n generalizing i with
  | zero => obtain rfl := Nat.le_zero.mp le; simp [age, remaining]
  | succ n ih =>
    rw [age]; split <;> rename_i m
    · exact ⟨fun _ => rem_anti M s c le m, fun _ => le⟩
    · by_cases h : i ≤ n; · exact ih i h
      have e : i = n + 1 := by omega
      subst i; simp [m]; have := age_le M s c v n; omega

/-- **Burn time computed by bounded iteration.** This is the last index at which
a vertex is still present, up to the vertex count. On recurrent input it equals distance
from the sink in the encoded tree. A vertex still unburnt at the bound returns the vertex
count, not an attained burn time.

Source: Járai, [§4.1, pp. 21–23, Exercise 4.7](https://arxiv.org/pdf/1401.0354v3#page=23). -/
@[expose] public def times (c : NonSink s → ℤ) (v : V) := age M s c v (Fintype.card V)
private lemma layers (c) (rec : IsRecurrent M s c) (i : ℕ) :
    remaining M s c i = univ.filter fun v => i ≤ times M s c v := by
  ext v; simp only [mem_filter, mem_univ, true_and]; by_cases le : i ≤ Fintype.card V
  · exact (age_mem M s c v _ i le).symm
  · have h := rem_anti M s c (le_of_not_ge le : Fintype.card V ≤ i)
    rw [exhausted M s c rec, subset_empty] at h
    rw [h]; have := age_le M s c v (Fintype.card V); change v ∈ ∅ ↔ i ≤ age M s c v _; simp; omega

/-- **Vertices at or above a level.** For any level assignment `d`, this is the set of
vertices with `d v ≥ k`. For the burn levels of a recurrent configuration, it is the
remaining vertex set at index `k`. It is not restricted to the neighbors of any one vertex.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22), the unburnt-degree term. -/
@[expose] public def high (d : V → ℕ) (k : ℕ) := univ.filter fun v => k ≤ d v

/-- **Candidate parent edges.** At depth `k+1`, retain precisely the incident edges
to vertices of depth `k`. Edge IDs retain the multiplicities needed to distinguish
parallel tree choices.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22), the set `Fₓ`. -/
@[expose] public def candidates (d : V → ℕ) (k : ℕ) (v : V) :=
  into M v (univ.filter fun w => d w = k)
private lemma high_step (d : V → ℕ) (k : ℕ) (v : V) : (into M v (high d k)).card =
    (into M v (high d (k + 1))).card + (candidates M d k v).card := by
  rw [into_card, into_card, candidates, into_card, ← sum_union]; · congr 1; ext; simp [high]; omega
  apply Finset.disjoint_left.mpr; intro x a b; have h := (mem_filter.mp a).2
  have t := (mem_filter.mp b).2; omega

private def Law (c : NonSink s → ℤ) (d : V → ℕ) := d s = 0 ∧ ∀ v : NonSink s, 0 < d v.val ∧
  (into M v.val (high d (d v.val))).card ≤ c v ∧
    c v < ((into M v.val (high d (d v.val - 1))).card : ℤ)
private lemma time_law (c) (rec : IsRecurrent M s c) : Law M s c (times M s c) := by
  let d := times M s c
  have mem (v i) : v ∈ remaining M s c i ↔ i ≤ d v := by rw [layers M s c rec]; simp [d]
  have sink : d s = 0 := by have := sink_out M s c 0; rw [mem] at this; omega
  refine ⟨sink, ?_⟩; intro v
  have stable := rec.1 v
  have pos : 0 < d v.val := by
    apply (mem _ 1).mp; rw [rem_non]; simpa [remaining, into_full] using stable
  have still := (mem v.val (d v.val)).mpr le_rfl
  have gone : v.val ∉ remaining M s c (d v.val + 1) :=
    fun m => (Nat.not_succ_le_self _) ((mem ..).mp m)
  rw [rem_non] at gone; have lower := le_of_not_gt (fun h => gone ⟨still, h⟩)
  have one : d v.val - 1 + 1 = d v.val := by omega
  have before := ((rem_non M s c (d v.val - 1) v).mp (one ▸ still)).2
  rw [layers M s c rec] at lower before; exact ⟨pos, lower, before⟩

omit [DecidableEq V] in
private lemma layer_mono (d : V → ℕ) {i j : ℕ} (le : i ≤ j) : high d j ⊆ high d i :=
  fun _ m => mem_filter.mpr ⟨mem_univ _, le.trans (mem_filter.mp m).2⟩
private lemma law_rounds {c d} (law : Law M s c d) (k : ℕ) : remaining M s c k = high d k := by
  induction k with
  | zero => ext; simp [remaining, high]
  | succ k ih =>
    ext v; by_cases vs : v = s
    · subst v; simp [remaining, high, law.1]
    · let x : NonSink s := ⟨v, vs⟩; have bounds := law.2 x
      change x.val ∈ remaining M s c (k + 1) ↔ _; rw [rem_non, ih]
      simp only [high, mem_filter, mem_univ, true_and]
      change (k ≤ d v ∧ c x < ((into M v (high d k)).card : ℤ)) ↔ k + 1 ≤ d v
      constructor
      · rintro ⟨le, lt⟩; by_contra! no; have eq : k = d v := by omega
        subst k; exact (not_lt_of_ge bounds.2.1) lt
      · intro le; refine ⟨by omega, ?_⟩
        have sub := into_mono M
          (layer_mono d (show k ≤ d x.val - 1 by change k ≤ d v - 1; omega)) x.val
        exact bounds.2.2.trans_le (by exact_mod_cast card_le_card sub)
private lemma law_rec {c d} (law : Law M s c d) : IsRecurrent M s c := by
  constructor
  · intro v; have h := (law.2 v).2.2; rw [← into_full M v.val]
    exact h.trans_le (by exact_mod_cast card_le_card (into_mono M (subset_univ _) _))
  · intro F bad; obtain ⟨v, vm, minimal⟩ := F.exists_min_image (fun x => d x.val) bad.1
    have sub : F.image Subtype.val ⊆ high d (d v.val) := by
      intro x m; obtain ⟨u, k, rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨mem_univ _, minimal _ k⟩
    have comp := card_le_card (into_mono M sub v.val); rw [into_non] at comp
    have le : (M.degreeWithin s F v : ℤ) ≤ (into M v.val (high d (d v.val))).card := by
      exact_mod_cast comp
    exact (not_lt_of_ge (le.trans (law.2 v).2.1)) (bad.2 v vm)
private lemma law_time {c d} (law : Law M s c d) : times M s c = d := by
  funext v; have comparison (k : ℕ) : k ≤ times M s c v ↔ k ≤ d v := by
    have h := (layers M s c (law_rec M s law) k).symm.trans (law_rounds M s law k)
    simpa [high] using (Finset.ext_iff.mp h v)
  exact le_antisymm ((comparison _).mp le_rfl) ((comparison _).mpr le_rfl)

/-- **Completeness of the burning test for stable input.** After at most the vertex
count many steps the unburnt set is empty exactly for recurrent configurations in the
library's forbidden-subconfiguration sense. Instability is not accepted as recurrence.

Source: Járai, [§4.1, Lemma 4.2 and Exercise 4.5, pp. 21–23](https://arxiv.org/pdf/1401.0354v3#page=23). -/
public theorem recurrent_iff (c : NonSink s → ℤ) : IsRecurrent M s c ↔
    IsStable M s c ∧ remaining M s c (Fintype.card V) = ∅ := by
  refine ⟨fun rec => ⟨rec.1, exhausted M s c rec⟩, ?_⟩; rintro ⟨stable, done_⟩; refine ⟨stable, ?_⟩
  intro F bad; have stuck (n : ℕ) : F.image Subtype.val ⊆ remaining M s c n := by
    induction n with
    | zero => exact subset_univ _
    | succ n ih =>
      intro x m; obtain ⟨v, vm, rfl⟩ := mem_image.mp m; apply (rem_non M s c n v).mpr
      have cmp := card_le_card (into_mono M ih v.val); rw [into_non] at cmp
      exact ⟨ih (mem_image_of_mem _ vm), (bad.2 v vm).trans_le (by exact_mod_cast cmp)⟩
  obtain ⟨v, vm⟩ := bad.1; have m := stuck (Fintype.card V) (mem_image_of_mem Subtype.val vm)
  simp [done_] at m

/-- **Height interval at the burning round.** In a recurrent configuration, let a
non-sink vertex have burn time `k+1`. Its height minus the number of incident edge IDs
to levels `k+1` and deeper is a valid zero-based index among its edge IDs to level `k`.

Source: Járai, [§4.1, p. 22, properties (i)–(ii)](https://arxiv.org/pdf/1401.0354v3#page=22). -/
public theorem height_interval (c) (rec : IsRecurrent M s c) (v : NonSink s) {k : ℕ}
    (eq : times M s c v.val = k + 1) :
    let d := times M s c
    let lo := (into M v.val (high d (k + 1))).card
    (lo : ℤ) ≤ c v ∧ c v < (lo : ℤ) + (candidates M d k v).card := by
  have h := ((time_law M s c rec).2 v).2; rw [eq, Nat.add_sub_cancel, high_step M _ k] at h
  exact_mod_cast h

/-- **Strict local edge order.** Each vertex may use its own linear order of edge
identities; only its restriction to the candidate edges matters. `indexing` and its
inverse translate between zero-based indices and actual edge IDs.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22), the local edge ordering. -/
@[expose] public def indexing (ord : V → LinearOrder E) (v : V) (A : Finset E) : Fin A.card ≃ A :=
  letI := ord v; (A.orderIsoOfFin rfl).toEquiv

/-- **Compute local rank by counting smaller candidates.** This is zero-based and
uses the order at the child vertex only. Only smaller members of the candidate set contribute.
For an edge outside the set, this count is not a membership certificate.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22), ordered edges `f₀,…,fₖ₋₁`. -/
@[expose] public def rankBefore (ord : V → LinearOrder E) (v : V) (A : Finset E) (e : E) :=
  letI := ord v; (A.filter fun a => a < e).card
omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private lemma rank_spec (ord : V → LinearOrder E) (v : V) (A : Finset E) (e : A) :
    rankBefore ord v A e.val = ((indexing ord v A).symm e).val := by
  let _ := ord v; let o := A.orderIsoOfFin rfl; let i := o.symm e
  have eq : (Iio i).image (fun j => (o j).val) = A.filter fun a => a < e.val := by
    ext a; constructor
    · intro m; obtain ⟨j, jm, rfl⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨(o j).prop,
        show o j < e from by simpa [i] using o.strictMono (mem_Iio.mp jm)⟩
    · intro m; obtain ⟨am, lt⟩ := mem_filter.mp m; let b : A := ⟨a, am⟩
      exact mem_image.mpr ⟨o.symm b, mem_Iio.mpr (o.symm.strictMono (show b < e from lt)),
        congrArg Subtype.val (o.apply_symm_apply b)⟩
  change (A.filter fun a => a < e.val).card = i.val
  have inj : Injective (fun j => (o j).val) := Subtype.val_injective.comp o.injective
  rw [← eq]; exact (card_image_of_injective (Iio i) inj).trans (Fin.card_Iio i)
omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
private lemma select_rank (ord : V → LinearOrder E) (v : V) (A : Finset E) (i : Fin A.card) :
    (A.filter fun e => rankBefore ord v A e = i.val) = {(indexing ord v A i).val} := by
  ext e; simp only [mem_filter, mem_singleton]; let o := indexing ord v A; constructor
  · rintro ⟨em, rank⟩; let x : A := ⟨e, em⟩
    have eq : o.symm x = i := Fin.ext ((rank_spec ord v A x).symm.trans rank)
    exact congrArg Subtype.val ((o.apply_symm_apply x).symm.trans (congrArg o eq))
  · rintro rfl; refine ⟨(o i).prop, ?_⟩; rw [rank_spec ord v A (o i)]
    exact congrArg Fin.val (o.symm_apply_apply i)

-- A route records one parent edge per non-sink, and a level decreasing by one at
-- each step. We prove below that forgetting these auxiliary levels loses no data.
private def Good (d : V → ℕ) (p : NonSink s → E) :=
  d s = 0 ∧ ∀ v, p v ∈ candidates M d (d v.val - 1) v.val ∧ 0 < d v.val
private lemma prior {d k v e} : e ∈ candidates M d k v ↔ ∃ w, d w = k ∧ M.ends e = s(v, w) := by
  rw [candidates, mem_into]; simp only [mem_filter, mem_univ, true_and]
private lemma target {d p} (h : Good M s d p) (v : NonSink s) :
    ∃ w, M.ends (p v) = s(v.val, w) ∧ d w + 1 = d v.val := by
  obtain ⟨w, eq, b⟩ := (prior M).mp (h.2 v).1; exact ⟨w, b, by have pos := (h.2 v).2; omega⟩

private def offset (c : NonSink s → ℤ) (rec : IsRecurrent M s c) (v : NonSink s) :
    Fin (candidates M (times M s c) (times M s c v.val - 1) v.val).card := by
  let d := times M s c; let k := d v.val - 1; let lo := (into M v.val (high d (d v.val))).card
  have pos := ((time_law M s c rec).2 v).1; have eq : d v.val = k + 1 := by dsimp [d, k]; omega
  have lim := height_interval M s c rec v eq
  refine ⟨(c v - (lo : ℤ)).toNat, ?_⟩; dsimp only at lim
  change (c v - (lo : ℤ)).toNat < (candidates M d k v.val).card
  change ((into M v.val (high d (k + 1))).card : ℤ) ≤ c v ∧
    c v < (into M v.val (high d (k + 1))).card + ((candidates M d k v.val).card : ℤ) at lim
  have lo_eq : (into M v.val (high d (k + 1))).card = lo :=
    congrArg (fun j => (into M v.val (high d j)).card) eq.symm
  rw [lo_eq] at lim
  omega

/-- **Choose a parent edge from a recurrent configuration.** Take the eligible edge
with local rank given by the height offset at the vertex's burning round. Its other
endpoint burned exactly one round earlier.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22), construction of the parent edge `eₓ`. -/
public def parent (ord : V → LinearOrder E) (c) (rec : IsRecurrent M s c) (v : NonSink s) : E :=
  (indexing ord v.val _ (offset M s c rec v)).val
private lemma parent_good (ord : V → LinearOrder E) (c) (rec : IsRecurrent M s c) :
    Good M s (times M s c) (parent M s ord c rec) :=
  ⟨(time_law M s c rec).1, fun v => ⟨(indexing ord v.val _ (offset M s c rec v)).prop,
      ((time_law M s c rec).2 v).1⟩⟩
private def heights (ord : V → LinearOrder E) (d : V → ℕ) (p : NonSink s → E)
    (h : Good M s d p) (v : NonSink s) : ℤ :=
  (into M v.val (high d (d v.val))).card +
    (((indexing ord v.val (candidates M d (d v.val - 1) v.val)).symm ⟨p v, (h.2 v).1⟩).val : ℤ)
private lemma heights_law (ord : V → LinearOrder E) (d p) (h : Good M s d p) :
    Law M s (heights M s ord d p h) d := by
  refine ⟨h.1, fun v => ?_⟩; have pos := (h.2 v).2
  let k := d v.val - 1; have eq : k + 1 = d v.val := by dsimp [k]; omega
  let i := (indexing ord v.val (candidates M d k v.val)).symm ⟨p v, (h.2 v).1⟩
  have sum := high_step M d k v.val; rw [eq] at sum; have lim := i.isLt
  let lo := (into M v.val (high d (d v.val))).card
  change 0 < d v.val ∧ (lo : ℤ) ≤ lo + (i.val : ℤ) ∧
    lo + (i.val : ℤ) < ((into M v.val (high d k)).card : ℤ)
  change (into M v.val (high d k)).card = lo + _ at sum
  exact ⟨pos, by omega, by omega⟩
private lemma recover_height (ord : V → LinearOrder E) (c) (rec : IsRecurrent M s c) :
    heights M s ord (times M s c) _ (parent_good M s ord c rec) = c := by
  funext v; unfold heights parent; rw [Subtype.coe_eta, Equiv.symm_apply_apply]
  unfold offset; dsimp only
  have h := ((time_law M s c rec).2 v).2.1; omega
/-- **Read a proposed height offset.** This lookup returns `none` if the nonnegative
index is out of bounds or the height is below its lower threshold. On a valid burn
schedule the result is always the chosen parent edge.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22), zero-based local indexing. -/
@[expose] public def lookup (ord : V → LinearOrder E) (c : NonSink s → ℤ) (d : V → ℕ)
    (v : NonSink s) : Option E :=
  let A := candidates M d (d v.val - 1) v.val
  let i := c v - ((into M v.val (high d (d v.val))).card : ℤ)
  if h : 0 ≤ i ∧ i.toNat < A.card then some (indexing ord v.val A ⟨i.toNat, h.2⟩).val else none
private lemma lookup_parent (ord : V → LinearOrder E) (c) (rec : IsRecurrent M s c)
    (v : NonSink s) :
    lookup M s ord c (times M s c) v = some (parent M s ord c rec v) := by
  unfold lookup; dsimp only; split
  · rfl
  · rename_i no; exfalso; apply no
    exact ⟨sub_nonneg.mpr ((time_law M s c rec).2 v).2.1, (offset M s c rec v).isLt⟩
private lemma lookup_height (ord : V → LinearOrder E) (d p) (good : Good M s d p) (v : NonSink s) :
    lookup M s ord (heights M s ord d p good) d v = some (p v) := by
  let A := candidates M d (d v.val - 1) v.val
  let idx := (indexing ord v.val A).symm ⟨p v, (good.2 v).1⟩
  have sub : heights M s ord d p good v - ((into M v.val (high d (d v.val))).card : ℤ) =
      (idx.val : ℤ) := by simp [heights, idx, A]
  unfold lookup; dsimp only; simp only [sub, Int.natCast_nonneg, true_and, Int.toNat_natCast]
  rw [dite_eq_left idx.isLt]
  exact congrArg (fun x : A => some x.val)
    ((indexing ord v.val A).apply_symm_apply ⟨p v, (good.2 v).1⟩)
private lemma recover_parent (ord : V → LinearOrder E) (d p) (good : Good M s d p) :
    parent M s ord (heights M s ord d p good) (law_rec M s (heights_law M s ord d p good)) = p := by
  funext v; apply Option.some.inj
  rw [← lookup_parent, law_time M s (heights_law M s ord d p good), lookup_height]

/-- **The spanning subgraph selected by an edge-ID set.** All original vertices are
retained. Adjacency is witnessed by a selected edge; the edge set itself is kept
separately to distinguish different parallel-edge choices.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22), spanning trees of the multigraph. -/
@[expose] public def span (T : Finset E) : SimpleGraph V :=
  fromEdgeSet (↑(T.image M.ends) : Set (Sym2 V))
omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma span_adj {T : Finset E} {u v : V} :
    (span M T).Adj u v ↔ ∃ e ∈ T, M.ends e = s(u, v) := by
  rw [span, fromEdgeSet_adj]; constructor
  · rintro ⟨m, _⟩; exact mem_image.mp m
  · intro h; refine ⟨mem_image.mpr h, ?_⟩; rintro rfl
    obtain ⟨e, _, eq⟩ := h; exact M.loopless e _ eq
omit [Fintype V] [Fintype E] [DecidableEq E] in
private lemma span_edges (T : Finset E) : (span M T).edgeSet = ↑(T.image M.ends) := by
  ext a; induction a using Sym2.inductionOn with | _ u v => exact (span_adj M).trans mem_image.symm

omit [Fintype E] [DecidableEq E] in
/-- **Connectivity and edge count characterize the indexed spanning trees.** The selected
edge IDs form an indexed spanning tree if they span a tree and no two of them have the same
unordered endpoints, so a pair of parallel edges cannot pass as one tree edge; the edge count
in the definition then follows. The vertex count includes the sink even in the singleton case.
Counting selected *labels* makes the criterion valid with parallel edges.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22), spanning trees; this criterion follows from the library's finite tree characterization. -/
public theorem treeSet_iff (T : Finset E) :
    M.IsSpanningTree (↑T : Set E) ↔ (span M T).Connected ∧ T.card + 1 = Fintype.card V := by
  classical
  have span_eq : fromEdgeSet (M.ends '' (↑T : Set E)) = span M T := by rw [span, coe_image]
  rw [IsSpanningTree, span_eq, Set.ncard_coe_finset]
  have cnt : Nat.card (span M T).edgeSet = (T.image M.ends).card := by
    rw [span_edges, Nat.card_eq_fintype_card]; exact Fintype.card_coe _
  constructor
  · rintro ⟨inj, tree, _⟩; have eq := (isTree_iff_connected_and_card.mp tree).2
    rw [cnt, card_image_of_injOn inj, Nat.card_eq_fintype_card] at eq; exact ⟨tree.connected, eq⟩
  · rintro ⟨con, eq⟩; have le := con.card_vert_le_card_edgeSet_add_one
    rw [cnt, Nat.card_eq_fintype_card] at le
    have im := card_image_le (s := T) (f := M.ends)
    have same : (T.image M.ends).card = T.card := by omega
    exact ⟨card_image_iff.mp same, isTree_iff_connected_and_card.mpr
      ⟨con, by rw [cnt, same, Nat.card_eq_fintype_card, eq]⟩, by omega⟩

private def chosen (p : NonSink s → E) := univ.image p
private lemma ends_injective {d p} (h : Good M s d p) : Injective (M.ends ∘ p) := by
  intro v w eq; obtain ⟨a, ea, da⟩ := target M s h v; obtain ⟨b, eb, db⟩ := target M s h w
  change M.ends (p v) = M.ends (p w) at eq; rw [ea, eb] at eq
  rcases Sym2.eq_iff.mp eq with e | e; · exact Subtype.ext e.1
  rw [← e.1] at db; rw [e.2] at da; omega
private lemma chosen_card {d p} (h : Good M s d p) : (chosen s p).card + 1 = Fintype.card V := by
  have inj : Injective p := fun _ _ e => ends_injective M s h (congrArg M.ends e)
  simp only [chosen, card_image_of_injective _ inj, card_univ]
  rw [Fintype.card_subtype_compl]; simp
  have := Fintype.card_pos_iff.mpr (⟨s⟩ : Nonempty V); omega
private lemma route_walk {d p} (good : Good M s d p) (v : V) :
    ∃ w : (span M (chosen s p)).Walk v s, w.length = d v := by
  generalize eq : d v = n
  induction n using Nat.strong_induction_on generalizing v with | ind n ih =>
    by_cases vs : v = s
    · subst v; exact ⟨.nil, by rw [← eq, good.1, Walk.length_nil]⟩
    · let x : NonSink s := ⟨v, vs⟩; obtain ⟨w, e, dep⟩ := target M s good x
      have lt : d w < n := by change d w + 1 = d v at dep; omega
      obtain ⟨q, len⟩ := ih _ lt w rfl
      have adj : (span M (chosen s p)).Adj v w :=
        (span_adj M).mpr ⟨p x, mem_image.mpr ⟨x, mem_univ _, rfl⟩, e⟩
      exact ⟨q.cons adj, by rw [Walk.length_cons, len, dep]; exact eq⟩
private lemma route_tree {d p} (good : Good M s d p) :
    M.IsSpanningTree (↑(chosen s p) : Set E) := by
  have reach (v) : (span M (chosen s p)).Reachable v s := by
    obtain ⟨w, _⟩ := route_walk M s good v; exact w.reachable
  let _ : Nonempty V := ⟨s⟩
  exact (treeSet_iff M _).mpr ⟨⟨fun x y => (reach x).trans (reach y).symm⟩, chosen_card M s good⟩
private lemma lips {d p} (good : Good M s d p) {u v} (edge : (span M (chosen s p)).Adj u v) :
    d u ≤ d v + 1 := by
  obtain ⟨e, m, eq⟩ := (span_adj M).mp edge; obtain ⟨x, _, rfl⟩ := mem_image.mp m
  obtain ⟨w, ends, level⟩ := target M s good x
  rcases Sym2.eq_iff.mp (ends.symm.trans eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
private lemma route_dist {d p} (good : Good M s d p) (v : V) :
    d v = (span M (chosen s p)).dist v s := by
  let H := span M (chosen s p); obtain ⟨q, len⟩ := route_walk M s good v
  have bound {u t : V} (w : H.Walk u t) : d u ≤ d t + w.length := by
    induction w with
    | nil => simp
    | cons edge w ih => have h := lips M s good edge; rw [Walk.length_cons]; omega
  obtain ⟨w, wl⟩ := q.reachable.exists_walk_length_eq_dist; have h := bound w
  rw [good.1, Nat.zero_add, wl] at h; exact le_antisymm h (len ▸ dist_le q)
private lemma candidate_unique {d p} (good : Good M s d p) (v : NonSink s) :
    (chosen s p) ∩ candidates M d (d v.val - 1) v.val = {p v} := by
  ext e; rw [mem_inter, mem_singleton]; constructor
  · rintro ⟨m, priorM⟩; obtain ⟨w, _, rfl⟩ := mem_image.mp m
    obtain ⟨b, db, ends⟩ := (prior M).mp priorM
    obtain ⟨a, ea, da⟩ := target M s good w; have pos := (good.2 v).2
    rcases Sym2.eq_iff.mp (ea.symm.trans ends) with h | h
    · exact congrArg p (Subtype.ext h.1)
    · rw [← h.1] at db; rw [h.2] at da; omega
  · rintro rfl; exact ⟨mem_image.mpr ⟨v, mem_univ _, rfl⟩, (good.2 v).1⟩
private lemma tree_route (T : Finset E) (tree : M.IsSpanningTree (↑T : Set E)) :
    ∃ p, Good M s (fun v => (span M T).dist v s) p ∧ chosen s p = T := by
  let H := span M T; have con := ((treeSet_iff M T).mp tree).1
  have down (v : NonSink s) :
      ∃ e ∈ T, ∃ w, H.dist w s + 1 = H.dist v.val s ∧ M.ends e = s(v.val, w) := by
    obtain ⟨p, _, len⟩ := (con v.val s).exists_path_of_dist
    generalize orig : v.val = x at p len; have ne : x ≠ s := orig ▸ v.prop
    cases p with
    | nil => contradiction
    | @cons x y s adj q =>
      obtain ⟨e, em, ends⟩ := (span_adj M).mp adj
      have low := dist_le q; have hi := adj.reachable.dist_triangle_left s
      rw [dist_eq_one_iff_adj.mpr adj, ← len, Walk.length_cons] at hi
      refine ⟨e, em, y, ?_, ?_⟩
      · change (span M T).dist y s + 1 = (span M T).dist x s; rw [← len, Walk.length_cons]; omega
      simpa [orig] using ends
  choose p mem w dist ends using down
  have good : Good M s (fun v => H.dist v s) p := by
    refine ⟨H.dist_self, fun x => ?_⟩; have h := dist x
    exact ⟨(prior M).mpr ⟨w x, show H.dist (w x) s = H.dist x.val s - 1 by omega, ends x⟩,
      show 0 < H.dist x.val s by omega⟩
  have sub : chosen s p ⊆ T := by intro e em; obtain ⟨x, _, rfl⟩ := mem_image.mp em; exact mem x
  have count := chosen_card M s good; have cnt := ((treeSet_iff M _).mp tree).2
  exact ⟨p, good, eq_of_subset_of_card_le sub (by omega)⟩

/-- **Construct the selected edge-ID set.** At each non-sink take the candidate edges
whose local rank equals the height offset converted to a natural number. On recurrent
input this selects exactly one parent per non-sink and gives a spanning tree. This raw
map does not validate recurrence: a negative offset converts to zero and an out-of-range
rank selects nothing. Use `toTree?` when an invalid configuration must be rejected.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22), Majumdar–Dhar's map `ϕ`. -/
@[expose] public def encode (ord : V → LinearOrder E) (c : NonSink s → ℤ) : Finset E :=
  let d := times M s c
  univ.biUnion fun v : NonSink s =>
    let A := candidates M d (d v.val - 1) v.val
    A.filter fun e => rankBefore ord v.val A e =
      (c v - ((into M v.val (high d (d v.val))).card : ℤ)).toNat
private lemma encode_eq (ord : V → LinearOrder E) (c) (rec : IsRecurrent M s c) :
    encode M s ord c = chosen s (parent M s ord c rec) := by
  unfold encode; dsimp only
  have each (v : NonSink s) := select_rank ord v.val _ (offset M s c rec v)
  let d := times M s c
  change univ.biUnion (fun v : NonSink s => (candidates M d (d v.val - 1) v.val).filter
    (fun e => rankBefore ord v.val _ e = (offset M s c rec v).val)) = _
  dsimp only [d]
  simp_rw [each]; ext e; simp [chosen, parent, eq_comm]

/-- **The parent edges of a recurrent configuration form a spanning tree.** For any
fixed local orders, the selected edge IDs connect all vertices without a cycle, and no
two selected IDs have the same endpoints. This conclusion assumes recurrence; it is not
a test for the validity of an arbitrary input to `encode`.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22). -/
public theorem encode_tree (ord : V → LinearOrder E) (c) (rec : IsRecurrent M s c) :
    M.IsSpanningTree (↑(encode M s ord c) : Set E) := by
  rw [encode_eq M s ord c rec]; exact route_tree M s (parent_good M s ord c rec)

/-- **Burn times equal distances in the output tree.** For a recurrent configuration
and any fixed local orders, the burn time of every vertex equals its distance from
the sink along the selected tree. An ambient shortcut need not shorten the burn time.

Source: Járai, [§4.1, hint to Exercise 4.7, p. 23](https://arxiv.org/pdf/1401.0354v3#page=23), identifies the burn layers with tree distances. -/
public theorem burn_time_eq_dist (ord : V → LinearOrder E) (c) (rec : IsRecurrent M s c) (v : V) :
    times M s c v = (span M (encode M s ord c)).dist s v := by
  rw [encode_eq M s ord c rec, dist_comm (u := s) (v := v)]
  exact route_dist M s (parent_good M s ord c rec) v

/-- **Finite distance balls in the selected tree.** Start at the sink and retain
old vertices while adding neighbors reached by a selected edge. Distances in the
inverse map can therefore be evaluated without a choice of shortest path.

Source: Járai, [§4.1, Exercise 4.7, p. 23](https://arxiv.org/pdf/1401.0354v3#page=23); the finite ball enumeration is derived here. -/
@[expose] public def ball (T : Finset E) : ℕ → Finset V
  | 0 => {s}
  | n + 1 =>
    let A := ball T n
    A ∪ univ.filter fun v => (into M v A ∩ T).Nonempty
private lemma ball_route {d p} (good : Good M s d p) (n : ℕ) (v : V) :
    v ∈ ball M s (chosen s p) n ↔ d v ≤ n := by
  induction n generalizing v with
  | zero =>
    rw [ball, mem_singleton, Nat.le_zero]; constructor; · rintro rfl; exact good.1
    intro zero; by_contra ne; exact (good.2 ⟨v, ne⟩).2.ne' zero
  | succ n ih =>
    rw [ball, mem_union, mem_filter]; simp only [mem_univ, true_and, ih]; constructor
    · rintro (h | ⟨e, em⟩); · omega
      obtain ⟨a, b⟩ := mem_inter.mp em; obtain ⟨u, m, ends⟩ := (mem_into M).mp a
      have := lips M s good ((span_adj M).mpr ⟨e, b, ends⟩); have := (ih u).mp m; omega
    · intro le; by_cases prev : d v ≤ n; · exact Or.inl prev
      have vs : v ≠ s := fun eq => prev (eq ▸ (good.1 ▸ Nat.zero_le n))
      let x : NonSink s := ⟨v, vs⟩; obtain ⟨u, ends, level⟩ := target M s good x
      change d u + 1 = d v at level
      exact Or.inr ⟨p x, mem_inter.mpr ⟨(mem_into M).mpr ⟨u, (ih u).mpr (by omega), ends⟩,
        mem_image_of_mem _ (mem_univ x)⟩⟩

/-- **Compute distance from the sink in a selected tree.** Count the initial balls
which do not contain the vertex. On arbitrary disconnected inputs this routine is
bounded; the equality with graph distance is asserted only for verified trees.

Source: Járai, [§4.1, Exercise 4.7, p. 23](https://arxiv.org/pdf/1401.0354v3#page=23); the bounded implementation is derived here. -/
@[expose] public def depth (T : Finset E) (v : V) :=
  ((range (Fintype.card V)).filter fun k => v ∉ ball M s T k).card
private lemma depth_route {d p} (good : Good M s d p) : depth M s (chosen s p) = d := by
  funext v; have con := ((treeSet_iff M _).mp (route_tree M s good)).1
  obtain ⟨q, path, len⟩ := (con v s).exists_path_of_dist; have bound := path.length_lt
  rw [len, ← route_dist M s good v] at bound
  unfold depth
  rw [show (range (Fintype.card V)).filter (fun k => v ∉ ball M s (chosen s p) k) = range (d v) by
    ext; simp only [mem_filter, mem_range, ball_route M s good]; omega, card_range]

/-- **The distance code agrees with Mathlib on spanning trees.** The selected set
itself suffices: neither an orientation nor a certificate giving its depths is needed.

Source: Járai, [§4.1, Exercise 4.7, p. 23](https://arxiv.org/pdf/1401.0354v3#page=23). -/
public theorem depth_eq_dist {T : Finset E} (tree : M.IsSpanningTree (↑T : Set E)) (v : V) :
    depth M s T v = (span M T).dist s v := by
  obtain ⟨p, good, eq⟩ := tree_route M s T tree; have h := congrFun (depth_route M s good) v
  rw [eq] at h; exact h.trans (span M T).dist_comm

/-- **Inverse height from a spanning tree.** At a non-sink, count ambient edge IDs to
its own or deeper tree-distance levels and add the rank of its selected parent among
all ambient candidates at the previous level, using this vertex’s order. On an arbitrary
edge set, the raw formula sums the ranks of all selected candidates; it does not check
for a unique parent. Use `fromTree?` to reject non-trees.

Source: Járai, [§4.1, pp. 22–23](https://arxiv.org/pdf/1401.0354v3#page=22), gives the forward rank rule; Exercise 4.7 asks for the inverse and hints at the tree distances. The explicit formula is verified here. -/
@[expose] public def decode (ord : V → LinearOrder E) (T : Finset E) (v : NonSink s) : ℤ :=
  let d := depth M s T; let A := candidates M d (d v.val - 1) v.val
  (into M v.val (high d (d v.val))).card +
    ∑ e : A, if e.val ∈ T then (rankBefore ord v.val A e.val : ℤ) else 0
private lemma decode_chosen (ord : V → LinearOrder E) {d p} (good : Good M s d p) :
    decode M s ord (chosen s p) = heights M s ord d p good := by
  funext v; unfold decode; dsimp only; rw [depth_route M s good]
  let A := candidates M d (d v.val - 1) v.val; let j : A := ⟨p v, (good.2 v).1⟩
  have iff (e : A) : e.val ∈ chosen s p ↔ e = j := by
    have h := Finset.ext_iff.mp (candidate_unique M s good v) e.val
    simpa only [mem_inter, e.prop, and_true, mem_singleton, Subtype.ext_iff, j, A] using h
  simp only [heights, iff, Finset.sum_ite_eq', mem_univ, ite_true]; rw [rank_spec ord v.val A j]

/-- **Decoding is a left inverse on recurrent configurations.** In the produced
tree, the preceding-level parent candidates and their local order recover each
height offset exactly, not merely up to chip-firing equivalence.

Source: Járai, [§4.1, Exercise 4.3 and Corollary 4.4, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22). -/
public theorem decode_encode (ord : V → LinearOrder E) (c) (rec : IsRecurrent M s c) :
    decode M s ord (encode M s ord c) = c := by
  rw [encode_eq M s ord c rec, decode_chosen M s ord (parent_good M s ord c rec)]
  exact recover_height M s ord c rec

/-- **Every tree decodes to a recurrent configuration and burns back to itself.**
The height interval enforces the tree-distance layers under simultaneous burning, and
the same ordered index selects exactly the original edge at each non-sink vertex.

Source: Járai, [§4.1, Corollary 4.4 and Exercise 4.7, pp. 22–23](https://arxiv.org/pdf/1401.0354v3#page=23); the inverse is proved directly. -/
public theorem encode_decode (ord : V → LinearOrder E) {T : Finset E}
    (tree : M.IsSpanningTree (↑T : Set E)) :
    IsRecurrent M s (decode M s ord T) ∧ encode M s ord (decode M s ord T) = T := by
  obtain ⟨p, h, eq⟩ := tree_route M s T tree
  have dec := decode_chosen (M := M) (s := s) ord h; rw [eq] at dec; rw [dec]
  have recurrent := law_rec M s (heights_law M s ord _ _ h)
  exact ⟨recurrent, by rw [encode_eq M s ord _ recurrent, recover_parent M s ord _ _ h, eq]⟩

/-- **Majumdar–Dhar burning bijection.** In a finite loopless multigraph with a fixed
sink and fixed local orders on edge IDs, stable integer configurations without a
forbidden nonempty set correspond bijectively to edge-identified spanning trees. Parallel
edges remain distinct choices. On a disconnected graph both types are empty. The maps
are inverse directly, without using equality of their cardinalities.

Source: S. N. Majumdar and D. Dhar, *Equivalence between the Abelian sandpile model and the q → 0 limit of the Potts model* (1992) (not read; unverified); Antal A. Járai, [*Sandpile models*, §4.1, Corollary 4.4 and Exercise 4.7, pp. 22–23](https://arxiv.org/pdf/1401.0354v3#page=22). -/
public def burningEquiv (ord : V → LinearOrder E) :
    {c : NonSink s → ℤ // IsRecurrent M s c} ≃
      {T : Finset E // M.IsSpanningTree (↑T : Set E)} where
  toFun c := ⟨encode M s ord c.val, encode_tree M s ord c.val c.prop⟩
  invFun T := ⟨decode M s ord T.val, (encode_decode M s ord T.prop).1⟩
  left_inv c := Subtype.ext (decode_encode M s ord c.val c.prop)
  right_inv T := Subtype.ext (encode_decode M s ord T.prop).2

/-- **Finite recurrence check.** Verify stability as well as exhaustion of the
burning rounds. A stable forbidden configuration and an unstable configuration
which happens to burn are both rejected.

Source: Járai, [§4.1, pp. 21–23, Exercise 4.5](https://arxiv.org/pdf/1401.0354v3#page=23). -/
@[expose] public def checkConfig (c : NonSink s → ℤ) :=
  decide ((∀ v : NonSink s, c v < ((into M v.val univ).card : ℤ)) ∧
    remaining M s c (Fintype.card V) = ∅)

/-- **Correctness of the finite recurrence check.** Its accepted inputs are exactly
the library's recurrent heights on the non-sink vertices.

Source: Járai, [§4.1, Exercise 4.5, p. 23](https://arxiv.org/pdf/1401.0354v3#page=23); finite implementation derived here. -/
public theorem checkConfig_iff (c : NonSink s → ℤ) :
    checkConfig M s c = true ↔ IsRecurrent M s c := by
  simp only [checkConfig, decide_eq_true_eq, recurrent_iff, into_full, Sandpile.isStable_iff]

/-- **Finite tree check on edge IDs.** After growing the sink ball through the
selected edges, require all vertices reached and exactly one fewer edge than vertices.
Thus a choice containing two parallel copies cannot pass as a single edge.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22); the finite tree check is derived here. -/
@[expose] public def checkTree (T : Finset E) :=
  decide (ball M s T (Fintype.card V) = univ ∧ T.card + 1 = Fintype.card V)

/-- **Correctness of the finite tree check.** The accepted sets are precisely the
edge-labeled spanning trees, including the empty tree on a singleton vertex set.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22); finite validation derived here. -/
public theorem checkTree_iff (T : Finset E) :
    checkTree M s T = true ↔ M.IsSpanningTree (↑T : Set E) := by
  rw [checkTree, decide_eq_true_eq]; constructor
  · rintro ⟨full, count⟩; apply (treeSet_iff M T).mpr
    have reached (n : ℕ) (v : V) (m : v ∈ ball M s T n) : (span M T).Reachable v s := by
      induction n generalizing v with
      | zero => obtain rfl := mem_singleton.mp m; exact .refl _
      | succ n ih =>
        rcases mem_union.mp m with old | m; · exact ih _ old
        obtain ⟨e, edge⟩ := (mem_filter.mp m).2
        obtain ⟨u, m, ends⟩ := (mem_into M).mp (mem_inter.mp edge).1
        exact ((span_adj M).mpr ⟨e, (mem_inter.mp edge).2, ends⟩).reachable.trans (ih u m)
    have all (v : V) := reached (Fintype.card V) v (full ▸ mem_univ v); let _ : Nonempty V := ⟨s⟩
    exact ⟨⟨fun u v => (all u).trans (all v).symm⟩, count⟩
  · intro tree; refine ⟨?_, ((treeSet_iff M _).mp tree).2⟩
    obtain ⟨p, good, eq⟩ := tree_route M s T tree
    apply eq_univ_of_forall; intro v; rw [← eq, ball_route M s good]
    obtain ⟨q, path, len⟩ := (((treeSet_iff M _).mp tree).1 v s).exists_path_of_dist
    exact len ▸ path.length_lt.le

/-- **Checked encoding.** Return the actual selected tree on a recurrent input;
otherwise return `none`. This wrapper does not silently interpret invalid heights
as a partial set of parent edges.

Source: Járai, [§4.1, pp. 21–22](https://arxiv.org/pdf/1401.0354v3#page=22); the checked interface is derived here. -/
@[expose] public def toTree? (ord : V → LinearOrder E) (c : NonSink s → ℤ) : Option (Finset E) :=
  if checkConfig M s c then some (encode M s ord c) else none

/-- **Checked decoding.** Verify the tree on labeled edges before reading its
vertex distances and parent ranks; return `none` on a disconnected or cyclic input.

Source: Járai, [§4.1, Exercise 4.7, p. 23](https://arxiv.org/pdf/1401.0354v3#page=23); the checked interface is derived here. -/
@[expose] public def fromTree? (ord : V → LinearOrder E) (T : Finset E) : Option (NonSink s → ℤ) :=
  if checkTree M s T then some (decode M s ord T) else none

/-- **The checked routines are mutual inverses on successful pairs.** Equality
to `some` on either side certifies both that the heights are recurrent and that the
edge set is a spanning tree. Arbitrary invalid inputs cannot pass just by agreeing
with an unchecked formula.

Source: Járai, [§4.1, Corollary 4.4 and Exercise 4.7, pp. 22–23](https://arxiv.org/pdf/1401.0354v3#page=23); checked round trips derived here. -/
public theorem round_trip (ord : V → LinearOrder E) (c : NonSink s → ℤ) (T : Finset E) :
    toTree? M s ord c = some T ↔ fromTree? M s ord T = some c := by
  constructor
  · intro h; unfold toTree? at h; split at h <;> rename_i cond
    · obtain rfl := Option.some.inj h; have hc := (checkConfig_iff M s c).mp cond
      simp [fromTree?, (checkTree_iff M s _).mpr (encode_tree M s ord c hc),
        decode_encode M s ord c hc]
    · contradiction
  · intro h; unfold fromTree? at h; split at h <;> rename_i cond
    · obtain rfl := Option.some.inj h
      obtain ⟨hc, eq⟩ := encode_decode M s ord ((checkTree_iff M s T).mp cond)
      simp [toTree?, (checkConfig_iff M s _).mpr hc, eq]
    · contradiction

/-- **Count recurrent configurations by labeled spanning trees.** This count is a
consequence of mutually inverse maps, not an input to the proof. It therefore does
not depend on the local edge orders chosen to exhibit the bijection.

Source: Járai, [§4.1, Corollary 4.4, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22). -/
public theorem card_recurrent : Nat.card {c : NonSink s → ℤ // IsRecurrent M s c} =
    (univ.powerset.filter fun T => checkTree M s T).card := by
  classical
  let ord (_ : V) := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  let S := univ.powerset.filter fun T => checkTree M s T
  let e : {T : Finset E // M.IsSpanningTree (↑T : Set E)} ≃ S := Equiv.subtypeEquivRight fun T => by
    simp only [S, mem_filter, mem_powerset, subset_univ, true_and]; exact (checkTree_iff M s T).symm
  exact (Nat.card_congr ((burningEquiv M s ord).trans e)).trans
    (Nat.card_eq_fintype_card.trans (Fintype.card_coe S))

private lemma fixed_next (c : NonSink s → ℤ) {n : ℕ}
    (h : remaining M s c (n + 1) = remaining M s c n) :
    remaining M s c (n + 2) = remaining M s c (n + 1) := by
  change (remaining M s c (n + 1)).filter _ = (remaining M s c n).filter _
  rw [h]
private lemma fixed_end (c : NonSink s → ℤ) :
    remaining M s c (Fintype.card V + 1) = remaining M s c (Fintype.card V) := by
  have strict (n : ℕ) (ne : remaining M s c (n + 1) ≠ remaining M s c n) :
    (remaining M s c n).card + n ≤ Fintype.card V := by
    induction n with
    | zero => simp [remaining]
    | succ n ih =>
      have old := fun e => ne (fixed_next M s c e)
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨rem_sub M s c n, old⟩)
      have := ih old; omega
  by_contra ne; have le := strict _ ne
  have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨rem_sub M s c _, ne⟩); omega

/-- **A stalled burn supplies a forbidden set.** For any integer input, if vertices
remain at the vertex-count bound, those non-sinks form a forbidden subconfiguration.
An unstable input can instead burn to exhaustion and still fail the recurrence check;
the theorem does not promise a residual witness for that kind of rejection.

Source: Járai, [§4.1, p. 21, the stopping condition](https://arxiv.org/pdf/1401.0354v3#page=21). -/
public theorem residual_forbidden (c : NonSink s → ℤ)
    (non : (remaining M s c (Fintype.card V)).Nonempty) :
    IsForbidden M s c (univ.filter fun v : NonSink s => v.val ∈ remaining M s c (Fintype.card V)) :=
    by
  let A := remaining M s c (Fintype.card V); let B := univ.filter fun v : NonSink s => v.val ∈ A
  have fixed := fixed_end M s c
  have ns : s ∉ A := by change s ∉ remaining M s c _; rw [← fixed]; exact sink_out M s c _
  have im : B.image Subtype.val = A := by
    ext v; constructor
    · intro m; obtain ⟨x, h, rfl⟩ := mem_image.mp m; exact (mem_filter.mp h).2
    · intro m; exact mem_image.mpr ⟨⟨v, fun h => ns (h ▸ m)⟩, mem_filter.mpr ⟨mem_univ _, m⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨v, m⟩ := non; exact ⟨⟨v, fun h => ns (h ▸ m)⟩, mem_filter.mpr ⟨mem_univ _, m⟩⟩
  · intro v m
    have next : v.val ∈ remaining M s c (Fintype.card V + 1) := fixed ▸ (mem_filter.mp m).2
    change c v < (M.degreeWithin s B v : ℤ); rw [← into_non M s B v, im]
    exact ((rem_non M s c _ v).mp next).2

/-- **Image of a recurrent input under the equivalence.** The tree set in the
bijection is precisely the executable output from the local-rank parent rule.

Source: Járai, [§4.1, p. 22](https://arxiv.org/pdf/1401.0354v3#page=22). -/
public theorem burningEquiv_apply (ord : V → LinearOrder E)
    (c : {c : NonSink s → ℤ // IsRecurrent M s c}) :
    (burningEquiv M s ord c).val = encode M s ord c.val := by rw [burningEquiv]; rfl

/-- **Inverse of a selected tree under the equivalence.** Its heights are the
computable tree-distance and parent-rank formula at every non-sink vertex.

Source: Járai, [§4.1, Exercise 4.7, p. 23](https://arxiv.org/pdf/1401.0354v3#page=23). -/
public theorem burningEquiv_symm_apply (ord : V → LinearOrder E)
    (T : {T : Finset E // M.IsSpanningTree (↑T : Set E)}) :
    ((burningEquiv M s ord).symm T).val = decode M s ord T.val := by rw [burningEquiv]; rfl

end SimpleGraph.EdgeIndexedMultigraph.Burning
