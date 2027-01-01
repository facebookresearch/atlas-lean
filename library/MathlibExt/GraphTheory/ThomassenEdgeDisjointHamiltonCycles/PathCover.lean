/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCycles.Reservations
import MathlibExt.Combinatorics.Digraph.GallaiMilgram

/-!
# A path cover with prescribed and ordinary endpoints

Use Gallai–Milgram in the graph of remaining arcs. Each independent set is small
because each vertex loses only a bounded number of incident arcs. Add the connectors
and apply the repair theorem, protecting all terminals and all locked pairs.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.TournamentPaths

open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
open Finset List

variable {V : Type*} {R : V → V → Prop} {C : List (List V)} {n k r d H D : ℕ}

/-- The relation `F` has at most `D` neighbors at each vertex, counting both directions. -/
def Sparse (F : V → V → Prop) (D : ℕ) : Prop :=
  ∀ x, ∃ N : Finset V, N.card ≤ D ∧ ∀ y, F x y ∨ F y x → y ∈ N

/-- Delete the arcs in `F` from `T`. -/
def free (T F : V → V → Prop) (x y : V) : Prop := T x y ∧ ¬ F x y

/-- A vertex occurs in the flattened cover whenever it is one of the starts. -/
private theorem start_mem {x : V} (hx : x ∈ starts C) : x ∈ C.flatten := by
  obtain ⟨l, hl, he⟩ := mem_filterMap.mp hx
  exact mem_flatten.mpr ⟨l, hl, mem_of_head? he⟩

/-- A vertex occurs in the flattened cover whenever it is one of the ends. -/
private theorem end_mem {x : V} (hx : x ∈ ends C) : x ∈ C.flatten := by
  obtain ⟨l, hl, he⟩ := mem_filterMap.mp hx
  exact mem_flatten.mpr ⟨l, hl, mem_of_getLast? he⟩

/-- The starts of a family of vertex-disjoint simple lists are distinct. -/
theorem starts_nodup (h : C.flatten.Nodup) : (starts C).Nodup := by
  induction C with
  | nil => simp [starts]
  | cons l C ih =>
    rw [flatten_cons] at h
    rw [starts, filterMap_cons]
    cases he : l.head? with
    | none => exact ih h.of_append_right
    | some x => exact nodup_cons.mpr ⟨fun hx => h.disjoint (mem_of_head? he) (start_mem hx),
        ih h.of_append_right⟩

/-- The ends of a family of vertex-disjoint simple lists are distinct. -/
theorem ends_nodup (h : C.flatten.Nodup) : (ends C).Nodup := by
  induction C with
  | nil => simp [ends]
  | cons l C ih =>
    rw [flatten_cons] at h
    rw [ends, filterMap_cons]
    cases he : l.getLast? with
    | none => exact ih h.of_append_right
    | some x => exact nodup_cons.mpr ⟨fun hx => h.disjoint (mem_of_getLast? he) (end_mem hx),
        ih h.of_append_right⟩

/-- A family of nonempty chains has one start and one end for each member. -/
theorem endpoint_lengths (h : Chains R C) :
    (starts C).length = C.length ∧ (ends C).length = C.length := by
  induction C with
  | nil => simp [starts, ends]
  | cons l C ih =>
    obtain ⟨hs, ht⟩ := ih fun l hl => h _ (mem_cons_of_mem _ hl)
    have hn := (h _ mem_cons_self).1
    unfold starts at hs ⊢
    unfold ends at ht ⊢
    simp only [filterMap_cons, head?_eq_some_head hn, getLast?_eq_some_getLast hn,
      length_cons, hs, ht, and_self]

variable {T F : Fin n → Fin n → Prop}

/-- After deleting a relation of incidence at most `D` from a tournament, each vertex
subset has a cover by at most `D + 1` disjoint simple nonempty paths. This uses
`Digraph.exists_pathCover_independent_representatives`. -/
theorem cover (ht : IsTournament T) (hf : Sparse F D) (S : Finset (Fin n)) :
    ∃ C, Chains (free T F) C ∧ C.flatten.Nodup ∧ (∀ v, v ∈ C.flatten ↔ v ∈ S) ∧
      C.length ≤ D + 1 := by
  classical
  let G : Digraph ↥S := ⟨fun u v => free T F u.val v.val⟩
  obtain ⟨P, hp, f, hv, hi⟩ := G.exists_pathCover_independent_representatives
  have dis {i j : ↥P} (e : i ≠ j) := hp.2.1 _ i.property _ j.property (fun h => e (Subtype.ext h))
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    exact Finset.disjoint_left.mp (dis ne) (hv i) (e ▸ hv j)
  have bound : P.card ≤ D + 1 := by
    by_cases h : P.Nonempty
    · obtain ⟨s, hs⟩ := h
      let i : ↥P := ⟨s, hs⟩
      obtain ⟨N, hN, hF⟩ := hf (f i).val
      let g := fun j : ↥P => (f j).val
      have sub : univ.image g ⊆ insert (g i) N := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        by_cases e : g i = g j
        · exact mem_insert.mpr (Or.inl e.symm)
        have ne : f i ≠ f j := fun h => e (congrArg Subtype.val h)
        have no := G.toSimpleGraphInclusive.isIndepSet_iff.mp hi (Set.mem_range_self i)
          (Set.mem_range_self j) ne
        apply Finset.mem_insert_of_mem
        apply hF
        by_contra miss
        have hT := ht.2 _ _ e
        by_cases h : T (g i) (g j)
        · exact no ⟨ne, Or.inl ⟨h, fun m => miss (Or.inl m)⟩⟩
        · exact no ⟨ne, Or.inr ⟨of_not_not fun h' => h (hT.mpr h'),
            fun m => miss (Or.inr m)⟩⟩
      have he : Function.Injective g := fun _ _ h => inj (Subtype.ext h)
      have hn := (card_le_card sub).trans (card_insert_le _ _)
      rw [card_image_of_injective _ he, card_univ, Fintype.card_coe] at hn
      omega
    · simp [not_nonempty_iff_eq_empty.mp h]
  choose l hn hc hne he using fun i : ↥P => (hp.1 _ i.property).1
  let L (i : ↥P) := (l i).map Subtype.val
  let I := (univ : Finset ↥P).toList
  have mem (i : ↥P) (v : ↥S) : v ∈ l i ↔ v ∈ i.val := by
    conv_rhs => rw [← he i]
    simp only [List.mem_toFinset]
  refine ⟨I.map L, ?_, ?_, ?_, by simpa [I] using bound⟩
  · intro p h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact ⟨fun e => hne i (List.map_eq_nil_iff.mp e), (isChain_map _).mpr (hc i)⟩
  · rw [← flatMap_def]
    refine nodup_flatMap.mpr ⟨fun i _ => (hn i).map Subtype.val_injective,
      (nodup_toList _).pairwise_of_forall_ne ?_⟩
    intro i _ j _ ne x hx hx'
    obtain ⟨v, h, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w, h', e⟩ := List.mem_map.mp hx'
    have eq : w = v := Subtype.ext e
    exact Finset.disjoint_left.mp (dis ne) ((mem _ _).mp h) (eq ▸ (mem _ _).mp h')
  · intro v
    rw [← flatMap_def, List.mem_flatMap]
    constructor
    · rintro ⟨_, _, h⟩
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      exact x.property
    · intro h
      obtain ⟨s, hs, hv⟩ := hp.2.2 ⟨v, h⟩
      exact ⟨⟨s, hs⟩, by simp [I], List.mem_map.mpr ⟨⟨v, h⟩, (mem _ _).mpr hv, rfl⟩⟩

private theorem split_chain (h : Chains R C) (hl : C.length < C.flatten.length) :
    ∃ E, Chains R E ∧ E.flatten = C.flatten ∧ E.length = C.length + 1 := by
  induction C with
  | nil => simp at hl
  | cons l C ih =>
    have h' : Chains R C := fun q hq => h _ (mem_cons_of_mem _ hq)
    obtain ⟨hn, hc⟩ := h l mem_cons_self
    obtain ⟨x, t, rfl⟩ := exists_cons_of_ne_nil hn
    by_cases ht : t = []
    · subst t
      obtain ⟨E, he, hf, hl⟩ := ih h' (by simpa using hl)
      refine ⟨[x] :: E, ?_, by simp [hf], by simp [hl]⟩
      intro q hq
      rcases mem_cons.mp hq with rfl | hq
      · exact ⟨hn, hc⟩
      · exact he _ hq
    · refine ⟨[x] :: t :: C, ?_, by simp, rfl⟩
      intro q hq
      rcases mem_cons.mp hq with rfl | hq
      · exact ⟨cons_ne_nil _ _, .singleton _⟩
      rcases mem_cons.mp hq with rfl | hq
      · exact ⟨ht, hc.tail⟩
      · exact h' _ hq

/-- A cover by nonempty directed chains can be split into any number of chains from
its original size to its number of vertices with multiplicity, without changing the
flattened list. -/
theorem split_cover (h : Chains R C) {m : ℕ} (lo : C.length ≤ m) (hi : m ≤ C.flatten.length) :
    ∃ E, Chains R E ∧ E.flatten = C.flatten ∧ E.length = m := by
  induction m, lo using Nat.le_induction with
  | base => exact ⟨C, h, rfl, rfl⟩
  | succ m _ ih =>
    obtain ⟨E, he, hf, hl⟩ := ih (by omega)
    obtain ⟨D, hd, hg, hm⟩ := split_chain he (by rw [hl, hf]; omega)
    exact ⟨D, hd, hg.trans hf, by omega⟩

variable {A : Fans T k r d H}

namespace Reservations

variable (B : Reservations A) (j : Fin k)

/-- The connector paths in round `j`, in index order. -/
def paths : List (List (Fin n)) := (List.finRange r).map (B.path j)

/-- Terminals and locked pair vertices in round `j`, together with the omitted bodies. -/
private def protectedSet : Finset (Fin n) :=
  (univ.biUnion fun i => (A.arm j i).full.toFinset) ∪
    ((A.bodies j).biUnion fun v => {B.x j v, B.y j v})

/-- The arcs needed by one round: those on the connectors, those on the oriented arms,
and both arcs of each alternative through a body vertex. -/
def needs (u v : Fin n) : Prop :=
  Uses (B.paths j) u v ∨
  (∃ i, [u, v] <:+: (A.arm j (false, i)).full) ∨
  (∃ i, [v, u] <:+: (A.arm j (true, i)).full) ∨
  (∃ w ∈ A.bodies j, (u = B.x j w ∧ v = w) ∨ (u = w ∧ v = B.y j w))

/-- The terminal set at one end of the connectors of a round. -/
def tips (A : Fans T k r d H) (j : Fin k) (b : Bool) : Finset (Fin n) :=
  univ.image fun i => (A.arm j (b, i)).tip

/-- There are `r` distinct terminals on either side. -/
theorem tips_card (A : Fans T k r d H) (j : Fin k) (b : Bool) : (tips A j b).card = r := by
  rw [tips, card_image_of_injective, card_fin]
  exact fun i i' e => (Prod.mk.inj (A.tip_eq e).2).2

/-- The vertex set to cover before incorporating the arms and fillers. -/
def core : Finset (Fin n) := univ \ (A.bodies j ∪ B.fill)

/-- A repaired cover consists of at most `r + 4 * (D + 1)` nonempty chains of free arcs.
It has the terminals at the designated ends, no exceptional ordinary endpoints and all
the locked arcs of the round, and covers the core exactly once. -/
structure Repaired (F : Fin n → Fin n → Prop) (D : ℕ) (C : List (List (Fin n))) : Prop where
  chain : Chains (free T F) C
  simple : C.flatten.Nodup
  mem : ∀ v, v ∈ C.flatten ↔ v ∈ B.core j
  locks : ∀ v ∈ A.bodies j, Uses C (B.x j v) (B.y j v)
  count : C.length ≤ r + 4 * (D + 1)
  heads : ∀ v, v ∈ tips A j false → v ∈ starts C
  tails : ∀ v, v ∈ tips A j true → v ∈ ends C
  inGood : ∀ v ∈ starts C, v ∉ tips A j false → v ∉ A.bad true
  outGood : ∀ v ∈ ends C, v ∉ tips A j true → v ∉ A.bad false

private theorem base_cover (ht : IsTournament T) (hf : Sparse F D)
    (ha : ∀ x y, B.needs j x y → ¬ F x y) :
    ∃ C, Chains (free T F) C ∧ C.flatten.Nodup ∧ (∀ v, v ∈ C.flatten ↔ v ∈ B.core j) ∧
      (∀ v ∈ A.bodies j, Uses C (B.x j v) (B.y j v)) ∧ C.length ≤ r + (D + 1) ∧
      (∀ v, v ∈ B.protectedSet j → (v ∈ starts C ↔ v ∈ tips A j false)) ∧
      (∀ v, v ∈ B.protectedSet j → (v ∈ ends C ↔ v ∈ tips A j true)) := by
  let L := B.paths j
  have hm (l) : l ∈ L ↔ ∃ i, B.path j i = l := by simp [L, paths]
  have hc : Chains (free T F) L := by
    intro l h
    obtain ⟨i, rfl⟩ := (hm _).mp h
    have hh := B.head j i
    refine ⟨?_, ?_⟩
    · intro e
      rw [e] at hh
      cases hh
    refine isChain_iff_forall_rel_of_append_cons_cons.mpr ?_
    intro x y p q e
    refine ⟨isChain_iff_forall_rel_of_append_cons_cons.mp (B.chain j i) e, ha _ _ ?_⟩
    exact Or.inl ⟨_, h, p, q, by simp [e]⟩
  have hn : L.flatten.Nodup := by
    change ((finRange r).flatMap (B.path j)).Nodup
    refine nodup_flatMap.mpr ⟨fun i _ => B.simple j i,
      (nodup_finRange _).pairwise_of_forall_ne ?_⟩
    intro i _ i' _ ne x hx hx'
    exact ne (B.unique _ _ _ _ _ hx hx').2
  have sub (x) (hx : x ∈ L.flatten) : x ∈ B.core j := by
    obtain ⟨l, hl, h⟩ := mem_flatten.mp hx
    obtain ⟨i, rfl⟩ := (hm _).mp hl
    obtain ⟨h₁, h₂⟩ := B.avoid _ _ _ h
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => (Finset.mem_union.mp h).elim (h₂ j) h₁⟩
  have locks (v) (hv : v ∈ A.bodies j) : Uses L (B.x j v) (B.y j v) := by
    obtain ⟨i, h⟩ := B.pair _ _ hv
    exact ⟨_, (hm _).mpr ⟨i, rfl⟩, h⟩
  obtain ⟨Q, hq, hqn, hmem, hlen⟩ := cover ht hf (B.core j \ L.flatten.toFinset)
  have avoid {x} (hx : x ∈ Q.flatten) : x ∉ L.flatten :=
    fun h => (mem_sdiff.mp ((hmem x).mp hx)).2 (mem_toFinset.mpr h)
  have safe {x} (hx : x ∈ Q.flatten) (hu : x ∈ B.protectedSet j) : False := by
    rcases Finset.mem_union.mp hu with h | h
    · obtain ⟨⟨b, i⟩, _, hi⟩ := mem_biUnion.mp h
      rcases mem_append.mp (mem_toFinset.mp hi) with h | h
      · exact (mem_sdiff.mp (mem_sdiff.mp ((hmem x).mp hx)).1).2
          (mem_union_left _ (A.mem_bodies.mpr ⟨_, h⟩))
      obtain rfl := List.mem_singleton.mp h
      refine avoid hx (mem_flatten.mpr ⟨_, (hm _).mpr ⟨i, rfl⟩, ?_⟩)
      cases b
      · exact mem_of_head? (B.head j i)
      · exact mem_of_getLast? (B.last j i)
    · obtain ⟨v, hv, he⟩ := mem_biUnion.mp h
      obtain ⟨l, hl, hh⟩ := locks _ hv
      exact avoid hx (mem_flatten.mpr ⟨_, hl, hh.subset (by simpa using he)⟩)
  refine ⟨L ++ Q, ?_, ?_, ?_, ?_, by simpa [L, paths] using hlen, ?_, ?_⟩
  · exact fun l hl => (mem_append.mp hl).elim (hc l) (hq l)
  · rw [flatten_append]
    exact hn.append hqn fun _ h h' => avoid h' h
  · intro v
    rw [flatten_append, mem_append, hmem, mem_sdiff, mem_toFinset]
    exact ⟨fun h => h.elim (sub _) And.left, fun h => or_iff_not_imp_left.mpr fun e => ⟨h, e⟩⟩
  · intro v hv
    obtain ⟨l, hl, he⟩ := locks _ hv
    exact ⟨l, mem_append_left _ hl, he⟩
  · intro v hv
    have hQ : v ∉ Q.filterMap head? := fun h => safe (start_mem h) hv
    rw [starts, filterMap_append, mem_append, or_iff_left hQ]
    simp only [List.mem_filterMap, hm, tips, Finset.mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, h⟩
      exact ⟨i, Option.some.inj ((B.head _ _).symm.trans h)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, B.head _ _⟩
  · intro v hv
    have hQ : v ∉ Q.filterMap getLast? := fun h => safe (end_mem h) hv
    rw [ends, filterMap_append, mem_append, or_iff_left hQ]
    simp only [List.mem_filterMap, hm, tips, Finset.mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, h⟩
      exact ⟨i, Option.some.inj ((B.last _ _).symm.trans h)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, B.last _ _⟩

private theorem supply_for (hf : Sparse F D) (hs : k * (2 * r) * (d + 1) ≤ H)
    (hr : 2 * r ≤ H) (hD : D + 1 ≤ r) {C : List (List (Fin n))}
    (hm : ∀ v, v ∈ C.flatten ↔ v ∈ B.core j) (b : Bool) :
    Supply (flip (orient (free T F) b)) C (A.bad b \ B.protectedSet j)
      (2 * (r + 4 * (D + 1)) +
        3 * ((B.protectedSet j).card + (A.bad b \ B.protectedSet j).card)) := by
  intro v hv
  have sub : A.bodies j ⊆ A.allArms := by
    intro x h
    obtain ⟨i, hi⟩ := A.mem_bodies.mp h
    exact A.mem_all (A.body_full hi)
  have hv' : v ∉ A.seeds := by
    intro h
    obtain ⟨i, hi⟩ := A.mem_bodies.mp (A.seed_body j h)
    exact (mem_sdiff.mp hv).2 (mem_union_left _ (mem_biUnion.mpr
      ⟨i, mem_univ _, mem_toFinset.mpr (A.body_full hi)⟩))
  have h₁ := A.all_card.trans hs
  have h₂ := (card_le_card sub).trans h₁
  have hu : (B.protectedSet j).card ≤ 3 * H := by
    let S := univ.biUnion fun i => (A.arm j i).full.toFinset
    have hS : S ⊆ A.allArms := by
      intro x h
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact A.mem_all (j := j) (i := i) (mem_toFinset.mp hi)
    have he := card_biUnion_le_card_mul (A.bodies j) (fun w => {B.x j w, B.y j w}) 2
      (fun w _ => (card_insert_le _ _).trans (by simp))
    have := (card_le_card hS).trans h₁
    exact (card_union_le S _).trans (by omega)
  obtain ⟨N, hn, he⟩ := A.many b v hv'
  obtain ⟨P, hp, hf⟩ := hf v
  refine ⟨N \ (P ∪ (A.bodies j ∪ B.fill)), ?_, ?_⟩
  · have h₃ := card_union_le P (A.bodies j ∪ B.fill)
    have h₄ := card_union_le (A.bodies j) B.fill
    have h₅ := B.size
    have h₆ := card_le_card (sdiff_subset : A.bad b \ B.protectedSet j ⊆ A.bad b)
    exact lt_of_lt_of_le (by omega) (le_card_sdiff _ _)
  · intro x hx
    obtain ⟨h, h'⟩ := mem_sdiff.mp hx
    refine ⟨(hm _).mpr (mem_sdiff.mpr ⟨mem_univ _, fun e => h' (mem_union_right _ e)⟩), ?_⟩
    have no (e : F v x ∨ F x v) := h' (mem_union_left _ (hf x e))
    cases b
    · exact ⟨he x h, fun e => no (Or.inl e)⟩
    · exact ⟨he x h, fun e => no (Or.inr e)⟩

/-- If `k * (2 * r) * (d + 1) ≤ H`, `2 * r ≤ H` and `D + 1 ≤ r`,
any forbidden relation of incidence at most `D` missing this round's reserved arcs
leaves a repaired cover in the tournament. -/
theorem repaired_cover (ht : IsTournament T) (hf : Sparse F D)
    (ha : ∀ x y, B.needs j x y → ¬ F x y) (hs : k * (2 * r) * (d + 1) ≤ H)
    (hr : 2 * r ≤ H) (hD : D + 1 ≤ r) : ∃ C, B.Repaired j F D C := by
  obtain ⟨C, hc, hn, hm, hl, hlen, h₁, h₂⟩ := B.base_cover j ht hf ha
  let U := B.protectedSet j
  have hu {b v} (hv : v ∈ tips A j b) : v ∈ U := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨(b, i), mem_univ _, mem_toFinset.mpr (A.tip_full _ _)⟩)
  have cnt (b) (L : List (Fin n)) (h : ∀ v, v ∈ U → (v ∈ L ↔ v ∈ tips A j b)) :
      r ≤ (L.filter (· ∈ U)).length := by
    rw [← tips_card A j b]
    refine le_trans (card_le_card ?_) (toFinset_card_le _)
    intro v hv
    exact mem_toFinset.mpr (List.mem_filter.mpr ⟨(h v (hu hv)).mpr hv, by simpa using hu hv⟩)
  obtain ⟨E, he, hp, hi, ho, hsize⟩ := repair (U := U) hc hn
    sdiff_disjoint sdiff_disjoint (B.supply_for j hf hs hr hD hm true)
    (B.supply_for j hf hs hr hD hm false) (cnt _ _ h₁) (cnt _ _ h₂) hlen
  have pass {b} {L L' : List (Fin n)} (h : ∀ v, v ∈ U → (v ∈ L ↔ v ∈ tips A j b))
      (p : (L.filter (· ∈ U)).Perm (L'.filter (· ∈ U))) (v) (hv : v ∈ U) :
      v ∈ L' ↔ v ∈ tips A j b := by
    have e := p.mem_iff (a := v)
    simp only [List.mem_filter, decide_eq_true_eq, hv, and_true] at e
    exact e.symm.trans (h _ hv)
  have hhead := pass h₁ hp.heads
  have htail := pass h₂ hp.tails
  refine ⟨E, he, hp.vertices.nodup_iff.mp hn, fun v => hp.vertices.mem_iff.symm.trans (hm v),
    ?_, hsize, fun v h => (hhead v (hu h)).mpr h, fun v h => (htail v (hu h)).mpr h, ?_, ?_⟩
  · intro v hv
    exact hp.pairs _ (mem_union_right _ (mem_biUnion.mpr ⟨v, hv, by simp⟩)) _
      (mem_union_right _ (mem_biUnion.mpr ⟨v, hv, by simp⟩)) (hl _ hv)
  · exact fun v h h' e => hi v h (mem_sdiff.mpr ⟨e, fun u => h' ((hhead v u).mp h)⟩)
  · exact fun v h h' e => ho v h (mem_sdiff.mpr ⟨e, fun u => h' ((htail v u).mp h)⟩)

end Reservations

end MathlibExt.GraphTheory.TournamentPaths
