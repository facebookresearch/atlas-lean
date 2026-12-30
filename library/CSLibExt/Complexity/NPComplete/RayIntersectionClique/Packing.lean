/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RayIntersectionClique.IntegerRays
import Mathlib.Data.Finset.Card

/-!
# Independent choices and ray cliques

Among the missing intersections, each chord becomes a path with two or four private internal
points. It contributes at most one or two internal choices, respectively, and loses at least
one if both endpoints are taken. Deleting an endpoint of each such chord therefore suffices
to recover an independent set. In the other direction a fixed alternating choice fills every
path to its bound. The last step reindexes the selected slots by positions of the output list.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Dual

open Book

/-- Vertex slot at a spine position. -/
def vertex (i : ℕ) : Slot := ⟨.v, i, i⟩

/-- Private slots of a chord, in path order. -/
def aux (e : Edge) : List Slot :=
  if e.high then [⟨.u, e.x, e.y⟩, ⟨.w, e.x, e.y⟩, ⟨.z, e.x, e.y⟩, ⟨.t, e.y, e.x⟩]
  else [⟨.a, e.x, e.y⟩, ⟨.b, e.y, e.x⟩]

/-- Emission order: vertices first, then private slots in chord order. -/
def slots (n : ℕ) (es : List Edge) : List Slot :=
  (List.range n).map vertex ++ es.flatMap aux

/-- One bonus for every chord and another for every upper chord. -/
def bonus (es : List Edge) : ℕ := es.length + (es.filter Edge.high).length

/-- The ray instance for an independent-set target `k` in the ordered layout. -/
def instanceOf (n k : ℕ) (es : List Edge) : RayIntersectionCliqueInstance :=
  ((slots n es).map (emit n), k + bonus es)

private theorem bonus_cons (e : Edge) (es : List Edge) :
    bonus (e :: es) = bonus es + (if e.high then 2 else 1) := by
  cases h : e.high <;> simp [bonus, h] <;> omega

private theorem slot_count (n : ℕ) (es : List Edge) : (slots n es).length = n + 2 * bonus es := by
  suffices h : (es.flatMap aux).length = 2 * bonus es by simp [slots, h]
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.length_append, ih, bonus_cons]
    cases h : e.high <;> simp [h, aux] <;> omega

private theorem aux_spec {e : Edge} {s : Slot} (h : s ∈ aux e) : s.k ≠ .v ∧ owner s = e := by
  rcases e with ⟨p, x, y⟩
  cases p <;> simp only [aux, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl <;> simp [owner, incoming, high]
  · rcases h with rfl | rfl | rfl | rfl <;> simp [owner, incoming, high]

private theorem slot_nodup {n : ℕ} {es : List Edge} (hl : Layout n es) : (slots n es).Nodup := by
  rw [slots, List.nodup_append, List.nodup_flatMap]
  refine ⟨List.nodup_range.map (fun i j h => congrArg Slot.i h), ⟨?_, ?_⟩, ?_⟩
  · intro e _
    cases h : e.high <;> simp [aux, h]
  · apply hl.nodup.imp
    intro e e' h s ha hb
    exact h ((aux_spec ha).2.symm.trans (aux_spec hb).2)
  · intro s hs r hr heq
    subst r
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨e, _, he⟩ := List.mem_flatMap.mp hr
    exact (aux_spec he).1 rfl

private theorem present {s : Slot} {n : ℕ} {es : List Edge}
    (h : s ∈ slots n es) : Present n es s := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    simp [Present, vertex, List.mem_range.mp hi]
  · obtain ⟨e, he, h'⟩ := List.mem_flatMap.mp h
    simp [Present, (aux_spec h').1, (aux_spec h').2, he]

/-- For a valid layout on `n` positions and `0 < k ≤ n`, the emitted instance is well formed. -/
theorem well_formed {n k : ℕ} {es : List Edge} (hl : Layout n es) (hk : 0 < k) (hb : k ≤ n) :
    WellFormed (instanceOf n k es) := by
  unfold WellFormed instanceOf
  simp only [List.length_map, slot_count]
  refine ⟨?_, ?_, by omega, by omega⟩
  · intro ρ hρ
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hρ
    exact Or.inl (nonzero _ _)
  · rw [List.map_map]
    exact (slot_nodup hl).map_on fun _ hs _ hr h => emit_inj hl (present hs) (present hr) h

private def Compatible (ss : List Slot) (f : Slot → Bool) : Prop :=
  ∀ s ∈ ss, ∀ r ∈ ss, s ≠ r → f s = true → f r = true → ¬Conflict s r

private def pick (g : ℕ → Bool) (s : Slot) : Bool :=
  match s.k with
  | .v | .w => g s.i
  | .a | .u | .z => !g s.i
  | .b | .t => g s.j

private theorem pick_local {s r : Slot} {g : ℕ → Bool} {es : List Edge} {n : ℕ}
    (hg : Independent es g) (hr : Present n es r) (hi : s.i = r.i)
    (hs' : pick g s = true) (hr' : pick g r = true) : reject s.k r.k ≠ true := by
  intro h
  have aux (hk : r.k = .b ∨ r.k = .t) : g r.j = true → g r.i = false := by
    have he : owner r ∈ es := by
      unfold Present at hr
      split at hr <;> grind
    have := hg _ he
    rcases hk with hk | hk <;> simpa [owner, hk, incoming] using this
  cases h₁ : s.k <;> cases h₂ : r.k <;> simp [reject] at h
  all_goals simp [pick, h₁, h₂, hi] at hs' hr'; grind

private theorem pick_long {s r : Slot} {g : ℕ → Bool} (hs : pick g s = true)
    (hr : pick g r = true) : ¬Long s r := by
  rintro ⟨_, (⟨h, k⟩ | ⟨h, k⟩), he, _⟩ <;> simp [pick, h, k, he] at hs hr <;> grind

private theorem pick_compatible {n : ℕ} {es : List Edge} {g : ℕ → Bool} (hg : Independent es g) :
    Compatible (slots n es) (pick g) := by
  intro s hs r hr _ hs' hr' hc
  rcases hc with ⟨hi, h | h⟩ | h | h
  · exact pick_local hg (present hr) hi hs' hr' h
  · exact pick_local hg (present hs) hi.symm hr' hs' h
  · exact pick_long hs' hr' h
  · exact pick_long hr' hs' h

private theorem pick_count (n : ℕ) (es : List Edge) (g : ℕ → Bool) :
    (slots n es).countP (pick g) = score n g + bonus es := by
  rw [slots, List.countP_append, List.countP_map]
  change score n g + _ = _
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.countP_append, ih, bonus_cons]
    cases h : e.high <;> cases h' : g e.x <;>
      simp [aux, pick, h, h', Nat.add_comm]

private def Gain (e : Edge) (f : Slot → Bool) :=
  (aux e).countP f ≤ (if e.high then 2 else 1) ∧
  (f (vertex e.x) = true → f (vertex e.y) = true → (aux e).countP f < if e.high then 2 else 1)

private theorem gain {n : ℕ} {es : List Edge} {f : Slot → Bool} (hl : Layout n es)
    (hc : Compatible (slots n es) f) (e : Edge) (he : e ∈ es) : Gain e f := by
  have hv (i : ℕ) (hi : i < n) : vertex i ∈ slots n es :=
    List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  have ha (s : Slot) (hs : s ∈ aux e) : s ∈ slots n es :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hs⟩)
  have h (s r : Slot) (hs : s ∈ slots n es) (hr : r ∈ slots n es) (hne : s ≠ r)
      (hx : Conflict s r) : f s = true → f r = false :=
    fun h' => Bool.eq_false_iff.mpr fun h'' => hc s hs r hr hne h' h'' hx
  obtain ⟨hxy, hy⟩ := hl.bounds e he
  have hx := hv e.x (hxy.trans hy)
  have hz := hv e.y hy
  cases hp : e.high
  · have h₁ := ha ⟨.a, e.x, e.y⟩ (by simp [aux, hp])
    have h₂ := ha ⟨.b, e.y, e.x⟩ (by simp [aux, hp])
    have a := h _ _ hx h₁ (by simp [vertex]) (by simp [Conflict, vertex, reject])
    have b := h _ _ h₁ h₂ (by simp) (by simp [Conflict, Long, hxy])
    have c := h _ _ h₂ hz (by simp [vertex]) (by simp [Conflict, vertex, reject])
    simp [Gain, aux, hp, List.countP_cons]
    grind
  · have h₁ := ha ⟨.u, e.x, e.y⟩ (by simp [aux, hp])
    have h₂ := ha ⟨.w, e.x, e.y⟩ (by simp [aux, hp])
    have h₃ := ha ⟨.z, e.x, e.y⟩ (by simp [aux, hp])
    have h₄ := ha ⟨.t, e.y, e.x⟩ (by simp [aux, hp])
    have a := h _ _ hx h₁ (by simp [vertex]) (by simp [Conflict, vertex, reject])
    have b := h _ _ h₁ h₂ (by simp) (by simp [Conflict, reject])
    have c := h _ _ h₂ h₃ (by simp) (by simp [Conflict, reject])
    have d := h _ _ h₃ h₄ (by simp) (by simp [Conflict, Long, hxy])
    have e' := h _ _ h₄ hz (by simp [vertex]) (by simp [Conflict, vertex, reject])
    simp [Gain, aux, hp, List.countP_cons]
    grind

private theorem recover (n : ℕ) (es : List Edge) (f : Slot → Bool) (h : ∀ e ∈ es, Gain e f) :
    ∃ g, Independent es g ∧ (∀ i, g i = true → f (vertex i) = true) ∧
      (slots n es).countP f ≤ score n g + bonus es := by
  induction es with
  | nil =>
    refine ⟨f ∘ vertex, by simp [Independent], fun _ h => h, ?_⟩
    simp [slots, score, List.countP_map, bonus]
  | cons e es ih =>
    obtain ⟨g, hg, hs, hc⟩ := ih fun e' he' => h _ (List.mem_cons_of_mem _ he')
    obtain ⟨hb, ht⟩ := h e (List.mem_cons_self ..)
    have he : (slots n (e :: es)).countP f = (slots n es).countP f + (aux e).countP f := by
      simp only [slots, List.flatMap_cons, List.countP_append]
      omega
    rw [he, bonus_cons]
    by_cases hxy : g e.x = true ∧ g e.y = true
    · let g' := fun i => if i = e.x then false else g i
      have hsub (i) (h : g' i = true) : g i = true := by unfold g' at h; split at h <;> simp_all
      have hd : score n g ≤ score n g' + 1 := drop_le g e.x List.nodup_range
      have := ht (hs _ hxy.1) (hs _ hxy.2)
      refine ⟨g', ?_, fun i hi => hs _ (hsub i hi), by omega⟩
      intro a ha hx
      rcases List.mem_cons.mp ha with rfl | ha
      · simp [g'] at hx
      · simp [g', hg _ ha (hsub _ hx)]
    · refine ⟨g, ?_, hs, by omega⟩
      intro a ha hx
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Bool.eq_false_iff.mpr fun hy => hxy ⟨hx, hy⟩
      · exact hg _ ha hx

private theorem by_index {n : ℕ} {es : List Edge} (hl : Layout n es) (k : ℕ) :
    RayIntersectionCliqueFeasible (instanceOf n k es) ↔
      ∃ f, Compatible (slots n es) f ∧ k + bonus es ≤ (slots n es).countP f := by
  classical
  let ss := slots n es
  let a := instanceOf n k es
  have hd : ss.Nodup := slot_nodup hl
  have hlen : a.1.length = ss.length := List.length_map (emit n)
  let atSlot : Fin a.1.length → Slot := fun i => ss.get (Fin.cast hlen i)
  have hi : Function.Injective atSlot := by
    intro i j h
    have he := List.nodup_iff_injective_get.mp hd h
    exact Fin.ext (congrArg (fun a : Fin ss.length => a.val) he)
  have hm (i) : atSlot i ∈ ss := List.get_mem ..
  have hon (s) (h : s ∈ ss) : ∃ i, atSlot i = s := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp h
    exact ⟨Fin.cast hlen.symm i, rfl⟩
  have get (i) : a.1.get i = emit n (atSlot i) := by
    exact List.getElem_map (emit n) (l := ss) (i := i.val) (h := i.isLt)
  have adj (i j) (h : i ≠ j) :
      (Graph a).Adj i j ↔ ¬Conflict (atSlot i) (atSlot j) := by
    rw [Graph, SimpleGraph.fromRel_adj, get, get, Set.inter_comm (rayPoints (emit n (atSlot j))),
      or_self, and_iff_right h]
    exact meet_iff hl (present (hm i)) (present (hm j)) (hi.ne h)
  have count (f : Slot → Bool) (S : Finset (Fin a.1.length))
      (h : ∀ i, i ∈ S ↔ f (atSlot i) = true) : S.card = ss.countP f := by
    have he : S.image atSlot = (ss.filter f).toFinset := by
      ext s
      simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter]
      constructor
      · rintro ⟨i, h', rfl⟩
        exact ⟨hm i, (h i).mp h'⟩
      · rintro ⟨hs, hf⟩
        obtain ⟨i, rfl⟩ := hon s hs
        exact ⟨i, (h i).mpr hf, rfl⟩
    rw [← Finset.card_image_of_injective S hi, he, List.toFinset_card_of_nodup (hd.filter _),
      List.countP_eq_length_filter]
  constructor
  · rintro ⟨S, hs, hS⟩
    let f := fun s => decide (s ∈ S.image atSlot)
    have iff' (i) : i ∈ S ↔ f (atSlot i) = true := by simp [f, hi.eq_iff]
    refine ⟨f, ?_, (count f S iff') ▸ hs⟩
    intro s hs r hr hne h₁ h₂
    obtain ⟨i, rfl⟩ := hon s hs
    obtain ⟨j, rfl⟩ := hon r hr
    have h : i ≠ j := fun h => hne (congrArg atSlot h)
    exact (adj i j h).mp (hS ((iff' i).mpr h₁) ((iff' j).mpr h₂) h)
  · rintro ⟨f, hc, hk⟩
    let S := Finset.univ.filter fun i => f (atSlot i) = true
    have iff' (i) : i ∈ S ↔ f (atSlot i) = true := by simp [S]
    refine ⟨S, (count f S iff').symm ▸ hk, ?_⟩
    intro i h₁ j h₂ hne
    exact (adj i j hne).mpr (hc _ (hm i) _ (hm j) (hi.ne hne) ((iff' i).mp h₁) ((iff' j).mp h₂))

/-- For a valid layout on `n` positions and any `k`, a clique of at least `k + bonus es`
emitted rays exists exactly when at least `k` independent positions can be selected. -/
theorem feasible {n : ℕ} {es : List Edge} (hl : Layout n es) (k : ℕ) :
    RayIntersectionCliqueFeasible (instanceOf n k es) ↔
      ∃ g, Independent es g ∧ k ≤ score n g := by
  rw [by_index hl]
  constructor
  · rintro ⟨f, hf, hs⟩
    obtain ⟨g, hg, _, hc⟩ := recover n es f (gain hl hf)
    exact ⟨g, hg, by omega⟩
  · rintro ⟨g, hg, hs⟩
    exact ⟨pick g, pick_compatible hg, by rw [pick_count]; omega⟩

/-- The instance for an array of padded clause bits. -/
def arrayInstance (m n : ℕ) (bits : List Bool) : RayIntersectionCliqueInstance :=
  let v := 471 * (m * n)
  instanceOf (5 * v) (230 * (m * n) + 2 * v) (splitEdges v (board m n bits))

/-- For positive row and column counts the array instance is well formed. It admits a clique
meeting its threshold if and only if the array has consistent signals. -/
theorem array_correct {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    WellFormed (arrayInstance m n bits) ∧
    (RayIntersectionCliqueFeasible (arrayInstance m n bits) ↔
      ∃ w v, Grid.Signals m n bits w v) := by
  have := Nat.mul_pos hm hn
  exact ⟨well_formed (array_layout m n bits) (by omega) (by omega),
    (feasible (array_layout m n bits) _).trans (spine_iff m n hn bits)⟩

end MetaMathlibExt.Complexity.NPComplete.RayIntersectionClique.Dual
