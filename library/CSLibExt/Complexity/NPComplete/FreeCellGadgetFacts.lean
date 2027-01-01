/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellGadget

/-!
# GENERALIZED FREECELL: the task built from a formula is well formed

For a formula whose clauses have three literals on variables below `k`, every card of the
`suitLen`-deck lies in exactly one pile of the task built in
`CSLibExt.Complexity.NPComplete.FreeCellGadget`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal.Gadget

open List

variable {k m : ℕ}

/-! ### The named cards are distinct -/

theorem mem_allRoles_valid {r : Role} (h : r ∈ allRoles k m) : r.Valid k m := by
  simp only [allRoles, mem_append, mem_flatMap, mem_range, mem_reverse, mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with (((((⟨i, hi, h⟩ | ⟨j, hj, h⟩) | ⟨j, hj, h⟩) | ⟨i, hi, h⟩) | ⟨j, hj, h⟩) |
    ⟨j, hj, h⟩) <;>
    rcases h with rfl | rfl | rfl | rfl <;> simp only [Role.Valid] <;> omega

private theorem nodup_flatMap_range {n : ℕ} {f : ℕ → List Role} (hf : ∀ i < n, (f i).Nodup)
    (hd : ∀ a b, a < b → ∀ r ∈ f a, r ∉ f b) : ((List.range n).flatMap f).Nodup := by
  rw [nodup_flatMap]
  refine ⟨fun i hi => hf i (mem_range.1 hi), List.pairwise_lt_range.imp fun {a b} hab => ?_⟩
  exact List.disjoint_left.2 fun {r} hr => hd a b hab r hr

private theorem nodup_flatMap_range_reverse {n : ℕ} {f : ℕ → List Role}
    (hf : ∀ i < n, (f i).Nodup) (hd : ∀ a b, a < b → ∀ r ∈ f a, r ∉ f b) :
    ((List.range n).reverse.flatMap f).Nodup := by
  rw [nodup_flatMap]
  refine ⟨fun i hi => hf i (mem_range.1 (mem_reverse.1 hi)), ?_⟩
  rw [List.pairwise_reverse]
  refine List.pairwise_lt_range.imp fun {a b} hab => ?_
  exact List.disjoint_left.2 fun {r} hrb hra => hd a b hab r hra hrb

private theorem nodup_allRoles : (allRoles k m).Nodup := by
  have h1 : ((List.range k).flatMap (fun i => [Role.inert (2 * i), .p i, .inert (2 * i + 1),
      .q i])).Nodup := nodup_flatMap_range (fun i _ => by simp) (fun a b hab r hr => by
        simp only [mem_cons, not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl | rfl <;> simp <;> omega)
  have h2 : ((List.range m).flatMap (fun j => [Role.inert (2 * k + j), .y j, .g j])).Nodup :=
    nodup_flatMap_range (fun i _ => by simp) (fun a b hab r hr => by
        simp only [mem_cons, not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp <;> omega)
  have h3 : ((List.range m).flatMap (fun j => [Role.d1 j, .d2 j, .d3 j])).Nodup :=
    nodup_flatMap_range (fun i _ => by simp) (fun a b hab r hr => by
        simp only [mem_cons, not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp <;> omega)
  have h4 : ((List.range k).flatMap (fun i => [Role.s i, .st i, .guard i])).Nodup :=
    nodup_flatMap_range (fun i _ => by simp) (fun a b hab r hr => by
        simp only [mem_cons, not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp <;> omega)
  have h5 : ((List.range m).reverse.flatMap (fun j => [Role.z j, .b j])).Nodup :=
    nodup_flatMap_range_reverse (fun i _ => by simp) (fun a b hab r hr => by
        simp only [mem_cons, not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl <;> simp <;> omega)
  have h6 : ((List.range m).reverse.flatMap (fun j => [Role.r1 j, .r2 j, .r3 j])).Nodup :=
    nodup_flatMap_range_reverse (fun i _ => by simp) (fun a b hab r hr => by
        simp only [mem_cons, not_mem_nil, or_false] at hr ⊢
        rcases hr with rfl | rfl | rfl <;> simp <;> omega)
  -- each part of `allRoles` is told apart by `part`
  let part : Role → ℕ := fun r => match r with
    | .inert t => if t < 2 * k then 1 else 2
    | .p _ | .q _ => 1
    | .y _ | .g _ => 2
    | .d1 _ | .d2 _ | .d3 _ => 3
    | .s _ | .st _ | .guard _ => 4
    | .z _ | .b _ => 5
    | .r1 _ | .r2 _ | .r3 _ => 6
  have p1 : ∀ r ∈ (List.range k).flatMap (fun i => [Role.inert (2 * i), .p i, .inert (2 * i + 1),
      .q i]), part r = 1 := by
    intro r hr
    simp only [mem_flatMap, mem_range, mem_cons, not_mem_nil, or_false] at hr
    obtain ⟨i, hi, hr⟩ := hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp only [part] <;> split_ifs <;> omega
  have p2 : ∀ r ∈ (List.range m).flatMap (fun j => [Role.inert (2 * k + j), .y j, .g j]),
      part r = 2 := by
    intro r hr
    simp only [mem_flatMap, mem_range, mem_cons, not_mem_nil, or_false] at hr
    obtain ⟨j, hj, hr⟩ := hr
    rcases hr with rfl | rfl | rfl
    · simp only [part]; split_ifs <;> omega
    · rfl
    · rfl
  have p3 : ∀ r ∈ (List.range m).flatMap (fun j => [Role.d1 j, .d2 j, .d3 j]), part r = 3 := by
    intro r hr
    simp only [mem_flatMap, mem_range, mem_cons, not_mem_nil, or_false] at hr
    obtain ⟨j, hj, hr⟩ := hr
    rcases hr with rfl | rfl | rfl <;> rfl
  have p4 : ∀ r ∈ (List.range k).flatMap (fun i => [Role.s i, .st i, .guard i]), part r = 4 := by
    intro r hr
    simp only [mem_flatMap, mem_range, mem_cons, not_mem_nil, or_false] at hr
    obtain ⟨j, hj, hr⟩ := hr
    rcases hr with rfl | rfl | rfl <;> rfl
  have p5 : ∀ r ∈ (List.range m).reverse.flatMap (fun j => [Role.z j, .b j]), part r = 5 := by
    intro r hr
    simp only [mem_flatMap, mem_reverse, mem_range, mem_cons, not_mem_nil, or_false] at hr
    obtain ⟨j, hj, hr⟩ := hr
    rcases hr with rfl | rfl <;> rfl
  have p6 : ∀ r ∈ (List.range m).reverse.flatMap (fun j => [Role.r1 j, .r2 j, .r3 j]),
      part r = 6 := by
    intro r hr
    simp only [mem_flatMap, mem_reverse, mem_range, mem_cons, not_mem_nil, or_false] at hr
    obtain ⟨j, hj, hr⟩ := hr
    rcases hr with rfl | rfl | rfl <;> rfl
  simp only [allRoles, nodup_append]
  refine ⟨⟨⟨⟨⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩, h5, ?_⟩, h6, ?_⟩
  · intro a ha b hb hab; subst hab
    have := p1 a ha; have := p2 a hb; omega
  · intro a ha b hb hab; subst hab
    have := p3 a hb
    rcases mem_append.1 ha with ha | ha
    · have := p1 a ha; omega
    · have := p2 a ha; omega
  · intro a ha b hb hab; subst hab
    have := p4 a hb
    rcases mem_append.1 ha with ha | ha
    · rcases mem_append.1 ha with ha | ha
      · have := p1 a ha; omega
      · have := p2 a ha; omega
    · have := p3 a ha; omega
  · intro a ha b hb hab; subst hab
    have := p5 a hb
    rcases mem_append.1 ha with ha | ha
    · rcases mem_append.1 ha with ha | ha
      · rcases mem_append.1 ha with ha | ha
        · have := p1 a ha; omega
        · have := p2 a ha; omega
      · have := p3 a ha; omega
    · have := p4 a ha; omega
  · intro a ha b hb hab; subst hab
    have := p6 a hb
    rcases mem_append.1 ha with ha | ha
    · rcases mem_append.1 ha with ha | ha
      · rcases mem_append.1 ha with ha | ha
        · rcases mem_append.1 ha with ha | ha
          · have := p1 a ha; omega
          · have := p2 a ha; omega
        · have := p3 a ha; omega
      · have := p4 a ha; omega
    · have := p5 a ha; omega

private theorem nodup_named : (named k m).Nodup :=
  nodup_allRoles.map_on fun _ hx _ hy h =>
    Role.card_inj k m (mem_allRoles_valid hx) (mem_allRoles_valid hy) h

/-! ### The deck and the unnamed cards -/

/- The `n`-deck listed by decreasing value and, within a value, by decreasing suit. -/
def deckDesc (n : ℕ) : List Card :=
  (List.range n).reverse.flatMap fun v => [(3, v + 1), (2, v + 1), (1, v + 1), (0, v + 1)]

private theorem mem_deckDesc {n : ℕ} {c : Card} : c ∈ deckDesc n ↔ c.1 < 4 ∧ 1 ≤ c.2 ∧ c.2 ≤ n := by
  obtain ⟨s, v⟩ := c
  simp only [deckDesc, mem_flatMap, mem_reverse, mem_range, mem_cons, Prod.mk.injEq,
    not_mem_nil, or_false]
  constructor
  · rintro ⟨w, hw, h⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · rintro ⟨hs, hv, hvn⟩
    exact ⟨v - 1, by omega, by omega⟩

private theorem nodup_deckDesc (n : ℕ) : (deckDesc n).Nodup := by
  rw [deckDesc, nodup_flatMap]
  refine ⟨fun v _ => by simp, ?_⟩
  rw [List.pairwise_reverse]
  refine List.pairwise_lt_range.imp fun {a b} hab => List.disjoint_left.2 fun {c} hc hc' => ?_
  simp only [mem_cons, Prod.ext_iff, not_mem_nil, or_false] at hc hc'
  omega

theorem mem_deck {n : ℕ} {c : Card} : c ∈ deck n ↔ c.1 < 4 ∧ 1 ≤ c.2 ∧ c.2 ≤ n := by
  obtain ⟨s, v⟩ := c
  simp only [deck, mem_flatMap, mem_range, mem_map, mem_range', Prod.mk.injEq]
  constructor
  · rintro ⟨s', hs', w, ⟨i, hi, rfl⟩, rfl, rfl⟩; omega
  · rintro ⟨hs, hv, hvn⟩; exact ⟨s, hs, v, ⟨v - 1, by omega, by omega⟩, rfl, rfl⟩

theorem nodup_deck (n : ℕ) : (deck n).Nodup := by
  rw [deck, nodup_flatMap]
  refine ⟨fun s _ => (nodup_range' (n := n)).map fun a b h => by simpa using h, ?_⟩
  refine List.pairwise_lt_range.imp fun {a b} hab => List.disjoint_left.2 fun {c} hc hc' => ?_
  simp only [mem_map, mem_range'] at hc hc'
  obtain ⟨v, -, rfl⟩ := hc
  obtain ⟨w, -, h⟩ := hc'
  simp only [Prod.mk.injEq] at h
  omega

private theorem deckDesc_perm_deck (n : ℕ) : deckDesc n ~ deck n :=
  (perm_ext_iff_of_nodup (nodup_deckDesc n) (nodup_deck n)).2 fun c => by
    rw [mem_deckDesc, mem_deck]

theorem mem_fillers {c : Card} :
    c ∈ fillers k m ↔ (c.1 < 4 ∧ 1 ≤ c.2 ∧ c.2 ≤ suitLen k m) ∧ c ∉ named k m := by
  have : fillers k m = (deckDesc (suitLen k m)).filter fun c => decide (c ∉ named k m) := rfl
  rw [this, mem_filter, mem_deckDesc, decide_eq_true_iff]

private theorem nodup_fillers : (fillers k m).Nodup :=
  (nodup_deckDesc (suitLen k m)).filter _

private theorem role_card_mem_deck {r : Role} (hr : r.Valid k m) :
    (r.card k m).1 < 4 ∧ 1 ≤ (r.card k m).2 ∧ (r.card k m).2 ≤ suitLen k m := by
  cases r <;>
    simp only [Role.card, Role.Valid, zC, bC, r1C, yC, d1C, gC, r2C, r3C, d2C, d3C, guardC, pC,
      qC, sC, stC, inertC, cv, wv, iv, suitLen] at hr ⊢ <;> omega

/-! ### The resources of the literal piles -/

private theorem flatMap_filter_perm {α β : Type*} [DecidableEq β] :
    ∀ (K : List β) (L : List α) (key : α → β), K.Nodup → (∀ x ∈ L, key x ∈ K) →
      K.flatMap (fun κ => L.filter fun x => decide (key x = κ)) ~ L
  | [], L, key, _, hL => by
    cases L with
    | nil => simp
    | cons x L => exact absurd (hL x (by simp)) (by simp)
  | κ :: K, L, key, hK, hL => by
    rw [nodup_cons] at hK
    have ih := flatMap_filter_perm K (L.filter fun x => !decide (key x = κ)) key hK.2
      (fun x hx => by
        rw [mem_filter] at hx
        rcases mem_cons.1 (hL x hx.1) with h | h
        · simp [h] at hx
        · exact h)
    have heq : K.flatMap (fun κ' => L.filter fun x => decide (key x = κ')) =
        K.flatMap (fun κ' => (L.filter fun x => !decide (key x = κ)).filter
          fun x => decide (key x = κ')) := by
      refine flatMap_congr fun κ' hκ' => ?_
      rw [filter_filter]
      refine filter_congr fun x _ => ?_
      by_cases h : key x = κ'
      · subst h
        have : key x ≠ κ := fun h' => hK.1 (h' ▸ hκ')
        simp [this]
      · simp [h]
    rw [flatMap_cons, heq]
    exact (ih.append_left _).trans (filter_append_perm _ L)

variable (φ : List (List (ℕ × Bool)))

/- The positions of the literals of `m` clauses, latest clause first. -/
def occ (m : ℕ) : List (ℕ × ℕ) := (List.range m).reverse.flatMap fun j => [(j, 0), (j, 1), (j, 2)]

/- The literal at a position. -/
def litAt (o : ℕ × ℕ) : ℕ × Bool := (φ.getD o.1 []).getD o.2 (0, false)

/- The role of the resource at a position. -/
def resRole (o : ℕ × ℕ) : Role := if o.2 = 0 then .r1 o.1 else if o.2 = 1 then .r2 o.1 else .r3 o.1

theorem resList_eq (i : ℕ) (σ : Bool) :
    resList k φ i σ = (((occ φ.length).filter fun o => decide (litAt φ o = (i, σ))).map
      resRole).map (Role.card k φ.length) := by
  simp only [resList, occ, filter_flatMap, map_flatMap]
  refine flatMap_congr fun j _ => ?_
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [filter_cons, filter_nil, litAt]
  split_ifs <;> simp_all [resRole, resC, Role.card]

/- The formula has clauses of three literals on variables below `k`. -/
def FormulaOK (k : ℕ) (φ : List (List (ℕ × Bool))) : Prop :=
  ∀ c ∈ φ, c.length = 3 ∧ ∀ l ∈ c, l.1 < k

theorem litAt_mem {φ : List (List (ℕ × Bool))} (hφ : FormulaOK k φ) {o : ℕ × ℕ}
    (ho : o ∈ occ φ.length) :
    litAt φ o ∈ (List.range k).flatMap fun i => [(i, true), (i, false)] := by
  obtain ⟨j, pos⟩ := o
  simp only [occ, mem_flatMap, mem_reverse, mem_range, mem_cons, Prod.mk.injEq,
    not_mem_nil, or_false] at ho
  obtain ⟨j', hj', h⟩ := ho
  have hpos : pos < 3 := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  have hjj : j = j' := by rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  subst hjj
  have hc := hφ (φ[j]) (getElem_mem hj')
  simp only [litAt, getD_eq_getElem _ _ hj']
  rw [getD_eq_getElem _ _ (by omega)]
  have hl := hc.2 _ (getElem_mem (by omega : pos < φ[j].length))
  simp only [mem_flatMap, mem_range, mem_cons, not_mem_nil, or_false]
  refine ⟨_, hl, ?_⟩
  rcases h : φ[j][pos] with ⟨v, b⟩
  cases b <;> simp

private theorem resources_perm {φ : List (List (ℕ × Bool))} (hφ : FormulaOK k φ) :
    ((List.range k).flatMap fun i => resList k φ i true ++ resList k φ i false) ~
      ((List.range φ.length).reverse.flatMap fun j => [Role.r1 j, .r2 j, .r3 j]).map
        (Role.card k φ.length) := by
  have hK : ((List.range k).flatMap fun i => [(i, true), (i, false)]).Nodup := by
    rw [nodup_flatMap]
    refine ⟨fun i _ => by simp, List.pairwise_lt_range.imp fun {a b} hab => ?_⟩
    exact List.disjoint_left.2 fun {x} hx hx' => by
      simp only [mem_cons, not_mem_nil, or_false, Prod.ext_iff] at hx hx'
      omega
  have hP := flatMap_filter_perm _ (occ φ.length) (litAt φ) hK fun o ho => litAt_mem hφ ho
  have hmap := (hP.map resRole).map (Role.card k φ.length)
  have hocc : ((occ φ.length).map resRole) =
      (List.range φ.length).reverse.flatMap fun j => [Role.r1 j, .r2 j, .r3 j] := by
    simp [occ, map_flatMap, resRole]
  rw [hocc] at hmap
  refine Perm.trans ?_ hmap
  simp only [resList_eq, flatMap_assoc, flatMap_cons, flatMap_nil, append_nil, map_flatMap,
    map_append]
  exact Perm.refl _

/-! ### Every card lies in exactly one pile -/

section Blocks

variable (φ : List (List (ℕ × Bool)))

private theorem flatten_ids :
    ((ids k φ.length).map (pile0 k φ)).flatten =
      ((List.range k).flatMap fun i => pile0 k φ (.lit i true) ++ pile0 k φ (.lit i false)) ++
      ((List.range φ.length).flatMap fun j => pile0 k φ (.gp j)) ++
      ((List.range φ.length).flatMap fun j =>
        pile0 k φ (.dump j 0) ++ pile0 k φ (.dump j 1) ++ pile0 k φ (.dump j 2)) ++
      ((List.range k).flatMap fun i => pile0 k φ (.sink i) ++ pile0 k φ (.twin i)) ++
      pile0 k φ .clock := by
  rw [← flatMap_def]
  simp only [ids, flatMap_append, flatMap_assoc, flatMap_cons, flatMap_nil, append_nil,
    flatMap_map, append_assoc]

private theorem block_lit (i : ℕ) :
    pile0 k φ (.lit i true) ++ pile0 k φ (.lit i false) ~
      [Role.inert (2 * i), .p i, .inert (2 * i + 1), .q i].map (Role.card k φ.length) ++
        (resList k φ i true ++ resList k φ i false) := by
  rw [perm_iff_count]
  intro a
  simp only [pile0, topC, Role.card, ↓reduceIte, Bool.false_eq_true, cons_append, map_cons,
    map_nil, count_append, count_cons, count_nil, Nat.add_zero]
  omega

private theorem block_gp :
    ((List.range φ.length).flatMap fun j => pile0 k φ (.gp j)) =
      ((List.range φ.length).flatMap fun j => [Role.inert (2 * k + j), .y j, .g j]).map
        (Role.card k φ.length) := by
  simp [map_flatMap, pile0, Role.card]

private theorem block_dump :
    ((List.range φ.length).flatMap fun j =>
        pile0 k φ (.dump j 0) ++ pile0 k φ (.dump j 1) ++ pile0 k φ (.dump j 2)) =
      ((List.range φ.length).flatMap fun j => [Role.d1 j, .d2 j, .d3 j]).map
        (Role.card k φ.length) := by
  simp [map_flatMap, pile0, dumpC, Role.card]

private theorem block_sink :
    ((List.range k).flatMap fun i => pile0 k φ (.sink i) ++ pile0 k φ (.twin i)) =
      ((List.range k).flatMap fun i => [Role.s i, .st i, .guard i]).map (Role.card k φ.length) := by
  simp [map_flatMap, pile0, Role.card]

private theorem block_clock :
    pile0 k φ .clock = fillers k φ.length ++
      ((List.range φ.length).reverse.flatMap fun j => [Role.z j, .b j]).map
        (Role.card k φ.length) := by
  simp [map_flatMap, pile0, Role.card]

end Blocks

theorem flatten_pile0_perm {φ : List (List (ℕ × Bool))} (hφ : FormulaOK k φ) :
    ((ids k φ.length).map (pile0 k φ)).flatten ~ named k φ.length ++ fillers k φ.length := by
  have hlit : ((List.range k).flatMap fun i =>
      pile0 k φ (.lit i true) ++ pile0 k φ (.lit i false)) ~
      ((List.range k).flatMap fun i => [Role.inert (2 * i), .p i, .inert (2 * i + 1),
        .q i]).map (Role.card k φ.length) ++
      ((List.range k).flatMap fun i => resList k φ i true ++ resList k φ i false) := by
    rw [map_flatMap]
    exact (Perm.flatMap_left _ fun i _ => block_lit φ i).trans (flatMap_append_perm _ _ _).symm
  have hres := resources_perm hφ
  rw [flatten_ids, block_gp, block_dump, block_sink, block_clock, perm_iff_count]
  intro a
  have h1 := hlit.count_eq a
  have h2 := hres.count_eq a
  simp only [named, allRoles, map_append, count_append] at h1 h2 ⊢
  omega

private theorem nodup_named_fillers : (named k m ++ fillers k m).Nodup := by
  rw [nodup_append]
  exact ⟨nodup_named, nodup_fillers, fun a ha b hb hab => (mem_fillers.1 (hab ▸ hb)).2 ha⟩

private theorem named_fillers_perm : named k m ++ fillers k m ~ deck (suitLen k m) := by
  refine Perm.trans ?_ (deckDesc_perm_deck _)
  have hnd := nodup_named_fillers (k := k) (m := m)
  refine (perm_ext_iff_of_nodup hnd (nodup_deckDesc _)).2 fun c => ?_
  rw [mem_append, mem_deckDesc]
  constructor
  · rintro (h | h)
    · obtain ⟨r, hr, rfl⟩ := mem_map.1 h
      exact role_card_mem_deck (mem_allRoles_valid hr)
    · exact (mem_fillers.1 h).1
  · intro h
    by_cases hn : c ∈ named k m
    · exact .inl hn
    · exact .inr (mem_fillers.2 ⟨h, hn⟩)

theorem diamond_ace_mem_fillers : ((0 : ℕ), (1 : ℕ)) ∈ fillers k m := by
  refine mem_fillers.2 ⟨⟨by omega, le_rfl, by simp [suitLen, iv]; omega⟩, fun h => ?_⟩
  obtain ⟨r, hr, he⟩ := mem_map.1 h
  have hv := mem_allRoles_valid hr
  cases r <;>
    simp only [Role.card, zC, bC, r1C, yC, d1C, gC, r2C, r3C, d2C, d3C, guardC, pC, qC, sC, stC,
      inertC, cv, wv, iv, Prod.mk.injEq] at he <;> omega

theorem pile0_ne_nil (φ : List (List (ℕ × Bool))) (p : PileId) : pile0 k φ p ≠ [] := by
  cases p with
  | clock =>
    intro h
    have := diamond_ace_mem_fillers (k := k) (m := φ.length)
    simp_all [pile0]
  | _ => simp [pile0]

/- For a formula of three-literal clauses on variables below `k`, `task k φ` is well formed. -/
theorem task_wellFormed {φ : List (List (ℕ × Bool))} (hφ : FormulaOK k φ) :
    WellFormed (task k φ) := by
  refine ⟨by simp [task], fun p hp => ?_, (flatten_pile0_perm hφ).trans named_fillers_perm⟩
  obtain ⟨id, -, rfl⟩ := mem_map.1 hp
  exact pile0_ne_nil φ id

private theorem nodup_flatMap_range' {α : Type*} {n : ℕ} {f : ℕ → List α}
    (hf : ∀ i < n, (f i).Nodup) (hd : ∀ a b, a < b → ∀ r ∈ f a, r ∉ f b) :
    ((List.range n).flatMap f).Nodup := by
  rw [nodup_flatMap]
  refine ⟨fun i hi => hf i (mem_range.1 hi), List.pairwise_lt_range.imp fun {a b} hab => ?_⟩
  exact List.disjoint_left.2 fun {r} hr => hd a b hab r hr

theorem nodup_ids : (ids k m).Nodup := by
  let part : PileId → ℕ := fun p => match p with
    | .lit _ _ => 1 | .gp _ => 2 | .dump _ _ => 3 | .sink _ => 4 | .twin _ => 4 | .clock => 5
  have h1 : ((List.range k).flatMap fun i => [PileId.lit i true, .lit i false]).Nodup :=
    nodup_flatMap_range' (fun i _ => by simp) (fun a b hab r hr => by
      simp only [mem_cons, not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp <;> omega)
  have h2 : ((List.range m).map PileId.gp).Nodup :=
    (nodup_range).map fun a b h => by simpa using h
  have h3 : ((List.range m).flatMap fun j => [PileId.dump j 0, .dump j 1, .dump j 2]).Nodup :=
    nodup_flatMap_range' (fun i _ => by simp) (fun a b hab r hr => by
      simp only [mem_cons, not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl | rfl <;> simp <;> omega)
  have h4 : ((List.range k).flatMap fun i => [PileId.sink i, .twin i]).Nodup :=
    nodup_flatMap_range' (fun i _ => by simp) (fun a b hab r hr => by
      simp only [mem_cons, not_mem_nil, or_false] at hr ⊢
      rcases hr with rfl | rfl <;> simp <;> omega)
  have p1 : ∀ r ∈ (List.range k).flatMap (fun i => [PileId.lit i true, .lit i false]),
      part r = 1 := by
    intro r hr
    simp only [mem_flatMap, mem_range, mem_cons, not_mem_nil, or_false] at hr
    obtain ⟨i, -, hr⟩ := hr
    rcases hr with rfl | rfl <;> rfl
  have p2 : ∀ r ∈ (List.range m).map PileId.gp, part r = 2 := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := mem_map.1 hr
    rfl
  have p3 : ∀ r ∈ (List.range m).flatMap (fun j => [PileId.dump j 0, .dump j 1, .dump j 2]),
      part r = 3 := by
    intro r hr
    simp only [mem_flatMap, mem_range, mem_cons, not_mem_nil, or_false] at hr
    obtain ⟨i, -, hr⟩ := hr
    rcases hr with rfl | rfl | rfl <;> rfl
  have p4 : ∀ r ∈ (List.range k).flatMap (fun i => [PileId.sink i, .twin i]), part r = 4 := by
    intro r hr
    simp only [mem_flatMap, mem_range, mem_cons, not_mem_nil, or_false] at hr
    obtain ⟨i, -, hr⟩ := hr
    rcases hr with rfl | rfl <;> rfl
  simp only [ids, nodup_append, nodup_cons, not_mem_nil, not_false_eq_true, nodup_nil, and_self]
  refine ⟨⟨⟨⟨h1, h2, ?_⟩, h3, ?_⟩, h4, ?_⟩, trivial, ?_⟩
  · intro a ha b hb hab; subst hab
    have := p1 a ha; have := p2 a hb; omega
  · intro a ha b hb hab; subst hab
    have := p3 a hb
    rcases mem_append.1 ha with ha | ha
    · have := p1 a ha; omega
    · have := p2 a ha; omega
  · intro a ha b hb hab; subst hab
    have := p4 a hb
    rcases mem_append.1 ha with ha | ha
    · rcases mem_append.1 ha with ha | ha
      · have := p1 a ha; omega
      · have := p2 a ha; omega
    · have := p3 a ha; omega
  · intro a ha b hb hab; subst hab
    rw [mem_singleton] at hb
    subst hb
    rcases mem_append.1 ha with ha | ha
    · rcases mem_append.1 ha with ha | ha
      · rcases mem_append.1 ha with ha | ha
        · have := p1 _ ha; simp [part] at this
        · have := p2 _ ha; simp [part] at this
      · have := p3 _ ha; simp [part] at this
    · have := p4 _ ha; simp [part] at this

theorem nodup_flatten_pile0 {φ : List (List (ℕ × Bool))} (hφ : FormulaOK k φ) :
    ((ids k φ.length).map (pile0 k φ)).flatten.Nodup :=
  (flatten_pile0_perm hφ).nodup_iff.2 nodup_named_fillers

/- For `FormulaOK k φ`, a card lies in at most one of the listed initial piles. -/
private theorem pile0_home {φ : List (List (ℕ × Bool))} (hφ : FormulaOK k φ) {c : Card}
    {a b : PileId}
    (ha : a ∈ ids k φ.length) (hb : b ∈ ids k φ.length) (hca : c ∈ pile0 k φ a)
    (hcb : c ∈ pile0 k φ b) : a = b := by
  have h := nodup_flatten_pile0 hφ
  rw [List.nodup_flatten] at h
  obtain ⟨-, hpw⟩ := h
  by_contra hne
  have hpw' := (List.pairwise_map.1 hpw)
  rcases List.mem_iff_getElem.1 ha with ⟨ia, hia, rfl⟩
  rcases List.mem_iff_getElem.1 hb with ⟨ib, hib, rfl⟩
  have hne' : ia ≠ ib := fun h => hne (by subst h; rfl)
  rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
  · exact List.disjoint_left.1 (List.pairwise_iff_getElem.1 hpw' ia ib hia hib hlt) hca hcb
  · exact List.disjoint_left.1 (List.pairwise_iff_getElem.1 hpw' ib ia hib hia hlt) hcb hca

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal.Gadget
