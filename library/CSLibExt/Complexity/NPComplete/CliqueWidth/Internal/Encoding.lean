/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueWidthDefs
import CSLibExt.Complexity.NPComplete.CliqueWidth.Internal.Counting
import CSLibExt.Complexity.NPComplete.CliqueWidth.Internal.LowerBound
import CSLibExt.Complexity.NPComplete.CliqueWidth.Internal.UpperBound

/-!
# Instances of CLIQUE-WIDTH from lists of pairs

Internal module for the reduction from SAT to CLIQUE-WIDTH. `build` turns a list `ps` of pairs of
numbers below `n` into an instance with an explicit edge list, which is well-formed when `ps` is
nonempty (`build_wellFormed`). When `1 ≤ k < n` and `ps` has no duplicates and contains every pair
`(v, v)`, the bound of `build_feasible_iff` is met exactly when some `k` numbers below `n` have all
their pairs in `ps`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueWidth.Internal

open SimpleGraph

/-! ### The graph on the positions of a list -/

section Listed

variable {C U : Type} {us : List C} {adj : C → C → Bool}

-- The pairs `i < j` of positions whose entries pass a test.
def edgesOf (us : List C) (adj : C → C → Bool) : List (ℕ × ℕ) :=
  (us.zipIdx ×ˢ us.zipIdx).flatMap fun p =>
    if decide (p.1.2 < p.2.2) && adj p.1.1 p.2.1 then [(p.1.2, p.2.2)] else []

private theorem mem_edgesOf {i j : ℕ} : (i, j) ∈ edgesOf us adj ↔
    i < j ∧ ∃ c d, us[i]? = some c ∧ us[j]? = some d ∧ adj c d = true := by
  simp only [edgesOf, List.mem_flatMap, Prod.exists, List.mem_product,
    List.mem_zipIdx_iff_getElem?, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, i', d, j', ⟨hc, hd⟩, h⟩
    split at h
    · next h' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨h'.1, c, d, hc, hd, h'.2⟩
    · simp at h
  · rintro ⟨hij, c, d, hc, hd, h⟩
    exact ⟨c, i, d, j, ⟨hc, hd⟩, by simp [hij, h]⟩

private theorem edgesOf_nodup (us : List C) (adj : C → C → Bool) : (edgesOf us adj).Nodup := by
  have hz : us.zipIdx.Nodup := by
    apply List.Nodup.of_map Prod.snd
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have entry {p q : C × ℕ} (hp : p ∈ us.zipIdx) (hq : q ∈ us.zipIdx) (h : p.2 = q.2) : p = q := by
    have hp := List.mem_zipIdx_iff_getElem?.mp hp
    have hq := List.mem_zipIdx_iff_getElem?.mp hq
    rw [h, hq] at hp
    exact Prod.ext (Option.some.inj hp).symm h
  refine List.nodup_flatMap.mpr ⟨fun p _ => ?_, (hz.product hz).imp_of_mem ?_⟩
  · split <;> simp
  · rintro ⟨p, q⟩ ⟨p', q'⟩ hp hp' hne x hx hx'
    obtain ⟨h₁, h₂⟩ := List.mem_product.mp hp
    obtain ⟨h₁', h₂'⟩ := List.mem_product.mp hp'
    have at_pos {b : Bool} {y : ℕ × ℕ} (h : x ∈ if b then [y] else []) : x = y := by
      cases b <;> simp_all
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((at_pos hx).symm.trans (at_pos hx'))
    exact hne (by rw [entry h₁ h₁' e₁, entry h₂ h₂' e₂])

private theorem edgesOf_wellFormed (hu : us ≠ []) (adj : C → C → Bool) (t : ℕ) :
    WellFormed (us.length, edgesOf us adj, t) := by
  refine ⟨List.length_pos_iff.mpr hu, edgesOf_nodup us adj, ?_⟩
  rintro ⟨i, j⟩ h
  obtain ⟨hij, c, d, hc, hd, -⟩ := mem_edgesOf.mp h
  exact ⟨(List.getElem?_eq_some_iff.mp hc).1, (List.getElem?_eq_some_iff.mp hd).1, hij.ne,
    fun h => hij.not_gt (mem_edgesOf.mp h).1⟩

-- The positions of a duplicate-free list of codes carry the graph whose vertices it codes.
private theorem nonempty_iso_edgesOf {G : SimpleGraph U} {code : U → C}
    (hc : Function.Injective code) (hn : us.Nodup) (hm : ∀ c, c ∈ us ↔ ∃ u, code u = c)
    (ha : ∀ u v, adj (code u) (code v) = true ↔ G.Adj u v) (t : ℕ) :
    Nonempty (Graph (us.length, edgesOf us adj, t) ≃g G) := by
  choose f hf using fun i : Fin us.length => (hm us[i]).mp (List.getElem_mem i.isLt)
  have hb : Function.Bijective f := by
    constructor
    · intro i j h
      have : us[i] = us[j] := by rw [← hf i, ← hf j, h]
      exact Fin.ext ((hn.getElem_inj_iff).mp this)
    · intro u
      obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp ((hm (code u)).mpr ⟨u, rfl⟩)
      exact ⟨⟨i, hi⟩, hc ((hf _).trans h)⟩
  refine ⟨⟨Equiv.ofBijective f hb, fun {i j} => ?_⟩⟩
  change G.Adj (f i) (f j) ↔ i ≠ j ∧ ((i.val, j.val) ∈ edgesOf us adj ∨
    (j.val, i.val) ∈ edgesOf us adj)
  have get (i : Fin us.length) : us[i.val]? = some (code (f i)) := by
    rw [hf, List.getElem?_eq_getElem i.isLt]
    rfl
  have edge (i j : Fin us.length) :
      (i.val, j.val) ∈ edgesOf us adj ↔ i < j ∧ G.Adj (f i) (f j) := by
    rw [mem_edgesOf, get, get]
    constructor
    · rintro ⟨h, c, d, hc, hd, h'⟩
      obtain rfl := Option.some.inj hc
      obtain rfl := Option.some.inj hd
      exact ⟨h, (ha _ _).mp h'⟩
    · rintro ⟨h, h'⟩
      exact ⟨h, _, _, rfl, rfl, (ha _ _).mpr h'⟩
  rw [edge, edge]
  constructor
  · intro h
    have hne : i ≠ j := fun e => h.ne (congrArg f e)
    exact ⟨hne, (lt_or_gt_of_ne hne).imp (⟨·, h⟩) (⟨·, h.symm⟩)⟩
  · rintro ⟨_, h | h⟩
    · exact h.2
    · exact h.2.symm

end Listed

/-! ### Codes for the two cliques -/

-- A tag, two numbers and a copy number.
abbrev Code := ℕ × ℕ × ℕ × ℕ

-- The vertices of the first clique have the tags 0 and 1, those of the second the tags 2 and 3.
def codes (ns is js : List ℕ) (ps : List (ℕ × ℕ)) : List Code :=
  (ns ×ˢ is).map (fun p => (0, p.1, 0, p.2)) ++
    ((ps ×ˢ [0, 1, 2, 3]).map (fun p => (1, p.1.1, p.1.2, p.2)) ++
      ((ns ×ˢ js).map (fun p => (2, p.1, 0, p.2)) ++ is.map fun i => (3, 0, 0, i)))

-- The test for `cross`, on codes of a vertex of the first and a vertex of the second clique.
def crossTest (c d : Code) : Bool :=
  if decide (c.1 = 0) then decide (d.1 = 2) && decide (c.2.1 = d.2.1)
  else decide (d.1 = 3) || (decide (d.2.1 = c.2.1) || decide (d.2.1 = c.2.2.1))

-- The test for `twoCliques`.
def codeTest (c d : Code) : Bool :=
  if decide (c.1 < 2) then if decide (d.1 < 2) then !decide (c = d) else crossTest c d
  else if decide (d.1 < 2) then crossTest d c else !decide (c = d)

section Codes

variable {n a b : ℕ} {P : Type} {f : P → Fin n × Fin n}

private def code (f : P → Fin n × Fin n) :
    (Fin n × Fin a ⊕ P × Fin 4) ⊕ (Fin n × Fin b ⊕ Fin a) → Code
  | .inl (.inl (v, i)) => (0, v, 0, i)
  | .inl (.inr (p, i)) => (1, (f p).1, (f p).2, i)
  | .inr (.inl (v, i)) => (2, v, 0, i)
  | .inr (.inr i) => (3, 0, 0, i)

private theorem code_injective (hf : Function.Injective f) :
    Function.Injective (code (a := a) (b := b) f) := by
  rintro ((⟨v, i⟩ | ⟨p, i⟩) | (⟨v, i⟩ | i)) ((⟨v', i'⟩ | ⟨p', i'⟩) | (⟨v', i'⟩ | i')) h <;>
    obtain ⟨ht, h₁, h₂, h₃⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa only [code, Prod.mk.injEq] using h
  all_goals try exact absurd ht (by decide)
  · rw [Fin.ext h₁, Fin.ext h₃]
  · rw [hf (Prod.ext (Fin.ext h₁) (Fin.ext h₂)), Fin.ext h₃]
  · rw [Fin.ext h₁, Fin.ext h₃]
  · rw [Fin.ext h₃]

private theorem mem_codes {ps : List (ℕ × ℕ)}
    (hps : ∀ q, q ∈ ps ↔ ∃ p, ((f p).1.val, (f p).2.val) = q) {c : Code} :
    c ∈ codes (List.range n) (List.range a) (List.range b) ps ↔
      ∃ v, code (a := a) (b := b) f v = c := by
  have four (i : ℕ) : i ∈ [0, 1, 2, 3] ↔ i < 4 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  simp only [codes, List.mem_append, List.mem_map, Prod.exists, List.mem_product, List.mem_range,
    four, Sum.exists, code, Fin.exists_iff, hps]
  constructor
  · rintro (⟨v, i, ⟨hv, hi⟩, rfl⟩ | ⟨_, _, i, ⟨⟨p, hp⟩, hi⟩, rfl⟩ | ⟨v, i, ⟨hv, hi⟩, rfl⟩ |
      ⟨i, hi, rfl⟩)
    · exact .inl (.inl ⟨v, hv, i, hi, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact .inl (.inr ⟨p, i, hi, rfl⟩)
    · exact .inr (.inl ⟨v, hv, i, hi, rfl⟩)
    · exact .inr (.inr ⟨i, hi, rfl⟩)
  · rintro ((⟨v, hv, i, hi, rfl⟩ | ⟨p, i, hi, rfl⟩) | (⟨v, hv, i, hi, rfl⟩ | ⟨i, hi, rfl⟩))
    · exact .inl ⟨v, i, ⟨hv, hi⟩, rfl⟩
    · exact .inr (.inl ⟨_, _, i, ⟨⟨p, rfl⟩, hi⟩, rfl⟩)
    · exact .inr (.inr (.inl ⟨v, i, ⟨hv, hi⟩, rfl⟩))
    · exact .inr (.inr (.inr ⟨i, hi, rfl⟩))

private theorem codes_nodup {ns is js : List ℕ} {ps : List (ℕ × ℕ)} (hn : ns.Nodup)
    (hi : is.Nodup) (hj : js.Nodup) (hp : ps.Nodup) : (codes ns is js ps).Nodup := by
  have tags {l m : List Code} (hl : l.Nodup) (hm : m.Nodup) (t : ℕ) (ht : ∀ c ∈ l, c.1 = t)
      (ht' : ∀ c ∈ m, t < c.1) : (l ++ m).Nodup :=
    hl.append hm fun c hc hc' => (ht' c hc').ne' (ht c hc)
  refine tags ((hn.product hi).map ?_) (tags ((hp.product (by decide)).map ?_) (tags
    ((hn.product hj).map ?_) (hi.map ?_) 2 ?_ ?_) 1 ?_ ?_) 0 ?_ ?_
  · rintro ⟨u, i⟩ ⟨v, j⟩ h
    simpa using h
  · rintro ⟨⟨u, w⟩, i⟩ ⟨⟨v, x⟩, j⟩ h
    simpa [and_assoc] using h
  · rintro ⟨u, i⟩ ⟨v, j⟩ h
    simpa using h
  · intro i j h
    simpa using h
  all_goals
    simp only [List.mem_append, List.mem_map]
    grind

private theorem codeTest_code (hf : Function.Injective f)
    (x y : (Fin n × Fin a ⊕ P × Fin 4) ⊕ (Fin n × Fin b ⊕ Fin a)) :
    codeTest (code f x) (code f y) = true ↔
      (twoCliques (cross (I := Fin a) (J := Fin b) f)).Adj x y := by
  have cross_iff {c d : Code} : crossTest c d = true ↔ if c.1 = 0 then d.1 = 2 ∧ c.2.1 = d.2.1
      else d.1 = 3 ∨ d.2.1 = c.2.1 ∨ d.2.1 = c.2.2.1 := by
    unfold crossTest
    by_cases h : c.1 = 0 <;> simp [h]
  have test_iff {c d : Code} : codeTest c d = true ↔
      if c.1 < 2 then if d.1 < 2 then c ≠ d else crossTest c d = true
      else if d.1 < 2 then crossTest d c = true else c ≠ d := by
    unfold codeTest
    by_cases h : c.1 < 2 <;> by_cases h' : d.1 < 2 <;> simp [h, h']
  have low (x : Fin n × Fin a ⊕ P × Fin 4) : (code (b := b) f (.inl x)).1 < 2 := by
    rcases x with x | x <;> simp [code]
  have high (y : Fin n × Fin b ⊕ Fin a) : ¬ (code f (.inr y)).1 < 2 := by
    rcases y with y | y <;> simp [code]
  rcases x with x | x <;> rcases y with y | y
  · simp [test_iff, low, twoCliques, (code_injective hf).eq_iff]
  · simp only [test_iff, low, high, ite_true, ite_false, cross_iff, twoCliques]
    rcases x with x | x <;> rcases y with y | y <;> simp [code, cross, Fin.ext_iff]
  · simp only [test_iff, low, high, ite_true, ite_false, cross_iff, twoCliques]
    rcases x with x | x <;> rcases y with y | y <;> simp [code, cross, Fin.ext_iff]
  · simp [test_iff, high, twoCliques, (code_injective hf).eq_iff]

end Codes

/-! ### Codes for the tripled graph -/

-- `(c, c, 3)` is the center `c`, and `(c, d, i)` is the leaf number `i < 3` of `c` towards `d`.
abbrev Place := Code × Code × ℕ

def places (cs : List Code) : List Place :=
  cs.map (fun c => (c, c, 3)) ++ cs ×ˢ (cs ×ˢ [0, 1, 2])

-- The test for `triple`.
def placeTest (p q : Place) : Bool :=
  if decide (p.2.2 = 3) then !decide (q.2.2 = 3) && decide (q.1 = p.1)
  else if decide (q.2.2 = 3) then decide (p.1 = q.1)
  else decide (q = (p.2.1, p.1, p.2.2)) && codeTest p.1 p.2.1

section Places

variable {V : Type} {f : V → Code}

private def place (f : V → Code) : V ⊕ V × V × Fin 3 → Place
  | .inl v => (f v, f v, 3)
  | .inr p => (f p.1, f p.2.1, p.2.2.val)

private theorem place_injective (hf : Function.Injective f) :
    Function.Injective (place f) := by
  rintro (u | ⟨u, v, i⟩) (u' | ⟨u', v', i'⟩) h <;> simp only [place, Prod.mk.injEq] at h
  · rw [hf h.1]
  · exact (i'.isLt.ne h.2.2.symm).elim
  · exact (i.isLt.ne h.2.2).elim
  · rw [hf h.1, hf h.2.1, Fin.ext h.2.2]

private theorem mem_places {cs : List Code} (hc : ∀ c, c ∈ cs ↔ ∃ v, f v = c) {p : Place} :
    p ∈ places cs ↔ ∃ v, place f v = p := by
  obtain ⟨c, d, i⟩ := p
  have three : i ∈ [0, 1, 2] ↔ i < 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  simp only [places, List.mem_append, List.mem_map, List.mem_product, three, hc, Prod.mk.injEq]
  constructor
  · rintro (⟨_, ⟨v, rfl⟩, rfl, rfl, rfl⟩ | ⟨⟨u, rfl⟩, ⟨v, rfl⟩, hi⟩)
    · exact ⟨.inl v, rfl⟩
    · exact ⟨.inr (u, v, ⟨i, hi⟩), rfl⟩
  · rintro ⟨v | ⟨u, v, i⟩, h⟩ <;> simp only [place, Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h
    · exact .inl ⟨_, ⟨v, rfl⟩, rfl, rfl, rfl⟩
    · exact .inr ⟨⟨u, rfl⟩, ⟨v, rfl⟩, i.isLt⟩

private theorem places_nodup {cs : List Code} (hc : cs.Nodup) : (places cs).Nodup := by
  refine List.Nodup.append (hc.map fun c d h => congrArg Prod.fst h)
    (hc.product (hc.product (by decide))) fun p hp hq => ?_
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
  exact absurd (List.mem_product.mp (List.mem_product.mp hq).2).2 (by decide)

private theorem placeTest_place {G : SimpleGraph V} (hf : Function.Injective f)
    (h : ∀ u v, codeTest (f u) (f v) = true ↔ G.Adj u v) (x y : V ⊕ V × V × Fin 3) :
    placeTest (place f x) (place f y) = true ↔ (triple G).Adj x y := by
  have test_iff {p q : Place} : placeTest p q = true ↔
      if p.2.2 = 3 then q.2.2 ≠ 3 ∧ q.1 = p.1 else if q.2.2 = 3 then p.1 = q.1
      else q = (p.2.1, p.1, p.2.2) ∧ codeTest p.1 p.2.1 = true := by
    unfold placeTest
    by_cases h : p.2.2 = 3 <;> by_cases h' : q.2.2 = 3 <;> simp [h, h']
  have ne (i : Fin 3) : i.val ≠ 3 := i.isLt.ne
  rcases x with u | ⟨u, v, i⟩ <;> rcases y with u' | ⟨u', v', i'⟩ <;>
    simp [test_iff, place, triple, ne, hf.eq_iff, h, Fin.ext_iff]

end Places

/-! ### The instance -/

def build (ns is js : List ℕ) (ps : List (ℕ × ℕ)) (t : ℕ) : CliqueWidthInstance :=
  let us := places (codes ns is js ps)
  (us.length, edgesOf us placeTest, t)

variable {n a k : ℕ} {ps : List (ℕ × ℕ)}

theorem build_wellFormed (hps : ps ≠ []) (ns is js : List ℕ) (t : ℕ) :
    WellFormed (build ns is js ps t) := by
  apply edgesOf_wellFormed
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hps
  have : (1, p.1, p.2, 0) ∈ codes ns is js ps := List.mem_append_right _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun p => (1, p.1.1, p.1.2, p.2)) (a := (p, 0))
      (List.mem_product.mpr ⟨hp, by simp⟩)))
  exact List.ne_nil_of_mem (List.mem_append_left _ (List.mem_map_of_mem this))

theorem build_feasible_iff (ha : a + 4 = 4 * k ^ 2) (hk : 1 ≤ k) (hn : k < n) (hd : ps.Nodup)
    (hps : ∀ p ∈ ps, p.1 < n ∧ p.2 < n) (hdiag : ∀ v < n, (v, v) ∈ ps) :
    CliqueWidthFeasible (build (List.range n) (List.range a) (List.range (a + 4)) ps
        (n * a + 4 * ps.length + a + 4 * k + 3)) ↔
      ∃ C : Finset (Fin n), C.card = k ∧ ∀ u ∈ C, ∀ w ∈ C, (u.val, w.val) ∈ ps := by
  let f (p : Fin ps.length) : Fin n × Fin n :=
    (⟨ps[p].1, (hps _ (List.getElem_mem p.isLt)).1⟩, ⟨ps[p].2, (hps _ (List.getElem_mem p.isLt)).2⟩)
  have hf : Function.Injective f := by
    intro p q h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact Fin.ext ((hd.getElem_inj_iff).mp (Prod.ext (Fin.mk.inj h₁) (Fin.mk.inj h₂)))
  have hf' (q : ℕ × ℕ) : q ∈ ps ↔ ∃ p, ((f p).1.val, (f p).2.val) = q := by
    rw [List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨p, h⟩ => ⟨p, p.isLt, h⟩⟩
  have range (u w : Fin n) : (u, w) ∈ Set.range f ↔ (u.val, w.val) ∈ ps := by
    rw [hf']
    simp only [Set.mem_range, Prod.ext_iff, Fin.ext_iff]
  have hJ : Fintype.card (Fin (a + 4)) = Fintype.card (Fin a) + 4 := by simp
  have hI : Fintype.card (Fin a) + 4 = 4 * k ^ 2 := by simpa using ha
  have z : Fin n := ⟨0, by omega⟩
  have p₀ : Fin ps.length := ⟨0, List.length_pos_iff_exists_mem.mpr ⟨_, hdiag z z.isLt⟩⟩
  have hA : Nontrivial (Fin n × Fin a ⊕ Fin ps.length × Fin 4) :=
    ⟨.inr (p₀, 0), .inr (p₀, 1), by simp⟩
  have hB : Nontrivial (Fin n × Fin (a + 4) ⊕ Fin a) :=
    ⟨.inl (z, 0), .inl (z, 1), by simp⟩
  have hw : width (Fintype.card (Fin n)) (Fintype.card (Fin ps.length)) (Fintype.card (Fin a)) k =
      n * a + 4 * ps.length + a + 4 * k := by simp [width]
  obtain ⟨iso⟩ := nonempty_iso_edgesOf (place_injective (code_injective (a := a) (b := a + 4) hf))
    (places_nodup (codes_nodup List.nodup_range List.nodup_range List.nodup_range hd))
    (fun p => mem_places fun c => mem_codes hf') (placeTest_place (code_injective hf)
      (codeTest_code hf)) (n * a + 4 * ps.length + a + 4 * k + 3)
  constructor
  · rintro ⟨W, H, l, hg, ⟨e⟩⟩
    have chain : HasChain (cross f) (n * a + 4 * ps.length + a + 4 * k + 3) :=
      hasChain_of_generated hg (iso.symm.trans e)
    rw [← hw] at chain
    obtain ⟨C, hC, h⟩ := exists_clique_of_hasChain hJ hI hk hf (by simpa using hn) chain
    exact ⟨C, hC, fun u hu w hw => (range u w).mp (h u hu w hw)⟩
  · rintro ⟨C, hC, h⟩
    have chain := hasChain_of_clique hJ hI (fun v => (range v v).mpr (hdiag v v.isLt)) hC
      fun u hu w hw => (range u w).mpr (h u hu w hw)
    have hc := card_first_le (N := Fin n) (I := Fin a) (P := Fin ps.length) k
    rw [hw] at chain hc
    obtain ⟨W, H, l, hg, ⟨e⟩⟩ := generated_of_hasChain hc chain
    exact ⟨W, H, l, hg, ⟨iso.trans e⟩⟩

end MetaMathlibExt.Complexity.NPComplete.CliqueWidth.Internal
