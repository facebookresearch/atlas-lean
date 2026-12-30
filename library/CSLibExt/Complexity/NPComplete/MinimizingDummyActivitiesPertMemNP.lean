/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimizingDummyActivitiesPertDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS belongs to NP

The task count is binary. We give arcs only for tasks incident to precedences. Every event
on a path from one task's end to another's start belongs to such a task: it is itself a start
or an end, so one of the two subpaths witnesses a precedence. Conversely the omitted tasks can
be restored on fresh, disjoint pairs of events.

The certificate lists task triples, dummy arcs and two strict reachability relations. In a
finite strict order, requiring each related pair to be an edge or to extend a related pair by
one edge rules out spurious reachability. The tests quantify only over lists in the input and
certificate, using frame loops that accept noncanonical encodings as well.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert

open MetaMathlibExt BitstringEncoding Computability Relation
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open DecodedInputTests
open MinimumEquivalentDigraph (exists_polyNodupPairs size_decodeNat_le)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Rows := List (ℕ × ℕ × ℕ)
private abbrev Cert := Rows × Edges × Edges × Edges
private abbrev Inst := MinimizingDummyActivitiesInstance

private def event (T : Rows) (x : ℕ) : Prop := ∃ t ∈ T, t.2.1 = x ∨ t.2.2 = x

private def network (T : Rows) (D : Edges) (x y : ℕ) : Prop :=
  (x, y) ∈ D ∨ ∃ t ∈ T, t.2 = (x, y)

/-- Strict order check, with a justification for every entry. Inclusion of all edges is
checked separately. -/
private def justified (r : ℕ → ℕ → Prop) (R : Edges) : Prop :=
  ∀ e ∈ R, ¬ e.1 = e.2 ∧ (∀ f ∈ R, e.2 = f.1 → (e.1, f.2) ∈ R) ∧
    (r e.1 e.2 ∨ ∃ f ∈ R, f.1 = e.1 ∧ r f.2 e.2)

private def check (i : Inst) (T : Rows) (D R S : Edges) : Prop :=
  i.2.1.Nodup ∧ 0 < i.2.2 ∧ ¬ i.1 < i.2.2 ∧ ¬ i.2.2 < D.length ∧
  (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ (∃ t ∈ T, t.1 = e.1) ∧
    (∃ t ∈ T, t.1 = e.2) ∧ e ∈ R) ∧
  (∀ d ∈ D, event T d.1 ∧ event T d.2 ∧ d ∈ S) ∧
  (∀ t ∈ T, t.1 < i.1 ∧ t.2 ∈ S ∧ ∀ u ∈ T,
    (t.1 = u.1 ↔ t.2 = u.2) ∧
    ((u.2.1 = t.2.2 ∨ (t.2.2, u.2.1) ∈ S) ↔ (t.1, u.1) ∈ R)) ∧
  justified (fun x y => (x, y) ∈ i.2.1) R ∧ justified (network T D) S

private theorem exact_order {r : ℕ → ℕ → Prop} {R : Edges} (h : justified r R)
    (he : ∀ x y, r x y → (x, y) ∈ R) :
    (∀ x, ¬ TransGen r x x) ∧ ∀ x y, TransGen r x y ↔ (x, y) ∈ R := by
  have tr (x y z : ℕ) (a : (x, y) ∈ R) (b : (y, z) ∈ R) : (x, z) ∈ R :=
    (h _ a).2.1 _ b rfl
  have sub (x y : ℕ) (p : TransGen r x y) : (x, y) ∈ R := by
    induction p with
    | single a => exact he _ _ a
    | tail _ b ih => exact tr _ _ _ ih (he _ _ b)
  refine ⟨fun x p => (h _ (sub x x p)).1 rfl, fun x y => ⟨sub x y, ?_⟩⟩
  let V := (R.map Prod.snd).toFinset
  let lt (a b : ↥V) := (a.val, b.val) ∈ R
  let : IsTrans _ lt := ⟨fun _ _ _ => tr _ _ _⟩
  let : Std.Irrefl lt := ⟨fun _ a => (h _ a).1 rfl⟩
  have mem {a b : ℕ} (ab : (a, b) ∈ R) : b ∈ V :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, ab, rfl⟩)
  intro xy
  suffices ∀ b : ↥V, (x, b.val) ∈ R → TransGen r x b.val from this ⟨y, mem xy⟩ xy
  intro b
  induction b using (Finite.wellFounded_of_trans_of_irrefl lt).induction with
  | h b ih =>
    intro xb
    rcases (h _ xb).2.2 with a | ⟨⟨c, d⟩, cd, eq, db⟩
    · exact .single a
    · change c = x at eq
      subst c
      exact .tail (ih ⟨d, mem cd⟩ (he _ _ db) cd) db

private theorem justify {r : ℕ → ℕ → Prop} {R : Edges} (ha : ∀ x, ¬ TransGen r x x)
    (hr : ∀ x y, TransGen r x y ↔ (x, y) ∈ R) : justified r R := by
  rintro ⟨x, y⟩ xy
  have p := (hr x y).2 xy
  refine ⟨fun (e : x = y) => ha x (e.symm ▸ p), ?_, ?_⟩
  · rintro ⟨a, b⟩ ab (e : y = a)
    subst a
    exact (hr x b).1 (p.trans ((hr y b).2 ab))
  · rcases p with a | ⟨q, a⟩
    · exact Or.inl a
    · exact Or.inr ⟨_, (hr _ _).1 q, rfl, a⟩

/-- A path whose edges all come from an injective relabelling comes from a path. -/
private theorem reflect_path {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {f : α → β} (hf : Function.Injective f)
    (h : ∀ a b, s a b → ∃ x y, f x = a ∧ f y = b ∧ r x y)
    {a b} (p : TransGen s a b) : ∃ x y, f x = a ∧ f y = b ∧ TransGen r x y := by
  induction p with
  | single e =>
    obtain ⟨x, y, rfl, rfl, e'⟩ := h _ _ e
    exact ⟨x, y, rfl, rfl, .single e'⟩
  | tail _ e ih =>
    obtain ⟨x, y, rfl, rfl, p⟩ := ih
    obtain ⟨u, v, eu, rfl, e'⟩ := h _ _ e
    obtain rfl := hf eu
    exact ⟨x, v, rfl, rfl, .tail p e'⟩

private theorem reflect_refl {α β : Type} {r : α → α → Prop} {s : β → β → Prop}
    {f : α → β} (hf : Function.Injective f)
    (h : ∀ a b, s a b → ∃ x y, f x = a ∧ f y = b ∧ r x y)
    {x y} (p : ReflTransGen s (f x) (f y)) : ReflTransGen r x y := by
  rcases reflTransGen_iff_eq_or_transGen.mp p with e | q
  · rw [hf e]
  obtain ⟨a, b, ea, eb, q'⟩ := reflect_path hf h q
  rw [← hf ea, ← hf eb]
  exact q'.to_reflTransGen

private theorem graph_path {i : Inst} (hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1)
    {x y} (p : TransGen (fun a b => (a, b) ∈ i.2.1) x y) :
    ∃ u v, u.val = x ∧ v.val = y ∧ TransGen (Graph i).Adj u v := by
  apply reflect_path (f := Fin.val) Fin.val_injective _ p
  intro a b ab
  exact ⟨⟨a, (hb _ ab).1⟩, ⟨b, (hb _ ab).2⟩, rfl, rfl, ab⟩

/-! ### Restoring omitted tasks -/

/-- Number the finitely many endpoints of an abstract network, retaining only arcs between
endpoints. -/
private theorem number_events {α : Type} {i : Inst} (f : Fin i.1 → α × α)
    (A : Finset (α × α)) (hinj : Function.Injective f) (ht : ∀ u, f u ∈ A)
    (hc : A.card ≤ i.1 + i.2.2) (ha : ∀ x, ¬ TransGen (fun a b => (a, b) ∈ A) x x)
    (hp : ∀ u v, ReflTransGen (fun a b => (a, b) ∈ A) (f u).2 (f v).1 ↔
      TransGen (Graph i).Adj u v)
    (hd : ∀ e ∈ A, (∃ u, (f u).1 = e.1 ∨ (f u).2 = e.1) ∧
      ∃ u, (f u).1 = e.2 ∨ (f u).2 = e.2) : MinimizingDummyActivitiesFeasible i := by
  classical
  let V := Finset.univ.image (fun u => (f u).1) ∪ Finset.univ.image (fun u => (f u).2)
  have mem (x) : x ∈ V ↔ ∃ u, (f u).1 = x ∨ (f u).2 = x := by
    simp [V, exists_or]
  let g (j : Fin V.card) : α := (V.equivFin.symm j).val
  have inj : Function.Injective g := fun _ _ e => V.equivFin.symm.injective (Subtype.ext e)
  have pre (x) (hx : x ∈ V) : ∃ j, g j = x := ⟨V.equivFin ⟨x, hx⟩, by simp [g]⟩
  choose l hl using fun u => pre (f u).1 ((mem _).2 ⟨u, .inl rfl⟩)
  choose r hr using fun u => pre (f u).2 ((mem _).2 ⟨u, .inr rfl⟩)
  let B := Finset.univ.filter fun p : Fin V.card × Fin V.card => (g p.1, g p.2) ∈ A
  have edge (x y) : (x, y) ∈ B ↔ (g x, g y) ∈ A := by simp [B]
  refine ⟨V.card, l, r, B, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨u, h | h⟩ := (mem (g j)).1 (V.equivFin.symm j).property
    · exact ⟨u, .inl (inj ((hl u).trans h))⟩
    · exact ⟨u, .inr (inj ((hr u).trans h))⟩
  · intro u
    rw [edge, hl, hr]
    exact ht u
  · intro u v e
    apply hinj
    have := congrArg (Prod.map g g) e
    simpa [hl, hr] using this
  · refine le_trans (Finset.card_le_card_of_injOn (Prod.map g g) ?_ ?_) hc
    · exact fun p h => (edge p.1 p.2).1 h
    · exact fun _ _ _ _ e => Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e))
  · exact fun j p => ha _ (TransGen.lift g (fun x y => (edge x y).1) _ _ p)
  · intro u v
    rw [← hp, ← hr, ← hl]
    refine ⟨ReflTransGen.lift g (fun x y => (edge x y).1) _ _, reflect_refl inj ?_⟩
    intro a b ab
    obtain ⟨x, hx⟩ := pre a ((mem a).2 (hd _ ab).1)
    obtain ⟨y, hy⟩ := pre b ((mem b).2 (hd _ ab).2)
    exact ⟨x, y, hx, hy, (edge x y).2 (by rwa [hx, hy])⟩

private theorem sound {i : Inst} {T : Rows} {D R S : Edges} (ok : check i T D R S) :
    WellFormed i ∧ MinimizingDummyActivitiesFeasible i := by
  classical
  obtain ⟨hn, hk, hkn, hdk, he, hd, ht, jr, js⟩ := ok
  obtain ⟨ac, er⟩ := exact_order jr (fun _ _ e => (he _ e).2.2.2.2)
  obtain ⟨an, es⟩ := exact_order js (by
    rintro x y (d | ⟨t, h, eq⟩)
    · exact (hd _ d).2.2
    · exact eq ▸ (ht _ h).2.1)
  have liftG (u v) (p : TransGen (Graph i).Adj u v) : (u.val, v.val) ∈ R :=
    (er _ _).1 (TransGen.lift Fin.val (fun _ _ e => e) _ _ p)
  have hb : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 := fun e h => ⟨(he e h).1, (he e h).2.1⟩
  refine ⟨⟨hn, hb, fun u p => ac _ ((er _ _).2 (liftG u u p)), hk, not_lt.mp hkn⟩, ?_⟩
  let L : ℕ → ℕ ⊕ (Fin i.1 × Bool) := Sum.inl
  let U (v : Fin i.1) (b : Bool) : ℕ ⊕ (Fin i.1 × Bool) := Sum.inr (v, b)
  have row (u : Fin i.1) : ∃ p : (ℕ ⊕ (Fin i.1 × Bool)) × (ℕ ⊕ (Fin i.1 × Bool)),
      (∀ t ∈ T, t.1 = u.val → p = (L t.2.1, L t.2.2)) ∧
      ((∃ t ∈ T, t.1 = u.val ∧ p = (L t.2.1, L t.2.2)) ∨ p = (U u false, U u true)) := by
    by_cases h : ∃ t ∈ T, t.1 = u.val
    · obtain ⟨t, a, b⟩ := h
      refine ⟨_, ?_, Or.inl ⟨t, a, b, rfl⟩⟩
      intro s c d
      rw [((ht _ a).2.2 _ c).1.mp (b.trans d.symm)]
    · exact ⟨_, fun t a b => (h ⟨t, a, b⟩).elim, Or.inr rfl⟩
  choose f hf using row
  have listed (t) (h : t ∈ T) : f ⟨t.1, (ht t h).1⟩ = (L t.2.1, L t.2.2) :=
    (hf _).1 t h rfl
  let A := Finset.univ.image f ∪ D.toFinset.image (Prod.map L L)
  let a (x y : ℕ ⊕ (Fin i.1 × Bool)) := (x, y) ∈ A
  have task (u) : f u ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))
  have edge (x y) (e : a x y) :
      (∃ j k, x = L j ∧ y = L k ∧ network T D j k) ∨
        ∃ u, x = U u false ∧ y = U u true := by
    rcases Finset.mem_union.mp e with h | h
    · obtain ⟨u, -, hu⟩ := Finset.mem_image.mp h
      rcases (hf u).2 with ⟨t, b, -, c⟩ | c
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.symm.trans c)
        exact .inl ⟨_, _, rfl, rfl, .inr ⟨t, b, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hu.symm.trans c)
        exact .inr ⟨u, rfl, rfl⟩
    · obtain ⟨⟨j, k⟩, d, eq⟩ := Finset.mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq.symm
      exact .inl ⟨_, _, rfl, rfl, .inl (List.mem_toFinset.mp d)⟩
  have path (x y) (p : TransGen a x y) :
      (∃ j k, x = L j ∧ y = L k ∧ (j, k) ∈ S) ∨ ∃ u, x = U u false ∧ y = U u true := by
    induction p with
    | single e =>
      rcases edge _ _ e with ⟨j, k, rfl, rfl, q⟩ | h
      · exact .inl ⟨j, k, rfl, rfl, (es _ _).1 (.single q)⟩
      · exact .inr h
    | tail _ e ih =>
      rcases ih with ⟨j, k, rfl, rfl, q⟩ | ⟨u, rfl, rfl⟩ <;>
        rcases edge _ _ e with ⟨b, c, eq, rfl, bc⟩ | ⟨v, eq, rfl⟩ <;>
        simp only [L, U, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, and_false] at eq
      subst b
      exact .inl ⟨j, c, rfl, rfl, (es _ _).1 (.tail ((es _ _).2 q) bc)⟩
  have liftN : network T D ≤ Function.onFun a L := by
    rintro x y (d | ⟨t, h, eq⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem (Prod.map L L)
        (List.mem_toFinset.mpr d))
    · have := task ⟨t.1, (ht t h).1⟩
      rw [listed t h, eq] at this
      exact this
  refine number_events f A ?_ task ?_ ?_ ?_ ?_
  · intro u v eq
    rcases (hf u).2 with ⟨t, b, c, d⟩ | d <;> rcases (hf v).2 with ⟨s, e, g, j⟩ | j <;>
      simp only [d, j, L, U, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        and_self, and_true] at eq
    · apply Fin.ext
      exact c.symm.trans ((((ht _ b).2.2 _ e).1.mpr (Prod.ext eq.1 eq.2)).trans g)
    · exact eq
  · refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans ((List.toFinset_card_le _).trans (not_lt.mp hdk))
  · intro x p
    rcases path _ _ p with ⟨j, k, rfl, e, jk⟩ | ⟨u, rfl, e⟩
    · obtain rfl := Sum.inl.inj e
      exact an _ ((es _ _).2 jk)
    · simp [U] at e
  · intro u v
    constructor
    · intro p
      have rr : (u.val, v.val) ∈ R := by
        rcases (hf u).2 with ⟨t, b, c, d⟩ | d <;> rcases (hf v).2 with ⟨s, e, g, j⟩ | j <;>
          rw [d, j] at p <;> rcases reflTransGen_iff_eq_or_transGen.mp p with eq | q
        all_goals
          first
          | simp only [L, U, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
              and_false] at eq
          | rcases path _ _ q with ⟨m, n, hm, hn, mn⟩ | ⟨w, hm, hn⟩ <;>
              simp only [L, U, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq,
                and_false] at hm hn
        · rw [← c, ← g]
          exact ((ht _ b).2.2 _ e).2.mp (.inl eq)
        · rw [← c, ← g]
          exact ((ht _ b).2.2 _ e).2.mp (.inr (by rw [hm, hn]; exact mn))
      obtain ⟨a', b', ea, eb, q⟩ := graph_path hb ((er _ _).2 rr)
      rwa [Fin.ext ea, Fin.ext eb] at q
    · intro p
      obtain ⟨w, uw, -⟩ := TransGen.head'_iff.mp p
      obtain ⟨z, -, zv⟩ := TransGen.tail'_iff.mp p
      obtain ⟨t, b, c⟩ := (he (u.val, w.val) uw).2.2.1
      obtain ⟨s, e, g⟩ := (he (z.val, v.val) zv).2.2.2.1
      rw [(hf u).1 _ b c, (hf v).1 _ e g]
      apply ReflTransGen.lift L liftN
      apply reflTransGen_iff_eq_or_transGen.mpr
      rw [es, ((ht _ b).2.2 _ e).2, c, g]
      exact liftG _ _ p
  · have used (x) (h : event T x) : ∃ u, (f u).1 = L x ∨ (f u).2 = L x := by
      obtain ⟨t, b, c⟩ := h
      refine ⟨⟨_, (ht _ b).1⟩, ?_⟩
      rw [listed _ b]
      exact c.imp (congrArg L) (congrArg L)
    intro e h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨⟨u, .inl rfl⟩, ⟨u, .inr rfl⟩⟩
    · obtain ⟨d, b, rfl⟩ := Finset.mem_image.mp h
      have := hd _ (List.mem_toFinset.mp b)
      exact ⟨used _ this.1, used _ this.2.1⟩

/-! ### Restriction to incident tasks -/

private def within (V : Finset ℕ) (E : Edges) : Prop :=
  ∀ e ∈ E, e.1 ∈ V ∧ e.2 ∈ V

private theorem table (V : Finset ℕ) (r : ℕ → ℕ → Prop)
    (h : ∀ a b, r a b → a ∈ V ∧ b ∈ V) :
    ∃ R : Edges, (∀ a b, TransGen r a b ↔ (a, b) ∈ R) ∧ R.Nodup ∧ within V R := by
  classical
  let B := (V ×ˢ V).filter (fun e => TransGen r e.1 e.2)
  refine ⟨B.toList, ?_, Finset.nodup_toList _, ?_⟩
  · intro a b
    simp only [B, Finset.mem_toList, Finset.mem_filter, Finset.mem_product]
    refine ⟨fun p => ⟨?_, p⟩, And.right⟩
    obtain ⟨x, hx, -⟩ := TransGen.head'_iff.mp p
    obtain ⟨y, -, hy⟩ := TransGen.tail'_iff.mp p
    exact ⟨(h _ _ hx).1, (h _ _ hy).2⟩
  · exact fun _ e => Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_toList.mp e)).1

/-- Every walk between task endpoints can be projected if its edges on that walk can. -/
private theorem project_walk {α : Type} {r : α → α → Prop} {s : ℕ → ℕ → Prop}
    {a b : α} (f : α → ℕ) (p : ReflTransGen r a b)
    (h : ∀ x y, ReflTransGen r a x → r x y → ReflTransGen r y b → s (f x) (f y)) :
    ReflTransGen s (f a) (f b) := by
  induction p with
  | refl => exact .refl
  | tail q e ih =>
    exact .tail (ih fun x y p' e' q' => h x y p' e' (.tail q' e)) (h _ _ q e .refl)

private def small (i : Inst) (E : Edges) : Prop :=
  E.length ≤ (4 * i.2.1.length) ^ 2 ∧ ∀ e ∈ E, e.1 < 2 * i.1 ∧ e.2 < 2 * i.1

private theorem small_of_within {V : Finset ℕ} {i : Inst} (hc : V.card ≤ 4 * i.2.1.length)
    (hv : ∀ x ∈ V, x < 2 * i.1) {E : Edges} (hn : E.Nodup) (hw : within V E) : small i E := by
  refine ⟨?_, fun e h => ⟨hv _ (hw e h).1, hv _ (hw e h).2⟩⟩
  have sub : E.toFinset ⊆ V ×ˢ V :=
    fun e he => Finset.mem_product.mpr (hw e (List.mem_toFinset.mp he))
  rw [← List.toFinset_card_of_nodup hn, pow_two]
  exact (Finset.card_le_card sub).trans (by rw [Finset.card_product]; exact Nat.mul_le_mul hc hc)

private theorem complete {i : Inst} (hw : WellFormed i) (hf : MinimizingDummyActivitiesFeasible i) :
    ∃ T D R S, check i T D R S ∧ T.length ≤ 2 * i.2.1.length ∧
      (∀ t ∈ T, t.1 < i.1 ∧ t.2.1 < 2 * i.1 ∧ t.2.2 < 2 * i.1) ∧
      small i D ∧ small i R ∧ small i S := by
  classical
  obtain ⟨hn, hb, ac, hk, hk'⟩ := hw
  obtain ⟨m, l, r, A, cover, task, inj, budget, dag, paths⟩ := hf
  let X := (i.2.1.map Prod.fst ++ i.2.1.map Prod.snd).toFinset
  have xEdge (e) (he : e ∈ i.2.1) : e.1 ∈ X ∧ e.2 ∈ X :=
    ⟨List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem he)),
      List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem he))⟩
  have xLt (x) (hx : x ∈ X) : x < 2 * i.1 := by
    rcases List.mem_append.mp (List.mem_toFinset.mp hx) with h | h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      have := (hb e he).1
      omega
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      have := (hb e he).2
      omega
  have xcard : X.card ≤ 2 * i.2.1.length :=
    (List.toFinset_card_le _).trans (by simp [two_mul])
  let P := Finset.univ.filter (fun u : Fin i.1 => u.val ∈ X)
  have pm (u : Fin i.1) : u ∈ P ↔ u.val ∈ X := by simp [P]
  have pc : P.card ≤ 2 * i.2.1.length :=
    (Finset.card_le_card_of_injOn Fin.val (fun u h => (pm u).1 h)
      Fin.val_injective.injOn).trans xcard
  let V := P.image l ∪ P.image r
  have vm (x) : x ∈ V ↔ ∃ u ∈ P, l u = x ∨ r u = x := by
    simp only [V, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
  have vc : V.card ≤ 4 * i.2.1.length := by
    have h := (Finset.card_union_le (P.image l) (P.image r)).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    exact h.trans (by omega)
  have mc : m ≤ 2 * i.1 := by
    let g (p : Fin i.1 × Bool) := if p.2 then r p.1 else l p.1
    have sur : Function.Surjective g := by
      intro x
      obtain ⟨u, h | h⟩ := cover x
      · exact ⟨(u, false), h⟩
      · exact ⟨(u, true), h⟩
    simpa [mul_comm] using Fintype.card_le_of_surjective g sur
  let Y := V.image Fin.val
  have yc : Y.card ≤ 4 * i.2.1.length := Finset.card_image_le.trans vc
  have yLt (x) (h : x ∈ Y) : x < 2 * i.1 := by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
    exact a.isLt.trans_le mc
  let row (u : Fin i.1) := (u.val, (l u).val, (r u).val)
  let T := (P.image row).toList
  have tm (t) : t ∈ T ↔ ∃ u ∈ P, row u = t := by simp [T]
  have tr (u) (hu : u ∈ P) : row u ∈ T := (tm _).2 ⟨u, hu, rfl⟩
  have useV (x) (hx : x ∈ V) : event T x.val := by
    obtain ⟨u, hu, e⟩ := (vm _).1 hx
    exact ⟨_, tr u hu, e.imp (congrArg Fin.val) (congrArg Fin.val)⟩
  let B := Finset.univ.image (fun u => (l u, r u))
  let F := (A \ B).filter (fun e => e.1 ∈ V ∧ e.2 ∈ V)
  let D := (F.image (Prod.map Fin.val Fin.val)).toList
  have dm (e) : e ∈ D ↔ ∃ d ∈ F, Prod.map Fin.val Fin.val d = e := by simp [D]
  have dc : D.length ≤ i.2.2 := by
    have sub : B ⊆ A := Finset.image_subset_iff.mpr (fun u _ => task u)
    have cb : B.card = i.1 := by rw [Finset.card_image_of_injective _ inj]; simp
    rw [Finset.length_toList]
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    rw [Finset.card_sdiff_of_subset sub, cb]
    omega
  have dv (e) (he : e ∈ D) : event T e.1 ∧ event T e.2 := by
    obtain ⟨d, h, rfl⟩ := (dm e).1 he
    obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp h
    exact ⟨useV _ h₁, useV _ h₂⟩
  have ev (x) (hx : event T x) : x ∈ Y := by
    obtain ⟨t, h, e⟩ := hx
    obtain ⟨u, hu, rfl⟩ := (tm _).1 h
    rcases e with e | e
    · exact Finset.mem_image.mpr ⟨l u, (vm _).2 ⟨u, hu, Or.inl rfl⟩, e⟩
    · exact Finset.mem_image.mpr ⟨r u, (vm _).2 ⟨u, hu, Or.inr rfl⟩, e⟩
  have dw : within Y D := fun e h => ⟨ev _ (dv e h).1, ev _ (dv e h).2⟩
  let a (x y : Fin m) := (x, y) ∈ A
  have back (x y) (p : network T D x y) : ∃ b c, b.val = x ∧ c.val = y ∧ a b c := by
    rcases p with h | ⟨t, h, e⟩
    · obtain ⟨⟨b, c⟩, hd, eq⟩ := (dm _).1 h
      exact ⟨b, c, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2,
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).1⟩
    · obtain ⟨u, -, rfl⟩ := (tm _).1 h
      exact ⟨l u, r u, (Prod.mk.inj e).1, (Prod.mk.inj e).2, task u⟩
  have na (x) (p : TransGen (network T D) x x) : False := by
    obtain ⟨u, v, eu, ev', q⟩ := reflect_path Fin.val_injective back p
    obtain rfl := Fin.ext (eu.trans ev'.symm)
    exact dag _ q
  have reach (u v) : ReflTransGen (network T D) (r u).val (l v).val ↔
      TransGen (Graph i).Adj u v := by
    rw [← paths]
    refine ⟨reflect_refl Fin.val_injective back, fun p => project_walk Fin.val p ?_⟩
    intro x y px xy py
    have activeL (z) (hz : ReflTransGen a (r u) (l z)) : z ∈ P := by
      obtain ⟨w, -, e⟩ := TransGen.tail'_iff.mp ((paths u z).1 hz)
      exact (pm z).2 (xEdge (w.val, z.val) e).2
    have activeR (z) (hz : ReflTransGen a (r z) (l v)) : z ∈ P := by
      obtain ⟨w, e, -⟩ := TransGen.head'_iff.mp ((paths z v).1 hz)
      exact (pm z).2 (xEdge (z.val, w.val) e).1
    have onPath (b) (p₁ : ReflTransGen a (r u) b) (p₂ : ReflTransGen a b (l v)) : b ∈ V := by
      obtain ⟨z, h | h⟩ := cover b
      · exact (vm _).2 ⟨z, activeL _ (h.symm ▸ p₁), .inl h⟩
      · exact (vm _).2 ⟨z, activeR _ (h.symm ▸ p₂), .inr h⟩
    by_cases h : (x, y) ∈ B
    · obtain ⟨z, -, e⟩ := Finset.mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact .inr ⟨_, tr z (activeL z px), rfl⟩
    · exact .inl ((dm _).2 ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨xy, h⟩,
        onPath x px (.head xy py), onPath y (.tail px xy) py⟩, rfl⟩)
  obtain ⟨R, er, nr, wr⟩ := table X (fun x y => (x, y) ∈ i.2.1) (fun _ _ => xEdge _)
  obtain ⟨S, es, ns, ws⟩ := table Y (network T D) (by
    rintro x y (d | ⟨t, h, e⟩)
    · exact dw _ d
    · exact ⟨ev _ ⟨t, h, .inl (congrArg Prod.fst e)⟩, ev _ ⟨t, h, .inr (congrArg Prod.snd e)⟩⟩)
  refine ⟨T, D, R, S, ?_, ?_, ?_, small_of_within yc yLt (Finset.nodup_toList _) dw,
    small_of_within (by omega) xLt nr wr, small_of_within yc yLt ns ws⟩
  · refine ⟨hn, hk, not_lt.mpr hk', not_lt.mpr dc, ?_, ?_, ?_, justify ?_ er, justify na es⟩
    · intro e h
      exact ⟨(hb e h).1, (hb e h).2, ⟨_, tr ⟨_, (hb e h).1⟩ ((pm _).2 (xEdge e h).1), rfl⟩,
        ⟨_, tr ⟨_, (hb e h).2⟩ ((pm _).2 (xEdge e h).2), rfl⟩, (er _ _).1 (.single h)⟩
    · exact fun d h => ⟨(dv _ h).1, (dv _ h).2, (es _ _).1 (.single (.inl h))⟩
    · intro t b
      obtain ⟨u, hu, rfl⟩ := (tm _).1 b
      refine ⟨u.isLt, (es _ _).1 (.single (.inr ⟨_, tr u hu, rfl⟩)), ?_⟩
      intro s c
      obtain ⟨v, -, rfl⟩ := (tm _).1 c
      dsimp only [row]
      refine ⟨⟨fun h => by rw [Fin.ext h], fun h => congrArg Fin.val (inj
        (Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)))⟩, ?_⟩
      rw [← es, ← reflTransGen_iff_eq_or_transGen, reach, ← er]
      refine ⟨fun q => TransGen.lift Fin.val (fun _ _ e => e) _ _ q, fun p => ?_⟩
      obtain ⟨j, k, hj, hk'', q⟩ := graph_path hb p
      rwa [Fin.ext hj, Fin.ext hk''] at q
    · intro x p
      obtain ⟨u, v, eu, ev', q⟩ := graph_path hb p
      obtain rfl := Fin.ext (eu.trans ev'.symm)
      exact ac _ q
  · rw [Finset.length_toList]
    exact Finset.card_image_le.trans pc
  · intro t h
    obtain ⟨u, -, rfl⟩ := (tm _).1 h
    exact ⟨u.isLt, (l u).isLt.trans_le mc, (r u).isLt.trans_le mc⟩

/-! ### Polynomial tests on framed fields

A field reader need only produce *some* encoding of its value. In a loop the context is paired
with the current list element, without canonicalizing either payload. -/

section Tests

variable {Γ : Type} [encΓ : BitstringEncoding Γ]

private theorem testIff {P Q : Γ → Prop} (hp : Checks P) (hq : Checks Q) :
    Checks (fun x => P x ↔ Q x) := by
  simpa only [iff_iff_implies_and_implies] using (hp.imp hq).and (hq.imp hp)

private theorem testPairEq {f g : Γ → ℕ × ℕ} (hf : Reads f) (hg : Reads g) :
    Checks (fun x => f x = g x) := by
  simpa only [Prod.ext_iff] using (Checks.eq hf.fst hg.fst).and (Checks.eq hf.snd hg.snd)

private theorem testEvent {T : Γ → Rows} {x : Γ → ℕ} (ht : Reads T) (hx : Reads x) :
    Checks (fun z => event (T z) (x z)) := by
  unfold event
  apply Checks.any ht
  have t := (Reads.self (α := Γ × (ℕ × ℕ × ℕ))).snd
  exact (Checks.eq t.snd.fst hx.lift).or (Checks.eq t.snd.snd hx.lift)

private theorem testNetwork {T : Γ → Rows} {D : Γ → Edges} {x y : Γ → ℕ}
    (ht : Reads T) (hd : Reads D) (hx : Reads x) (hy : Reads y) :
    Checks (fun z => network (T z) (D z) (x z) (y z)) := by
  unfold network
  apply Checks.or (Checks.edge hd hx hy)
  apply Checks.any ht
  exact testPairEq Reads.self.snd.snd (hx.pair hy).lift

private theorem testJustified {R : Γ → Edges} {r : Γ → ℕ → ℕ → Prop} (hr : Reads R)
    (step : ∀ {Δ : Type} [BitstringEncoding Δ] {g : Δ → Γ} {x y : Δ → ℕ},
      Reads g → Reads x → Reads y → Checks (fun z => r (g z) (x z) (y z))) :
    Checks (fun z => justified (r z) (R z)) := by
  unfold justified
  apply Checks.all hr
  have e := (Reads.self (α := Γ × (ℕ × ℕ))).snd
  have f := (Reads.self (α := (Γ × (ℕ × ℕ)) × (ℕ × ℕ))).snd
  apply Checks.and (Checks.eq e.fst e.snd).not
  apply Checks.and
  · apply Checks.all hr.lift
    exact (Checks.eq e.snd.lift f.fst).imp (Checks.edge hr.lift.lift e.fst.lift f.snd)
  · apply Checks.or (step Reads.self.fst e.fst e.snd)
    apply Checks.any hr.lift
    exact (Checks.eq f.fst e.fst.lift).and (step Reads.self.fst.fst f.snd e.snd.lift)

end Tests

private theorem testCheck : Checks (fun z : Inst × Cert =>
    check z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  have i := (Reads.self (α := Inst × Cert)).fst
  have c := (Reads.self (α := Inst × Cert)).snd
  have n := i.fst
  have E := i.snd.fst
  have k := i.snd.snd
  have T := c.fst
  have D := c.snd.fst
  have R := c.snd.snd.fst
  have S := c.snd.snd.snd
  unfold check
  apply Checks.and
  · obtain ⟨_, hf, hE⟩ := E
    obtain ⟨_, hp, spec⟩ := exists_polyNodupPairs
    exact ⟨_, hf.comp hp, fun h => spec _ _ (hE h)⟩
  apply Checks.and (Checks.lt (Reads.const 0) k)
  apply Checks.and (Checks.lt n k).not
  apply Checks.and
  · simpa only [not_lt] using Checks.lengthLe D k
  refine Checks.and ?_ (Checks.and ?_ (Checks.and ?_ (Checks.and ?_ ?_)))
  · apply Checks.all E
    have e := (Reads.self (α := (Inst × Cert) × (ℕ × ℕ))).snd
    apply Checks.and (Checks.lt e.fst n.lift)
    apply Checks.and (Checks.lt e.snd n.lift)
    refine Checks.and ?_ (Checks.and ?_ (Checks.edge R.lift e.fst e.snd))
    · apply Checks.any T.lift
      exact Checks.eq Reads.self.snd.fst e.fst.lift
    · apply Checks.any T.lift
      exact Checks.eq Reads.self.snd.fst e.snd.lift
  · apply Checks.all D
    have d := (Reads.self (α := (Inst × Cert) × (ℕ × ℕ))).snd
    exact (testEvent T.lift d.fst).and ((testEvent T.lift d.snd).and
      (Checks.edge S.lift d.fst d.snd))
  · apply Checks.all T
    have t := (Reads.self (α := (Inst × Cert) × (ℕ × ℕ × ℕ))).snd
    apply Checks.and (Checks.lt t.fst n.lift)
    apply Checks.and (Checks.edge S.lift t.snd.fst t.snd.snd)
    apply Checks.all T.lift
    have u := (Reads.self (α := ((Inst × Cert) × (ℕ × ℕ × ℕ)) × (ℕ × ℕ × ℕ))).snd
    apply Checks.and (testIff (Checks.eq t.fst.lift u.fst) (testPairEq t.snd.lift u.snd))
    exact testIff ((Checks.eq u.snd.fst t.snd.snd.lift).or
      (Checks.edge S.lift.lift t.snd.snd.lift u.snd.fst)) (Checks.edge R.lift.lift t.fst.lift u.fst)
  · apply testJustified R
    intro Δ _ g x y hg hx hy
    exact Checks.edge hg.fst.snd.fst hx hy
  · apply testJustified S
    intro Δ _ g x y hg hx hy
    exact testNetwork hg.snd.fst hg.snd.snd.fst hx hy

/-! ### Certificate size and membership -/

private theorem short {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    {T : Rows} {D R S : Edges} (ht : T.length ≤ 2 * i.2.1.length)
    (hv : ∀ t ∈ T, t.1 < i.1 ∧ t.2.1 < 2 * i.1 ∧ t.2.2 < 2 * i.1)
    (hd : small i D) (hr : small i R) (hs : small i S) :
    (bitEncode (T, D, R, S)).length ≤ 1024 * (x.length + 1) ^ 3 := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨p, q, rfl, hp, hq⟩ := decoded_pair_parts hx
  let B := (delimit p ++ q).length + 1
  have hE : E.length ≤ B := by
    have := decoded_fst_list_length_le hq
    simp only [B, List.length_append]
    omega
  have hn : n.size + 1 ≤ B := by
    have eq : decodeNat p = n := Option.some.inj hp
    have h := size_decodeNat_le p
    rw [eq] at h
    simp only [B, List.length_append, length_delimit]
    omega
  have bound (a : ℕ) (h : a < 2 * n) : a.size ≤ B := by
    apply Nat.size_le.mpr
    have hn' : n < 2 ^ n.size := Nat.size_le.mp le_rfl
    apply h.le.trans_lt
    have : 2 ^ (n.size + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hn
    rw [pow_succ] at this
    omega
  have pair (e : ℕ × ℕ) (a : e.1 < 2 * n) (b : e.2 < 2 * n) :
      (bitEncode e).length ≤ 3 * B + 1 := by
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have := bound e.1 a
    have := bound e.2 b
    omega
  have list (L : Edges) (h : small (n, E, K) L) :
      (bitEncode L).length ≤ (4 * B) ^ 2 * (2 * (3 * B + 1) + 1) := by
    apply (length_bitEncode_list_le (l := L) (fun e he => pair e (h.2 e he).1 (h.2 e he).2)).trans
    exact Nat.mul_le_mul_right _ (h.1.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hE) _))
  have rows (t : ℕ × ℕ × ℕ) (h : t ∈ T) : (bitEncode t).length ≤ 5 * B + 2 := by
    obtain ⟨a, b, c⟩ := hv t h
    have := Nat.size_le_size (show t.1 < n from a).le
    have := pair t.2 b c
    rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  have tlen := (length_bitEncode_list_le rows).trans (Nat.mul_le_mul_right _
    (ht.trans (Nat.mul_le_mul_left 2 hE)))
  have dl := list D hd
  have rl := list R hr
  have sl := list S hs
  simp only [length_bitEncode_prod]
  have poly : 2 * (2 * B * (2 * (5 * B + 2) + 1)) + 3 +
      5 * ((4 * B) ^ 2 * (2 * (3 * B + 1) + 1)) ≤ 1024 * B ^ 3 := by
    unfold B
    nlinarith
  exact le_trans (by omega) poly

/-- **MINIMIZING DUMMY ACTIVITIES IN PERT NETWORKS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem minimizingDummyActivities_mem_NP :
    minimizingDummyActivitiesDec ∈ Cslib.Complexity.NP := by
  have hn := polyDecodable_nat
  have he := polyDecodable_list (polyDecodable_prod hn hn)
  have hi : PolyDecodable Inst := polyDecodable_prod hn (polyDecodable_prod he hn)
  have hc : PolyDecodable Cert := polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod hn (polyDecodable_prod hn hn)))
    (polyDecodable_prod he (polyDecodable_prod he he))
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ MinimizingDummyActivitiesFeasible i)
    (check := fun i c => check i c.1 c.2.1 c.2.2.1 c.2.2.2) hi hc
    (Polynomial.C 1024 * (Polynomial.X + 1) ^ 3) (fun x => ?_)
    testCheck (fun _ _ h => sound h) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Inst) x <;> simp [minimizingDummyActivitiesDec, hx]
  · obtain ⟨T, D, R, S, ok, ht, h, hd, hr, hs⟩ := complete hg.1 hg.2
    exact ⟨(T, D, R, S), ok, by simpa using short hx ht h hd hr hs⟩

end MetaMathlibExt.Complexity.NPComplete.MinimizingDummyActivitiesPert
