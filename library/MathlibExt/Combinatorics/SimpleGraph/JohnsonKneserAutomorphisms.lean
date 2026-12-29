/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Johnson
public import MathlibExt.Combinatorics.SimpleGraph.Kneser
public import MathlibExt.Combinatorics.SimpleGraph.Frucht
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Choose.Basic

/-!
# Ground permutations in Johnson and Kneser graphs

Recover the action on the preceding subset level from the images of the star cliques. At the
middle level complementation interchanges stars and tops. For the disjointness graph above
this boundary, counting common neighbors recovers the one-exchange adjacency relation.
-/
namespace SimpleGraph.JohnsonSymmetry
open Finset Function
variable {n k : ℕ}
private abbrev Level (n k : ℕ) := {s : Finset (Fin n) // s.card = k}
private abbrev J := johnsonGraph
private abbrev K := MetaMathlibExt.kneserGraph
private def act (p : Equiv.Perm (Fin n)) (x : Level n k) : Level n k :=
    ⟨x.val.map p.toEmbedding, by simp [x.prop]⟩
private lemma act_mem {p : Equiv.Perm (Fin n)} {x : Level n k} {v : Fin n} : p v ∈
    (act p x).val ↔ v ∈ x.val := by
  simp [act]
private lemma act_inter (p : Equiv.Perm (Fin n)) (x y : Level n k) : ((act p x).val ∩
    (act p y).val).card = (x.val ∩ y.val).card := by
  simp [act, ← map_inter]
private def action (p : Equiv.Perm (Fin n)) (k : ℕ) : Level n k ≃ Level n k where
  toFun := act p
  invFun := act p.symm
  left_inv x := by
    apply Subtype.ext
    ext v
    change v ∈ (act p.symm (act p x)).val ↔ _
    simpa using (act_mem (p := p.symm) (v := p v) (x := act p x)).trans act_mem
  right_inv x := by
    apply Subtype.ext
    ext v; simpa using (act_mem (p := p) (v := p.symm v) (x := act p.symm x)).trans act_mem

/-- **Ground permutations act on Johnson vertices.** Apply one permutation to every label of
a subset. This preserves intersection size, and hence adjacency, on the existing Johnson graph.

Source: Ganesan, [*On the automorphism group of a Johnson graph*, pp. 1–2](https://arxiv.org/pdf/1412.5055v1#page=2)
(2014). -/
public def relabel (p : Equiv.Perm (Fin n)) (k : ℕ) : johnsonGraph n k ≃g johnsonGraph n k where
  toEquiv := action p k
  map_rel_iff' := by
    intro x y
    simp only [johnsonGraph_adj_iff]
    rw [show ((action p k x).val ∩ (action p k y).val).card = _ from act_inter p x y]

/-- **Evaluate the induced permutation.** This formula connects the graph automorphism to
an actual image of a finite subset, not merely to a permutation of the right order.

Source: Ganesan, [pp. 1–2](https://arxiv.org/pdf/1412.5055v1#page=2) (2014). -/
public theorem relabel_apply (p : Equiv.Perm (Fin n)) (x : {s : Finset (Fin n) // s.card = k}) :
    (relabel p k x).val = x.val.map p.toEmbedding := by
  rfl

private def box (n k : ℕ) (a b : Finset (Fin n)) : Finset (Level n k) := univ.filter
    (fun x => a ⊆ x.val ∧ x.val ⊆ b)
private lemma mem_box {a b : Finset (Fin n)} {x : Level n k} :
    x ∈ box n k a b ↔ a ⊆ x.val ∧ x.val ⊆ b := by
  simp [box]
private lemma box_size {a b : Finset (Fin n)} (ab : a ⊆ b) (small : a.card ≤ k) :
    (box n k a b).card = (b.card - a.card).choose (k - a.card) := by
  have eq : (box n k a b).image Subtype.val = (b.powersetCard k).filter (fun x => a ⊆ x) := by
    ext x; constructor
    · intro m
      obtain ⟨z, zm, rfl⟩ := mem_image.mp m
      obtain ⟨az, zb⟩ := mem_box.mp zm; exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨zb, z.prop⟩, az⟩
    · intro m
      obtain ⟨bs, ax⟩ := mem_filter.mp m
      obtain ⟨xb, sz⟩ := mem_powersetCard.mp bs
      exact mem_image.mpr ⟨⟨x, sz⟩, mem_box.mpr ⟨ax, xb⟩, rfl⟩
  rw [← card_image_of_injective (box n k a b) Subtype.val_injective, eq,
    card_filter_powersetCard_subset _ _ _ ab small]

/-- **Star clique.** On the next subset level, take all vertices containing a specified
lower-level center. Its size is the number of possible extra labels.

Source: Ganesan, [Johnson cliques through adjacent vertices, proof of Prop. 4, p. 3](https://arxiv.org/pdf/1412.5055v1#page=3)
(2014). -/
public def star (a : {s : Finset (Fin n) // s.card = k}) : Finset {s : Finset
    (Fin n) // s.card = k + 1} := box n (k + 1) a.val univ

/-- **Top clique.** Take all vertices contained in a specified set of size one larger. At
the middle level these cliques have the same size as the stars. The two families are
distinct for subset size at least two; in `J(2,1)` the full star and full top coincide.

Source: Ganesan, [proof of Prop. 4, p. 3](https://arxiv.org/pdf/1412.5055v1#page=3) (2014). -/
public def top (n k : ℕ) (a : {s : Finset (Fin n) // s.card = k + 2}) : Finset {s : Finset
    (Fin n) // s.card = k + 1} := box n (k + 1) ∅ a.val
private lemma ms {a : Level n k} {x : Level n (k + 1)} : x ∈ star a ↔ a.val ⊆ x.val := by
  simp [star, box]
private lemma mtp {a : Level n (k + 2)} {x : Level n (k + 1)} : x ∈ top n k a ↔ x.val ⊆ a.val := by
  simp [top, box]
/-- **Size of a Johnson star.** Each ground label outside the center supplies exactly one
larger vertex in the family.

Source: Ganesan, [proof of Prop. 4, p. 3](https://arxiv.org/pdf/1412.5055v1#page=3)
(2014); full star count. -/
public theorem star_card (a : {s : Finset (Fin n) // s.card = k}) : (star a).card = n - k := by
  rw [star, box_size (subset_univ _) (by omega : a.val.card ≤ k + 1)]; simp [a.prop]
/-- **Size of a Johnson top.** A vertex in the top omits exactly one label from its container.
This family has equal size to a star at the middle level.

Source: Ganesan, [proof of Prop. 4, p. 3](https://arxiv.org/pdf/1412.5055v1#page=3)
(2014); full top count. -/
public theorem top_card (a : {s : Finset (Fin n) // s.card = k + 2}) : (top n k a).card = k + 2 :=
    by
  rw [top, box_size (empty_subset _) (by simp)]; simp [a.prop, Nat.choose_succ_self_right]
private lemma card_lt_union {a b : Level n k} (ne : a ≠ b) : k < (a.val ∪ b.val).card := by
  by_contra! le
  have eq := eq_of_subset_of_card_le (subset_union_left (s₁ := a.val) (s₂ :=
    b.val)) (le.trans a.prop.ge)
  have sub := subset_union_right (s₁ := a.val) (s₂ := b.val)
  rw [← eq] at sub
  exact ne (Subtype.ext (eq_of_subset_of_card_le sub (a.prop.trans b.prop.symm).le).symm)
private lemma union_adj {a b : Level n k} : (J n k).Adj a b ↔ (a.val ∪ b.val).card = k + 1 := by
  rw [johnsonGraph_adj_iff]
  have e := card_union_add_card_inter a.val b.val; rw [a.prop, b.prop] at e; omega
private lemma near_diff {a b : Level n k} (h : a = b ∨ (J n k).Adj a b) :
    (a.val \ b.val).card ≤ 1 := by
  rcases h with rfl | h; · simp
  rw [card_sdiff, a.prop]
  have e := (johnsonGraph_adj_iff ..).mp h; have f := e; rw [inter_comm] at f; omega
private lemma star_clique (a : Level n k) {x y : Level n (k + 1)} (xm : x ∈ star a) (ym :
    y ∈ star a) (ne : x ≠ y) : (J n (k + 1)).Adj x y := by
  have low := card_le_card (subset_inter (ms.mp xm) (ms.mp ym))
  have high := card_le_card (inter_subset_left (s₁ := x.val) (s₂ := y.val))
  rw [a.prop] at low; rw [x.prop] at high
  have lt := card_lt_union ne
  have eq := card_union_add_card_inter x.val y.val
  rw [x.prop, y.prop] at eq; rw [johnsonGraph_adj_iff]; omega
private lemma one_missing {X Z : Finset (Fin n)} {a : Fin n} (m : a ∈ X) (out : a ∉ Z) (near :
    (X \ Z).card ≤ 1) : ∀ b ∈ X, b ≠ a → b ∈ Z := by
  intro b bm ne
  by_contra no; exact ne (card_le_one.mp near b (mem_sdiff.mpr ⟨bm, no⟩) a (mem_sdiff.mpr ⟨m, out⟩))

private lemma clique_container {C : Finset (Level n (k + 1))} (pair : 1 < C.card) (cl :
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (J n (k + 1)).Adj x y) :
    (∃ r : Level n k, C ⊆ star r) ∨ (∃ t : Level n (k + 2), C ⊆ top n k t) := by
  classical
  obtain ⟨x, xm, y, ym, ne⟩ := one_lt_card.mp pair; have ed := cl x xm y ym ne
  let R : Level n k := ⟨x.val ∩ y.val, by have := (johnsonGraph_adj_iff ..).mp ed; omega⟩
  let T : Level n (k + 2) := ⟨x.val ∪ y.val, union_adj.mp ed⟩
  have close {v w : Level n (k + 1)} (vm : v ∈ C) (wm : w ∈ C) : (v.val \ w.val).card ≤ 1 :=
    near_diff (or_iff_not_imp_left.mpr (cl _ vm _ wm))
  -- A vertex missing a center label must contain every other label of the union.
  -- A clique vertex outside that union would then differ in at least two labels.
  by_cases all : C ⊆ star R; · exact Or.inl ⟨R, all⟩
  right; refine ⟨T, ?_⟩; obtain ⟨z, zm, out⟩ := not_subset.mp all
  obtain ⟨r, rm, rz⟩ := not_subset.mp (mt ms.mpr out); obtain ⟨rx, ry⟩ := mem_inter.mp rm
  have subz : T.val.erase r ⊆ z.val := by
    intro b bm; obtain ⟨br, mb⟩ := mem_erase.mp bm
    exact (mem_union.mp mb).elim (fun m => one_missing rx rz (close xm zm) b m br)
      (fun m => one_missing ry rz (close ym zm) b m br)
  have rT : r ∈ T.val := mem_union_left _ rx
  have ez : T.val.erase r = z.val := by
    apply eq_of_subset_of_card_le subz
    rw [card_erase_of_mem rT, T.prop, z.prop]; omega
  intro w wm; apply mtp.mpr; by_contra outside; obtain ⟨b, bw, bout⟩ := not_subset.mp outside
  have miss : b ∉ z.val := fun bz => bout (mem_of_mem_erase (ez ▸ bz))
  have rw' : r ∈ w.val := by
    by_contra no; have sub : T.val.erase r ⊆ w.val := by
      intro v m
      obtain ⟨vr, vm⟩ := mem_erase.mp m
      exact (mem_union.mp vm).elim (fun h => one_missing rx no (close xm wm) v h vr)
        (fun h => one_missing ry no (close ym wm) v h vr)
    have eq := eq_of_subset_of_card_le sub (by rw [ez, z.prop, w.prop])
    exact bout (mem_of_mem_erase (eq ▸ bw))
  have br : b ≠ r := fun e => bout (e ▸ rT)
  exact br (card_le_one.mp (close wm zm) b (mem_sdiff.mpr ⟨bw, miss⟩) r (mem_sdiff.mpr ⟨rw', rz⟩))

private abbrev Aut (n k : ℕ) := J n k ≃g J n k
private lemma image_mem {α β : Type*} [DecidableEq β] (f : α → β) (inj : Injective f) (C :
    Finset α) (a : α) : f a ∈ C.image f ↔ a ∈ C := by
  constructor
  · intro m; obtain ⟨b, bm, eq⟩ := mem_image.mp m; exact inj eq ▸ bm
  · exact mem_image_of_mem f
private lemma intersection_image {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (inj :
    Injective f) (C D : Finset α) : ((C.image f) ∩ (D.image f)).card = (C ∩ D).card := by
  rw [← image_inter _ _ inj, card_image_of_injective _ inj]
private lemma star_inter {r s : Level n k} (ed : (J n k).Adj r s) : (star r ∩ star s).card = 1 := by
  let x : Level n (k + 1) := ⟨r.val ∪ s.val, union_adj.mp ed⟩
  apply card_eq_one.mpr; refine ⟨x, ?_⟩; ext y; rw [mem_inter, ms, ms, mem_singleton]; constructor
  · rintro ⟨a, b⟩
    apply Subtype.ext
    exact (eq_of_subset_of_card_le (union_subset a b) (by rw [y.prop, union_adj.mp ed])).symm
  · rintro rfl; exact ⟨subset_union_left, subset_union_right⟩
private lemma inter_adj {r s : Level n k} (ne : r ≠ s) (m : (star r ∩ star s).Nonempty) :
    (J n k).Adj r s := by
  obtain ⟨x, xm⟩ := m
  obtain ⟨a, b⟩ := mem_inter.mp xm
  have sub := card_le_card (union_subset (ms.mp a) (ms.mp b))
  rw [x.prop] at sub; have gt := card_lt_union ne; apply union_adj.mpr; omega
private lemma star_inj (room : k + 1 < n) : Injective (star (n := n) (k := k)) := by
  intro r s eq
  by_contra ne
  have sz := star_card r
  have m : (star r).Nonempty := card_pos.mp (by omega); have both : (star r ∩ star s).Nonempty := by
    simpa [← eq] using m
  have one := star_inter (inter_adj ne both); rw [← eq, inter_self] at one; omega
private lemma mixed {r : Level n k} {T : Level n (k + 2)} : (star r ∩ top n k T).card = 0 ∨
    (star r ∩ top n k T).card = 2 := by
  have eq : star r ∩ top n k T = box n (k + 1) r.val T.val := by
    ext x; rw [mem_inter, ms, mtp, mem_box]
  rw [eq]; by_cases sub : r.val ⊆ T.val
  · right; rw [box_size sub (by rw [r.prop]; omega), T.prop, r.prop]; simp
  · left
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x xm; exact sub ((mem_box.mp xm).1.trans (mem_box.mp xm).2)
private def Preserves (f : Aut n (k + 1)) := ∀ r : Level n k, ∃ s : Level n k,
    (star r).image f = star s
private lemma image_type {f : Aut n (k + 1)} (room : 2 * (k + 1) ≤ n) (r : Level n k) :
    (∃ s : Level n k, (star r).image f = star s) ∨ (∃ t : Level n (k + 2), (star r).image f =
      top n k t ∧ n = 2 * (k + 1)) := by
  let C := (star r).image f
  have csize : C.card = n - k := (card_image_of_injective _ f.injective).trans (star_card r)
  have clique (x : Level n (k + 1)) (xm : x ∈ C) (y : Level n (k + 1)) (ym : y ∈ C) (ne : x ≠ y) :
    (J n (k + 1)).Adj x y := by
    obtain ⟨a, am, rfl⟩ := mem_image.mp xm; obtain ⟨b, bm, rfl⟩ := mem_image.mp ym
    exact f.map_adj_iff.mpr (star_clique r am bm (fun e => ne (congrArg f e)))
  rcases clique_container (C := C) (by omega) clique with ⟨s, ss⟩ | ⟨t, tt⟩
  · exact Or.inl ⟨s, eq_of_subset_of_card_le ss (by rw [star_card, csize])⟩
  · have le := card_le_card tt; rw [top_card, csize] at le
    exact Or.inr ⟨t, eq_of_subset_of_card_le tt (by rw [top_card, csize]; omega), by omega⟩
private lemma strict_preserves (f : Aut n (k + 1)) (strict : 2 * (k + 1) < n) : Preserves f := by
  intro r
  exact (image_type (f := f) strict.le r).resolve_right (fun ⟨_, _, eq⟩ => (Nat.ne_of_gt strict) eq)

private noncomputable def descend (f : Aut n (k + 1)) (room : k + 1 < n) (p : Preserves f) :
    Aut n k := by
  classical
  -- Recover the lower permutation from images of stars. Their one-point
  -- intersections encode adjacency of the lower-level centers.
  let d (r : Level n k) := (p r).choose
  have eq (r : Level n k) : (star r).image f = star (d r) := (p r).choose_spec
  have inj : Injective d := by
    intro a b h; apply star_inj room; apply image_injective f.injective; rw [eq, eq, h]
  let e := Equiv.ofBijective d ⟨inj, Finite.surjective_of_injective inj⟩
  refine {toEquiv := e, map_rel_iff' := ?_}; intro a b; change (J n k).Adj (d a) (d b) ↔ _
  have sz : (star (d a) ∩ star (d b)).card = (star a ∩ star b).card := by
    rw [← eq, ← eq]; exact intersection_image f f.injective _ _
  constructor
  · intro h
    apply inter_adj (fun z => h.ne (congrArg d z)); rw [← card_pos, ← sz, star_inter h]; decide
  · intro h; apply inter_adj (inj.ne h.ne); rw [← card_pos, sz, star_inter h]; decide
private lemma descend_star (f : Aut n (k + 1)) (room : k + 1 < n) (p : Preserves f) (r :
    Level n k) : (star r).image f = star (descend f room p r) := (p r).choose_spec
private lemma lift_from (f : Aut n (k + 1)) (room : k + 1 < n) (p : Preserves f) (hk : 0 < k)
    {σ : Equiv.Perm (Fin n)} (lower : descend f room p = relabel σ k) : f = relabel σ (k + 1) := by
  apply RelIso.ext
  intro x
  apply Subtype.ext
  symm; apply eq_of_subset_of_card_le _ (by rw [(f x).prop, (relabel σ _ x).prop])
  rw [relabel_apply]; intro v vm; obtain ⟨a, ax, rfl⟩ := mem_map.mp vm
  have other : ∃ b ∈ x.val, b ≠ a := by
    by_contra! no
    have sub : x.val ⊆ {a} := fun z zm => mem_singleton.mpr (no z zm)
    have sz := card_le_card sub; rw [card_singleton, x.prop] at sz; omega
  obtain ⟨b, bx, ba⟩ := other
  let r : Level n k := ⟨x.val.erase b, by rw [card_erase_of_mem bx, x.prop]; omega⟩
  have h : f x ∈ star (descend f room p r) := (descend_star f room p r) ▸ mem_image_of_mem f
    (ms.mpr (erase_subset _ _))
  rw [lower] at h
  exact ms.mp h (by rw [relabel_apply]; exact mem_map.mpr ⟨a, mem_erase.mpr ⟨ba.symm, ax⟩, rfl⟩)
private def single (a : Fin n) : Level n 1 := ⟨{a}, card_singleton _⟩
private noncomputable def singletonEquiv (n : ℕ) : Fin n ≃ Level n 1 :=
    Equiv.ofBijective single ⟨fun _ _ e => singleton_injective (congrArg Subtype.val e), fun x =>
      by obtain ⟨a, eq⟩ := card_eq_one.mp x.prop; exact ⟨a, Subtype.ext eq.symm⟩⟩
private lemma at_one (f : Aut n 1) : ∃ σ : Equiv.Perm (Fin n), f = relabel σ 1 := by
  let e := singletonEquiv n
  let σ := (e.trans f.toEquiv).trans e.symm
  refine ⟨σ, ?_⟩; apply RelIso.ext; intro x; obtain ⟨a, rfl⟩ := e.surjective x
  apply Subtype.ext
  rw [relabel_apply]
  change (f (e a)).val = ({a} : Finset (Fin n)).map σ.toEmbedding
  rw [map_singleton]; exact congrArg Subtype.val (e.apply_symm_apply (f (e a))).symm
private lemma strict_exists (n k : ℕ) : 0 < k → 2 * k < n → ∀ f : Aut n k, ∃ σ : Equiv.Perm
    (Fin n), f = relabel σ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro _ strict f; by_cases z : k = 0; · subst k; exact at_one f
    have p := strict_preserves f strict; have room : k + 1 < n := by omega
    obtain ⟨σ, eq⟩ := ih (by omega) (by omega) (descend f room p)
    exact ⟨σ, lift_from f room p (by omega) eq⟩
private lemma distinguish {a b : Fin n} (ab : a ≠ b) (pos : 0 < k) (room : k < n) : ∃ x :
    Level n k, a ∈ x.val ∧ b ∉ x.val := by
  let pool := ((univ : Finset (Fin n)).erase a).erase b; have sz : pool.card = n - 2 := by
    simp [pool, card_erase_of_mem, ab.symm]; omega
  obtain ⟨s, sub, cs⟩ := exists_subset_card_eq (s := pool) (n := k - 1) (by omega)
  have am : a ∉ s := fun m => (mem_erase.mp (mem_erase.mp (sub m)).2).1 rfl
  refine ⟨⟨insert a s, by rw [card_insert_of_notMem am, cs]; omega⟩, mem_insert_self .., ?_⟩
  intro m; rcases mem_insert.mp m with same | bm
  · exact ab same.symm
  · exact (mem_erase.mp (sub bm)).1 rfl
private lemma faithful (pos : 0 < k) (room : k < n) : Injective (fun σ : Equiv.Perm
    (Fin n) => relabel σ k) := by
  intro p q eq; apply Equiv.ext; intro a; by_contra ne
  have diff : a ≠ q.symm (p a) := by intro z; apply ne; simpa using (congrArg q z).symm
  obtain ⟨x, ax, no⟩ := distinguish diff pos room
  have fx := congrArg (fun f : Aut n k => (f x).val) eq; rw [relabel_apply, relabel_apply] at fx
  have m := mem_map_of_mem p.toEmbedding ax
  rw [fx] at m
  exact no (by simpa using (show q (q.symm (p a)) ∈ x.val.map q.toEmbedding ↔
    q.symm (p a) ∈ x.val from act_mem (p := q)).mp (by simpa using m))

/-- **Johnson automorphisms away from the middle level.** When `0<k` and `2k<n`, every
automorphism is induced by exactly one permutation of the ground labels. The proof descends
through the larger, intrinsically recognizable star cliques down to singletons.

Source: Mirafzal, [*A note on the automorphism groups of Johnson graphs*, Thm. 3.5, p. 6](https://arxiv.org/pdf/1702.02568v4#page=6)
(2017) for `k ≥ 2`; Ganesan, [singleton case, p. 2](https://arxiv.org/pdf/1412.5055v1#page=2)
(2014). -/
public theorem johnson_unique (pos : 0 < k) (strict : 2 * k < n) (f :
    johnsonGraph n k ≃g johnsonGraph n k) : ∃! σ : Equiv.Perm (Fin n), f = relabel σ k := by
  obtain ⟨σ, eq⟩ := strict_exists n k pos strict f
  exact ⟨σ, eq, fun p hp => faithful pos (by omega) (hp.symm.trans eq)⟩

private def dual (balanced : n = 2 * k) (x : Level n k) : Level n k :=
    ⟨x.valᶜ, by rw [card_compl, Fintype.card_fin, x.prop]; omega⟩

/-- **Complementation at the middle level.** When the ground set has size `2k`, taking the
set complement is an involutory Johnson graph automorphism on the same vertex set.

Source: Ganesan, [Lemma 2, p. 2](https://arxiv.org/pdf/1412.5055v1#page=2) (2014). -/
public def complement (balanced : n = 2 * k) : johnsonGraph n k ≃g johnsonGraph n k where
  toEquiv := {toFun := dual balanced, invFun := dual balanced, left_inv :=
    fun x => Subtype.ext (compl_compl x.val), right_inv := fun x => Subtype.ext (compl_compl x.val)}
  map_rel_iff' := by
    intro x y; change (x.valᶜ ∩ y.valᶜ).card + 1 = k ↔ (x.val ∩ y.val).card + 1 = k
    rw [← Finset.compl_union, card_compl, Fintype.card_fin]
    have a := card_union_add_card_inter x.val y.val; rw [x.prop, y.prop] at a; omega

/-- **Underlying set of the complement automorphism.** This formula works through an
ordinary import and fixes the meaning of the extra involution in the balanced classification.

Source: Ganesan, [Lemma 2, p. 2](https://arxiv.org/pdf/1412.5055v1#page=2) (2014). -/
public theorem complement_apply (bal : n = 2 * k) (x : {s : Finset (Fin n) // s.card = k}) :
    (complement bal x).val = x.valᶜ := by rfl
private lemma flip_twice (bal : n = 2 * k) (x : Level n k) : complement bal
    (complement bal x) = x := by
  apply Subtype.ext; rw [complement_apply, complement_apply, compl_compl]
private lemma flip_top (bal : n = 2 * (k + 1)) (T : Level n (k + 2)) : ∃ r : Level n k,
    (top n k T).image (complement bal) = star r := by
  let r : Level n k := ⟨T.valᶜ, by rw [card_compl, Fintype.card_fin, T.prop]; omega⟩
  refine ⟨r, ?_⟩; ext x; obtain ⟨y, rfl⟩ := (complement bal).surjective x
  rw [image_mem _ (complement bal).injective, mtp, ms, complement_apply]
  exact compl_subset_compl.symm

private lemma propagate {P : Level n k → Prop} (start : Level n k) (base : P start) (step :
    ∀ a b, (J n k).Adj a b → P a → P b) : ∀ v, P v := by
  have go (d : ℕ) (v : Level n k) (len : (v.val \ start.val).card = d) : P v := by
    induction d using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      by_cases eq : v = start; · exact eq ▸ base
      have ex : ¬v.val ⊆ start.val := fun sub => eq (Subtype.ext (eq_of_subset_of_card_le sub
        (start.prop.trans v.prop.symm).le))
      have ey : ¬start.val ⊆ v.val := fun sub => eq (Subtype.ext (eq_of_subset_of_card_le sub
        (v.prop.trans start.prop.symm).le).symm)
      obtain ⟨x, xv, xs⟩ := not_subset.mp ex; obtain ⟨y, ys, yv⟩ := not_subset.mp ey
      have no : y ∉ v.val.erase x := fun m => yv (mem_of_mem_erase m)
      have size : (insert y (v.val.erase x)).card = k := by
        rw [card_insert_of_notMem no]; exact (card_erase_add_one xv).trans v.prop
      let u : Level n k := ⟨insert y (v.val.erase x), size⟩
      have un : v.val ∪ u.val = insert y v.val := by ext a; simp [u]; tauto
      have adj : (J n k).Adj v u := union_adj.mpr (by rw [un, card_insert_of_notMem yv, v.prop])
      have diff : u.val \ start.val = (v.val \ start.val).erase x := by
        ext a; simp [u]; by_cases h : a = y <;> simp_all [and_assoc]
      have drop := card_erase_add_one (mem_sdiff.mpr ⟨xv, xs⟩); rw [← diff, len] at drop
      exact step u v adj.symm (ih _ (by omega) u rfl)
  exact fun v => go _ v rfl
private lemma middle_cases (f : Aut n (k + 1)) (bal : n = 2 * (k + 1)) :
    Preserves f ∨ Preserves (f.trans (complement bal)) := by
  classical
  -- A star and a top meet in zero or two vertices, while stars at adjacent
  -- centers meet in one. The family choice propagates over the entire lower level.
  let side (a : Level n k) := ∃ r : Level n k, (star a).image f = star r
  by_cases existsA : ∃ a, side a
  · obtain ⟨a, ha⟩ := existsA; left; apply propagate a ha; intro x y ed sx
    obtain ⟨r, er⟩ := sx; rcases image_type (f := f) bal.ge y with sy | ⟨t, et, _⟩; · exact sy
    have sz := intersection_image f f.injective (star x) (star y)
    rw [er, et, star_inter ed] at sz; rcases mixed (r := r) (T := t) with e | e <;> omega
  · right
    intro a
    obtain ⟨t, et, _⟩ := (image_type (f := f) bal.ge a).resolve_left (fun h => existsA ⟨a, h⟩)
    obtain ⟨r, er⟩ := flip_top bal t
    refine ⟨r, ?_⟩; change (star a).image ((complement bal) ∘ f) = _; rw [← image_image, et, er]

/-- **Normal form at the middle level.** Relabel the ground set, and optionally take a
complement. The complement is central because relabeling commutes with set complement.

Source: Ganesan, [Thm. 1 and Lemmas 2–3, pp. 2–3](https://arxiv.org/pdf/1412.5055v1#page=2)
(2014). -/
public def middleForm (bal : n = 2 * k) (p : Equiv.Perm (Fin n) × Bool) :
    johnsonGraph n k ≃g johnsonGraph n k := if p.2 then (relabel p.1 k).trans
      (complement bal) else relabel p.1 k
/-- **Action of a middle-level normal form.** On underlying subsets the optional bit takes
the complement of the ground permutation's image, not the complement of a graph edge set.

Source: Ganesan, [Thm. 1 and Lemma 3, pp. 2–3](https://arxiv.org/pdf/1412.5055v1#page=2) (2014). -/
public theorem middleForm_apply (bal : n = 2 * k) (p : Equiv.Perm (Fin n) × Bool) (x : {s :
    Finset (Fin n) // s.card = k}) :
    (middleForm bal p x).val =
      if p.2 then (x.val.map p.1.toEmbedding)ᶜ else x.val.map p.1.toEmbedding := by
  rcases p with ⟨p, b⟩; cases b
  · exact relabel_apply p x
  · exact (complement_apply bal (relabel p k x)).trans (congrArg (·ᶜ) (relabel_apply p x))
private lemma middle_exists (hk : 2 ≤ k) (bal : n = 2 * k) (f : Aut n k) :
    ∃ p, f = middleForm bal p := by
  cases k with
  | zero => omega
  | succ j =>
    have classify (g : Aut n (j + 1)) (p : Preserves g) : ∃ σ : Equiv.Perm (Fin n), g =
      relabel σ (j + 1) := by
      have room : j + 1 < n := by omega
      obtain ⟨σ, eq⟩ := strict_exists n j (by omega) (by omega) (descend g room p)
      exact ⟨σ, lift_from g room p (by omega) eq⟩
    rcases middle_cases f bal with h | h
    · obtain ⟨σ, e⟩ := classify f h; exact ⟨(σ, false), e⟩
    · obtain ⟨σ, e⟩ := classify _ h; refine ⟨(σ, true), ?_⟩; apply RelIso.ext; intro x
      have q : complement bal (f x) = relabel σ _ x := congrArg (fun t : Aut n (j + 1) => t x) e
      change f x = complement bal (relabel σ _ x); rw [← q, flip_twice]
private lemma not_flipped (hk : 2 ≤ k) (bal : n = 2 * k) (p q : Equiv.Perm (Fin n)) :
    relabel p k ≠ (relabel q k).trans (complement bal) := by
  -- A k-set containing both a and q⁻¹(p(a)) distinguishes the two types.
  intro eq; let a : Fin n := ⟨0, by omega⟩; let b := q.symm (p a)
  have le : ({a, b} : Finset (Fin n)).card ≤ k := by
    have h := card_insert_le a ({b} : Finset (Fin n)); rw [card_singleton] at h; omega
  obtain ⟨s, sub, _, sz⟩ := exists_subsuperset_card_eq (subset_univ ({a, b} : Finset (Fin n))) le
    (by rw [card_univ, Fintype.card_fin]; omega)
  let x : Level n k := ⟨s, sz⟩
  have aS : a ∈ x.val := sub (by simp); have bS : b ∈ x.val := sub (by simp)
  have image : (relabel p k x).val = (complement bal (relabel q k x)).val :=
    congrArg (fun f : Aut n k => (f x).val) eq
  have mem : p a ∈ (relabel p k x).val := (act_mem (p := p)).mpr aS
  rw [image, complement_apply] at mem
  apply mem_compl.mp mem
  have m : q b ∈ (relabel q k x).val := (act_mem (p := q)).mpr bS; simpa [b] using m
private lemma middle_inj (hk : 2 ≤ k) (bal : n = 2 * k) : Injective (middleForm bal) := by
  rintro ⟨p, b⟩ ⟨q, c⟩ eq; cases b <;> cases c
  · exact Prod.ext (faithful (by omega : 0 < k) (by omega) eq) rfl
  · exact (not_flipped hk bal p q eq).elim
  · exact (not_flipped hk bal q p eq.symm).elim
  · refine Prod.ext ?_ rfl
    apply faithful (by omega : 0 < k) (by omega : k < n)
    apply RelIso.ext
    intro x; apply (complement bal).injective; exact congrArg (fun f : Aut n k => f x) eq

/-- **Full classification at the balanced Johnson level.** For `n=2k`, `k≥2`, every
automorphism has a unique pair of coordinates: a ground-label permutation and one bit for
complementation. Thus the extra symmetry really is additional; `k=1,n=2` is excluded because
there the complement is itself the ground transposition.

Source: Ganesan, [Thm. 1, pp. 2–4](https://arxiv.org/pdf/1412.5055v1#page=2)
(2014); Mirafzal, [Thm. 3.5, p. 6](https://arxiv.org/pdf/1702.02568v4#page=6) (2017). -/
public theorem middle_unique (hk : 2 ≤ k) (balanced : n = 2 * k) (f :
    johnsonGraph n k ≃g johnsonGraph n k) : ∃! z : Equiv.Perm (Fin n) × Bool, f =
      middleForm balanced z := by
  obtain ⟨z, eq⟩ := middle_exists hk balanced f
  exact ⟨z, eq, fun y h => middle_inj hk balanced (h.symm.trans eq)⟩

private lemma k_adj {x y : Level n k} (pos : 0 < k) : (K n k).Adj x y ↔ Disjoint x.val y.val := by
  change (x ≠ y ∧ (x.val ∩ y.val).card = 0) ↔ _
  rw [card_eq_zero, ← disjoint_iff_inter_eq_empty]; constructor
  · exact And.right
  · intro dj
    refine ⟨?_, dj⟩
    rintro rfl
    have z := disjoint_iff_inter_eq_empty.mp dj
    rw [inter_self] at z; have h := x.prop; rw [z, card_empty] at h; omega

/-- **Count common Kneser neighbors.** For positive subset size, the common neighbors are
exactly the `k`-sets outside the union of the two inputs. Their number is a binomial coefficient;
the count also applies to equal input vertices.

Source: Crnković, Hawtin, Mostarac and Švob, [*Neighbour-transitive codes in Kneser graphs*, §2, p. 5](https://arxiv.org/pdf/2307.09752v1#page=5)
(2023); common-neighbor formula derived from disjointness. -/
public theorem kneser_common (pos : 0 < k) (x y : {s : Finset (Fin n) // s.card = k}) :
    ((MetaMathlibExt.kneserGraph n k).commonNeighbors x y).ncard =
      (n - (x.val ∪ y.val).card).choose k := by
  classical
  have eq : (K n k).commonNeighbors x y = (↑(box n k ∅ (x.val ∪ y.val)ᶜ) : Set (Level n k)) := by
    ext v
    rw [mem_commonNeighbors]
    change (_ ∧ _) ↔ v ∈ box n k ∅ (x.val ∪ y.val)ᶜ
    rw [k_adj pos, k_adj pos, mem_box]
    simp only [empty_subset, true_and, Finset.disjoint_left]; constructor
    · rintro ⟨a, b⟩ t tm
      apply mem_compl.mpr; intro m; exact (mem_union.mp m).elim (fun z => a z tm) (fun z => b z tm)
    · intro h
      exact ⟨fun _ a v => mem_compl.mp (h v) (mem_union_left _ a), fun _ b v => mem_compl.mp (h v)
        (mem_union_right _ b)⟩
  rw [eq, Set.ncard_coe_finset, box_size (empty_subset _) (by simp), card_compl, Fintype.card_fin]
  simp
private lemma strict_last {a b k : ℕ} (pos : 0 < k) (ab : a < b) (bk : k ≤ b) :
    a.choose k < b.choose k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have le := Nat.choose_le_choose (j + 1) (show a ≤ i by omega)
  have extra := Nat.choose_pos (show j ≤ i by omega)
  rw [Nat.choose_succ_succ]; change a.choose (j + 1) < i.choose j + i.choose (j + 1); omega

/-- **Recover Johnson adjacency from the Kneser graph.** When `0 < k` and `2k < n`, distinct
vertices exchanging one label have `choose (n−k−1) k` common neighbors. Every other distinct
pair has strictly fewer, including at the limiting value `n=2k+1` where the threshold is one.

Source: Crnković et al., [§2, p. 5](https://arxiv.org/pdf/2307.09752v1#page=5)
(2023), Kneser symmetries; common-neighbor reconstruction derived here. -/
public theorem johnson_from_kneser (pos : 0 < k) (strict : 2 * k < n) (x y : {s : Finset
    (Fin n) // s.card = k}) :
    (johnsonGraph n k).Adj x y ↔ x ≠ y ∧
      ((MetaMathlibExt.kneserGraph n k).commonNeighbors x y).ncard = (n - k - 1).choose k := by
  rw [kneser_common pos]; constructor
  · intro ed; refine ⟨ed.ne, ?_⟩; rw [union_adj.mp ed]; congr 1
  · rintro ⟨ne, eq⟩; apply union_adj.mpr; have low := card_lt_union ne; by_contra! no
    have u := card_le_univ (x.val ∪ y.val); rw [Fintype.card_fin] at u
    exact (strict_last pos (show n - (x.val ∪ y.val).card < n - k - 1 by omega) (by omega)).ne eq
private lemma common_preserved {V : Type*} {G : SimpleGraph V} (f : G ≃g G) (x y : V) :
    (G.commonNeighbors (f x) (f y)).ncard = (G.commonNeighbors x y).ncard := by
  let e : ↥(G.commonNeighbors x y) ≃ ↥(G.commonNeighbors (f x) (f y)) :=
    { toFun := fun z => ⟨f z.val, f.map_adj_iff.mpr z.prop.1, f.map_adj_iff.mpr z.prop.2⟩
      invFun := fun z => by
        refine ⟨f.symm z.val, ?_, ?_⟩
        · simpa using f.symm.map_adj_iff.mpr z.prop.1
        · simpa using f.symm.map_adj_iff.mpr z.prop.2
      left_inv := fun _ => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (f.apply_symm_apply _) }
  simpa only [Nat.card_coe_set_eq] using (Nat.card_congr e).symm

/-- **The induced Kneser automorphism.** Permuting the ground labels preserves disjointness
and therefore acts on the actual Kneser graph.

Source: Crnković et al., [§2, p. 5](https://arxiv.org/pdf/2307.09752v1#page=5) (2023). -/
public def kneserRelabel (p : Equiv.Perm (Fin n)) (k : ℕ) :
    MetaMathlibExt.kneserGraph n k ≃g MetaMathlibExt.kneserGraph n k where
  toEquiv := action p k
  map_rel_iff' := by
    intro x y
    change (_ ≠ _ ∧ _ = 0) ↔ (x ≠ y ∧ _ = 0)
    rw [(action p k).injective.ne_iff]
    exact and_congr_right (fun _ => by rw [show ((action p k x).val ∩ (action p k y).val).card =
      _ from act_inter p x y])

/-- **Action of a Kneser relabeling on the ground subset.** The Kneser and Johnson actions
have exactly the same vertex map, although their adjacency relations differ.

Source: Crnković et al., [§2, p. 5](https://arxiv.org/pdf/2307.09752v1#page=5) (2023). -/
public theorem kneserRelabel_apply (p : Equiv.Perm (Fin n)) (x : {s : Finset
    (Fin n) // s.card = k}) :
    (kneserRelabel p k x).val = x.val.map p.toEmbedding := by rfl

/-- **Full automorphism classification of the Kneser graph.** For `0<k` and `2k<n`, every
automorphism of the disjointness graph comes from a unique ground permutation. Transporting
the action to the Johnson graph uses only its intrinsic common-neighbor counts.

Source: Crnković et al., [§2, p. 5, citing Godsil–Royle Cor. 7.8.2](https://arxiv.org/pdf/2307.09752v1#page=5)
(2023) for `k ≥ 2` in the strict range; the singleton case is the complete graph. -/
public theorem kneser_unique (pos : 0 < k) (strict : 2 * k < n) (f :
    MetaMathlibExt.kneserGraph n k ≃g MetaMathlibExt.kneserGraph n k) : ∃! σ : Equiv.Perm (Fin n),
      f = kneserRelabel σ k := by
  let lift : Aut n k :=
    { toEquiv := f.toEquiv
      map_rel_iff' := by
        intro x y; change (J n k).Adj (f x) (f y) ↔ (J n k).Adj x y
        rw [johnson_from_kneser pos strict, johnson_from_kneser pos strict, f.injective.ne_iff,
          common_preserved f] }
  obtain ⟨σ, eq, only⟩ := johnson_unique pos strict lift; refine ⟨σ, ?_, ?_⟩
  · apply RelIso.ext; intro x; exact congrArg (fun g : Aut n k => g x) eq
  · intro τ h
    apply only; apply RelIso.ext; intro x; exact congrArg (fun g : K n k ≃g K n k => g x) h

/-- **Kneser boundary is a perfect matching, not the Johnson classification.** At `n=2k`,
`k>0`, the unique neighbor of a vertex is its complementary set. Permutations preserving
these matched pairs need not come from permutations of the original labels.

Source: Crnković et al., [Kneser adjacency, §2, p. 5](https://arxiv.org/pdf/2307.09752v1#page=5)
(2023); boundary case follows directly by counting disjoint labels. -/
public theorem kneser_middle_adj (pos : 0 < k) (bal : n = 2 * k) (x y : {s : Finset
    (Fin n) // s.card = k}) : (MetaMathlibExt.kneserGraph n k).Adj x y ↔ y = complement bal x := by
  rw [k_adj pos]; constructor
  · intro d
    apply Subtype.ext
    rw [complement_apply]
    apply eq_of_subset_of_card_le (fun z zm => mem_compl.mpr
      (fun m => Finset.disjoint_left.mp d m zm))
    rw [card_compl, Fintype.card_fin, x.prop, y.prop]; omega
  · rintro rfl; change Disjoint x.val x.valᶜ; exact disjoint_compl_right

/-- **Maximum-size Johnson cliques in the stable and middle ranges.** Suppose `2(k+1) ≤ n`.
A clique of at least `n−k` vertices on level `k+1` must be a full star, or, only at
`n=2(k+1)`, a full top. No larger clique exists. These families recover the subset levels.

Source: Ganesan, [cliques around a Johnson vertex, proof of Prop. 4, pp. 3–4](https://arxiv.org/pdf/1412.5055v1#page=3)
(2014); global large-clique form derived here. -/
public theorem large_cliques (room : 2 * (k + 1) ≤ n) (C : Finset {s : Finset
    (Fin n) // s.card = k + 1}) (cl : (johnsonGraph n (k + 1)).IsClique (C : Set _))
      (large : n - k ≤ C.card) :
    (∃ r : {s : Finset (Fin n) // s.card = k}, C = star r) ∨ (∃ t : {s : Finset
      (Fin n) // s.card = k + 2}, C = top n k t ∧ n = 2 * (k + 1)) := by
  rcases clique_container (C := C) (by omega) (fun _ xm _ ym ne => cl xm ym ne) with ⟨r, sub⟩ |
    ⟨t, sub⟩
  · exact Or.inl ⟨r, eq_of_subset_of_card_le sub ((star_card r).le.trans large)⟩
  · have le := card_le_card sub
    rw [top_card] at le
    exact Or.inr ⟨t, eq_of_subset_of_card_le sub (by rw [top_card]; omega), by omega⟩

private lemma act_mul (p q : Equiv.Perm (Fin n)) (x : Level n k) : act (p * q) x = act p
    (act q x) := by
  apply Subtype.ext; change x.val.map _ = (x.val.map _).map _; rw [Finset.map_map]; rfl
private lemma aut_mul (p q : Equiv.Perm (Fin n)) : relabel
    (p * q) k = relabel p k * relabel q k := RelIso.ext (act_mul p q)
private lemma commute (bal : n = 2 * k) (p : Equiv.Perm (Fin n)) (x : Level n k) :
    complement bal (relabel p k x) = relabel p k (complement bal x) := by
  apply Subtype.ext; ext v; obtain ⟨i, rfl⟩ := p.surjective v
  rw [complement_apply, mem_compl]
  change (¬p i ∈ (act p x).val) ↔ p i ∈ (act p (complement bal x)).val
  rw [act_mem, act_mem, complement_apply, mem_compl]

/-- **Stable Johnson automorphism group.** Ground relabeling is a multiplicative equivalence
from the full symmetric group of the ground labels to the graph automorphism group when
`0 < k` and `2k < n`. At `k = 1` this is the action on the complete graph of singletons.

Source: Mirafzal, [Thm. 3.5, p. 6](https://arxiv.org/pdf/1702.02568v4#page=6)
(2017) for `k ≥ 2`; Ganesan [p. 2](https://arxiv.org/pdf/1412.5055v1#page=2)
(2014) notes the singleton case. -/
public noncomputable def johnsonGroup (pos : 0 < k) (strict : 2 * k < n) :
    Equiv.Perm (Fin n) ≃* (johnsonGraph n k ≃g johnsonGraph n k) := by
  let h : Equiv.Perm (Fin n) →* Aut n k :=
    { toFun := (relabel · k)
      map_one' := by apply RelIso.ext; intro x; apply Subtype.ext; exact Finset.map_refl
      map_mul' := aut_mul }
  refine MulEquiv.ofBijective h ⟨faithful pos (show k < n by omega), ?_⟩
  intro f; obtain ⟨p, e, _⟩ := johnson_unique pos strict f; exact ⟨p, e.symm⟩

/-- **Kneser automorphism group.** Ground relabeling respects composition and is a
multiplicative equivalence for `n>2k`, `k≥1`. In particular all these automorphisms come from
the same ground group as those of the corresponding Johnson graph. The cited classification
uses `k ≥ 2`; at `k = 1` the graph is complete.

Source: Crnković et al., [§2, p. 5](https://arxiv.org/pdf/2307.09752v1#page=5) (2023). -/
public noncomputable def kneserGroup (pos : 0 < k) (strict : 2 * k < n) :
    Equiv.Perm (Fin n) ≃* (MetaMathlibExt.kneserGraph n k ≃g MetaMathlibExt.kneserGraph n k) := by
  let hom : Equiv.Perm (Fin n) →* (K n k ≃g K n k) :=
    { toFun := (kneserRelabel · k)
      map_one' := by apply RelIso.ext; intro x; apply Subtype.ext; exact Finset.map_refl
      map_mul' := fun p q => RelIso.ext (act_mul p q) }
  apply MulEquiv.ofBijective hom; constructor
  · intro p q eq
    apply faithful pos (show k < n by omega)
    apply RelIso.ext; intro x; exact congrArg (fun f : K n k ≃g K n k => f x) eq
  · intro f; obtain ⟨p, e, _⟩ := kneser_unique pos strict f; exact ⟨p, e.symm⟩
private lemma signed_mul (bal : n = 2 * k) (p q : Equiv.Perm (Fin n)) (b c : Bool) :
    middleForm bal (p * q, xor b c) = middleForm bal (p, b) * middleForm bal (q, c) := by
  apply RelIso.ext; intro x; cases b <;> cases c
  · exact act_mul p q x
  · change complement bal (relabel (p * q) k x) = relabel p k (complement bal (relabel q k x))
    rw [aut_mul]; exact commute bal p _
  · exact congrArg (complement bal) (act_mul p q x)
  · change relabel (p * q) k x = complement bal (relabel p k (complement bal (relabel q k x)))
    rw [commute, flip_twice]; exact act_mul p q x
private lemma bit_mul (a b : Equiv.Perm Bool) : (a * b) false = xor (a false) (b false) := by
  change a (b false) = _
  have ne : a false ≠ a true := a.injective.ne (by decide)
  cases h : b false <;> cases e : a false <;> cases t : a true <;> simp_all
private lemma bit_inj : Injective (fun p : Equiv.Perm Bool => p false) := by
  intro p q eq; apply Equiv.ext; intro v; cases v; · exact eq
  have a : p false ≠ p true := p.injective.ne (by decide)
  have b : q false ≠ q true := q.injective.ne (by decide)
  cases h : p false <;> cases j : p true <;> cases l : q true <;> simp_all

/-- **Balanced Johnson automorphism group as a direct product.** The symmetric group on
the labels and the symmetric group on two elements act by relabeling and by optional
complementation. These two actions commute and their intersection is trivial when `k≥2`.

Source: Ganesan, [Thm. 1 and Lemma 3, pp. 2–3](https://arxiv.org/pdf/1412.5055v1#page=2)
(2014); Mirafzal, [Thm. 3.5, p. 6](https://arxiv.org/pdf/1702.02568v4#page=6) (2017). -/
public noncomputable def middleGroup (hk : 2 ≤ k) (bal : n = 2 * k) :
    (Equiv.Perm (Fin n) × Equiv.Perm Bool) ≃* (johnsonGraph n k ≃g johnsonGraph n k) := by
  let h : (Equiv.Perm (Fin n) × Equiv.Perm Bool) →* Aut n k :=
    {toFun := fun p => middleForm bal (p.1, p.2 false)
     map_one' := by
       change relabel 1 k = 1; apply RelIso.ext; intro x; apply Subtype.ext; exact Finset.map_refl
     map_mul' := by
       rintro ⟨p, a⟩ ⟨q, b⟩
       change middleForm bal (p * q, (a * b) false) = _; rw [bit_mul]; exact signed_mul bal p q _ _}
  apply MulEquiv.ofBijective h; constructor
  · intro x y eq
    have both := middle_inj hk bal eq
    exact Prod.ext (congrArg (fun t : Equiv.Perm (Fin n) × Bool => t.1) both) (bit_inj
      (congrArg Prod.snd both))
  · intro f; obtain ⟨⟨p, b⟩, eq, _⟩ := middle_unique hk bal f; cases b
    · exact ⟨(p, 1), eq.symm⟩
    · refine ⟨(p, Equiv.swap false true), ?_⟩
      change middleForm bal (p, Equiv.swap false true false) = f
      rw [Equiv.swap_apply_left]; exact eq.symm

end SimpleGraph.JohnsonSymmetry
