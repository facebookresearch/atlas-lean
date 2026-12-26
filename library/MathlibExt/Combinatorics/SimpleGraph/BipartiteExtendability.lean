/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.EquivFin

/-!
# Matching extension in balanced bipartite graphs

A preassignment specifies distinct right partners of a subset of the left vertices. It
consists of actual graph edges, not just a pair of equally sized vertex sets. Extension
must keep every prescribed partner. Deletion, by contrast, may remove endpoints of nonedges.
-/
namespace SimpleGraph.Plummer
open Finset Function
variable {L R : Type*}

/-- **Graph with a specified bipartition.** The two copies of the label types are distinct;
each true comparison is exactly one undirected edge between its left and right endpoints.

Source: Xiaoling He, *The maximum number of edges in minimal k-extendable bipartite graphs*,
arXiv:2611.29504v1 (2026), [Thm. 2.3, p. 4](https://arxiv.org/pdf/2611.29504v1#page=4), bipartition
notation. -/
@[expose] public def graph (r : L → R → Prop) : SimpleGraph (L ⊕ R) where
  Adj
    | .inl x, .inr y => r x y
    | .inr y, .inl x => r x y
    | _, _ => False
  symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
  loopless := ⟨by intro x; cases x <;> exact id⟩

/-- **Perfect matching of the two parts.** A bijection pairing every left vertex with a
right neighbor uses every vertex exactly once.

Source: He (2026), [p. 2](https://arxiv.org/pdf/2611.29504v1#page=2), definition of a perfect
matching. -/
@[expose] public def Perfect (r : L → R → Prop) (p : L ≃ R) := ∀ x, r x (p x)

/-- **Extending a specified matching.** The map is injective on the prescribed left
vertices; an extension is a perfect matching taking exactly the same values there.

Source: He (2026), [p. 2](https://arxiv.org/pdf/2611.29504v1#page=2), matching extension. -/
@[expose] public def Extends (r : L → R → Prop) (S : Finset L) (f : ↥S ↪ R) := ∃ p :
    L ≃ R, Perfect r p ∧ ∀ x : S, p x = f x

/-- **The matching condition for k-extendability.** At least one size-`k` matching must
exist, and every choice of `k` independent edges must extend without changing any of them.
Connectedness and the size restriction are separate hypotheses of the characterization.

Source: He (2026), [definition, p. 2 and Thm. 2.3, p. 4](https://arxiv.org/pdf/2611.29504v1#page=4).
-/
@[expose] public def Extendible (r : L → R → Prop) (k : ℕ) : Prop :=
    (∃ (S : Finset L) (f : ↥S ↪ R), S.card = k ∧ ∀ x : S, r x (f x)) ∧
    ∀ (S : Finset L) (f : ↥S ↪ R), S.card = k → (∀ x : S, r x (f x)) → Extends r S f

variable [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
/-- **Neighborhood of a set in the opposite part.** Count a right label only once even if
several chosen left vertices have it as a neighbor.

Source: Shenwei Huang and Yongtang Shi, *Short proofs on k-extendible graphs*, arXiv:2110.03483v1
(2021), [Thm. 2, pp. 3–4](https://arxiv.org/pdf/2110.03483v1#page=4). -/
@[expose] public def neighbors (r : L → R → Prop) [DecidableRel r] (S : Finset L) : Finset R :=
    univ.filter (fun y => ∃ x ∈ S, r x y)

omit [Fintype L] [DecidableEq L] [DecidableEq R] in
private lemma memN {r : L → R → Prop} [DecidableRel r] {S : Finset L} {y : R} :
    y ∈ neighbors r S ↔ ∃ x ∈ S, r x y := by
  classical
  simp [neighbors]

omit [Fintype L] [DecidableEq L] [DecidableEq R] in
private lemma monoN {r : L → R → Prop} [DecidableRel r] {S T : Finset L} (sub : S ⊆ T) :
    neighbors r S ⊆ neighbors r T := by
  classical
  intro y m; obtain ⟨x, xs, xy⟩ := memN.mp m; exact memN.mpr ⟨x, sub xs, xy⟩

/-- **Hall expansion with additive surplus.** A nonempty set of at most `n−k` left
vertices must have at least `k` more right neighbors than its own cardinality.

Source: R. A. Brualdi and H. Perfect, *Extension of partial diagonals of matrices I*, Monatsh. Math.
75 (1971) (not read; unverified); Huang–Shi (2021), [Thm. 2, pp.
3–4](https://arxiv.org/pdf/2110.03483v1#page=4). -/
@[expose] public def Surplus (r : L → R → Prop) [DecidableRel r] (k : ℕ) := ∀ S :
    Finset L, S.Nonempty → S.card + k ≤ Fintype.card L → S.card + k ≤ (neighbors r S).card

/-- **Arbitrary balanced deletion.** Remove any `k` vertices from each part, without
requiring edges between the deleted vertices. The surviving parts have a perfect matching
using the original graph relation.

Source: He (2026), [Thm. 2.3(iii), p. 4](https://arxiv.org/pdf/2611.29504v1#page=4). -/
@[expose] public def Robust (r : L → R → Prop) (k : ℕ) := ∀ (D : Finset L) (T :
    Finset R), D.card = k → T.card = k → ∃ e : ↥(Dᶜ) ≃ ↥(Tᶜ), ∀ x : ↥(Dᶜ), r x.val (e x).val

private def restrict (p : L ≃ R) (D : Finset L) : ↥D ↪ R := (Function.Embedding.subtype
    (· ∈ D)).trans p.toEmbedding

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private lemma perfect_of_ext {r : L → R → Prop} {k : ℕ} (h : Extendible r k) : ∃ p, Perfect r p :=
    by
  classical
  obtain ⟨S, f, sz, ok⟩ := h.1; obtain ⟨p, good, _⟩ := h.2 S f sz ok; exact ⟨p, good⟩

private lemma outside_card {D : Finset L} {T : Finset R} (size :
    Fintype.card L = Fintype.card R) (sz : D.card = T.card) : Fintype.card ↥(Dᶜ) =
      Fintype.card ↥(Tᶜ) := by
  simp [size, sz]

private def paste {D : Finset L} {T : Finset R} (f : ↥D ≃ ↥T) (g : ↥(Dᶜ) ≃ ↥(Tᶜ)) (x : L) : R :=
    if h : x ∈ D then (f ⟨x, h⟩).val else (g ⟨x, mem_compl.mpr h⟩).val

private lemma paste_bij {D : Finset L} {T : Finset R} (f : ↥D ≃ ↥T) (g : ↥(Dᶜ) ≃ ↥(Tᶜ)) :
    Bijective (paste f g) := by
  constructor
  · intro x y eq
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D <;> simp only [paste, hx, hy, dite_true,
      dite_false, Subtype.coe_inj, Equiv.apply_eq_iff_eq] at eq
    · exact congrArg Subtype.val eq
    · exact False.elim ((mem_compl.mp (g ⟨y, mem_compl.mpr hy⟩).prop) (eq ▸ (f ⟨x, hx⟩).prop))
    · exact False.elim ((mem_compl.mp (g ⟨x, mem_compl.mpr hx⟩).prop) (eq.symm ▸ (f ⟨y, hy⟩).prop))
    · exact congrArg Subtype.val eq
  · intro y; by_cases hy : y ∈ T
    · let x := f.symm ⟨y, hy⟩; exact ⟨x, by simp [paste, x.prop, x]⟩
    · let x := g.symm ⟨y, mem_compl.mpr hy⟩; exact ⟨x, by simp [paste, mem_compl.mp x.prop, x]⟩

private lemma fill {r : L → R → Prop} {D : Finset L} (f : ↥D ↪ R) (g :
    ↥(Dᶜ) ≃ ↥((univ.map f)ᶜ)) (ok : ∀ x : ↥(Dᶜ), r x.val (g x).val) : ∃ e : L ≃ R, (∀ x : D, e x =
      f x) ∧ ∀ x ∉ D, r x (e x) := by
  let v (x : D) : ↥(univ.map f) := ⟨f x, mem_map.mpr ⟨x, mem_univ _, rfl⟩⟩
  have bij : Bijective v := by
    refine ⟨fun x y h => f.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩; obtain ⟨x, _, rfl⟩ := mem_map.mp hy; exact ⟨x, rfl⟩
  let p := Equiv.ofBijective v bij; let e := Equiv.ofBijective (paste p g) (paste_bij p g)
  refine ⟨e, ?_, ?_⟩
  · intro x; change paste p g x.val = f x; rw [paste, dite_eq_left x.prop]; rfl
  · intro x hx; change r x (paste p g x); simpa [paste, hx] using ok ⟨x, mem_compl.mpr hx⟩

private lemma ext_of_delete {r : L → R → Prop} {k : ℕ} (rob : Robust r k) {D : Finset L} (f :
    ↥D ↪ R) (sz : D.card = k) (legal : ∀ x : D, r x (f x)) : Extends r D f := by
  obtain ⟨g, ok⟩ := rob D (univ.map f) sz (by simp [sz]); obtain ⟨e, left, right⟩ := fill f g ok
  refine ⟨e, ?_, left⟩; intro x; by_cases h : x ∈ D
  · rw [left ⟨x, h⟩]; exact legal ⟨x, h⟩
  · exact right x h

omit [DecidableEq L] [DecidableEq R] in
private lemma Nfull {r : L → R → Prop} [DecidableRel r] (size :
    Fintype.card L = Fintype.card R) {k : ℕ} (hk : k < Fintype.card L) (ex : Surplus r k)
      (S : Finset L) (large : Fintype.card L ≤ S.card + k) : neighbors r S = univ := by
  classical
  obtain ⟨U, sub, sz⟩ := exists_subset_card_eq (s := S) (show Fintype.card L - k ≤ S.card by omega)
  have h := ex U (card_pos.mp (by omega)) (by omega)
  apply eq_of_subset_of_card_le (subset_univ _)
  have up := card_le_card (monoN (r := r) sub); rw [card_univ]; omega

omit [DecidableEq L] [DecidableEq R] in
private lemma perfect_surplus {r : L → R → Prop} [DecidableRel r] (size :
    Fintype.card L = Fintype.card R) {k : ℕ} (hk : k < Fintype.card L) (ex : Surplus r k) : ∃ p,
      Perfect r p := by
  classical
  have hall (S : Finset L) : S.card ≤ (neighbors r S).card := by
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp
    by_cases h : S.card + k ≤ Fintype.card L
    · exact (Nat.le_add_right ..).trans (ex S ne h)
    rw [Nfull size hk ex S (by omega), card_univ, ← size]; exact S.card_le_univ
  obtain ⟨f, inj, ok⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, size⟩), ok⟩

private lemma remaining_bound {r : L → R → Prop} [DecidableRel r] {D : Finset L} {T : Finset R}
    (e : ↥(Dᶜ) ≃ ↥(Tᶜ)) (ok : ∀ x : ↥(Dᶜ), r x.val (e x).val) {S : Finset L}
      (dis : Disjoint S D) : S.card ≤ (neighbors r S \ T).card := by
  let f (x : ↥S) : ↥(neighbors r S \ T) := by
    let z : ↥(Dᶜ) := ⟨x.val, mem_compl.mpr (Finset.disjoint_left.mp dis x.prop)⟩
    exact ⟨e z, mem_sdiff.mpr ⟨memN.mpr ⟨x, x.prop, ok z⟩, mem_compl.mp (e z).prop⟩⟩
  have inj : Injective f := by
    intro x y h
    have val := congrArg Subtype.val h
    apply Subtype.ext; exact congrArg (fun z : ↥(Dᶜ) => z.val) (e.injective (Subtype.ext val))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj

/-- **Hall certificate for one residual graph.** Start with equally large parts and delete
equally many vertices on each side. The remainder has a perfect matching exactly when each left set
avoiding the deletion still has enough neighbors after the right deletion. A violating
set is therefore a concrete certificate of failure for that deletion.

Source: Huang–Shi (2021), [sufficiency proof of Thm. 2, p.
4](https://arxiv.org/pdf/2110.03483v1#page=4), residual Hall argument. -/
public theorem residual_iff_hall {r : L → R → Prop} [DecidableRel r] (size :
    Fintype.card L = Fintype.card R) (D : Finset L) (T : Finset R) (sz : D.card = T.card) :
    (∃ e : ↥(Dᶜ) ≃ ↥(Tᶜ), ∀ x : ↥(Dᶜ), r x.val (e x).val) ↔ ∀ S : Finset L, Disjoint S D →
      S.card ≤ (neighbors r S \ T).card := by
  refine ⟨fun ⟨e, ok⟩ _ dis => remaining_bound e ok dis, ?_⟩
  intro condition; let rel (x : ↥(Dᶜ)) (y : ↥(Tᶜ)) := r x.val y.val
  have hall (B : Finset ↥(Dᶜ)) : B.card ≤ (univ.filter (fun y : ↥(Tᶜ) => ∃ x ∈ B,
    rel x y)).card := by
    let P := B.map (Function.Embedding.subtype (· ∈ Dᶜ))
    let Q := (univ.filter (fun y : ↥(Tᶜ) => ∃ x ∈ B, rel x y)).map (Function.Embedding.subtype
      (· ∈ Tᶜ))
    have eq : Q = neighbors r P \ T := by ext y; simp [P, Q, memN, rel]
    have dis : Disjoint P D := by
      apply Finset.disjoint_left.mpr
      intro x m; obtain ⟨z, _, rfl⟩ := mem_map.mp m; exact mem_compl.mp z.prop
    have fit := condition P dis; rw [← eq] at fit; simpa only [P, Q, card_map] using fit
  obtain ⟨f, inj, ok⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective rel).mp hall
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,
    outside_card size sz⟩), ok⟩

private lemma residual_hall {r : L → R → Prop} [DecidableRel r] (size :
    Fintype.card L = Fintype.card R) {k : ℕ} (ex : Surplus r k) : Robust r k := by
  intro D T dc tc; apply (residual_iff_hall size D T (dc.trans tc.symm)).mpr; intro S dis
  rcases S.eq_empty_or_nonempty with rfl | ne
  · simp
  have total := (S ∪ D).card_le_univ; rw [card_union_of_disjoint dis, dc] at total
  have fit := ex S ne total
  have cut := card_sdiff_add_card_inter (neighbors r S) T
  have le := card_le_card (inter_subset_right (s₁ := neighbors r S) (s₂ := T)); omega

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private lemma pad {r : L → R → Prop} {k : ℕ} (h : Extendible r k) (e : L ≃ R) (A S : Finset L)
    (sub : A ⊆ S) (small : A.card ≤ k) (large : k ≤
      S.card) (ok : ∀ x ∈ S, r x (e x)) : ∃ q, Perfect r q ∧ ∀ x ∈ A, q x = e x := by
  classical
  obtain ⟨K, ak, ks, sz⟩ := exists_subsuperset_card_eq sub small large
  obtain ⟨q, g, eq⟩ := h.2 K (restrict e K) sz (fun i => ok i (ks i.prop))
  exact ⟨q, g, fun x m => eq ⟨x, ak m⟩⟩

omit [Fintype R] [DecidableEq L] [DecidableEq R] in
private lemma one_edge {r : L → R → Prop} {k : ℕ} (hk : 0 < k) (hk' : k < Fintype.card L) (ext :
    Extendible r k) {x : L} {y : R} (xy : r x y) : ∃ q, Perfect r q ∧ q x = y := by
  classical
  obtain ⟨p, good⟩ := perfect_of_ext ext
  by_cases yes : p x = y
  · exact ⟨p, good, yes⟩
  let z := p.symm y; have ne : x ≠ z := fun e => yes ((congrArg p e).trans (p.apply_symm_apply y))
  let f := (Equiv.swap x z).trans p; have fx : f x = y := by simp [f, z]
  obtain ⟨q, g, agree⟩ := pad ext f {x} ({z}ᶜ) (by simpa using
    ne.symm) (by simp; omega) (by simp [card_compl]; omega) (by
    intro a m; by_cases ax : a = x
    · subst a; simpa [fx] using xy
    · have az : a ≠ z := by simpa using m
      simpa [f, Equiv.swap_apply_of_ne_of_ne ax az] using good a)
  exact ⟨q, g, (agree _ (mem_singleton_self _)).trans fx⟩

private lemma missing {A : Type*} [Fintype A] {S : Finset A} (h : S ≠ univ) : ∃ x, x ∉ S := by
  by_contra! all; exact h (eq_univ_of_forall all)

omit [DecidableEq L] [DecidableEq R] in
private lemma cross {r : L → R → Prop} [DecidableRel r] (conn : (graph r).Preconnected) {X :
    Finset L} (ne : X.Nonempty) (less : X.card < Fintype.card L) : ∃ x ∉ X, ∃ y ∈ neighbors r X,
      r x y := by
  classical
  by_contra! none
  let P : L ⊕ R → Prop := Sum.elim (· ∈ X) (· ∈ neighbors r X)
  have move {u v : L ⊕ R} (edge : (graph r).Adj u v) (start : P u) : P v := by
    cases u with
    | inl x => cases v with
      | inl z => contradiction
      | inr y => exact memN.mpr ⟨x, start, edge⟩
    | inr y => cases v with
      | inl x => change x ∈ X; by_contra no; exact none x no y start edge
      | inr z => contradiction
  have walk {u v : L ⊕ R} (w : (graph r).Walk u v) : P u → P v := by
    induction w with
    | nil => exact id
    | cons e w ih => exact fun p => ih (move e p)
  obtain ⟨x, xm⟩ := ne; have neq : X ≠ univ := by intro eq; simp [eq] at less
  obtain ⟨z, zm⟩ := missing neq; exact zm (walk (conn (Sum.inl x) (Sum.inl z)).some xm)

omit [DecidableEq L] [DecidableEq R] in
private lemma one_surplus {r : L → R → Prop} [DecidableRel r] (conn : (graph r).Preconnected)
    {k : ℕ} (hk : 0 < k) (hk' : k < Fintype.card L) (ext : Extendible r k) : Surplus r 1 := by
  classical
  intro X ne cap
  obtain ⟨x, out, y, yn, xy⟩ := cross conn ne (by omega)
  obtain ⟨p, g, hit⟩ := one_edge hk hk' ext xy
  have sub : X.map p.toEmbedding ⊆ (neighbors r X).erase y := by
    intro z m; obtain ⟨i, iX, rfl⟩ := mem_map.mp m; refine mem_erase.mpr ⟨?_, memN.mpr ⟨i, iX, g i⟩⟩
    intro eq; exact out (p.injective (eq.trans hit.symm) ▸ iX)
  have le := card_le_card sub; rw [card_map] at le; have sz := card_erase_add_one yn; omega

private lemma near {r : L → R → Prop} (rob : Robust r 1) (x : L) (y : R) : ∃ e :
    L ≃ R, e x = y ∧ ∀ z, z ≠ x → r z (e z) := by
  obtain ⟨g, good⟩ := rob {x} {y} (by simp) (by simp)
  let f : ↥({x} : Finset L) ≃ ↥({y} : Finset R) := Equiv.ofUnique _ _
  let e := Equiv.ofBijective (paste f g) (paste_bij f g); refine ⟨e, ?_, ?_⟩
  · change paste f g x = y
    rw [paste, dite_eq_left (mem_singleton_self _)]
    exact mem_singleton.mp (f ⟨x, mem_singleton_self _⟩).prop
  · intro z zx; change r z (paste f g z); have m : z ∉ ({x} : Finset L) := by simpa using zx
    rw [paste, dite_eq_right m]; exact good ⟨z, mem_compl.mpr m⟩

omit [DecidableEq L] [DecidableEq R] in
private lemma necessary {r : L → R → Prop} [DecidableRel r] (conn : (graph r).Preconnected)
    (size : Fintype.card L = Fintype.card R) {k : ℕ} (hk : 0 < k) (hk' : k < Fintype.card L)
      (ext : Extendible r k) : Surplus r k := by
  classical
  have one := residual_hall size (one_surplus conn hk hk' ext)
  intro X pos cap; by_contra! fail; let N := neighbors r X; change N.card < X.card + k at fail
  have nu : N ≠ univ := by intro eq; rw [eq, card_univ, ← size] at fail; omega
  obtain ⟨b, bn⟩ := missing nu; obtain ⟨a, am⟩ := pos
  -- Delete a left vertex of X and a right non-neighbor. Reinstate their pair
  -- as a placeholder; every edge of the bijection outside X is genuine.
  obtain ⟨e, hit, ok⟩ := near one a b
  let P := N.map e.symm.toEmbedding; let C := P \ X
  have memP (x : L) : x ∈ P ↔ e x ∈ N := by
    constructor
    · intro m
      obtain ⟨y, yn, eq⟩ := mem_map.mp m
      change e.symm y = x at eq; rw [← eq, e.apply_symm_apply]; exact yn
    · intro m; exact mem_map.mpr ⟨e x, m, e.symm_apply_apply x⟩
  have intersect : P ∩ X = X.erase a := by
    ext x; rw [mem_inter, memP, mem_erase]; constructor
    · rintro ⟨yn, xm⟩; exact ⟨fun eq => bn (hit ▸ eq ▸ yn), xm⟩
    · rintro ⟨xa, xm⟩; exact ⟨memN.mpr ⟨x, xm, ok x xa⟩, xm⟩
  -- All of X except a maps into N. Thus the crossing sources C already
  -- occupy precisely one more slot in N than a full matching can spare.
  have count := card_sdiff_add_card_inter P X
  rw [intersect] at count; change C.card + (X.erase a).card = P.card at count
  have pc : P.card = N.card := card_map _; have erase := card_erase_add_one am
  have cs : C ⊆ Xᶜ := fun z m => mem_compl.mpr (mem_sdiff.mp m).2
  -- Pad the crossing edges to exactly k actual edges, without touching X.
  obtain ⟨q, g, agree⟩ := pad ext e C Xᶜ cs (by omega) (by rw [card_compl]; omega)
    (fun x m => ok x (fun eq => (mem_compl.mp m) (eq ▸ am)))
  have sub : (X ∪ C).map q.toEmbedding ⊆ N := by
    intro z m; obtain ⟨x, xm, rfl⟩ := mem_map.mp m; rcases mem_union.mp xm with xs | xc
    · exact memN.mpr ⟨x, xs, g x⟩
    · change q x ∈ N; rw [agree x xc]; exact (memP x).mp (mem_sdiff.mp xc).1
  have dis : Disjoint X C := Finset.disjoint_left.mpr (fun x hx hc => (mem_sdiff.mp hc).2 hx)
  have le := card_le_card sub; rw [card_map, card_union_of_disjoint dis] at le; omega

omit [DecidableEq L] [DecidableEq R] in
/-- **Surplus suffices without connectedness.** When both parts have size `n` and `k < n`,
the expansion test gives a perfect matching and hence a matching of size `k`. Every legal
size-`k` preassignment then extends by Hall's theorem. This also covers `k = 0`.

Source: Huang and Shi (2021), [Thm. 2, sufficiency proof, p.
4](https://arxiv.org/pdf/2110.03483v1#page=4). -/
public theorem extendible_of_surplus {r : L → R → Prop} [DecidableRel r]
    (size : Fintype.card L = Fintype.card R) {k : ℕ} (hk' : k < Fintype.card L)
    (s : Surplus r k) : Extendible r k := by
  classical
  obtain ⟨p, ok⟩ := perfect_surplus size hk' s
  obtain ⟨D, _, dc⟩ := exists_subset_card_eq (s := (univ : Finset L)) (by simpa using hk'.le)
  exact ⟨⟨D, restrict p D, dc, fun x => ok x⟩, fun _ f dc legal => ext_of_delete
    (residual_hall size s) f dc legal⟩

omit [DecidableEq L] [DecidableEq R] in
/-- **Plummer's bipartite k-extendability criterion.** In a connected balanced bipartite
graph with `n` vertices on each side and `1 ≤ k < n`, the surplus criterion is equivalent
to both existence of a size-`k` matching and extension of every such matching. The universal
extension condition alone is vacuous when no size-`k` matching exists.

Source: R. A. Brualdi and H. Perfect, *Extension of partial diagonals of matrices I*, Monatsh. Math.
75 (1971) (not read; unverified); M. D. Plummer, *Matching extension in bipartite graphs*, Congr.
Numer. 54 (1986), 245–258 (not read; unverified); He (2026), [Thm. 2.3(i)–(ii), p.
4](https://arxiv.org/pdf/2611.29504v1#page=4); Huang–Shi (2021), [Thm. 2, pp.
3–5](https://arxiv.org/pdf/2110.03483v1#page=4). -/
public theorem extendible_iff_surplus {r : L → R → Prop} [DecidableRel r] (conn :
    (graph r).Connected) (size : Fintype.card L = Fintype.card R) {k : ℕ} (hk : 0 < k)
      (hk' : k < Fintype.card L) : Extendible r k ↔ Surplus r k := by
  exact ⟨necessary conn.preconnected size hk hk', extendible_of_surplus size hk'⟩

/-- **Perfect matchings after arbitrary balanced deletion.** The neighborhood-surplus
criterion is equivalent to retaining a perfect matching after every deletion of `k` vertices
from each side. The criterion and the deletion test are equivalent even without a separate
connectedness hypothesis. At `k=0` this is ordinary Hall matching.

Source: M. D. Plummer, *Matching extension in bipartite graphs*, Congr. Numer. 54 (1986), 245–258
(not read; unverified); He (2026), [Thm. 2.3(ii)–(iii), p.
4](https://arxiv.org/pdf/2611.29504v1#page=4); Huang–Shi (2021), [Hall argument, p.
4](https://arxiv.org/pdf/2110.03483v1#page=4). -/
public theorem surplus_iff_robust {r : L → R → Prop} [DecidableRel r] (size :
    Fintype.card L = Fintype.card R) {k : ℕ} (bound : k ≤ Fintype.card L) : Surplus r k ↔
      Robust r k := by
  refine ⟨residual_hall size, ?_⟩; intro rob S ne cap; let N := neighbors r S
  obtain ⟨D, sub, sz⟩ := exists_subset_card_eq (s := Sᶜ) (show k ≤
    Sᶜ.card by rw [card_compl]; omega)
  have dis : Disjoint S D := Finset.disjoint_left.mpr (fun x xs xd => mem_compl.mp (sub xd) xs)
  by_cases big : k ≤ N.card
  · obtain ⟨T, tn, tc⟩ := exists_subset_card_eq big; obtain ⟨e, ok⟩ := rob D T sz tc
    have fit := remaining_bound e ok dis
    have parts := card_sdiff_add_card_eq_card tn
    change S.card ≤ (N \ T).card at fit; change S.card + k ≤ N.card; omega
  · obtain ⟨T, nt, _, tc⟩ := exists_subsuperset_card_eq (subset_univ N) (by omega : N.card ≤
      k) (by simpa [← size] using bound)
    obtain ⟨e, ok⟩ := rob D T sz tc
    have fit := remaining_bound e ok dis
    change S.card ≤ (N \ T).card at fit
    rw [sdiff_eq_empty_iff_subset.mpr nt] at fit; have pos := card_pos.mpr ne; simp_all

/-- **Plummer's balanced-deletion form.** For a connected balanced bipartite graph of
order at least `2k+2` and `k≥1`, the extension test for genuine prescribed edges is equivalent
to perfect matchability after arbitrary deletions of `k` vertices per part. The deleted
vertices need not themselves induce a matching.

Source: M. D. Plummer, *Matching extension in bipartite graphs*, Congr. Numer. 54 (1986), 245–258
(not read; unverified); He (2026), [Thm. 2.3(i)–(iii), p.
4](https://arxiv.org/pdf/2611.29504v1#page=4). -/
public theorem extendible_iff_robust {r : L → R → Prop} (conn : (graph r).Connected) (size :
    Fintype.card L = Fintype.card R) {k : ℕ} (hk : 0 < k)
      (hk' : k < Fintype.card L) : Extendible r k ↔ Robust r k := by
  classical
  exact (extendible_iff_surplus conn size hk hk').trans (surplus_iff_robust size hk'.le)

omit [DecidableEq L] [DecidableEq R] in
/-- **All-set version of the expansion test.** Every nonempty left set either reaches the
entire opposite part or has at least `k` more neighbors than vertices. For large sets the
first alternative is forced by expansion of a smaller subset.

Source: He (2026), [Thm. 2.3(ii), p. 4](https://arxiv.org/pdf/2611.29504v1#page=4). -/
public theorem surplus_iff_full_or_expand {r : L → R → Prop} [DecidableRel r] (size :
    Fintype.card L = Fintype.card R) {k : ℕ} (hk : k < Fintype.card L) : Surplus r k ↔
      ∀ S : Finset L, S.Nonempty → neighbors r S = univ ∨ S.card + k ≤ (neighbors r S).card := by
  classical
  constructor
  · intro ex S ne
    by_cases cap : S.card + k ≤ Fintype.card L
    · exact Or.inr (ex S ne cap)
    exact Or.inl (Nfull size hk ex S (by omega))
  · intro h S ne cap; rcases h S ne with e | enough
    · simpa [e, ← size] using cap
    · exact enough

omit [DecidableEq L] [DecidableEq R] in
/-- **Downward closure of matching extension.** In the bipartite theorem's range, not just
matchings of exactly `k` edges, but every smaller specified matching extends. This includes
zero prescribed edges, which asks for a perfect matching of the whole graph.

Source: Huang–Shi (2021), [Prop. 1, p. 2](https://arxiv.org/pdf/2110.03483v1#page=2); bipartite
deduction from the neighborhood criterion. -/
public theorem extends_smaller {r : L → R → Prop} (conn : (graph r).Connected) (size :
    Fintype.card L = Fintype.card R) {k : ℕ} (hk : 0 < k) (hk' : k < Fintype.card L)
      (h : Extendible r k) (S : Finset L) (f : ↥S ↪ R) (card : S.card ≤
        k) (legal : ∀ x : S, r x (f x)) : Extends r S f := by
  classical
  have all := (surplus_iff_full_or_expand size hk').mp
    ((extendible_iff_surplus conn size hk hk').mp h)
  have sm : Surplus r S.card := (surplus_iff_full_or_expand size (card.trans_lt hk')).mpr
    (fun X ne => (all X ne).imp_right (fun le => by omega))
  exact ext_of_delete (residual_hall size sm) f rfl legal

omit [DecidableEq L] [DecidableEq R] in
/-- **Minimum left degree in a k-extendable bipartite graph.** Every vertex on the left
has at least `k+1` distinct neighbors. This is the singleton case of the sharp expansion
inequality, not merely the existence of one available partner.

Source: He (2026), [following Thm. 2.1 and Thm. 2.3, p.
4](https://arxiv.org/pdf/2611.29504v1#page=4). -/
public theorem degree_bound {r : L → R → Prop} [DecidableRel r] (conn : (graph r).Connected)
    (size : Fintype.card L = Fintype.card R) {k : ℕ} (hk : 0 < k) (hk' : k < Fintype.card L)
      (h : Extendible r k) (x : L) : k + 1 ≤ (univ.filter (r x)).card := by
  classical
  have v := (extendible_iff_surplus conn size hk hk').mp h {x} (singleton_nonempty _)
    (by simp; omega)
  simpa [neighbors, Nat.add_comm] using v

private def fixed {S : Finset L} (f : ↥S ↪ R) (x : L) (y : R) := ∃ i : ↥S, i.val = x ∧ f i = y

private def sub {r : L → R → Prop} (S : Finset L) (f : ↥S ↪ R) (ok : ∀ i : S, r i (f i)) :
    (graph r).Subgraph where
  verts := {v | ∃ w, (graph (fixed f)).Adj v w}
  Adj := (graph (fixed f)).Adj
  edge_vert := fun h => ⟨_, h⟩
  adj_sub := by
    intro x y h
    cases x <;> cases y <;> first | contradiction | (obtain ⟨i, rfl, rfl⟩ := h; exact ok i)
  symm := (graph (fixed f)).symm

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private lemma sub_match {r : L → R → Prop} (S : Finset L) (f : ↥S ↪ R) (ok : ∀ i : S, r i
    (f i)) : (sub S f ok).IsMatching := by
  classical
  intro x ⟨y, xy⟩; refine ⟨y, xy, ?_⟩; intro z xz
  cases x <;> cases y <;> cases z <;> try contradiction
  · obtain ⟨i, ei, fi⟩ := xy
    obtain ⟨j, ej, fj⟩ := xz
    obtain rfl : i = j := Subtype.ext (ei.trans ej.symm); exact congrArg Sum.inr (fj.symm.trans fi)
  · obtain ⟨i, ei, fi⟩ := xy
    obtain ⟨j, ej, fj⟩ := xz
    obtain rfl : i = j := f.injective (fi.trans fj.symm); exact congrArg Sum.inl (ej.symm.trans ei)

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private lemma sub_card {r : L → R → Prop} (S : Finset L) (f : ↥S ↪ R) (ok : ∀ i : S, r i (f i)) :
    (sub S f ok).edgeSet.ncard = S.card := by
  classical
  let E (i : S) : Sym2 (L ⊕ R) := s(Sum.inl i.val, Sum.inr (f i))
  have inj : Injective E := by
    intro i j eq; rcases Sym2.eq_iff.mp eq with h | h
    · exact Subtype.ext (Sum.inl.inj h.1)
    · cases h.1
  have eq : (sub S f ok).edgeSet = ↑(univ.image E) := by
    ext e
    induction e using Sym2.ind with | mk x y => ?_
    rw [Subgraph.mem_edgeSet, mem_coe, mem_image]; simp only [mem_univ, true_and]
    constructor
    · intro m
      cases x <;> cases y <;> try contradiction
      · obtain ⟨i, rfl, rfl⟩ := m; exact ⟨i, rfl⟩
      · obtain ⟨i, rfl, rfl⟩ := m; exact ⟨i, Sym2.eq_swap⟩
    · rintro ⟨i, hit⟩
      rcases Sym2.eq_iff.mp hit with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨i, rfl, rfl⟩
  rw [eq, Set.ncard_coe_finset, card_image_of_injective _ inj, card_univ, Fintype.card_coe]

omit [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R] in
private lemma recover [Finite L] {r : L → R → Prop} (M : (graph r).Subgraph) (mt :
    M.IsMatching) : ∃ (S : Finset L) (f : ↥S ↪ R) (ok : ∀ i : S, r i (f i)), M = sub S f ok := by
  classical
  let _ := Fintype.ofFinite L
  classical
  let S := univ.filter (fun x : L => Sum.inl x ∈ M.verts)
  have find (x : S) : ∃ y, M.Adj (Sum.inl x.val) (Sum.inr y) := by
    obtain ⟨v, edge, _⟩ := mt (mem_filter.mp x.prop).2; cases v with
    | inl z => exact (show False from M.adj_sub edge).elim
    | inr z => exact ⟨z, edge⟩
  let f : ↥S ↪ R := ⟨fun x => (find x).choose, by
    intro x y eq
    apply Subtype.ext
    apply Sum.inl.inj
    apply mt.eq_of_adj_right (find x).choose_spec
    change (find x).choose = (find y).choose at eq; rw [eq]; exact (find y).choose_spec⟩
  have edge (x : S) : M.Adj (.inl x.val) (.inr (f x)) := (find x).choose_spec
  let ok (x : S) : r x (f x) := M.adj_sub (edge x)
  refine ⟨S, f, ok, Subgraph.IsMatching.injOn_edgeSet mt (sub_match S f ok) ?_⟩
  have lr (x : L) (y : R) : M.Adj (.inl x) (.inr y) ↔ fixed f x y := by
    constructor
    · intro xy
      let i : S := ⟨x, mem_filter.mpr ⟨mem_univ _, M.edge_vert xy⟩⟩
      exact ⟨i, rfl, Sum.inr.inj (mt.eq_of_adj_left (edge i) xy)⟩
    · rintro ⟨i, rfl, rfl⟩; exact edge i
  ext e
  induction e using Sym2.ind with | mk x y => ?_
  simp only [Subgraph.mem_edgeSet]; cases x <;> cases y
  · exact ⟨fun h => (M.adj_sub h : False).elim, False.elim⟩
  · exact lr _ _
  · rw [M.adj_comm]; exact lr _ _
  · exact ⟨fun h => (M.adj_sub h : False).elim, False.elim⟩

omit [DecidableEq L] [DecidableEq R] in
private lemma represented {r : L → R → Prop} (S : Finset L) (f : ↥S ↪ R) (ok : ∀ x : S, r x
    (f x)) (size : Fintype.card L = Fintype.card R) : Extends r S f ↔
      ∃ P : (graph r).Subgraph, P.IsPerfectMatching ∧ sub S f ok ≤ P := by
  classical
  constructor
  · rintro ⟨q, perfect, agree⟩; let P := sub univ (restrict q univ) (fun x => perfect x)
    have spans : P.IsSpanning := by
      intro v; cases v with
      | inl x => exact ⟨.inr (q x), ⟨x, mem_univ _⟩, rfl, rfl⟩
      | inr y => exact ⟨.inl (q.symm y), ⟨q.symm y, mem_univ _⟩, rfl, q.apply_symm_apply _⟩
    refine ⟨P, ⟨sub_match .., spans⟩, ⟨fun v _ => spans v, ?_⟩⟩
    intro v w hit
    cases v <;> cases w <;> try contradiction
    all_goals
      obtain ⟨i, rfl, rfl⟩ := hit; exact ⟨⟨i.val, mem_univ _⟩, rfl, agree i⟩
  · rintro ⟨P, pm, le⟩
    have find (x : L) : ∃ y, P.Adj (.inl x) (.inr y) := by
      obtain ⟨w, edge, _⟩ := Subgraph.isPerfectMatching_iff.mp pm (.inl x); cases w with
      | inl z => exact (show False from P.adj_sub edge).elim
      | inr y => exact ⟨y, edge⟩
    let q (x : L) := (find x).choose
    have edge (x : L) : P.Adj (.inl x) (.inr (q x)) := (find x).choose_spec
    have inj : Injective q := by
      intro x y eq; apply Sum.inl.inj; apply pm.1.eq_of_adj_right (edge x); rw [eq]; exact edge y
    refine ⟨Equiv.ofBijective q ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, size⟩),
      fun i => P.adj_sub (edge i), ?_⟩
    intro i
    exact Sum.inr.inj (pm.1.eq_of_adj_left (edge _) (le.2 (show (sub S f ok).Adj (.inl i.val)
      (.inr (f i)) from ⟨i, rfl, rfl⟩)))

omit [DecidableEq L] [DecidableEq R] in
/-- **Subgraph formulation for ordinary Mathlib matchings.** Suppose the bipartite graph is
connected, both parts have size `n`, and `1 ≤ k < n`. A size-`k` matching subgraph exists
and every such subgraph extends to a perfect matching if and only if the surplus test holds.
Containment uses the actual edges, not just their endpoints.

Source: M. D. Plummer, *Matching extension in bipartite graphs*, Congr. Numer. 54 (1986), 245–258
(not read; unverified); He (2026), [Thm. 2.3(i)–(ii), p.
4](https://arxiv.org/pdf/2611.29504v1#page=4); Huang–Shi (2021), [Thm. 2, pp.
3–4](https://arxiv.org/pdf/2110.03483v1#page=4). -/
public theorem subgraph_extension_iff {r : L → R → Prop} [DecidableRel r] (conn :
    (graph r).Connected) (size : Fintype.card L = Fintype.card R) {k : ℕ} (hk : 0 < k)
      (hk' : k < Fintype.card L) :
    ((∃ M : (graph r).Subgraph, M.IsMatching ∧ M.edgeSet.ncard = k) ∧
      ∀ M : (graph r).Subgraph, M.IsMatching → M.edgeSet.ncard = k →
        ∃ P : (graph r).Subgraph, P.IsPerfectMatching ∧ M ≤ P) ↔ Surplus r k := by
  classical
  rw [← extendible_iff_surplus conn size hk hk']; constructor
  · rintro ⟨⟨M, mt, mc⟩, all⟩; obtain ⟨S, f, ok, rfl⟩ := recover M mt; rw [sub_card] at mc
    exact ⟨⟨S, f, mc, ok⟩, fun D g sz good => (represented D g good size).mpr (all _
      (sub_match ..) ((sub_card ..).trans sz))⟩
  · rintro ⟨⟨D, f, sz, ok⟩, extend⟩; refine ⟨⟨sub D f ok, sub_match .., (sub_card ..).trans sz⟩, ?_⟩
    intro M mt mc
    obtain ⟨S, g, good, rfl⟩ := recover M mt
    rw [sub_card] at mc; exact (represented S g good size).mp (extend S g mc good)

/-- **Compute all neighborhood obstructions.** Return exactly the nonempty left sets in
the theorem's size range that fail its expansion test. This finite enumeration is an
exhaustive check, not a polynomial-time recognition algorithm.

Source: He (2026), [Thm. 2.3(ii), p. 4](https://arxiv.org/pdf/2611.29504v1#page=4); certificate
enumeration derived here. -/
@[expose] public def badSets (r : L → R → Prop) [DecidableRel r] (k : ℕ) : Finset (Finset L) :=
    univ.powerset.filter (fun S => S.Nonempty ∧ S.card + k ≤ Fintype.card L ∧
      (neighbors r S).card < S.card + k)

omit [DecidableEq L] [DecidableEq R] in
/-- **Exactness of the obstruction list.** The computed list is empty if and only if the
surplus condition holds. Under the connectedness and order hypotheses this decides actual
size-`k` matching extension, not only whether some perfect matching exists.

Source: He (2026), [Thm. 2.3, p. 4](https://arxiv.org/pdf/2611.29504v1#page=4); reflection of the
expansion predicate. -/
public theorem badSets_empty_iff {r : L → R → Prop} [DecidableRel r] (k : ℕ) :
    badSets r k = ∅ ↔ Surplus r k := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [badSets, mem_filter, mem_powerset, subset_univ, true_and]; unfold Surplus; grind

/-- **Check residual Hall obstructions for a preassignment.** For each left subset outside
the prescribed domain, compare its size with its remaining right neighborhood. This tests
only the residual Hall inequalities, not the validity of the pins or equality of part sizes.

Source: Huang–Shi (2021), [proof of Thm. 2, p. 4](https://arxiv.org/pdf/2110.03483v1#page=4);
executable residual certificate. -/
@[expose] public def pinFailures (r : L → R → Prop) [DecidableRel r] (D : Finset L) (f :
    ↥D ↪ R) : Finset (Finset L) := Dᶜ.powerset.filter (fun S =>
      (neighbors r S \ univ.map f).card < S.card)

/-- **Specified matching extension is decided by its residual obstructions.** On equally
large parts, a legal preassignment extends exactly when its residual obstruction list is
empty. Without balance, passing the left Hall test need not cover every right vertex.
No connectivity or surplus hypothesis is needed.

Source: Huang–Shi (2021), [residual matching argument, p.
4](https://arxiv.org/pdf/2110.03483v1#page=4); He (2026), [definition of extension, p.
2](https://arxiv.org/pdf/2611.29504v1#page=2). -/
public theorem extends_iff_no_pinFailures {r : L → R → Prop} [DecidableRel r] (size :
    Fintype.card L = Fintype.card R) (D : Finset L) (f : ↥D ↪ R) (legal : ∀ x : D, r x
      (f x)) : Extends r D f ↔ pinFailures r D f = ∅ := by
  let T := univ.map f; have card : D.card = T.card := by simp [T]
  have eh : pinFailures r D f = ∅ ↔ ∀ S : Finset L, Disjoint S D → S.card ≤
    (neighbors r S \ T).card := by
    rw [Finset.eq_empty_iff_forall_notMem]
    simp only [pinFailures, mem_filter, mem_powerset, not_and, not_lt]
    apply forall_congr'; intro S; have eq : S ⊆ Dᶜ ↔ Disjoint S D := by
      simp [Finset.disjoint_left, Finset.subset_iff]
    rw [eq]
  rw [eh]; constructor
  · rintro ⟨q, good, agree⟩ S dis; have sub : S.map q.toEmbedding ⊆ neighbors r S \ T := by
      intro y m
      obtain ⟨x, xm, rfl⟩ := mem_map.mp m
      apply mem_sdiff.mpr
      refine ⟨memN.mpr ⟨x, xm, good x⟩, ?_⟩; intro m; obtain ⟨z, _, eq⟩ := mem_map.mp m
      have zxe := (agree z).trans eq
      exact Finset.disjoint_left.mp dis xm (q.injective zxe ▸ z.prop)
    simpa using card_le_card sub
  · intro hall
    obtain ⟨g, ok⟩ := (residual_iff_hall size D T card).mpr hall; obtain ⟨p, s, t⟩ := fill f g ok
    refine ⟨p, ?_, s⟩; intro x; by_cases m : x ∈ D
    · rw [s ⟨x, m⟩]; exact legal ⟨x, m⟩
    · exact t x m

end SimpleGraph.Plummer
