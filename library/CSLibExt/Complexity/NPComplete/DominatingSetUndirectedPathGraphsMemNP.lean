/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.TreewidthDuality
import MathlibExt.Combinatorics.SimpleGraph.WalkPath

/-!
# DOMINATING SET for undirected path graphs belongs to NP

We prove membership in NP by certifying the ancestor order on selected tree vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs

open SimpleGraph TreewidthDuality
open DominatingSet (DominatingSetInstance DominatingSetFeasible Graph)

/-! ### Encoding paths by three vertices -/

-- The predecessors of each vertex in the ancestor order form a chain.
private structure Forest {V : Type} (R : V → V → Prop) : Prop where
  refl (x) : R x x
  trans {x y z} : R x y → R y z → R x z
  anti {x y} : R x y → R y x → x = y
  chain {x y z} : R x z → R y z → R x y ∨ R y x

private abbrev Triple (V : Type) := V × V × V

variable {V : Type} {R : V → V → Prop}

-- The first vertex is the deepest common ancestor of the two endpoints.
private def Fork (R : V → V → Prop) (b : Triple V) : Prop :=
  R b.1 b.2.1 ∧ R b.1 b.2.2 ∧ ∀ x, R b.1 x → R x b.2.1 → R x b.2.2 → x = b.1

private def Contains (R : V → V → Prop) (b : Triple V) (x : V) : Prop :=
  R b.1 x ∧ (R x b.2.1 ∨ R x b.2.2)

private def Meet (R : V → V → Prop) (b c : Triple V) : Prop :=
  Contains R b c.1 ∨ Contains R c b.1

-- At an intersection, the lower of the two tops lies on both paths. Thus we need not
-- keep any vertex other than the three in each triple when restricting the order.
private theorem meet_iff (h : Forest R) {b c : Triple V} (hb : Fork R b) (hc : Fork R c) :
    Meet R b c ↔ ∃ x, Contains R b x ∧ Contains R c x := by
  constructor
  · rintro (hbc | hcb)
    · exact ⟨_, hbc, h.refl _, Or.inl hc.1⟩
    · exact ⟨_, ⟨h.refl _, Or.inl hb.1⟩, hcb⟩
  · rintro ⟨x, ⟨hbx, hx⟩, hcx, hy⟩
    rcases h.chain hbx hcx with hbc | hcb
    · exact Or.inl ⟨hbc, hx.imp (h.trans hcx) (h.trans hcx)⟩
    · exact Or.inr ⟨hcb, hy.imp (h.trans hbx) (h.trans hbx)⟩

private theorem forest_of_tree {n : ℕ} {G : SimpleGraph (Fin n)}
    (hg : IsUndirectedPathGraph G) :
    ∃ (m : ℕ) (R : Fin m → Fin m → Prop) (b : Fin n → Triple (Fin m)), Forest R ∧
      (∀ v, Fork R (b v)) ∧ ∀ u v, u ≠ v → (G.Adj u v ↔ Meet R (b u) (b v)) := by
  classical
  obtain ⟨m, T, ht, P, hp, hg⟩ := hg
  obtain ⟨r⟩ := ht.connected.nonempty
  choose p path using ht.connected.exists_isPath r
  let R (x y : Fin m) := x ∈ (p y).support
  have initial {x y} (h : R x y) : p x = (p y).takeUntil x h := congrArg Subtype.val
    ((ht.isAcyclic.subsingleton_path r x).elim ⟨_, path x⟩ ⟨_, (path y).takeUntil h⟩)
  have pref {x y} (h : R x y) : (p x).support <+: (p y).support := by
    rw [initial h]
    exact (p y).support_takeUntil_prefix_support h
  have strict {x y} (h : R x y) (hne : x ≠ y) : (p x).length < (p y).length := by
    rw [initial h]
    exact Walk.length_takeUntil_lt_length h hne
  have ho : Forest R := by
    refine ⟨fun x => (p x).end_mem_support, fun h k => (pref k).subset h, ?_, ?_⟩
    · intro x y h k
      exact by_contra fun hne => (strict h hne).asymm (strict k (Ne.symm hne))
    · intro x y z hx hy
      exact (List.prefix_or_prefix_of_prefix (pref hx) (pref hy)).imp
        (fun h => h.subset (p x).end_mem_support) (fun h => h.subset (p y).end_mem_support)
  have leg {t a} (h : R t a) : ∃ q : T.Walk t a, q.IsPath ∧
      ∀ x, x ∈ q.support ↔ R t x ∧ R x a := by
    obtain ⟨s, q, hs, hq, he⟩ := (path a).mem_support_iff_exists_append.mp h
    have heq : s = p t := congrArg Subtype.val
      ((ht.isAcyclic.subsingleton_path r t).elim ⟨_, hs⟩ ⟨_, path t⟩)
    subst s
    have split (x) : R x a ↔ R x t ∨ x ∈ q.support := by
      unfold R
      rw [he, Walk.mem_support_append_iff]
    refine ⟨q, hq, fun x => ?_⟩
    by_cases hx : x = t
    · subst x
      exact iff_of_true q.start_mem_support ⟨ho.refl _, h⟩
    constructor
    · intro hq'
      have hxa := (split x).mpr (Or.inr hq')
      have hd : ((p t).append q).IsPath := he ▸ path a
      exact ⟨(ho.chain h hxa).resolve_right fun hxt =>
        hd.ne_of_mem_support_of_append hx hxt hq' rfl, hxa⟩
    · rintro ⟨htx, hxa⟩
      exact ((split x).mp hxa).resolve_left fun hxt => hx (ho.anti hxt htx)
  have triples (v) : ∃ b, Fork R b ∧ ∀ x, x ∈ P v ↔ Contains R b x := by
    obtain ⟨a, b, w, hw, he⟩ := hp v
    let C := Finset.univ.filter fun x => R x a ∧ R x b
    have mem (x) : x ∈ C ↔ R x a ∧ R x b := by simp [C]
    obtain ⟨t, ht', hmax⟩ := C.exists_max_image (fun x => (p x).length)
      ⟨r, (mem r).mpr ⟨(p a).start_mem_support, (p b).start_mem_support⟩⟩
    obtain ⟨ha, hb⟩ := (mem t).mp ht'
    have top : Fork R (t, a, b) := by
      refine ⟨ha, hb, fun x htx hxa hxb => ?_⟩
      exact by_contra fun hne => (strict htx (Ne.symm hne)).not_ge
        (hmax x ((mem x).mpr ⟨hxa, hxb⟩))
    obtain ⟨u, hu, hu'⟩ := leg ha
    obtain ⟨z, hz, hz'⟩ := leg hb
    have hpath := Walk.isPath_append_of_isPath hu.reverse hz (by
      intro x hx hy
      rw [Walk.support_reverse, List.mem_reverse, hu'] at hx
      exact top.2.2 x hx.1 hx.2 ((hz' x).mp hy).2)
    have ew : w = u.reverse.append z := congrArg Subtype.val
      ((ht.isAcyclic.subsingleton_path a b).elim ⟨_, hw⟩ ⟨_, hpath⟩)
    refine ⟨_, top, fun x => ?_⟩
    rw [← he, List.mem_toFinset, ew, Walk.mem_support_append_iff, Walk.support_reverse,
      List.mem_reverse, hu', hz', ← and_or_left]
    rfl
  choose b hb H using triples
  refine ⟨m, R, b, ho, hb, fun u v huv => ?_⟩
  rw [hg u v huv, meet_iff ho (hb u) (hb v)]
  simp only [Finset.Nonempty, Finset.mem_inter, H]

/-! ### Realizing a finite ancestor order -/

-- The extra root joins the components. The right summand reserves a separate leaf for
-- each isolated vertex, regardless of the size of the binary vertex count.
private abbrev Node (V : Type) (n : ℕ) := Option (V ⊕ Fin n)

private def mark {n : ℕ} (x : V) : Node V n := some (.inl x)

private theorem realize [fin : Finite V] (ho : Forest R) (n : ℕ) :
    ∃ T : SimpleGraph (Node V n), T.IsTree ∧ ∀ b : Triple V, Fork R b →
      ∃ p : T.Walk (mark b.2.1) (mark b.2.2), p.IsPath ∧
        ∀ z, z ∈ p.support ↔ ∃ x, mark x = z ∧ Contains R b x := by
  classical
  let := Fintype.ofFinite V
  let lower (x : V) := Finset.univ.filter fun y => R y x
  let d (x : V) := (lower x).card
  have strict {x y} (h : R x y) (hne : x ≠ y) : d x < d y := by
    apply Finset.card_lt_card
    simp only [lower, Finset.ssubset_def, Finset.subset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun _ h' => ho.trans h' h, fun k => hne (ho.anti h (k (ho.refl y)))⟩
  have parent (y : V) : ∃ p : Node V n,
      (p = none ∨ ∃ x, p = mark x ∧ d x < d y) ∧
      ∀ t, R t y → t ≠ y → ∃ x, p = mark x ∧ R x y ∧ d x < d y ∧ R t x := by
    let s := (lower y).erase y
    have mem (x) : x ∈ s ↔ x ≠ y ∧ R x y := by simp [s, lower]
    by_cases hs : s.Nonempty
    · obtain ⟨x, hx, hmax⟩ := s.exists_max_image d hs
      obtain ⟨hne, hxy⟩ := (mem x).mp hx
      have hd := strict hxy hne
      refine ⟨mark x, Or.inr ⟨x, rfl, hd⟩, fun t hty hne' => ⟨x, rfl, hxy, hd, ?_⟩⟩
      rcases ho.chain hty hxy with h | h
      · exact h
      · by_cases he : x = t
        · exact he ▸ ho.refl x
        exact ((strict h he).not_ge (hmax t ((mem t).mpr ⟨hne', hty⟩))).elim
    · exact ⟨none, Or.inl rfl, fun t ht h => (hs ⟨t, (mem t).mpr ⟨h, ht⟩⟩).elim⟩
  choose par hpar using parent
  let F : ParentTree := {
    Node := Node V n
    root := none
    parent := fun a => a.elim none (Sum.elim par fun _ => none)
    depth := fun a => a.elim 0 (Sum.elim (fun x => d x + 1) fun _ => 1)
    fixed := rfl
    down := by
      rintro (_ | (y | i)) h
      · exact (h rfl).elim
      · change (par y).elim 0 _ < d y + 1
        rcases (hpar y).1 with he | ⟨x, he, hd⟩
        · rw [he]; exact Nat.zero_lt_succ _
        · rw [he]; exact Nat.succ_lt_succ hd
      · exact Nat.zero_lt_one }
  have leg (t y : V) (ht : R t y) : ∃ p : F.graph.Walk (mark y) (mark t), p.IsPath ∧
      ∀ z, z ∈ p.support ↔ ∃ x, mark x = z ∧ R t x ∧ R x y := by
    induction y using (measure d).wf.induction with
    | h y ih =>
      by_cases he : t = y
      · subst y
        refine ⟨.nil, .nil, fun z => ?_⟩
        simp only [Walk.support_nil, List.mem_singleton]
        exact ⟨fun h => ⟨t, h.symm, ht, ht⟩, fun ⟨x, hx, htx, hxt⟩ =>
          hx.symm.trans (congrArg mark (ho.anti hxt htx))⟩
      obtain ⟨x, hx, hxy, hd, htx⟩ := (hpar y).2 t ht he
      obtain ⟨p, hp, H⟩ := ih x hd htx
      have adj : F.graph.Adj (mark y) (mark x) := by
        rw [← hx]
        exact F.adj_parent (t := mark y) (by simp [F, mark])
      have inj : Function.Injective (mark (V := V) (n := n)) := by simp [Function.Injective, mark]
      refine ⟨.cons adj p, hp.cons ?_, fun z => ?_⟩
      · intro h
        obtain ⟨w, hw, -, hwx⟩ := (H _).mp h
        obtain rfl := inj hw
        exact hd.ne (congrArg d (ho.anti hxy hwx))
      rw [Walk.support_cons, List.mem_cons, H]
      constructor
      · rintro (rfl | ⟨w, hw, htw, hwx⟩)
        · exact ⟨y, rfl, ht, ho.refl _⟩
        · exact ⟨w, hw, htw, ho.trans hwx hxy⟩
      · rintro ⟨w, hw, htw, hwy⟩
        by_cases e : w = y
        · exact Or.inl (hw.symm.trans (congrArg mark e))
        obtain ⟨x', hx', -, -, hwx⟩ := (hpar y).2 w hwy e
        exact Or.inr ⟨w, hw, htw, inj (hx'.symm.trans hx) ▸ hwx⟩
  refine ⟨F.graph, F.isTree, fun b hb => ?_⟩
  obtain ⟨p, hp, H⟩ := leg _ _ hb.1
  obtain ⟨q, hq, K⟩ := leg _ _ hb.2.1
  refine ⟨p.append q.reverse, Walk.isPath_append_of_isPath hp hq.reverse ?_, fun z => ?_⟩
  · intro z hz hz'
    rw [Walk.support_reverse, List.mem_reverse, K] at hz'
    obtain ⟨x, rfl, htx, hxa⟩ := (H _).mp hz
    obtain ⟨y, hy, -, hyb⟩ := hz'
    have e : y = x := by simpa [mark] using hy
    subst y
    exact congrArg mark (hb.2.2 x htx hxa hyb)
  · rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, H, K]
    simp only [Contains, and_or_left, exists_or]

private theorem paths_fin {n : ℕ} {G : SimpleGraph (Fin n)} [fin : Finite V]
    {T : SimpleGraph V} (ht : T.IsTree) {s t : Fin n → V} (p : ∀ v, T.Walk (s v) (t v))
    (hp : ∀ v, (p v).IsPath) (he : ∀ u v, u ≠ v →
      (G.Adj u v ↔ ∃ z, z ∈ (p u).support ∧ z ∈ (p v).support)) : IsUndirectedPathGraph G := by
  classical
  let := Fintype.ofFinite V
  let f := Iso.map (Fintype.equivFin V) T
  refine ⟨_, _, f.isTree_iff.mp ht, fun v => ((p v).map f.toHom).support.toFinset,
    fun v => ⟨_, _, _, (hp v).map f.injective, rfl⟩, fun u v huv => ?_⟩
  rw [he u v huv]
  simp only [Finset.Nonempty, Finset.mem_inter, List.mem_toFinset, Walk.support_map,
    List.mem_map]
  constructor
  · exact fun ⟨x, hx, hy⟩ => ⟨_, ⟨x, hx, rfl⟩, x, hy, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, y, hy, h⟩
    exact ⟨x, hx, f.injective h ▸ hy⟩

/-! ### Checking a sparse table of path triples -/

private abbrev Edges := List (ℕ × ℕ)
private abbrev Rows := List (ℕ × Triple ℕ)

private def Rel (A : Edges) (x y : ℕ) := (x, y) ∈ A

private def Linked (E : Edges) (x y : ℕ) := Rel E x y ∨ Rel E y x

private def Ordered (L : List ℕ) (A : Edges) :=
  ∀ x ∈ L, Rel A x x ∧ ∀ y ∈ L, (Rel A x y → Rel A y x → x = y) ∧
    ∀ z ∈ L, (Rel A x y → Rel A y z → Rel A x z) ∧
      (Rel A x z → Rel A y z → Linked A x y)

private def Valid (L : List ℕ) (A : Edges) (b : Triple ℕ) :=
  b.1 ∈ L ∧ b.2.1 ∈ L ∧ b.2.2 ∈ L ∧ Rel A b.1 b.2.1 ∧ Rel A b.1 b.2.2 ∧
    ∀ x ∈ L, Rel A b.1 x → Rel A x b.2.1 → Rel A x b.2.2 → x = b.1

private def Listed (B : Rows) (v : ℕ) := ∃ r ∈ B, r.1 = v

private def Drawing (E : Edges) (L : List ℕ) (A : Edges) (B : Rows) :=
  Ordered L A ∧ (∀ e ∈ E, Listed B e.1 ∧ Listed B e.2) ∧
    ∀ r ∈ B, Valid L A r.2 ∧ ∀ s ∈ B, r.1 ≠ s.1 →
      (Linked E r.1 s.1 ↔ Meet (Rel A) r.2 s.2)

private def mapTriple {W : Type} (f : V → W) (b : Triple V) : Triple W :=
  (f b.1, f b.2.1, f b.2.2)

private theorem drawing_sound {i : DominatingSetInstance} {L : List ℕ} {A : Edges} {B : Rows}
    (h : Drawing i.2.1 L A B) : IsUndirectedPathGraph (Graph i) := by
  classical
  let V := {x // x ∈ L}
  let R (x y : V) := Rel A x.val y.val
  have ho : Forest R := {
    refl := fun x => (h.1 _ x.property).1
    anti := fun {x y} a b => Subtype.ext (((h.1 _ x.property).2 _ y.property).1 a b)
    trans := fun {x y z} => (((h.1 _ x.property).2 _ y.property).2 _ z.property).1
    chain := fun {x y z} => (((h.1 _ x.property).2 _ y.property).2 _ z.property).2 }
  obtain ⟨T, ht, walks⟩ := realize ho i.1
  let fresh (v : Fin i.1) : Node V i.1 := some (.inr v)
  have select (v : Fin i.1) : ∃ a b, ∃ p : T.Walk a b, p.IsPath ∧
      ((∃ c, (v.val, mapTriple Subtype.val c) ∈ B ∧ Fork R c ∧
        ∀ z, z ∈ p.support ↔ ∃ x, mark x = z ∧ Contains R c x) ∨
      (¬ Listed B v.val ∧ ∀ z, z ∈ p.support ↔ z = fresh v)) := by
    by_cases hv : Listed B v.val
    · obtain ⟨⟨x, t, a, b⟩, hr, he⟩ := hv
      change x = v.val at he
      subst x
      obtain ⟨h₁, h₂, h₃, ha, hb, hx⟩ := (h.2.2 _ hr).1
      let c : Triple V := (⟨t, h₁⟩, ⟨a, h₂⟩, ⟨b, h₃⟩)
      have hc : Fork R c := ⟨ha, hb, fun z ht' ha' hb' =>
        Subtype.ext (hx _ z.property ht' ha' hb')⟩
      obtain ⟨p, hp, H⟩ := walks c hc
      exact ⟨_, _, p, hp, Or.inl ⟨c, hr, hc, H⟩⟩
    · exact ⟨_, _, Walk.nil (u := fresh v), .nil, Or.inr ⟨hv, by simp⟩⟩
  choose a b p hp H using select
  apply paths_fin ht p hp
  intro u v huv
  have ne : u.val ≠ v.val := fun he => huv (Fin.ext he)
  have ends (e : (Graph i).Adj u v) : Listed B u.val ∧ Listed B v.val := by
    rcases e.2 with he | he
    · exact h.2.1 _ he
    · exact (h.2.1 _ he).symm
  rcases H u with ⟨c, hc, fc, hu⟩ | ⟨hc, hu⟩ <;>
    rcases H v with ⟨d, hd, fd, hv⟩ | ⟨hd, hv⟩
  · have link : (Graph i).Adj u v ↔ Meet R c d :=
      ⟨fun e => (((h.2.2 _ hc).2 _ hd ne).mp e.2),
       fun e => ⟨huv, ((h.2.2 _ hc).2 _ hd ne).mpr e⟩⟩
    rw [link, meet_iff ho fc fd]
    simp only [hu, hv]
    constructor
    · exact fun ⟨x, hx, hy⟩ => ⟨_, ⟨x, rfl, hx⟩, x, rfl, hy⟩
    · rintro ⟨_, ⟨x, rfl, hx⟩, y, he, hy⟩
      have e : y = x := by simpa [mark] using he
      exact ⟨x, hx, e ▸ hy⟩
  · simp [hu, hv, fresh, mark, show ¬ (Graph i).Adj u v from fun e => hd (ends e).2]
  · simp [hu, hv, fresh, mark, show ¬ (Graph i).Adj u v from fun e => hc (ends e).1]
  · simp [hu, hv, fresh, huv, show ¬ (Graph i).Adj u v from fun e => hc (ends e).1]

private def ends (E : Edges) := E.map Prod.fst ++ E.map Prod.snd

private theorem mem_ends {E : Edges} {u v} (h : Linked E u v) : u ∈ ends E := by
  rw [ends, List.mem_append]
  rcases h with h | h
  · exact .inl (List.mem_map_of_mem (f := Prod.fst) (a := (u, v)) h)
  · exact .inr (List.mem_map_of_mem (f := Prod.snd) (a := (v, u)) h)

private theorem number (s : Finset V) (default : V) :
    ∃ (f : V → ℕ) (g : ℕ → V), (∀ x ∈ s, f x < s.card ∧ g (f x) = x) ∧
      ∀ l < s.card, f (g l) = l := by
  classical
  let e := s.equivFin
  let f (x : V) := if h : x ∈ s then (e ⟨x, h⟩).val else 0
  let g (l : ℕ) := if h : l < s.card then (e.symm ⟨l, h⟩).val else default
  refine ⟨f, g, fun x hx => ?_, fun l hl => ?_⟩
  · simp only [f, dite_eq_left hx, g, dite_eq_left (Fin.isLt _)]
    exact ⟨Fin.isLt _, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  · simp [f, g, hl]

private def Compact (n m : ℕ) (L : List ℕ) (A : Edges) (B : Rows) :=
  L.length ≤ 6 * m ∧ (∀ x ∈ L, x < 6 * m) ∧ A.length ≤ (6 * m) ^ 2 ∧
    (∀ e ∈ A, e.1 ∈ L ∧ e.2 ∈ L) ∧ B.length ≤ 2 * m ∧ ∀ r ∈ B, r.1 < n

private theorem drawing_complete {i : DominatingSetInstance} (h : WellFormed i) :
    ∃ L A B, Drawing i.2.1 L A B ∧ Compact i.1 i.2.1.length L A B := by
  classical
  obtain ⟨m, R, b, ho, hb, hg⟩ := forest_of_tree h.2.1
  let D := Finset.univ.filter fun v : Fin i.1 => v.val ∈ ends i.2.1
  have hd (v : Fin i.1) : v ∈ D ↔ v.val ∈ ends i.2.1 := by simp [D]
  have dc : D.card ≤ 2 * i.2.1.length := by
    have hs : D.image Fin.val ⊆ (ends i.2.1).toFinset := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr ((hd v).mp hv)
    have c := (Finset.card_le_card hs).trans (List.toFinset_card_le _)
    simpa [Finset.card_image_of_injective _ Fin.val_injective, ends, two_mul] using c
  let S := D.image (fun v => (b v).1) ∪ D.image (fun v => (b v).2.1) ∪
    D.image (fun v => (b v).2.2)
  have sc : S.card ≤ 6 * i.2.1.length := by
    have bound : S.card ≤ D.card + D.card + D.card :=
      (Finset.card_union_le ..).trans (Nat.add_le_add
        ((Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le
          Finset.card_image_le)) Finset.card_image_le)
    omega
  obtain ⟨f, g, hf, hg'⟩ := number S (b ⟨0, h.2.2.1.trans_le h.2.2.2⟩).1
  let L := List.range S.card
  let A := (L ×ˢ L).filter fun e => decide (R (g e.1) (g e.2))
  let B := D.toList.map fun v => (v.val, mapTriple f (b v))
  have ha {x y} (hx : x ∈ L) (hy : y ∈ L) : Rel A x y ↔ R (g x) (g y) := by
    simp [Rel, A, List.mem_product, hx, hy]
  have inv {x} (hx : x ∈ L) : f (g x) = x := hg' x (List.mem_range.mp hx)
  have ord : Ordered L A := by
    intro x hx
    refine ⟨(ha hx hx).mpr (ho.refl _), fun y hy => ⟨?_, fun z hz => ?_⟩⟩
    · rw [ha hx hy, ha hy hx]
      exact fun hxy hyx => (inv hx).symm.trans ((congrArg f (ho.anti hxy hyx)).trans (inv hy))
    · simp only [Linked, ha hx hy, ha hy hx, ha hy hz, ha hx hz]
      exact ⟨fun a b => ho.trans a b, fun a b => ho.chain a b⟩
  have data (v) (hv : v ∈ D) :
      (f (b v).1 ∈ L ∧ g (f (b v).1) = (b v).1) ∧
      (f (b v).2.1 ∈ L ∧ g (f (b v).2.1) = (b v).2.1) ∧
      (f (b v).2.2 ∈ L ∧ g (f (b v).2.2) = (b v).2.2) := by
    simp only [L, List.mem_range]
    exact ⟨hf _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ hv))), hf _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))),
      hf _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv))⟩
  have listed (v : Fin i.1) (hv : v.val ∈ ends i.2.1) : Listed B v.val :=
    ⟨_, List.mem_map_of_mem (Finset.mem_toList.mpr ((hd v).mpr hv)), rfl⟩
  refine ⟨L, A, B, ⟨ord, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨hu, hv, -, -⟩ := h.1.2 _ he
    exact ⟨listed ⟨_, hu⟩ (mem_ends (v := e.2) (Or.inl he)),
      listed ⟨_, hv⟩ (mem_ends (v := e.1) (Or.inr he))⟩
  · intro r hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨ut, et⟩, ⟨ua, ea⟩, ub, eb⟩ := data u (Finset.mem_toList.mp hu)
    constructor
    · refine ⟨ut, ua, ub, ?_, ?_, fun x hx => ?_⟩
      · simpa only [mapTriple, ha ut ua, et, ea] using (hb u).1
      · simpa only [mapTriple, ha ut ub, et, eb] using (hb u).2.1
      · simp only [mapTriple, ha ut hx, ha hx ua, ha hx ub, et, ea, eb]
        exact fun a b c => (inv hx).symm.trans (congrArg f ((hb u).2.2 _ a b c))
    · intro s hs hne
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs
      obtain ⟨⟨vt, ft⟩, ⟨va, fa⟩, vb, fb⟩ := data v (Finset.mem_toList.mp hv)
      have ne : u ≠ v := fun e => hne (congrArg Fin.val e)
      have link : Linked i.2.1 u.val v.val ↔ Meet R (b u) (b v) :=
        ⟨fun e => (hg u v ne).mp ⟨ne, e⟩, fun e => ((hg u v ne).mpr e).2⟩
      simpa only [Meet, Contains, mapTriple, ha ut vt, ha vt ua, ha vt ub, ha vt ut,
        ha ut va, ha ut vb, ft, fa, fb, et, ea, eb] using link
  · refine ⟨by simpa [L] using sc, fun _ h => (List.mem_range.mp h).trans_le sc,
      (List.length_filter_le ..).trans ?_, fun _ he => List.mem_product.mp
        (List.mem_filter.mp he).1, by simpa [B] using dc, ?_⟩
    · simpa [L, List.length_product, sq] using Nat.mul_le_mul sc sc
    · intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact v.isLt

/-! ### Domination without enumerating isolated vertices -/

-- As in DominatingSetBipartiteMemNP, name the omitted vertices rather than the set.
-- A witness to domination can be taken directly from the path table.
private def Omitted (i : DominatingSetInstance) (B : Rows) (k : ℕ) (D : List ℕ) :=
  D.Nodup ∧ D.length = k ∧ i.1 ≤ i.2.2 + k ∧ ∀ x ∈ D, x < i.1 ∧
    ∃ r ∈ B, r.1 < i.1 ∧ r.1 ∉ D ∧ Linked i.2.1 r.1 x

private theorem omitted_sound {i : DominatingSetInstance} {B : Rows} {k : ℕ} {D : List ℕ}
    (h : Omitted i B k D) : DominatingSetFeasible i := by
  let U := Finset.univ.filter fun v : Fin i.1 => v.val ∈ D
  have mem (v : Fin i.1) : v ∈ U ↔ v.val ∈ D := by simp [U]
  have hs : D.toFinset ⊆ U.image Fin.val := by
    intro x hx
    have hx' := List.mem_toFinset.mp hx
    let v : Fin i.1 := ⟨x, (h.2.2.2 x hx').1⟩
    exact Finset.mem_image.mpr ⟨v, (mem v).mpr hx', rfl⟩
  refine ⟨Uᶜ, ?_, fun v => ?_⟩
  · have hc := (Finset.card_le_card hs).trans Finset.card_image_le
    rw [List.toFinset_card_of_nodup h.1, h.2.1] at hc
    rw [Finset.card_compl, Fintype.card_fin]
    have := h.2.2.1
    omega
  · rw [Finset.mem_compl, mem]
    by_cases hv : v.val ∈ D
    · obtain ⟨r, -, hr, hn, he⟩ := (h.2.2.2 _ hv).2
      let u : Fin i.1 := ⟨r.1, hr⟩
      have ne : u ≠ v := fun e => hn (show u.val ∈ D by rw [e]; exact hv)
      exact Or.inr ⟨u, Finset.mem_compl.mpr (mt (mem u).mp hn), ne, he⟩
    · exact Or.inl hv

private theorem omitted_complete {i : DominatingSetInstance} {L : List ℕ} {A : Edges} {B : Rows}
    (h : Drawing i.2.1 L A B) (hf : DominatingSetFeasible i) :
    ∃ D : List ℕ, Omitted i B D.length D ∧ D.length ≤ 2 * i.2.1.length := by
  obtain ⟨S, hs, hd⟩ := hf
  let D := Sᶜ.toList.map Fin.val
  have mem (v : Fin i.1) : v.val ∈ D ↔ v ∉ S := by simp [D, Fin.val_injective.eq_iff]
  have nd : D.Nodup := (Finset.nodup_toList _).map Fin.val_injective
  have dom (x) (hx : x ∈ D) : x < i.1 ∧ ∃ u : Fin i.1, u.val ∉ D ∧ Linked i.2.1 u.val x := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨u, hu, -, e⟩ := (hd v).resolve_left (Finset.mem_compl.mp (Finset.mem_toList.mp hv))
    exact ⟨v.isLt, u, fun h => (mem u).mp h hu, e⟩
  refine ⟨D, ⟨nd, rfl, ?_, ?_⟩, ?_⟩
  · simp only [D, List.length_map, Finset.length_toList, Finset.card_compl, Fintype.card_fin]
    omega
  · intro x hx
    obtain ⟨hx', u, hu, e⟩ := dom x hx
    have listed : Listed B u.val := by
      rcases e with e | e
      · exact (h.2.1 (u.val, x) e).1
      · exact (h.2.1 (x, u.val) e).2
    obtain ⟨r, hr, eq⟩ := listed
    exact ⟨hx', r, hr, by rw [eq]; exact ⟨u.isLt, hu, e⟩⟩
  · have sub : D ⊆ ends i.2.1 := by
      intro x hx
      obtain ⟨-, u, -, e⟩ := dom x hx
      exact mem_ends (v := u.val) e.symm
    simpa only [ends, List.length_append, List.length_map, two_mul] using nd.length_le_of_subset sub

private abbrev Cert := ℕ × List ℕ × List ℕ × Edges × Rows

private def Accept (i : DominatingSetInstance) (c : Cert) :=
  DominatingSet.WellFormed i ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1 ∧
    Drawing i.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 ∧ Omitted i c.2.2.2.2 c.1 c.2.1

private theorem sound {i : DominatingSetInstance} {c : Cert} (h : Accept i c) :
    WellFormed i ∧ DominatingSetFeasible i := by
  obtain ⟨hw, hp, hk, hd, ho⟩ := h
  exact ⟨⟨hw, drawing_sound hd, hp, hk⟩, omitted_sound ho⟩

/-! ### Bounding the certificate on the canonical input -/

open BitstringEncoding BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open PolyRaw (length_encode_list_le length_encode_prod)

private theorem complete {i : DominatingSetInstance} (hw : WellFormed i)
    (hf : DominatingSetFeasible i) :
    ∃ c, Accept i c ∧ (bitEncode c).length ≤ 4096 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨L, A, B, draw, hl, hl', ha, ha', hb, hb'⟩ := drawing_complete hw
  obtain ⟨D, ho, hd⟩ := omitted_complete draw hf
  refine ⟨(D.length, D, L, A, B), ⟨hw.1, hw.2.2.1, hw.2.2.2, draw, ho⟩, ?_⟩
  let n := (bitEncode i).length
  have hm : i.2.1.length ≤ n := (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have hn : i.1.size ≤ n := by simpa only [length_bitEncode] using PolyRaw.length_encode_fst_le i
  have lab (l) (h : l ∈ L) : l.size ≤ 6 * n :=
    Nat.size_le.mpr ((hl' l h).trans_le (Nat.mul_le_mul_left 6 hm) |>.trans Nat.lt_two_pow_self)
  have hL := bounded_nat_list_encode_length_le L (6 * n) (by omega)
    fun l h => (hl' l h).trans_le (Nat.mul_le_mul_left 6 hm)
  have hA : (bitEncode A).length ≤ (6 * n) ^ 2 * (2 * (18 * n + 1) + 1) := by
    refine (length_encode_list_le A (18 * n + 1) ?_).trans
      (Nat.mul_le_mul_right _ (ha.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 hm) 2)))
    intro e he
    rw [bitEncode_pair_nat_length]
    have h₁ := lab _ (ha' e he).1
    have h₂ := lab _ (ha' e he).2
    omega
  have hB : (bitEncode B).length ≤ 2 * n * (2 * (32 * n + 5) + 1) := by
    refine (length_encode_list_le B (32 * n + 5) ?_).trans
      (Nat.mul_le_mul_right _ (by omega))
    intro r hr
    obtain ⟨ht, hu, hv, -⟩ := (draw.2.2 r hr).1
    have h₀ := (Nat.size_le_size (hb' r hr).le).trans hn
    have h₁ := lab _ ht
    have h₂ := lab _ hu
    have h₃ := lab _ hv
    simp only [length_encode_prod, length_bitEncode]
    omega
  have hD := (list_nat_encode_length_le D n fun l h =>
    (Nat.size_le_size (ho.2.2.2 l h).1.le).trans hn).trans
      (Nat.mul_le_mul_right _ (show D.length ≤ 2 * n by omega))
  have hk : D.length.size ≤ D.length := Nat.size_le.mpr Nat.lt_two_pow_self
  conv_lhs => simp only [length_encode_prod, length_bitEncode]
  nlinarith [Nat.zero_le (n ^ 3)]

/-! ### Polynomial-time checks on framed data -/

attribute [local fun_prop] PolyRaw.le

-- We use the field-checking approach of DominatingSetPartialGridMemNP, but parameterize
-- the check by a decoded instance and certificate. The typed verifier handles the framing.
open Classical in
private theorem polyRaw_check :
    PolyRaw fun z : DominatingSetInstance × Cert => decide (Accept z.1 z.2) := by
  have decideImp (p q : Prop) [Decidable (p → q)] [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by
    rw [Bool.eq_iff_iff]
    simp [imp_iff_not_or]
  -- The outer decision can be classical rather than the list's own instance.
  have decideAll {δ : Type} (l : List δ) (p : δ → Prop) [Decidable (∀ d ∈ l, p d)]
      [DecidablePred p] : decide (∀ d ∈ l, p d) = l.all fun d => decide (p d) := by
    rw [← List.decide_forall_mem (p := p)]
    congr 1
  simp only [Accept, DominatingSet.WellFormed, Drawing, Omitted, Ordered, Listed,
    Valid, Meet, Contains, Linked, Rel, ne_eq, ← List.dedup_eq_self, Bool.decide_and,
    Bool.decide_or, Bool.decide_iff_dist, Bool.beq_eq_decide_eq, decideImp, decideAll,
    List.decide_exists_mem]
  fun_prop

/-- **DOMINATING SET for undirected path graphs belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dominatingSetUndirectedPathGraphs_mem_NP :
    dominatingSetUndirectedPathGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (α := DominatingSetInstance) (β := Cert) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ DominatingSetFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.C 4096 * (Polynomial.X + 1) ^ 3) ?_
  iterate 2
    · repeat first
      | exact polyCanonical_nat | apply polyCanonical_prod
      | apply polyCanonical_list
    · repeat first
      | exact polyDecodable_nat | apply polyDecodable_prod
      | apply polyDecodable_list
  · cases h : bitDecode (α := DominatingSetInstance) x <;>
      simp [dominatingSetUndirectedPathGraphsDec, h]
  · rintro i ⟨hw, hf⟩
    simpa using complete hw hf

end MetaMathlibExt.Complexity.NPComplete.DominatingSetUndirectedPathGraphs
