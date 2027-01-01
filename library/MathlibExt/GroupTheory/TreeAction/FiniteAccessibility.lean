/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TreeAction.FiniteEdges
public import MathlibExt.GroupTheory.TreeAction.VertexStabilizers
import MathlibExt.GroupTheory.TreeAction.Internal.SplittingInduction
import Mathlib.Tactic.Group

/-!
# Accessibility for groups with bounded finite subgroup orders
-/

universe v

open MulAction

namespace MathlibExt.GroupTheory.TreeAction

namespace Internal

/-! ## Transport of actions -/

section

variable {G H X : Type v} [Group G] [Group H]

/-- A splitting with terminal vertex groups. -/
def EndsAt (G : Type v) [Group G] : Prop :=
  ∃ (X : Type v) (_ : MulAction G X) (D : SimpleGraph X), IsFiniteEdgeSplitting G X D ∧
    ∀ x : X, IsTerminal (stabilizer G x)

/-- Pullback along a group isomorphism preserves a finite-edge splitting. -/
theorem transport_split [MulAction G X] {D : SimpleGraph X}
    (h : IsFiniteEdgeSplitting G X D) (e : H ≃* G) :
    let _ : MulAction H X := MulAction.compHom X e.toMonoidHom
    IsFiniteEdgeSplitting H X D := by
  let _ : MulAction H X := MulAction.compHom X e.toMonoidHom
  obtain ⟨hc, ht, ha, hn, hf⟩ := h
  refine ⟨hc, ht, fun g => ha (e g), fun g => hn (e g), ?_⟩
  rintro _ ⟨x, y, he, rfl⟩
  let A := stabilizer H x ⊓ stabilizer H y
  let B := stabilizer G x ⊓ stabilizer G y
  have : Finite B := hf _ ⟨x, y, he, rfl⟩
  let f (a : A) : B := ⟨e a.val, a.property⟩
  exact Finite.of_injective f fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he))

/-- The fixed-vertex property for finite-edge splittings is invariant under isomorphism. -/
public theorem terminal_of_equiv (h : IsTerminal G) (e : G ≃* H) : IsTerminal H := by
  intro X a D hs
  let _ : MulAction G X := MulAction.compHom X e.toMonoidHom
  obtain ⟨x, hx⟩ := h X D (transport_split hs e)
  refine ⟨x, fun g => ?_⟩
  obtain ⟨t, rfl⟩ := e.surjective g
  exact hx t

/-- Existence of a terminal splitting is invariant under isomorphism. -/
theorem EndsAt.of_equiv (h : EndsAt G) (e : G ≃* H) : EndsAt H := by
  obtain ⟨X, a, D, hs, hv⟩ := h
  let act : MulAction H X := MulAction.compHom X e.symm.toMonoidHom
  refine ⟨X, act, D, transport_split hs e.symm, fun x => ?_⟩
  have he : (stabilizer G x).map e.toMonoidHom = stabilizer H x := by
    ext g
    constructor
    · rintro ⟨t, ht, rfl⟩
      change e.symm (e t) • x = x
      rwa [e.symm_apply_apply]
    · intro hg; exact ⟨e.symm g, hg, e.apply_symm_apply g⟩
  exact terminal_of_equiv (hv x) ((e.subgroupMap _).trans (MulEquiv.subgroupCongr he))

/-- A terminal group acts on the one-vertex tree with terminal stabilizer. -/
theorem endsAt_of_terminal (h : IsTerminal G) : EndsAt G := by
  let a : MulAction G PUnit.{v+1} :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  refine ⟨PUnit.{v+1}, a, ⊥, ⟨inferInstance, SimpleGraph.IsTree.of_subsingleton,
    fun _ _ _ h => False.elim h, fun _ _ _ h => False.elim h, ?_⟩, fun x => ?_⟩
  · rintro _ ⟨_, _, h, -⟩; exact False.elim h
  · have he : (⊤ : Subgroup G) = stabilizer G x := top_unique (fun _ _ => rfl) |>.symm
    exact terminal_of_equiv h (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr he))

end

/-! ## Replacing the vertices of a tree by trees -/

section

open SimpleGraph

variable {X : Type*} {Y : X → Type*} {T : SimpleGraph X}

private theorem forest_of_potentials (h : ∀ d : X → X → Multiplicative ℤ,
    (∀ x y, T.Adj x y → d y x = (d x y)⁻¹) →
    ∃ c : X → Multiplicative ℤ, ∀ x y, T.Adj x y → c x * d x y = c y) : T.IsAcyclic := by
  classical
  refine isAcyclic_iff_forall_adj_isBridge.mpr fun x y hxy => isBridge_iff.mpr ?_
  let f (a b : X) : ℤ := if a = x ∧ b = y then 1 else 0
  let d a b := Multiplicative.ofAdd (f a b - f b a)
  obtain ⟨c, hc⟩ := h d (fun a b _ => congrArg Multiplicative.ofAdd (neg_sub (f a b) (f b a)).symm)
  have he (a b : X) (hab : (T.deleteEdges {s(x, y)}).Adj a b) : c a = c b := by
    obtain ⟨ha, hn⟩ := deleteEdges_adj.mp hab
    have h₁ : ¬ (a = x ∧ b = y) := by rintro ⟨rfl, rfl⟩; exact hn rfl
    have h₂ : ¬ (b = x ∧ a = y) := by
      rintro ⟨rfl, rfl⟩; exact hn (Set.mem_singleton_iff.mpr (Sym2.eq_swap ..))
    have h₃ : d a b = 1 := by simp [d, f, h₁, h₂]
    simpa only [h₃, mul_one] using hc a b ha
  have hh (a b : X) (w : (T.deleteEdges {s(x, y)}).Walk a b) : c a = c b := by
    induction w with
    | nil => rfl
    | cons hab _ ih => exact (he _ _ hab).trans ih
  rintro ⟨w⟩
  have hk : d x y = 1 := mul_left_cancel ((hc x y hxy).trans ((hh x y w).symm.trans
    (mul_one (c x)).symm))
  have ht : f x y - f y x = 0 := congrArg Multiplicative.toAdd hk
  simp [f, hxy.ne'] at ht

/-- Each base edge joins one prescribed vertex in each of its two fibres. -/
def splice (T : SimpleGraph X) (D : ∀ x, SimpleGraph (Y x)) (r : ∀ x : X, X → Y x) :
    SimpleGraph (Σ x, Y x) where
  Adj u v := (∃ x a b, (D x).Adj a b ∧ u = ⟨x, a⟩ ∧ v = ⟨x, b⟩) ∨
    ∃ x y, T.Adj x y ∧ u = ⟨x, r x y⟩ ∧ v = ⟨y, r y x⟩
  symm := by
    constructor
    rintro u v (⟨x, a, b, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩)
    · exact Or.inl ⟨x, b, a, h.symm, rfl, rfl⟩
    · exact Or.inr ⟨y, x, h.symm, rfl, rfl⟩
  loopless := by
    constructor
    rintro u (⟨x, a, b, h, rfl, he⟩ | ⟨x, y, h, rfl, he⟩)
    · exact h.ne (eq_of_heq (Sigma.mk.inj he).2)
    · exact h.ne (Sigma.mk.inj he).1

private theorem splice_connected (ht : T.Connected) {D : ∀ x, SimpleGraph (Y x)}
    (hd : ∀ x, (D x).Connected) (r : ∀ x : X, X → Y x) : (splice T D r).Connected := by
  let B := splice T D r
  have hi (x : X) (a b : Y x) : B.Reachable ⟨x, a⟩ ⟨x, b⟩ := by
    let j : D x →g B := ⟨Sigma.mk x, fun {a b} h => Or.inl ⟨x, a, b, h, rfl, rfl⟩⟩
    exact ((hd x) a b).map j
  obtain ⟨o⟩ := ht.nonempty
  have : Nonempty (Σ x, Y x) := ⟨⟨o, r o o⟩⟩
  refine ⟨?_⟩
  rintro ⟨x, a⟩ ⟨y, b⟩
  obtain ⟨w⟩ := ht x y
  induction w with
  | nil => exact hi _ _ _
  | @cons x y z he _ ih =>
    have hh : B.Adj ⟨x, r x y⟩ ⟨y, r y x⟩ := Or.inr ⟨x, y, he, rfl, rfl⟩
    exact (hi x a _).trans (hh.reachable.trans (ih _ b))

/-- Splicing trees at prescribed vertices over the edges of a tree yields a tree. -/
theorem splice_tree (ht : T.IsTree) {D : ∀ x, SimpleGraph (Y x)}
    (hd : ∀ x, (D x).IsTree) (r : ∀ x : X, X → Y x) : (splice T D r).IsTree := by
  refine ⟨splice_connected ht.connected (fun x => (hd x).connected) r,
    forest_of_potentials (fun d h => ?_)⟩
  choose p hp using fun x => exists_potential (hd x) (fun a b => d ⟨x, a⟩ ⟨x, b⟩)
    (fun a b hab => h _ _ (Or.inl ⟨x, a, b, hab, rfl, rfl⟩))
  let w (x y : X) := p x (r x y) * d ⟨x, r x y⟩ ⟨y, r y x⟩ * (p y (r y x))⁻¹
  have hw (x y : X) (he : T.Adj x y) : w y x = (w x y)⁻¹ := by
    unfold w
    rw [h _ _ (Or.inr ⟨x, y, he, rfl, rfl⟩)]; group
  obtain ⟨b, hb⟩ := exists_potential ht w hw
  refine ⟨fun u => b u.1 * p u.1 u.2, ?_⟩
  rintro u v (⟨x, a, c, he, rfl, rfl⟩ | ⟨x, y, he, rfl, rfl⟩)
  · dsimp only; rw [mul_assoc, hp x a c he]
  · dsimp only
    rw [← hb x y he]; unfold w; group

end

/-! ## Equivariant attachments -/

section

open Set

variable {G X : Type v} [Group G] [MulAction G X] {Y : X → Type v}
  [MulAction G (Σ x, Y x)] {T : SimpleGraph X}

private theorem attach_orbits (ha : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hπ : ∀ g : G, ∀ z : (Σ x, Y x), (g • z).1 = g • z.1)
    (h : ∀ x y : X, ∃ z : (Σ x, Y x), z.1 = x ∧
      (T.Adj x y → ∀ g : G, g • x = x → g • y = y → g • z = z)) :
    ∃ r : ∀ x : X, X → Y x, ∀ g : G, ∀ x y, T.Adj x y →
      g • (⟨x, r x y⟩ : Σ x, Y x) = ⟨g • x, r (g • x) (g • y)⟩ := by
  obtain ⟨q, t, hq, ht⟩ := exists_orbit_selectors G (X × X)
  choose b hb hfix using h
  let c (p : X × X) := t p • b (q p).1 (q p).2
  have hc (p : X × X) : (c p).1 = p.1 := by
    unfold c
    rw [hπ, hb]
    exact congrArg Prod.fst (ht p)
  have hadj (p : X × X) (hp : T.Adj p.1 p.2) : T.Adj (q p).1 (q p).2 := by
    have he : q p = (t p)⁻¹ • p := inv_smul_eq_iff.mpr (ht p).symm |>.symm
    rw [he]; exact ha _ _ _ hp
  have he (g : G) (p : X × X) (hp : T.Adj p.1 p.2) : g • c p = c (g • p) := by
    let k := (t (g • p))⁻¹ * g * t p
    have hk : k • q p = q p := by
      unfold k; rw [mul_smul, ht, mul_smul, inv_smul_eq_iff, ← hq g p, ht]
    have hh := hfix _ _ (hadj p hp) k (congrArg Prod.fst hk) (congrArg Prod.snd hk)
    unfold k at hh
    rw [mul_smul, mul_smul, inv_smul_eq_iff] at hh
    unfold c
    rw [hq]; exact hh
  have hr (x y : X) : ∃ a : Y x, c (x,y) = ⟨x, a⟩ := by
    generalize hw : c (x,y) = w
    have h' : w.1 = x := (congrArg Sigma.fst hw).symm.trans (hc (x,y))
    obtain ⟨z, a⟩ := w
    change z = x at h'
    subst z; exact ⟨a, rfl⟩
  choose r hr using hr
  refine ⟨r, fun g x y hxy => ?_⟩
  rw [← hr, ← hr]
  exact he g (x,y) hxy

private theorem fixed_attachment [∀ x, MulAction (stabilizer G x) (Y x)]
    {D : ∀ x, SimpleGraph (Y x)} (hs : IsFiniteEdgeSplitting G X T)
    (hd : ∀ x, IsFiniteEdgeSplitting (stabilizer G x) (Y x) (D x))
    (hact : ∀ x (g : stabilizer G x) (a : Y x),
      g.val • (⟨x, a⟩ : Σ x, Y x) = ⟨x, g • a⟩) (x y : X) :
    ∃ z : (Σ x, Y x), z.1 = x ∧ (T.Adj x y → ∀ g : G, g • x = x → g • y = y → g • z = z) := by
  by_cases hxy : T.Adj x y
  · let E := stabilizer G x ⊓ stabilizer G y
    have : Finite E := hs.2.2.2.2 _ ⟨x, y, hxy, rfl⟩
    let f : E →* stabilizer G x := Subgroup.inclusion inf_le_left
    let act : MulAction E (Y x) := MulAction.compHom (Y x) f
    obtain ⟨a, ha⟩ := fixed_vertex (G := E) (hd x).2.1 (fun g => (hd x).2.2.1 (f g))
      (fun g => (hd x).2.2.2.1 (f g))
    refine ⟨⟨x, a⟩, rfl, fun _ g hx hy => ?_⟩
    let k : E := ⟨g, hx, hy⟩
    exact (hact x (f k) a).trans (congrArg (Sigma.mk x) (ha k))
  obtain ⟨a⟩ := (hd x).2.1.connected.nonempty
  exact ⟨⟨x, a⟩, rfl, fun h => (hxy h).elim⟩

/-- Finite edge stabilizers admit equivariant choices of attachment points in the fibres. -/
theorem attachments [∀ x, MulAction (stabilizer G x) (Y x)]
    {D : ∀ x, SimpleGraph (Y x)} (hs : IsFiniteEdgeSplitting G X T)
    (hd : ∀ x, IsFiniteEdgeSplitting (stabilizer G x) (Y x) (D x))
    (hπ : ∀ g : G, ∀ z : (Σ x, Y x), (g • z).1 = g • z.1)
    (hact : ∀ x (g : stabilizer G x) (a : Y x),
      g.val • (⟨x, a⟩ : Σ x, Y x) = ⟨x, g • a⟩) :
    ∃ r : ∀ x : X, X → Y x, ∀ g : G, ∀ x y, T.Adj x y →
      g • (⟨x, r x y⟩ : Σ x, Y x) = ⟨g • x, r (g • x) (g • y)⟩ :=
  attach_orbits hs.2.2.1 hπ (fixed_attachment hs hd hact)

end

/-! ## Induced actions on families of trees -/

section

variable {G X : Type v} [Group G] [MulAction G X]

/-- Fibre actions agree with the ambient action on each stabilizer. -/
structure TreeFamily (G X : Type v) [Group G] [MulAction G X] where
  /-- The set of vertices above each base vertex. -/
  Y : X → Type v
  /-- The graph on each fibre. -/
  D : ∀ x, SimpleGraph (Y x)
  /-- The action of each vertex stabilizer on its fibre. -/
  action : ∀ x, MulAction (stabilizer G x) (Y x)
  /-- The action on the disjoint union. -/
  total : MulAction G (Σ x, Y x)
  /-- Equivariance of the projection. -/
  proj : ∀ g : G, ∀ z : (Σ x, Y x), (g • z).1 = g • z.1
  /-- Stabilizer actions are the restrictions of the total action. -/
  local_smul : ∀ x (g : stabilizer G x) (a : Y x),
    g.val • (⟨x, a⟩ : Σ x, Y x) = ⟨x, g • a⟩
  /-- The total action maps fibre edges to fibre edges. -/
  edges : ∀ g : G, ∀ x a b, (D x).Adj a b → ∃ u v, (D (g • x)).Adj u v ∧
    g • (⟨x, a⟩ : Σ x, Y x) = ⟨g • x, u⟩ ∧ g • (⟨x, b⟩ : Σ x, Y x) = ⟨g • x, v⟩
  /-- Each fibre is a splitting over finite groups. -/
  small : ∀ x, IsFiniteEdgeSplitting (stabilizer G x) (Y x) (D x)
  /-- Vertex stabilizers in each fibre are terminal. -/
  terminal : ∀ x, ∀ a : Y x, IsTerminal (stabilizer (stabilizer G x) a)

namespace TreeFamily

attribute [local instance] action total

private def move {Z : X → Type v} [∀ x, MulAction (stabilizer G x) (Z x)]
    {x y : X} (h : x = y) (k : G) (hk : k • x = x) (a : Z x) : Z y :=
  h ▸ ((⟨k, hk⟩ : stabilizer G x) • a)

private theorem move_mul {Z : X → Type v} [∀ x, MulAction (stabilizer G x) (Z x)]
    {x y z : X} (h : x = y) (h' : y = z) (k u : G) (hk : k • x = x) (hu : u • y = y)
    (hm : (u * k) • x = x) (a : Z x) :
    move h' u hu (move h k hk a) = move (h.trans h') (u * k) hm a := by
  subst z y
  exact (mul_smul (⟨u, hu⟩ : stabilizer G x) ⟨k, hk⟩ a).symm

private theorem move_adj {Z : X → Type v} [∀ x, MulAction (stabilizer G x) (Z x)]
    {D : ∀ x, SimpleGraph (Z x)} (hd : ∀ x, IsFiniteEdgeSplitting (stabilizer G x) (Z x) (D x))
    {x y : X} (h : x = y) (k : G) (hk : k • x = x) {a b : Z x} (he : (D x).Adj a b) :
    (D y).Adj (move h k hk a) (move h k hk b) := by
  subst y
  exact (hd x).2.2.1 ⟨k, hk⟩ _ _ he

private theorem move_eq {Z : X → Type v} [∀ x, MulAction (stabilizer G x) (Z x)]
    {x : X} {q : X → X} (y : X) (h : q x = q y) (hy : y = x) (k : G)
    (hk : k • q x = q x) (a : Z (q x)) :
    (⟨y, move h k hk a⟩ : Σ u, Z (q u)) = ⟨x, (⟨k, hk⟩ : stabilizer G (q x)) • a⟩ := by
  subst y; rfl

/-- Terminal splittings of the stabilizers can be chosen with compatible transport over orbits. -/
theorem exists_family (h : ∀ x : X, EndsAt (stabilizer G x)) : Nonempty (TreeFamily G X) := by
  classical
  choose Z act D hd ht using h
  obtain ⟨q, t, hq, ht'⟩ := exists_orbit_selectors G X
  let Y (x : X) := Z (q x)
  let k (g : G) (x : X) := (t (g • x))⁻¹ * g * t x
  have hk (g : G) (x : X) : k g x • q x = q x := by
    unfold k
    rw [mul_smul, ht', mul_smul, inv_smul_eq_iff, ← hq g x, ht']
  let F (g : G) (z : Σ x, Y x) : Σ x, Y x :=
    ⟨g • z.1, move (Z := Z) (hq g z.1).symm (k g z.1) (hk g z.1) z.2⟩
  have h1 (z : Σ x, Y x) : F 1 z = z := by
    obtain ⟨x,a⟩ := z
    have he : k 1 x = 1 := by simp [k]
    have he' : (⟨k 1 x, hk 1 x⟩ : stabilizer G (q x)) = 1 := Subtype.ext he
    exact (move_eq (Z := Z) (q := q) (x := x) _ (hq 1 x).symm (one_smul G x) _ (hk 1 x) a).trans
      (by rw [he', one_smul])
  have hmul (g u : G) (z : Σ x, Y x) : F (g * u) z = F g (F u z) := by
    obtain ⟨x, a⟩ := z
    have he : k (g * u) x = k g (u • x) * k u x := by unfold k; rw [mul_smul]; group
    have hh : (k g (u • x) * k u x) • q x = q x := he ▸ hk (g * u) x
    simp only [F, move_mul (Z := Z) (hq u x).symm (hq g (u • x)).symm _ _ _ _ hh]
    have hmove (y z : X) (hy : q x = q y) (hz : q x = q z) (hyz : y = z)
        (v w : G) (hv : v • q x = q x) (hw : w • q x = q x) (hvw : v = w) :
        (⟨y, move (Z := Z) hy v hv a⟩ : Σ i, Y i) = ⟨z, move (Z := Z) hz w hw a⟩ := by
      subst z w; rfl
    exact hmove _ _ _ _ (mul_smul g u x) _ _ _ _ he
  let total : MulAction G (Σ x, Y x) := { smul := F, mul_smul := hmul, one_smul := h1 }
  let e (x : X) : stabilizer G (q x) ≃* stabilizer G x :=
    stabilizerEquivStabilizer (ht' x).symm
  let localAct (x : X) : MulAction (stabilizer G x) (Y x) :=
    MulAction.compHom (Z (q x)) (e x).symm.toMonoidHom
  refine ⟨⟨Y, fun x => D (q x), localAct, total, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro x g a
    have he : k g.val x = ((e x).symm g).val := by
      unfold k
      rw [show g.val • x = x from g.2]; rfl
    refine (move_eq (Z := Z) (q := q) (x := x) _ (hq g.val x).symm g.2 _ (hk g.val x) a).trans ?_
    exact congrArg (Sigma.mk x) (congrArg (fun b : stabilizer G (q x) => b • a) (Subtype.ext he))
  · intro g x a b hab
    exact ⟨_, _, move_adj hd (hq g x).symm _ (hk g x) hab, rfl, rfl⟩
  · intro x
    exact transport_split (hd (q x)) (e x).symm
  · intro x a
    have he : (stabilizer (stabilizer G (q x)) a).map (e x).toMonoidHom =
        stabilizer (stabilizer G x) a := by
      ext g
      constructor
      · rintro ⟨u, hu, rfl⟩
        change (e x).symm (e x u) • a = a
        rwa [MulEquiv.symm_apply_apply]
      · intro hg; exact ⟨(e x).symm g, hg, (e x).apply_symm_apply g⟩
    exact terminal_of_equiv (ht (q x) a) (((e x).subgroupMap _).trans (MulEquiv.subgroupCongr he))

end TreeFamily

end

/-! ## Combining splittings -/

section

variable {G X : Type v} [Group G] [MulAction G X] {T : SimpleGraph X}

namespace TreeFamily

attribute [local instance] action total

variable (s : TreeFamily G X)

private theorem base_move (g : G) {u w : Σ x, s.Y x} (h : g • u = w) : g • u.1 = w.1 :=
  (s.proj g u).symm.trans (congrArg Sigma.fst h)

private theorem fibre_move (x : X) (g : stabilizer G x) {a b : s.Y x}
    (h : g.val • (⟨x, a⟩ : Σ x, s.Y x) = ⟨x, b⟩) : g • a = b :=
  eq_of_heq (Sigma.mk.inj ((s.local_smul x g a).symm.trans h)).2

private theorem stab (x : X) (a : s.Y x) :
    stabilizer G (⟨x, a⟩ : Σ x, s.Y x) =
      (stabilizer (stabilizer G x) a).map (stabilizer G x).subtype := by
  ext g
  constructor
  · intro h
    have he : g • x = x := s.base_move g (show g • (⟨x, a⟩ : Σ x, s.Y x) = ⟨x, a⟩ from h)
    exact ⟨⟨g, he⟩, s.fibre_move x ⟨g, he⟩ h, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact (s.local_smul x k a).trans (congrArg (Sigma.mk x) (show k • a = a from hk))

private theorem edge_finite (hs : IsFiniteEdgeSplitting G X T) (r : ∀ x : X, X → s.Y x)
    (E : Subgroup G) (he : E ∈ edgeStabilizers G (splice T s.D r)) : Finite E := by
  obtain ⟨u, w, huv, rfl⟩ := he
  rcases huv with ⟨x, a, b, hab, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
  · let B := stabilizer (stabilizer G x) a ⊓ stabilizer (stabilizer G x) b
    have : Finite B := (s.small x).2.2.2.2 _ ⟨a, b, hab, rfl⟩
    let H := stabilizer G x
    rw [s.stab, s.stab, ← Subgroup.map_inf _ _ _ H.subtype_injective]
    exact Finite.of_surjective _ (B.equivMapOfInjective H.subtype H.subtype_injective).surjective
  · let B := stabilizer G x ⊓ stabilizer G y
    have : Finite B := hs.2.2.2.2 _ ⟨x, y, hxy, rfl⟩
    have hle : stabilizer G (⟨x, r x y⟩ : Σ x, s.Y x) ⊓
        stabilizer G (⟨y, r y x⟩ : Σ x, s.Y x) ≤ B := by
      rw [s.stab, s.stab]
      exact inf_le_inf (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _)
    exact Finite.of_injective _ (Subgroup.inclusion_injective hle)

/-- A tree of terminal splittings gives a terminal splitting of the acting group. -/
private theorem ends (hs : IsFiniteEdgeSplitting G X T) (s : TreeFamily G X) : EndsAt G := by
  obtain ⟨r, hr⟩ := attachments hs s.small s.proj s.local_smul
  have : Countable X := hs.1
  have : ∀ x, Countable (s.Y x) := fun x => (s.small x).1
  refine ⟨Σ x, s.Y x, s.total, splice T s.D r, ⟨inferInstance,
    splice_tree hs.2.1 (fun x => (s.small x).2.1) r, ?_, ?_, s.edge_finite hs r⟩, ?_⟩
  · rintro g u v (⟨x, a, b, hab, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩)
    · exact Or.inl ⟨g • x, s.edges g x a b hab⟩
    · exact Or.inr ⟨_, _, hs.2.2.1 g x y hxy, hr g x y hxy, hr g y x hxy.symm⟩
  · rintro g u v (⟨x, a, b, hab, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩) h₁ h₂
    · let k : stabilizer G x := ⟨g, s.base_move g h₁⟩
      exact (s.small x).2.2.2.1 k a b hab (s.fibre_move x k h₁) (s.fibre_move x k h₂)
    · exact hs.2.2.2.1 g x y hxy (s.base_move g h₁) (s.base_move g h₂)
  · rintro ⟨x, a⟩
    rw [s.stab]
    exact terminal_of_equiv (s.terminal x a) (Subgroup.equivMapOfInjective _ _
      (stabilizer G x).subtype_injective)

end TreeFamily

/-- If each vertex stabilizer in a small splitting has a small splitting with terminal vertex
stabilizers, the whole group has such a splitting as well. -/
theorem ends_of_vertices (hs : IsFiniteEdgeSplitting G X T)
    (h : ∀ x : X, EndsAt (stabilizer G x)) : EndsAt G :=
  TreeFamily.ends hs (TreeFamily.exists_family h).some

end

private theorem ends_of_bounded (G : Type v) [Group G] [Group.FG G]
    (hb : HasBoundedFiniteSubgroups G) : EndsAt G := by
  have h : ∀ A : Subgroup G, ¬ (Group.FG A → EndsAt A) →
      ∃ (X : Type v) (_ : MulAction A X) (D : SimpleGraph X),
        IsFiniteEdgeSplitting A X D ∧ ∃ x : X, (∃ g : A, g • x ≠ x) ∧
          ¬ (Group.FG (vertex A x) → EndsAt (vertex A x)) := by
    intro A hn
    by_cases ha : Group.FG A
    · have hnot : ¬ IsTerminal A := fun ht => hn fun _ => endsAt_of_terminal ht
      unfold IsTerminal at hnot
      push Not at hnot
      obtain ⟨X, act, D, hs, hmove⟩ := hnot
      have bad : ¬ ∀ x : X, EndsAt (stabilizer A x) := fun hv => hn fun _ => ends_of_vertices hs hv
      obtain ⟨x, hx⟩ := not_forall.mp bad
      refine ⟨X, act, D, hs, x, hmove x, fun he => hx ?_⟩
      have hfg := fg_stabilizer hs.2.1 hs.2.2.1 hs.2.2.2.1
        (fun x y hxy => hs.2.2.2.2 _ ⟨x, y, hxy, rfl⟩) x
      let e := (stabilizer A x).equivMapOfInjective A.subtype A.subtype_injective
      have := (Group.fg_iff_subgroup_fg _).mpr hfg
      exact (he (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective)).of_equiv e.symm
    · exact (hn fun h => (ha h).elim).elim
  have ht := Regular.splitting_induction hb (fun A => Group.FG A → EndsAt A) h
  exact (ht (by infer_instance)).of_equiv Subgroup.topEquiv

end Internal

/-- A finitely generated group with a uniform bound on the orders of its finite subgroups acts
without inversions on a countable tree with finite edge stabilizers. Every vertex stabilizer is
finitely generated and terminal: each of its actions without inversions on a countable tree with
finite edge stabilizers fixes a vertex. Trees here have vertex types in the group's universe.
No finiteness of the quotient graph is asserted.

Source: P. A. Linnell, *On accessibility of groups*, J. Pure Appl. Algebra 30 (1983), 39–46.
This form is formalized here by a different argument. -/
public theorem finite_accessibility (G : Type v) [Group G] [Group.FG G]
    (h : HasBoundedFiniteSubgroups G) :
    ∃ (X : Type v) (_ : MulAction G X) (D : SimpleGraph X), IsFiniteEdgeSplitting G X D ∧
      ∀ x : X, Group.FG (stabilizer G x) ∧ IsTerminal (stabilizer G x) := by
  obtain ⟨X, a, D, hs, ht⟩ := Internal.ends_of_bounded G h
  refine ⟨X, a, D, hs, fun x => ⟨(Group.fg_iff_subgroup_fg _).mpr ?_, ht x⟩⟩
  exact fg_stabilizer hs.2.1 hs.2.2.1 hs.2.2.2.1
    (fun y z hyz => hs.2.2.2.2 _ ⟨y, z, hyz, rfl⟩) x

end MathlibExt.GroupTheory.TreeAction
