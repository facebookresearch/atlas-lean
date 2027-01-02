/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TreeAction.Internal.Cocycle
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Finite generation of vertex stabilizers
-/

@[expose] public section

open Set MulAction SimpleGraph Filter

namespace MathlibExt.GroupTheory.TreeAction

namespace Internal

/-! ## Restricting to finitely many edge orbits -/

section

variable {G X : Type*} [Group G] [MulAction G X] {T : SimpleGraph X}

/-- The subgraph whose edges can be translated into the indicated vertex set. -/
def orbitEdges (G : Type*) [Group G] [MulAction G X] (T : SimpleGraph X) (K : Set X) :
    SimpleGraph X where
  Adj x y := T.Adj x y ∧ ∃ g : G, g • x ∈ K ∧ g • y ∈ K
  symm := ⟨by rintro x y ⟨h, g, hx, hy⟩; exact ⟨h.symm, g, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The orbit subgraph is a subgraph of the original tree. -/
theorem orbitEdges_le (G : Type*) [Group G] [MulAction G X] (T : SimpleGraph X) (K : Set X) :
    orbitEdges G T K ≤ T := fun _ _ h => h.1

/-- The orbit subgraph is invariant under the action. -/
theorem orbitEdges_invariant {K : Set X}
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y)) (g : G)
    (x y : X) (hxy : (orbitEdges G T K).Adj x y) : (orbitEdges G T K).Adj (g • x) (g • y) := by
  obtain ⟨h, t, hx, hy⟩ := hxy
  refine ⟨hact g x y h, t * g⁻¹, ?_, ?_⟩ <;> rw [mul_smul, inv_smul_smul] <;> assumption

/-- A finite set of seeds gives finitely many edge orbits. -/
theorem orbitEdges_finite {K : Set X} (hf : K.Finite)
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y)) :
      FiniteEdges G (orbitEdges G T K) := by
  let F := {p ∈ K ×ˢ K | (orbitEdges G T K).Adj p.1 p.2}
  refine ⟨F, (hf.prod hf).sep _, fun _ hp => hp.2, fun x y hxy => ?_⟩
  obtain ⟨g, hx, hy⟩ := hxy.2
  exact ⟨(g • x, g • y), ⟨⟨hx, hy⟩, orbitEdges_invariant hact g x y hxy⟩,
    g⁻¹, inv_smul_smul _ _, inv_smul_smul _ _⟩

private theorem reachable_of_support (G : Type*) [Group G] [MulAction G X] {K : Set X}
    {x y : X} (w : T.Walk x y) (h : ∀ z ∈ w.support, z ∈ K) :
    (orbitEdges G T K).Reachable x y := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons x y z hxy w ih =>
    rw [Walk.support_cons, List.forall_mem_cons] at h
    have he : (orbitEdges G T K).Adj x y := ⟨hxy, 1, by rw [one_smul]; exact h.1,
      by rw [one_smul]; exact h.2 _ w.start_mem_support⟩
    exact he.reachable.trans (ih h.2)

/-- A finite target set can be reached from a fixed vertex using finitely many edge orbits. -/
theorem finite_tracks (G : Type*) [Group G] [MulAction G X] (hT : T.Connected) (o : X)
    {D : Set X} (hf : D.Finite) : ∃ K : Set X, K.Finite ∧
      ∀ y ∈ D, (orbitEdges G T K).Reachable o y := by
  let p (y : D) : T.Walk o y.val := Classical.choice (hT o y.val)
  have : Finite D := hf.to_subtype
  let K := ⋃ y : D, {x | x ∈ (p y).support}
  refine ⟨K, finite_iUnion (fun y => (p y).support.finite_toSet), fun y hy => ?_⟩
  exact reachable_of_support G (p ⟨y, hy⟩) fun z hz => mem_iUnion.mpr ⟨⟨y, hy⟩, hz⟩

/-- Elements sending the given vertex into its own connected component. -/
def componentGroup (T : SimpleGraph X)
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y)) (o : X) : Subgroup G where
  carrier := {g | T.Reachable o (g • o)}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh
    let u : T →g T := ⟨fun y => g • y, fun {x y} => hact g x y⟩
    change T.Reachable o ((g * h) • o)
    rw [mul_smul]
    exact Reachable.trans hg (Reachable.map u hh)
  inv_mem' := by
    intro g hg
    let u : T →g T := ⟨fun y => g⁻¹ • y, fun {x y} => hact g⁻¹ x y⟩
    have h : T.Reachable (g⁻¹ • g • o) (g⁻¹ • o) := Reachable.map u (Reachable.symm hg)
    rwa [inv_smul_smul] at h

/-- Restriction to an invariant set preserves finiteness of the set of edge orbits. -/
theorem finite_induce {B : SimpleGraph X} {Y : Set X} [MulAction G Y]
    (hy : ∀ g : G, ∀ y : Y, (g • y).val = g • y.val) (hf : FiniteEdges G B) :
    FiniteEdges G (B.induce Y) := by
  obtain ⟨F, hF, hh, h⟩ := hf
  let j (p : Y × Y) := (p.1.val, p.2.val)
  have hj : Function.Injective j := fun _ _ he => Prod.ext (Subtype.ext (Prod.mk.inj he).1)
    (Subtype.ext (Prod.mk.inj he).2)
  refine ⟨j ⁻¹' F, hF.preimage hj.injOn, fun p hp => hh _ hp, fun x y hxy => ?_⟩
  obtain ⟨p, hp, g, hx, hy'⟩ := h _ _ (show B.Adj x.val y.val from hxy)
  refine ⟨(g⁻¹ • x, g⁻¹ • y), ?_, g, smul_inv_smul _ _, smul_inv_smul _ _⟩
  change ((g⁻¹ • x).val, (g⁻¹ • y).val) ∈ F
  rw [hy, hy, ← hx, ← hy', inv_smul_smul, inv_smul_smul]; exact hp

end

/-! ## Switching two copies over a subgroup -/

section

namespace Switch

variable {G : Type*} [Group G] (V : Subgroup G)

/-- Left translation on the group coordinate of two copies of the group. -/
def left (g : G) : Equiv.Perm (G × Bool) := (Equiv.mulLeft g).prodCongr (Equiv.refl _)

/-- `Equiv.mulLeft_mul` on the first coordinate of `G × Bool`, fixing the second. -/
theorem left_mul (g h : G) : left (g * h) = left g * left h :=
  congrArg (fun e : Equiv.Perm G => e.prodCongr (Equiv.refl Bool)) (Equiv.mulLeft_mul g h)

/-- Interchange the two copies precisely over the specified subgroup. -/
noncomputable def flip (V : Subgroup G) : Equiv.Perm (G × Bool) := by
  classical
  let t := fun p : G × Bool => (p.1, if p.1 ∈ V then !p.2 else p.2)
  have ht : Function.Involutive t := by
    rintro ⟨x, b⟩
    by_cases hx : x ∈ V <;> simp [t, hx]
  exact ⟨t, t, ht, ht⟩

/-- The translations commuting with the switch are indexed by the subgroup. -/
theorem commutes {g : G} : Commute (flip V) (left g) ↔ g ∈ V := by
  classical
  constructor
  · intro h
    by_contra hn
    have he := DFunLike.congr_fun h.eq (1, false)
    simp [Equiv.Perm.mul_apply, flip, left, hn] at he
  · intro hg
    apply Equiv.ext
    rintro ⟨x, b⟩
    have he : g * x ∈ V ↔ x ∈ V := V.mul_mem_cancel_left hg
    simp [Equiv.Perm.mul_apply, left, flip, he]

end Switch

end

/-! ## Lifts on vertex groups -/

section

open Approx

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X] {T : SimpleGraph X}

private theorem independent_lift (s : SectionOf A X) (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (hf : FiniteEdges A T)
    (he : ∀ x y, T.Adj x y → Finite (stabilizer A x ⊓ stabilizer A y : Subgroup A))
    (N : Approx G) (a : ∀ C : s.marks, N.Lift C.val) :
    ∃ b : N.Lift A, ∀ C : s.marks, ∀ᶠ i in N.l, ∀ x ∈ C.val, b.val x i = (a C).val x i := by
  have hh (x y : X) (h : T.Adj x y) : ∀ᶠ i in N.l, ∀ g : A, g • x = x → g • y = y →
      s.localRep a g x i = s.localRep a g y i := by
    let E := stabilizer A x ⊓ stabilizer A y
    have hf : (E : Set A).Finite := finite_coe_iff.mp (he x y h)
    have ht : ∀ᶠ i in N.l, ∀ g ∈ E, s.localRep a g x i = s.localRep a g y i := by
      refine hf.eventually_all.mpr fun g _ => ?_
      filter_upwards [s.converges a g x, s.converges a g y] with i h₁ h₂
      exact h₁.trans h₂.symm
    exact ht.mono fun i hi g hx hy => hi g ⟨hx, hy⟩
  obtain ⟨ψ, hψ, h⟩ := (s.cocycle a).glue_eventual hT hact hni (s.converges a) hf hh
  refine ⟨liftOfHom ψ hψ, ?_⟩
  rintro ⟨B, x, rfl⟩
  filter_upwards [h (s.r x), s.at_rep a x] with i hi hh g hg
  obtain ⟨k, hk, rfl⟩ := hg
  change (liftOfHom ψ hψ).val k i = (a (s.ix x)).val k i
  rw [liftOfHom_apply]
  exact (hi k hk).trans (hh k hk)

namespace Switch

variable (V : Subgroup G)

private noncomputable abbrev smallNet : Approx G where
  I := Finset V
  l := atTop
  ne := by classical exact (inferInstance : (atTop : Filter (Finset V)).NeBot)
  U _ := Equiv.Perm (G × Bool)
  group _ := inferInstance
  rep x _ := left x
  mul x y := Eventually.of_forall fun _ => left_mul _ _

private def partialGroup (i : Finset V) : Subgroup G :=
  Subgroup.closure (V.subtype '' (i : Set V))

private noncomputable def twisted : (smallNet V).Lift V where
  val x i := MulAut.conj (flip (partialGroup V i)) (left x)
  mul x _ y _ i := by rw [left_mul, map_mul]
  near x hx := by
    classical
    filter_upwards [eventually_ge_atTop ({⟨x, hx⟩} : Finset V)] with i hi
    have hm : x ∈ partialGroup V i :=
      Subgroup.subset_closure ⟨⟨x, hx⟩, hi (Finset.mem_singleton_self _), rfl⟩
    change flip (partialGroup V i) * left x * (flip (partialGroup V i))⁻¹ = left x
    rw [((commutes _).mpr hm).eq, mul_inv_cancel_right]

private noncomputable def patchAt (B : Subgroup G) : (smallNet V).Lift B := by
  classical
  exact if h : B = V then h.symm ▸ twisted V else
    ⟨fun x _ => left x, fun x _ y _ _ => left_mul x y, fun _ _ => Eventually.of_forall fun _ => rfl⟩

private theorem eventually_regular [Group.FG A] (b : (smallNet V).Lift A) :
    ∀ᶠ i in (smallNet V).l, ∀ g ∈ A, b.val g i = left g := by
  obtain ⟨S, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  let p : A →* Equiv.Perm (G × Bool) := MonoidHom.mk' (fun x => left x.val)
    (fun x y => left_mul x.val y.val)
  have hh : ∀ᶠ i in (smallNet V).l, ∀ g ∈ S, b.val g i = left (g : G) :=
    hf.eventually_all.mpr fun g _ => b.near _ g.2
  filter_upwards [hh] with i hi g hg
  have he : b.hom i = p := MonoidHom.eq_of_eqOn_dense hs (fun x hx => hi x hx)
  exact DFunLike.congr_fun he ⟨g, hg⟩

/-- Vertex representatives have finitely generated stabilizers under the finite-orbit hypotheses. -/
private theorem vertex_fg [Group.FG A] (s : SectionOf A X) (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (hf : FiniteEdges A T)
    (he : ∀ x y, T.Adj x y → Finite (stabilizer A x ⊓ stabilizer A y : Subgroup A))
    (hv : V ∈ s.marks) : V.FG := by
  classical
  obtain ⟨b, hb⟩ := independent_lift s hT hact hni hf he (smallNet V) (fun C => patchAt V C.val)
  have hvA : V ≤ A := by obtain ⟨x, rfl⟩ := hv; exact vertex_le _ _
  have hh := hb ⟨V, hv⟩
  change ∀ᶠ i in (smallNet V).l, ∀ x ∈ V, b.val x i = (patchAt V V).val x i at hh
  rw [patchAt, dite_eq_left (rfl : V = V)] at hh
  have : (smallNet V).l.NeBot := (smallNet V).ne
  obtain ⟨i, hi, ht⟩ := (hh.and (eventually_regular V b)).exists
  refine (Subgroup.fg_iff _).mpr ⟨V.subtype '' (i : Set V), le_antisymm ?_ ?_,
    i.finite_toSet.image _⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨x, _, rfl⟩; exact x.2
  · intro x hx
    have h := (hi x hx).symm.trans (ht x (hvA hx))
    change flip (partialGroup V i) * left x * (flip (partialGroup V i))⁻¹ = left x at h
    exact (commutes _).mp (mul_inv_eq_iff_eq_mul.mp h)

end Switch

end

variable {G X : Type*} [Group G] {A : Subgroup G} [MulAction A X] {T : SimpleGraph X}

/-- Vertex stabilizers are finitely generated for a finitely generated action over finite groups. -/
private theorem vertex_generated [Group.FG A] (hT : T.IsTree)
    (hact : ∀ g : A, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : A, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (he : ∀ x y, T.Adj x y → Finite (stabilizer A x ⊓ stabilizer A y : Subgroup A))
    (o : X) : (vertex A o).FG := by
  obtain ⟨S, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  obtain ⟨K, hk, hreach⟩ := finite_tracks A hT.connected o (hf.image (fun g : A => g • o))
  let B := orbitEdges A T K
  have hb : ∀ g : A, ∀ x y, B.Adj x y → B.Adj (g • x) (g • y) := orbitEdges_invariant hact
  have hle : B ≤ T := orbitEdges_le _ _ _
  have hL : (⊤ : Subgroup A) ≤ componentGroup B hb o :=
    hs.ge.trans ((Subgroup.closure_le _).mpr fun g hg => hreach _ ⟨g, hg, rfl⟩)
  let Y := {x | B.Reachable o x}
  have hi (g : A) (x : X) (hx : x ∈ Y) : g • x ∈ Y := by
    let u : B →g B := ⟨fun y => g • y, fun {a b} => hb g a b⟩
    have hg : B.Reachable o (g • o) := hL (Subgroup.mem_top g)
    exact hg.trans (Reachable.map u hx)
  let action : MulAction A Y := {
    smul := fun g x => ⟨g • x.val, hi g x.val x.property⟩
    one_smul := fun x => Subtype.ext (one_smul A x.val)
    mul_smul := fun g k x => Subtype.ext (mul_smul g k x.val) }
  have hstab (y : Y) : stabilizer A y = stabilizer A y.val := by
    ext g
    exact ⟨fun h => congrArg Subtype.val (show g • y = y from h),
      fun h => Subtype.ext (show g • y.val = y.val from h)⟩
  have ht : (B.induce Y).IsTree :=
    ⟨by
      have hY : Y = (B.connectedComponentMk o).supp := by
        ext x
        change B.Reachable o x ↔ x ∈ (B.connectedComponentMk o).supp
        rw [ConnectedComponent.mem_supp_iff, eq_comm, ConnectedComponent.eq]
      rw [hY]
      exact (B.connectedComponentMk o).connected_toSimpleGraph,
      (hT.isAcyclic.anti hle).induce _⟩
  obtain ⟨s⟩ := SectionOf.exists_section A Y
  let y : Y := ⟨o, Reachable.refl _⟩
  have hfg : (vertex A (s.r y)).FG := by
    refine Switch.vertex_fg _ s ht (fun g _ _ h => hb g _ _ h) ?_
      (finite_induce (fun _ _ => rfl) (orbitEdges_finite hk hact)) ?_ (s.ix y).property
    · intro g x z h h₁ h₂
      exact hni g _ _ (hle h) (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
    · intro x z h
      rw [hstab, hstab]; exact he _ _ (hle h)
  obtain ⟨R, hr, hR⟩ := (Subgroup.fg_iff _).mp hfg
  let f := (MulAut.conj (s.t y : G)).toMonoidHom
  refine (Subgroup.fg_iff _).mpr ⟨f '' R, ?_, hR.image f⟩
  rw [← MonoidHom.map_closure, hr, ← vertex_conj, s.back, vertex, hstab]
  rfl

end Internal

open Internal

variable {G X : Type*} [Group G] [MulAction G X] {T : SimpleGraph X}

/-- Let a finitely generated group act on the vertices of a tree, preserving adjacency and
without exchanging the endpoints of any edge. If the intersection of the stabilizers of each
pair of adjacent vertices is finite, then the stabilizer of every vertex is finitely generated. -/
theorem fg_stabilizer [Group.FG G] (hT : T.IsTree)
    (hact : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : G, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x)
    (he : ∀ x y, T.Adj x y → Finite (stabilizer G x ⊓ stabilizer G y : Subgroup G))
    (o : X) : (stabilizer G o).FG := by
  rw [← vertex_top]
  refine vertex_generated hT (fun g => hact g) (fun g => hni g) ?_ o
  intro y z hyz
  let A := stabilizer (⊤ : Subgroup G) y ⊓ stabilizer (⊤ : Subgroup G) z
  let B := stabilizer G y ⊓ stabilizer G z
  have : Finite B := he y z hyz
  let f (a : A) : B := ⟨a.val.val, a.2⟩
  refine Finite.of_injective f fun u v h => ?_
  have h' : u.val.val = v.val.val := congrArg (fun z : B => z.val) h
  exact Subtype.ext (Subtype.ext h')

end MathlibExt.GroupTheory.TreeAction
