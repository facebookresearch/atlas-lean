/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The fundamental group of a group action

Let a group `G` act on a topological space `X` by homeomorphisms (`ContinuousConstSMul G X`) and
let `x : X`. The **fundamental group of the action** `ActionFundamentalGroup G x` is the set of
pairs `(g, [α])` of an element `g : G` and a homotopy class (rel endpoints) of paths `α` in `X` from
`x` to `g • x`, with the product
`(g, [α]) * (h, [β]) = (g * h, [α · g β])`,
where `g β` is the translate of `β` by `g`, a path from `g • x` to `g • (h • x) = (g * h) • x`.
Each declaration assumes only what it uses: the type, the translate and `ext` need only a map
`•` (`SMul G X`, continuous in the second argument for the translate); the product, the unit,
their laws and change of base point need only a monoid action (`Monoid G`, `MulAction G X`); the
inverse, the group structure, the holonomy and `ofFundamentalGroup` use a group `G`. The group
action case above is the special case of these statements for a group.
When `G` acts properly discontinuously (for example a discrete group of isometries of a spherical,
Euclidean or hyperbolic space), this is the orbifold fundamental group of the quotient `X / G`
(GTM 149, §13.3); for other actions it need not be, and the definition here assumes nothing about
the action beyond continuity.

The **holonomy** `holonomy : ActionFundamentalGroup G x →* G` forgets the path. We prove:

* `ActionFundamentalGroup` is a group;
* the holonomy is surjective when `X` is path connected and injective when any two paths in `X`
  with the same endpoints are homotopic (for example when `X` is simply connected), so
  `holonomyEquiv : ActionFundamentalGroup G x ≃* G` for a simply connected `X`;
* the map `ofFundamentalGroup : π₁(X, x) → ActionFundamentalGroup G x` sends a loop class `a` to
  `(1, [a⁻¹])` (the inverse because Mathlib's product `a * b` on `FundamentalGroup X x` traverses
  `b` first); it is injective and its range is the kernel of the holonomy, so
  `1 → π₁(X, x) → ActionFundamentalGroup G x → G` is exact, and for a path connected `X` (where the
  holonomy is surjective) so is `1 → π₁(X, x) → ActionFundamentalGroup G x → G → 1`; for a trivial
  group `G`, `ofFundamentalGroupEquiv` is an isomorphism;
* a homotopy class of paths `γ` from `x` to `y` induces an isomorphism
  `changeBaseEquiv γ : ActionFundamentalGroup G x ≃* ActionFundamentalGroup G y`,
  `(g, [α]) ↦ (g, [γ⁻¹ · α · g γ])`, compatible with the holonomy; this needs only a monoid
  action.

## Main declarations

* `MathlibExt.ActionFundamentalGroup`, `ActionFundamentalGroup.instGroup`.
* `ActionFundamentalGroup.holonomy`, `holonomy_surjective`, `holonomy_injective`,
  `holonomyEquiv`.
* `ActionFundamentalGroup.ofFundamentalGroup`, `ofFundamentalGroup_injective`,
  `range_ofFundamentalGroup`, `ofFundamentalGroup_bijective`, `ofFundamentalGroupEquiv`.
* `ActionFundamentalGroup.changeBaseEquiv`, `changeBaseEquivOfPathConnected`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  §13.3.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

namespace MathlibExt

universe u v

section SMulSect
variable (G : Type u) {X : Type v} [TopologicalSpace X] [SMul G X]

/-- The **fundamental group of the action** of `G` on `X` at `x`: pairs `(g, [α])` of
`g : G` and a homotopy class of paths in `X` from `x` to `g • x`. The type needs only the map `•`.
For a group action, the group structure is `(g, [α]) * (h, [β]) = (g * h, [α · g β])`
(`ActionFundamentalGroup.instGroup`); the product and the unit need only a monoid action. -/
def ActionFundamentalGroup (x : X) : Type (max u v) :=
  Σ g : G, Path.Homotopic.Quotient x (g • x)

end SMulSect

namespace ActionFundamentalGroup

section SMulSect
variable {G : Type u} {X : Type v} [TopologicalSpace X] [SMul G X] [ContinuousConstSMul G X]
  {x : X}

/-- The translate by `g : G` of a homotopy class of paths: the image under `y ↦ g • y`. -/
def translate (g : G) {y z : X} (c : Path.Homotopic.Quotient y z) :
    Path.Homotopic.Quotient (g • y) (g • z) :=
  c.map ⟨fun w => g • w, continuous_const_smul g⟩

private theorem translate_trans (g : G) {y z w : X} (c : Path.Homotopic.Quotient y z)
    (d : Path.Homotopic.Quotient z w) :
    translate g (c.trans d) = (translate g c).trans (translate g d) := by
  induction c using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction d using Path.Homotopic.Quotient.ind with
    | mk q =>
      simp only [translate, ← Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.mk_map, Path.map_trans]

private theorem trans_heq {a b c b' c' : X} (hb : b = b') (hc : c = c')
    {p : Path.Homotopic.Quotient a b} {q : Path.Homotopic.Quotient b c}
    {p' : Path.Homotopic.Quotient a b'} {q' : Path.Homotopic.Quotient b' c'}
    (h1 : p ≍ p') (h2 : q ≍ q') : p.trans q ≍ p'.trans q' := by
  subst hb hc
  rw [eq_of_heq h1, eq_of_heq h2]

private theorem translate_symm (g : G) {a b : X} (c : Path.Homotopic.Quotient a b) :
    translate g c.symm = (translate g c).symm := by
  induction c using Path.Homotopic.Quotient.ind with
  | mk p =>
    simp [translate, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_symm]

private theorem quotient_symm_symm {a b : X} (c : Path.Homotopic.Quotient a b) :
    c.symm.symm = c := by
  induction c using Path.Homotopic.Quotient.ind with
  | mk p => simp [← Path.Homotopic.Quotient.mk_symm]

private theorem cast_trans {a b e a' b' e' : X} (c : Path.Homotopic.Quotient a b)
    (d : Path.Homotopic.Quotient b e) (ha : a' = a) (hb : b' = b) (he : e' = e) :
    (c.cast ha hb).trans (d.cast hb he) = (c.trans d).cast ha he := by
  subst ha hb he
  simp

private theorem cast_refl {a a' : X} (h1 : a' = a) (h2 : a' = a) :
    (Path.Homotopic.Quotient.refl a).cast h1 h2 = Path.Homotopic.Quotient.refl a' := by
  subst h1
  simp

private theorem translate_cast (g : G) {a b a' b' : X} (c : Path.Homotopic.Quotient a b)
    (ha : a' = a) (hb : b' = b) :
    translate g (c.cast ha hb) =
      (translate g c).cast (congrArg (fun y => g • y) ha) (congrArg (fun y => g • y) hb) := by
  rw [translate, translate, Path.Homotopic.Quotient.map_cast]

private theorem translate_refl (g : G) (y : X) :
    translate g (Path.Homotopic.Quotient.refl y) = Path.Homotopic.Quotient.refl (g • y) := by
  simp only [translate, ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_refl]
  apply Path.Homotopic.Quotient.eq.mpr
  exact Path.Homotopic.refl _

omit [ContinuousConstSMul G X] in
/-- Two elements are equal when their group elements agree and their path classes agree after
transport along that equality. -/
@[ext (iff := false)]
theorem ext {a b : ActionFundamentalGroup G x} (h : a.1 = b.1)
    (h' : a.2.cast rfl (congrArg (fun k : G => k • x) h.symm) = b.2) : a = b := by
  obtain ⟨g, A⟩ := a
  obtain ⟨g', B⟩ := b
  dsimp only at h h'
  subst h
  rw [Path.Homotopic.Quotient.cast_rfl_rfl] at h'
  rw [h']

/-- Let `c` be a path homotopy class from `a` to `b` and `d` one from `b` to `e` in a topological
space `X`. Transporting the right endpoint of the second factor of `c.trans d` along
`he : e' = e` is the same as transporting the right endpoint of `c.trans d` along `he`. -/
private theorem trans_cast_right {a b e e' : X} (c : Path.Homotopic.Quotient a b)
    (d : Path.Homotopic.Quotient b e) (he : e' = e) :
    c.trans (d.cast rfl he) = (c.trans d).cast rfl he := by
  simpa only [Path.Homotopic.Quotient.cast_rfl_rfl] using (cast_trans c d rfl rfl he)

/-- Let `c` be a path homotopy class from `a` to `b` and `d` one from `b` to `e` in a topological
space `X`. Transporting the left endpoint of the first factor of `c.trans d` along
`ha : a' = a` is the same as transporting the left endpoint of `c.trans d` along `ha`. -/
private theorem trans_cast_left {a b e a' : X} (c : Path.Homotopic.Quotient a b)
    (d : Path.Homotopic.Quotient b e) (ha : a' = a) :
    (c.cast ha rfl).trans d = (c.trans d).cast ha rfl := by
  simpa only [Path.Homotopic.Quotient.cast_rfl_rfl] using (cast_trans c d ha rfl rfl)

end SMulSect

section MonoidSect
variable {G : Type u} [Monoid G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {x : X}

private theorem translate_mul (g h : G) {y z : X} (c : Path.Homotopic.Quotient y z) :
    translate (g * h) c =
      (translate g (translate h c)).cast (mul_smul g h y) (mul_smul g h z) := by
  induction c using Path.Homotopic.Quotient.ind with
  | mk p =>
    simp only [translate, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast]
    congr 1
    ext t
    simp [mul_smul]

private theorem translate_one_heq {y z : X} (c : Path.Homotopic.Quotient y z) :
    translate (1 : G) c ≍ c := by
  induction c using Path.Homotopic.Quotient.ind with
  | mk p =>
    have hp : p.map (continuous_const_smul (1 : G)) = p.cast (one_smul G y) (one_smul G z) := by
      ext t
      simp
    simp only [translate, ← Path.Homotopic.Quotient.mk_map]
    change Path.Homotopic.Quotient.mk (p.map (continuous_const_smul (1 : G))) ≍ _
    rw [hp, Path.Homotopic.Quotient.mk_cast]
    exact Path.Homotopic.Quotient.cast_heq _ _

private theorem translate_one {y z : X} (c : Path.Homotopic.Quotient y z) :
    translate (1 : G) c = c.cast (one_smul G y) (one_smul G z) :=
  eq_of_heq ((translate_one_heq c).trans (Path.Homotopic.Quotient.cast_heq _ _).symm)

private theorem translate_mul_heq (g h : G) {y z : X} (c : Path.Homotopic.Quotient y z) :
    translate (g * h) c ≍ translate g (translate h c) := by
  rw [translate_mul]
  exact Path.Homotopic.Quotient.cast_heq _ _

noncomputable instance : Mul (ActionFundamentalGroup G x) where
  mul a b := ⟨a.1 * b.1, (a.2.trans (translate a.1 b.2)).cast rfl (mul_smul a.1 b.1 x)⟩

instance : One (ActionFundamentalGroup G x) where
  one := ⟨1, (Path.Homotopic.Quotient.refl x).cast rfl (one_smul G x)⟩

theorem mul_def (a b : ActionFundamentalGroup G x) :
    a * b = ⟨a.1 * b.1, (a.2.trans (translate a.1 b.2)).cast rfl (mul_smul a.1 b.1 x)⟩ :=
  rfl

omit [ContinuousConstSMul G X] in
theorem one_def :
    (1 : ActionFundamentalGroup G x) =
      ⟨1, (Path.Homotopic.Quotient.refl x).cast rfl (one_smul G x)⟩ :=
  rfl

protected theorem mul_one (a : ActionFundamentalGroup G x) : a * 1 = a := by
  obtain ⟨g, A⟩ := a
  refine ext (mul_one g) ?_
  change ((A.trans (translate g
      ((Path.Homotopic.Quotient.refl x).cast rfl (one_smul G x)))).cast rfl
        (mul_smul g 1 x)).cast rfl (congrArg (fun k : G => k • x) (mul_one g).symm) = A
  rw [translate_cast, translate_refl, trans_cast_right A (Path.Homotopic.Quotient.refl (g • x)),
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.cast_cast]
  exact Path.Homotopic.Quotient.cast_rfl_rfl A

protected theorem one_mul (a : ActionFundamentalGroup G x) : 1 * a = a := by
  obtain ⟨g, A⟩ := a
  refine ext (one_mul g) ?_
  change ((((Path.Homotopic.Quotient.refl x).cast rfl (one_smul G x)).trans
      (translate 1 A)).cast rfl (mul_smul 1 g x)).cast rfl
        (congrArg (fun k : G => k • x) (one_mul g).symm) = A
  rw [translate_one, cast_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_cast]
  exact Path.Homotopic.Quotient.cast_rfl_rfl A

protected theorem mul_assoc (a b c : ActionFundamentalGroup G x) : a * b * c = a * (b * c) := by
  obtain ⟨ga, A⟩ := a
  obtain ⟨gb, B⟩ := b
  obtain ⟨gc, C⟩ := c
  induction A using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction B using Path.Homotopic.Quotient.ind with
    | mk q =>
      induction C using Path.Homotopic.Quotient.ind with
      | mk r =>
        refine ext (mul_assoc ga gb gc) ?_
        apply eq_of_heq
        refine (Path.Homotopic.Quotient.cast_heq _ _).trans ?_
        change (((((Path.Homotopic.Quotient.mk p).trans
            (translate ga (Path.Homotopic.Quotient.mk q))).cast rfl (mul_smul ga gb x)).trans
              (translate (ga * gb) (Path.Homotopic.Quotient.mk r))).cast rfl _) ≍
          ((Path.Homotopic.Quotient.mk p).trans (translate ga
            (((Path.Homotopic.Quotient.mk q).trans
              (translate gb (Path.Homotopic.Quotient.mk r))).cast rfl (mul_smul gb gc x)))).cast
                rfl (mul_smul ga (gb * gc) x)
        refine (Path.Homotopic.Quotient.cast_heq _ _).trans ?_
        refine (trans_heq (mul_smul ga gb x) (by simp only [mul_smul])
          (Path.Homotopic.Quotient.cast_heq _ _) (translate_mul_heq ga gb _)).trans ?_
        rw [Path.Homotopic.Quotient.trans_assoc]
        refine HEq.trans ?_ (Path.Homotopic.Quotient.cast_heq _ _).symm
        refine trans_heq rfl (by simp only [mul_smul]) HEq.rfl ?_
        rw [translate_cast, translate_trans]
        exact (Path.Homotopic.Quotient.cast_heq _ _).symm

/-- Change of base point along a homotopy class of paths `γ` from `x` to `y`:
`(g, [α]) ↦ (g, [γ⁻¹ · α · g γ])`. -/
noncomputable def changeBase {y : X} (γ : Path.Homotopic.Quotient x y) :
    ActionFundamentalGroup G x → ActionFundamentalGroup G y :=
  fun a => ⟨a.1, γ.symm.trans (a.2.trans (translate a.1 γ))⟩

/-- Change of base point is multiplicative. -/
theorem changeBase_mul {y : X} (γ : Path.Homotopic.Quotient x y)
    (a b : ActionFundamentalGroup G x) :
    changeBase γ (a * b) = changeBase γ a * changeBase γ b := by
  obtain ⟨g, A⟩ := a
  obtain ⟨h, B⟩ := b
  refine ext rfl ?_
  apply eq_of_heq
  refine (Path.Homotopic.Quotient.cast_heq _ _).trans ?_
  change γ.symm.trans (((A.trans (translate g B)).cast rfl (mul_smul g h x)).trans
      (translate (g * h) γ)) ≍
    ((γ.symm.trans (A.trans (translate g γ))).trans
      (translate g (γ.symm.trans (B.trans (translate h γ))))).cast rfl (mul_smul g h y)
  refine HEq.trans ?_ (Path.Homotopic.Quotient.cast_heq _ _).symm
  refine (trans_heq rfl (mul_smul g h y) HEq.rfl (trans_heq (mul_smul g h x) (mul_smul g h y)
    (Path.Homotopic.Quotient.cast_heq _ _) (translate_mul_heq g h γ))).trans ?_
  apply heq_of_eq
  rw [translate_trans, translate_trans, translate_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
    (translate g γ) (translate g γ).symm, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- Changing the base point along `γ⁻¹` and then along `γ` is the identity. -/
theorem changeBase_changeBase_symm {y : X} (γ : Path.Homotopic.Quotient x y)
    (a : ActionFundamentalGroup G y) : changeBase γ (changeBase γ.symm a) = a := by
  obtain ⟨g, A⟩ := a
  refine ext rfl ?_
  apply eq_of_heq
  refine (Path.Homotopic.Quotient.cast_heq _ _).trans ?_
  apply heq_of_eq
  change γ.symm.trans ((γ.symm.symm.trans (A.trans (translate g γ.symm))).trans
    (translate g γ)) = A
  rw [quotient_symm_symm, translate_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc γ.symm γ,
    Path.Homotopic.Quotient.refl_trans]

/-- **Independence of the base point**: a homotopy class of paths `γ` from `x` to `y` induces an
isomorphism `(g, [α]) ↦ (g, [γ⁻¹ · α · g γ])` of fundamental groups of the action, compatible with
the holonomy. Only a monoid action is needed; a group action is a special case. -/
noncomputable def changeBaseEquiv {y : X} (γ : Path.Homotopic.Quotient x y) :
    ActionFundamentalGroup G x ≃* ActionFundamentalGroup G y where
  toFun := changeBase γ
  invFun := changeBase γ.symm
  left_inv a := by
    have h := changeBase_changeBase_symm (G := G) γ.symm a
    rwa [quotient_symm_symm] at h
  right_inv := changeBase_changeBase_symm γ
  map_mul' := changeBase_mul γ

variable (G) in
/-- For a path connected `X` the fundamental group of the action does not depend on the base
point. -/
noncomputable def changeBaseEquivOfPathConnected [PathConnectedSpace X] (x y : X) :
    ActionFundamentalGroup G x ≃* ActionFundamentalGroup G y :=
  changeBaseEquiv (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y))

end MonoidSect

section GroupSect
variable {G : Type u} [Group G] {X : Type v} [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {x : X}

noncomputable instance : Inv (ActionFundamentalGroup G x) where
  inv a := ⟨a.1⁻¹, (translate a.1⁻¹ a.2.symm).cast (inv_smul_smul a.1 x).symm rfl⟩

theorem inv_def (a : ActionFundamentalGroup G x) :
    a⁻¹ = ⟨a.1⁻¹, (translate a.1⁻¹ a.2.symm).cast (inv_smul_smul a.1 x).symm rfl⟩ :=
  rfl

protected theorem inv_mul_cancel (a : ActionFundamentalGroup G x) : a⁻¹ * a = 1 := by
  obtain ⟨g, A⟩ := a
  refine ext (inv_mul_cancel g) ?_
  change ((((translate g⁻¹ A.symm).cast (inv_smul_smul g x).symm rfl).trans
      (translate g⁻¹ A)).cast rfl (mul_smul g⁻¹ g x)).cast rfl
        (congrArg (fun k : G => k • x) (inv_mul_cancel g).symm) =
      (Path.Homotopic.Quotient.refl x).cast rfl (one_smul G x)
  rw [show translate g⁻¹ A = (translate g⁻¹ A.symm).symm by
      rw [translate_symm, quotient_symm_symm],
    trans_cast_left (translate g⁻¹ A.symm) (translate g⁻¹ A.symm).symm,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.cast_cast,
    Path.Homotopic.Quotient.cast_cast, ← cast_refl (inv_smul_smul g x) (inv_smul_smul g x),
    Path.Homotopic.Quotient.cast_cast]

/-- **The fundamental group of the action is a group.** -/
noncomputable instance instGroup : Group (ActionFundamentalGroup G x) where
  mul_assoc := ActionFundamentalGroup.mul_assoc
  one_mul := ActionFundamentalGroup.one_mul
  mul_one := ActionFundamentalGroup.mul_one
  inv_mul_cancel := ActionFundamentalGroup.inv_mul_cancel

variable (G x)

/-- The **holonomy** `(g, [α]) ↦ g` of the fundamental group of the action, a group homomorphism to
`G`. -/
def holonomy : ActionFundamentalGroup G x →* G where
  toFun a := a.1
  map_one' := rfl
  map_mul' _ _ := rfl

variable {G x}

@[simp]
theorem holonomy_apply (a : ActionFundamentalGroup G x) : holonomy G x a = a.1 :=
  rfl

variable (G x)

/-- If `X` is path connected, the holonomy is surjective: a path from `x` to `g • x` gives an
element with holonomy `g`. -/
theorem holonomy_surjective [PathConnectedSpace X] : Function.Surjective (holonomy G x) :=
  fun g => ⟨⟨g, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x (g • x))⟩, rfl⟩

/-- If any two paths in `X` with the same endpoints are homotopic, the holonomy is injective. The
special case of a simply connected `X` is the usual statement; `X` need not be path connected. -/
theorem holonomy_injective [∀ y z : X, Subsingleton (Path.Homotopic.Quotient y z)] :
    Function.Injective (holonomy G x) := by
  intro a b hab
  exact ext hab (Subsingleton.elim _ _)

/-- **Holonomy isomorphism**: for a group `G` acting by homeomorphisms on a simply connected
space `X`, the holonomy is an isomorphism of the fundamental group of the action at `x` onto
`G`. -/
noncomputable def holonomyEquiv [SimplyConnectedSpace X] : ActionFundamentalGroup G x ≃* G :=
  MulEquiv.ofBijective (holonomy G x) ⟨holonomy_injective G x, holonomy_surjective G x⟩

@[simp]
theorem holonomyEquiv_apply [SimplyConnectedSpace X] (a : ActionFundamentalGroup G x) :
    holonomyEquiv G x a = a.1 :=
  rfl

/-- The inclusion of the fundamental group: a loop class `a` at `x` goes to `(1, [a⁻¹])`. The
inverse turns Mathlib's product on `FundamentalGroup X x` (in which `a * b` traverses `b` first)
into the product of `ActionFundamentalGroup G x` (in which `a * b` traverses `a` first). -/
noncomputable def ofFundamentalGroup : FundamentalGroup X x →* ActionFundamentalGroup G x where
  toFun a := ⟨1, (FundamentalGroup.toPath a⁻¹).cast rfl (one_smul G x)⟩
  map_one' := by
    refine ext rfl ?_
    rw [Path.Homotopic.Quotient.cast_cast]
    rfl
  map_mul' a b := by
    refine ext (mul_one 1).symm ?_
    apply eq_of_heq
    refine (Path.Homotopic.Quotient.cast_heq _ _).trans
      ((Path.Homotopic.Quotient.cast_heq _ _).trans ?_)
    refine HEq.trans ?_ (Path.Homotopic.Quotient.cast_heq _ _).symm
    rw [mul_inv_rev]
    change (FundamentalGroup.toPath a⁻¹).trans (FundamentalGroup.toPath b⁻¹) ≍ _
    exact trans_heq (one_smul G x).symm (by rw [one_smul, one_smul])
      (Path.Homotopic.Quotient.cast_heq _ _).symm
      ((Path.Homotopic.Quotient.cast_heq _ _).symm.trans (translate_one_heq _).symm)

variable {G x}

theorem ofFundamentalGroup_apply (a : FundamentalGroup X x) :
    ofFundamentalGroup G x a = ⟨1, (FundamentalGroup.toPath a⁻¹).cast rfl (one_smul G x)⟩ :=
  rfl

variable (G x)

/-- The image of the fundamental group has trivial holonomy. -/
theorem holonomy_comp_ofFundamentalGroup :
    (holonomy G x).comp (ofFundamentalGroup G x) = 1 :=
  rfl

/-- The inclusion of the fundamental group of `X` into the fundamental group of the action is
injective. -/
theorem ofFundamentalGroup_injective : Function.Injective (ofFundamentalGroup G x) := by
  intro a b hab
  have h1 : (ofFundamentalGroup G x a).2 ≍ FundamentalGroup.toPath a⁻¹ :=
    Path.Homotopic.Quotient.cast_heq _ _
  have h2 : (ofFundamentalGroup G x b).2 ≍ FundamentalGroup.toPath b⁻¹ :=
    Path.Homotopic.Quotient.cast_heq _ _
  have h3 : (ofFundamentalGroup G x a).2 ≍ (ofFundamentalGroup G x b).2 :=
    (Sigma.ext_iff.mp hab).2
  have h4 : FundamentalGroup.toPath a⁻¹ = FundamentalGroup.toPath b⁻¹ :=
    eq_of_heq (h1.symm.trans (h3.trans h2))
  exact inv_injective (CategoryTheory.End.ext h4)

/-- **Exactness in the middle**: the image of the fundamental group is the kernel of the
holonomy, i.e. the elements `(1, [α])`. -/
theorem range_ofFundamentalGroup : (ofFundamentalGroup G x).range = (holonomy G x).ker := by
  ext c
  constructor
  · rintro ⟨a, rfl⟩
    exact (holonomy G x).mem_ker.mpr rfl
  · intro hc
    obtain ⟨g, A⟩ := c
    have hg : g = 1 := MonoidHom.mem_ker.mp hc
    subst hg
    refine ⟨(FundamentalGroup.fromPath (A.cast rfl (one_smul G x).symm))⁻¹, ?_⟩
    refine Sigma.ext rfl ?_
    have hq : FundamentalGroup.toPath
        (FundamentalGroup.fromPath (A.cast rfl (one_smul G x).symm))⁻¹⁻¹ =
        A.cast rfl (one_smul G x).symm := by
      rw [inv_inv]
    exact (Path.Homotopic.Quotient.cast_heq _ _).trans
      ((heq_of_eq hq).trans (Path.Homotopic.Quotient.cast_heq rfl (one_smul G x).symm))

/-! ### Change of base point -/

variable {G x}

@[simp]
theorem holonomy_changeBase {y : X} (γ : Path.Homotopic.Quotient x y)
    (a : ActionFundamentalGroup G x) : holonomy G y (changeBase γ a) = holonomy G x a :=
  rfl

theorem holonomy_comp_changeBaseEquiv {y : X} (γ : Path.Homotopic.Quotient x y) :
    (holonomy G y).comp (changeBaseEquiv γ).toMonoidHom = holonomy G x :=
  rfl

variable (G)

/-! ### The trivial group -/

variable (x)

/-- For a trivial group `G` the inclusion of the fundamental group is an isomorphism. -/
theorem ofFundamentalGroup_bijective [Subsingleton G] :
    Function.Bijective (ofFundamentalGroup G x) := by
  refine ⟨ofFundamentalGroup_injective G x, fun c => ?_⟩
  have hc : c ∈ (holonomy G x).ker := (holonomy G x).mem_ker.mpr (Subsingleton.elim _ _)
  rw [← range_ofFundamentalGroup] at hc
  exact hc

/-- For a trivial group `G`, the fundamental group of the action is the fundamental group of
`X`. -/
noncomputable def ofFundamentalGroupEquiv [Subsingleton G] :
    FundamentalGroup X x ≃* ActionFundamentalGroup G x :=
  MulEquiv.ofBijective (ofFundamentalGroup G x) (ofFundamentalGroup_bijective G x)

@[simp]
theorem ofFundamentalGroupEquiv_apply [Subsingleton G] (a : FundamentalGroup X x) :
    ofFundamentalGroupEquiv G x a = ofFundamentalGroup G x a :=
  rfl

end GroupSect

end ActionFundamentalGroup

end MathlibExt
