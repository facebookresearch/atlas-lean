/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Covering.BasedIsomorphism
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.GroupTheory.GroupExtension.Basic
import Mathlib.Tactic

/-! # Lifting a group of base symmetries through a covering

A lift of one base homeomorphism need not extend to a lift of a group action. For an action of
an abstract group by homeomorphisms we keep the group element as well as the upstairs map.
Projection from the resulting group of pairs has deck group as kernel. It only surjects onto
the subgroup of liftable elements in general. For the cyclic group of rotations of the circle
all elements lift through every positive power cover, but the extension splits precisely when
the covering degree and the order of the acting group are coprime.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s
  online edition, §1.3, Proposition 1.33, pp. 61–62 (individual lifting criterion), and
  Proposition 1.37, p. 67 (marked covering isomorphisms). The group extension and the rotation
  splitting computation are derived here, not asserted by these propositions.
-/

public section

noncomputable section

open Function Set Topology FundamentalGroup

namespace CoverActionLift

variable {G E X : Type*} [Group G] [TopologicalSpace E] [TopologicalSpace X]
variable (p : E → X) (ρ : G →* (X ≃ₜ X))

/-- **The group of lifts of base symmetries.**

Let an abstract group $G$ act by homeomorphisms on $X$, and let $p:E\to X$ be a map. A lifted
symmetry is a pair $(g,h)$, where $h$ is a homeomorphism of $E$ and $p\circ h=\rho(g)\circ p$.
These pairs form a subgroup of $G\times\operatorname{Homeo}(E)$ with componentwise
multiplication. The element $g$ is part of the data, even if the action on $X$ is not faithful.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for lifting individual maps, and
Proposition 1.37, p. 67, for marked covering isomorphisms. The subgroup of all lifted
symmetries is derived here; it does not require a group structure on either space. -/
def lifts : Subgroup (G × (E ≃ₜ E)) where
  carrier := {u | p ∘ u.2 = ρ u.1 ∘ p}
  one_mem' := by change p ∘ (1 : E ≃ₜ E) = ρ 1 ∘ p; rw [map_one]; rfl
  mul_mem' := by
    rintro ⟨g, h⟩ ⟨g', h'⟩ a b
    change p ∘ h = ρ g ∘ p at a; change p ∘ h' = ρ g' ∘ p at b
    change p ∘ (h * h') = ρ (g * g') ∘ p; rw [map_mul]; funext z
    exact (congrFun a (h' z)).trans (congrArg (ρ g) (congrFun b z))
  inv_mem' := by
    rintro ⟨g, h⟩ a; change p ∘ h = ρ g ∘ p at a
    change p ∘ h.symm = ρ g⁻¹ ∘ p; rw [map_inv]; funext z
    apply (ρ g).injective
    exact (congrFun a (h.symm z)).symm.trans
      ((congrArg p (h.apply_symm_apply z)).trans ((ρ g).apply_symm_apply _).symm)

def base : lifts p ρ →* G := (MonoidHom.fst _ _).comp (lifts p ρ).subtype

def upstairs : lifts p ρ →* (E ≃ₜ E) := (MonoidHom.snd _ _).comp (lifts p ρ).subtype

abbrev liftable := (base p ρ).range

theorem triangle (u : lifts p ρ) : p ∘ upstairs p ρ u = ρ (base p ρ u) ∘ p := u.property

theorem mem_liftable (g : G) : g ∈ liftable p ρ ↔ ∃ h : E ≃ₜ E, p ∘ h = ρ g ∘ p := by
  constructor
  · rintro ⟨⟨⟨g, h⟩, eq⟩, rfl⟩; exact ⟨h, eq⟩
  · rintro ⟨h, eq⟩; exact ⟨⟨(g, h), eq⟩, rfl⟩

def kernelInclusion : deck p →* lifts p ρ where
  toFun d := ⟨(1, d.val), by change p ∘ d.val = ρ 1 ∘ p; rw [map_one]; exact d.property⟩
  map_one' := by rfl
  map_mul' _ _ := Subtype.ext (Prod.ext (one_mul _).symm rfl)

private lemma inclusion_injective : Injective (kernelInclusion p ρ) := fun _ _ h ↦
  Subtype.ext (congrArg (fun u : lifts p ρ ↦ u.val.2) h)

theorem kernel_exact : (kernelInclusion p ρ).range = (base p ρ).ker := by
  ext u; constructor
  · rintro ⟨d, rfl⟩; rfl
  · intro he; obtain ⟨⟨g, h⟩, eq⟩ := u; change g = 1 at he; subst g
    change p ∘ h = ρ 1 ∘ p at eq; rw [map_one] at eq; exact ⟨⟨h, eq⟩, rfl⟩

/-- **The deck extension over the subgroup of liftable symmetries.**

For an action on the base of $p:E\to X$, projection of the group of lifted pairs $(g,h)$ has
image exactly the subgroup of $G$ whose elements admit homeomorphic lifts. Its kernel is the
copy of the full deck group given by $d\mapsto(1,d)$. This gives a short exact sequence with
quotient the liftable subgroup, not necessarily all of $G$. In any nonempty fiber two lifts
differ by a unique deck transformation on the left.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for lifting individual maps, and
Proposition 1.37, p. 67, for marked covering isomorphisms. The short exact sequence over the
liftable subgroup is derived here. -/
def extension : GroupExtension (deck p) (lifts p ρ) (liftable p ρ) where
  inl := kernelInclusion p ρ
  rightHom := (base p ρ).rangeRestrict
  inl_injective := inclusion_injective ..
  range_inl_eq_ker_rightHom := by
    rw [kernel_exact]; ext u
    exact ⟨fun he ↦ Subtype.ext he, fun he ↦ congrArg Subtype.val he⟩
  rightHom_surjective := (base p ρ).rangeRestrict_surjective

theorem lift_fiber (u v : lifts p ρ) (h : base p ρ u = base p ρ v) :
    ∃! d : deck p, kernelInclusion p ρ d * v = u := by
  have he : u * v⁻¹ ∈ (base p ρ).ker := by
    change base p ρ (u * v⁻¹) = 1; rw [map_mul, map_inv, h, mul_inv_cancel]
  rw [← kernel_exact] at he; obtain ⟨d, hd⟩ := he
  exact ⟨d, eq_mul_inv_iff_mul_eq.mp hd, fun d' eq ↦
    inclusion_injective p ρ ((eq_mul_inv_iff_mul_eq.mpr eq).trans hd.symm)⟩

section Recognition

variable [LocallyPathConnectedSpace X] [ConnectedSpace E] (hp : IsCoveringMap p)

/-- **Recognizing a liftable symmetry from marked covering subgroups.**

Let $p:E\to X$ be a connected covering over a locally path-connected base. Choose $e\in E$ and
a base symmetry $g$. It has a homeomorphic lift if and only if for some $f$ lying over
$\rho(g)(p(e))$, the based images for $\rho(g)\circ p$ at $e$ and $p$ at $f$ agree inside the
same fundamental group. The target mark is allowed to vary; containment alone is not the
criterion for a homeomorphism.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for lifting individual maps, and
Proposition 1.37, p. 67, for marked covering isomorphisms. This applies the marked
covering-isomorphism criterion to the original cover and its composite with the base
homeomorphism. -/
theorem liftable_iff_range (g : G) (e : E) :
    g ∈ liftable p ρ ↔ ∃ f : p ⁻¹' {ρ g (p e)},
      (mapOfEq ⟨ρ g ∘ p, (ρ g).continuous.comp hp.continuous⟩ (x := e) rfl).range =
      (mapOfEq ⟨p, hp.continuous⟩ (x := f.val) (y := ρ g (p e)) f.property).range := by
  have := hp.locallyPathConnectedSpace
  have : PathConnectedSpace E := PathConnectedSpace.of_locallyPathConnectedSpace
  let F := ρ g ∘ p
  let u : F ⁻¹' {ρ g (p e)} := ⟨e, rfl⟩
  rw [mem_liftable]; constructor
  · rintro ⟨h, hh⟩; let f : p ⁻¹' {ρ g (p e)} := ⟨h e, congrFun hh e⟩
    exact ⟨f, ((hp.homeomorph_comp (ρ g)).exists_based_homeomorph_iff_range_eq hp u f).mp
      ⟨h, rfl, hh⟩⟩
  · rintro ⟨f, eq⟩
    obtain ⟨h, _, hh⟩ :=
      ((hp.homeomorph_comp (ρ g)).exists_based_homeomorph_iff_range_eq hp u f).mpr eq
    exact ⟨h, hh⟩

end Recognition

def fullExtension (h : Surjective (base p ρ)) : GroupExtension (deck p) (lifts p ρ) G where
  inl := kernelInclusion p ρ
  rightHom := base p ρ
  inl_injective := inclusion_injective ..
  range_inl_eq_ker_rightHom := kernel_exact ..
  rightHom_surjective := h

abbrev Compatible := {f : G →* (E ≃ₜ E) // ∀ g, p ∘ f g = ρ g ∘ p}

/-- **A group action lifts precisely by splitting the deck extension.**

Let $G$ act by homeomorphisms on the base of $p:E\to X$. Suppose every element has some
homeomorphic lift. Homomorphic sections of the projection from all lifted pairs to $G$ are in
bijection with homomorphisms from $G$ to $\operatorname{Homeo}(E)$ making $p$ equivariant.
Choices of lifts that fail the group law are not sections in this sense. The group is abstract;
no assertion of joint continuity for an additional topology on $G$ is intended.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for lifting individual maps, and
Proposition 1.37, p. 67, for marked covering isomorphisms. The bijection between coherent
lifted actions and splittings is derived here. -/
def actionEquiv (h : Surjective (base p ρ)) : (fullExtension p ρ h).Splitting ≃ Compatible p ρ where
  toFun s := ⟨(upstairs p ρ).comp s.toMonoidHom, fun g ↦ by
    have hg : (s g).val.1 = g := s.rightInverse_rightHom g
    exact (s g).property.trans (congrArg (fun k ↦ (ρ k : X → X) ∘ p) hg)⟩
  invFun f := {
    toFun := fun g ↦ ⟨(g, f.val g), f.property g⟩
    map_one' := Subtype.ext (Prod.ext rfl f.val.map_one)
    map_mul' := fun g k ↦ Subtype.ext (Prod.ext rfl (f.val.map_mul g k))
    rightInverse_rightHom := fun _ ↦ rfl }
  left_inv s := DFunLike.ext _ _ fun g ↦ Subtype.ext (Prod.ext (s.rightInverse_rightHom g).symm rfl)
  right_inv f := Subtype.ext (MonoidHom.ext fun _ ↦ rfl)

theorem actionEquiv_apply (h : Surjective (base p ρ)) (s : (fullExtension p ρ h).Splitting)
    (g : G) :
    ((actionEquiv p ρ h) s).val g = upstairs p ρ (s g) := by rfl

namespace Circle

open Multiplicative

variable (n k : ℕ) [NeZero n] [NeZero k]

abbrev power (n : ℕ) (x : UnitAddCircle) := n • x

private theorem cov : IsCoveringMap (power n) :=
  (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) n).isCoveringMap

def rotate (k : ℕ) [NeZero k] : Multiplicative (ZMod k) →* (UnitAddCircle ≃ₜ UnitAddCircle) where
  toFun g := Homeomorph.addLeft (ZMod.toAddCircle g.toAdd)
  map_one' := by apply Homeomorph.ext; intro x; change ZMod.toAddCircle (0 : ZMod k) + x = x; simp
  map_mul' g h := by
    apply Homeomorph.ext; intro x
    change ZMod.toAddCircle (g.toAdd + h.toAdd) + x = _
    rw [map_add, add_assoc]; rfl

theorem rotate_apply (g : Multiplicative (ZMod k)) (x : UnitAddCircle) :
    rotate k g x = ZMod.toAddCircle g.toAdd + x := by rfl

abbrev reduce (n k : ℕ) : ZMod (n * k) →+* ZMod k := ZMod.castHom (dvd_mul_left k n) _

theorem rotate_injective : Injective (rotate k) := by
  intro a b h
  have eq := congrArg (fun r : UnitAddCircle ≃ₜ UnitAddCircle ↦ r 0) h
  rw [rotate_apply, rotate_apply] at eq
  exact congrArg ofAdd (ZMod.toAddCircle_injective k (add_right_cancel eq))

private lemma scale (a : ZMod (n * k)) :
    n • ZMod.toAddCircle a = ZMod.toAddCircle (reduce n k a) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast (reduce n k), ZMod.toAddCircle_intCast, ZMod.toAddCircle_intCast,
    ← AddCircle.coe_nsmul]
  congr 1; rw [nsmul_eq_mul, Nat.cast_mul]
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  field_simp

private def encode : Multiplicative (ZMod (n * k)) →* lifts (power n) (rotate k) where
  toFun a := ⟨(ofAdd (reduce n k a.toAdd), rotate (n * k) a), by
    funext x
    change n • (ZMod.toAddCircle a.toAdd + x) =
      ZMod.toAddCircle (reduce n k a.toAdd) + n • x
    rw [nsmul_add, scale]⟩
  map_one' := Subtype.ext (Prod.ext (congrArg ofAdd (map_zero (reduce n k))) (map_one _))
  map_mul' a b := Subtype.ext (Prod.ext (congrArg ofAdd (map_add (reduce n k) a.toAdd b.toAdd))
    (map_mul _ _ _))

private lemma encode_inj : Injective (encode n k) := by
  intro a b eq
  exact rotate_injective (n * k) (congrArg (fun u : lifts (power n) (rotate k) ↦ u.val.2) eq)

private lemma encode_surj : Surjective (encode n k) := by
  rintro ⟨⟨g, H⟩, eq⟩; change power n ∘ H = rotate k g ∘ power n at eq
  have key : n • H 0 = ZMod.toAddCircle g.toAdd := by
    simpa only [Function.comp_apply, rotate_apply, power, nsmul_zero, add_zero] using congrFun eq 0
  have torsion : (n * k) • H 0 = 0 := by
    rw [Nat.mul_comm n k, mul_smul, key, ← map_nsmul, nsmul_eq_mul,
      ZMod.natCast_self, zero_mul, map_zero]
  obtain ⟨i, _, hi⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos (n * k))).mp torsion
  let a : Multiplicative (ZMod (n * k)) := ofAdd (i : ZMod (n * k))
  have ha : ZMod.toAddCircle a.toAdd = H 0 := by
    change ZMod.toAddCircle (i : ZMod (n * k)) = _
    rw [ZMod.toAddCircle_natCast]
    simpa only [mul_one] using hi
  have hg : ofAdd (reduce n k a.toAdd) = g := congrArg ofAdd (ZMod.toAddCircle_injective _
    ((scale n k a.toAdd).symm.trans ((congrArg (n • ·) ha).trans key)))
  refine ⟨a, Subtype.ext (Prod.ext hg (Homeomorph.ext ?_))⟩
  have triangle := (encode n k a).property
  change power n ∘ rotate (n * k) a = rotate k (ofAdd (reduce n k a.toAdd)) ∘ power n at triangle
  rw [hg] at triangle
  exact congrFun ((cov n).eq_of_comp_eq (rotate (n * k) a).continuous H.continuous
    (triangle.trans eq.symm) 0 ((rotate_apply ..).trans ((add_zero _).trans ha)))

/-- **All lifts of the cyclic circle rotations through a power covering.**

Let $n,k>0$. On $\mathbb R/\mathbb Z$ take the degree-$n$ map $x\mapsto nx$ and the base
rotations by multiples of $1/k$. The full group of lifted pairs is cyclic of order $nk$: the
label $j$ modulo $nk$ translates upstairs by $j/(nk)$ and projects to the base label $j$ modulo
$k$. All homeomorphic lifts occur, not just some chosen translations. The deck subgroup
consists of labels divisible by $k$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for lifting individual maps, and
Proposition 1.37, p. 67, for marked covering isomorphisms. The cyclic lift group and these
pointwise identifications are derived here. -/
def rotationEquiv : Multiplicative (ZMod (n * k)) ≃* lifts (power n) (rotate k) :=
  MulEquiv.ofBijective (encode n k) ⟨encode_inj n k, encode_surj n k⟩

theorem rotation_base (a : Multiplicative (ZMod (n * k))) :
    base (power n) (rotate k) (rotationEquiv n k a) = ofAdd (reduce n k a.toAdd) := by rfl

theorem rotation_upstairs (a : Multiplicative (ZMod (n * k))) :
    upstairs (power n) (rotate k) (rotationEquiv n k a) = rotate (n * k) a := by rfl

theorem rotation_apply (a : Multiplicative (ZMod (n * k))) (x : UnitAddCircle) :
    upstairs (power n) (rotate k) (rotationEquiv n k a) x = ZMod.toAddCircle a.toAdd + x := by rfl

theorem all_lift : Surjective (base (power n) (rotate k)) := by
  intro g; obtain ⟨a, ha⟩ := ZMod.castHom_surjective (dvd_mul_left k n) g.toAdd
  exact ⟨rotationEquiv n k (ofAdd a), congrArg ofAdd ha⟩

abbrev rotationExtension := fullExtension (power n) (rotate k) (all_lift n k)

abbrev AddSections (n k : ℕ) := {f : ZMod k →+ ZMod (n * k) // RightInverse f (reduce n k)}

def splittingCoords : (rotationExtension n k).Splitting ≃ AddSections n k where
  toFun s := ⟨AddMonoidHom.toMultiplicative.symm
    ((rotationEquiv n k).symm.toMonoidHom.comp s.toMonoidHom),
    fun g ↦ by
      let a := (rotationEquiv n k).symm (s (ofAdd g))
      have e := rotation_base n k a
      rw [show rotationEquiv n k a = s (ofAdd g) from (rotationEquiv n k).apply_symm_apply _] at e
      exact congrArg toAdd (e.symm.trans (s.rightInverse_rightHom (ofAdd g)))⟩
  invFun f := {
    toMonoidHom := (rotationEquiv n k).toMonoidHom.comp (AddMonoidHom.toMultiplicative f.val)
    rightInverse_rightHom := fun g ↦ (rotation_base n k (ofAdd (f.val g.toAdd))).trans
      (congrArg ofAdd (f.property g.toAdd)) }
  left_inv s := DFunLike.ext _ _ fun g ↦ (rotationEquiv n k).apply_symm_apply (s g)
  right_inv f := Subtype.ext (AddMonoidHom.ext fun a ↦ congrArg toAdd
    ((rotationEquiv n k).symm_apply_apply (ofAdd (f.val a))))

omit [NeZero n] [NeZero k] in
private lemma killed (f : ZMod k →+ ZMod (n * k)) (a : ZMod k) : k • f a = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

private lemma necessary (f : AddSections n k) : n.Coprime k := by
  let x := f.val 1
  have hx := killed n k f.val 1
  -- The order condition forces the image of the generator to be a multiple of n.
  have hd : n * k ∣ k * x.val := (ZMod.natCast_eq_zero_iff ..).mp (by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hx)
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left (NeZero.pos k)
    (show k * n ∣ k * x.val by rw [Nat.mul_comm k n]; exact hd)
  have e : (x.val : ZMod k) = 1 := by
    have eq := congrArg (reduce n k) (ZMod.natCast_zmod_val x)
    exact (map_natCast (reduce n k) _).symm.trans (eq.trans (f.property 1))
  rw [ht, Nat.cast_mul] at e
  exact (ZMod.isUnit_iff_coprime n k).mp (IsUnit.of_mul_eq_one (t : ZMod k) e)

omit [NeZero n] [NeZero k] in
private lemma crt_snd (h : n.Coprime k) (x : ZMod (n * k)) :
    (ZMod.chineseRemainder h x).2 = reduce n k x := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, map_intCast]; rfl

def crtSection (h : n.Coprime k) : AddSections n k := by
  let e := ZMod.chineseRemainder h
  let f : ZMod k →+ ZMod (n * k) := {
    toFun := fun a ↦ e.symm (0, a)
    map_zero' := e.symm.map_zero
    map_add' := fun a b ↦ by rw [← e.symm.map_add]; simp }
  exact ⟨f, fun a ↦ (crt_snd n k h _).symm.trans (congrArg Prod.snd (e.apply_symm_apply (0, a)))⟩

theorem splitting_iff : Nonempty (rotationExtension n k).Splitting ↔ n.Coprime k :=
  ⟨fun ⟨s⟩ ↦ necessary n k (splittingCoords n k s),
    fun h ↦ ⟨(splittingCoords n k).symm (crtSection n k h)⟩⟩

/-- **Coprimality decides when a cyclic group of circle rotations lifts.**

For $n,k>0$, every rotation by a multiple of $1/k$ has exactly $n$ homeomorphic lifts through
the degree-$n$ circle cover. The rotations lift together to an action of the cyclic group of
order $k$ if and only if $\gcd(n,k)=1$. A lift of the generating rotation must respect its
order-$k$ relation; surjectivity onto individual base rotations is not enough.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for lifting individual maps, and
Proposition 1.37, p. 67, for marked covering isomorphisms. The exact arithmetic obstruction for
the given circle action is derived here. -/
theorem action_iff : Nonempty (Compatible (power n) (rotate k)) ↔ n.Coprime k :=
  (actionEquiv (power n) (rotate k) (all_lift n k)).nonempty_congr.symm.trans (splitting_iff n k)

omit [NeZero n] [NeZero k] in
theorem unique_section (h : n.Coprime k) (f : AddSections n k) : f = crtSection n k h := by
  let e := ZMod.chineseRemainder h
  apply Subtype.ext; apply AddMonoidHom.ext; intro a
  change f.val a = e.symm (0, a); apply e.injective; rw [e.apply_symm_apply]
  refine Prod.ext ?_ ((crt_snd n k h _).trans (f.property a))
  -- In CRT coordinates the first component is killed by k, a unit modulo n.
  have hz : k • (e (f.val a)).1 = 0 := by
    have eq := congrArg (fun z : ZMod (n * k) ↦ (e z).1) (killed n k f.val a)
    rw [map_nsmul, map_zero] at eq; exact eq
  rw [nsmul_eq_mul] at hz
  exact ((ZMod.isUnit_iff_coprime k n).mpr h.symm).mul_right_inj.mp (hz.trans (mul_zero _).symm)

theorem lift_count (g : Multiplicative (ZMod k)) :
    Nat.card ((base (power n) (rotate k)) ⁻¹' {g}) = n := by
  let f := base (power n) (rotate k)
  have h := Subgroup.card_ker_mul_card_of_surjective (all_lift n k)
  have total := (Nat.card_congr (rotationEquiv n k).symm.toEquiv).trans (Nat.card_zmod (n * k))
  change Nat.card f.ker * Nat.card (ZMod k) = Nat.card (lifts (power n) (rotate k)) at h
  rw [Nat.card_zmod, total] at h
  exact (Nat.card_congr (MonoidHom.fiberEquivKerOfSurjective (all_lift n k) g)).trans
    (Nat.eq_of_mul_eq_mul_right (NeZero.pos k) h)

def coherent (h : n.Coprime k) : Compatible (power n) (rotate k) :=
  actionEquiv (power n) (rotate k) (all_lift n k)
    ((splittingCoords n k).symm (crtSection n k h))

theorem coherent_apply (h : n.Coprime k) (a : ZMod k) (x : UnitAddCircle) :
    (coherent n k h).val (ofAdd a) x =
      ZMod.toAddCircle ((ZMod.chineseRemainder h).symm (0, a)) + x := by rfl

/-- **The unique coherent lift of coprime circle rotations.**

Through the degree-$n$ circle cover, assume the order $k$ of the cyclic base rotation group is
coprime to $n$. Its lifted action is unique. A base label $a$ modulo $k$ translates upstairs by
$j/(nk)$, where $j$ is the unique residue modulo $nk$ with $j=0$ modulo $n$ and $j=a$ modulo
$k$. Other lifts of a single rotation need not extend to the whole group.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author’s online edition, §1.3, Proposition 1.33, pp. 61–62, for lifting individual maps, and
Proposition 1.37, p. 67, for marked covering isomorphisms. The explicit lifted action uses the
Chinese remainder isomorphism; uniqueness follows by killing the first coordinate in that
product. -/
theorem eq_coherent (h : n.Coprime k) (f : Compatible (power n) (rotate k)) :
    f = coherent n k h := by
  let e := actionEquiv (power n) (rotate k) (all_lift n k)
  let c := splittingCoords n k
  have eq := unique_section n k h (c (e.symm f))
  exact (e.apply_symm_apply f).symm.trans (congrArg e (c.eq_symm_apply.mpr eq))

theorem lift_order (a : ℕ) : orderOf (rotationEquiv n k (ofAdd (a : ZMod (n * k)))) =
    (n * k) / (n * k).gcd a := by
  rw [MulEquiv.orderOf_eq, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_coe a (NeZero.ne _)]

theorem kernel_label (a : ℕ) :
    rotationEquiv n k (ofAdd (a : ZMod (n * k))) ∈ (base (power n) (rotate k)).ker ↔ k ∣ a := by
  change base (power n) (rotate k) _ = 1 ↔ _
  rw [rotation_base]; change reduce n k (a : ZMod (n * k)) = 0 ↔ _
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

end Circle

end CoverActionLift
