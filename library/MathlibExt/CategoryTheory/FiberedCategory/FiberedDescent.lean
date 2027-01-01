/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Descent data and morphism presheaves of a fibered category

For a fibered functor `p : 𝒳 ⥤ 𝒞`, this module sets up the objects that state descent for `p`
over a category with fibre products. An object `x` of the fiber over `U` is pulled back along
`f : V ⟶ U` to a chosen domain `f^* x` of a cartesian arrow over `f` with target `x` (`pb`),
and a morphism of the fiber is pulled back to the unique morphism of the fiber over `V` that
commutes with these arrows (`pbHom`). Two pullbacks `g^* f^* x` and `g'^* f'^* x` along equal
composites `g ≫ f = g' ≫ f'` are compared by the unique morphism of the fiber that commutes with
the arrows down to `x` (`cmp`).

On top of these, the module defines the presheaf `(f : V ⟶ U) ↦ Mor(f^* x, f^* y)` on the slice
category over `U` (`isomPresheaf`), the descent data relative to a family of arrows
`fᵢ : Uᵢ ⟶ U` (`DescentDatum`, with the cocycle condition on triple fibre products), their
morphisms, the descent datum of an object of the fiber over `U` and the functor it defines
(`toDescentDatum`), and effective descent data (`DescentDatum.IsEffective`).
-/

@[expose] public section

namespace MathlibExt.CategoryTheory.FiberedDescent

open _root_.CategoryTheory _root_.CategoryTheory.Functor _root_.CategoryTheory.Limits

universe w v₁ u₁ v₂ u₂

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒳 : Type u₂} [Category.{v₂} 𝒳] (p : 𝒳 ⥤ 𝒞)

/-- A morphism of the fiber over $V$ lies over the identity of $V$. Specialization of Mathlib's
instance on `Functor.Fiber.fiberInclusion.map`. -/
instance fiberHom_isHomLift {V : 𝒞} {a b : p.Fiber V} (m : a ⟶ b) :
    p.IsHomLift (𝟙 V) m.1 :=
  inferInstanceAs (p.IsHomLift (𝟙 V) (Fiber.fiberInclusion.map m))

-- Composition and identities in a fiber are those of `𝒳`: `Fiber.fiberInclusion.map_comp` and
-- `Fiber.fiberInclusion.map_id`.
@[simp]
private lemma fiber_comp_val {V : 𝒞} {a b c : p.Fiber V} (m : a ⟶ b) (m' : b ⟶ c) :
    (m ≫ m').1 = m.1 ≫ m'.1 :=
  Fiber.fiberInclusion.map_comp m m'

@[simp]
private lemma fiber_id_val {V : 𝒞} (a : p.Fiber V) : (𝟙 a : a ⟶ a).1 = 𝟙 a.1 :=
  Fiber.fiberInclusion.map_id a

variable [p.IsFibered]

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $f \colon V \to U$ of $\mathcal{C}$ and an object $x$ of the fiber
over $U$, the pullback $f^* x$ is the domain of the cartesian arrow over $f$ with target $x$ that
$p$ chooses, as an object of the fiber over $V$. -/
noncomputable def pb {U V : 𝒞} (f : V ⟶ U) (x : p.Fiber U) : p.Fiber V :=
  Fiber.mk (IsPreFibered.pullbackObj_proj x.2 f)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $f \colon V \to U$ of $\mathcal{C}$ and an object $x$ of the fiber
over $U$, this is the cartesian arrow $f^* x \to x$ over $f$ with target $x$ that $p$ chooses. -/
noncomputable def pbMap {U V : 𝒞} (f : V ⟶ U) (x : p.Fiber U) : (pb p f x).1 ⟶ x.1 :=
  IsPreFibered.pullbackMap x.2 f

/-- The chosen arrow $f^* x \to x$ is strongly cartesian. Specialization of
`Functor.IsFibered.isStronglyCartesian_of_isCartesian` to the cartesian arrow
`Functor.IsPreFibered.pullbackMap`. -/
instance pbMap_isStronglyCartesian {U V : 𝒞} (f : V ⟶ U) (x : p.Fiber U) :
    p.IsStronglyCartesian f (pbMap p f x) :=
  IsFibered.isStronglyCartesian_of_isCartesian p f (IsPreFibered.pullbackMap x.2 f)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $f \colon V \to U$ of $\mathcal{C}$ and an object $x$ of the fiber
over $U$, write $f^* x \to x$ for the cartesian arrow over $f$ with target $x$ that $p$ chooses. For
a morphism $g \colon W \to V$, a morphism $h \colon W \to U$ with $h = f \circ g$ and an arrow
$\psi \colon a \to x$ of $\mathcal{X}$ lying over $h$, this is the arrow $a \to f^* x$ given by the
universal property of the strongly cartesian arrow $f^* x \to x$: the unique arrow lying over $g$
whose composite with $f^* x \to x$ is $\psi$. -/
noncomputable def lift {U V W : 𝒞} (f : V ⟶ U) (x : p.Fiber U) (g : W ⟶ V) {h : W ⟶ U}
    (hh : h = g ≫ f) {a : 𝒳} (ψ : a ⟶ x.1) [p.IsHomLift h ψ] : a ⟶ (pb p f x).1 :=
  IsStronglyCartesian.map p f (pbMap p f x) hh ψ

/-- The arrow $a \to f^* x$ given by the universal property lies over $g$. Specialization of
`Functor.IsStronglyCartesian.map_isHomLift`. -/
instance lift_isHomLift {U V W : 𝒞} (f : V ⟶ U) (x : p.Fiber U) (g : W ⟶ V) {h : W ⟶ U}
    (hh : h = g ≫ f) {a : 𝒳} (ψ : a ⟶ x.1) [p.IsHomLift h ψ] :
    p.IsHomLift g (lift p f x g hh ψ) :=
  IsStronglyCartesian.map_isHomLift p f (pbMap p f x) hh ψ

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $f \colon V \to U$ of $\mathcal{C}$ and an object $x$ of the fiber
over $U$, write $f^* x \to x$ for the cartesian arrow over $f$ with target $x$ that $p$ chooses. For
a morphism $g \colon W \to V$, a morphism $h \colon W \to U$ with $h = f \circ g$ and an arrow
$\psi \colon a \to x$ of $\mathcal{X}$ lying over $h$, the arrow $a \to f^* x$ lying over $g$ given
by the universal property of the strongly cartesian arrow $f^* x \to x$, followed by $f^* x \to x$,
is $\psi$. Specialization of `Functor.IsStronglyCartesian.fac`. -/
@[reassoc (attr := simp)]
lemma lift_fac {U V W : 𝒞} (f : V ⟶ U) (x : p.Fiber U) (g : W ⟶ V) {h : W ⟶ U}
    (hh : h = g ≫ f) {a : 𝒳} (ψ : a ⟶ x.1) [p.IsHomLift h ψ] :
    lift p f x g hh ψ ≫ pbMap p f x = ψ :=
  IsStronglyCartesian.fac p f (pbMap p f x) hh ψ

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $f \colon V \to U$ of $\mathcal{C}$ and an object $x$ of the fiber
over $U$, write $f^* x \to x$ for the cartesian arrow over $f$ with target $x$ that $p$ chooses. For
an endomorphism $k$ of $V$ equal to the identity (so that $f = f \circ k$), the arrow
$f^* x \to f^* x$ lying over $k$ that the universal property of the strongly cartesian arrow
$f^* x \to x$ gives for the arrow $f^* x \to x$ itself is the identity of $f^* x$. Specialization of
`Functor.IsStronglyCartesian.map_self`. -/
lemma lift_pbMap_of_eq_id {U V : 𝒞} (f : V ⟶ U) (x : p.Fiber U) {k : V ⟶ V} (hk : k = 𝟙 V)
    (hh : f = k ≫ f) : lift p f x k hh (pbMap p f x) = 𝟙 _ := by
  subst hk
  exact IsStronglyCartesian.map_self p f (pbMap p f x)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $u$ of $\mathcal{C}$ with target $U$ and an object $x$ of the fiber
over $U$, write $u^* x \to x$ for the cartesian arrow over $u$ with target $x$ that $p$ chooses. Let
$f \colon V \to U$, $h \colon W \to U$ and $e \colon Z \to U$ be morphisms, and
$k_1 \colon W \to V$, $k_2 \colon Z \to W$ and $k_3 \colon Z \to V$ morphisms with
$h = f \circ k_1$, $e = h \circ k_2$, $e = f \circ k_3$ and $k_3 = k_1 \circ k_2$. Then the arrow
$e^* x \to h^* x$ over $k_2$ that the universal property of $h^* x \to x$ gives for $e^* x \to x$,
followed by the arrow $h^* x \to f^* x$ over $k_1$ that the universal property of $f^* x \to x$
gives for $h^* x \to x$, is the arrow $e^* x \to f^* x$ over $k_3$ that the universal property of
$f^* x \to x$ gives for $e^* x \to x$. Specialization of
`Functor.IsStronglyCartesian.map_comp_map`. -/
lemma lift_comp_lift {U V W Z : 𝒞} {f : V ⟶ U} {h : W ⟶ U} {e : Z ⟶ U} (x : p.Fiber U)
    (k₁ : W ⟶ V) (k₂ : Z ⟶ W) (k₃ : Z ⟶ V) (hk₃ : k₃ = k₂ ≫ k₁) (hh : h = k₁ ≫ f)
    (he : e = k₂ ≫ h) (he' : e = k₃ ≫ f) :
    lift p h x k₂ he (pbMap p e x) ≫ lift p f x k₁ hh (pbMap p h x) =
      lift p f x k₃ he' (pbMap p e x) := by
  subst hk₃
  exact IsStronglyCartesian.map_comp_map p f (pbMap p f x) hh he (pbMap p h x) (pbMap p e x)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $f \colon V \to U$ of $\mathcal{C}$ and an object $x$ of the fiber
over $U$, write $f^* x \to x$ for the cartesian arrow over $f$ with target $x$ that $p$ chooses. Two
morphisms $m, m' \colon a \to f^* x$ of the fiber over $V$ are equal when $m$ and $m'$ followed by
$f^* x \to x$ are equal. Specialization of `Functor.IsStronglyCartesian.ext`. -/
lemma pb_ext {U V : 𝒞} {f : V ⟶ U} {x : p.Fiber U} {a : p.Fiber V}
    {m m' : a ⟶ pb p f x} (h : m.1 ≫ pbMap p f x = m'.1 ≫ pbMap p f x) : m = m' :=
  Subtype.ext (IsStronglyCartesian.ext p f (pbMap p f x) (𝟙 V) h)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $u$ of $\mathcal{C}$ with target $U$ and an object $x$ of the fiber
over $U$, write $u^* x \to x$ for the cartesian arrow over $u$ with target $x$ that $p$ chooses. For
morphisms $f \colon V \to U$ and $g \colon W \to V$, two morphisms $m, m' \colon a \to g^* f^* x$ of
the fiber over $W$ are equal when $m$ and $m'$ followed by the chosen arrows
$g^* f^* x \to f^* x \to x$ are equal. Specialization of `Functor.IsStronglyCartesian.ext` to the
composite arrow, strongly cartesian by `Functor.IsStronglyCartesian.comp`. -/
lemma pb_ext₂ {U V W : 𝒞} {f : V ⟶ U} {g : W ⟶ V} {x : p.Fiber U} {a : p.Fiber W}
    {m m' : a ⟶ pb p g (pb p f x)}
    (h : m.1 ≫ pbMap p g (pb p f x) ≫ pbMap p f x =
      m'.1 ≫ pbMap p g (pb p f x) ≫ pbMap p f x) : m = m' :=
  Subtype.ext (IsStronglyCartesian.ext p (g ≫ f) (pbMap p g (pb p f x) ≫ pbMap p f x) (𝟙 W) h)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $u$ of $\mathcal{C}$ with target $U$ and an object $x$ of the fiber
over $U$, write $u^* x \to x$ for the cartesian arrow over $u$ with target $x$ that $p$ chooses. For
morphisms $f \colon V \to U$, $g \colon W \to V$ and $k \colon T \to W$, two morphisms
$m, m' \colon a \to k^* g^* f^* x$ of the fiber over $T$ are equal when $m$ and $m'$ followed by the
chosen arrows $k^* g^* f^* x \to g^* f^* x \to f^* x \to x$ are equal. Specialization of
`Functor.IsStronglyCartesian.ext` to the threefold composite arrow, strongly cartesian by
`Functor.IsStronglyCartesian.comp`. -/
lemma pb_ext₃ {U V W T : 𝒞} {f : V ⟶ U} {g : W ⟶ V} {k : T ⟶ W} {x : p.Fiber U}
    {a : p.Fiber T} {m m' : a ⟶ pb p k (pb p g (pb p f x))}
    (h : m.1 ≫ pbMap p k (pb p g (pb p f x)) ≫ pbMap p g (pb p f x) ≫ pbMap p f x =
      m'.1 ≫ pbMap p k (pb p g (pb p f x)) ≫ pbMap p g (pb p f x) ≫ pbMap p f x) :
    m = m' :=
  Subtype.ext (IsStronglyCartesian.ext p (k ≫ g ≫ f)
    (pbMap p k (pb p g (pb p f x)) ≫ pbMap p g (pb p f x) ≫ pbMap p f x) (𝟙 T) h)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $g \colon W \to V$ of $\mathcal{C}$ and an object $y$ of the fiber
over $V$, write $g^* y \to y$ for the cartesian arrow over $g$ with target $y$ that $p$ chooses. The
pullback $g^* \alpha \colon g^* x \to g^* y$ of a morphism $\alpha \colon x \to y$ of the fiber over
$V$ is the morphism of the fiber over $W$ whose composite with $g^* y \to y$ is the composite of
$g^* x \to x$ with $\alpha$. -/
noncomputable def pbHom {V W : 𝒞} (g : W ⟶ V) {x y : p.Fiber V} (α : x ⟶ y) :
    pb p g x ⟶ pb p g y :=
  ⟨lift p g y (𝟙 W) (h := g) (Category.id_comp g).symm (pbMap p g x ≫ α.1), inferInstance⟩

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $g \colon W \to V$ of $\mathcal{C}$ and an object $y$ of the fiber
over $V$, write $g^* y \to y$ for the cartesian arrow over $g$ with target $y$ that $p$ chooses. For
a morphism $\alpha \colon x \to y$ of the fiber over $V$, its pullback
$g^* \alpha \colon g^* x \to g^* y$, the morphism of the fiber over $W$ given by the universal
property of $g^* y \to y$ for $g^* x \to x$ followed by $\alpha$, followed by $g^* y \to y$, is
$g^* x \to x$ followed by $\alpha$. Specialization of `lift_fac`. -/
@[reassoc (attr := simp)]
lemma pbHom_fac {V W : 𝒞} (g : W ⟶ V) {x y : p.Fiber V} (α : x ⟶ y) :
    (pbHom p g α).1 ≫ pbMap p g y = pbMap p g x ≫ α.1 :=
  lift_fac p g y (𝟙 W) (h := g) (Category.id_comp g).symm (pbMap p g x ≫ α.1)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $g \colon W \to V$ of $\mathcal{C}$ and an object $y$ of the fiber
over $V$, write $g^* y \to y$ for the cartesian arrow over $g$ with target $y$ that $p$ chooses. The
pullback of a morphism $\alpha \colon y \to z$ of the fiber over $V$ is the morphism
$g^* \alpha \colon g^* y \to g^* z$ of the fiber over $W$ whose composite with $g^* z \to z$ is
$g^* y \to y$ followed by $\alpha$. Then the pullback of the identity of $y$ is the identity of
$g^* y$.

Source: derived here. -/
@[simp]
lemma pbHom_id {V W : 𝒞} (g : W ⟶ V) (x : p.Fiber V) : pbHom p g (𝟙 x) = 𝟙 _ :=
  pb_ext p (by simp)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $g \colon W \to V$ of $\mathcal{C}$ and an object $y$ of the fiber
over $V$, write $g^* y \to y$ for the cartesian arrow over $g$ with target $y$ that $p$ chooses. The
pullback of a morphism $\gamma \colon y \to z$ of the fiber over $V$ is the morphism
$g^* \gamma \colon g^* y \to g^* z$ of the fiber over $W$ whose composite with $g^* z \to z$ is
$g^* y \to y$ followed by $\gamma$. Then for morphisms $\alpha \colon x \to y$ and
$\beta \colon y \to z$ of the fiber over $V$,
$g^*(\beta \circ \alpha) = g^* \beta \circ g^* \alpha$.

Source: derived here. -/
@[simp]
lemma pbHom_comp {V W : 𝒞} (g : W ⟶ V) {x y z : p.Fiber V} (α : x ⟶ y) (β : y ⟶ z) :
    pbHom p g (α ≫ β) = pbHom p g α ≫ pbHom p g β :=
  pb_ext p (by simp)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $u$ of $\mathcal{C}$ with target $U$ and an object $x$ of the fiber
over $U$, write $u^* x \to x$ for the cartesian arrow over $u$ with target $x$ that $p$ chooses. For
morphisms $g \colon W \to V$, $f \colon V \to U$, $g' \colon W \to V'$ and $f' \colon V' \to U$ with
$f \circ g = f' \circ g'$, the comparison morphism $g^* f^* x \to g'^* f'^* x$ is the morphism of
the fiber over $W$ whose composite with the chosen arrows $g'^* f'^* x \to f'^* x \to x$ is the
composite of the chosen arrows $g^* f^* x \to f^* x \to x$. -/
noncomputable def cmp {U V V' W : 𝒞} (g : W ⟶ V) (f : V ⟶ U) (g' : W ⟶ V') (f' : V' ⟶ U)
    (w : g ≫ f = g' ≫ f') (x : p.Fiber U) : pb p g (pb p f x) ⟶ pb p g' (pb p f' x) :=
  ⟨lift p g' (pb p f' x) (𝟙 W) (h := g') (Category.id_comp g').symm
      (lift p f' x g' (h := g ≫ f) w (pbMap p g (pb p f x) ≫ pbMap p f x)), inferInstance⟩

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $u$ of $\mathcal{C}$ with target $U$ and an object $x$ of the fiber
over $U$, write $u^* x \to x$ for the cartesian arrow over $u$ with target $x$ that $p$ chooses. For
morphisms $g \colon W \to V$, $f \colon V \to U$, $g' \colon W \to V'$ and $f' \colon V' \to U$ with
$f \circ g = f' \circ g'$, the comparison morphism $g^* f^* x \to g'^* f'^* x$ of the fiber over
$W$, given by the universal property of the chosen arrows for the composite
$g^* f^* x \to f^* x \to x$, followed by the chosen arrows $g'^* f'^* x \to f'^* x \to x$, is the
composite of the chosen arrows $g^* f^* x \to f^* x \to x$. Specialization of `lift_fac`. -/
@[reassoc (attr := simp)]
lemma cmp_fac {U V V' W : 𝒞} (g : W ⟶ V) (f : V ⟶ U) (g' : W ⟶ V') (f' : V' ⟶ U)
    (w : g ≫ f = g' ≫ f') (x : p.Fiber U) :
    (cmp p g f g' f' w x).1 ≫ pbMap p g' (pb p f' x) ≫ pbMap p f' x =
      pbMap p g (pb p f x) ≫ pbMap p f x := by
  simp only [cmp, lift_fac_assoc, lift_fac]

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $u$ of $\mathcal{C}$ with target $U$ and an object $x$ of the fiber
over $U$, write $u^* x \to x$ for the cartesian arrow over $u$ with target $x$ that $p$ chooses. For
morphisms $g \colon W \to V$, $f \colon V \to U$, $g' \colon W \to V'$, $f' \colon V' \to U$ and
$g'' \colon W \to V''$, $f'' \colon V'' \to U$ with $f \circ g = f' \circ g'$ and
$f' \circ g' = f'' \circ g''$, the comparison morphism $g^* f^* x \to g'^* f'^* x$ is the morphism
of the fiber over $W$ whose composite with the chosen arrows $g'^* f'^* x \to f'^* x \to x$ is the
composite of the chosen arrows $g^* f^* x \to f^* x \to x$, and likewise for the other pairs. Then
the comparison $g^* f^* x \to g'^* f'^* x$ followed by the comparison
$g'^* f'^* x \to g''^* f''^* x$ is the comparison $g^* f^* x \to g''^* f''^* x$.

Source: derived here. -/
lemma cmp_comp_cmp {U V V' V'' W : 𝒞} (g : W ⟶ V) (f : V ⟶ U) (g' : W ⟶ V') (f' : V' ⟶ U)
    (g'' : W ⟶ V'') (f'' : V'' ⟶ U) (w : g ≫ f = g' ≫ f') (w' : g' ≫ f' = g'' ≫ f'')
    (x : p.Fiber U) :
    cmp p g f g' f' w x ≫ cmp p g' f' g'' f'' w' x = cmp p g f g'' f'' (w.trans w') x :=
  pb_ext₂ p (by simp)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $u$ of $\mathcal{C}$ with target $U$ and an object $x$ of the fiber
over $U$, write $u^* x \to x$ for the cartesian arrow over $u$ with target $x$ that $p$ chooses. For
morphisms $g \colon W \to V$ and $f \colon V \to U$, the comparison morphism
$g^* f^* x \to g^* f^* x$ of $g^* f^* x$ with itself, the morphism of the fiber over $W$ whose
composite with the chosen arrows $g^* f^* x \to f^* x \to x$ is that composite, is the identity.

Source: derived here. -/
@[simp]
lemma cmp_self {U V W : 𝒞} (g : W ⟶ V) (f : V ⟶ U) (x : p.Fiber U) :
    cmp p g f g f rfl x = 𝟙 _ :=
  pb_ext₂ p (by simp)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $u$ of $\mathcal{C}$ with target $U$ and an object $x$ of the fiber
over $U$, write $u^* x \to x$ for the cartesian arrow over $u$ with target $x$ that $p$ chooses. For
morphisms $f \colon V \to U$, $h \colon W \to U$ and $k \colon W \to V$ with $f \circ k = h$,
objects $x$ and $y$ of the fiber over $U$, and a morphism $\alpha \colon f^* x \to f^* y$ of the
fiber over $V$, the restriction of $\alpha$ along $k$ is the morphism $h^* x \to h^* y$ of the fiber
over $W$ whose composite with $h^* y \to y$ is the arrow $h^* x \to f^* x$ over $k$ that the
universal property of $f^* x \to x$ gives for $h^* x \to x$, followed by $\alpha$ and by
$f^* y \to y$. -/
noncomputable def restrict {U V W : 𝒞} {f : V ⟶ U} {h : W ⟶ U} (k : W ⟶ V) (hk : k ≫ f = h)
    {x y : p.Fiber U} (α : pb p f x ⟶ pb p f y) : pb p h x ⟶ pb p h y :=
  haveI : p.IsHomLift h (lift p f x k (h := h) hk.symm (pbMap p h x) ≫ α.1 ≫ pbMap p f y) := by
    subst hk
    infer_instance
  ⟨lift p h y (𝟙 W) (h := h) (Category.id_comp h).symm
      (lift p f x k (h := h) hk.symm (pbMap p h x) ≫ α.1 ≫ pbMap p f y), inferInstance⟩

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $u$ of $\mathcal{C}$ with target $U$ and an object $x$ of the fiber
over $U$, write $u^* x \to x$ for the cartesian arrow over $u$ with target $x$ that $p$ chooses. For
morphisms $f \colon V \to U$, $h \colon W \to U$ and $k \colon W \to V$ with $f \circ k = h$,
objects $x$ and $y$ of the fiber over $U$, and a morphism $\alpha \colon f^* x \to f^* y$ of the
fiber over $V$, the restriction of $\alpha$ along $k$ (the morphism $h^* x \to h^* y$ of the fiber
over $W$ given by the universal property of $h^* y \to y$), followed by $h^* y \to y$, is the arrow
$h^* x \to f^* x$ over $k$ that the universal property of $f^* x \to x$ gives for $h^* x \to x$,
followed by $\alpha$ and by $f^* y \to y$. Specialization of `lift_fac`. -/
lemma restrict_fac {U V W : 𝒞} {f : V ⟶ U} {h : W ⟶ U} (k : W ⟶ V) (hk : k ≫ f = h)
    {x y : p.Fiber U} (α : pb p f x ⟶ pb p f y) :
    (restrict p k hk α).1 ≫ pbMap p h y =
      lift p f x k (h := h) hk.symm (pbMap p h x) ≫ α.1 ≫ pbMap p f y := by
  simp only [restrict, lift_fac]

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category; the fiber of $p$ over an
object $U$ of $\mathcal{C}$ has the objects of $\mathcal{X}$ over $U$ and the morphisms over the
identity of $U$. For a morphism $u$ of $\mathcal{C}$ with target $U$ and an object $x$ of the fiber
over $U$, write $u^* x \to x$ for the cartesian arrow over $u$ with target $x$ that $p$ chooses. For
objects $x$ and $y$ of the fiber over $U$, the morphism presheaf on the slice category over $U$
sends an object $f \colon V \to U$ to the set of morphisms $f^* x \to f^* y$ of the fiber over $V$,
and an arrow $k$ from $h \colon W \to U$ to $f$ (so that $f \circ k = h$) to restriction along $k$:
it sends $\alpha \colon f^* x \to f^* y$ to the morphism $h^* x \to h^* y$ of the fiber over $W$
whose composite with $h^* y \to y$ is the arrow $h^* x \to f^* x$ over $k$ that the universal
property of $f^* x \to x$ gives for $h^* x \to x$, followed by $\alpha$ and by $f^* y \to y$. When
the fibers are groupoids, these morphisms are isomorphisms and this is the presheaf
$\underline{\mathrm{Isom}}_U(x, y)$. -/
noncomputable def isomPresheaf {U : 𝒞} (x y : p.Fiber U) : (Over U)ᵒᵖ ⥤ Type v₂ where
  obj Y := pb p Y.unop.hom x ⟶ pb p Y.unop.hom y
  map {Y Y'} k := ↾fun α => restrict p (x := x) (y := y) k.unop.left (Over.w k.unop) α
  map_id Y := by
    apply TypeCat.homEquiv.injective
    funext α
    simp only [TypeCat.homEquiv_apply, TypeCat.ofHom_apply, types_id_apply]
    apply pb_ext
    rw [restrict_fac, lift_pbMap_of_eq_id p _ x (by simp)]
    simp
  map_comp {Y Y' Y''} k l := by
    apply TypeCat.homEquiv.injective
    funext α
    simp only [TypeCat.homEquiv_apply, TypeCat.ofHom_apply, types_comp_apply]
    apply pb_ext
    simp only [restrict_fac]
    rw [← lift_comp_lift p x k.unop.left l.unop.left (k ≫ l).unop.left
      (by simp) (Over.w k.unop).symm (Over.w l.unop).symm (Over.w (k ≫ l).unop).symm]
    simp only [Category.assoc]

variable [HasPullbacks 𝒞] {U : 𝒞} {ι : Type w} {X : ι → 𝒞} (f : ∀ i, X i ⟶ U)

/-- Let $\mathcal{C}$ be a category with pullbacks, and let $f_i \colon U_i \to U$, for $i$ in an
index set $I$, be morphisms with a common target. For indices $i$ and $j$, this packages the
pullback $U_i \times_U U_j$ of $f_i$ and $f_j$ that $\mathcal{C}$ chooses, with its projections
$U_i \times_U U_j \to U_i$ and $U_i \times_U U_j \to U_j$, as a chosen pullback in the sense of
Mathlib's `CategoryTheory.Limits.ChosenPullback`. This packaging is introduced here. -/
noncomputable abbrev chosenPair (i j : ι) : ChosenPullback (f i) (f j) where
  pullback := pullback (f i) (f j)
  p₁ := pullback.fst _ _
  p₂ := pullback.snd _ _
  condition := pullback.condition
  isLimit := pullbackIsPullback _ _

/-- Let $\mathcal{C}$ be a category with pullbacks, and let $f_i \colon U_i \to U$, for $i$ in an
index set $I$, be morphisms with a common target. For indices $i$, $j$ and $k$, this packages the
triple fibre product $U_i \times_U U_j \times_U U_k$, formed as the pullback
$(U_i \times_U U_j) \times_{U_j} (U_j \times_U U_k)$ of the projections $U_i \times_U U_j \to U_j$
and $U_j \times_U U_k \to U_j$ that $\mathcal{C}$ chooses, as a chosen triple pullback in the sense
of Mathlib's `CategoryTheory.Limits.ChosenPullback₃`, over the chosen pullbacks $U_i \times_U U_j$,
$U_j \times_U U_k$ and $U_i \times_U U_k$. Its projections $\mathrm{pr}_{01}$ and $\mathrm{pr}_{12}$
to $U_i \times_U U_j$ and $U_j \times_U U_k$ are the two projections of that pullback, and its
projection $\mathrm{pr}_{02}$ to $U_i \times_U U_k$ is the morphism whose components are
$\mathrm{pr}_{01}$ followed by the projection to $U_i$ and $\mathrm{pr}_{12}$ followed by the
projection to $U_k$. This packaging is introduced here. -/
noncomputable abbrev chosenTriple (i j k : ι) :
    ChosenPullback₃ (chosenPair f i j) (chosenPair f j k) (chosenPair f i k) where
  chosenPullback :=
    { pullback := pullback (pullback.snd (f i) (f j)) (pullback.fst (f j) (f k))
      p₁ := pullback.fst _ _
      p₂ := pullback.snd _ _
      condition := pullback.condition
      isLimit := pullbackIsPullback _ _ }
  l :=
    { f := pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
        (pullback.snd _ _ ≫ pullback.snd _ _) (by
          simp only [Category.assoc]
          rw [pullback.condition, ← Category.assoc, pullback.condition, Category.assoc,
            pullback.condition])
      f_p₁ := pullback.lift_fst _ _ _
      f_p₂ := pullback.lift_snd _ _ _
      f_p := by simp }

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category over a category $\mathcal{C}$
with pullbacks; the fiber of $p$ over an object $V$ has the objects of $\mathcal{X}$ over $V$ and
the morphisms over the identity of $V$. For a morphism $g \colon V' \to V$ and an object $y$ of the
fiber over $V$, write $g^* y \to y$ for the cartesian arrow over $g$ with target $y$ that $p$
chooses, and for a morphism $\beta \colon y \to z$ of the fiber over $V$ write
$g^* \beta \colon g^* y \to g^* z$ for the morphism of the fiber over $V'$ whose composite with
$g^* z \to z$ is $g^* y \to y$ followed by $\beta$. Let $f_i \colon U_i \to U$, for $i$ in an index
set, be morphisms with a common target, let $\mathrm{pr}_0$ and $\mathrm{pr}_1$ be the projections
of $U_i \times_U U_j$ to $U_i$ and $U_j$, and let $\mathrm{pr}_{01}$, $\mathrm{pr}_{12}$ and
$\mathrm{pr}_{02}$ be the projections of $U_i \times_U U_j \times_U U_k$ to $U_i \times_U U_j$,
$U_j \times_U U_k$ and $U_i \times_U U_k$. A descent datum relative to the family $(f_i)$ consists
of objects $x_i$ of the fibers over the $U_i$ and isomorphisms
$\varphi_{ij} \colon \mathrm{pr}_0^* x_i \to \mathrm{pr}_1^* x_j$ of the fibers over
$U_i \times_U U_j$, satisfying the cocycle condition $\mathrm{pr}_{02}^* \varphi_{ik} =
\mathrm{pr}_{12}^* \varphi_{jk} \circ \mathrm{pr}_{01}^* \varphi_{ij}$ over
$U_i \times_U U_j \times_U U_k$, in which pullbacks along equal composites are identified by the
comparison morphisms: for $f \circ g = f' \circ g'$, the morphism $g^* f^* y \to g'^* f'^* y$ whose
composite with the chosen arrows $g'^* f'^* y \to f'^* y \to y$ is the composite of the chosen
arrows $g^* f^* y \to f^* y \to y$. -/
structure DescentDatum where
  /-- The object $x_i$ of the fiber over $U_i$. -/
  obj : ∀ i, p.Fiber (X i)
  /-- The isomorphism $\varphi_{ij} \colon \mathrm{pr}_0^* x_i \to \mathrm{pr}_1^* x_j$ of the fiber
  over $U_i \times_U U_j$. -/
  iso : ∀ i j, pb p (pullback.fst (f i) (f j)) (obj i) ≅ pb p (pullback.snd (f i) (f j)) (obj j)
  /-- The cocycle condition over $U_i \times_U U_j \times_U U_k$. -/
  cocycle : ∀ i j k,
    cmp p (chosenTriple f i j k).p₁₂ (pullback.fst (f i) (f j)) (chosenTriple f i j k).p₁₃
        (pullback.fst (f i) (f k))
        ((chosenTriple f i j k).p₁₂_p₁.trans (chosenTriple f i j k).p₁₃_p₁.symm) (obj i) ≫
        pbHom p (chosenTriple f i j k).p₁₃ (iso i k).hom =
      pbHom p (chosenTriple f i j k).p₁₂ (iso i j).hom ≫
        cmp p (chosenTriple f i j k).p₁₂ (pullback.snd (f i) (f j)) (chosenTriple f i j k).p₂₃
          (pullback.fst (f j) (f k))
          ((chosenTriple f i j k).p₁₂_p₂.trans (chosenTriple f i j k).p₂₃_p₂.symm) (obj j) ≫
        pbHom p (chosenTriple f i j k).p₂₃ (iso j k).hom ≫
        cmp p (chosenTriple f i j k).p₂₃ (pullback.snd (f j) (f k)) (chosenTriple f i j k).p₁₃
          (pullback.snd (f i) (f k))
          ((chosenTriple f i j k).p₂₃_p₃.trans (chosenTriple f i j k).p₁₃_p₃.symm) (obj k)

namespace DescentDatum

variable {p f}

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category over a category $\mathcal{C}$
with pullbacks, and $f_i \colon U_i \to U$, for $i$ in an index set, morphisms with a common target.
A descent datum $(x_i, \varphi_{ij})$ relative to $(f_i)$ consists of objects $x_i$ of the fibers of
$p$ over the $U_i$ (the objects of $\mathcal{X}$ over $U_i$, with the morphisms over the identity)
and isomorphisms $\varphi_{ij} \colon \mathrm{pr}_0^* x_i \to \mathrm{pr}_1^* x_j$ of the fibers
over $U_i \times_U U_j$ satisfying the cocycle condition over the triple fibre products
$U_i \times_U U_j \times_U U_k$, where $\mathrm{pr}_0$ and $\mathrm{pr}_1$ are the projections of
$U_i \times_U U_j$ to $U_i$ and $U_j$ and, for a morphism $g$ of $\mathcal{C}$ and an object $y$ of
the fiber over its target, $g^* y \to y$ is the cartesian arrow over $g$ with target $y$ that $p$
chooses. A morphism from a descent datum $(x_i, \varphi_{ij})$ to a descent datum
$(x'_i, \varphi'_{ij})$ consists of morphisms $\psi_i \colon x_i \to x'_i$ of the fibers over the
$U_i$ with $\mathrm{pr}_1^* \psi_j \circ \varphi_{ij} = \varphi'_{ij} \circ \mathrm{pr}_0^* \psi_i$
for all $i$ and $j$, where for a morphism $g$ the pullback $g^* \beta \colon g^* y \to g^* z$ of a
morphism $\beta \colon y \to z$ of a fiber is the morphism whose composite with the chosen arrow
$g^* z \to z$ is $g^* y \to y$ followed by $\beta$. -/
structure Hom (D D' : DescentDatum p f) where
  /-- The morphism $x_i \to x'_i$ of the fiber over $U_i$. -/
  hom : ∀ i, D.obj i ⟶ D'.obj i
  /-- Compatibility with the isomorphisms $\varphi_{ij}$ and $\varphi'_{ij}$. -/
  comm : ∀ i j, (D.iso i j).hom ≫ pbHom p (pullback.snd (f i) (f j)) (hom j) =
    pbHom p (pullback.fst (f i) (f j)) (hom i) ≫ (D'.iso i j).hom

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category over a category $\mathcal{C}$
with pullbacks, and $f_i \colon U_i \to U$, for $i$ in an index set, morphisms with a common target.
A descent datum $(x_i, \varphi_{ij})$ relative to $(f_i)$ consists of objects $x_i$ of the fibers of
$p$ over the $U_i$ (the objects of $\mathcal{X}$ over $U_i$, with the morphisms over the identity)
and isomorphisms $\varphi_{ij} \colon \mathrm{pr}_0^* x_i \to \mathrm{pr}_1^* x_j$ of the fibers
over $U_i \times_U U_j$ satisfying the cocycle condition over the triple fibre products
$U_i \times_U U_j \times_U U_k$, where $\mathrm{pr}_0$ and $\mathrm{pr}_1$ are the projections of
$U_i \times_U U_j$ to $U_i$ and $U_j$ and, for a morphism $g$ of $\mathcal{C}$ and an object $y$ of
the fiber over its target, $g^* y \to y$ is the cartesian arrow over $g$ with target $y$ that $p$
chooses. A morphism of descent data from $(x_i, \varphi_{ij})$ to $(x'_i, \varphi'_{ij})$ consists
of morphisms $x_i \to x'_i$ of the fibers over the $U_i$ compatible with the $\varphi_{ij}$ and
$\varphi'_{ij}$. Two morphisms of descent data are equal when their morphisms $x_i \to x'_i$ are
equal for every $i$.

Source: derived here. -/
@[ext (iff := false)]
lemma Hom.ext {D D' : DescentDatum p f} {α β : Hom D D'} (h : α.hom = β.hom) : α = β := by
  cases α
  cases β
  cases h
  rfl

/-- Descent data relative to the family $f_i$ and their morphisms form a category: identities and
composition are those of the fibers, index by index. -/
noncomputable instance category : Category (DescentDatum p f) where
  Hom := Hom
  id D := ⟨fun i => 𝟙 _, fun i j => by simp⟩
  comp α β := ⟨fun i => α.hom i ≫ β.hom i, fun i j => by
    rw [pbHom_comp, pbHom_comp, ← Category.assoc, α.comm, Category.assoc, β.comm,
      Category.assoc]⟩
  id_comp α := Hom.ext (funext fun i => Category.id_comp _)
  comp_id α := Hom.ext (funext fun i => Category.comp_id _)
  assoc α β γ := Hom.ext (funext fun i => Category.assoc _ _ _)

end DescentDatum

variable {f} in
/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category over a category $\mathcal{C}$
with pullbacks, and $f_i \colon U_i \to U$, for $i$ in an index set, morphisms with a common target.
A descent datum $(x_i, \varphi_{ij})$ relative to $(f_i)$ consists of objects $x_i$ of the fibers of
$p$ over the $U_i$ (the objects of $\mathcal{X}$ over $U_i$, with the morphisms over the identity)
and isomorphisms $\varphi_{ij} \colon \mathrm{pr}_0^* x_i \to \mathrm{pr}_1^* x_j$ of the fibers
over $U_i \times_U U_j$ satisfying the cocycle condition over the triple fibre products
$U_i \times_U U_j \times_U U_k$, where $\mathrm{pr}_0$ and $\mathrm{pr}_1$ are the projections of
$U_i \times_U U_j$ to $U_i$ and $U_j$ and, for a morphism $g$ of $\mathcal{C}$ and an object $y$ of
the fiber over its target, $g^* y \to y$ is the cartesian arrow over $g$ with target $y$ that $p$
chooses. For an object $x$ of the fiber over $U$, the descent datum of $x$ relative to $(f_i)$
consists of the pullbacks $f_i^* x$ and, for indices $i$ and $j$, the comparison isomorphisms
$\mathrm{pr}_0^* f_i^* x \to \mathrm{pr}_1^* f_j^* x$ given by
$f_i \circ \mathrm{pr}_0 = f_j \circ \mathrm{pr}_1$: the morphism whose composite with the chosen
arrows $\mathrm{pr}_1^* f_j^* x \to f_j^* x \to x$ is the composite of the chosen arrows
$\mathrm{pr}_0^* f_i^* x \to f_i^* x \to x$. -/
noncomputable def canonicalDescentDatum (x : p.Fiber U) : DescentDatum p f where
  obj i := pb p (f i) x
  iso i j :=
    { hom := cmp p (pullback.fst (f i) (f j)) (f i) (pullback.snd (f i) (f j)) (f j)
        pullback.condition x
      inv := cmp p (pullback.snd (f i) (f j)) (f j) (pullback.fst (f i) (f j)) (f i)
        pullback.condition.symm x
      hom_inv_id := by rw [cmp_comp_cmp, cmp_self]
      inv_hom_id := by rw [cmp_comp_cmp, cmp_self] }
  cocycle i j k := pb_ext₃ p (by simp)

/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category over a category $\mathcal{C}$
with pullbacks, and $f_i \colon U_i \to U$, for $i$ in an index set, morphisms with a common target.
A descent datum $(x_i, \varphi_{ij})$ relative to $(f_i)$ consists of objects $x_i$ of the fibers of
$p$ over the $U_i$ (the objects of $\mathcal{X}$ over $U_i$, with the morphisms over the identity)
and isomorphisms $\varphi_{ij} \colon \mathrm{pr}_0^* x_i \to \mathrm{pr}_1^* x_j$ of the fibers
over $U_i \times_U U_j$ satisfying the cocycle condition over the triple fibre products
$U_i \times_U U_j \times_U U_k$, where $\mathrm{pr}_0$ and $\mathrm{pr}_1$ are the projections of
$U_i \times_U U_j$ to $U_i$ and $U_j$ and, for a morphism $g$ of $\mathcal{C}$ and an object $y$ of
the fiber over its target, $g^* y \to y$ is the cartesian arrow over $g$ with target $y$ that $p$
chooses. The canonical functor from the fiber over $U$ to the category of descent data relative to
$(f_i)$ sends an object $x$ to its descent datum, made of the pullbacks $f_i^* x$ and the comparison
isomorphisms $\mathrm{pr}_0^* f_i^* x \to \mathrm{pr}_1^* f_j^* x$, and a morphism $\alpha$ to the
family of its pullbacks $f_i^* \alpha$, where $f_i^* \alpha$ is the morphism whose composite with
the chosen arrow $f_i^* y \to y$ is $f_i^* x \to x$ followed by $\alpha$. -/
noncomputable def toDescentDatum : p.Fiber U ⥤ DescentDatum p f where
  obj x := canonicalDescentDatum p x
  map α := ⟨fun i => pbHom p (f i) α, fun i j => pb_ext₂ p (by simp [canonicalDescentDatum])⟩
  map_id x := DescentDatum.Hom.ext (funext fun i => pbHom_id p (f i) x)
  map_comp α β := DescentDatum.Hom.ext (funext fun i => pbHom_comp p (f i) α β)

variable {p f} in
/-- Let $p \colon \mathcal{X} \to \mathcal{C}$ be a fibered category over a category $\mathcal{C}$
with pullbacks, and $f_i \colon U_i \to U$, for $i$ in an index set, morphisms with a common target.
A descent datum $(x_i, \varphi_{ij})$ relative to $(f_i)$ consists of objects $x_i$ of the fibers of
$p$ over the $U_i$ (the objects of $\mathcal{X}$ over $U_i$, with the morphisms over the identity)
and isomorphisms $\varphi_{ij} \colon \mathrm{pr}_0^* x_i \to \mathrm{pr}_1^* x_j$ of the fibers
over $U_i \times_U U_j$ satisfying the cocycle condition over the triple fibre products
$U_i \times_U U_j \times_U U_k$, where $\mathrm{pr}_0$ and $\mathrm{pr}_1$ are the projections of
$U_i \times_U U_j$ to $U_i$ and $U_j$ and, for a morphism $g$ of $\mathcal{C}$ and an object $y$ of
the fiber over its target, $g^* y \to y$ is the cartesian arrow over $g$ with target $y$ that $p$
chooses. A descent datum relative to $(f_i)$ is effective when it is isomorphic, as a descent datum,
to the descent datum of an object $x$ of the fiber over $U$, made of the pullbacks $f_i^* x$ and the
comparison isomorphisms $\mathrm{pr}_0^* f_i^* x \to \mathrm{pr}_1^* f_j^* x$. -/
def DescentDatum.IsEffective (D : DescentDatum p f) : Prop :=
  ∃ x : p.Fiber U, Nonempty (canonicalDescentDatum p x ≅ D)

end MathlibExt.CategoryTheory.FiberedDescent
