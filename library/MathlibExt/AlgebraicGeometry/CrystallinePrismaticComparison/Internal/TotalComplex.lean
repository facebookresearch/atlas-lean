/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring

/-!
# Total complexes in terms of elements

A `Gdg` is an abelian group with a differential and subgroups of homogeneous elements. A sequence of
such groups with degree-preserving horizontal maps that anticommute with the differentials and whose
consecutive composites vanish has a total complex `Gdg.Seq.tot`. Maps which are quasi-isomorphisms
on every column induce quasi-isomorphisms of total complexes (`Gdg.Seq.qi_tot`). When each total
degree vanishes in sufficiently late columns, an exact augmentation computes the total complex
(`Gdg.Seq.qi_augment`), and a projection with degree-preserving columnwise sections and exact kernel
rows induces a quasi-isomorphism (`Gdg.Seq.qi_project`).
-/

@[expose] public noncomputable section

universe u v w

namespace MathlibExt.CrystallineComparison.Internal

/-- An abelian group with a differential of degree one and subgroups of homogeneous elements. -/
structure Gdg where
  /-- The underlying group. -/
  M : Type u
  /-- The underlying group is abelian. -/
  [grp : AddCommGroup M]
  /-- The differential. -/
  d : M →+ M
  /-- Homogeneous elements. -/
  H : ℤ → AddSubgroup M
  /-- The differential sends homogeneous elements of degree `k` to degree `k + 1`. -/
  d_mem : ∀ k x, x ∈ H k → d x ∈ H (k + 1)
  /-- The differential squares to zero. -/
  d_d : ∀ x, d (d x) = 0

namespace Gdg

attribute [instance] Gdg.grp

/-- Maps of complexes. -/
@[ext]
structure Hom (X : Gdg.{u}) (Y : Gdg.{v}) where
  /-- The underlying map. -/
  f : X.M →+ Y.M
  /-- The map preserves homogeneous elements of each degree. -/
  f_mem : ∀ k x, x ∈ X.H k → f x ∈ Y.H k
  /-- The map commutes with the differentials. -/
  f_d : ∀ x, f (X.d x) = Y.d (f x)

/-- Quasi-isomorphisms, expressed by the exactness of the mapping cone. -/
def Hom.QI {X : Gdg.{u}} {Y : Gdg.{v}} (φ : Hom X Y) : Prop :=
  ∀ k, ∀ a ∈ X.H (k + 1), ∀ b ∈ Y.H k, X.d a = 0 → φ.f a = Y.d b →
    ∃ x ∈ X.H k, ∃ y ∈ Y.H (k - 1), X.d x = a ∧ φ.f x = b + Y.d y

variable (X : Gdg.{u}) (Y : Gdg.{v})

/-- Homogeneous cocycles. -/
def Z (k : ℤ) : AddSubgroup X.M := X.H k ⊓ X.d.ker

/-- Coboundaries, inside the cocycles. -/
def B (k : ℤ) : AddSubgroup (X.Z k) := ((X.H (k - 1)).map X.d).addSubgroupOf (X.Z k)

/-- Cohomology. -/
abbrev Coh (k : ℤ) : Type u := X.Z k ⧸ X.B k

variable {X Y}

/-- An element is a cocycle of degree `k` exactly when it is homogeneous of degree `k` and killed by
the differential. -/
theorem mem_Z {k : ℤ} {x : X.M} : x ∈ X.Z k ↔ x ∈ X.H k ∧ X.d x = 0 := Iff.rfl

/-- A cocycle of degree `k` is a coboundary exactly when it is the differential of an element
homogeneous of degree `k - 1`. -/
theorem mem_B {k : ℤ} {x : X.Z k} : x ∈ X.B k ↔ ∃ y ∈ X.H (k - 1), X.d y = x := Iff.rfl

namespace Hom

variable (φ : Hom X Y)

/-- The induced map on cocycles. -/
def mapZ (k : ℤ) : X.Z k →+ Y.Z k where
  toFun x := ⟨φ.f x, mem_Z.mpr ⟨φ.f_mem k _ x.2.1, by
    rw [← φ.f_d, (mem_Z.mp x.2).2, map_zero]⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ _ _)

/-- The induced map on cohomology. -/
def mapCoh (k : ℤ) : X.Coh k →+ Y.Coh k :=
  QuotientAddGroup.map (X.B k) (Y.B k) (φ.mapZ k) fun x hx => by
    obtain ⟨y, hy, hyx⟩ := mem_B.mp hx
    exact mem_B.mpr ⟨φ.f y, φ.f_mem _ _ hy, by rw [← φ.f_d, hyx]; rfl⟩

/-- A quasi-isomorphism induces a bijection on cohomology in every integer degree. -/
theorem QI.bijective (h : φ.QI) (k : ℤ) : Function.Bijective (φ.mapCoh k) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    have h1 : φ.mapZ k x ∈ Y.B k := (QuotientAddGroup.eq_zero_iff _).mp hx
    obtain ⟨y, hy, hyx⟩ := mem_B.mp h1
    have h2 : (x : X.M) ∈ X.H (k - 1 + 1) := by
      rw [sub_add_cancel]
      exact x.2.1
    obtain ⟨z, hz, -, -, hzx, -⟩ := h (k - 1) x h2 y hy x.2.2 hyx.symm
    exact (QuotientAddGroup.eq_zero_iff _).mpr (mem_B.mpr ⟨z, hz, hzx⟩)
  · intro y
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨x, hx, z, hz, h1, h2⟩ := h k 0 (zero_mem _) y y.2.1 (map_zero _)
      (by rw [map_zero]; exact (y.2.2).symm)
    refine ⟨QuotientAddGroup.mk ⟨x, hx, h1⟩, ?_⟩
    refine QuotientAddGroup.eq.mpr (mem_B.mpr ⟨-z, neg_mem hz, ?_⟩)
    change Y.d (-z) = -φ.f x + y
    rw [h2, map_neg]
    abel

/-- A quasi-isomorphism identifies the cohomology groups. -/
def QI.equiv (h : φ.QI) (k : ℤ) : X.Coh k ≃+ Y.Coh k :=
  AddEquiv.ofBijective (φ.mapCoh k) (h.bijective φ k)

/-- Composition. -/
def comp {W : Gdg.{w}} (ψ : Hom Y W) (φ : Hom X Y) : Hom X W where
  f := ψ.f.comp φ.f
  f_mem k x hx := ψ.f_mem k _ (φ.f_mem k x hx)
  f_d x := (congrArg ψ.f (φ.f_d x)).trans (ψ.f_d _)

/-- If a composite and its first factor are quasi-isomorphisms, so is the second factor. -/
theorem QI.of_comp {W : Gdg.{w}} {ψ : Hom Y W} {φ : Hom X Y} (h1 : (ψ.comp φ).QI)
    (h2 : φ.QI) : ψ.QI := by
  intro k a ha b hb hda hab
  obtain ⟨x₀, hx₀, y₀, hy₀, h3, h4⟩ := h2 (k + 1) 0 (zero_mem _) a ha (map_zero _)
    (by rw [map_zero, hda])
  rw [add_sub_cancel_right] at hy₀
  obtain ⟨x₁, hx₁, y₁, hy₁, h5, h6⟩ := h1 k x₀ hx₀ (b + ψ.f y₀)
    (add_mem hb (ψ.f_mem _ _ hy₀)) h3 (by
      change ψ.f (φ.f x₀) = _
      rw [h4, map_add, map_add, hab, ψ.f_d])
  refine ⟨φ.f x₁ - y₀, sub_mem (φ.f_mem _ _ hx₁) hy₀, y₁, hy₁, ?_, ?_⟩
  · rw [map_sub, ← φ.f_d, h5, h4]
    abel
  · have h7 : ψ.f (φ.f x₁) = b + ψ.f y₀ + W.d y₁ := h6
    rw [map_sub, h7]
    abel

/-- A composite of quasi-isomorphisms is a quasi-isomorphism. -/
theorem QI.comp {W : Gdg.{w}} {ψ : Hom Y W} {φ : Hom X Y} (h1 : ψ.QI) (h2 : φ.QI) :
    (ψ.comp φ).QI := by
  intro k a ha b hb hda hab
  obtain ⟨y, hy, w, hw, h3, h4⟩ := h1 k (φ.f a) (φ.f_mem _ _ ha) b hb
    (by rw [← φ.f_d, hda, map_zero]) hab
  obtain ⟨x, hx, y', hy', h5, h6⟩ := h2 k a ha y hy hda h3.symm
  refine ⟨x, hx, w + ψ.f y', add_mem hw (ψ.f_mem _ _ hy'), h5, ?_⟩
  change ψ.f (φ.f x) = _
  rw [h6, map_add, h4, map_add, ψ.f_d]
  abel

/-- An injective map which is surjective on the homogeneous subgroup of each degree is a
quasi-isomorphism. -/
theorem QI.of_bijective {φ : Hom X Y} (h1 : Function.Injective φ.f)
    (h2 : ∀ k, ∀ y ∈ Y.H k, ∃ x ∈ X.H k, φ.f x = y) : φ.QI := by
  intro k a _ b hb _ hab
  obtain ⟨x, hx, rfl⟩ := h2 k b hb
  refine ⟨x, hx, 0, zero_mem _, h1 ?_, by rw [map_zero, add_zero]⟩
  rw [φ.f_d, hab]

end Hom

/-- The complex with the differential multiplied by a sign. -/
def twist (ε : ℤˣ) (X : Gdg.{u}) : Gdg.{u} where
  M := X.M
  d := AddMonoidHom.mk' (fun x => ε • X.d x) fun x y => by rw [map_add, smul_add]
  H := X.H
  d_mem k x hx := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [AddMonoidHom.mk'_apply, one_smul]
      exact X.d_mem k x hx
    · rw [AddMonoidHom.mk'_apply, Units.neg_smul, one_smul]
      exact neg_mem (X.d_mem k x hx)
  d_d x := by
    change ε • X.d (ε • X.d x) = 0
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [one_smul, one_smul, X.d_d]
    · rw [Units.neg_smul, one_smul, Units.neg_smul, one_smul, map_neg, X.d_d, neg_zero, neg_zero]

/-- Twisting by `1` leaves the differential unchanged. -/
theorem twist_one_d (X : Gdg.{u}) (x : X.M) : (twist 1 X).d x = X.d x := one_smul _ _

/-- Twisting by `-1` negates the differential. -/
theorem twist_neg_one_d (X : Gdg.{u}) (x : X.M) : (twist (-1) X).d x = -X.d x := by
  change (-1 : ℤˣ) • X.d x = _
  rw [Units.neg_smul, one_smul]

/-- A map between complexes with differentials multiplied by the same sign. -/
def Hom.twist (ε : ℤˣ) {X : Gdg.{u}} {Y : Gdg.{v}} (φ : Hom X Y) :
    Hom (Gdg.twist ε X) (Gdg.twist ε Y) where
  f := φ.f
  f_mem := φ.f_mem
  f_d x := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact (congrArg φ.f (twist_one_d X x)).trans ((φ.f_d x).trans (twist_one_d Y _).symm)
    · exact (congrArg φ.f (twist_neg_one_d X x)).trans ((map_neg φ.f _).trans
        ((congrArg Neg.neg (φ.f_d x)).trans (twist_neg_one_d Y _).symm))

/-- Twisting both differentials by the same unit of `ℤ` preserves a quasi-isomorphism. -/
theorem Hom.QI.twist (ε : ℤˣ) {X : Gdg.{u}} {Y : Gdg.{v}} {φ : Hom X Y} (h : φ.QI) :
    (φ.twist ε).QI := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · intro k a ha b hb hda hab
    obtain ⟨x, hx, y, hy, h1, h2⟩ := h k a ha b hb ((twist_one_d X a).symm.trans hda)
      (hab.trans (twist_one_d Y b))
    exact ⟨x, hx, y, hy, (twist_one_d X x).trans h1,
      h2.trans (congrArg (b + ·) (twist_one_d Y y).symm)⟩
  · intro k a ha b hb hda hab
    obtain ⟨x, hx, y, hy, h1, h2⟩ := h k a ha (-b) (neg_mem hb)
      (neg_eq_zero.mp ((twist_neg_one_d X a).symm.trans hda))
      ((hab.trans (twist_neg_one_d Y b)).trans (map_neg Y.d b).symm)
    refine ⟨-x, neg_mem hx, y, hy, ?_, ?_⟩
    · refine (twist_neg_one_d X _).trans ?_
      rw [map_neg X.d x, neg_neg, h1]
    · refine Eq.trans ?_ (congrArg (b + ·) (twist_neg_one_d Y y).symm)
      have h3 (u v : Y.M) : -(-u + v) = u + -v := by abel
      exact (map_neg φ.f x).trans ((congrArg Neg.neg h2).trans (h3 b (Y.d y)))

/-- A sequence of complexes with degree-preserving horizontal maps anticommuting with the
differentials and with zero consecutive composites. -/
structure Seq where
  /-- The columns. -/
  col : ℕ → Gdg.{u}
  /-- The maps between consecutive columns. -/
  h : ∀ a, (col a).M →+ (col (a + 1)).M
  /-- The horizontal maps preserve degree. -/
  h_mem : ∀ a k x, x ∈ (col a).H k → h a x ∈ (col (a + 1)).H k
  /-- Successive horizontal maps compose to zero. -/
  h_h : ∀ a x, h (a + 1) (h a x) = 0
  /-- Each horizontal map anticommutes with the column differentials. -/
  h_d : ∀ a x, h a ((col a).d x) = -(col (a + 1)).d (h a x)

namespace Seq

variable (S : Seq.{u})

/-- The part of the total differential which changes the column. -/
def hh : (∀ a, (S.col a).M) →+ (∀ a, (S.col a).M) where
  toFun x a := match a with
    | 0 => 0
    | a + 1 => S.h a (x a)
  map_zero' := by
    funext a
    cases a with
    | zero => rfl
    | succ a => exact map_zero _
  map_add' x y := by
    funext a
    cases a with
    | zero => exact (add_zero _).symm
    | succ a => exact map_add _ _ _

/-- The horizontal part of the total differential vanishes in column zero. -/
@[simp] theorem hh_zero (x : ∀ a, (S.col a).M) : S.hh x 0 = 0 := rfl

/-- In column `a + 1`, the horizontal part of the total differential is the image of the entry in
column `a` under `S.h a`. -/
@[simp] theorem hh_succ (x : ∀ a, (S.col a).M) (a : ℕ) : S.hh x (a + 1) = S.h a (x a) := rfl

/-- The total complex. -/
def tot : Gdg.{u} where
  M := ∀ a, (S.col a).M
  d := AddMonoidHom.mk' (fun x a => (S.col a).d (x a) + S.hh x a) fun x y => by
    funext a
    simp only [Pi.add_apply, map_add]
    abel
  H k :=
    { carrier := {x | ∀ a : ℕ, x a ∈ (S.col a).H (k - a)}
      zero_mem' := fun a => zero_mem _
      add_mem' := fun hx hy a => add_mem (hx a) (hy a)
      neg_mem' := fun hx a => neg_mem (hx a) }
  d_mem k x hx a := by
    have h1 : k - (a : ℤ) + 1 = k + 1 - a := by ring
    refine add_mem (h1 ▸ (S.col a).d_mem _ _ (hx a)) ?_
    cases a with
    | zero => exact zero_mem _
    | succ a =>
      have h2 : k + 1 - ((a + 1 : ℕ) : ℤ) = k - a := by push_cast; ring
      rw [h2]
      exact S.h_mem a _ _ (hx a)
  d_d x := by
    funext a
    change (S.col a).d ((S.col a).d (x a) + S.hh x a) + S.hh _ a = 0
    cases a with
    | zero => rw [hh_zero, add_zero, hh_zero, (S.col 0).d_d, add_zero]
    | succ a =>
      rw [hh_succ, hh_succ, map_add, (S.col _).d_d, zero_add]
      change _ + S.h a ((S.col a).d (x a) + S.hh x a) = 0
      rw [map_add, S.h_d]
      cases a with
      | zero => rw [hh_zero, map_zero]; abel
      | succ a => rw [hh_succ, S.h_h]; abel

private theorem tot_d (x : ∀ a, (S.col a).M) (a : ℕ) :
    S.tot.d x a = (S.col a).d (x a) + S.hh x a := rfl

private theorem tot_d_zero (x : S.tot.M) : S.tot.d x 0 = (S.col 0).d (x 0) := add_zero _

private theorem tot_d_succ (x : S.tot.M) (a : ℕ) :
    S.tot.d x (a + 1) = (S.col (a + 1)).d (x (a + 1)) + S.h a (x a) := rfl

/-- A sequence from degree-preserving maps commuting with the differentials and with zero
consecutive composites, with alternating signs on the column differentials. -/
def ofCommuting (X : ℕ → Gdg.{u}) (h : ∀ a, (X a).M →+ (X (a + 1)).M)
    (h_mem : ∀ a k x, x ∈ (X a).H k → h a x ∈ (X (a + 1)).H k)
    (h_h : ∀ a x, h (a + 1) (h a x) = 0) (h_d : ∀ a x, h a ((X a).d x) = (X (a + 1)).d (h a x)) :
    Seq.{u} where
  col a := twist ((-1) ^ a) (X a)
  h := h
  h_mem := h_mem
  h_h := h_h
  h_d a x := by
    change h a (((-1) ^ a : ℤˣ) • (X a).d x) = -(((-1) ^ (a + 1) : ℤˣ) • (X (a + 1)).d (h a x))
    rw [pow_succ]
    rcases Int.units_eq_one_or ((-1) ^ a) with h1 | h1
    · rw [h1, one_mul, one_smul, Units.neg_smul, one_smul, neg_neg]
      exact h_d a x
    · rw [h1, neg_mul_neg, one_mul, one_smul, Units.neg_smul, one_smul, map_neg]
      exact congrArg _ (h_d a x)

/-- Maps of sequences of complexes. -/
structure Map (S : Seq.{u}) (T : Seq.{v}) where
  /-- The maps on the columns. -/
  φ : ∀ a, Hom (S.col a) (T.col a)
  /-- The column maps commute with the horizontal maps. -/
  φ_h : ∀ a x, (φ (a + 1)).f (S.h a x) = T.h a ((φ a).f x)

variable {S} {T : Seq.{v}}

/-- The induced map of total complexes. -/
def Map.tot (F : Map S T) : Hom S.tot T.tot where
  f := AddMonoidHom.mk' (fun x a => (F.φ a).f (x a)) fun x y => funext fun a => map_add _ _ _
  f_mem k x hx a := (F.φ a).f_mem _ _ (hx a)
  f_d x := by
    funext a
    change (F.φ a).f ((S.col a).d (x a) + S.hh x a) = (T.col a).d ((F.φ a).f (x a)) + T.hh _ a
    rw [map_add, (F.φ a).f_d]
    congr 1
    cases a with
    | zero => exact map_zero _
    | succ a => exact F.φ_h a _

private theorem Map.tot_f (F : Map S T) (x : ∀ a, (S.col a).M) (a : ℕ) :
    F.tot.f x a = (F.φ a).f (x a) := rfl

/-- Dependent choice along a sequence of types. -/
private theorem exists_sequence {V : ℕ → Type w} (G : ∀ a, V a → Prop)
    (r : ∀ a, V a → V (a + 1) → Prop) (v0 : V 0) (h0 : G 0 v0)
    (hs : ∀ a v, G a v → ∃ v', G (a + 1) v' ∧ r a v v') :
    ∃ s : ∀ a, V a, s 0 = v0 ∧ (∀ a, G a (s a)) ∧ ∀ a, r a (s a) (s (a + 1)) := by
  choose f hf1 hf2 using hs
  let s : ∀ a, {v : V a // G a v} := fun a =>
    Nat.rec ⟨v0, h0⟩ (fun a v => ⟨f a v.1 v.2, hf1 a v.1 v.2⟩) a
  exact ⟨fun a => (s a).1, rfl, fun a => (s a).2, fun a => hf2 a _ _⟩

/-- **Columnwise quasi-isomorphisms.** A map of sequences of complexes which is a quasi-isomorphism
on every column is a quasi-isomorphism on total complexes. -/
theorem qi_tot (F : Map S T) (hF : ∀ a, (F.φ a).QI) : F.tot.QI := by
  intro k U hU V hV hUd hUV
  have hUd' (a : ℕ) : (S.col (a + 1)).d (U (a + 1)) + S.h a (U a) = 0 := congrFun hUd (a + 1)
  have hUV' (a : ℕ) : (F.φ (a + 1)).f (U (a + 1)) = (T.col (a + 1)).d (V (a + 1)) + T.h a (V a) :=
    congrFun hUV (a + 1)
  have hdeg (a : ℕ) : k + 1 - (a : ℤ) = k - a + 1 := by ring
  -- the state at the column `a`
  let G : ∀ a, (S.col a).M × (T.col a).M → Prop := fun a v =>
    v.1 ∈ (S.col a).H (k - a) ∧ v.2 ∈ (T.col a).H (k - a - 1) ∧
      S.h a ((S.col a).d v.1) = S.h a (U a) ∧
      T.h a ((F.φ a).f v.1) = T.h a (V a + (T.col a).d v.2)
  let r : ∀ a, (S.col a).M × (T.col a).M → (S.col (a + 1)).M × (T.col (a + 1)).M → Prop :=
    fun a v v' => (S.col (a + 1)).d v'.1 + S.h a v.1 = U (a + 1) ∧
      (F.φ (a + 1)).f v'.1 = V (a + 1) + ((T.col (a + 1)).d v'.2 + T.h a v.2)
  have hU0 : (S.col 0).d (U 0) = 0 := (S.tot_d_zero U).symm.trans (congrFun hUd 0)
  have hUV0 : (F.φ 0).f (U 0) = (T.col 0).d (V 0) := (congrFun hUV 0).trans (T.tot_d_zero V)
  obtain ⟨x0, hx0, y0, hy0, h01, h02⟩ := hF 0 (k - (0 : ℕ)) (U 0) (hdeg 0 ▸ hU 0) (V 0) (hV 0)
    hU0 hUV0
  obtain ⟨s, hs0, hs, hr⟩ := exists_sequence G r (x0, y0)
    ⟨hx0, hy0, by rw [h01], by rw [h02]⟩ (by
      rintro a ⟨x, y⟩ ⟨hx, hy, h1, h2⟩
      dsimp only at hx hy h1 h2
      have hd1 : k + 1 - ((a + 1 : ℕ) : ℤ) = k - a := by push_cast; ring
      have hd2 : k - ((a + 1 : ℕ) : ℤ) = k - a - 1 := by push_cast; ring
      have hUa := hUd' a
      have hUVa := hUV' a
      obtain ⟨x', hx', y', hy', h1', h2'⟩ := hF (a + 1) (k - ((a + 1 : ℕ) : ℤ))
        (U (a + 1) - S.h a x)
        (sub_mem (hdeg (a + 1) ▸ hU (a + 1)) (by
          rw [← hdeg, hd1]
          exact S.h_mem a _ _ hx))
        (V (a + 1) + T.h a y) (add_mem (hV (a + 1)) (by rw [hd2]; exact T.h_mem a _ _ hy))
        (by
          have h3 := S.h_d a x
          rw [h1] at h3
          rw [map_sub, eq_neg_of_add_eq_zero_left hUa, h3]
          abel)
        (by
          have h3 := T.h_d a y
          rw [map_add] at h2
          rw [map_sub, F.φ_h, h2, hUVa, map_add, h3]
          abel)
      have e1 : (S.col (a + 1)).d x' + S.h a x = U (a + 1) := by rw [h1']; abel
      have e2 : (F.φ (a + 1)).f x' = V (a + 1) + ((T.col (a + 1)).d y' + T.h a y) := by
        rw [h2']; abel
      refine ⟨(x', y'), ⟨hx', hy', ?_, ?_⟩, e1, e2⟩
      · rw [← e1, map_add, S.h_h, add_zero]
      · dsimp only
        rw [e2, map_add, map_add, map_add, T.h_h, add_zero])
  refine ⟨fun a => (s a).1, fun a => (hs a).1, fun a => (s a).2, fun a => ?_, ?_, ?_⟩
  · have h1 : k - 1 - (a : ℤ) = k - a - 1 := by ring
    rw [h1]
    exact (hs a).2.1
  · funext a
    rw [tot_d]
    cases a with
    | zero => rw [hh_zero, add_zero, hs0]; exact h01
    | succ a => exact (hr a).1
  · funext a
    rw [Map.tot_f]
    refine Eq.trans ?_ (congrArg (V a + ·) (T.tot_d _ a).symm)
    cases a with
    | zero => rw [hh_zero, add_zero, hs0]; exact h02
    | succ a => exact (hr a).2

/-! ### Exact rows -/

local notation "single" => Pi.single (M := fun b => Gdg.M (Seq.col S b))

private theorem single_mem {a : ℕ} {k : ℤ} {x : (S.col a).M} (hx : x ∈ (S.col a).H (k - a)) :
    (single a x : S.tot.M) ∈ S.tot.H k := by
  intro b
  by_cases h : b = a
  · subst h
    rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    exact zero_mem _

private theorem hh_single (a : ℕ) (x : (S.col a).M) :
    S.hh (single a x) = single (a + 1) (S.h a x) := by
  funext b
  cases b with
  | zero => rw [hh_zero, Pi.single_eq_of_ne (Nat.succ_ne_zero a).symm]
  | succ b =>
    rw [hh_succ]
    by_cases h : b = a
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (fun h' => h (Nat.succ_injective h')), map_zero]

/-- The values of the differential of an element concentrated in one column. -/
private theorem tot_d_single (a : ℕ) (x : (S.col a).M) (b : ℕ) :
    S.tot.d (single a x) b = single a ((S.col a).d x) b + single (a + 1) (S.h a x) b := by
  rw [tot_d, hh_single]
  congr 1
  by_cases h : b = a
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- **Exact augmentation.** If the augmented rows are exact and, for every total degree `k`, the
homogeneous part of degree `k - a` in column `a` vanishes for all sufficiently large `a`, then `X`
is quasi-isomorphic to the total complex. -/
theorem qi_augment (X : Gdg.{v}) (ε : Hom X (S.col 0)) (hε : ∀ x, S.h 0 (ε.f x) = 0)
    (hinj : ∀ x, ε.f x = 0 → x = 0)
    (h0 : ∀ k, ∀ y ∈ (S.col 0).H k, S.h 0 y = 0 → ∃ x ∈ X.H k, ε.f x = y)
    (hs : ∀ a k, ∀ y ∈ (S.col (a + 1)).H k, S.h (a + 1) y = 0 → ∃ x ∈ (S.col a).H k, S.h a x = y)
    (hbd : ∀ k, ∃ A : ℕ, ∀ a : ℕ, A < a → ∀ x ∈ (S.col a).H (k - a), x = 0) :
    ∃ φ : Hom X S.tot, φ.QI := by
  let φ : Hom X S.tot :=
    { f := AddMonoidHom.mk' (fun x => single 0 (ε.f x)) fun x y => by
        funext b
        change single 0 (ε.f (x + y)) b = single 0 (ε.f x) b + single 0 (ε.f y) b
        by_cases h : b = 0
        · subst h
          rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, map_add]
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, add_zero]
      f_mem := fun k x hx => single_mem (by simpa using ε.f_mem k x hx)
      f_d := fun x => by
        funext b
        refine Eq.trans ?_ (tot_d_single 0 (ε.f x) b).symm
        change single 0 (ε.f (X.d x)) b = _
        rw [hε, ε.f_d]
        by_cases h : b = 1
        · subst h
          rw [Pi.single_eq_same, add_zero]
        · rw [Pi.single_eq_of_ne h, add_zero] }
  have hφ (x : X.M) (b : ℕ) : φ.f x b = single 0 (ε.f x) b := rfl
  refine ⟨φ, ?_⟩
  intro k U hU V hV hUd hUV
  obtain ⟨A, hA⟩ := hbd k
  have key (A : ℕ) : ∀ V ∈ S.tot.H k, φ.f U = S.tot.d V → (∀ a, A < a → V a = 0) →
      ∃ x ∈ X.H k, ∃ y ∈ S.tot.H (k - 1), X.d x = U ∧ φ.f x = V + S.tot.d y := by
    induction A with
    | zero =>
      intro V hV hUV hA
      have h1 : S.h 0 (V 0) = 0 := by
        have h2 := congrFun hUV 1
        rw [tot_d_succ, hA 1 Nat.zero_lt_one, map_zero, zero_add, hφ,
          Pi.single_eq_of_ne Nat.one_ne_zero] at h2
        exact h2.symm
      obtain ⟨x, hx, hxV⟩ := h0 k (V 0) (by simpa using hV 0) h1
      refine ⟨x, hx, 0, zero_mem _, ?_, ?_⟩
      · rw [← sub_eq_zero]
        apply hinj
        have h2 := congrFun hUV 0
        rw [tot_d_zero, hφ, Pi.single_eq_same] at h2
        rw [map_sub, ε.f_d, hxV, h2, sub_self]
      · rw [map_zero, add_zero]
        funext b
        rw [hφ]
        cases b with
        | zero => rw [Pi.single_eq_same, hxV]
        | succ b => rw [Pi.single_eq_of_ne (Nat.succ_ne_zero b), hA _ (Nat.succ_pos b)]
    | succ A ih =>
      intro V hV hUV hA
      have h1 : S.h (A + 1) (V (A + 1)) = 0 := by
        have h2 := congrFun hUV (A + 2)
        rw [tot_d_succ, hA (A + 2) (by omega), map_zero, zero_add, hφ,
          Pi.single_eq_of_ne (by omega)] at h2
        exact h2.symm
      obtain ⟨w, hw, hwV⟩ := hs A _ (V (A + 1)) (hV (A + 1)) h1
      let W : S.tot.M := single A w
      have hW : W ∈ S.tot.H (k - 1) := single_mem (by
        have h2 : k - 1 - (A : ℤ) = k - ((A + 1 : ℕ) : ℤ) := by push_cast; ring
        rwa [h2])
      have hWA (b : ℕ) : S.tot.d W b = single A ((S.col A).d w) b + single (A + 1) (S.h A w) b :=
        tot_d_single A w b
      have hW' : S.tot.d W ∈ S.tot.H k := by
        have h2 := S.tot.d_mem _ _ hW
        rwa [sub_add_cancel] at h2
      obtain ⟨x, hx, y, hy, h2, h3⟩ := ih (V - S.tot.d W) (sub_mem hV hW')
        (by rw [map_sub, S.tot.d_d, sub_zero]; exact hUV) (fun a ha => by
          change V a - S.tot.d W a = 0
          rw [hWA, Pi.single_eq_of_ne (by omega), zero_add]
          by_cases h : a = A + 1
          · subst h
            rw [Pi.single_eq_same, hwV, sub_self]
          · rw [Pi.single_eq_of_ne h, sub_zero]
            exact hA a (by omega))
      refine ⟨x, hx, y - W, sub_mem hy hW, h2, ?_⟩
      rw [h3, map_sub]
      abel
  exact key A V hV hUV fun a ha => hA a ha _ (hV a)

/-- **Exact kernel.** Suppose `π : S → T` has a degree-preserving set-theoretic section on every
column. If its kernel rows are exact and each total degree of `S` vanishes in sufficiently late
columns, then `π` induces a quasi-isomorphism of total complexes. -/
theorem qi_project (F : Map S T) (σ : ∀ a, (T.col a).M → (S.col a).M)
    (hσ : ∀ a k, ∀ y ∈ (T.col a).H k, σ a y ∈ (S.col a).H k) (hFσ : ∀ a y, (F.φ a).f (σ a y) = y)
    (hinj : ∀ x, (F.φ 0).f x = 0 → S.h 0 x = 0 → x = 0)
    (hs : ∀ a k, ∀ y ∈ (S.col (a + 1)).H k, (F.φ (a + 1)).f y = 0 → S.h (a + 1) y = 0 →
      ∃ x ∈ (S.col a).H k, (F.φ a).f x = 0 ∧ S.h a x = y)
    (hbd : ∀ k, ∃ A : ℕ, ∀ a : ℕ, A < a → ∀ x ∈ (S.col a).H (k - a), x = 0) : F.tot.QI := by
  intro k U hU V hV hUd hUV
  let X : S.tot.M := fun a => σ a (V a)
  have hX : X ∈ S.tot.H k := fun a => hσ a _ _ (hV a)
  have hFX : F.tot.f X = V := funext fun a => hFσ a _
  have key (A : ℕ) : ∀ U ∈ S.tot.H (k + 1), S.tot.d U = 0 → F.tot.f U = 0 →
      (∀ a, A < a + 1 → U a = 0) → ∃ x ∈ S.tot.H k, S.tot.d x = U ∧ F.tot.f x = 0 := by
    induction A with
    | zero =>
      intro U _ _ _ hA
      refine ⟨0, zero_mem _, ?_, map_zero _⟩
      rw [map_zero]
      exact funext fun a => (hA a (Nat.succ_pos a)).symm
    | succ A ih =>
      intro U hU hUd hFU hA
      have hker : S.h A (U A) = 0 := by
        have h2 := congrFun hUd (A + 1)
        rw [tot_d_succ, hA (A + 1) (by omega), map_zero, zero_add] at h2
        exact h2
      have hFUA : (F.φ A).f (U A) = 0 := congrFun hFU A
      cases A with
      | zero =>
        have h0 : U 0 = 0 := hinj _ hFUA hker
        exact ih U hU hUd hFU fun a _ => by
          cases a with
          | zero => exact h0
          | succ a => exact hA _ (by omega)
      | succ A =>
        obtain ⟨w, hw, hFw, hwU⟩ := hs A _ (U (A + 1)) (hU (A + 1)) hFUA hker
        let W : S.tot.M := single A w
        have hW : W ∈ S.tot.H k := single_mem (by
          have h2 : k - (A : ℤ) = k + 1 - ((A + 1 : ℕ) : ℤ) := by push_cast; ring
          rwa [h2])
        have hWA (b : ℕ) : S.tot.d W b = single A ((S.col A).d w) b + single (A + 1) (S.h A w) b :=
          tot_d_single A w b
        have hFW : F.tot.f W = 0 := by
          funext b
          change (F.φ b).f (single A w b) = 0
          by_cases h : b = A
          · subst h
            rw [Pi.single_eq_same, hFw]
          · rw [Pi.single_eq_of_ne h, map_zero]
        obtain ⟨x, hx, h2, h3⟩ := ih (U - S.tot.d W) (sub_mem hU (S.tot.d_mem _ _ hW))
          (by rw [map_sub, S.tot.d_d, sub_zero]; exact hUd)
          (by rw [map_sub, F.tot.f_d, hFW, map_zero, sub_zero]; exact hFU) (fun a ha => by
            change U a - S.tot.d W a = 0
            rw [hWA, Pi.single_eq_of_ne (by omega), zero_add]
            by_cases h : a = A + 1
            · subst h
              rw [Pi.single_eq_same, hwU, sub_self]
            · rw [Pi.single_eq_of_ne h, sub_zero]
              exact hA a (by omega))
        refine ⟨x + W, add_mem hx hW, ?_, ?_⟩
        · rw [map_add, h2]
          abel
        · rw [map_add, h3, hFW, add_zero]
  obtain ⟨A, hA⟩ := hbd (k + 1)
  obtain ⟨x, hx, h1, h2⟩ := key (A + 1) (U - S.tot.d X) (sub_mem hU (S.tot.d_mem _ _ hX))
    (by rw [map_sub, S.tot.d_d, sub_zero, hUd])
    (by rw [map_sub, F.tot.f_d, hFX, hUV, sub_self])
    (fun a ha => hA a (by omega) _ (sub_mem hU (S.tot.d_mem _ _ hX) a))
  refine ⟨x + X, add_mem hx hX, 0, zero_mem _, ?_, ?_⟩
  · rw [map_add, h1]
    abel
  · rw [map_add, h2, hFX, map_zero, add_zero, zero_add]

end Seq

end Gdg

end MathlibExt.CrystallineComparison.Internal

end
