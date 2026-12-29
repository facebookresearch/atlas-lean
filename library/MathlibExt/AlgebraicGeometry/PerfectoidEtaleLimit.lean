/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidEtaleNeighborhoods
import MathlibExt.AlgebraicGeometry.PerfectoidClopenParts
import MathlibExt.AlgebraicGeometry.PerfectoidCompletionPair
import MathlibExt.AlgebraicGeometry.PerfectoidFieldPairs
import MathlibExt.AlgebraicGeometry.PerfectoidSpaFunctions

/-!
# Limits of étale neighbourhoods

For a small cofiltered system of étale neighbourhoods in which integrality on the source
holds after refinement, the completed union of their images gives a pro-étale factorization.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

open CategoryTheory
open AffinePerfectoidVSite MathlibExt.RingTheory.CompleteHuberPairModels PerfectoidSiteComparison

variable {p : ℕ} [Fact p.Prime]

private theorem ProEtalePresentation.isProEtale {T P : Affine p} {f : T ⟶ P}
    (h : ProEtalePresentation p f) : IsProEtale p f := fun x ↦
  ⟨⟨RationalModel.self T, ⟨x, rfl⟩, RationalModel.self P, f, rfl, h⟩⟩

variable {Q P : Affine p} {g : Q ⟶ P}

namespace EtaleSystem

variable {J : Type} (V : J → EtaleNbhd g)

/-- The parameter of the base on an étale neighbourhood. -/
def unit (W : EtaleNbhd g) : W.space.ringˣ := Units.map W.toBase.hom.toMonoidHom P.parameter

private theorem unit_nilpotent (W : EtaleNbhd g) :
    IsTopologicallyNilpotent (unit W : W.space.ring) :=
  P.parameter_nilpotent.map W.toBase.continuous

private theorem hom_unit {W U : EtaleNbhd g} (c : U ⟶ W) :
    Units.map c.hom.hom.toMonoidHom (unit W) = unit U :=
  Units.ext (congrArg (fun k : U.space ⟶ P ↦ k.hom P.parameter) c.base)

private theorem point_hom {W U : EtaleNbhd g} (c : U ⟶ W) (b : W.space.ring) :
    U.point.hom (c.hom.hom b) = W.point.hom b :=
  congrArg (fun k : Q ⟶ W.space ↦ k.hom b) c.point

variable [IsCofiltered (InducedCategory (EtaleNbhd g) V)]

private theorem exists_le (i j : J) : ∃ k, Nonempty (V k ⟶ V i) ∧ Nonempty (V k ⟶ V j) :=
  ⟨IsCofiltered.min (C := InducedCategory (EtaleNbhd g) V) i j,
    ⟨(IsCofiltered.minToLeft (C := InducedCategory (EtaleNbhd g) V) i j).hom⟩,
    ⟨(IsCofiltered.minToRight (C := InducedCategory (EtaleNbhd g) V) i j).hom⟩⟩

/-- The functions on `Q` coming from the system. -/
def ring : Subring Q.ring where
  carrier := {x | ∃ (i : J) (b : (V i).space.ring), (V i).point.hom b = x}
  zero_mem' := by
    obtain ⟨i⟩ := IsCofiltered.nonempty (C := InducedCategory (EtaleNbhd g) V)
    exact ⟨i, 0, map_zero _⟩
  one_mem' := by
    obtain ⟨i⟩ := IsCofiltered.nonempty (C := InducedCategory (EtaleNbhd g) V)
    exact ⟨i, 1, map_one _⟩
  neg_mem' := by
    rintro _ ⟨i, b, rfl⟩
    exact ⟨i, -b, map_neg _ _⟩
  add_mem' := by
    rintro _ _ ⟨i, b, rfl⟩ ⟨j, c, rfl⟩
    obtain ⟨k, ⟨u⟩, ⟨v⟩⟩ := exists_le V i j
    exact ⟨k, u.hom.hom b + v.hom.hom c, by rw [map_add, point_hom, point_hom]⟩
  mul_mem' := by
    rintro _ _ ⟨i, b, rfl⟩ ⟨j, c, rfl⟩
    obtain ⟨k, ⟨u⟩, ⟨v⟩⟩ := exists_le V i j
    exact ⟨k, u.hom.hom b * v.hom.hom c, by rw [map_mul, point_hom, point_hom]⟩

/-- The map from the functions of one neighbourhood. -/
def of (i : J) : (V i).space.ring →+* ring V :=
  (V i).point.hom.codRestrict _ fun b ↦ ⟨i, b, rfl⟩

private theorem of_hom {i k : J} (c : V k ⟶ V i) (b : (V i).space.ring) :
    of V k (c.hom.hom b) = of V i b := Subtype.ext (point_hom c b)

private theorem exists_of (x : ring V) : ∃ i b, of V i b = x := by
  obtain ⟨_, i, b, rfl⟩ := x
  exact ⟨i, b, rfl⟩

private theorem exists_of₂ (x y : ring V) : ∃ i b c, of V i b = x ∧ of V i c = y := by
  obtain ⟨i, b, rfl⟩ := exists_of V x
  obtain ⟨j, c, rfl⟩ := exists_of V y
  obtain ⟨k, ⟨u⟩, ⟨v⟩⟩ := exists_le V i j
  exact ⟨k, _, _, of_hom V u b, of_hom V v c⟩

private theorem exists_of₃ (x y z : ring V) :
    ∃ i b c d, of V i b = x ∧ of V i c = y ∧ of V i d = z := by
  obtain ⟨i, b, c, rfl, rfl⟩ := exists_of₂ V x y
  obtain ⟨j, d, rfl⟩ := exists_of V z
  obtain ⟨k, ⟨u⟩, ⟨v⟩⟩ := exists_le V i j
  exact ⟨k, _, _, _, of_hom V u b, of_hom V u c, of_hom V v d⟩

variable (h : ∀ (i : J) (a : (V i).space.ring), (V i).point.hom a ∈ Q.plus →
  ∃ (k : J) (c : V k ⟶ V i), c.hom.hom a ∈ (V k).space.plus)

include h in
-- A function vanishing on `Q` is arbitrarily small on a refinement.
private theorem exists_small {i : J} {a : (V i).space.ring} (ha : of V i a = 0) (n : ℕ) :
    ∃ (k : J) (c : V k ⟶ V i), (↑(unit (V k) ^ n)⁻¹ : (V k).space.ring) * c.hom.hom a ∈
      (V k).space.plus := by
  obtain ⟨k, c, hc⟩ := h i ((↑(unit (V i) ^ n)⁻¹ : (V i).space.ring) * a) (by
    rw [map_mul, show (V i).point.hom a = 0 from congrArg Subtype.val ha, mul_zero]
    exact Q.plus.zero_mem)
  refine ⟨k, c, ?_⟩
  rw [map_mul] at hc
  rwa [← hom_unit c, ← map_pow, ← map_inv]

-- The restriction of a function to a compatible family of maps out of the system.
private theorem exists_desc (C : HuberPair) (φ : ∀ i, RingMap (V i).space.toHuberPair C)
    (hφ : ∀ {i k} (c : V k ⟶ V i), (φ k).hom.comp c.hom.hom = (φ i).hom)
    (h : ∀ (i : J) (a : (V i).space.ring), (V i).point.hom a ∈ Q.plus →
      ∃ (k : J) (c : V k ⟶ V i), c.hom.hom a ∈ (V k).space.plus) :
    ∃ ψ : ring V →+* C.ring, ∀ i, ψ.comp (of V i) = (φ i).hom := by
  have hz {i : J} {a : (V i).space.ring} (ha : of V i a = 0) : (φ i).hom a = 0 := by
    refine C.eq_zero_of_forall_pow (t := Units.map (φ i).hom.toMonoidHom (unit (V i)))
      ((unit_nilpotent _).map (φ i).continuous) fun n ↦ ?_
    obtain ⟨k, c, hc⟩ := exists_small V h ha n
    have := (φ k).plus _ hc
    rw [map_mul, ← hom_unit c, ← map_pow, ← map_inv] at this
    rw [← map_pow, ← map_inv, ← hφ c]
    exact this
  have hw {i j : J} {a : (V i).space.ring} {b : (V j).space.ring} (hab : of V i a = of V j b) :
      (φ i).hom a = (φ j).hom b := by
    obtain ⟨k, ⟨u⟩, ⟨v⟩⟩ := exists_le V i j
    rw [← hφ u, ← hφ v, RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub]
    exact hz (by rw [map_sub, of_hom, of_hom, hab, sub_self])
  choose I r hr using exists_of V
  have key (i : J) (a : (V i).space.ring) : (φ _).hom (r (of V i a)) = (φ i).hom a := hw (hr _)
  let ψ : ring V →+* C.ring :=
    { toFun x := (φ (I x)).hom (r x)
      map_one' := by
        have := key (I 1) 1
        rwa [map_one, map_one] at this
      map_mul' x y := by
        obtain ⟨i, b, c, rfl, rfl⟩ := exists_of₂ V x y
        rw [key, key, ← map_mul, key, map_mul]
      map_zero' := by
        have := key (I 0) 0
        rwa [map_zero, map_zero] at this
      map_add' x y := by
        obtain ⟨i, b, c, rfl, rfl⟩ := exists_of₂ V x y
        rw [key, key, ← map_add, key, map_add] }
  exact ⟨ψ, fun i ↦ RingHom.ext fun a ↦ key i a⟩

-- A compatible family of points of the system comes from a valuation on the functions on `Q`
-- which it defines.
private theorem exists_relation (x : ∀ i, Space p (V i).space)
    (hx : ∀ {i k} (c : V k ⟶ V i), spaceMap p c.hom (x k) = x i)
    (h : ∀ (i : J) (a : (V i).space.ring), (V i).point.hom a ∈ Q.plus →
      ∃ (k : J) (c : V k ⟶ V i), c.hom.hom a ∈ (V k).space.plus) :
    ∃ v : ValuativeRel (ring V), ∀ i a b, v.vle (of V i a) (of V i b) ↔
      (x i).1.relation.vle a b := by
  have hc {i k : J} (c : V k ⟶ V i) (a b : (V i).space.ring) :
      (x k).1.relation.vle (c.hom.hom a) (c.hom.hom b) ↔ (x i).1.relation.vle a b := by
    rw [← hx c]
    rfl
  have hz {i : J} {a : (V i).space.ring} (ha : of V i a = 0) : (x i).1.relation.vle a 0 := by
    let _ := (x i).1.relation
    by_contra hn
    obtain ⟨n, hn⟩ := (unit_nilpotent (V i)).exists_pow_mem_of_mem_nhds (((x i).2.1 a).mem_nhds hn)
    refine hn ?_
    obtain ⟨k, c, hk⟩ := exists_small V h ha n
    rw [← hc c]
    have := (x k).1.relation.mul_vle_mul_left ((x k).2.2 _ hk)
      ((unit (V k) ^ n : _ˣ) : (V k).space.ring)
    rw [one_mul, mul_right_comm, Units.inv_mul, one_mul, ← hom_unit c, ← map_pow] at this
    rw [← Units.val_pow_eq_pow_val]
    exact this
  have hcongr {R : Type} [CommRing R] (r : ValuativeRel R) {a a' b b' : R} (ha : r.vle (a' - a) 0)
      (hb : r.vle (b - b') 0) (hab : r.vle a b) : r.vle a' b' := by
    have h0 (y : R) : r.vle 0 y := ValuativeRel.zero_vle y
    have h1 : r.vle b b' := by
      simpa using r.vle_add (r.vle_trans hb (h0 b')) ((r.vle_total b' b').elim id id)
    simpa using r.vle_add (r.vle_trans ha (h0 b')) (r.vle_trans hab h1)
  have hw {i j : J} {a b : (V i).space.ring} {a' b' : (V j).space.ring}
      (ha : of V i a = of V j a') (hb : of V i b = of V j b') (hab : (x i).1.relation.vle a b) :
      (x j).1.relation.vle a' b' := by
    obtain ⟨k, ⟨u⟩, ⟨v⟩⟩ := exists_le V i j
    rw [← hc v]
    refine hcongr _ (hz ?_) (hz ?_) ((hc u a b).mpr hab) <;>
      rw [map_sub, of_hom, of_hom] <;> simp [ha, hb]
  let R (a b : ring V) : Prop := ∃ i a' b', of V i a' = a ∧ of V i b' = b ∧
    (x i).1.relation.vle a' b'
  have hR (i : J) (a b : (V i).space.ring) : R (of V i a) (of V i b) ↔
      (x i).1.relation.vle a b :=
    ⟨fun ⟨j, a', b', ha, hb, hab⟩ ↦ hw ha hb hab, fun hab ↦ ⟨i, a, b, rfl, rfl, hab⟩⟩
  refine ⟨{ vle := R
            vle_total := fun a b ↦ ?_
            vle_trans := fun {a b c} ↦ ?_
            vle_add := fun {a b c} ↦ ?_
            mul_vle_mul_left := fun {a b} hab c ↦ ?_
            vle_mul_cancel := fun {a b c} ↦ ?_
            not_vle_one_zero := ?_
            vle_mul_comm := fun {a b} ↦ ?_ }, hR⟩
  · obtain ⟨i, a, b, rfl, rfl⟩ := exists_of₂ V a b
    rw [hR, hR]
    exact (x i).1.relation.vle_total a b
  · obtain ⟨i, a, b, c, rfl, rfl, rfl⟩ := exists_of₃ V a b c
    rw [hR, hR, hR]
    exact (x i).1.relation.vle_trans
  · obtain ⟨i, a, b, c, rfl, rfl, rfl⟩ := exists_of₃ V a b c
    rw [hR, hR, ← map_add, hR]
    exact (x i).1.relation.vle_add
  · obtain ⟨i, a, b, c, rfl, rfl, rfl⟩ := exists_of₃ V a b c
    rw [hR] at hab
    rw [← map_mul, ← map_mul, hR]
    exact (x i).1.relation.mul_vle_mul_left hab c
  · obtain ⟨i, a, b, c, rfl, rfl, rfl⟩ := exists_of₃ V a b c
    rw [← map_zero (of V i), hR, ← map_mul, ← map_mul, hR, hR]
    exact (x i).1.relation.vle_mul_cancel
  · obtain ⟨i⟩ := IsCofiltered.nonempty (C := InducedCategory (EtaleNbhd g) V)
    rw [← map_one (of V i), ← map_zero (of V i), hR]
    exact (x i).1.relation.not_vle_one_zero
  · obtain ⟨i, a, b, rfl, rfl⟩ := exists_of₂ V a b
    rw [← map_mul, ← map_mul, hR]
    exact (x i).1.relation.vle_mul_comm

private theorem of_unit (i : J) : (of V i (unit (V i)) : Q.ring) = g.hom P.parameter :=
  congrArg (fun k : Q ⟶ P ↦ k.hom P.parameter) (V i).fac

private theorem base_nilpotent : IsTopologicallyNilpotent (g.hom (P.parameter : P.ring)) :=
  P.parameter_nilpotent.map g.continuous

/-- The parameter of the base as a function on `Q` coming from the system. -/
def tateUnit : (ring V)ˣ :=
  let i := (IsCofiltered.nonempty (C := InducedCategory (EtaleNbhd g) V)).some
  Units.map (of V i).toMonoidHom (unit (V i))

private theorem tateUnit_val : ((tateUnit V : ring V) : Q.ring) = g.hom P.parameter := of_unit V _

/-- The functions on `Q` coming from the system, with the integral ones. -/
def tate : TateSubring (ring V) where
  plus := Q.plus.comap (ring V).subtype
  unit := tateUnit V
  unit_mem := by
    change ((tateUnit V : ring V) : Q.ring) ∈ Q.plus
    rw [tateUnit_val]
    exact Q.toHuberPair.mem_plus_of_isTopologicallyNilpotent base_nilpotent
  exists_pow_mul_mem x := by
    obtain ⟨n, hn⟩ := (Q.toHuberPair.eventually_pow_mul_mem (base_nilpotent (g := g)) x).exists
    refine ⟨n, ?_⟩
    change ((tateUnit V : ring V) : Q.ring) ^ n * x ∈ Q.plus
    rw [tateUnit_val]
    exact hn
  integral := Subring.isIntegrallyClosedIn_iff.mpr fun {_} hx ↦
    map_mem_of_isIntegral (ring V).subtype Q.plus_integral (fun _ h ↦ h) hx

private theorem tate_unit (i : J) : ((tate V).unit : ring V) = of V i (unit (V i)) :=
  Subtype.ext ((tateUnit_val V).trans (of_unit V i).symm)

private theorem tate_unit_val : (((tate V).unit : ring V) : Q.ring) = g.hom P.parameter :=
  tateUnit_val V

private theorem tate_unit_inv :
    (↑(tate V).unit⁻¹ : ring V) ∉ (tate V).plus := by
  have : Nontrivial Q.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  intro h
  have e : Units.map (ring V).subtype.toMonoidHom (tate V).unit =
      Units.map g.hom.toMonoidHom P.parameter := Units.ext (tate_unit_val V)
  apply Q.toHuberPair.inv_notMem_plus (t := Units.map g.hom.toMonoidHom P.parameter)
    base_nilpotent
  rw [← e]
  exact h

instance instCharPRing : CharP (ring V) p :=
  have : Nontrivial Q.ring := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  (CharP.charP_iff_prime_eq_zero Fact.out).mpr (Subtype.ext (by
    rw [Subring.coe_natCast, Subring.coe_zero, CharP.cast_eq_zero]))

instance instPerfectRingRing : PerfectRing (ring V) p := by
  have := Q.toHuberPair.isReduced
  have : IsReduced (ring V) := isReduced_of_injective (ring V).subtype Subtype.val_injective
  refine PerfectRing.ofSurjective _ p fun x ↦ ?_
  obtain ⟨i, b, rfl⟩ := exists_of V x
  obtain ⟨c, rfl⟩ := exists_frobenius_root (V i).space b
  exact ⟨of V i c, by rw [frobenius_def, ← map_pow]⟩

/-- The diagram of affine perfectoids underlying the system. -/
def diagram : InducedCategory (EtaleNbhd g) V ⥤ Affine p where
  obj i := (V i).space
  map c := c.hom.hom

open MathlibExt.AlgebraicGeometry.AffineAdicSpectra in
-- The points of an affine perfectoid whose points are the valuations on the functions of the
-- system are the compatible families of points.
private theorem exists_points {T : Affine p} (τ : ring V →+* T.ring) (c : ∀ i, T ⟶ (V i).space)
    (hc : ∀ i, (c i).hom = τ.comp (of V i))
    (hemb : Topology.IsEmbedding fun w : Space p T ↦ comap τ w.1)
    (hT : ∀ v : ValuativeRel (ring V), (∀ a : ring V, (a : Q.ring) ∈ Q.plus → v.vle a 1) →
      (∀ b, ¬ v.vle b 0 → ∃ n : ℕ, ¬ v.vle b (((tate V).unit : ring V) ^ n)) →
      ∃ w : Space p T, comap τ w.1 = ⟨v⟩)
    (h : ∀ (i : J) (a : (V i).space.ring), (V i).point.hom a ∈ Q.plus →
      ∃ (k : J) (c : V k ⟶ V i), c.hom.hom a ∈ (V k).space.plus) :
    ∃ e : Space p T ≃ₜ CompatiblePoints p (diagram V),
      ∀ w i, (e w).val i = spaceMap p (c i) w := by
  have hcu {i k : J} (u : V k ⟶ V i) : c k ≫ u.hom = c i := by
    refine RingMap.ext _ _ (RingHom.ext fun a ↦ ?_)
    change (c k).hom (u.hom.hom a) = _
    rw [hc, hc, RingHom.comp_apply, of_hom, RingHom.comp_apply]
  let F : Space p T → CompatiblePoints p (diagram V) := fun w ↦
    ⟨fun i ↦ spaceMap p (c i) w, fun {i j} u ↦
      congrArg (fun k : T ⟶ (V j).space ↦ spaceMap p k w) (hcu u.hom)⟩
  have hF : Continuous F := (continuous_pi fun i ↦ continuous_spaceMap p (c i)).subtype_mk _
  have hrel (w : Space p T) (i : J) (a b : (V i).space.ring) :
      (spaceMap p (c i) w).1.relation.vle a b ↔ w.1.relation.vle (τ (of V i a)) (τ (of V i b)) := by
    change w.1.relation.vle ((c i).hom a) ((c i).hom b) ↔ _
    rw [hc]
    rfl
  have hind : Topology.IsInducing F := by
    refine ⟨le_antisymm hF.le_induced ?_⟩
    rw [hemb.eq_induced]
    change _ ≤ TopologicalSpace.induced _ (TopologicalSpace.generateFrom _)
    rw [induced_generateFrom_eq]
    refine le_generateFrom ?_
    rintro _ ⟨_, ⟨a, b, rfl⟩, rfl⟩
    obtain ⟨i, a, b, rfl, rfl⟩ := exists_of₂ V a b
    have h₁ : Continuous fun y : CompatiblePoints p (diagram V) ↦ y.val i :=
      (continuous_apply i).comp continuous_subtype_val
    have h₂ : IsOpen {y : Space p (V i).space | y.1 ∈ basicOpen a b} :=
      (TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, b, rfl⟩ :
        IsOpen (basicOpen a b)).preimage continuous_subtype_val
    refine isOpen_induced_iff.mpr ⟨_, h₂.preimage h₁, ?_⟩
    ext w
    change (_ ∧ ¬ _) ↔ (_ ∧ ¬ _)
    refine and_congr (hrel w i a b) (not_congr ?_)
    refine (hrel w i b 0).trans ?_
    rw [map_zero, map_zero]
    change _ ↔ w.1.relation.vle _ (τ 0)
    rw [map_zero]
  have hbij : Function.Bijective F := by
    constructor
    · intro w w' e
      apply hemb.injective
      apply Spectrum.ext
      apply ValuativeRel.ext
      funext a b
      obtain ⟨i, a, b, rfl, rfl⟩ := exists_of₂ V a b
      apply propext
      change w.1.relation.vle _ _ ↔ w'.1.relation.vle _ _
      rw [← hrel, ← hrel]
      have : spaceMap p (c i) w = spaceMap p (c i) w' := congrFun (congrArg Subtype.val e) i
      rw [this]
    · intro x
      obtain ⟨v, hv⟩ := exists_relation V x.val (fun {i k} u ↦ x.property
        (i := (k : InducedCategory (EtaleNbhd g) V)) (j := i) ⟨u⟩) h
      obtain ⟨w, hw⟩ := hT v (fun a ha ↦ by
        obtain ⟨i, a, rfl⟩ := exists_of V a
        obtain ⟨k, u, hu⟩ := h i a ha
        rw [← of_hom V u, ← map_one (of V k), hv]
        exact (x.val k).2.2 _ hu) (fun b hb ↦ by
        obtain ⟨i, b, rfl⟩ := exists_of V b
        rw [← map_zero (of V i), hv] at hb
        obtain ⟨n, hn⟩ := (unit_nilpotent (V i)).exists_pow_mem_of_mem_nhds
          (((x.val i).2.1 b).mem_nhds hb)
        refine ⟨n, ?_⟩
        rw [tate_unit V i, ← map_pow, hv]
        exact hn)
      refine ⟨w, Subtype.ext (funext fun i ↦ Subtype.ext (Spectrum.ext (ValuativeRel.ext ?_)))⟩
      funext a b
      apply propext
      refine (hrel w i a b).trans (Iff.trans ?_ (hv i a b))
      exact iff_of_eq (congrArg (fun r : Spectrum (ring V) ↦ r.relation.vle _ _) hw)
  exact ⟨(Equiv.ofBijective F hbij).toHomeomorphOfIsInducing hind, fun _ _ ↦ rfl⟩

end EtaleSystem

-- The limit of a small cofiltered system of étale neighbourhoods on which integrality spreads
-- out is a pro-étale map, through which `g` factors.
/-- A small cofiltered system `V` on which integrality spreads out (`h`) has a pro-étale limit. -/
public theorem exists_proEtale_limit {J : Type} (V : J → EtaleNbhd g)
    [IsCofiltered (InducedCategory (EtaleNbhd g) V)]
    (h : ∀ (i : J) (a : (V i).space.ring), (V i).point.hom a ∈ Q.plus →
      ∃ (k : J) (c : V k ⟶ V i), c.hom.hom a ∈ (V k).space.plus) :
    ∃ (T : Affine p) (q : Q ⟶ T) (f : T ⟶ P), q ≫ f = g ∧ IsProEtale p f ∧
      (∀ a, a ∈ T.plus ↔ q.hom a ∈ Q.plus) ∧
      (∀ i, ∃ c : T ⟶ (V i).space, q ≫ c = (V i).point) ∧
      ∀ a : T.ring, ∃ (i : J) (b : (V i).space.ring), q.hom a - (V i).point.hom b ∈ Q.plus := by
  let L := EtaleSystem.tate V
  let T : Affine p := L.perfectoid (EtaleSystem.tate_unit_inv V) p
  let τ : EtaleSystem.ring V →+* T.ring := L.toCompletion
  have hτu (i : J) : τ (EtaleSystem.of V i (EtaleSystem.unit (V i))) = T.parameter := by
    rw [← EtaleSystem.tate_unit V i]
    exact L.parameter_completion.symm
  have hτ {x} : τ x ∈ T.plus ↔ (x : Q.ring) ∈ Q.plus := L.toCompletion_mem_plus
  -- The parameter from the base maps to the parameter of the completion at every stage.
  have hc (i : J) : ∃ c : T ⟶ (V i).space, c.hom = τ.comp (EtaleSystem.of V i) := by
    have hp : ∀ a ∈ (V i).space.plus, (τ.comp (EtaleSystem.of V i)) a ∈ T.plus :=
      fun a ha ↦ hτ.mpr ((V i).point.plus a ha)
    refine ⟨⟨_, HuberPair.continuous_of_map_plus (P := (V i).space.toHuberPair)
      (Q := T.toHuberPair) _ hp (EtaleSystem.unit (V i)) ?_, hp⟩, rfl⟩
    rw [RingHom.comp_apply, hτu]
    exact T.parameter_nilpotent
  choose c hc using hc
  have hU (C : HuberPair) (ψ : EtaleSystem.ring V →+* C.ring) (h₁ : ∀ x ∈ L.plus, ψ x ∈ C.plus)
      (h₂ : IsTopologicallyNilpotent (ψ L.unit)) :
      ∃! k : RingMap T.toHuberPair C, k.hom.comp τ = ψ := L.existsUnique_ringMap C ψ h₁ h₂
  obtain ⟨e, he⟩ := EtaleSystem.exists_points V τ c hc L.isEmbedding_comap
    (fun v h₁ h₂ ↦ L.exists_space v h₁ h₂) h
  -- the map from `Q`
  obtain ⟨q, hq⟩ : ∃ q : Q ⟶ T, q.hom.comp τ = (EtaleSystem.ring V).subtype := by
    obtain ⟨q, hq, -⟩ := L.existsUnique_ringMap Q.toHuberPair (EtaleSystem.ring V).subtype
      (fun x hx ↦ hx) (by
        change IsTopologicallyNilpotent ((L.unit : EtaleSystem.ring V) : Q.ring)
        rw [EtaleSystem.tate_unit_val]
        exact EtaleSystem.base_nilpotent)
    exact ⟨q, hq⟩
  have hq' (x) : q.hom (τ x) = x := congrArg (fun k ↦ k x) hq
  have hdense (a : T.ring) (n : ℕ) : ∃ x, (↑(T.parameter ^ n)⁻¹ : T.ring) * (a - τ x) ∈ T.plus :=
    L.denseRange_toCompletion.exists_mem_open
      ((T.plus_open.preimage ((continuous_const (y := (↑(T.parameter ^ n)⁻¹ : T.ring))).mul
        (continuous_const.sub continuous_id)))) ⟨a, by
          change (↑(T.parameter ^ n)⁻¹ : T.ring) * (a - a) ∈ T.plus
          rw [sub_self, mul_zero]
          exact T.plus.zero_mem⟩
  have hcq (i : J) : q ≫ c i = (V i).point := by
    apply RingMap.ext
    ext a
    change q.hom ((c i).hom a) = _
    rw [hc]
    exact hq' _
  have hplus (a : T.ring) : a ∈ T.plus ↔ q.hom a ∈ Q.plus := by
    refine ⟨q.plus a, fun ha ↦ ?_⟩
    obtain ⟨x, hx⟩ := hdense a 0
    rw [pow_zero, inv_one, Units.val_one, one_mul] at hx
    have h2 : τ x ∈ T.plus := hτ.mpr (by
      have := Q.plus.sub_mem ha (q.plus _ hx)
      rwa [map_sub, sub_sub_cancel, hq'] at this)
    simpa using T.plus.add_mem hx h2
  have hinj := T.toHuberPair.injective_of_mem_plus_iff T.parameter_nilpotent hplus
  obtain ⟨i₀⟩ := IsCofiltered.nonempty (C := InducedCategory (EtaleNbhd g) V)
  have hcb (i : J) : c i ≫ (V i).toBase = c i₀ ≫ (V i₀).toBase := by
    apply RingMap.ext
    ext a
    apply hinj
    exact (congrArg (fun k : Q ⟶ P ↦ k.hom a) (show q ≫ c i ≫ (V i).toBase = q ≫ c i₀ ≫
      (V i₀).toBase by rw [← Category.assoc, hcq, (V i).fac, ← Category.assoc, hcq, (V i₀).fac]))
  refine ⟨T, q, c i₀ ≫ (V i₀).toBase, by rw [← Category.assoc, hcq, (V i₀).fac], ?_, hplus,
    fun i ↦ ⟨c i, hcq i⟩, fun a ↦ ?_⟩
  · refine ProEtalePresentation.isProEtale
      { index := InducedCategory (EtaleNbhd g) V
        diagram := EtaleSystem.diagram V
        base := { app i := (V i).toBase
                  naturality i k c := c.hom.base.trans (Category.comp_id _).symm }
        etale i := (V i).etale
        projection :=
          { app i := c i
            naturality i k u := ?_ }
        base_square i := hcb i
        points := e
        points_projection := he
        ring_universal := ?_ }
    · refine (Category.id_comp _).trans (RingMap.ext _ _ (RingHom.ext fun a ↦ ?_))
      apply hinj
      exact (congrArg (fun k : Q ⟶ (V k).space ↦ k.hom a) (show q ≫ c k = (q ≫ c i) ≫ u.hom.hom by
        rw [hcq, hcq, u.hom.point])).trans rfl
    · intro C φ hφ
      obtain ⟨ψ, hψ⟩ := EtaleSystem.exists_desc V C φ (fun {i k} u ↦
        hφ (i := (k : InducedCategory (EtaleNbhd g) V)) (j := i) ⟨u⟩) h
      have hψ' (i : J) (a) : ψ (EtaleSystem.of V i a) = (φ i).hom a := congrArg (· a) (hψ i)
      obtain ⟨k, hk, hk'⟩ := hU C ψ (fun x hx ↦ by
        obtain ⟨i, a, rfl⟩ := EtaleSystem.exists_of V x
        obtain ⟨j, u, hu⟩ := h i a hx
        rw [← EtaleSystem.of_hom V u, hψ']
        exact (φ j).plus _ hu) (by
        change IsTopologicallyNilpotent (ψ (EtaleSystem.tate V).unit)
        rw [EtaleSystem.tate_unit V i₀, hψ']
        exact (EtaleSystem.unit_nilpotent _).map (φ i₀).continuous)
      refine ⟨k, fun i ↦ ?_, fun k₂ hk₂ ↦ hk' k₂ (RingHom.ext fun x ↦ ?_)⟩
      · change k.hom.comp (c i).hom = _
        rw [hc, ← RingHom.comp_assoc, ← hψ]
        exact congrArg (RingHom.comp · _) hk
      · obtain ⟨i, a, rfl⟩ := EtaleSystem.exists_of V x
        rw [hψ']
        have := congrArg (· a) (hk₂ i)
        change k₂.hom ((c i).hom a) = _ at this
        rwa [hc] at this
  · obtain ⟨x, hx⟩ := hdense a 0
    obtain ⟨i, b, rfl⟩ := EtaleSystem.exists_of V x
    refine ⟨i, b, ?_⟩
    rw [pow_zero, inv_one, Units.val_one, one_mul] at hx
    have := q.plus _ hx
    rwa [map_sub, hq'] at this

end MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
