/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.AffinePoleClearing

/-!
# Consecutive pole orders at the boundary of an affine open

At each boundary point choose a function with the largest pole there among
a finite collection of affine functions. Their pole orders give the rates
at which the bounds decrease. Separators provide representatives of each
order within a single step. Clearing all representatives with one denominator
shifts the starting bound at each point by the order of that denominator.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TopologicalSpace IsLocalRing
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.RationalFunctionModules

noncomputable section

namespace MathlibExt.AlgebraicGeometry.CurvePrincipalParts

universe u

variable {k : Type u} [Field k] {C : Over (Spec (.of k))} [IsProper C.hom]
  [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]
  {U : C.left.Opens} [Nonempty U]

private theorem boundary_pole (hU : IsAffineOpen U) (x : Point C) (hx : x.val ∉ U) :
    ∃ a : Γ(C.left, U), Scheme.ord (C.left.germToFunctionField U a) x.val < 0 := by
  by_contra! h
  let R := C.left.presheaf.stalk x.val
  let φ := C.left.presheaf.stalkSpecializes
    ((genericPoint_spec C.left).specializes (show x.val ∈ Set.univ from trivial))
  have hin : Function.Injective φ.hom := IsFractionRing.injective R C.left.functionField
  let e := RingEquiv.ofLeftInverse (f := φ.hom) (Function.leftInverse_invFun hin)
  let j := C.left.germToFunctionField U
  have hj (a : Γ(C.left, U)) : j.hom a ∈ φ.hom.range :=
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mpr (h a)
  let b : Γ(C.left, U) ⟶ R :=
    CommRingCat.ofHom (e.symm.toRingHom.comp (j.hom.codRestrict φ.hom.range hj))
  have he : b ≫ φ = j := by
    ext a
    exact congrArg Subtype.val (e.apply_symm_apply (j.hom.codRestrict φ.hom.range hj a))
  have : IsDominant (Spec.map φ) := by
    constructor
    apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.hom).mpr
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hin]
    exact bot_le
  let f := Spec.map b ≫ hU.fromSpec
  have heq : Spec.map φ ≫ f = Spec.map φ ≫ C.left.fromSpecStalk x.val := by
    unfold f
    rw [← Category.assoc, ← Spec.map_comp, he, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact hU.fromSpecStalk_eq_fromSpecStalk (genericPoint_mem U)
  have hf : f = C.left.fromSpecStalk x.val :=
    ext_of_isDominant_of_isSeparated C.hom
      (ext_of_isDominant (Spec.map φ) (by rw [← Category.assoc, heq, Category.assoc]))
      (Spec.map φ) heq
  apply hx
  change x.val ∈ (U : Set C.left)
  rw [← hU.range_fromSpec]
  exact ⟨Spec.map b (closedPoint R), (congrArg (fun g => g (closedPoint R)) hf).trans
    Scheme.fromSpecStalk_closedPoint⟩

variable [IsAlgClosed k]

private theorem separate_finite {S : Set (Point C)} (hs : S.Finite) (x : Point C) (hx : x ∈ S)
    (y : Point C) (_hy : y ∈ S) (hne : y ≠ x) :
    ∃ r : C.left.functionField, r ≠ 0 ∧ Scheme.ord r x.val = 0 ∧ 1 ≤ Scheme.ord r y.val ∧
      ∀ z ∈ S, 0 ≤ Scheme.ord r z.val := by
  let V : C.left.Opens := ⟨_, (point_closed y).isOpen_compl⟩
  have hxv : x.val ∈ V := fun e => hne (Subtype.ext (Set.mem_singleton_iff.mp e).symm)
  obtain ⟨_, ⟨W, hw, rfl⟩, hxw, hwv⟩ :=
    C.left.isBasis_affineOpens.exists_subset_of_mem_open hxv V.isOpen
  let : Nonempty W := ⟨⟨_, hxw⟩⟩
  obtain ⟨a, ha⟩ := boundary_pole hw y (fun h => hwv h rfl)
  let g := C.left.germToFunctionField W a
  let bad (z : Point C) := {c : k | g + algebraMap k C.left.functionField c ∈ lattice z 1}
  have hf (z : Point C) : (bad z).Finite := by
    apply Set.Subsingleton.finite
    intro c hc d hd
    have h := (lattice z 1).sub_mem hc hd
    rw [add_sub_add_left_eq_sub, ← map_sub, mem_lattice, ord_scalar] at h
    exact sub_eq_zero.mp ((map_eq_zero_iff _ (algebraMap k C.left.functionField).injective).mp
      (h.resolve_right (by decide)))
  obtain ⟨c, hc⟩ := (hs.biUnion (fun z _ => hf z)).exists_notMem
  let t := g + algebraMap k C.left.functionField c
  have ht (z) (hz : z ∈ S) : t ∉ lattice z 1 :=
    fun e => hc (Set.mem_iUnion₂.mpr ⟨z, hz, e⟩)
  have ht0 : t ≠ 0 := fun e => ht x hx (e.symm ▸ (lattice x 1).zero_mem)
  have le (z) (hz : z ∈ S) : Scheme.ord t z.val ≤ 0 :=
    Int.lt_add_one_iff.mp (lt_of_not_ge fun e => ht z hz (mem_lattice.mpr (.inr e)))
  refine ⟨t⁻¹, inv_ne_zero ht0, ?_, ?_, fun z hz => by
    rw [Scheme.ord_inv]
    exact neg_nonneg.mpr (le z hz)⟩
  · rw [Scheme.ord_inv, neg_eq_zero]
    have hl := Scheme.ord_add (x := x.val) ht0
    rw [ord_scalar] at hl
    exact le_antisymm (le x hx) ((le_min (regular_order x hxw a) le_rfl).trans hl)
  · rw [Scheme.ord_inv]
    by_contra! e
    have h : t ∈ lattice y 0 := mem_lattice.mpr (.inr (by omega))
    have h' := (lattice y 0).sub_mem h (show algebraMap k C.left.functionField c ∈ lattice y 0 from
      mem_lattice.mpr (.inr (ord_scalar y c).ge))
    unfold t at h'
    rw [add_sub_cancel_right, mem_lattice] at h'
    rcases h' with h' | h'
    · change Scheme.ord g y.val < 0 at ha
      simp [h'] at ha
    exact ha.not_ge h'

omit [IsAlgClosed k] in
private theorem pole_rates (hU : IsAffineOpen U) (S : Set (Point C)) (hs : S.Finite)
    (hout : ∀ x ∈ S, x.val ∉ U) :
    ∃ (t : S → Γ(C.left, U)) (e : S → ℕ), ∀ x,
      0 < e x ∧ Scheme.ord (C.left.germToFunctionField U (t x)) x.val.val = -(e x : ℤ) ∧
      ∀ y : S, -(e y : ℤ) ≤ Scheme.ord (C.left.germToFunctionField U (t x)) y.val.val := by
  have : Finite S := hs
  choose f hf using fun x : S => boundary_pole hU x.val (hout x x.property)
  have aux (x : S) := Set.exists_min_image Set.univ
    (fun y : S => Scheme.ord (C.left.germToFunctionField U (f y)) x.val.val)
    Set.finite_univ ⟨x, trivial⟩
  choose i _ hi using aux
  let t (x : S) := f (i x)
  let w (x : S) := Scheme.ord (C.left.germToFunctionField U (t x)) x.val.val
  have hneg (x : S) : w x < 0 := lt_of_le_of_lt (hi x x trivial) (hf x)
  refine ⟨t, fun x => (-w x).toNat, fun x => ⟨?_, ?_, ?_⟩⟩
  · change 0 < (-w x).toNat
    have := hneg x
    omega
  · change w x = -((-w x).toNat : ℤ)
    have := hneg x
    omega
  intro y
  change -((-w y).toNat : ℤ) ≤ _
  have hy : w y ≤ Scheme.ord (C.left.germToFunctionField U (t x)) y.val.val := hi y (i x) trivial
  have := hneg y
  omega

omit [IsProper C.hom] [SmoothOfRelativeDimension 1 C.hom] [IsAlgClosed k] in
private theorem denominator (hU : IsAffineOpen U) {ι : Type u} [Finite ι]
    (b : ι → C.left.functionField) :
    ∃ a : C.left.functionField, a ≠ 0 ∧ ∀ i, ∃ f : Γ(C.left, U),
      C.left.germToFunctionField U f = a * b i := by
  have := functionField_isFractionRing_of_isAffineOpen C.left U hU
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors Γ(C.left, U)) b
  refine ⟨_, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (K := C.left.functionField) a.property, fun i => ?_⟩
  exact ha i

private theorem columns_on (hU : IsAffineOpen U) (S : Set (Point C)) (hs : S.Finite)
    (hout : ∀ x ∈ S, x.val ∉ U) :
    ∃ (c : S → ℤ) (e : S → ℕ), (∀ x, 0 < e x) ∧
      ∀ (m : ℕ) (x : S) (j : Fin (e x)), ∃ q : Γ(C.left, U),
        let z := C.left.germToFunctionField U q
        z ≠ 0 ∧ Scheme.ord z x.val.val = c x - (m + 1 : ℤ) * e x + j.val ∧
          ∀ y : S, y ≠ x → c y - (m : ℤ) * e y ≤ Scheme.ord z y.val.val := by
  have : Finite S := hs
  obtain ⟨t, e, he⟩ := pole_rates hU S hs hout
  obtain ⟨E, hE⟩ := Finite.exists_le e
  have aux (p : Σ x : S, Fin (e x)) :=
    prescribed_order S p.1.val (separate_finite hs p.1.val p.1.property) p.2.val
      (fun _ => (E : ℤ)) (hs.subset fun _ h => h.1)
  choose b hb ho hb' using aux
  obtain ⟨a, ha, qa⟩ := denominator hU b
  refine ⟨fun x => Scheme.ord a x.val.val, e, fun x => (he x).1, fun m x j => ?_⟩
  let p : Σ x : S, Fin (e x) := ⟨x, j⟩
  obtain ⟨f, hf⟩ := qa p
  let r := C.left.germToFunctionField U (t x)
  have hr : r ≠ 0 := by
    intro h
    have h' : Scheme.ord r x.val.val = -(e x : ℤ) := (he x).2.1
    have := (he x).1
    rw [h, Scheme.ord_zero, Pi.zero_apply] at h'
    omega
  refine ⟨f * (t x) ^ (m + 1), ?_⟩
  simp only [map_mul, map_pow, hf]
  refine ⟨mul_ne_zero (mul_ne_zero ha (hb p)) (pow_ne_zero _ hr), ?_, fun y hy => ?_⟩
  · rw [Scheme.ord_mul (mul_ne_zero ha (hb p)) (pow_ne_zero _ hr), Scheme.ord_mul ha (hb p),
      Scheme.ord_pow, (he x).2.1, show Scheme.ord (b p) x.val.val = j.val from ho p]
    push_cast
    ring
  · rw [Scheme.ord_mul (mul_ne_zero ha (hb p)) (pow_ne_zero _ hr), Scheme.ord_mul ha (hb p),
      Scheme.ord_pow]
    have h₁ : (e y : ℤ) ≤ Scheme.ord (b p) y.val.val :=
      (Int.ofNat_le.mpr (hE y)).trans (hb' p y.val y.property fun h => hy (Subtype.ext h))
    have h₂ := mul_le_mul_of_nonneg_left ((he x).2.2 y) (Int.natCast_nonneg (m + 1))
    push_cast at *
    linarith

/-- For a nonempty affine open of a smooth proper integral curve over an algebraically
closed field there are nonincreasing integer order bounds `l m x` at nongeneric
points, zero on the open and unbounded below at each point outside. At every
step `m` and point `x`, each integer `j` with `l (m + 1) x ≤ j < l m x` is the order
at `x` of a nonzero rational function meeting the step `m` bounds at all other nongeneric points. -/
public theorem boundary_columns (hU : IsAffineOpen U) :
    ∃ l : ℕ → Point C → ℤ,
      (∀ m (x : Point C), x.val ∈ U → l m x = 0) ∧
      (∀ x, Antitone fun m => l m x) ∧
      (∀ x : Point C, x.val ∉ U → ∀ j : ℤ, ∃ m, l m x ≤ j) ∧
      ∀ (m : ℕ) (x : Point C) (j : ℤ), l (m + 1) x ≤ j → j < l m x →
        ∃ z : C.left.functionField, z ≠ 0 ∧ Scheme.ord z x.val = j ∧
          ∀ y, y ≠ x → l m y ≤ Scheme.ord z y.val := by
  classical
  let S := {x : Point C | x.val ∉ U}
  obtain ⟨c, e, he, h⟩ := columns_on hU S (finite_compl U) (fun _ h => h)
  let l (m : ℕ) (x : Point C) :=
    if hx : x ∈ S then c ⟨x, hx⟩ - (m : ℤ) * e ⟨x, hx⟩ else 0
  have hl (m : ℕ) (x : S) : l m x.val = c x - (m : ℤ) * e x := dite_eq_left x.property
  have hu (m) (x : Point C) (hx : x.val ∈ U) : l m x = 0 := dite_eq_right (fun h => h hx)
  refine ⟨l, hu, ?_, ?_, ?_⟩
  · intro x m n hmn
    change l n x ≤ l m x
    by_cases hx : x.val ∈ U
    · rw [hu _ x hx, hu _ x hx]
    rw [hl n ⟨x, hx⟩, hl m ⟨x, hx⟩]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hmn)
      (Int.natCast_nonneg _)) _
  · intro x hx j
    let p : S := ⟨x, hx⟩
    let m := (c p - j).toNat
    refine ⟨m, ?_⟩
    rw [hl m p]
    have hm : (m : ℤ) ≤ (m : ℤ) * e p :=
      le_mul_of_one_le_right (Int.natCast_nonneg _) (by exact_mod_cast he p)
    unfold m at *
    omega
  intro m x j hj hj'
  have hx : x ∈ S := by
    intro hx
    rw [hu _ _ hx] at hj hj'
    omega
  let p : S := ⟨x, hx⟩
  rw [hl _ p] at hj hj'
  push_cast at hj
  rw [add_mul, one_mul] at hj
  let i : Fin (e p) := ⟨(j - (c p - ((m : ℤ) * e p + e p))).toNat, by omega⟩
  obtain ⟨q, hq, eq, hq'⟩ := h m p i
  refine ⟨_, hq, eq.trans ?_, fun y hy => ?_⟩
  · rw [add_mul, one_mul]
    dsimp [i]
    omega
  by_cases h' : y.val ∈ U
  · rw [hu _ _ h']
    exact regular_order y h' q
  rw [hl m ⟨y, h'⟩]
  exact hq' ⟨y, h'⟩ (fun h => hy (congrArg Subtype.val h))

end MathlibExt.AlgebraicGeometry.CurvePrincipalParts
