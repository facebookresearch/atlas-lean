/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerContinuousDegreeTwo
public import MathlibExt.AlgebraicGeometry.BrauerCorestriction
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Continuous transfer on homogeneous two-cocycles

For a field extension `L/K` with `L` perfect, fix a `K`-embedding of `L` into the separable
closure of `K`, a finite field pair for this embedding and an enumeration of the left cosets
of its fixing subgroup. Transferring any continuous two-cocycle over `L` along two sections
gives the same Brauer class over `K`. A vertex word using both sections gives a continuous
equivariant one-cochain whose boundary is the difference of the transferred cocycles.
-/

open Field

namespace AlgebraicGeometry.BrauerCorestriction

open BrauerCoefficients

noncomputable section

variable {K L : Type} [Field K] [Field L] [Algebra K L] {σ : L →ₐ[K] SeparableClosure K}
  (P : FiniteFieldPair K L σ)

local notation "G" => absoluteGaloisGroup K
local notation "H" => absoluteGaloisGroup L
local notation "U" => fixingSubgroup K L σ
local notation "Q" => (G ⧸ U)

variable (t s : {t : (absoluteGaloisGroup K ⧸ fixingSubgroup K L σ) → absoluteGaloisGroup K //
  ∀ u, (QuotientGroup.mk (t u) : (absoluteGaloisGroup K ⧸ fixingSubgroup K L σ)) = u})

/-- The left and right representatives can come from different sections. -/
private def vertex (u : Q) (g : G) : H :=
  P.galois.symm ⟨(t.val u)⁻¹ * g * s.val (g⁻¹ • u), by
    rw [mul_assoc, ← QuotientGroup.eq, ← smul_eq_mul, ← MulAction.Quotient.smul_mk,
      s.property, smul_inv_smul, t.property]⟩

/-- The mixed-section form of `transversalWord_mul`. -/
private lemma vertex_mul (u : Q) (a g : G) :
    vertex P t s u (a * g) = vertex P t t u a * vertex P t s (a⁻¹ • u) g := by
  unfold vertex
  rw [← map_mul]
  apply congrArg P.galois.symm
  apply Subtype.ext
  have h := (transversalWord_mul U t.val u a g).symm
  simp only [transversalWord, Subgroup.coe_mul, mul_inv_rev, mul_smul] at h ⊢
  rw [← mul_assoc _ (_ * g)] at h ⊢
  exact congrArg (· * s.val (g⁻¹ • a⁻¹ • u)) (mul_right_cancel h)

private lemma continuous_vertex (u : Q) : Continuous (vertex P t s u) := by
  have := QuotientGroup.discreteTopology P.open_subgroup
  have hs : Continuous s.val := continuous_of_discreteTopology
  exact P.galois.symm.continuous.comp
    (((continuous_const.mul continuous_id).mul
      (hs.comp (continuous_inv.smul continuous_const))).subtype_mk _)

private lemma act_vertex (u : Q) (a : G) (v : SepUnits L) :
    unitAction K (t.val u) (transportUnits K L σ P (unitAction L (vertex P t s u a) v)) =
      unitAction K a (unitAction K (s.val (a⁻¹ • u)) (transportUnits K L σ P v)) := by
  have he (g : H) :
      transportUnits K L σ P (unitAction L g v) =
        unitAction K (P.galois g).val (transportUnits K L σ P v) := by
    apply Additive.toMul.injective
    apply Units.ext
    exact P.equivariant g v.toMul.val
  rw [he]
  change t.val u • ((P.galois (vertex P t s u a)).val • transportUnits K L σ P v) =
    a • (s.val (a⁻¹ • u) • transportUnits K L σ P v)
  rw [← mul_smul, ← mul_smul, vertex, P.galois.apply_symm_apply]
  congr 1
  exact (show t.val u * ((t.val u)⁻¹ * a * s.val (a⁻¹ • u)) = _ by group)

variable [ft : Fintype (absoluteGaloisGroup K ⧸ fixingSubgroup K L σ)]

/-- Sum the transported values, acting at each coset by its chosen representative. -/
private def traceSum : (Q → SepUnits L) →+ SepUnits K where
  toFun v := ∑ u, unitAction K (t.val u) (transportUnits K L σ P (v u))
  map_zero' := by simp
  map_add' v w := by simp [Finset.sum_add_distrib]

/-- Apply `continuous_finsetSum` to the transported values with discrete coefficients. -/
private lemma continuous_traceSum {X : Type} [TopologicalSpace X] {v : X → Q → SepUnits L}
    (hv : ∀ u, Continuous fun x => v x u) : Continuous fun x => traceSum P t (v x) := by
  change Continuous fun x => ∑ u, unitAction K (t.val u) (transportUnits K L σ P (v x u))
  refine continuous_finsetSum _ fun u _ => ?_
  exact (continuous_of_discreteTopology (f := fun w : SepUnits L =>
    unitAction K (t.val u) (transportUnits K L σ P w))).comp (hv u)

/-- Reindex by inverse translation using `Fintype.sum_equiv`. -/
private lemma traceSum_translate (a : G) (v w : Q → SepUnits L)
    (h : ∀ u, w u = unitAction L (vertex P t t u a) (v (a⁻¹ • u))) :
    traceSum P t w = unitAction K a (traceSum P t v) := by
  change ∑ u, unitAction K (t.val u) (transportUnits K L σ P (w u)) =
    unitAction K a (∑ u, unitAction K (t.val u) (transportUnits K L σ P (v u)))
  rw [map_sum]
  apply Fintype.sum_equiv (MulAction.toPerm a⁻¹)
  intro u
  rw [h]
  exact act_vertex P t t u a _

private def face (c : TwoCocycles L) (x y z : G) (u : Q) : SepUnits L :=
  triple c (vertex P t s u x) (vertex P t s u y) (vertex P t s u z)

variable [PerfectField L]

private lemma exists_transfer (c : TwoCocycles L) :
    ∃ d : TwoCocycles K, ∀ x y z, triple d x y z = traceSum P t (face P t t c x y z) := by
  have : CompactSpace H := inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
  apply exists_triple (fun x y z => traceSum P t (face P t t c x y z))
  · apply continuous_traceSum
    intro u
    have h := continuous_vertex P t t u
    exact ((((triple c).continuous.comp (h.comp continuous_fst.fst)).eval
      (h.comp continuous_fst.snd)).eval (h.comp continuous_snd))
  · intro a x y z
    apply traceSum_translate
    intro u
    unfold face
    rw [vertex_mul, vertex_mul, vertex_mul, triple_translate]
  · intro x y z w
    rw [← map_sub, ← map_add, ← map_sub]
    convert map_zero (traceSum P t) using 2
    funext u
    exact triple_cocycle c _ _ _ _

/-- For a field extension `L/K` with `L` perfect, a `K`-embedding `σ` of `L` into the
separable closure of `K`, a finite field pair `P` for `σ`, an enumeration of the left cosets
of the subgroup fixing `σ(L)` and a section `t`, transfer continuous two-cocycles with
separable unit coefficients from `L` to `K` by summing the homogeneous values. -/
public def transferCocycles : TwoCocycles L →+ TwoCocycles K :=
  AddMonoidHom.mk' (fun c => (exists_transfer P t c).choose) (by
    intro c d
    apply triple_ext
    intro x y z
    have hadd (v w : TwoCocycles K) :
        triple (v + w) x y z = triple v x y z + triple w x y z := by
      unfold triple
      rw [map_add]
      rfl
    rw [hadd, (exists_transfer P t (c + d)).choose_spec,
      (exists_transfer P t c).choose_spec, (exists_transfer P t d).choose_spec, ← map_add]
    apply congrArg (traceSum P t)
    funext u
    unfold face triple
    rw [map_add]
    rfl)

private lemma transfer_apply (c : TwoCocycles L) (x y z : G) :
    triple (transferCocycles P t c) x y z = traceSum P t (face P t t c x y z) :=
  (exists_transfer P t c).choose_spec x y z

/-- Over a perfect field `L`, for the finite field pair `P` of an embedding into the
separable closure of `K`, any left section `t` and coset enumeration give a transfer of
two-cocycles that sends equal Brauer classes to equal Brauer classes. -/
public lemma transfer_congr {c d : TwoCocycles L} (h : cocycleClass L c = cocycleClass L d) :
    cocycleClass K (transferCocycles P t c) = cocycleClass K (transferCocycles P t d) := by
  have : CompactSpace H := inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
  obtain ⟨b, hb⟩ := (cocycleClass_eq_iff c d).mp h
  let B : C(H, C(H, SepUnits L)) := b.val
  let f (x y : G) (u : Q) := B (vertex P t t u x) (vertex P t t u y)
  apply (cocycleClass_eq_iff _ _).mpr
  refine ⟨edge (fun x y => traceSum P t (f x y)) ?_ ?_, ?_⟩
  · apply continuous_traceSum
    intro u
    have hv := continuous_vertex P t t u
    exact (B.continuous.comp (hv.comp continuous_fst)).eval (hv.comp continuous_snd)
  · intro a x y
    apply traceSum_translate
    intro u
    unfold f
    rw [vertex_mul, vertex_mul]
    exact edge_translate b _ _ _
  · intro x y z
    change _ = traceSum P t (f y z) - traceSum P t (f x z) + traceSum P t (f x y)
    rw [transfer_apply, transfer_apply, ← map_sub, ← map_sub, ← map_add]
    apply congrArg (traceSum P t)
    funext u
    exact hb _ _ _

omit [PerfectField L] in
/-- Add the three four-term identities with signs given by the prism orientation. -/
private lemma prism (c : TwoCocycles L) (a b d x y z : H) :
    triple c x y z - triple c a b d =
      (triple c b y z - triple c b d z) - (triple c a x z - triple c a d z) +
      (triple c a x y - triple c a b y) := by
  have h := triple_cocycle c a x y z
  have j := triple_cocycle c a b y z
  have k := triple_cocycle c a b d z
  have e := congrArg₂ (· + ·) (congrArg₂ (· - ·) h j) k
  rw [sub_self, add_zero] at e
  rw [← sub_eq_zero]
  refine Eq.trans ?_ e
  abel

omit [PerfectField L] in
/-- Express the second transfer using the first representatives and mixed vertices. -/
private lemma change_section (c : TwoCocycles L) (x y z : G) :
    traceSum P s (face P s s c x y z) = traceSum P t (face P t s c x y z) := by
  have h (u : Q) (g : G) : vertex P t s u g = vertex P t s u 1 * vertex P s s u g := by
    unfold vertex
    rw [← map_mul]
    apply congrArg P.galois.symm
    apply Subtype.ext
    simp only [Subgroup.coe_mul, inv_one, one_smul]
    group
  apply Finset.sum_congr rfl
  intro u _
  unfold face
  rw [h u x, h u y, h u z, triple_translate, act_vertex, inv_one, one_smul]
  rfl

/-- For the finite field pair `P` of a `K`-embedding of a perfect field `L` into the
separable closure of `K` and an enumeration of the cosets,
the Brauer class of the transfer of any continuous two-cocycle is independent
of the left section. -/
public lemma transfer_independent (c : TwoCocycles L) :
    cocycleClass K (transferCocycles P s c) = cocycleClass K (transferCocycles P t c) := by
  have : CompactSpace H := inferInstanceAs (CompactSpace Gal(AlgebraicClosure L/L))
  let f (x y : G) (u : Q) :=
    triple c (vertex P t t u x) (vertex P t s u x) (vertex P t s u y) -
      triple c (vertex P t t u x) (vertex P t t u y) (vertex P t s u y)
  apply (cocycleClass_eq_iff _ _).mpr
  refine ⟨edge (fun x y => traceSum P t (f x y)) ?_ ?_, ?_⟩
  · apply continuous_traceSum
    intro u
    have ha := continuous_vertex P t t u
    have hb := continuous_vertex P t s u
    have h : Continuous fun p : G × G => triple c (vertex P t t u p.1) :=
      (triple c).continuous.comp (ha.comp continuous_fst)
    exact ((h.eval (hb.comp continuous_fst)).eval (hb.comp continuous_snd)).sub
      ((h.eval (ha.comp continuous_snd)).eval (hb.comp continuous_snd))
  · intro a x y
    apply traceSum_translate
    intro u
    simp only [f, vertex_mul, triple_translate, map_sub]
  · intro x y z
    change _ = traceSum P t (f y z) - traceSum P t (f x z) + traceSum P t (f x y)
    rw [transfer_apply, transfer_apply, change_section P t s, ← map_sub, ← map_sub, ← map_add]
    apply congrArg (traceSum P t)
    funext u
    exact prism c _ _ _ _ _ _

omit [PerfectField L] [Fintype (absoluteGaloisGroup K ⧸ fixingSubgroup K L σ)] in
private lemma vertex_one (u : Q) : vertex P t t u 1 = 1 := by
  unfold vertex
  rw [← map_one P.galois.symm]
  apply congrArg P.galois.symm
  apply Subtype.ext
  simp

/-- For the finite field pair `P` of a `K`-embedding of a perfect field `L` into the
separable closure of `K`, any coset enumeration and
left section `t`, and any continuous two-cocycle, evaluating the transferred cocycle at
`(1, g, g * h)` gives `transferValue`, with the second word indexed by `g⁻¹ • u`. -/
public lemma transfer_value (c : TwoCocycles L) (g h : G) :
    inhomogeneousValue K (transferCocycles P t c) g h =
      transferValue K L σ P t.val t.property c g h := by
  change triple (transferCocycles P t c) 1 g (g * h) = _
  rw [transfer_apply]
  unfold transferValue
  have hf := P.finite_cosets
  rw [show ft = Fintype.ofFinite Q from Subsingleton.elim _ _]
  apply Finset.sum_congr rfl
  intro u _
  unfold face
  rw [vertex_one, vertex_mul]
  rfl

end
end AlgebraicGeometry.BrauerCorestriction
