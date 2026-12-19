/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialSet.MobiusSeam.Homology
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Integral and arbitrary-coefficient homology of the two-band double
-/

public noncomputable section
open CategoryTheory Limits HomologicalComplex
namespace MobiusSeam

abbrev both : Set Bool := Set.univ
abbrev oneBand (b : Bool) : Set Bool := {b}
abbrev noBand : Set Bool := ∅
abbrev L : both := ⟨false,by trivial⟩
abbrev R : both := ⟨true,by trivial⟩
abbrev just (b : Bool) : oneBand b := ⟨b,rfl⟩

variable (A : Type) [AddCommGroup A]

@[expose] def doubleMap : A →ₗ[ℤ] A := LinearMap.id + LinearMap.id
abbrev modDouble := A ⧸ (doubleMap A).range
abbrev residue := (doubleMap A).range.mkQ

def readDouble : entries A both 1 →ₗ[ℤ] A × modDouble A := AddMonoidHom.toIntLinearMap {
  toFun w := (w none + w none + w (some L) + w (some R), residue A (-w (some R)))
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp <;> abel}

private lemma two_split (u : entries A both 2) : u = Finsupp.single L (u L) +
    Finsupp.single R (u R) := by
  ext ⟨b,_⟩; cases b <;> simp [L,R]

lemma rel_pair (u : entries A both 2) : rel A both u =
    (Finsupp.single (some L) (u L + u L) - Finsupp.single none (u L)) +
      (Finsupp.single (some R) (u R + u R) - Finsupp.single none (u R)) := by
  conv_lhs => rw [two_split A u, map_add, rel_single, rel_single]

private lemma mod_zero (v : A) : residue A v = 0 ↔ ∃ a : A, a+a = v :=
  Submodule.Quotient.mk_eq_zero _

private lemma read_kernel (w : entries A both 1) : readDouble A w = 0 ↔
    w ∈ (rel A both).range := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (mod_zero A _).mp (congrArg Prod.snd h)
    have hf : w none + w none + w (some L) + w (some R) = 0 := congrArg Prod.fst h
    let u : entries A both 2 := Finsupp.single L (-w none + v) + Finsupp.single R (-v)
    refine ⟨u,?_⟩; rw [rel_pair]
    have hL : u L = -w none + v := by simp [u,L,R]
    have hR : u R = -v := by simp [u,L,R]
    rw [hL,hR]; ext i; cases i with
    | none => simp
    | some t => obtain ⟨t,-⟩ := t; cases t <;>
        simp [L,R] <;> abel_nf at hf hv ⊢ <;> grind
  · rintro ⟨u,rfl⟩; rw [rel_pair]; apply Prod.ext
    · simp [readDouble,L,R]; abel
    · apply (mod_zero A _).mpr; refine ⟨-u R,?_⟩; simp [L,R,neg_add_rev]

private lemma read_onto : Function.Surjective (readDouble A) := by
  rintro ⟨f,q⟩; obtain ⟨t,rfl⟩ := (doubleMap A).range.mkQ_surjective q
  refine ⟨Finsupp.single (some L) (f+t) + Finsupp.single (some R) (-t), ?_⟩
  apply Prod.ext <;> simp [readDouble,L,R]

def compareOne {T : Set Bool} {B : Type} [AddCommGroup B] (q : entries A T 1 →ₗ[ℤ] B)
    (hq : Function.Surjective q) (ker : ∀ w, q w = 0 ↔ w ∈ (rel A T).range) : H A T 1 ≃ₗ[ℤ] B :=
  ((edgeClass A T).quotKerEquivOfSurjective (edgeClass_onto A T)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (by ext w; exact (edgeClass_zero A T w).trans (ker w).symm)).trans
      (q.quotKerEquivOfSurjective hq))

lemma compare_read {T : Set Bool} {B : Type} [AddCommGroup B] (q : entries A T 1 →ₗ[ℤ] B)
    (hq ker) (w) : compareOne A q hq ker (edgeClass A T w) = q w := by
  unfold compareOne
  simp only [LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  exact q.quotKerEquivOfSurjective_apply_mk hq w

/-- **First homology of the Klein-bottle double in seam and core coordinates.** For an
abelian coefficient group $A$, the first homology of the two Möbius triangles glued along
their boundary is $A\oplus A/2A$. The first copy uses the first core; the quotient copy
uses the first core minus the second, with its coefficient taken modulo doubles.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed p. 151, for the integral group and
basis. The arbitrary-coefficient calculation on native simplicial chains is derived here. -/
def firstDouble : H A both 1 ≃ₗ[ℤ] A × modDouble A :=
  compareOne A (readDouble A) (read_onto A) (read_kernel A)

/-- **Seam and core coefficients of an arbitrary first homology class.** For an edge cycle
with seam coefficient $s$ and core coefficients $a,b$ in an abelian group $A$, its class on
the two-band double reads $(s+s+a+b,[-b])$ in $A\oplus A/2A$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed p. 151, for the integral basis. The
readout on arbitrary coefficients and marked edges is derived here. -/
lemma firstDouble_read (w : entries A both 1) : firstDouble A (edgeClass A both w) =
    (w none + w none + w (some L) + w (some R), residue A (-w (some R))) := compare_read ..

private def cycleRead : (rel A both).ker ≃ₗ[ℤ] (doubleMap A).ker := AddEquiv.toIntLinearEquiv {
  toFun v := ⟨v.val L,by
    have h := DFunLike.congr_fun v.property (some L); rw [rel_pair] at h
    simpa [doubleMap,L,R] using h⟩
  invFun t := ⟨Finsupp.single L t.val - Finsupp.single R t.val, by
    change rel A both (_ - _) = 0
    rw [map_sub,rel_single,rel_single]; have h : t.val+t.val = 0 := t.property; simp [h]⟩
  left_inv v := by
    have h := DFunLike.congr_fun v.property none; rw [rel_pair] at h
    apply Subtype.ext; ext ⟨b,-⟩; cases b <;> simp [L,R] at h ⊢
    abel_nf at h ⊢; grind
  right_inv t := Subtype.ext (by simp [L,R])
  map_add' _ _ := Subtype.ext rfl}

/-- **Top homology of the double with arbitrary coefficients.** The degree-two homology
of the two-band triangulation with coefficients in $A$ is the subgroup killed by doubling.
Its triangle coefficients are opposite: the first coefficient determines the whole cycle.
Thus it vanishes for integers but may be nonzero when two-torsion is present.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed p. 151, for integral vanishing. The
coefficient-dependent kernel and cycle representatives are derived here. -/
def secondDouble : H A both 2 ≃ₗ[ℤ] (doubleMap A).ker :=
  (faceClasses A both).symm.trans (cycleRead A)

/-- **Reading a top cycle on the first Möbius triangle.** With abelian coefficients $A$,
a pair of triangle coefficients whose boundary vanishes defines a class in the second
homology of the double. In the subgroup of $A$ killed by two, its coordinate is exactly the
coefficient of the first triangle.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed p. 151, for integral vanishing. The
readout on top cycles with arbitrary coefficients is derived here. -/
lemma secondDouble_read (v : (rel A both).ker) : (secondDouble A (faceClasses A both v)).val =
    v.val L := by
  change (cycleRead A ((faceClasses A both).symm _)).val = _
  rw [LinearEquiv.symm_apply_apply]; rfl

private def parity : modDouble ℤ ≃+ ZMod 2 := by
  have h : (doubleMap ℤ).range.toAddSubgroup = AddSubgroup.zmultiples (2 : ℤ) := by
    ext z; change (∃ v : ℤ, v+v=z) ↔ _
    rw [AddSubgroup.mem_zmultiples_iff]; simp [mul_two]
  exact (QuotientAddGroup.quotientAddEquivOfEq h).trans (Int.quotientZMultiplesNatEquivZMod 2)

def integralCoordinates : H ℤ both 1 ≃+ ℤ × ZMod 2 :=
  (firstDouble ℤ).toAddEquiv.trans ((AddEquiv.refl ℤ).prodCongr parity)

/-- **Integral edge classes in free and torsion coordinates.** For an integral cycle on
the two-band triangulation, let $s,a,b$ be its seam, first-core and second-core coefficients.
Its homology class has free coordinate $2s+a+b$ and torsion coordinate $-b$ modulo two.
In particular the first core minus the second has nonzero class of order two.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed p. 151, for the integral basis.
The formula on arbitrary cycles in the three-edge triangulation is derived here. -/
theorem integral_read (w : entries ℤ both 1) : integralCoordinates (edgeClass ℤ both w) =
    (2*w none + w (some L) + w (some R), ((-w (some R) : ℤ) : ZMod 2)) := by
  change ((firstDouble ℤ _).1, parity (firstDouble ℤ _).2) = _
  rw [firstDouble_read]; apply Prod.ext
  · simp [two_mul]
  · rfl

/-- **The band models have one zeroth homology generator.** The seam circle, a single
Möbius band and their two-band double each have zeroth homology equal to the coefficient
group. There is only one vertex, and every edge has zero boundary.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151, for the connected pieces.
The coefficient-group identification in their normalized complexes is derived here. -/
def zeroth (T : Set Bool) : H A T 0 ≃ₗ[ℤ] A := by
  let C := chains A T
  have := C.isIso_homologyπ 1 0 (ChainComplex.prev ℕ 0) (d_one A T)
  exact ((asIso (C.homologyπ 0)).symm ≪≫ asIso (C.iCycles 0)).toLinearEquiv.trans
    ((coords A T 0).trans (Finsupp.uniqueLinearEquiv ℤ A ()))

/-- **Integral homology of the two Möbius bands glued along their boundary.** The
simplicial double has first integral homology isomorphic to the sum of an infinite cyclic
group and a cyclic group of order two. Its second and all higher integral homology groups
vanish. These are the homology groups of the simplicial chain functor, before normalization.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.47, printed pp. 150–151. The marked simplicial
realization of the computation is derived here. -/
theorem integral_groups :
    Nonempty (↥((K both).homology (C := ModuleCat ℤ) (coeff ℤ) 1) ≃+ ℤ × ZMod 2) ∧
    ∀ n : ℕ, IsZero ((K both).homology (coeff ℤ) (n+2)) := by
  let e n := ((K both).homotopyEquivNormalizedChainComplex (coeff ℤ)).toHomologyIso n
  refine ⟨⟨(e 1).toLinearEquiv.toAddEquiv.trans integralCoordinates⟩,?_⟩
  intro n; cases n with
  | zero =>
    apply IsZero.of_iso _ (e 2)
    apply ModuleCat.isZero_iff_subsingleton.mpr; refine ⟨fun x y => (secondDouble ℤ).injective ?_⟩
    have kill (z : (doubleMap ℤ).ker) : z.val = 0 := by
      have h : z.val + z.val = 0 := z.property; omega
    exact Subtype.ext ((kill _).trans (kill _).symm)
  | succ n => exact (homology_above ℤ both n).of_iso (e _)

end MobiusSeam
