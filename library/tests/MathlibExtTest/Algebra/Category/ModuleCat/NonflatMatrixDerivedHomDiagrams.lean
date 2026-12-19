/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.HomSandwichSupport
public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientCentralizers
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ExactVanishing
public import MathlibExt.CategoryTheory.Abelian.RightDerived.Precomposition
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Nonflat matrix coefficients in actual derived Hom and target diagrams

The test module is M₂(ℤ/6), regarded as a ℤ-module. It has nonzero elements
killed by six and therefore is not flat over ℤ. Right multiplication by the
two elementary matrices gives genuinely noncommuting module endomorphisms.
Right multiplication by twice the upper elementary matrix is nonzero with
square zero. These are integer-linear maps on the actual torsion module,
not scalar-linear functors over its noncommutative matrix ring.

The actual native derived identity functor is used at this nonflat module.
Its earned zeroth comparison transports every original source endomorphism;
its positive objects vanish by the existing exact-functor theorem. The
nonzero nilpotent map thus has actual derived Hom support {0}, while its
square has empty support. Constant target diagrams preserve the two real
noncommuting components and exhibit a centralizer failure.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.NonflatMatrixDerivedHomDiagrams

/-- **The original matrix coefficient group.**
The ring is \(B=M_2(\mathbb Z/6)\), with its canonical additive group and
integer module structure. Its cardinality is \(6^4\), not six.

Source: derived here. -/
abbrev B := Matrix (Fin 2) (Fin 2) (ZMod 6)

/-- **The actual torsion coefficient module.**
The object is \(V=B\) in \(\mathbb Z\)-modules, in carrier universe zero.
No module structure over the noncommutative ring of endomorphisms is used.

Source: derived here. -/
abbrev V : ModuleCat.{0} ℤ := ModuleCat.of ℤ B

/-- **The original upper elementary matrix.**
The matrix \(E_{12}\) has one in row zero, column one, and zero elsewhere.

Source: derived here. -/
def upper : B := fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- **The original lower elementary matrix.**
The matrix \(E_{21}\) has one in row one, column zero, and zero elsewhere.

Source: derived here. -/
def lower : B := fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- **The actual nonzero nilpotent coefficient.**
The chosen matrix is \(q=2E_{12}\), with its ordinary natural scalar action.

Source: derived here. -/
def nilpotent : B := (2 : ℕ) • upper

/-- **The two elementary products differ and the chosen matrix is nilpotent.**
The original matrices satisfy \(E_{12}E_{21}\ne E_{21}E_{12}\),
\(q\ne0\), and \(q^2=0\).

**Context.** All products are actual two-by-two matrix products over
\(\mathbb Z/6\); the finite arithmetic establishes each displayed claim.

Source: derived here. -/
theorem original_matrix_relations :
    upper * lower ≠ lower * upper ∧ nilpotent ≠ 0 ∧ nilpotent * nilpotent = 0 := by
  decide

/-- **The original coefficient module is genuinely nonflat over the integers.**
One has \(\neg\operatorname{Flat}_{\mathbb Z}(B)\).

**Context.** The nonzero identity matrix is killed by the nonzero scalar
six. The native flat-to-torsion-free implication over \(\mathbb Z\)
contradicts that actual torsion equation, without an assumed nonflat premise.

Source: derived here. -/
theorem coefficient_module_not_flat : ¬ Module.Flat ℤ B := by
  intro hflat
  letI : Module.Flat ℤ B := hflat
  have hkill : (6 : ℤ) • (1 : B) = 0 := by decide
  rcases smul_eq_zero.mp hkill with h6 | h1
  · norm_num at h6
  · exact one_ne_zero h1

/-- **Right multiplication is an actual integer-linear module endomorphism.**
For \(a\in B\), the map is \(r_a:V\to V\), \(x\mapsto xa\).

**Context.** Scalars are integers acting centrally on the additive group;
linearity over the noncommutative ring \(B\) is neither needed nor asserted.

Source: derived here. -/
def rightMatrixMap (a : B) : V ⟶ V := ModuleCat.ofHom
  { toFun := fun x => x * a
    map_add' := fun x y => add_mul x y a
    map_smul' := fun z x => smul_mul_assoc z x a }

/-- **The module endomorphism retains its original right product.**
The value at \(x\in B\) is exactly \(xa\) in the original matrix ring.

Source: derived here. -/
@[simp] theorem rightMatrixMap_apply (a x : B) : rightMatrixMap a x = x * a := rfl

/-- **Ordered categorical composition retains ordered matrix multiplication.**
For \(a,b\in B\), \(r_a\gg r_b=r_{ab}\), since \((xa)b=x(ab)\).

**Context.** The maps are the actual integer-linear endomorphisms of
the nonflat module, and the categorical order is explicitly retained.

Source: derived here. -/
theorem rightMatrixMap_comp (a b : B) :
    rightMatrixMap a ≫ rightMatrixMap b = rightMatrixMap (a * b) := by
  ext x
  exact mul_assoc x a b

/-- **Zero matrices give zero native module maps.**
The actual right multiplication map \(r_0\) is the zero map on \(V\).

Source: derived here. -/
@[simp] theorem rightMatrixMap_zero : rightMatrixMap 0 = 0 := by
  ext x
  exact mul_zero x

/-- **The identity matrix detects equality of right multiplication maps.**
The assignment \(a\mapsto r_a\) is injective, as \(r_a(1)=a\).

**Context.** Equality is equality of native module-category morphisms;
the original identity matrix supplies the actual element witness.

Source: derived here. -/
theorem rightMatrixMap_injective : Function.Injective rightMatrixMap := by
  intro a b h
  have hx := congrArg (fun f : V ⟶ V => f (1 : B)) h
  change (1 : B) * a = (1 : B) * b at hx
  simpa only [one_mul] using hx

/-- **The module maps genuinely fail to commute.**
One has \(r_{E_{12}}\gg r_{E_{21}}\ne r_{E_{21}}\gg r_{E_{12}}\).

**Context.** Ordered composition and the identity-element detector reduce
the claim to the already calculated unequal original matrix products.

Source: derived here. -/
theorem original_module_composites_ne :
    rightMatrixMap upper ≫ rightMatrixMap lower ≠
      rightMatrixMap lower ≫ rightMatrixMap upper := by
  rw [rightMatrixMap_comp, rightMatrixMap_comp]
  exact fun h => original_matrix_relations.1 (rightMatrixMap_injective h)

/-- **The original module endomorphism is nonzero with zero square.**
The map \(r_q\) is nonzero and satisfies \(r_q\gg r_q=0\).

**Context.** The nilpotent element and the native module map are the
original finite matrix objects, not abstract assumed nonzero inputs.

Source: derived here. -/
theorem original_nilpotent_map :
    rightMatrixMap nilpotent ≠ 0 ∧ rightMatrixMap nilpotent ≫ rightMatrixMap nilpotent = 0 := by
  constructor
  · intro h
    exact original_matrix_relations.2.1
      (rightMatrixMap_injective (h.trans rightMatrixMap_zero.symm))
  · rw [rightMatrixMap_comp, original_matrix_relations.2.2, rightMatrixMap_zero]

/-- **The actual identity coefficient functor.**
The functor is \(I=1_{\mathbb Z\text{-Mod}}\), with its native additive
and exact structures and native right-derived functors in every degree.

Source: derived here. -/
abbrev I : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ := 𝟭 _

/-- **Native positive derived identity objects vanish at the nonflat module.**
For every \(n>0\), the actual object \(R^nI(V)\) is zero.

**Context.** Identity exactness and native injective resolutions earn this
vanishing via the existing public exact-functor theorem. Flatness of \(V\)
is not inferred or assumed.

Source: derived here. -/
theorem positive_native_identity_object_zero (n : ℕ) (hn : 0 < n) :
    IsZero ((I.rightDerived n).obj V) := by
  exact Functor.rightDerived_vanishesAbove_zero_of_exact I n hn V

/-- **The earned zeroth comparison detects the original source endomorphism.**
For every \(f:V\to V\), one has \(R^0I(f)=0\iff f=0\).

**Context.** The actual native zeroth identity comparison and its source
naturality square are used. No expected isomorphism is a premise.

Source: derived here. -/
private theorem native_zero_map_iff (f : V ⟶ V) : (I.rightDerived 0).map f = 0 ↔ f = 0 := by
  let e : (I.rightDerived 0).obj V ≅ V := I.rightDerivedZeroIsoSelf.app V
  have hs : (I.rightDerived 0).map f ≫ e.hom = e.hom ≫ f := by
    exact I.rightDerivedZeroIsoSelf.hom.naturality f
  constructor
  · intro h
    apply (cancel_epi e.hom).mp
    rw [← hs, h, zero_comp, comp_zero]
  · intro h
    apply (cancel_mono e.hom).mp
    rw [hs, h, comp_zero, zero_comp]

/-- **Every positive actual derived endomorphism vanishes.**
For \(n>0\) and every original \(f:V\to V\), one has \(R^nI(f)=0\).

**Context.** The source object is the earned zero native derived object.
The nonflat torsion module and the original endomorphism are retained.

Source: derived here. -/
theorem positive_native_identity_map_zero (n : ℕ) (hn : 0 < n) (f : V ⟶ V) :
    (I.rightDerived n).map f = 0 :=
  (positive_native_identity_object_zero n hn).eq_of_src _ _

/-- **The actual nilpotent derived Hom support is precisely degree zero.**
For the original nonzero map \(r_q\), one has
\(\operatorname{Supp}_I(r_q)=\{0\}\).

**Context.** The full native derived identity family is used at the
nonflat module; positive vanishing and the earned zeroth comparison prove
both inclusion directions and the actual nonzero boundary.

Source: derived here. -/
theorem actual_nilpotent_derived_support :
    MathlibExt.DerivedHom.nonzeroSupport I (rightMatrixMap nilpotent) = {0} := by
  apply Set.ext
  intro n
  cases n with
  | zero =>
      change (I.rightDerived 0).map (rightMatrixMap nilpotent) ≠ 0 ↔ (0 : ℕ) ∈ {0}
      have hn : (I.rightDerived 0).map (rightMatrixMap nilpotent) ≠ 0 := by
        intro h
        exact original_nilpotent_map.1 ((native_zero_map_iff _).mp h)
      simp only [Set.mem_singleton_iff, iff_true]
      exact hn
  | succ n =>
      change (I.rightDerived (n + 1)).map (rightMatrixMap nilpotent) ≠ 0 ↔ n + 1 ∈ {0}
      simp only [positive_native_identity_map_zero (n + 1) (Nat.succ_pos n),
        ne_eq, not_true_eq_false, Set.mem_singleton_iff, Nat.succ_ne_zero]

/-- **The square has empty actual support despite both factors being supported.**
The support of \(r_q\gg r_q\) is empty, while each factor has support
\(\{0\}\). Thus the general composite-support inclusion can be strict.

**Context.** Zero of the original square and native additive derived
map-zero give the empty support; no support outcome is assumed.

Source: derived here. -/
theorem actual_nilpotent_square_support_empty :
    MathlibExt.DerivedHom.nonzeroSupport I
      (rightMatrixMap nilpotent ≫ rightMatrixMap nilpotent) = ∅ := by
  apply Set.ext
  intro n
  change (I.rightDerived n).map (rightMatrixMap nilpotent ≫ rightMatrixMap nilpotent) ≠ 0 ↔
    n ∈ (∅ : Set ℕ)
  rw [original_nilpotent_map.2, Functor.map_zero]
  simp only [ne_eq, not_true_eq_false, Set.mem_empty_iff_false]

/-- **The actual target diagram retains two vertices of the torsion module.**
The diagram is the native constant functor on \(\operatorname{Discrete}(\operatorname{Fin}2)\)
with value the original nonflat module \(V\).

Source: derived here. -/
abbrev diagram : Discrete (Fin 2) ⥤ ModuleCat.{0} ℤ :=
  (Functor.const (Discrete (Fin 2))).obj V

/-- **Actual matrix maps give whole coefficient transformations of the diagram.**
The transformation \(c_a\) is the image of \(r_a\) under the native
constant-diagram functor; both vertex components are the original map.

Source: derived here. -/
def diagramCoefficient (a : B) : diagram ⟶ diagram :=
  (Functor.const (Discrete (Fin 2))).map (rightMatrixMap a)

/-- **A real diagram coefficient fails the actual centralizer test.**
The transformation \(c_{E_{21}}\) does not belong to
\(Z(c_{E_{12}})\).

**Context.** The native coefficient-centralizer kernel is tested at an
actual vertex, then on the original identity matrix; both noncommuting
products have already been calculated in the original module.

Source: derived here. -/
theorem actual_diagram_coefficient_not_central :
    diagramCoefficient lower ∉
      MathlibExt.CoefficientHom.coefficientCentralizer (diagramCoefficient upper) := by
  intro h
  have hs := (MathlibExt.CoefficientHom.mem_coefficientCentralizer_iff _ _).mp h
  have hj := congrArg (fun a : diagram ⟶ diagram => a.app (Discrete.mk (0 : Fin 2))) hs
  change rightMatrixMap lower ≫ rightMatrixMap upper =
    rightMatrixMap upper ≫ rightMatrixMap lower at hj
  exact original_module_composites_ne hj.symm

end MathlibExtTest.NonflatMatrixDerivedHomDiagrams
