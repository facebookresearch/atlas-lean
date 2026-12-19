/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ChosenLimitNormReindexCoefficientSquares
public import MathlibExt.CategoryTheory.Limits.Shapes.ChosenLimitNormPreComposition
public import MathlibExtTest.CategoryTheory.Limits.Shapes.NormCompositionModSixAndIntegerControls
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.Tactic.NormNum

/-!
# Nonzero coherent scalar coefficients under an initial two-object relabeling

The actual constant diagram over two discrete objects has a coherent point
with coefficient three over ZMod6. Multiplication by two kills this nonzero
chosen-limit point. The native relabeling pre map is invertible and retains
both nonzeroness and the killed-point equation. Its norm-row maps are all
isomorphisms, so initial reindexing adds no coefficient exactness premise.
The independent native integral tensor witness remains nonzero and killed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.Limits.PeriodicGeneral.NormRefinement
open MathlibExtTest.NormCompositionModSixAndIntegerControls
open scoped TensorProduct

namespace MathlibExtTest.NormInitialReindexingModSixControls

/-- **The original two-object coefficient diagram is constant at the actual module.**
Let \(R=\mathbb Z/6\), \(M=R\in\mathrm{ModuleCat}(R)\), and
\(J=\mathrm{Discrete}(\mathrm{Fin}\,2)\). The diagram \(A:J\to\mathrm{ModuleCat}(R)\)
has \(A_i=M\) and identity structure maps. Its limit is the actual native
chosen limit, rather than an independently supplied product model.

Source: derived here.
-/
abbrev diagram : Discrete (Fin 2) ⥤ ModuleCat R :=
  (Functor.const (Discrete (Fin 2))).obj M

/-- **The original index relabeling exchanges the two discrete objects.**
For \(J=\mathrm{Discrete}(\mathrm{Fin}\,2)\), the native equivalence induced by
\(0\leftrightarrow1\) supplies \(E:J\to J\). This is the actual relabeling
functor, without a chosen limit isomorphism as input.

Source: derived here.
-/
def swapIndex : Discrete (Fin 2) ⥤ Discrete (Fin 2) :=
  (Discrete.equivalence (Equiv.swap (0 : Fin 2) 1)).functor

/-- **The native two-object relabeling is initial.**
For the discrete two-object category, \(E\) is the functor of the actual
swap equivalence. Hence \(E\) is initial. Native equivalence adjunctions earn
this structural fact; no conclusion about a chosen limit is assumed.

Source: derived here.
-/
instance swapIndex_initial : swapIndex.Initial := by
  dsimp [swapIndex]
  infer_instance

/-- **The identity cone gives an actual coherent chosen-limit lift.**
For \(A:J\to\mathrm{ModuleCat}(R)\) constant at \(M=\mathbb Z/6\), the cone
with point \(M\) has every leg \(1_M\). Its native lift \(c:M\to\lim A\)
therefore has the original coefficient at both discrete objects.

Source: derived here.
-/
def coherentLift : M ⟶ limit diagram :=
  limit.lift diagram
    { pt := M
      π := Discrete.natTrans (fun _ => 𝟙 M) }

/-- **The coherent chosen-limit lift retains every original coordinate.**
For the two-object constant diagram over \(R=\mathbb Z/6\), every \(i\in J\)
satisfies \(c;\pi_i=1_M\). This is the actual native limit-lift projection
law and does not rely on an expected product identification.

Source: derived here.
-/
@[reassoc]
theorem coherentLift_projection (i : Discrete (Fin 2)) :
    coherentLift ≫ limit.π diagram i = 𝟙 M := by
  exact limit.lift_π _ i

/-- **The coefficient-three morphism is an actual original module map.**
For \(M=\mathbb Z/6\) as an \(R\)-module, let \(q=3\,1_M:M\to M\).
Its value at \(1\) is the nonzero zero-divisor coefficient \(3\).

Source: derived here.
-/
def tripleCoefficient : M ⟶ M :=
  ModuleCat.ofHom ((3 : R) • (LinearMap.id : R →ₗ[R] R))

/-- **The original coefficient-three map is nonzero.**
Over \(R=\mathbb Z/6\), the native map \(q=3\,1_M\) satisfies \(q\ne0\).
Evaluating at the actual module element \(1\) gives \(3\ne0\), with no
faithfulness or expected scalar-model hypothesis.

Source: derived here.
-/
theorem tripleCoefficient_nonzero : tripleCoefficient ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : M ⟶ M => f.hom (1 : R)) h
  norm_num [tripleCoefficient] at h1

/-- **The original coherent coefficient-three point is a native limit morphism.**
For the actual constant diagram \(A\), let \(v=q;c:M\to\lim A\).
Every original coordinate equals \(q\), so the point retains the genuine
nonzero coefficient rather than an abstract element of an assumed model.

Source: derived here.
-/
def coherentThree : M ⟶ limit diagram := tripleCoefficient ≫ coherentLift

/-- **The coherent coefficient-three chosen-limit point is nonzero.**
For \(A\) constant at \(\mathbb Z/6\), \(v=q;c\ne0\). Projection at the
original object \(0\in\mathrm{Fin}\,2\) gives \(q\ne0\), so nonzeroness is
earned on the actual chosen limit without an expected product isomorphism.

Source: derived here.
-/
theorem coherentThree_nonzero : coherentThree ≠ 0 := by
  intro h
  apply tripleCoefficient_nonzero
  have hi := congrArg (fun f : M ⟶ limit diagram =>
    f ≫ limit.π diagram (Discrete.mk (0 : Fin 2))) h
  simpa only [coherentThree, Category.assoc, coherentLift_projection,
    Category.comp_id, Limits.zero_comp] using hi

/-- **Multiplication by two is the original diagram coefficient.**
Let \(A:J\to\mathrm{ModuleCat}(\mathbb Z/6)\) be the two-object constant
diagram. The transformation \(a:A\to A\) has each actual component
\(a_i=2\,1_M\). Naturality follows from the native discrete-diagram interface.

Source: derived here.
-/
def doubleDiagram : diagram ⟶ diagram := Discrete.natTrans (fun _ => double)

/-- **The coefficient-three point is killed by the actual scalar-two limit map.**
For the original two-object diagram, \(v=q;c\ne0\) and \(a_i=2\,1_M\),
\[v;\lim(a)=0.\]
Every native limit coordinate is the original module composite \(3;2=0\)
in \(\mathbb Z/6\). This is a genuine nonmonic coefficient, not an assumed
failure of exactness or a point in a supplied limit model.

Source: derived here.
-/
theorem coherentThree_double_zero : coherentThree ≫ limMap doubleDiagram = 0 := by
  have hz : tripleCoefficient ≫ double = 0 := by
    apply ModuleCat.Hom.ext
    ext x
    norm_num [tripleCoefficient, double]
  apply limit.hom_ext
  intro i
  calc
    (coherentThree ≫ limMap doubleDiagram) ≫ limit.π diagram i =
        coherentThree ≫ (limit.π diagram i ≫ double) := by
      rw [Category.assoc, limMap_π]
    _ = tripleCoefficient ≫ ((coherentLift ≫ limit.π diagram i) ≫ double) := by
      simp only [coherentThree, Category.assoc]
    _ = tripleCoefficient ≫ double := by
      rw [coherentLift_projection, Category.id_comp]
    _ = 0 := hz
    _ = 0 ≫ limit.π diagram i := by rw [Limits.zero_comp]

/-- **The actual scalar-two limit coefficient is not monic.**
For the two-object constant diagram over \(\mathbb Z/6\),
\(\lim(a):\lim A\to\lim A\) is not monic. The actual nonzero morphism
\(v:M\to\lim A\) is killed by this coefficient, giving the native
categorical obstruction directly.

Source: derived here.
-/
theorem doubleDiagram_limit_not_mono : ¬ Mono (limMap doubleDiagram) := by
  intro h
  letI := h
  apply coherentThree_nonzero
  apply (cancel_mono (limMap doubleDiagram)).1
  simp only [coherentThree_double_zero, Limits.zero_comp]

/-- **The initial relabeling preserves the actual nonzero coherent point.**
For the swap functor \(E:J\to J\) and the original constant diagram,
\[v;\operatorname{pre}_{A,E}\ne0.\]
The native initiality theorem makes the actual pre coefficient invertible.
Cancelling it retains the original nonzero point, with no new coefficient
exactness or expected comparison isomorphism premise.

Source: derived here.
-/
theorem reindexedThree_nonzero : coherentThree ≫ limit.pre diagram swapIndex ≠ 0 := by
  intro h
  apply coherentThree_nonzero
  apply (cancel_mono (limit.pre diagram swapIndex)).1
  simpa only [Limits.zero_comp] using h

/-- **The reindexed scalar-two coefficient kills the retained original point.**
For \(E\) the actual swap and \(a:A\to A\) the scalar-two transformation,
\[(v;\operatorname{pre}_{A,E});\lim(Ea)=0.\]
The native four-limit coefficient square transports the original killed
point equation. The nonzero reindexed point is supplied by the preceding
initiality proof, with no assumed naturality square.

Source: derived here.
-/
theorem reindexedThree_double_zero :
    (coherentThree ≫ limit.pre diagram swapIndex) ≫
      limMap (whiskerLeft swapIndex doubleDiagram) = 0 := by
  calc
    (coherentThree ≫ limit.pre diagram swapIndex) ≫
        limMap (whiskerLeft swapIndex doubleDiagram) =
      coherentThree ≫ (limMap doubleDiagram ≫ limit.pre diagram swapIndex) := by
        rw [Category.assoc, ← limit_pre_diagram_coefficient swapIndex doubleDiagram]
    _ = (coherentThree ≫ limMap doubleDiagram) ≫ limit.pre diagram swapIndex := by
      rw [Category.assoc]
    _ = 0 := by rw [coherentThree_double_zero, Limits.zero_comp]

/-- **All actual norm rows remain invertible under the nontrivial relabeling.**
Let \(A\) be the constant two-object diagram over \(\mathbb Z/6\),
\(\theta=1_A\), and \(d,k,l\in\mathbb N\). The swap-induced maps on the
kernel, two positive-obstruction, and quotient norm rows are isomorphisms.
The genuine killed coefficient-three point does not alter this initiality
conclusion or impose exactness on the scalar-two coefficient.

Source: derived here.
-/
theorem swap_allNormRows_isIso (d k l : ℕ) :
    IsIso (chosenLimitPreKernelRowHom swapIndex diagram (𝟙 diagram) d k l) ∧
      IsIso (chosenLimitPreFirstObstructionRowHom swapIndex diagram (𝟙 diagram) d k l) ∧
      IsIso (chosenLimitPreSecondObstructionRowHom swapIndex diagram (𝟙 diagram) d k l) ∧
      IsIso (chosenLimitPreCokernelRowHom swapIndex diagram (𝟙 diagram) d k l) :=
  chosenLimitPre_allRows_isIso swapIndex diagram (𝟙 diagram) d k l

/-- **The independent integral tensor control remains a genuine nonflat witness.**
For \(R=\mathbb Z/6\) with its native integral module structure,
\(3\otimes1\ne0\in R\otimes_{\mathbb Z}\mathbb Z\), while tensoring the
injective integer double map kills this element. Both statements reuse the
already proved native tensor controls; no flatness premise is supplied.
The index-relabeling results above concern the distinct actual chosen limits.

Source: derived here.
-/
theorem original_integral_nonflat_control :
    (3 : R) ⊗ₜ[ℤ] (1 : ℤ) ≠ 0 ∧
      (((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)).lTensor R)
        ((3 : R) ⊗ₜ[ℤ] (1 : ℤ)) = 0 ∧
      Function.Injective ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) :=
  ⟨triple_tensor_nonzero, integer_double_tensor_kills_triple, integer_double_injective⟩

end MathlibExtTest.NormInitialReindexingModSixControls
