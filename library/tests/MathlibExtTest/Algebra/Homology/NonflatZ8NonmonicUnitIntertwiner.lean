/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NonflatZ8InvisiblePartialAutomorphism
public import MathlibExt.Algebra.Homology.OperatorExactDiagramUnitIntertwinerNaturality

/-!
# A nonmonic original coefficient intertwiner carries different native unit actions

The actual scalar-four map is nonzero and nonmonic. It intertwines
the source unit three with target identity. Their native full exact-row
unit actions and actual inverses commute with this retained nonmonic map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatZ8ExactDiagram

open CategoryTheory CategoryTheory.Limits MathlibExt.OperatorDiagram

/-- **The original scalar-four intertwiner is the actual square coefficient.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For the original constant \(\mathbb Z/8\)-diagram and \(u_2=2\,\mathrm{id}\),
put \(p=(u_2^2).\mathrm{asHom}\). This is the original scalar-four natural map.

Source: derived here.
-/
def p4 : F ⟶ F := ((u2 ^ 2 : Subring.centralizer ({b} : Set (End F))) : End F).asHom

/-- **The scalar-four map is an actual operator intertwiner.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(b=2\,\mathrm{id}_F\) and \(p=4\,\mathrm{id}_F\), the canonical
centralizer membership earns the original equation \(bp=pb\).

Source: derived here.
-/
theorem p4_intertwines : b.asHom ≫ p4 = p4 ≫ b.asHom :=
  canonicalCentralizerIntertwines b (u2 ^ 2)

/-- **The original coefficient two is killed by scalar four.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

The native End product and original cube equation give \(u_2.\mathrm{asHom}\,p=0\),
where \(u_2\ne0\) and \(p\) is the actual scalar-four map.

Source: derived here.
-/
theorem u2_comp_p4_zero : (u2 : End F).asHom ≫ p4 = 0 := by
  have h : u2 ^ 2 * u2 = 0 := by simpa only [pow_succ] using u2_cube_zero
  exact congrArg (fun u : Subring.centralizer ({b} : Set (End F)) => (u : End F).asHom) h

/-- **The actual scalar-four natural map is nonmonic.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

If \(p\) were monic, the preceding original equation would force
\(u_2.\mathrm{asHom}=0\), contradicting its retained nonzero unit value.

Source: derived here.
-/
theorem p4_not_mono : ¬ Mono p4 := by
  intro h
  letI := h
  have hu : (u2 : End F).asHom = 0 := by
    apply (cancel_mono p4).mp
    rw [u2_comp_p4_zero, zero_comp]
  apply u2_nonzero
  apply Subtype.ext
  apply End.homEquiv.injective
  exact hu

/-- **The source unit three and target identity intertwine along the nonmonic map.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(u_3=1+u_2\) and \(p=u_2^2\), the original equation is
\(u_3.\mathrm{asHom}\,p=p\). It follows from \(u_2^2u_3=u_2^2+u_2^3=u_2^2\).

Source: derived here.
-/
theorem u3_p4_square : (u3 : End F).asHom ≫ p4 = p4 := by
  have h : u2 ^ 2 * u3 = u2 ^ 2 := by
    rw [u3, mul_add, mul_one, ← pow_succ, u2_cube_zero, add_zero]
  exact congrArg (fun u : Subring.centralizer ({b} : Set (End F)) => (u : End F).asHom) h

/-- **Different original unit actions commute with the full native kernel/range map.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

The actual source unit \(u_3\) and target unit \(1\) intertwine through \(p\),
so their native full kernel/range maps satisfy \(\rho(u_3)\mathrm{KR}(p)=\mathrm{KR}(p)\).
The map \(p\) remains nonmonic and the source unit remains nonidentity.

Source: derived here.
-/
theorem kernelRange_u3_p4_square :
    (kernelRangeCentralizerRepresentation b u3).asHom ≫
      kernelRangeDiagramIntertwiner b.asHom b.asHom p4 p4_intertwines =
        kernelRangeDiagramIntertwiner b.asHom b.asHom p4 p4_intertwines := by
  have h := (kernelRangeRepresentation_naturality_iff b b u3 1 p4 p4_intertwines).mpr
    (by simpa only [End.one_asHom, Category.comp_id] using u3_p4_square)
  simpa only [map_one, End.one_asHom, Category.comp_id] using h

/-- **The actual inverse source unit also commutes with the nonmonic kernel/range map.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For the earned original unit \(u_3\) and target identity unit, the constructed
native inverse square gives \(\rho(u_3)^{-1}\mathrm{KR}(p)=\mathrm{KR}(p)\),
without any inverse or monicity assumption on \(p\).

Source: derived here.
-/
theorem kernelRange_u3_inverse_p4_square :
    (kernelRangeCentralizerUnitIso b u3Unit).inv ≫
      kernelRangeDiagramIntertwiner b.asHom b.asHom p4 p4_intertwines =
        kernelRangeDiagramIntertwiner b.asHom b.asHom p4 p4_intertwines := by
  have h := kernelRangeCentralizerUnit_inverse_naturality b b u3Unit 1 p4 p4_intertwines
    (by simpa only [End.one_asHom, Category.comp_id] using u3_p4_square)
  have hi : (kernelRangeCentralizerUnitIso b (1 : (Subring.centralizer ({b} : Set (End F)))ˣ)).inv =
      𝟙 (kernelRangeSequenceDiagram F b.asHom) := by
    have hh : (kernelRangeCentralizerUnitIso b
        (1 : (Subring.centralizer ({b} : Set (End F)))ˣ)).hom =
        𝟙 (kernelRangeSequenceDiagram F b.asHom) := by
      simp only [kernelRangeCentralizerUnitIso_hom, map_one, End.one_asHom]
    have hinv := (kernelRangeCentralizerUnitIso b
      (1 : (Subring.centralizer ({b} : Set (End F)))ˣ)).inv_hom_id
    simpa only [hh, Category.comp_id] using hinv
  simpa only [hi, Category.comp_id] using h

end MathlibExtTest.NonflatZ8ExactDiagram
