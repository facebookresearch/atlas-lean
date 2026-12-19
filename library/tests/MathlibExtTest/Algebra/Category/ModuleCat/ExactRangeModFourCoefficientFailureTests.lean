/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.ArrowRangeCoefficientInjectivity
public import MathlibExtTest.LinearAlgebra.QuotientKernelRangeIntegerSquares

/-!
# A noninjective original range coefficient square over ZMod 4

On the module ZMod 4, the scalar-two arrow has original nonzero range element two.
The actual coefficient square with source and target scalar two sends that
element and zero to the same target value. The native range map is noninjective;
the explicit witnesses keep the actual source range and coefficient maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open MathlibExtTest.QuotientKernelRangeInteger (modFourScalar)

namespace MathlibExtTest.ExactRangeModFourFailure

/-- **The coefficient ring is the actual finite ring of integers modulo four.**
Its element two is nonzero but its square is zero.

Here $R=\mathbb Z/4$, $M=\mathrm{ModuleCat.of}\,R\,R$, and $f:M\to_R M$ sends $x\mapsto2x$.
The actual square $\beta:f\to f$ has both components $x\mapsto2x$.
Its preformed original range elements are $x=2=f(1)$ and $y=0$, before coefficient transport.

Source: derived here.
-/
abbrev R := ZMod 4
/-- **The coefficient module is the regular left module over the ring modulo four.**
The original scalar maps act on this actual module, with its original carrier.

Here $R=\mathbb Z/4$, $M=\mathrm{ModuleCat.of}\,R\,R$, and $f:M\to_R M$ sends $x\mapsto2x$.
The actual square $\beta:f\to f$ has both components $x\mapsto2x$.
Its preformed original range elements are $x=2=f(1)$ and $y=0$, before coefficient transport.

Source: derived here.
-/
abbrev M : ModuleCat.{0} R := ModuleCat.of R R

/-- **The original module arrow is multiplication by two modulo four.**
Its actual range contains two as the image of one.

Here $R=\mathbb Z/4$, $M=\mathrm{ModuleCat.of}\,R\,R$, and $f:M\to_R M$ sends $x\mapsto2x$.
The actual square $\beta:f\to f$ has both components $x\mapsto2x$.
Its preformed original range elements are $x=2=f(1)$ and $y=0$, before coefficient transport.

Source: derived here.
-/
def f : Arrow (ModuleCat.{0} R) := Arrow.mk (ModuleCat.ofHom (modFourScalar 2))

/-- **Scalar two on both original modules gives an actual commuting coefficient square.**
Both compositions are the same scalar-two map composed with itself.

Here $R=\mathbb Z/4$, $M=\mathrm{ModuleCat.of}\,R\,R$, and $f:M\to_R M$ sends $x\mapsto2x$.
The actual square $\beta:f\to f$ has both components $x\mapsto2x$.
Its preformed original range elements are $x=2=f(1)$ and $y=0$, before coefficient transport.

Source: derived here.
-/
def square : f ⟶ f :=
  Arrow.homMk (ModuleCat.ofHom (modFourScalar 2)) (ModuleCat.ofHom (modFourScalar 2)) rfl

/-- **The nonzero witness is two in the actual range of the original scalar-two arrow.**
Its membership witness is the original module element one.

Here $R=\mathbb Z/4$, $M=\mathrm{ModuleCat.of}\,R\,R$, and $f:M\to_R M$ sends $x\mapsto2x$.
The actual square $\beta:f\to f$ has both components $x\mapsto2x$.
Its preformed original range elements are $x=2=f(1)$ and $y=0$, before coefficient transport.

Source: derived here.
-/
def twoRange : f.hom.hom.range := ⟨2, ⟨1, by decide⟩⟩
/-- **The zero witness belongs to the same original range object.**
It is compared with the preformed nonzero witness before coefficient transport.

Here $R=\mathbb Z/4$, $M=\mathrm{ModuleCat.of}\,R\,R$, and $f:M\to_R M$ sends $x\mapsto2x$.
The actual square $\beta:f\to f$ has both components $x\mapsto2x$.
Its preformed original range elements are $x=2=f(1)$ and $y=0$, before coefficient transport.

Source: derived here.
-/
def zeroRange : f.hom.hom.range := 0

/-- **The preformed original range element two is nonzero.**
For the scalar-two arrow on $\mathbb Z/4$, $f(1)=2$ belongs to its actual range
and differs from the original zero range element.

Here $R=\mathbb Z/4$, $M=\mathrm{ModuleCat.of}\,R\,R$, and $f:M\to_R M$ sends $x\mapsto2x$.
The actual square $\beta:f\to f$ has both components $x\mapsto2x$.
Its preformed original range elements are $x=2=f(1)$ and $y=0$, before coefficient transport.

Source: derived here.
-/
theorem twoRange_ne_zero : twoRange ≠ zeroRange := by
  intro h
  have he := congrArg (fun x : f.hom.hom.range => (x : R)) h
  exact (by decide : (2 : R) ≠ 0) he

/-- **The actual scalar-two coefficient has equal values on the two original witnesses.**
For the actual coefficient square above, both the original range elements
$2$ and $0$ have target value zero, because $2\cdot2=0$ in $\mathbb Z/4$.

Here $R=\mathbb Z/4$, $M=\mathrm{ModuleCat.of}\,R\,R$, and $f:M\to_R M$ sends $x\mapsto2x$.
The actual square $\beta:f\to f$ has both components $x\mapsto2x$.
Its preformed original range elements are $x=2=f(1)$ and $y=0$, before coefficient transport.

Source: derived here.
-/
theorem target_values_equal :
    square.right.hom twoRange = square.right.hom zeroRange := by
  change (2 : R) * 2 = 2 * 0
  decide

/-- **The actual range map is noninjective on the original range.**
The explicit distinct original range witnesses $2,0$ have equal coefficient values.
The native range map of the actual square therefore fails injectivity, with no
ambient target-isomorphism or zero-map assumption.

Here $R=\mathbb Z/4$, $M=\mathrm{ModuleCat.of}\,R\,R$, and $f:M\to_R M$ sends $x\mapsto2x$.
The actual square $\beta:f\to f$ has both components $x\mapsto2x$.
Its preformed original range elements are $x=2=f(1)$ and $y=0$, before coefficient transport.

Source: derived here.
-/
theorem actual_range_map_not_injective :
    ¬ Function.Injective ((ModuleCat.actualArrowRangeFunctor R).map square).hom :=
  ModuleCat.actualArrowRangeFunctor_map_not_injective_of_witness R square
    twoRange zeroRange twoRange_ne_zero target_values_equal

/-- **The native range-map images of the original witnesses really coincide.**
For the same preformed elements, the actual range-functor values are equal
as elements of the original target range, rather than only after an abstract reader.

Here $R=\mathbb Z/4$, $M=\mathrm{ModuleCat.of}\,R\,R$, and $f:M\to_R M$ sends $x\mapsto2x$.
The actual square $\beta:f\to f$ has both components $x\mapsto2x$.
Its preformed original range elements are $x=2=f(1)$ and $y=0$, before coefficient transport.

Source: derived here.
-/
theorem actual_range_map_values_equal :
    ((ModuleCat.actualArrowRangeFunctor R).map square).hom twoRange =
      ((ModuleCat.actualArrowRangeFunctor R).map square).hom zeroRange := by
  apply Subtype.ext
  exact target_values_equal

end MathlibExtTest.ExactRangeModFourFailure
