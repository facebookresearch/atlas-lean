/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.LinearAlgebra.QuotientKernelRangeSquare
public import Mathlib.Data.ZMod.Basic
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring

/-!
# Nonidentity integral quotient and range squares

The square from multiplication by three to multiplication by six has source map
the identity and target map multiplication by two. Its native quotient map
retains the original representative, while its range map doubles the actual
nonzero value three to six. Neither side is silently replaced by a zero map.

The second square over ZMod 4 uses the original scalar-two map on both sides and
a scalar-two target map. It records a genuine noninjective target coefficient
map while the quotient-by-kernel construction still uses the actual square.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace MathlibExtTest.QuotientKernelRangeInteger

def scalar (c : ℤ) : ℤ →ₗ[ℤ] ℤ where
  toFun x := c * x
  map_add' x y := mul_add c x y
  map_smul' n x := by
    change c * (n * x) = n * (c * x)
    ring

@[simp]
theorem scalar_apply (c x : ℤ) : scalar c x = c * x := rfl

/-- **The integral square has its actual identity source and scalar-two target.**
Let $f(x)=3x$, $g(x)=6x$, $a=\mathrm{id}_{\mathbb Z}$ and $b(x)=2x$.
Then $b\circ f=g\circ a$ as integer linear maps.

Source: derived here.
-/
theorem square_three_six :
    (scalar 2).comp (scalar 3) = (scalar 6).comp LinearMap.id := by
  apply LinearMap.ext
  intro x
  change 2 * (3 * x) = 6 * x
  ring

/-- **The native range map doubles the original nonzero range value.**
For the integral square $2\circ3=6\circ\mathrm{id}$, the original range element
represented by $3\cdot1$ is sent to the actual integer $6$, which is nonzero.

Source: derived here.
-/
theorem range_three_maps_six :
    (LinearMap.actualSquareRangeMap (scalar 3) (scalar 6) LinearMap.id
      (scalar 2) square_three_six ⟨3, ⟨1, by rfl⟩⟩ : ℤ) = 6 := by
  rfl

/-- **The actual quotient map keeps the original integer representative.**
For the same square, the class of $1$ in $\mathbb Z/\ker(3)$ is sent to the
class of $1$ in $\mathbb Z/\ker(6)$ by the original identity source map.

Source: derived here.
-/
theorem quotient_three_one :
    LinearMap.actualSquareQuotientMap (scalar 3) (scalar 6) LinearMap.id
        (scalar 2) square_three_six ((scalar 3).ker.mkQ 1) =
      (scalar 6).ker.mkQ 1 := rfl

/-- **The first-isomorphism chart reads the original nonzero value after the square.**
Both routes through the native quotient and range charts for the square
$2\circ3=6\circ\mathrm{id}$ send the class of $1$ to the integer $6$.

Source: derived here.
-/
theorem chart_square_one :
    (LinearMap.actualSquareRangeMap (scalar 3) (scalar 6) LinearMap.id
      (scalar 2) square_three_six
        ((scalar 3).quotKerEquivRange ((scalar 3).ker.mkQ 1)) : ℤ) = 6 := by
  rw [LinearMap.actualSquareRangeMap_coe, LinearMap.quotKerEquivRange_apply_mk]
  rfl

/-- **The range map of the integral square is not zero.**
Its source is the actual range of multiplication by three and its target is
the range of multiplication by six. The original range value three has
nonzero image six, so this induced map cannot be the zero linear map.

Source: derived here.
-/
theorem integral_range_map_nonzero :
    LinearMap.actualSquareRangeMap (scalar 3) (scalar 6) LinearMap.id
      (scalar 2) square_three_six ≠ 0 := by
  intro hz
  have h := LinearMap.congr_fun hz (⟨3, ⟨1, by rfl⟩⟩ : (scalar 3).range)
  have hv : (6 : ℤ) = 0 := congrArg (fun y : (scalar 6).range => (y : ℤ)) h
  norm_num at hv

/-- **The original scalar-two target map is not surjective over the integers.**
The same target map used in the actual square misses the integer $1$, so the
quotient/range chart construction does not assume a surjective coefficient map.

Source: derived here.
-/
theorem scalar_two_not_surjective : ¬ Function.Surjective (scalar 2) := by
  intro hs
  obtain ⟨x, hx⟩ := hs 1
  change 2 * x = 1 at hx
  omega


section ModFour

def modFourScalar (c : ZMod 4) : ZMod 4 →ₗ[ZMod 4] ZMod 4 where
  toFun x := c * x
  map_add' x y := mul_add c x y
  map_smul' n x := by
    change c * (n * x) = n * (c * x)
    ring

/-- **The mod-four square uses its actual scalar-two source and target maps.**
Set $R=\mathbb Z/4$, $f=g=a=b=(x\mapsto2x)$. The two composites are
identical linear maps, giving a genuine square without an invertibility premise.

Source: derived here.
-/
theorem modFour_square :
    (modFourScalar 2).comp (modFourScalar 2) =
      (modFourScalar 2).comp (modFourScalar 2) := rfl

/-- **The actual coefficient map on ZMod 4 is nonzero and noninjective.**
For $b(x)=2x$ on $\mathbb Z/4$, one has $b(1)=2\ne0$, while
$b(2)=b(0)=0$ with $2\ne0$. Thus its square-induced maps are constructed
without an injective coefficient-map hypothesis.

Source: derived here.
-/
theorem modFour_target_nonzero_noninjective :
    modFourScalar 2 ≠ 0 ∧ ¬ Function.Injective (modFourScalar 2) := by
  constructor
  · intro h
    have he := LinearMap.congr_fun h (1 : ZMod 4)
    change (2 : ZMod 4) = 0 at he
    exact (by decide : (2 : ZMod 4) ≠ 0) he
  · intro h
    have he : modFourScalar 2 (2 : ZMod 4) = modFourScalar 2 0 := by decide
    exact (by decide : (2 : ZMod 4) ≠ 0) (h he)

/-- **The original nonzero range value is killed by the mod-four range map.**
For the scalar-two square on $\mathbb Z/4$, the element $f(1)=2$ is a
nonzero member of the original range, but its image under the actual
range coefficient map is $b(2)=0$.

Source: derived here.
-/
theorem modFour_range_kills_two :
    (LinearMap.actualSquareRangeMap (modFourScalar 2) (modFourScalar 2)
      (modFourScalar 2) (modFourScalar 2) modFour_square
        ⟨2, ⟨1, by decide⟩⟩ : ZMod 4) = 0 := by
  rw [LinearMap.actualSquareRangeMap_coe]
  change (2 : ZMod 4) * 2 = 0
  decide

end ModFour

end MathlibExtTest.QuotientKernelRangeInteger
