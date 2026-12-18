/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quotient operators of an actual linear retract

Let $R$ be a ring and let $X,Y$ be left $R$-modules. Suppose that linear maps
$i:X\to Y$ and $r:Y\to X$ satisfy $r\circ i=1_X$. The native first-isomorphism
map identifies $Y/\ker r$ with $X$. If an operator $a:Y\to Y$ commutes with the
projector $i\circ r$, then its operator on this quotient corresponds to the
literal operator $r\circ a\circ i$ on $X$. No additional quotient equivalence
or endomorphism action is assumed. More generally, the quotient compatibility
holds for every actual intertwining equality $r\circ a=b\circ r$.

All compositions in the mathematical comments use ordinary function order.
The coefficient ring may be noncommutative, and module universes are independent.

Source: derived here.
-/

@[expose] public noncomputable section

namespace LinearMap

universe uR uX uY

variable {R : Type uR} [Ring R]
variable {X : Type uX} [AddCommGroup X] [Module R X]
variable {Y : Type uY} [AddCommGroup Y] [Module R Y]

/-- **An intertwining operator preserves the kernel of its original linear reader.**
Let $R$ be a ring, and let $X,Y$ be left $R$-modules in independent universes.
For linear maps $r:Y\to X$, $a:Y\to Y$ and $b:X\to X$, the actual equality
$r\circ a=b\circ r$ implies $a(\ker r)\subseteq\ker r$. This earns the precise
submodule condition required by the native quotient operator.

Source: derived here.
-/
theorem ker_le_comap_of_intertwining (r : Y →ₗ[R] X)
    (a : Y →ₗ[R] Y) (b : X →ₗ[R] X) (hab : r.comp a = b.comp r) :
    ker r ≤ (ker r).comap a := by
  intro y hy
  change r (a y) = 0
  have h := DFunLike.congr_fun hab y
  change r (a y) = b (r y) at h
  rw [h, mem_ker.mp hy, map_zero]

/-- **An original intertwining operator preserves the reader's image.**
Let $R$ be a ring, and let $X,Y$ be left $R$-modules in independent universes.
For $r:Y\to X$, $a:Y\to Y$ and $b:X\to X$ with $r\circ a=b\circ r$,
one has $b(\operatorname{im}r)\subseteq\operatorname{im}r$. Each original
witness $r(y)$ is sent to $r(a(y))$, so the restriction of $b$ to the native
range submodule is earned without choosing image representatives.

Source: derived here.
-/
theorem map_mem_range_of_intertwining (r : Y →ₗ[R] X)
    (a : Y →ₗ[R] Y) (b : X →ₗ[R] X) (hab : r.comp a = b.comp r)
    (x : X) (hx : x ∈ range r) : b x ∈ range r := by
  rcases mem_range.mp hx with ⟨y, rfl⟩
  exact mem_range.mpr ⟨a y, DFunLike.congr_fun hab y⟩

/-- **The native kernel-quotient image chart respects an intertwining operator.**
Let $R$ be a ring, and let $X,Y$ be left $R$-modules in independent universes.
The original operators are $a:Y\to Y$ and $b:X\to X$.
For $r:Y\to X$ and $r\circ a=b\circ r$, let
$\chi_r:Y/\ker r\simeq_R\operatorname{im}r$ be the native first-isomorphism
map. Let $\bar a$ be the quotient operator induced by $a$, and let $b_r$ be
the native restriction of $b$ to $\operatorname{im}r$. Then
$\chi_r\circ\bar a=b_r\circ\chi_r$. Neither surjectivity of $r$ nor an
expected image comparison is assumed.

Source: derived here.
-/
theorem quotKerEquivRange_mapQ_intertwining (r : Y →ₗ[R] X)
    (a : Y →ₗ[R] Y) (b : X →ₗ[R] X) (hab : r.comp a = b.comp r) :
    r.quotKerEquivRange.toLinearMap.comp
        ((ker r).mapQ (ker r) a (ker_le_comap_of_intertwining r a b hab)) =
      (b.restrict (map_mem_range_of_intertwining r a b hab)).comp
        r.quotKerEquivRange.toLinearMap := by
  apply (ker r).quot_hom_ext
  intro y
  apply Subtype.ext
  change r (a y) = b (r y)
  exact DFunLike.congr_fun hab y

/-- **The native quotient reader intertwines the induced and original operators.**
Let $R$ be a ring, and let $X,Y$ be left $R$-modules in independent universes.
The original operators are $a:Y\to Y$ and $b:X\to X$.
Let $r:Y\to X$ be surjective, write $\chi_r:Y/\ker r\simeq_R X$ for the
native first-isomorphism map, and suppose $r\circ a=b\circ r$. If $\bar a$
is the native operator induced by $a$ on $Y/\ker r$, then
$\chi_r\circ\bar a=b\circ\chi_r$. Both sides are checked on original
representatives, whose reader is exactly $r(y)$.

Source: derived here.
-/
theorem quotKerEquivOfSurjective_mapQ_intertwining (r : Y →ₗ[R] X)
    (hr : Function.Surjective r) (a : Y →ₗ[R] Y) (b : X →ₗ[R] X)
    (hab : r.comp a = b.comp r) :
    (r.quotKerEquivOfSurjective hr).toLinearMap.comp
        ((ker r).mapQ (ker r) a (ker_le_comap_of_intertwining r a b hab)) =
      b.comp (r.quotKerEquivOfSurjective hr).toLinearMap := by
  apply (ker r).quot_hom_ext
  intro y
  change r (a y) = b (r y)
  exact DFunLike.congr_fun hab y

/-- **An actual splitting makes its original reader surjective.**
Let $R$ be a ring, and let $X,Y$ be left $R$-modules in independent universes.
For $i:X\to Y$ and $r:Y\to X$ with $r\circ i=1_X$, every $x\in X$
has the original preimage $i(x)$. This supplies the native first-isomorphism
map without a separate surjectivity premise.

Source: derived here.
-/
theorem surjective_of_comp_eq_id (i : X →ₗ[R] Y) (r : Y →ₗ[R] X)
    (hri : r.comp i = LinearMap.id) : Function.Surjective r := by
  intro x
  refine ⟨i x, ?_⟩
  exact DFunLike.congr_fun hri x

/-- **The split projector fixes the original reader.**
Let $R$ be a ring, and let $X,Y$ be left $R$-modules in independent universes.
For an actual linear retract $r\circ i=1_X$, the projector
$e=i\circ r:Y\to Y$ satisfies $r\circ e=r$. This is an equality of the
original linear maps and uses neither a chosen complementary submodule nor a
new idempotent operator factory.

Source: derived here.
-/
theorem comp_split_projector (i : X →ₗ[R] Y) (r : Y →ₗ[R] X)
    (hri : r.comp i = LinearMap.id) : r.comp (i.comp r) = r := by
  rw [← LinearMap.comp_assoc, hri, LinearMap.id_comp]

/-- **Commuting with the split projector earns the compressed intertwining law.**
Let $R$ be a ring, and let $X,Y$ be left $R$-modules in independent universes.
For $r\circ i=1_X$ and $a\circ(i\circ r)=(i\circ r)\circ a$, let
$c_a=r\circ a\circ i:X\to X$. Then $r\circ a=c_a\circ r$.
Only the literal projector commutation is used; no multiplicative compression
map or opaque endomorphism-action premise is introduced.

Source: derived here.
-/
theorem split_projector_intertwining (i : X →ₗ[R] Y) (r : Y →ₗ[R] X)
    (hri : r.comp i = LinearMap.id) (a : Y →ₗ[R] Y)
    (ha : a.comp (i.comp r) = (i.comp r).comp a) :
    r.comp a = (r.comp (a.comp i)).comp r := by
  calc
    r.comp a = (r.comp (i.comp r)).comp a := by
      rw [comp_split_projector i r hri]
    _ = r.comp ((i.comp r).comp a) := LinearMap.comp_assoc a (i.comp r) r
    _ = r.comp (a.comp (i.comp r)) := by rw [← ha]
    _ = (r.comp (a.comp i)).comp r := by
      simp only [LinearMap.comp_assoc]

/-- **A projector-commuting operator descends through the original retract kernel.**
Let $R$ be a ring, and let $X,Y$ be left $R$-modules in independent universes.
The original maps are $i:X\to Y$, $r:Y\to X$ and $a:Y\to Y$.
For the actual linear retract $r\circ i=1_X$ and an operator $a$ commuting
with $i\circ r$, one has $a(\ker r)\subseteq\ker r$. The condition is
proved from the original maps and therefore earns the native quotient operator.

Source: derived here.
-/
theorem ker_le_comap_of_split_projector (i : X →ₗ[R] Y) (r : Y →ₗ[R] X)
    (hri : r.comp i = LinearMap.id) (a : Y →ₗ[R] Y)
    (ha : a.comp (i.comp r) = (i.comp r).comp a) :
    ker r ≤ (ker r).comap a :=
  ker_le_comap_of_intertwining r a (r.comp (a.comp i))
    (split_projector_intertwining i r hri a ha)

/-- **The original quotient operator equals literal compression in the native chart.**
Let $R$ be a ring, and let $X,Y$ be left $R$-modules in independent universes.
The original maps are $i:X\to Y$, $r:Y\to X$ and $a:Y\to Y$.
Let $r\circ i=1_X$, let $a$ commute with $i\circ r$, and put
$c_a=r\circ a\circ i$. Under the native chart
$\chi_r:Y/\ker r\simeq_R X$, the quotient operator $\bar a$ satisfies
$\chi_r\circ\bar a=c_a\circ\chi_r$. The chart is the existing native
first-isomorphism map; all kernel invariance and surjectivity inputs are earned.

Source: derived here.
-/
theorem quotKerEquivOfSurjective_split_projector (i : X →ₗ[R] Y) (r : Y →ₗ[R] X)
    (hri : r.comp i = LinearMap.id) (a : Y →ₗ[R] Y)
    (ha : a.comp (i.comp r) = (i.comp r).comp a) :
    (r.quotKerEquivOfSurjective (surjective_of_comp_eq_id i r hri)).toLinearMap.comp
        ((ker r).mapQ (ker r) a (ker_le_comap_of_split_projector i r hri a ha)) =
      (r.comp (a.comp i)).comp
        (r.quotKerEquivOfSurjective (surjective_of_comp_eq_id i r hri)).toLinearMap :=
  quotKerEquivOfSurjective_mapQ_intertwining r (surjective_of_comp_eq_id i r hri)
    a (r.comp (a.comp i)) (split_projector_intertwining i r hri a ha)

end LinearMap
