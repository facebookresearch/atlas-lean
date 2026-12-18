/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd
public import MathlibExt.CategoryTheory.Preadditive.EndHomOperators
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Actual target-functor transport of native end-Hom operators

An additive target functor uses its native integer-linear Hom map and its
canonical End-ring map. They intertwine actual postcomposition operators.
If the functor is faithful, zero and power-kernel conditions are reflected;
operator ranges always map into the target ranges, and fullness gives the
actual reverse range inclusion.

No exactness assumption or noncommutative scalar-linear functor structure
is needed. Source and target category universes remain independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE uD vD

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : E ⥤ D) [H.Additive] {X Y : E}

/-- **The actual functor Hom map intertwines native end operators.**
For \(e\in\operatorname{End}(Y)\), one has
\(H_*\circ P_e=P_{H_*e}\circ H_*\).

**Context.** The two maps are the native \(H.mapLinearMap\) over
\(\mathbb Z\) and native \(H.mapEnd\), earned from the given additive functor.

Source: derived here. -/
theorem mapLinearMap_postOperator (e : End Y) :
    (H.mapLinearMap ℤ).comp (postOperator X e) =
      (postOperator (H.obj X) (H.mapEndRingHom Y e)).comp (H.mapLinearMap ℤ) := by
  ext f
  exact H.map_comp f e.asHom

/-- **The native target functor preserves the actual endomorphism powers.**
For every \(n\), \(H(e^n).asHom=H(e).asHom^n\), read through the
canonical End-ring map and original Hom morphisms.

**Context.** The equality is preservation of powers by the native
monoid homomorphism; it does not introduce a second end-ring factory.

Source: derived here. -/
theorem mapEnd_pow_asHom (e : End Y) (n : ℕ) :
    H.map ((e ^ n).asHom) = ((H.mapEndRingHom Y e) ^ n).asHom := by
  exact congrArg End.asHom ((H.mapEndRingHom Y).map_pow e n)

/-- **The actual functor map retains a postcomposition test.**
For \(f:X\to Y\), one has \(H(P_e(f))=P_{H(e)}(H(f))\).

**Context.** The original morphism and endomorphism are retained at
their native endpoints in the two preadditive categories.

Source: derived here. -/
theorem map_postOperator (e : End Y) (f : X ⟶ Y) :
    H.map (postOperator X e f) = postOperator (H.obj X) (H.mapEndRingHom Y e) (H.map f) := by
  exact H.map_comp f e.asHom

/-- **A faithful actual target functor reflects zero of end-Hom tests.**
If \(H\) is faithful, then \(P_{H(e)}(H(f))=0\iff P_e(f)=0\).

**Context.** Additivity preserves the original zero morphism, and
faithfulness reflects its equality; no exactness condition is inferred.

Source: derived here. -/
theorem mapped_postOperator_zero_iff [H.Faithful] (e : End Y) (f : X ⟶ Y) :
    postOperator (H.obj X) (H.mapEndRingHom Y e) (H.map f) = 0 ↔ postOperator X e f = 0 := by
  rw [← map_postOperator]
  constructor
  · intro h
    apply H.map_injective
    rw [h, H.map_zero]
  · intro h
    rw [h, H.map_zero]

/-- **The actual target power kernel pulls back to the original power kernel.**
For a faithful \(H\), the kernel of \(P_{H(e)^n}\) pulls back along
the native Hom map to \(\ker P_{e^n}\).

**Context.** The kernels are the existing integer submodules; the
actual native End power is used on both sides.

Source: derived here. -/
theorem ker_mapped_postOperator_pow_comap [H.Faithful] (e : End Y) (n : ℕ) :
    (postOperator (H.obj X) ((H.mapEndRingHom Y e) ^ n)).ker.comap (H.mapLinearMap ℤ) =
      (postOperator X (e ^ n)).ker := by
  apply Submodule.ext
  intro f
  change postOperator (H.obj X) ((H.mapEndRingHom Y e) ^ n) (H.map f) = 0 ↔
    postOperator X (e ^ n) f = 0
  rw [← (H.mapEndRingHom Y).map_pow]
  exact mapped_postOperator_zero_iff H (e ^ n) f

/-- **Actual operator ranges map into the target operator range.**
The image under \(H_*\) of \(\operatorname{range}P_e\) lies in
\(\operatorname{range}P_{H(e)}\).

**Context.** An actual source Hom witness is sent to its actual target
Hom witness; fullness or expected range surjectivity is not required.

Source: derived here. -/
theorem range_postOperator_map_le (e : End Y) :
    (postOperator X e).range.map (H.mapLinearMap ℤ) ≤
      (postOperator (H.obj X) (H.mapEndRingHom Y e)).range := by
  rintro f ⟨g, ⟨a, rfl⟩, rfl⟩
  exact ⟨H.map a, (map_postOperator H e a).symm⟩

/-- **A full actual target functor gives equality of the two operator ranges.**
If \(H\) is full, then \(H_*(\operatorname{range}P_e)=
\operatorname{range}P_{H(e)}\).

**Context.** Fullness supplies an actual original Hom preimage for
every target range witness; no coefficient-natural lift is manufactured.

Source: derived here. -/
theorem range_postOperator_map_eq [H.Full] (e : End Y) :
    (postOperator X e).range.map (H.mapLinearMap ℤ) =
      (postOperator (H.obj X) (H.mapEndRingHom Y e)).range := by
  apply le_antisymm (range_postOperator_map_le H e)
  rintro f ⟨a, rfl⟩
  refine ⟨postOperator X e (H.preimage a), ⟨H.preimage a, rfl⟩, ?_⟩
  change H.map (postOperator X e (H.preimage a)) =
    postOperator (H.obj X) (H.mapEndRingHom Y e) a
  rw [map_postOperator, H.map_preimage]

end MathlibExt.EndHom
