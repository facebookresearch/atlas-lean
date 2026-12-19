/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.Terracini
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # Tests for Terracini's lemma -/

open MvPolynomial MathlibExt.AlgebraicGeometry.AffineTangent
open WantedExt.AlgebraicGeometry.TerraciniWanted

noncomputable section

variable {k : Type*} [Field k]

private def axisIdeal (i : Fin 2) : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {X i}

private def axis (i : Fin 2) : Set (Fin 2 → k) :=
  zeroLocus k (axisIdeal (k := k) i)

private lemma axis_prime (i : Fin 2) : (axisIdeal (k := k) i).IsPrime := by
  simpa [axisIdeal] using (span_X_image_isPrime (R := k) ({i} : Set (Fin 2)))

private lemma vanishingIdeal_axis [IsAlgClosed k] (i : Fin 2) :
    vanishingIdeal k (axis (k := k) i) = axisIdeal i := by
  let : (axisIdeal (k := k) i).IsPrime := axis_prime i
  exact IsPrime.vanishingIdeal_zeroLocus (K := k) _

private lemma mem_axis (i : Fin 2) (p : Fin 2 → k) : p ∈ axis i ↔ p i = 0 := by
  simp [axis, axisIdeal, zeroLocus_span]

private lemma mem_tangent_axis [IsAlgClosed k] (i : Fin 2) {p v : Fin 2 → k} (hp : p ∈ axis i) :
    v ∈ tangentSet (axis i) p ↔ v i = 0 := by
  rw [tangentSet, vanishingIdeal_axis, axisIdeal, tangentIdeal_span]
  · simp
  · simpa using (mem_axis i p).mp hp

-- Each factor has a coordinate line as its tangent space. Their sum spans the plane,
-- and every vector of the image tangent can be lifted along the two specified axes.
example [IsAlgClosed k] [CharZero k] :
    ∃ F : MvPolynomial (Fin 2 ⊕ Fin 2) k,
      (∃ p q : Fin 2 → k, p 0 = 0 ∧ q 1 = 0 ∧ eval (Sum.elim p q) F ≠ 0) ∧
      ∀ (p q : Fin 2 → k), p 0 = 0 → q 1 = 0 → eval (Sum.elim p q) F ≠ 0 →
        tangentSet (additionImageClosure (axis 0) (axis 1)) (p + q) = ⊤ ∧
        ∀ v ∈ tangentSet (additionImageClosure (axis 0) (axis 1)) (p + q),
          ∃ a b : Fin 2 → k, a 0 = 0 ∧ b 1 = 0 ∧ a + b = v := by
  have hne (i : Fin 2) : (axis (k := k) i).Nonempty := ⟨0, (mem_axis i 0).mpr rfl⟩
  have hprime (i : Fin 2) : (vanishingIdeal k (axis (k := k) i)).IsPrime := by
    rw [vanishingIdeal_axis]
    exact axis_prime i
  obtain ⟨F, ⟨p, hp, q, hq, hF⟩, hopen⟩ :=
    terracini (axis 0) (axis 1) (zariskiClosure_zeroLocus _).symm
      (zariskiClosure_zeroLocus _).symm (hne 0) (hne 1) (hprime 0) (hprime 1)
  refine ⟨F, ⟨p, q, (mem_axis 0 p).mp hp, (mem_axis 1 q).mp hq, hF⟩, ?_⟩
  intro p q hp hq hF
  have hp' := (mem_axis 0 p).mpr hp
  have hq' := (mem_axis 1 q).mpr hq
  rw [hopen p hp' q hq' hF]
  constructor
  · apply eq_top_iff.mpr
    intro v _
    refine Submodule.mem_sup.mpr ⟨Function.update v 0 0, (mem_tangent_axis 0 hp').mpr (by simp),
      Function.update v 1 0, (mem_tangent_axis 1 hq').mpr (by simp), ?_⟩
    funext i
    fin_cases i <;> simp [Pi.add_apply, Function.update]
  · intro v hv
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
    exact ⟨a, b, (mem_tangent_axis 0 hp').mp ha, (mem_tangent_axis 1 hq').mp hb, hab⟩

end
