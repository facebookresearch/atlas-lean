/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Amplification
import MathlibExt.GroupTheory.QuasiIdentityBasisFiniteGroupKourovka5Problem50.Collinear

/-!
# Persistence of an invisible central element

Summing the alternating terms on matching positions cancels every isotropic test but retains
the original central value. Under any map into the plane group the resulting determinant sum
is decomposable. It can thus be tested by a homomorphism from the original group.
-/

namespace MathlibExt.GroupTheory.GroupQuasiIdentityBasis.Twist

local notation "𝔽" => ZMod 3

variable {V W : Type} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]

private def slot {d : ℕ} (j : Fin (d + 1)) : V →ₗ[𝔽] (Fin (d + 1) → V) :=
  LinearMap.pi fun i => if i = j then LinearMap.id else 0

private lemma slot_apply {d : ℕ} (j i : Fin (d + 1)) (v : V) :
    slot j v i = if i = j then v else 0 := by by_cases h : i = j <;> simp [slot, h]

private lemma read_slot {d : ℕ} (t : Probe V d) (j : Fin (d + 1)) (v : V) :
    planarEval t (slot j v) = t.1.val j • (t.2.1 v, t.2.2 v) := by
  have hsum : atCovector t.1.val (slot j v) = t.1.val j • v := by
    simp [atCovector_apply, slot_apply, smul_ite]
  change (t.2.1 (atCovector t.1.val (slot j v)), t.2.2 (atCovector t.1.val (slot j v))) = _
  simp [hsum]

private lemma slot_same {d : ℕ} (B : Twist V W) (j k : Fin (d + 1)) (v : V) :
    (B.amplify d).op (slot j v) (slot k v) = 0 := by
  apply Prod.ext
  · change B.op (slot j v 0) (slot k v 0) = 0
    rw [slot_apply, slot_apply]
    split <;> split <;> simp [B.alt]
  · funext t
    change plane.op (planarEval t (slot j v)) (planarEval t (slot k v)) = 0
    simp only [read_slot, map_smul, LinearMap.smul_apply, plane.alt, smul_zero]

private lemma sum_slot (B : Twist V W) (d : ℕ) (v w : V) :
    ∑ j : Fin (d + 1), (B.amplify d).op (slot j v) (slot j w) = (B.op v w, 0) := by
  apply Prod.ext
  · change (∑ j : Fin (d + 1), (B.amplify d).op (slot j v) (slot j w)).1 = B.op v w
    rw [Prod.fst_sum]
    change ∑ j : Fin (d + 1), B.op (slot j v 0) (slot j w 0) = B.op v w
    rw [Finset.sum_eq_single 0]
    · simp [slot_apply]
    · intro b hb hne
      simp [slot_apply, hne.symm]
    · simp
  · funext t
    rw [Prod.snd_sum, Finset.sum_apply]
    change (∑ j, plane.op (planarEval t (slot j v)) (planarEval t (slot j w))) = 0
    simp only [read_slot, map_smul, LinearMap.smul_apply, smul_smul,
      ← sq, ← Finset.sum_smul, t.1.property, zero_smul]

/-- **An invisible element remains invisible after amplification.** If every homomorphism to the
plane group kills $(0,w)$, every homomorphism from the enlarged group to the plane group kills
the central element with original component $w$ and all test components zero. -/
public theorem kills_amplified (B : Twist V W) (d : ℕ) (w : W)
    (hw : ∀ f : B.Space →* plane.Space, f ⟨0, w⟩ = 1)
    (f : (B.amplify d).Space →* plane.Space) : f ⟨0, w, 0⟩ = 1 := by
  let D := B.amplify d
  let L := D.linearize plane f
  let T : W →ₗ[𝔽] (𝔽 × 𝔽) × 𝔽 := (L.comp (LinearMap.inr ..)).comp (LinearMap.inl ..)
  let A (j : Fin (d + 1)) : V →ₗ[𝔽] 𝔽 × 𝔽 :=
    ((LinearMap.fst ..).comp (L.comp (LinearMap.inl ..))).comp (slot j)
  have entry (j k : Fin (d + 1)) (v u : V) :
      L (0, D.op (slot j v) (slot k u)) = (0, plane.op (A j v) (A k u)) :=
    D.linearize_op plane f _ _
  have isot (j k : Fin (d + 1)) (v : V) : plane.op (A j v) (A k v) = 0 := by
    have h := congrArg Prod.snd (entry j k v v)
    rw [slot_same] at h
    exact (congrArg Prod.snd (map_zero L)).symm.trans h |>.symm
  have trace (v u : V) : T (B.op v u) = (0, ∑ j, plane.op (A j v) (A j u)) := by
    let LC := L.comp (LinearMap.inr 𝔽 _ _)
    have h := congrArg LC (sum_slot B d v u)
    rw [map_sum] at h
    calc
      _ = ∑ j, L (0, D.op (slot j v) (slot j u)) := h.symm
      _ = _ := by
        simp only [entry]
        apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have test (P : V →ₗ[𝔽] 𝔽 × 𝔽) (q : W →ₗ[𝔽] 𝔽)
      (hp : ∀ v u, q (B.op v u) = plane.op (P v) (P u)) : q w = 0 :=
    congrArg Space.bot (hw (B.map plane P q hp))
  have ht : (T w).1 = 0 := (Module.forall_dual_apply_eq_zero_iff 𝔽 _).1 fun l =>
    test 0 ((l.comp (LinearMap.fst ..)).comp T) (fun v u => by simp [trace])
  obtain ⟨p, q, hpq⟩ := exists_forms_of_pointwise_collinear A isot
  have hb : (T w).2 = 0 := test (p.prod q) ((LinearMap.snd ..).comp T) (fun v u =>
    (congrArg Prod.snd (trace v u)).trans (hpq v u))
  exact (coords plane).injective (Prod.ext ht hb)

end MathlibExt.GroupTheory.GroupQuasiIdentityBasis.Twist
