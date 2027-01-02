/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.RingTheory.DeltaRing
import MathlibExt.AlgebraicGeometry.DirectSummandDeltaFrobenius

/-!
# The direct limit of a `δ`-ring along its Frobenius lift

For a `δ`-ring `B`, the direct limit of the sequence `B → B → B → ⋯` whose maps are the Frobenius
lift carries a `δ`-structure, its Frobenius lift is bijective, and the map from `B` is compatible
with `δ`; its kernel consists of the elements killed by an iterate of the Frobenius lift.

Source: B. Bhatt and P. Scholze, *Prisms and prismatic cohomology* (arXiv:1905.08229v4, 2022,
Lemma 3.9).
-/

open MathlibExt.RingTheory

namespace DirectSummandAux.Internal

universe u

namespace DeltaPerfection

variable (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] [DeltaRing p B]

/-- The transition maps of the system: iterates of the Frobenius lift. -/
private noncomputable def trans (i j : ℕ) (_ : i ≤ j) : B →+* B :=
  (DeltaRing.frobenius p B) ^ (j - i)

private theorem trans_apply (i j : ℕ) (h : i ≤ j) (x : B) :
    trans p B i j h x = (DeltaRing.frobenius p B)^[j - i] x := by
  rw [trans, RingHom.coe_pow]

private instance instDirectedSystemTrans :
    DirectedSystem (fun _ : ℕ => B) (fun i j h => ⇑(trans p B i j h)) where
  map_self i x := by rw [trans_apply, Nat.sub_self, Function.iterate_zero_apply]
  map_map k j i hij hjk x := by
    rw [trans_apply, trans_apply, trans_apply, ← Function.iterate_add_apply,
      show k - j + (j - i) = k - i by omega]

/-- The direct limit of `B` along its Frobenius lift. -/
private abbrev Lim : Type u := DirectLimit (fun _ : ℕ => B) (trans p B)

/-- The map from the `i`-th copy of `B` to the direct limit. -/
private noncomputable def ι (i : ℕ) : B →+* Lim p B where
  toFun x := (⟦⟨i, x⟩⟧ : Lim p B)
  map_one' := (DirectLimit.one_def (f := trans p B) i).symm
  map_mul' x y := (DirectLimit.mul_def (f := trans p B) i x y).symm
  map_zero' := (DirectLimit.zero_def (f := trans p B) i).symm
  map_add' x y := (DirectLimit.add_def (f := trans p B) i x y).symm

private theorem ι_def (i : ℕ) (x : B) : ι p B i x = (⟦⟨i, x⟩⟧ : Lim p B) := rfl

/-- Iterates of the Frobenius lift commute with `δ`. -/
private theorem pow_delta (n : ℕ) (x : B) :
    (DeltaRing.frobenius p B ^ n) (DeltaRing.delta p x) =
      DeltaRing.delta p ((DeltaRing.frobenius p B ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RingHom.coe_pow] at ih ⊢
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, delta_frobenius]

/-- The `δ`-operation of the direct limit. -/
private noncomputable def deltaLim : Lim p B → Lim p B :=
  DirectLimit.map (trans p B) (trans p B) (fun _ => DeltaRing.delta p)
    (fun i j _ x => pow_delta p B (j - i) x)

private theorem deltaLim_ι (i : ℕ) (x : B) :
    deltaLim p B (ι p B i x) = ι p B i (DeltaRing.delta p x) :=
  rfl

private noncomputable instance instDeltaRingLim : DeltaRing p (Lim p B) where
  delta := deltaLim p B
  delta_zero := by rw [← map_zero (ι p B 0), deltaLim_ι, DeltaRing.delta_zero, map_zero]
  delta_one := by rw [← map_one (ι p B 0), deltaLim_ι, DeltaRing.delta_one, map_zero]
  delta_add z w := by
    obtain ⟨i, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ z w
    rw [← ι_def, ← ι_def, ← map_add, deltaLim_ι, deltaLim_ι, deltaLim_ι, DeltaRing.delta_add,
      map_add, map_add, DeltaRing.map_addCorrection]
  delta_mul z w := by
    obtain ⟨i, x, y, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ z w
    rw [← ι_def, ← ι_def, ← map_mul, deltaLim_ι, deltaLim_ι, deltaLim_ι, DeltaRing.delta_mul,
      map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_natCast]

private theorem delta_ι (i : ℕ) (x : B) :
    DeltaRing.delta p (ι p B i x) = ι p B i (DeltaRing.delta p x) := rfl

private theorem frobenius_ι (i : ℕ) (x : B) :
    DeltaRing.frobenius p (Lim p B) (ι p B i x) = ι p B i (DeltaRing.frobenius p B x) := by
  rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, delta_ι, map_add, map_pow, map_mul,
    map_natCast]

private theorem ι_frobenius_succ (i : ℕ) (x : B) :
    ι p B (i + 1) (DeltaRing.frobenius p B x) = ι p B i x := by
  have h := DirectLimit.mk_apply (f := trans p B) i (i + 1) x (Nat.le_succ i)
  rw [trans_apply, show i + 1 - i = 1 by omega, Function.iterate_one] at h
  rw [ι_def, ι_def]
  exact h

private theorem frobenius_ι_succ (i : ℕ) (x : B) :
    DeltaRing.frobenius p (Lim p B) (ι p B (i + 1) x) = ι p B i x := by
  rw [frobenius_ι, ι_frobenius_succ]

private theorem iterate_frobenius_ι (n : ℕ) (x : B) :
    (DeltaRing.frobenius p (Lim p B))^[n] (ι p B n x) = ι p B 0 x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, frobenius_ι_succ, ih]

private theorem ι_eq_zero_iff (i : ℕ) (x : B) :
    ι p B i x = 0 ↔ ∃ k, ∃ h : i ≤ k, trans p B i k h x = 0 := by
  rw [ι_def]
  exact DirectLimit.exists_eq_zero (f := trans p B) ⟨i, x⟩

private theorem frobenius_bijective : Function.Bijective (DeltaRing.frobenius p (Lim p B)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk _ z
    rw [← ι_def] at hz ⊢
    rw [frobenius_ι, ι_eq_zero_iff] at hz
    obtain ⟨k, hik, hk⟩ := hz
    refine (ι_eq_zero_iff p B i x).mpr ⟨k + 1, hik.trans (Nat.le_succ k), ?_⟩
    have e : trans p B i (k + 1) (hik.trans (Nat.le_succ k)) x =
        trans p B i k hik (DeltaRing.frobenius p B x) := by
      rw [trans_apply, trans_apply, show k + 1 - i = k - i + 1 by omega,
        Function.iterate_succ_apply]
    rw [e, hk]
  · obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk _ z
    exact ⟨ι p B (i + 1) x, (frobenius_ι_succ p B i x).trans (ι_def p B i x)⟩

end DeltaPerfection

open DeltaPerfection in
/-- The direct limit of a `δ`-ring along its Frobenius lift, as a `δ`-ring. -/
public theorem exists_delta_perfection (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B]
    [DeltaRing p B] :
    ∃ (C : Type u) (_ : CommRing C) (_ : DeltaRing p C) (g : B →+* C),
      (∀ x, g (DeltaRing.delta p x) = DeltaRing.delta p (g x)) ∧
      Function.Bijective (DeltaRing.frobenius p C) ∧
      (∀ c : C, ∃ (n : ℕ) (x : B), (DeltaRing.frobenius p C)^[n] c = g x) ∧
      (∀ x : B, g x = 0 ↔ ∃ n, (DeltaRing.frobenius p B)^[n] x = 0) := by
  refine ⟨Lim p B, inferInstance, inferInstance, ι p B 0, fun x => (delta_ι p B 0 x).symm,
    frobenius_bijective p B, fun c => ?_, fun x => ?_⟩
  · obtain ⟨n, x, rfl⟩ := DirectLimit.exists_eq_mk _ c
    exact ⟨n, x, by rw [← ι_def]; exact iterate_frobenius_ι p B n x⟩
  · rw [ι_eq_zero_iff]
    constructor
    · rintro ⟨k, hk, hk0⟩
      refine ⟨k, ?_⟩
      rwa [trans_apply, Nat.sub_zero] at hk0
    · rintro ⟨n, hn⟩
      refine ⟨n, Nat.zero_le n, ?_⟩
      rwa [trans_apply, Nat.sub_zero]

end DirectSummandAux.Internal
