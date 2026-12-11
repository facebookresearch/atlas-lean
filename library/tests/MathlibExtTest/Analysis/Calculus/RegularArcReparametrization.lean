/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.RegularArcReparametrization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

open RegularArcReparametrization Set Function
open scoped RealInnerProductSpace

private abbrev J := Icc (0 : ℝ) 1

-- Doubling the velocity of a straight-line curve changes the clock derivative, not the trace.
example : HasDerivWithinAt (fun s : ℝ => s ^ 2) 2 (Icc 1 2) 1 := by
  let α := fun t : ℝ => 3 * t
  have hD : HasDerivAt α 3 1 := by simpa [α] using (hasDerivAt_id' (1 : ℝ)).const_mul 3
  have hG : HasDerivAt (fun s : ℝ => 3 * s ^ 2) 6 1 := by
    convert (hasDerivAt_pow 2 (1 : ℝ)).const_mul 3 using 1; norm_num
  have h := hasDerivWithinAt_timeChange (S := Icc (1 : ℝ) 2) (T := univ)
    (h := fun s : ℝ => s ^ 2) (α := α) (γ := fun s => 3 * s ^ 2) (s := 1) (v := 3) (w := 6)
    (by norm_num) (mapsTo_univ _ _) (by fun_prop) (fun _ _ => rfl)
    (by simpa using hD) (by norm_num) hG.hasDerivWithinAt
  convert h using 1; norm_num [RCLike.inner_apply]

-- Regularity is inherited even if neither curve is assumed injective in the factorization lemma.
example : ContDiffOn ℝ 1 (fun s : ℝ => 1 - s) J ∧
    ∀ s ∈ J, derivWithin (fun t : ℝ => 1 - t) J s ≠ 0 := by
  let γ := fun t : ℝ => 1 - t
  have hu := uniqueDiffOn_Icc (a := (0 : ℝ)) (b := 1) zero_lt_one
  have hmaps : MapsTo γ J J := by intro x hx; exact ⟨sub_nonneg.mpr hx.2, by linarith [hx.1]⟩
  apply regular_timeChange hu hu (α := id) (γ := γ) (h := γ) (by fun_prop) (by dsimp [γ]; fun_prop)
  · intro x hx; rw [(hasDerivAt_id x).hasDerivWithinAt.derivWithin (hu x hx)]; norm_num
  · intro x hx
    rw [show derivWithin γ J x = -1 from
      ((hasDerivAt_id' x).const_sub 1).hasDerivWithinAt.derivWithin (hu x hx)]
    norm_num
  · exact hmaps
  · dsimp [γ]; fun_prop
  · exact fun _ _ => rfl

-- Two opposite traversals of the same segment have a unique clock on [0,1]. In particular,
-- it exchanges the endpoints and its one-sided derivative at the left endpoint equals −1.
example : ∃ h : ℝ → ℝ, BijOn h J J ∧ ContDiffOn ℝ 1 h J ∧
    h 0 = 1 ∧ h 1 = 0 ∧ derivWithin h J 0 = -1 := by
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let α := fun t : ℝ => t • u
  let γ := fun s : ℝ => (1 - s) • u
  let k := fun t : ℝ => 1 - t
  have hu : u ≠ 0 := by simp [u]
  have ha (t) : HasDerivAt α u t := by simpa [α] using (hasDerivAt_id' t).smul_const u
  have hg (s) : HasDerivAt γ (-u) s := by
    simpa [γ] using ((hasDerivAt_id' s).const_sub 1).smul_const u
  have huJ := uniqueDiffOn_Icc (a := (0 : ℝ)) (b := 1) zero_lt_one
  have hkm : MapsTo k J J := by
    intro t ht; exact ⟨sub_nonneg.mpr ht.2, by dsimp [k]; linarith [ht.1]⟩
  have hai : Injective α := by
    intro s t he; simpa [α, u] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) he
  have hgi : InjOn γ J := by
    intro s _ t _ he; have he' : 1 - s = 1 - t := hai he; linarith
  have himg : γ '' J = α '' J := by
    ext p; constructor
    · rintro ⟨s, hs, rfl⟩; exact ⟨k s, hkm hs, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨k t, hkm ht, by simp [γ, k, α]⟩
  obtain ⟨h, hb, hC, -, -, huniq⟩ := exists_reparametrization (a := 0) (b := 1) (c := 0) (d := 1)
    zero_lt_one zero_lt_one (γ := γ) (α := α) (by dsimp [γ]; fun_prop) (by dsimp [α]; fun_prop)
    hgi hai.injOn (fun s hs => by rw [(hg s).hasDerivWithinAt.derivWithin (huJ s hs)]; simp [hu])
    (fun t ht => by rw [(ha t).hasDerivWithinAt.derivWithin (huJ t ht)]; exact hu) himg
  have he := huniq k hkm (fun _ _ => rfl)
  have h0 : (0 : ℝ) ∈ J := by norm_num [J]
  have h1 : (1 : ℝ) ∈ J := by norm_num [J]
  refine ⟨h, hb, hC, by simpa [k] using (he h0).symm, by simpa [k] using (he h1).symm, ?_⟩
  rw [derivWithin_congr he.symm (he h0).symm]
  exact ((hasDerivAt_id' (0 : ℝ)).const_sub 1).hasDerivWithinAt.derivWithin (huJ 0 h0)
