/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Basic
import MathlibExt.RingTheory.FormalGroup.Height

open FormalGroup

example : (𝔾ₐ (R := ZMod 2)).height 2 = ⊤ := height_additive 2

example : (𝔾ₐ (R := ZMod 2)).nSeries 2 = 0 :=
  (height_eq_top_iff _ _).mp (height_additive 2)

example : (𝔾ₐ (R := ℤ)).nSeries 3 = 3 • (PowerSeries.X : PowerSeries ℤ) :=
  nSeries_additive 3

example : (𝔾ₘ (R := ZMod 2)).height 2 = 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact height_multiplicative 2

example : (𝔾ₘ (R := ZMod 3)).nSeries 3 = (PowerSeries.X : PowerSeries (ZMod 3)) ^ 3 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact nSeries_multiplicative_char 3

example {K : Type*} [Field K] {F G : FormalGroup K} (u : LawIso F G) (p : ℕ) :
    (F.nSeries p).order = (G.nSeries p).order ∧ F.height p = G.height p :=
  ⟨u.nSeries_order_eq p, u.height_eq p⟩

example {K : Type*} [Field K] (F : FormalGroup K) [F.IsComm]
    (p : ℕ) [Fact p.Prime] [CharP K p] (h : F.nSeries p ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ F.height p = k ∧ (F.nSeries p).order = ↑(p ^ k) :=
  (F.height_spec p).2.1 h

example : (𝔾ₘ (R := ZMod 2)).HasHeight 2 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨by decide⟩
  unfold HasHeight
  refine Or.inr ⟨1, le_rfl, rfl, ?_⟩
  rw [nSeries_multiplicative_char, PowerSeries.order_X_pow, pow_one]

example {K : Type*} [Field K] (p : ℕ) (hp : 0 < p) [CharP K p] (F : FormalGroup K)
    [F.IsComm] : ∃! h : ℕ∞, F.HasHeight p h :=
  (existsUnique_height K p hp F).1

example {K : Type*} [Field K] (p : ℕ) (hp : 0 < p) [CharP K p] (F G : FormalGroup K)
    [F.IsComm] [G.IsComm] (u : LawIso F G) (h : ℕ∞) :
    F.HasHeight p h ↔ G.HasHeight p h :=
  ((existsUnique_height K p hp F).2 G u).2 h
