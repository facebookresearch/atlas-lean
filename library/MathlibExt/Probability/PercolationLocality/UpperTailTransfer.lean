/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.HalfSpaceCertificate
public import MathlibExt.Probability.PercolationLocality.HeightCutoff

/-! # Passing an unrestricted high-target probability bound through local marked balls -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open StatMech MeasureTheory ProductBondPercolation Filter Topology
open ExpanderLimitPercolationThresholdAMR99Problem0027Wanted
open scoped NNReal

-- Encode an unrestricted target by giving every vertex weight at least one and the
-- target alone weight exp(1). This makes the upper half-space the whole graph.
private noncomputable def flag {V : Type*} (D : V → V → ℝ) (H : ℝ) (x y : V) : ℝ :=
  if H ≤ D x y then Real.exp 1 else 1

private theorem flagged {V : Type*} (G : SimpleGraph V) (D : V → V → ℝ) (H : ℝ) (x : V)
    (p : ℝ≥0) (hp : p ≤ 1) : halfSpaceProb G (flag D H) x p hp 1 =
      (bernoulliProductMeasure p hp).real (unrestrictedHit G D x H) := by
  have h1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hge (y : V) : 1 ≤ flag D H x y := by
    unfold flag; split <;> first | exact h1.le | exact le_rfl
  have htarget (y : V) : Real.exp 1 ≤ flag D H x y ↔ H ≤ D x y := by
    unfold flag
    split <;> rename_i h
    · exact iff_of_true le_rfl h
    · exact iff_of_false h1.not_ge h
  have he : upperGraph G (flag D H) x = G := by ext u v; simp [upper_adj,hge]
  unfold halfSpaceProb
  congr 1; ext ω
  simp only [halfSpaceEvent, unrestrictedHit, Set.mem_ofPred_eq,he,htarget]

/-- **Unrestricted marked-target transfer.** Suppose all ordered-pair weights agree under rooted
ball isomorphisms eventually at each fixed radius $r$. A common bound on the unrestricted
high-target hitting probabilities of the approximants holds on the limit graph as well.

Source: Local proof for control of high connections in the nonunimodular case; see [T.
Hutchcroft, *Locality of the critical probability for transitive graphs of exponential growth*
(§5.1)][Hutchcroft2020LocalityExponentialGrowth] for the surrounding result. -/
theorem unrestrictedHit_transfer {V : ℕ → Type*} {W : Type*} [∀ n, Countable (V n)] [Countable W]
    (Gs : ∀ n, SimpleGraph (V n)) (G : SimpleGraph W) (D : W → W → ℝ) (o : W)
    (Ds : ∀ n, V n → V n → ℝ) (os : ∀ n, V n)
    (hm : ∀ r : ℕ, ∀ᶠ n in atTop, ∃ e : ball (Gs n) (os n) r ≃g ball G o r,
      (e ⟨os n, by simp⟩ : W) = o ∧ ∀ x y, Ds n x.val y.val = D (e x).val (e y).val)
    (H ε : ℝ) (p : ℝ≥0) (hp : p ≤ 1) (hb : ∀ᶠ n in atTop,
      (bernoulliProductMeasure p hp).real (unrestrictedHit (Gs n) (Ds n) (os n) H) ≤ ε) :
    (bernoulliProductMeasure p hp).real (unrestrictedHit G D o H) ≤ ε := by
  rw [← flagged G D]
  apply le_of_tendsto (tendsto_ballHalfProb G (flag D H) o 1 p hp) (Eventually.of_forall ?_)
  intro r
  obtain ⟨n,⟨e,he,hD⟩,hle⟩ := ((hm r).and hb).exists
  let X : {z // (Gs n).dist (os n) z ≤ r} := ⟨os n,by simp⟩
  have heo : e X = ⟨o,by simp⟩ := Subtype.ext he
  have hh := halfSpaceProb_iso e (fun a b => flag (Ds n) H a.val b.val)
    (fun a b => flag D H a.val b.val) X (fun z => by unfold flag; rw [hD]) p hp 1
  rw [heo] at hh
  exact hh.symm.le.trans ((ballHalfProb_le (Gs n) (flag (Ds n) H) (os n) p hp 1 r).trans
    ((flagged (Gs n) (Ds n) H (os n) p hp).le.trans hle))

end MathlibExt.Probability.PercolationLocality
