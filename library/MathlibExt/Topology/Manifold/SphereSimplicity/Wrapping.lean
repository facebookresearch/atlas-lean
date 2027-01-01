/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# A periodic local homeomorphism

Wrap one horizontal coordinate at a time with the remaining real coordinate
using complex exponentiation. Each step discards one integer period.
-/

public noncomputable section

namespace MathlibExt.Topology.Manifold.SphereSimplicity

open Set

private lemma local_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → X} {g : Y → Y} (hf : IsLocalHomeomorph f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (Prod.map f g) := by
  rintro ⟨x, y⟩
  obtain ⟨a, ha, rfl⟩ := hf x
  obtain ⟨b, hb, rfl⟩ := hg y
  exact ⟨a.prod b, ⟨ha, hb⟩, rfl⟩

private def polar (x : ℝ × ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (Complex.exp (Complex.equivRealProdCLM.symm x))

private lemma polar_local : IsLocalHomeomorph polar := by
  have he : IsLocalHomeomorph Complex.exp :=
    (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℂ)))).isOpenEmbedding_subtypeVal
      |>.isLocalHomeomorph.comp Complex.isCoveringMap_exp.isLocalHomeomorph
  let e := Complex.equivRealProdCLM.toHomeomorph
  exact e.isLocalHomeomorph.comp (he.comp e.symm.isLocalHomeomorph)

private lemma polar_period (t u : ℝ) (k : ℤ) :
    polar (t, u + k * (2 * Real.pi)) = polar (t, u) := by
  unfold polar
  rw [Complex.equivRealProdCLM_symm_apply, Complex.equivRealProdCLM_symm_apply]
  dsimp
  push_cast
  rw [show (t : ℂ) + (u + k * (2 * (Real.pi : ℂ))) * Complex.I =
      t + u * Complex.I + k • (2 * (Real.pi : ℂ) * Complex.I) by rw [zsmul_eq_mul]; ring,
    Complex.exp_periodic.zsmul]

private abbrev Horiz (n : ℕ) := Fin n → ℝ

private def split (n : ℕ) : (Horiz (n + 1) × ℝ) ≃ₜ (Horiz n × ℝ × ℝ) :=
  let e := (Fin.consEquivL ℝ (fun _ : Fin (n + 1) => ℝ)).toHomeomorph.symm
  ((e.trans (Homeomorph.prodComm _ _)).prodCongr (Homeomorph.refl ℝ)).trans
    ((Homeomorph.prodAssoc _ _ _).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.prodComm _ _)))

private lemma wrap (n : ℕ) :
    ∃ q : Horiz n × ℝ → Horiz n × ℝ, IsLocalHomeomorph q ∧
      ∀ (x : Horiz n) (t : ℝ) (k : Fin n → ℤ),
        q ((fun i => x i + k i * (2 * Real.pi)), t) = q (x, t) := by
  induction n with
  | zero =>
    refine ⟨_, (Homeomorph.refl _).isLocalHomeomorph, fun x t k => ?_⟩
    exact Prod.ext (Subsingleton.elim _ _) rfl
  | succ n ih =>
    obtain ⟨q, hq, per⟩ := ih
    let a := Homeomorph.prodAssoc (Horiz n) ℝ ℝ
    let b := split n
    let c := a.trans b.symm
    refine ⟨_, c.isLocalHomeomorph.comp ((local_prod hq (Homeomorph.refl ℝ).isLocalHomeomorph).comp
      (a.symm.isLocalHomeomorph.comp ((local_prod (Homeomorph.refl _).isLocalHomeomorph
        polar_local).comp b.isLocalHomeomorph))), ?_⟩
    intro x t k
    change c (q ((fun i : Fin n => x i.succ + k i.succ * (2 * Real.pi)),
      (polar (t, x 0 + k 0 * (2 * Real.pi))).1), (polar (t, x 0 + k 0 * (2 * Real.pi))).2) =
      c (q ((fun i : Fin n => x i.succ), (polar (t, x 0)).1), (polar (t, x 0)).2)
    rw [polar_period, per (fun i => x i.succ) _ (fun i => k i.succ)]

/-- On the product of `ℝⁿ` with the line, for any natural `n`, there is a local
homeomorphism to itself and a compact set meeting the orbit of every point
of absolute height at most twelve under isometries preserving that map. -/
theorem wrapping (n : ℕ) :
    ∃ (q : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ) (K : Set ((Fin n → ℝ) × ℝ)),
      IsLocalHomeomorph q ∧ IsCompact K ∧
        ∀ x : (Fin n → ℝ) × ℝ, |x.2| ≤ 12 →
          ∃ e : ((Fin n → ℝ) × ℝ) ≃ᵢ ((Fin n → ℝ) × ℝ), e x ∈ K ∧ ∀ y, q (e y) = q y := by
  obtain ⟨q, hq, per⟩ := wrap n
  let d := 2 * Real.pi
  have hd : 0 < d := by unfold d; positivity
  refine ⟨q, Icc 0 (fun _ => d) ×ˢ Icc (-12) 12, hq, isCompact_Icc.prod isCompact_Icc, ?_⟩
  intro x hx
  let k (i : Fin n) := -⌊x.1 i / d⌋
  let v : Horiz n × ℝ := (fun i => k i * d, 0)
  refine ⟨IsometryEquiv.addRight v, ?_, ?_⟩
  · change (x + v).1 ∈ Icc 0 (fun _ => d) ∧ (x + v).2 ∈ Icc (-12) 12
    have hi (i : Fin n) : 0 ≤ x.1 i + k i * d ∧ x.1 i + k i * d ≤ d := by
      have h₁ := (le_div_iff₀ hd).mp (Int.floor_le (x.1 i / d))
      have h₂ := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (x.1 i / d))
      unfold k
      rw [Int.cast_neg]
      constructor <;> linarith
    exact ⟨⟨fun i => (hi i).1, fun i => (hi i).2⟩, by simpa [v] using abs_le.mp hx⟩
  · intro y
    change q (y.1 + v.1, y.2 + 0) = q y
    rw [add_zero]
    exact per y.1 y.2 k

end MathlibExt.Topology.Manifold.SphereSimplicity
