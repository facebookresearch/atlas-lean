/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.PercolationLocality.ModularRatio
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.Group.Action.Prod

/-! # Tilted mass transport for transitive actions with finite suborbits -/

@[expose] public section

namespace MathlibExt.Probability.PercolationLocality

open MulAction
open scoped ENNReal

variable (Γ : Type*) [Group Γ] {V : Type*} [MulAction Γ V]

private abbrev pairClass (x y : V) : orbitRel.Quotient Γ (V × V) := Quotient.mk _ (x, y)

variable {Γ} in
private theorem class_iff {o v x y : V} : pairClass Γ x y = pairClass Γ o v ↔
    ∃ g : Γ, g • o = x ∧ g • v = y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h
    exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩
  · rintro ⟨g, hx, hy⟩
    exact Quotient.sound ⟨g, Prod.ext hx hy⟩

private theorem row_fiber (o v : V) :
    (pairClass Γ o) ⁻¹' {pairClass Γ o v} = suborbit Γ o v := by
  ext y
  change pairClass Γ o y = pairClass Γ o v ↔ y ∈ suborbit Γ o v
  rw [class_iff, mem_orbit_iff]
  exact ⟨fun ⟨g, h, h'⟩ => ⟨⟨g, h⟩, h'⟩, fun ⟨g, h⟩ => ⟨g.val, g.property, h⟩⟩

private theorem col_fiber (o v : V) :
    (fun x => pairClass Γ x o) ⁻¹' {pairClass Γ v o} = suborbit Γ o v := by
  ext x
  change pairClass Γ x o = pairClass Γ v o ↔ x ∈ suborbit Γ o v
  rw [class_iff, mem_orbit_iff]
  exact ⟨fun ⟨g, h, h'⟩ => ⟨⟨g, h'⟩, h⟩, fun ⟨g, h⟩ => ⟨g.val, h, g.property⟩⟩

private theorem fiber_sum {S : Set V} (hS : S.Finite) (f : V → ℝ≥0∞) {c : ℝ≥0∞}
    (hf : ∀ z ∈ S, f z = c) : ∑' z : S, f z = (S.ncard : ℝ≥0∞) * c := by
  classical
  let finiteFiber : Fintype S := hS.fintype
  simp only [tsum_fintype, fun z : S => hf z z.property, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

private theorem scale_ratio (a b : ℕ) (hb : b ≠ 0) :
    (b : ℝ≥0∞) * ENNReal.ofReal ((a : ℝ) / b) = a := by
  rw [← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hb), ENNReal.ofReal_natCast]

/-- **Tilted mass transport.** For a transitive group action with finite stabilizer suborbits
and any invariant nonnegative extended-real transport $F$, the mass sent by $o$ equals the
mass received at $o$ with each term multiplied by $\Delta(o,x)$. This permits infinite total
mass on both sides.

Source: Group-action form of the tilted mass-transport identity in [T. Hutchcroft, *Nonuniqueness
and mean-field criticality for percolation on nonunimodular transitive graphs*
(§1.1)][Hutchcroft2020NonunimodularPercolation], proved here by summing over stabilizer orbits.
-/
theorem tilted_mass_transport (ht : ∀ a b : V, ∃ g : Γ, g • a = b)
    (hfin : ∀ a b : V, (suborbit Γ a b).Finite) (F : V → V → ℝ≥0∞)
    (hinv : ∀ (g : Γ) a b, F (g • a) (g • b) = F a b) (o : V) :
    ∑' x, F o x = ∑' x, F x o * ENNReal.ofReal (modularRatio Γ o x) := by
  let R := pairClass Γ o
  let C := fun x => pairClass Γ x o
  let f := fun x => F x o * ENNReal.ofReal (modularRatio Γ o x)
  have each (q : orbitRel.Quotient Γ (V × V)) :
      ∑' z : R ⁻¹' {q}, F o z = ∑' z : C ⁻¹' {q}, f z := by
    obtain ⟨k, hk⟩ := ht q.out.1 o
    let y := k • q.out.2
    have hq : pairClass Γ o y = q :=
      ((class_iff (Γ := Γ)).mpr ⟨k, hk, rfl⟩).trans (Quotient.out_eq q)
    obtain ⟨g, hg⟩ := ht y o
    let x := g • o
    have hxq : pairClass Γ x o = q := ((class_iff (Γ := Γ)).mpr ⟨g, rfl, hg⟩).trans hq
    have hr : R ⁻¹' {q} = suborbit Γ o y := hq ▸ row_fiber Γ o y
    have hc : C ⁻¹' {q} = suborbit Γ o x := hxq ▸ col_fiber Γ o x
    have hycard : (suborbit Γ o x).ncard = (suborbit Γ y o).ncard := by
      simpa only [hg] using suborbit_card_smul Γ g y o
    have hyne := Set.ncard_ne_zero_of_mem
      (MulAction.mem_orbit_self _ : o ∈ suborbit Γ y o) (hfin y o)
    rw [fiber_sum (hr ▸ hfin o y) (F o) (c := F o y) (fun z hz => ?_),
      fiber_sum (hc ▸ hfin o x) f (c := F o y * ENNReal.ofReal (modularRatio Γ y o))
        (fun z hz => ?_)]
    · rw [hr, hc, hycard, modularRatio, mul_left_comm, scale_ratio _ _ hyne, mul_comm]
    · change pairClass Γ z o = q at hz
      obtain ⟨k', h₁, h₂⟩ := (class_iff (Γ := Γ)).mp (hz.trans hq.symm)
      change F z o * ENNReal.ofReal (modularRatio Γ o z) = _
      rw [← show F (k' • o) (k' • y) = F o y from hinv k' o y,
        ← modularRatio_smul Γ k' y o, h₁, h₂]
    · change pairClass Γ o z = q at hz
      obtain ⟨k', h₁, h₂⟩ := (class_iff (Γ := Γ)).mp (hz.trans hq.symm)
      simpa only [h₁, h₂] using hinv k' o y
  calc ∑' x, F o x = ∑' q, ∑' z : R ⁻¹' {q}, F o z := (tsum_fiberwise (F o) R).symm
       _ = ∑' q, ∑' z : C ⁻¹' {q}, f z := tsum_congr each
       _ = ∑' x, f x := tsum_fiberwise f C

end MathlibExt.Probability.PercolationLocality
