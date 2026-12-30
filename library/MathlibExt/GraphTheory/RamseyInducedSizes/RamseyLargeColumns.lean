/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.OuterScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Large edge-count columns at two possible orders

A linear deletion scale and a common multiple of the possible petal sizes are chosen before
the reservoir size is known. Doubling the reservoir also doubles the deletion size. The fractional
score at its endpoints is therefore the same in both cases.

Source: [M. Kwan and B. Sudakov, *Proof of a conjecture on induced subgraphs of Ramsey graphs*
(§4, Lemma 4.1)][kwanSudakov2019Induced].
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Filter Finset

/-- For every Ramsey constant `C>0` there are `c,b>0` such that for all large `n` there are
integers `f,h` with the following property. Every `C`-Ramsey graph on `n` vertices and every
integer `cn ≤ l ≤ 2cn` satisfies `f ≤ l`, and at least one of the orders `l-f+h` and
`2(l-f)+h` has at least `b n^(3/2)` distinct induced edge counts. The offsets `f,h` can even
be chosen independently of the graph. -/
public theorem ramsey_large_columns (C : ℝ) (hC : 0 < C) :
    ∃ c > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∃ f h : ℕ,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (G.cliqueNum : ℝ) < C * Real.log n →
      (G.indepNum : ℝ) < C * Real.log n → ∀ l : ℕ, c * n ≤ l → (l : ℝ) ≤ 2 * c * n → f ≤ l ∧
      (b * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (edgeColumn G (l - f + h)).card ∨
       b * (n : ℝ) ^ (3 / 2 : ℝ) ≤ (edgeColumn G (2 * (l - f) + h)).card) := by
  obtain ⟨c,hc,γ,hγ,δ,hδ,hsetup⟩ := ramsey_discrepancy_setup C hC
  let η := γ / 136
  have hη : 0 < η := by dsimp only [η]; positivity
  obtain ⟨ξ,hξ,v,hv,B,hB,haug⟩ := eventually_augments hδ
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp haug
  obtain ⟨b,hb,q,hscales⟩ := eventually_column_scales hc hη hξ hv m₀
  refine ⟨c,hc,columnRate η b B,show 0 < columnRate η b B by dsimp only [columnRate]; positivity,?_⟩
  filter_upwards [hsetup,hscales,eventually_ge_atTop 1] with n hsetup hscale hn
  obtain ⟨f,H₀,hf,hmf,hfc,hZ⟩ := hscale
  let t := ⌊c*n⌋₊
  have ht : 0 < t := Nat.floor_pos.mpr (by linarith only [hfc,(Nat.one_le_cast.mpr hf : (1:ℝ) ≤ f)])
  refine ⟨f,t+H₀,fun G inst hcl hin l hl h2l => ?_⟩
  have hfl : 6*f ≤ l := by exact_mod_cast hfc.trans hl
  have hlpos : 0 < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  let α := 1 - (f : ℝ)/l
  have hα : 1/2 ≤ α := by
    have h : (f : ℝ)/l ≤ 1/2 := (div_le_iff₀ hlpos).mpr (by
      have h' : (6 : ℝ)*f ≤ l := by exact_mod_cast hfl
      linarith only [h',Nat.cast_nonneg (α := ℝ) f])
    dsimp only [α]; linarith only [h]
  obtain ⟨L,H,U,M,k,d₁,d₂,d,hL,hH,hY,hLH,hLU,hHU,hk,hkK,hM,hpair,hgap,hpet,hsep⟩ :=
    hsetup G hcl hin l hl h2l α hα
  obtain ⟨z,hz,hsc⟩ := hZ k hk hkK
  have hUn : (U.card : ℝ) ≤ n := by exact_mod_cast (by simpa using card_le_univ U : U.card ≤ n)
  have hdiv : (M : Set (Finset (Fin n))).Pairwise
      (fun x y => δ*U.card ≤ (disagreements G U x y).card) :=
    fun _ hx _ hy hxy => (mul_le_mul_of_nonneg_left hUn hδ.le).trans (hsep hx hy hxy)
  have use (m : ℕ) (h₁ : f ≤ m) (h₂ : m ≤ 2*f) (hcU : 3*m ≤ U.card)
      (heq : α = 1 - (m : ℝ)/U.card) : columnRate η b B * (n : ℝ)^(3/2 : ℝ) ≤
        (edgeColumn G (t + (U.card-m) + H₀)).card := by
    have hr := finite_setup_column G L H U M hn (hf.trans_le h₁) ht hL hH hLH hLU hHU hkK hcU hξ
      hB.le hb.le (hsc m h₁ h₂) (hm₀ m (hmf.trans h₁)) hM hpair hpet hdiv (by
        dsimp only
        rw [← heq,show 136*η = γ by dsimp only [η]; ring]
        exact hgap)
    rwa [hz] at hr
  refine ⟨by omega,?_⟩
  rcases hY with he | he
  · left
    have h := use f le_rfl (by omega) (by omega) (by rw [he])
    rwa [he, Nat.add_comm t (l-f),Nat.add_assoc] at h
  · right
    have h := use (2*f) (by omega) le_rfl (by omega) (by
      rw [he]
      dsimp only [α]
      push_cast
      ring)
    rw [he, ← Nat.mul_sub, Nat.add_comm t (2*(l-f)),Nat.add_assoc] at h
    exact h

end MathlibExt.GraphTheory.RamseyInducedSizes
