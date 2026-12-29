/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Action

/-!
# Multiplicative cocycles and inflation from a quotient of order two
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open groupCohomology

variable {G A Q H : Type} [Group G] [CommGroup A] [MulDistribMulAction G A]
  [Group Q] [Group H]

def adjust (c : G × G → A) (b : G → A) (p : G × G) : A :=
  c p * b (p.1 * p.2) / (b p.1 * (p.1 • b p.2))

theorem adjust_eq_iff {c : G × G → A} {b : G → A} {g h : G} :
    adjust c b (g, h) = 1 ↔ c (g, h) * b (g * h) = b g * (g • b h) := div_eq_one

theorem adjust_twice (c : G × G → A) (b d : G → A) :
    adjust (adjust c b) d = adjust c (b * d) := by
  ext1 ⟨g, h⟩
  simp only [adjust, Pi.mul_apply, smul_mul', div_eq_mul_inv, mul_inv_rev]
  ac_rfl

theorem adjust_cocycle {c : G × G → A} (hc : IsMulCocycle₂ c) (b : G → A) :
    IsMulCocycle₂ (adjust c b) := by
  intro g h j
  simp only [adjust, smul_div', smul_mul', mul_smul, mul_assoc g h j]
  rw [div_mul_div_comm, div_mul_div_comm]
  apply (div_eq_div_iff_mul_eq_mul).mpr
  calc
    _ = (c (g * h, j) * c (g, h)) * (b (g * (h*j)) * b (g * h) *
        (g • b h * g • h • b j * (b g * g • b (h*j)))) := by ac_rfl
    _ = _ := by rw [hc]; ac_rfl

variable {π : G →* Q} {s : G} {c : G × G → A}

open Classical in
private def rightAdjust (π : G →* Q) (s : G) (c : G × G → A) (g : G) : A :=
  if π g = 1 then 1 else (c (s, s⁻¹ * g))⁻¹

private theorem right_normalize (hc : IsMulCocycle₂ c) (hs : ∀ g, π g = 1 ∨ π g = π s)
    (hB : ∀ g h, π g = 1 → π h = 1 → c (g, h) = 1) :
    ∀ g h, π h = 1 → adjust c (rightAdjust π s c) (g, h) = 1 := by
  classical
  intro g h hh
  rw [adjust_eq_iff]
  by_cases hg : π g = 1
  · simp [rightAdjust, map_mul, hg, hh, hB g h hg hh]
  have hx : π (s⁻¹ * g) = 1 := by rw [map_mul, map_inv, (hs g).resolve_left hg, inv_mul_cancel]
  have he := hc s (s⁻¹ * g) h
  rw [mul_inv_cancel_left, hB _ _ hx hh, smul_one, one_mul, mul_assoc] at he
  simp only [rightAdjust, map_mul, hh, mul_one, hg, ↓reduceIte, smul_one]
  exact (eq_mul_inv_iff_mul_eq.mpr he).symm ▸ by simp [mul_comm, mul_assoc]

private theorem same_right (hc : IsMulCocycle₂ c) (hB : ∀ g h, π h = 1 → c (g, h) = 1)
    (g : G) {h j : G} (he : π h = π j) : c (g, h) = c (g, j) := by
  have hj : π (h⁻¹ * j) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
  have ht := hc g h (h⁻¹ * j)
  rwa [hB _ _ hj, hB _ _ hj, smul_one, one_mul, one_mul, mul_inv_cancel_left] at ht

private theorem mixed_cocycle (hc : IsMulCocycle₂ c) (hB : ∀ g h, π h = 1 → c (g, h) = 1)
    (i : H →* G) (hi : ∀ h, π (i h) = 1) (s : G) (g h : H) :
    c (i (g * h), s) = i g • c (i h, s) * c (i g, s) := by
  have ht := hc (i g) (i h) s
  rw [hB _ _ (hi h), mul_one, same_right hc hB (i g)
    (show π (i h * s) = π s by rw [map_mul, hi, one_mul])] at ht
  rwa [map_mul]

open Classical in
def leftAdjust (π : G →* Q) (x : A) (g : G) : A := if π g = 1 then 1 else x

private theorem left_normalize (hc : IsMulCocycle₂ c) (hs : ∀ g, π g = 1 ∨ π g = π s)
    (hB : ∀ g h, π h = 1 → c (g, h) = 1) (x : A)
    (hx : ∀ g, π g = 1 → g • x / x = c (g, s)) :
    ∀ g h, π g = 1 ∨ π h = 1 → adjust c (leftAdjust π x) (g, h) = 1 := by
  classical
  intro g h hgh
  rw [adjust_eq_iff]
  by_cases hh : π h = 1
  · simp [leftAdjust, hh, hB g h hh]
  have hg := hgh.resolve_right hh
  rw [same_right hc hB g ((hs h).resolve_left hh), ← hx g hg]
  simp [leftAdjust, hg, hh]

private theorem same_left (hc : IsMulCocycle₂ c) (hB : ∀ g h, π g = 1 ∨ π h = 1 → c (g, h) = 1)
    (h : G) {g j : G} (he : π g = π j) : c (g, h) = c (j, h) := by
  have hj : π (g⁻¹ * j) = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
  have ht := hc g (g⁻¹ * j) h
  rw [hB _ _ (.inr hj), hB _ _ (.inl hj), smul_one, one_mul, mul_one, mul_inv_cancel_left,
    same_right hc (fun a b hb => hB a b (.inr hb)) g
      (show π (g⁻¹ * j * h) = π h by rw [map_mul, hj, one_mul])] at ht
  exact ht.symm

theorem inflated (hc : IsMulCocycle₂ c) (hs : ∀ g, π g = 1 ∨ π g = π s)
    (hB : ∀ g h, π g = 1 ∨ π h = 1 → c (g, h) = 1)
    (g h : G) (hg : π g ≠ 1) (hh : π h ≠ 1) : c (g, h) = c (s, s) := by
  rw [same_left hc hB h ((hs g).resolve_left hg)]
  exact same_right hc (fun a b hb => hB a b (.inr hb)) _ ((hs h).resolve_left hh)

theorem inflated_fixed (hc : IsMulCocycle₂ c) (hs : ∀ g, π g = 1 ∨ π g = π s)
    (hs₂ : π s * π s = 1)
    (hB : ∀ g h, π g = 1 ∨ π h = 1 → c (g, h) = 1) (g : G) : g • c (s, s) = c (s, s) := by
  have he := hc g s s
  rw [hB _ _ (.inr (show π (s * s) = 1 by rw [map_mul, hs₂])), mul_one] at he
  rcases hs g with hg | hg
  · rw [hB _ _ (.inl hg), mul_one, same_left hc hB s
      (show π (g * s) = π s by rw [map_mul, hg, one_mul])] at he
    exact he.symm
  · rw [hB _ _ (.inl (show π (g * s) = 1 by rw [map_mul, hg, hs₂])), one_mul,
      same_left hc hB s hg] at he
    exact he.symm

theorem normalize (i : H →* G) (hi : Function.Injective i)
    (hker : ∀ g, π g = 1 ↔ g ∈ i.range) (hs : ∀ g, π g = 1 ∨ π g = π s)
    (h90 : ∀ f : H → A, (∀ g h, f (g * h) = i g • f h * f g) →
      ∃ x, ∀ g, i g • x / x = f g)
    (hc : IsMulCocycle₂ c) (b : H → A)
    (hb : ∀ g h, c (i g, i h) * b (g * h) = b g * (i g • b h)) :
    ∃ f : G → A, ∀ g h, π g = 1 ∨ π h = 1 → adjust c f (g, h) = 1 := by
  let b₀ := Function.extend i b (fun _ => 1)
  have he (g : H) : b₀ (i g) = b g := hi.extend_apply _ _ _
  have hB : ∀ g h, π g = 1 → π h = 1 → adjust c b₀ (g, h) = 1 := by
    intro g h hg hh
    obtain ⟨a, rfl⟩ := (hker _).mp hg
    obtain ⟨d, rfl⟩ := (hker _).mp hh
    rw [adjust_eq_iff, ← map_mul, he, he, he]
    exact hb _ _
  let b₁ := rightAdjust π s (adjust c b₀)
  have hc₀ := adjust_cocycle hc b₀
  have hR := right_normalize hc₀ hs hB
  have hc₁ := adjust_cocycle hc₀ b₁
  have hik (g : H) : π (i g) = 1 := (hker _).mpr ⟨_, rfl⟩
  obtain ⟨x, hx⟩ := h90 (fun g => adjust (adjust c b₀) b₁ (i g, s))
    (mixed_cocycle hc₁ hR i hik s)
  refine ⟨b₀ * b₁ * leftAdjust π x, ?_⟩
  rw [← adjust_twice, ← adjust_twice]
  apply left_normalize hc₁ hs hR
  intro g hg
  obtain ⟨a, rfl⟩ := (hker _).mp hg
  exact hx a

end NumberField.QuadraticTower.Internal
