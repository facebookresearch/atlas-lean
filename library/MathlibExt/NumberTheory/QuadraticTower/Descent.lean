/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Subfield
public import MathlibExt.NumberTheory.QuadraticTower.Inflation

/-!
# Descent of multiplicative cocycles in unramified 2-extensions
-/

@[expose] public noncomputable section

namespace NumberField.QuadraticTower.Internal

open Module IsDedekindDomain Finset groupCohomology
open scoped Pointwise

variable {K L M : Type} [Field K] [Field L] [Field M] [Algebra K L] [NumberField K]
  [NumberField L] [NumberField M]

section Fixed

variable {w : PrimeAt L} {c : Gal(L/K) × Gal(L/K) → Lˣ} {f : Gal(L/K) → Lˣ}

omit [NumberField K] in
private theorem ord_fixed {g : Gal(L/K)} (hg : g ∈ MulAction.stabilizer Gal(L/K) w.asIdeal)
    (x : Lˣ) :
    ord w (g • x) = ord w x := by
  have he := ord_translate g w x
  rw [show translate g w = w from HeightOneSpectrum.ext hg] at he
  exact he

omit [NumberField K] in
private theorem adjust_order {g : Gal(L/K)} (hg : g ∈ MulAction.stabilizer Gal(L/K) w.asIdeal)
    (hval : ∀ p, ord w (c p) = 0) (h : Gal(L/K)) :
    ord w (adjust c f (g, h)) = ord w (f (g * h)) - (ord w (f g) + ord w (f h)) := by
  simp only [adjust, ord_div, ord_mul, hval, zero_add, ord_fixed hg]

private theorem fixed_ord_zero {g : Gal(L/K)} (hg : g ∈ MulAction.stabilizer Gal(L/K) w.asIdeal)
    (hval : ∀ p, ord w (c p) = 0) (hc : ∀ i, adjust c f (g, i) = 1) :
    ord w (f g) = 0 := by
  have h (n : ℕ) : ord w (f (g ^ n)) = n * ord w (f g) + ord w (f 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h' := adjust_order (f := f) hg hval (g ^ n)
      rw [hc, ord_one, ih, ← pow_succ'] at h'
      push_cast
      linarith
  have he := h (orderOf g)
  rw [pow_orderOf_eq_one, eq_comm, add_eq_right, mul_eq_zero] at he
  exact he.resolve_left (by exact_mod_cast (orderOf_pos g).ne')

end Fixed

variable [IsGalois K L]

section Step

variable [Algebra K M] [Algebra M L] [IsScalarTower K M L] [IsGalois K M] [IsGalois M L]
  {τ : Gal(M/K)} {c : Gal(L/K) × Gal(L/K) → Lˣ} {f : Gal(L/K) → Lˣ} {s : Gal(L/K)}

private theorem parity_step (hτ : Quad τ) (hs : resAut K M L s = τ) (he : ∀ w :
    PrimeAt L, ram K w = 1)
    (hc : IsMulCocycle₂ c) (hv : ∀ w : PrimeAt L, ∀ p, ord w (c p) = 0)
    (hf : ∀ g h, resAut K M L g = 1 ∨ resAut K M L h = 1 → adjust c f (g, h) = 1)
    (a : Kˣ) (ha : incl K L a = adjust c f (s, s))
    (v : PrimeAt K) (h : #(fibre M v) = 1) : 2 ∣ ord v a := by
  let π := resAut K M L
  obtain ⟨u, rfl⟩ := exists_fibre M v
  obtain ⟨w, rfl⟩ := exists_fibre L u
  obtain ⟨g, hg, hπ⟩ := lift_stab w τ (Quad.stab_of_single h)
  have hne : π g ≠ 1 := hπ ▸ hτ.ne
  have hQ : ∀ i, π i = 1 ∨ π i = π s := fun i => (hτ.cases _).imp_right fun e => e.trans hs.symm
  have hgg := inflated (adjust_cocycle hc f) hQ hf g g hne hne
  have hgg' : π (g * g) = 1 := by rw [map_mul, show π g = τ from hπ, hτ.mul_self]
  have h0 := fixed_ord_zero (g := g * g) (mul_mem hg hg) (hv w) fun i => hf _ i (.inl hgg')
  have h1 := adjust_order (f := f) hg (hv w) g
  unfold ram at he
  rw [hgg, ← ha, ord_incl, he, Nat.cast_one, one_mul, h0] at h1
  rw [below_below]
  omega

omit [NumberField K] [NumberField L] [NumberField M] [IsGalois M L] [IsGalois K L] in
private theorem last_adjust (hτ : Quad τ) (hs : resAut K M L s = τ) (hc : IsMulCocycle₂ c)
    (hf : ∀ g h, resAut K M L g = 1 ∨ resAut K M L h = 1 → c (g, h) = 1)
    (x : Mˣ) (hx : c (s, s) = incl M L (x * act τ x)) :
    ∀ g h, adjust c (leftAdjust (resAut K M L) (incl M L x)) (g, h) = 1 := by
  classical
  let π := resAut K M L
  have hQ : ∀ i, π i = 1 ∨ π i = π s := fun i => (hτ.cases _).imp_right fun e => e.trans hs.symm
  intro g h
  rw [adjust_eq_iff]
  change c (g, h) * leftAdjust π (incl M L x) (g * h) =
    leftAdjust π (incl M L x) g * (act g (leftAdjust π (incl M L x) h))
  by_cases hh : π h = 1
  · simp [leftAdjust, hh, hf g h (.inr hh)]
  by_cases hg : π g = 1
  · rw [hf g h (.inl hg)]
    simp only [leftAdjust, map_mul, hg, hh, one_mul, ↓reduceIte]
    rw [resAut_incl, show resAut K M L g = 1 from hg, act_one]
  have hg' := (hτ.cases (π g)).resolve_left hg
  have hh' := (hτ.cases (π h)).resolve_left hh
  have he : π (g * h) = 1 := by rw [map_mul, hg', hh', hτ.mul_self]
  rw [inflated hc hQ hf g h hg hh, hx]
  simp only [leftAdjust, he, hg, hh, ↓reduceIte, mul_one, map_mul (incl M L)]
  rw [resAut_incl, show resAut K M L g = τ from hg']

variable [IsTotallyReal K] [IsTotallyReal M]

private theorem descent_step (hτ : Quad τ) (hk : DyadicSplit K) (he : ∀ w : PrimeAt L, ram K w = 1)
    (hd : ∀ v : PrimeAt K, Dyadic v → Split L v)
    (hc : IsMulCocycle₂ c) (hv : ∀ w : PrimeAt L, ∀ p, ord w (c p) = 0)
    (b : Gal(L/M) → Lˣ)
    (hb : ∀ g h, c (subAut K M L g, subAut K M L h) * b (g * h) = b g * (g • b h)) :
    ∃ f : Gal(L/K) → Lˣ, ∀ g h, c (g, h) * f (g * h) = f g * (g • f h) := by
  let π := resAut K M L
  obtain ⟨s, hs⟩ := (show Function.Surjective π from AlgEquiv.restrictNormalHom_surjective L) τ
  have hQ : ∀ i, π i = 1 ∨ π i = π s := fun i => (hτ.cases _).imp_right fun e => e.trans hs.symm
  have h90 (x : Gal(L/M) → Lˣ) (hx : ∀ g h, x (g * h) = subAut K M L g • x h * x g) :
      ∃ y, ∀ g, subAut K M L g • y / y = x g :=
    isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units x hx
  obtain ⟨f, hf⟩ := normalize (subAut K M L) subAut_inj resAut_ker hQ h90 hc b hb
  have hf' := adjust_cocycle hc f
  have hfix := inflated_fixed hf' hQ (by rw [hs, hτ.mul_self]) hf
  obtain ⟨a, ha⟩ := exists_fixed (K := K) (y := adjust c f (s, s)) hfix
  have hdy (v : PrimeAt K) (h : Dyadic v) : #(fibre M v) = 2 := by
    obtain ⟨w, rfl⟩ := exists_fibre L v
    exact (split_left (M := M) w (hd _ h)).trans hτ.degree
  obtain ⟨x, hx⟩ := hτ.norm_of_even hk (ram_left he) hdy a (parity_step hτ hs he hc hv hf a ha)
  have hy : adjust c f (s, s) = incl M L (x * act τ x) := by
    rw [← hτ.incl_nm, hx, incl_incl, ha]
  have hlast := last_adjust hτ hs hf' hf x hy
  rw [adjust_twice] at hlast
  exact ⟨_, fun g h => adjust_eq_iff.mp (hlast g h)⟩

end Step

private theorem subfield_dyadic [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    [IsGalois M L] (hd : ∀ v : PrimeAt K, Dyadic v → Split L v)
    (v : PrimeAt M) (hv : Dyadic v) : Split L v := by
  obtain ⟨w, rfl⟩ := exists_fibre L v
  have hh := hd _ (dyadic_over K _ hv)
  rw [below_below] at hh
  exact split_right w hh

private theorem subfield_dyadicSplit [Algebra K M] [Algebra M L] [IsScalarTower K M L]
    [IsGalois K M] [IsGalois M L] (hk : DyadicSplit K)
    (hd : ∀ v : PrimeAt K, Dyadic v → Split L v) : DyadicSplit M := by
  apply dyadic_up hk
  intro v hv
  obtain ⟨w, rfl⟩ := exists_fibre L v
  exact split_left w (hd _ hv)

theorem descent {K L : Type} [Field K] [Field L] [Algebra K L] [NumberField K]
    [NumberField L] [IsGalois K L] [IsTotallyReal K] [IsTotallyReal L] (hp : IsPGroup 2 Gal(L/K))
    (hk : DyadicSplit K) (he : ∀ w : PrimeAt L, ram K w = 1)
    (hd : ∀ v : PrimeAt K, Dyadic v → Split L v)
    (c : Gal(L/K) × Gal(L/K) → Lˣ) (hc : IsMulCocycle₂ c)
    (hv : ∀ w : PrimeAt L, ∀ p, ord w (c p) = 0) :
    ∃ f : Gal(L/K) → Lˣ, ∀ g h, c (g, h) * f (g * h) = f g * (g • f h) := by
  by_cases h : finrank K L = 1
  · have hall (g : Gal(L/K)) : g = 1 := by
      obtain ⟨u, hu⟩ := Nat.card_eq_one_iff_exists.mp ((IsGalois.card_aut_eq_finrank K L).trans h)
      exact (hu g).trans (hu 1).symm
    exact ⟨fun _ => c (1, 1), fun g j => by rw [hall g, hall j, one_smul]⟩
  obtain ⟨M, hm⟩ := exists_quadratic hp h
  have : Algebra.IsQuadraticExtension K M := ⟨hm⟩
  have : IsGalois K M := Algebra.IsQuadraticExtension.isGalois K M
  have : IsTotallyReal M := IsTotallyReal.of_algebra M L
  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  obtain ⟨τ, ht⟩ := quad_of_deg hm
  let i := subAut K M L
  let c' (p : Gal(L/M) × Gal(L/M)) := c (i p.1, i p.2)
  have hc' : IsMulCocycle₂ c' := by
    intro g j k
    dsimp only [c']
    rw [map_mul, map_mul]
    exact hc (i g) (i j) (i k)
  have hp' : IsPGroup 2 Gal(L/M) := hp.of_injective i subAut_inj
  have hk' : DyadicSplit M := subfield_dyadicSplit hk hd
  have he' : ∀ w : PrimeAt L, ram M w = 1 := ram_right he
  have hd' : ∀ v : PrimeAt M, Dyadic v → Split L v := subfield_dyadic hd
  have hlt : finrank M L < finrank K L := by
    have hmul := finrank_mul_finrank K M L
    rw [hm] at hmul
    have := finrank_pos (R := M) (M := L)
    omega
  obtain ⟨b, hb⟩ := descent hp' hk' he' hd' c' hc' (fun w p => hv w _)
  exact descent_step ht hk he hd hc hv b hb
termination_by finrank K L

end NumberField.QuadraticTower.Internal
