/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicBranchComparison
public import MathlibExt.AlgebraicGeometry.Internal.MotivicBranchPolynomial
import MathlibExt.AlgebraicGeometry.Curve.GluedCharts

/-!
# Comparing the two twists over the same rational base

For a curve field over algebraically closed `k`, compare two power expansions over the same
rational base with nonscalar second parameter and four distinct values starting at zero. We use a
non-fifth-power weight with the automorphism and divisibility obstructions, an order-five place
trivial on the first coefficient copy, and simple places away from the branch values.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

open Elliptic WithZero Polynomial IntermediateField

variable {k B K : Type} [Field k] [Field B] [Field K] [Algebra k B] [Algebra k K]
  {v : DV K} {i j : B →ₐ[k] K} {t T u U : K} {w : B} {r : Fin 4 → k}

/-- The powers of the radical span over the rational base with the indicated coordinates. -/
def HasExpansion (i : B →ₐ[k] K) (p u : K) : Prop :=
  ∃ f : B[X] →+* K, (∀ b, f (C b) = i b) ∧ f X = p ∧ PowerExpansion f u

private theorem eval_mem [Algebra B K] {L : IntermediateField B K} {f : B[X] →+* K}
    (hc : ∀ b, f (C b) = algebraMap B K b) (hx : f X ∈ L) (q : B[X]) :
    f q ∈ L := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact L.add_mem ha hb
  | monomial n b =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, hc]
    exact L.mul_mem (L.algebraMap_mem b) (pow_mem hx n)

/-- Rescale the radical and change the generator of the rational base. -/
private theorem HasExpansion.change (h : HasExpansion i T U) (p D : K) (he : k⟮p⟯ = k⟮T⟯)
    (hD : D ∈ k⟮T⟯) (hd : D ≠ 0) : HasExpansion i p (U / D ^ 2) := by
  obtain ⟨f, hf, hT, hex⟩ := h
  let alg : Algebra B K := i.toRingHom.toAlgebra
  let L := B⟮p⟯
  let g : B[X] →+* K := (aeval p).toRingHom
  have hg : ∀ b, g (C b) = i b := fun b => aeval_C _ _
  have hX : g X = p := aeval_X _
  have mem (z : K) (hz : z ∈ k⟮T⟯) : z ∈ L := by
    rw [← he] at hz
    obtain ⟨a, b, hab⟩ := (IntermediateField.mem_adjoin_simple_iff k z).mp hz
    have hp : p ∈ L := mem_adjoin_simple_self _ _
    have ha (q : k[X]) : aeval p q ∈ L := by
      induction q using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact L.add_mem ha hb
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C, ← i.commutes]
        exact L.mul_mem (L.algebraMap_mem _) (pow_mem hp n)
    rw [hab]
    exact L.div_mem (ha _) (ha _)
  have hfx : f X ∈ L := by rw [hT]; exact mem _ (mem_adjoin_simple_self _ _)
  have hfm (q : B[X]) : f q ∈ L := eval_mem (L := L) hf hfx q
  refine ⟨g, hg, hX, ?_⟩
  intro z
  obtain ⟨a, b, hz⟩ := hex z
  have hv (r : Fin 5) : ∃ x y : B[X],
      f (a r) / f (b r) * (D ^ 2) ^ r.val = g x / g y := by
    apply (IntermediateField.mem_adjoin_simple_iff B _).mp
    exact L.mul_mem (L.div_mem (hfm _) (hfm _)) (pow_mem (pow_mem (mem D hD) 2) r.val)
  choose x y hxy using hv
  refine ⟨x, y, hz.trans ?_⟩
  apply Finset.sum_congr rfl
  intro r _
  rw [← hxy, div_pow U, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hd))]

/-- At each finite point outside the four specified values there is a simple place. -/
def SimplePlaces (r : Fin 4 → k) (T : K) : Prop := ∀ c : k, (∀ l, c ≠ r l) →
  ∃ v : DV K, TrivialOn k v ∧ v (T - algebraMap k K c) = exp (-1)

private theorem same_order (hv : TrivialOn k v) (ht : v t = exp (-5)) {p : K}
    (hn : p ≠ 0) (hs : v p < 1) (he : k⟮p⟯ = k⟮t⟯) :
    v p = exp (-5) ∧ ∀ z : DV K, TrivialOn k z → z p = exp (-1) → z t = exp (-1) := by
  apply generator_order hv ht hn hs
  · rw [← he]; exact mem_adjoin_simple_self _ _
  · rw [he]; exact mem_adjoin_simple_self _ _

private theorem root_order (hv : TrivialOn k v) (hr : Function.Injective r) (hr₀ : r 0 = 0)
    (ht : v t < 1) : v (four r t) = v t := by
  have h : v (t - algebraMap k K (r 0)) < 1 := by rwa [hr₀, map_zero, sub_zero]
  simpa only [hr₀, map_zero, sub_zero] using four_at_root hv hr h

private theorem non_simple (hr : Function.Injective r) (hr₀ : r 0 = 0) (hw : w ≠ 0)
    (hx : i w = four r t * u ^ 5)
    (hd : ∀ z : DV K, TrivialOn k z → ∃ d : B, z (i w) = z (i d) ^ 5)
    (hv : TrivialOn k v) (ht : v t = exp (-1)) : False := by
  have h₁ : v t < 1 := by rw [ht, ← exp_zero, exp_lt_exp]; decide
  have hs := (root_order hv hr hr₀ h₁).trans ht
  have hu : u ≠ 0 := fun h => (_root_.map_ne_zero i).mpr hw (hx.trans (by simp [h]))
  obtain ⟨d, hd'⟩ := hd v hv
  exact not_simple_at_branch hs (map_one v) ⟨i d, by rw [mul_one, ← hx, hd']⟩ hu

private theorem transformed_parameter (hr : Function.Injective r) (hv : TrivialOn k v)
    (ht : v t = exp (-5)) (hgen : k⟮T⟯ = k⟮t⟯) (hn : ∀ c : k, T ≠ algebraMap k K c)
    (hn' : ∀ z : DV K, TrivialOn k z → z t = exp (-1) → False) (hs : SimplePlaces r T) :
    ∃ p D : K, k⟮p⟯ = k⟮T⟯ ∧ D ∈ k⟮T⟯ ∧ D ≠ 0 ∧ v p = exp (-5) ∧
      v (four r T * D ^ 5) = exp (-5) := by
  have hm : T ∈ k⟮t⟯ := by rw [← hgen]; exact mem_adjoin_simple_self _ _
  rcases local_parameter hv ht hm with ⟨c, hc⟩ | hc
  · have hp : k⟮T - algebraMap k K c⟯ = k⟮T⟯ := by
      simpa only [map_neg, sub_eq_add_neg] using adjoin_simple_add_algebraMap T (-c)
    obtain ⟨h₁, h₂⟩ := same_order hv ht (sub_ne_zero.mpr (hn c)) hc (hp.trans hgen)
    have he : ∃ l, c = r l := by
      by_contra! h
      obtain ⟨z, hz, he⟩ := hs c h
      exact hn' z hz (h₂ z hz he)
    obtain ⟨l, rfl⟩ := he
    exact ⟨_, 1, hp, one_mem _, one_ne_zero, h₁,
      by rw [one_pow, mul_one, four_at_root hv hr hc, h₁]⟩
  · have hn₀ : T ≠ 0 := by simpa only [map_zero] using hn 0
    have hp := AlgebraicCurve.CurveModel.adjoin_inv_eq_adjoin k T
    have h₁ := (same_order hv ht (inv_ne_zero hn₀) hc (hp.trans hgen)).1
    have hgt : 1 < v T := by
      by_contra! hle
      have he : v (T * T⁻¹) < 1 := by rw [map_mul]; exact (mul_le_of_le_one_left' hle).trans_lt hc
      rw [mul_inv_cancel₀ hn₀, map_one] at he
      exact lt_irrefl _ he
    exact ⟨_, T⁻¹, hp, k⟮T⟯.inv_mem (mem_adjoin_simple_self _ _), inv_ne_zero hn₀, h₁,
      (four_at_infinity hv r hgt).trans h₁⟩

private theorem four_mem {F : IntermediateField k K} (ht : t ∈ F) (r : Fin 4 → k) :
    four r t ∈ F := by
  unfold four
  exact prod_mem (fun l _ => F.sub_mem ht (F.algebraMap_mem (r l)))

/-- Over algebraically closed `k`, let `B` be a curve field and `w` a non-fifth-power whose class
no `k`-automorphism squares. Assume `hdiv` for all valuations trivial on `k` and all coefficient
embeddings. For four distinct values starting at zero, the exponent-one and exponent-two equations
with power expansions, `k⟮T⟯ = k⟮t⟯` and nonscalar `T` contradict `SimplePlaces r T` if a place
trivial on `k` and `i B` gives `t` order five. -/
theorem incompatible_twists [IsAlgClosed k] (hB : CurveField k B) (hr : Function.Injective r)
    (hr₀ : r 0 = 0) (hw : ∀ b, b ^ 5 ≠ w)
    (ho : ∀ (e : B ≃ₐ[k] B) (b : B), e w ≠ w ^ 2 * b ^ 5)
    (hdiv : ∀ (z : DV K) (l : B →ₐ[k] K), TrivialOn k z → ∃ b, z (l w) = z (l b) ^ 5)
    (hx : i w = four r t * u ^ 5) (hy : j w = four r T ^ 2 * U ^ 5)
    (hgen : k⟮T⟯ = k⟮t⟯) (hn : ∀ c : k, T ≠ algebraMap k K c)
    (hv : TrivialOn k v) (hi : ConstantCopy v i) (ht : v t = exp (-5)) (hs : SimplePlaces r T)
    (hex : HasExpansion i t u) (hey : HasExpansion j T U) : False := by
  have hw₀ : w ≠ 0 := fun h => hw 0 (by simp [h])
  have hn' := fun z hz he => non_simple hr hr₀ hw₀ hx (fun z => hdiv z i) (v := z) hz he
  obtain ⟨p, D, hp, hD, hd, hvp, ha⟩ := transformed_parameter hr hv ht hgen hn hn' hs
  have h₀ := root_order hv hr hr₀ (show v t < 1 by rw [ht, ← exp_zero, exp_lt_exp]; decide)
  have hmem : four r T * D ^ 5 / four r t ∈ k⟮t⟯ := by
    have hT : T ∈ k⟮t⟯ := by rw [← hgen]; exact mem_adjoin_simple_self _ _
    rw [hgen] at hD
    exact k⟮t⟯.div_mem (k⟮t⟯.mul_mem (four_mem hT r) (pow_mem hD 5))
      (four_mem (mem_adjoin_simple_self _ _) r)
  obtain ⟨f, hf, hft, hfx⟩ := hex
  obtain ⟨g, hg, hgp, hgy⟩ := hey.change p D hp hD hd
  exact incompatible_at_branch hB hw ho hv hi (hdiv v j hv) hf hg (by rwa [hft]) (by rwa [hgp])
    (h₀.trans ht) ha (by rwa [hft]) hx (normalise_at_pole hd hy) hfx hgy

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
