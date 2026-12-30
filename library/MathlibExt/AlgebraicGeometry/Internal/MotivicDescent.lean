/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicPowers

/-!
# Descent through Frobenius for multiple fibres

For a surjective discrete valuation, extracting a `p`-th root of a nonzero element preserves
divisibility of its order by five when `p` is coprime to five. Apply this to Frobenius descent in
positive characteristic `p ≠ 5`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic

open WithZero WeierstrassCurve

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- For a surjective discrete valuation and `p` coprime to five, if `v (x ^ p)` is a fifth
power of a value then so is `v x`. -/
theorem extract_valuation {v : DV K} (hs : Function.Surjective v) {x : K}
    {p : ℕ} (hc : Nat.Coprime 5 p) (h : ∃ z, v (x ^ p) = v z ^ 5) : ∃ w, v x = v w ^ 5 := by
  obtain ⟨z, hz⟩ := h
  rw [map_pow] at hz
  obtain ⟨c, he, _⟩ := (pow_eq_pow_iff_of_coprime hc.symm).mp hz
  obtain ⟨w, rfl⟩ := hs c
  exact ⟨w, he⟩

private theorem extract_four {p : ℕ} [hp : Fact p.Prime] [CharP K p] {r s : Fin 4 → k}
    (hr : ∀ j, s j ^ p = r j) (u : K) : four s u ^ p = four r (u ^ p) := by
  rw [four, four, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ => by rw [sub_pow_char, ← map_pow, hr]

/-- Let `W` be a smooth Weierstrass curve over algebraically closed `k` of positive characteristic
other than five, with tangent derivation nonzero on `Xf W`. For four distinct values `r`, if
`four r t ≠ 0` has order divisible by five at every normalised place trivial on `k`, then `t` is
constant. -/
theorem constant_multiple_pos (W : WeierstrassCurve k) [IsAlgClosed k] [W.IsElliptic]
    {D : Derivation k W.toAffine.FunctionField W.toAffine.FunctionField} (hd : Tangent W D)
    (hx : D (Xf W) ≠ 0) (p : ℕ) [hp : Fact p.Prime] [CharP k p] (h₅ : (5 : k) ≠ 0)
    {r : Fin 4 → k} (hr : Function.Injective r) {t : W.toAffine.FunctionField}
    (ht : four r t ≠ 0) (hm : ∀ v : DV W.toAffine.FunctionField, TrivialOn k v →
      Function.Surjective v → ∃ z, v (four r t) = v z ^ 5) :
    ∃ c : k, t = algebraMap k W.toAffine.FunctionField c := by
  let K := W.toAffine.FunctionField
  have hp' := hp.out
  have hchar : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
  have hcop : Nat.Coprime 5 p := by
    apply Nat.Coprime.symm
    refine hp'.coprime_iff_not_dvd.mpr ?_
    intro he
    have h₀ := (CharP.cast_eq_zero_iff k p 5).mpr he
    exact h₅ (by simpa using h₀)
  apply bounded_constant W hd
  intro v hvc hvs hvr
  let height := fun x : K => (v x).log.toNat
  induction t using WellFounded.induction (measure height).wf generalizing r with
  | h t ih =>
    by_contra! hbig
    have hdt := derivative_zero_of_multiple W hd hr ht hm
    obtain ⟨u, hu⟩ := tangent_kernel_pos W hd hx p hdt
    choose s hs using fun j => IsAlgClosed.exists_pow_nat_eq (r j) hp'.pos
    have hi : Function.Injective s := by
      intro a b h
      exact hr ((hs a).symm.trans (by rw [h, hs]))
    have he : four s u ^ p = four r t := (extract_four hs u).trans (by rw [hu])
    have hn : four s u ≠ 0 := fun h => ht (he.symm.trans (by rw [h, zero_pow hp'.ne_zero]))
    have hg : 1 < v u := by
      by_contra! h
      rw [← hu, map_pow] at hbig
      exact hbig.not_ge (pow_le_one₀ zero_le h)
    have hlt : height u < height t := by
      have h₀ := (zero_lt_one.trans hg).ne'
      have hlog : 0 < (v u).log := exp_lt_exp.mp (by rw [exp_zero, exp_log h₀]; exact hg)
      have hm : (v u).log < (p : ℤ) * (v u).log := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right
          (show (1 : ℤ) < p by exact_mod_cast hp'.one_lt) hlog
      dsimp only [height]
      rw [← hu, map_pow, ← exp_log h₀, ← exp_nsmul, log_exp, log_exp, nsmul_eq_mul]
      omega
    apply hg.not_ge
    apply ih u hlt hi hn
    intro w h₀ h₁
    apply extract_valuation h₁ hcop
    rw [he]
    exact hm w h₀ h₁

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Elliptic
