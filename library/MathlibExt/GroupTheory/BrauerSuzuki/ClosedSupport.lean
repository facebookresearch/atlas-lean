/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BrauerSuzuki.OddProjection
import MathlibExt.GroupTheory.BrauerSuzuki.TraceSeparation

/-!
# Closure of the short character expansions

Under the hypotheses of `closed_support`, the indicator of `f = 2` has odd total mass.
Its odd projection contains the trivial character, so the commutation identity puts
both `f` and `3 - f²` in the image. Conversely the projection kills every character outside
their combined support and the trivial character.
-/

noncomputable section

namespace BrauerSuzuki

open Finset Matrix BurnsidePaqb

variable {G : Type} [Group G] [Fintype G]

/-- The coefficient functional of an irreducible character of a finite group, given by
the normalized sum against the character at the inverse, as in `BurnsidePaqb.classfun_expand`. -/
@[expose] public def coord (i : Irr G) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (Nat.card G : ℂ)⁻¹ * ∑ g, f g * Irr.charFun G i g⁻¹
  map_add' f g := by simp [add_mul, sum_add_distrib, mul_add]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum]
    rw [mul_left_comm]

open scoped Classical in
/-- The coefficient of the constant one function on a finite group is one at the trivial
character and zero elsewhere by `BurnsidePaqb.charInner_orth`. -/
public theorem coord_one (i : Irr G) :
    coord i 1 = if Irr.triv G = i then 1 else 0 := by
  rw [← show Irr.charFun G (Irr.triv G) = 1 from funext (Irr.charFun_triv G)]
  exact charInner_orth G _ _

/-- The function with value `3 - f(g)²` at every `g`. -/
@[expose] public def aux (f : G → ℂ) : G → ℂ := (3 : ℂ) • (1 : G → ℂ) - f * f

private lemma diagonal_coord {E : Matrix G G ℂ} {a : Irr G → ℂ}
    (he : ∀ i, E *ᵥ Irr.charFun G i = a i • Irr.charFun G i)
    {w : G → ℂ} (hw : IsClassFun G w) (i : Irr G) :
    coord i (E *ᵥ w) = a i * coord i w := by
  classical
  rw [classfun_expand G hw, mulVec_sum, map_sum, map_sum, mul_sum]
  apply sum_congr rfl
  intro j _
  have hχ : coord i (Irr.charFun G j) = if j = i then 1 else 0 := charInner_orth G j i
  rw [mulVec_smul, he, map_smul, map_smul, map_smul, hχ]
  by_cases h : j = i
  · subst j; simp [mul_comm]
  · simp [h]

private def indicator (f : G → ℂ) (g : G) : ℤ := by
  classical
  exact if f g = 2 then 1 else 0

private lemma indicator_sum (f : G → ℂ) (hv : ∀ g, f g = 2 ∨ f g = -2 ∨ f g = 0)
    (hinv : ∀ g, f g⁻¹ = f g) (k : ℕ) (hk : Nat.card G = 8 * k) (i : Irr G) :
    ∑ g, (indicator f g : ℂ) * Irr.charFun G i g =
      (k : ℂ) * (3 * coord i 1 - coord i (aux f) + 2 * coord i f) := by
  let u : G → ℂ := fun g => (indicator f g : ℂ)
  have he : (8 : ℂ) • u = (3 : ℂ) • (1 : G → ℂ) - aux f + (2 : ℂ) • f := by
    funext g
    rcases hv g with h | h | h <;> norm_num [u, indicator, aux, h]
  have hc := congrArg (coord i) he
  rw [map_smul, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at hc
  calc
    _ = ∑ g, u g * Irr.charFun G i g⁻¹ := by
      apply Fintype.sum_equiv (Equiv.inv G)
      intro g
      simp [u, indicator, hinv]
    _ = (Nat.card G : ℂ) * coord i u := by
      change _ = _ * ((Nat.card G : ℂ)⁻¹ * _)
      rw [mul_inv_cancel_left₀ (NeZero.ne _)]
    _ = _ := by rw [hk, ← hc]; push_cast; ring

private lemma weight_odd (f : G → ℂ) (hv : ∀ g, f g = 2 ∨ f g = -2 ∨ f g = 0)
    (hinv : ∀ g, f g⁻¹ = f g) (k : ℕ) (hk : Nat.card G = 8 * k) (ho : Odd k)
    (hf : coord (Irr.triv G) f = 0) (hb : coord (Irr.triv G) (aux f) = 0) :
    Odd (∑ g, indicator f g) := by
  classical
  have h : (∑ g, indicator f g) = 3 * (k : ℤ) := by
    apply Int.cast_injective (α := ℂ)
    have he := indicator_sum f hv hinv k hk (Irr.triv G)
    simpa [Irr.charFun_triv, hf, hb, coord_one, mul_comm] using he
  rw [h]
  exact (show Odd (3 : ℤ) by decide).mul (by exact_mod_cast ho)

private lemma block {f : G → ℂ} (hf : IsClassFun G f) {E : Matrix G G ℂ} {a : Irr G → ℂ}
    (he : ∀ i, E *ᵥ Irr.charFun G i = a i • Irr.charFun G i)
    (hc : ∀ w, IsClassFun G w → E *ᵥ (f * w) = f * (E *ᵥ w))
    (c : ℂ) (ht : a (Irr.triv G) = c) (i : Irr G)
    (hi : i = Irr.triv G ∨ coord i f ≠ 0 ∨ coord i (aux f) ≠ 0) :
    a i = c := by
  have h1 : E *ᵥ (1 : G → ℂ) = c • (1 : G → ℂ) := by
    rw [← show Irr.charFun G (Irr.triv G) = 1 from funext (Irr.charFun_triv G), he, ht]
  have h2 : E *ᵥ f = c • f := by
    simpa only [h1, mul_one, mul_smul_comm] using hc 1 (fun _ _ => rfl)
  have h3 : E *ᵥ aux f = c • aux f := by
    rw [aux, mulVec_sub, mulVec_smul, h1, hc _ hf, h2, mul_smul_comm, smul_sub,
      smul_comm (3 : ℂ) c]
  have h (w : G → ℂ) (hw : IsClassFun G w) (hw' : E *ᵥ w = c • w)
      (hn : coord i w ≠ 0) : a i = c := by
    have hdiag := diagonal_coord he hw i
    rw [hw', map_smul, smul_eq_mul] at hdiag
    exact mul_right_cancel₀ hn hdiag.symm
  rcases hi with rfl | hi | hi
  · exact ht
  · exact h f hf h2 hi
  · exact h (aux f) (fun x y => by simp [aux, hf x y]) h3 hi

/-- Suppose the order of a finite group is eight times an odd number. Let `f` be a
class function with values in `{2,-2,0}`, invariant under inversion and odd powers, with
both `f` and `3 - f²` of mean zero and with integral irreducible coefficients. Multiplying
by `f` takes each irreducible in their combined support or the trivial character into the
span of those same characters. -/
public theorem closed_support (f : G → ℂ) (hf : IsClassFun G f)
    (hv : ∀ g, f g = 2 ∨ f g = -2 ∨ f g = 0) (hinv : ∀ g, f g⁻¹ = f g)
    (hp : ∀ g (n : ℕ), Odd n → f (g ^ n) = f g)
    (k : ℕ) (hk : Nat.card G = 8 * k) (ho : Odd k)
    (h0 : coord (Irr.triv G) f = 0) (h1 : coord (Irr.triv G) (aux f) = 0)
    (hz : ∀ i, ∃ x b : ℤ, coord i f = (x : ℂ) ∧ coord i (aux f) = (b : ℂ))
    (i : Irr G) (hi : i = Irr.triv G ∨ coord i f ≠ 0 ∨ coord i (aux f) ≠ 0)
    (j : Irr G) (hj : coord j (f * Irr.charFun G i) ≠ 0) :
    j = Irr.triv G ∨ coord j f ≠ 0 ∨ coord j (aux f) ≠ 0 := by
  classical
  have hclass (g x : G) : indicator f (g * x * g⁻¹) = indicator f x := by
    simp only [indicator, hf x g]
  have hq (j : Irr G) : ∃ q : ℚ, (q : ℂ) = ∑ g, (indicator f g : ℂ) * Irr.charFun G j g := by
    obtain ⟨x, b, hx, hb⟩ := hz j
    refine ⟨k * (3 * (if Irr.triv G = j then 1 else 0) - b + 2 * x), ?_⟩
    rw [indicator_sum f hv hinv k hk, hx, hb, coord_one]
    push_cast
    split <;> simp
  obtain ⟨D, c, a, hc, hs, hd, he, ht, hzero⟩ :=
    odd_projection (indicator f) hclass (weight_odd f hv hinv k hk ho h0 h1) hq
  let E := D.map (Int.castRingHom ℂ)
  have comm (w : G → ℂ) (hw : IsClassFun G w) : E *ᵥ (f * w) = f * (E *ᵥ w) := by
    funext g
    exact commute_of_odd_powers D c hc hs hd f (fun y x => hf x y) hp w (fun y x => hw x y) g
  have hai := block hf he comm _ ht i hi
  have hχ := Irr.charFun_classfun G i
  have hcj := diagonal_coord he (w := f * Irr.charFun G i)
    (fun x y => by simp only [Pi.mul_apply, hf x y, hχ x y]) j
  change coord j (E *ᵥ _) = _ at hcj
  rw [comm _ hχ, show E *ᵥ Irr.charFun G i = _ from he i, mul_smul_comm, map_smul,
    smul_eq_mul, hai] at hcj
  by_contra! hn
  have hj0 := hzero j (by simp [indicator_sum f hv hinv k hk, hn.2.1, hn.2.2,
    coord_one, Ne.symm hn.1])
  have hca : (c : ℂ) = a j := mul_right_cancel₀ hj hcj
  have : c = 0 := Int.cast_eq_zero.mp (hca.trans hj0)
  obtain ⟨m, hm⟩ := hc
  omega

end BrauerSuzuki
