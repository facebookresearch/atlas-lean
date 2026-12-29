/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Translate
public import MathlibExt.GraphTheory.CayleyReturn.Derived
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squaring translation errors

For `Steps S`, `Steps B`, and `B ⊆ S ^ r`, the estimate compares displacements of elements of
`B` with those of their conjugated commutators. Starting from `Moves A n (S ^ v) M (1 / E) s`
for all `s ∈ B`, it uses `E ≥ 1`, `L ≥ 0`, `2 * E * L ≤ M`, and `r * (l + 3) + u ≤ v` to
normalize the intermediate translation difference.
-/

public section

open Finset
open scoped Pointwise commutatorElement

namespace MathlibExt.GraphTheory.CayleyReturn

variable {G : Type*} [Group G]

private noncomputable def delta (s : G) (f : G → ℝ) := shift s f - f

private lemma delta_bracket (s u c : G) (f : G → ℝ) :
    delta (c * ⁅s,u⁆ * c⁻¹) f = shift c
      (delta s (delta u (shift (s⁻¹*u⁻¹*c⁻¹) f)) - delta u (delta s (shift (s⁻¹*u⁻¹*c⁻¹) f))) := by
  funext x
  simp only [delta, shift, Pi.sub_apply, commutatorElement_def, mul_inv_rev, inv_inv,
    mul_assoc, mul_inv_cancel_left]
  ring

variable [DecidableEq G] {A B S : Finset G} {n l u v r : ℕ} {E L M : ℝ}

private lemma twice (hE : 0 < E) (hM : 2 * E * L ≤ M)
    {s a : G} (hs : Moves A n B M (1 / E) s) (ha : Moves A n B M (1 / E) a)
    {f : G → ℝ} (hf : Input B L f) (hf' : Input B L (shift a f)) (hLM : L ≤ M)
    (hf1 : ∀ x, |smooth A f n x| ≤ 1) (x : G) :
    |delta s (delta a (smooth A f n)) x| ≤ 1 / E ^ 2 := by
  have h := ha f ⟨fun y ↦ (hf.bound y).trans hLM, hf.outside⟩ hf1
  have hh : Input B M (E • delta a f) := by
    constructor
    · intro y
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hE]
      have hd : |delta a f y| ≤ L + L :=
        (abs_sub ..).trans (add_le_add (hf'.bound y) (hf.bound y))
      linarith [mul_le_mul_of_nonneg_left hd hE.le]
    · intro y hy
      simp only [Pi.smul_apply, delta, Pi.sub_apply, hf'.outside y hy, hf.outside y hy,
        sub_zero, smul_zero]
  have he : smooth A (E • delta a f) n = E • delta a (smooth A f n) := by
    rw [smooth_smul, delta, smooth_sub, smooth_shift]; rfl
  have h1 : ∀ y, |smooth A (E • delta a f) n y| ≤ 1 := by
    intro y
    rw [he, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hE, mul_comm]
    exact (le_div_iff₀ hE).mp (h y)
  have ht := hs _ hh h1 x
  rw [he] at ht
  change |E * delta a (smooth A f n) (s⁻¹ * x) - E * delta a (smooth A f n) x| ≤ _ at ht
  rw [← mul_sub, abs_mul, abs_of_pos hE, mul_comm, ← le_div_iff₀ hE] at ht
  rw [sq, div_mul_eq_div_div]
  exact ht

/-- For finite sets `S, B, A`, suppose `S` and `B` contain the identity and are inverse-closed,
`B ⊆ S ^ r`, `E ≥ 1`, `L ≥ 0`, `2 * E * L ≤ M`, and `r * (l + 3) + u ≤ v`. If
`Moves A n (S ^ v) M (1 / E) s` holds for every `s ∈ B`, then `Moves A n (S ^ u) L (2 / E^2) g`
holds for every `g ∈ brackets B l`. -/
theorem moves_brackets (hS : Steps S) (ha : Steps B) (hc : B ⊆ S ^ r)
    (hE : 1 ≤ E) (hL : 0 ≤ L) (hM : 2 * E * L ≤ M) (hr : r * (l + 3) + u ≤ v)
    (hm : ∀ s ∈ B, Moves A n (S ^ v) M (1 / E) s) :
    ∀ g ∈ brackets B l, Moves A n (S ^ u) L (2 / E ^ 2) g := by
  intro g hg f hf h1 x
  obtain ⟨c,hc',s,hs,a,ha',rfl⟩ := mem_brackets.mp hg
  let p := s⁻¹ * a⁻¹ * c⁻¹
  have hp : p ∈ S ^ (r * (l + 2)) := by
    have hl : B ^ l ⊆ S ^ (r*l) := by rw [pow_mul]; exact pow_subset_pow_left hc
    rw [show r * (l + 2) = r+r+r*l by ring, pow_add, pow_add]
    exact mul_mem_mul (mul_mem_mul (hc (ha.inv hs)) (hc (ha.inv ha'))) (hl ((ha.pow _).inv hc'))
  have hle : S ^ r * S ^ (r * (l + 2)) * S ^ u ⊆ S ^ v := by
    rw [← pow_add, ← pow_add]
    apply pow_subset_pow_right hS.one
    linarith
  have hv : Input (S ^ v) L (shift p f) :=
    hf.shift_of_mem (show p ∈ S ^ r * S ^ (r * (l + 2)) by
      simpa using mul_mem_mul (hS.pow r).one hp) hle
  have hv' (b) (hb : b ∈ B) : Input (S ^ v) L (shift b (shift p f)) := by
    rw [show shift b (shift p f) = shift (b*p) f by funext y; simp [shift,mul_assoc]]
    exact hf.shift_of_mem (mul_mem_mul (hc hb) hp) hle
  have hw : ∀ y, |smooth A (shift p f) n y| ≤ 1 := by
    rw [smooth_shift]; exact fun _ ↦ h1 _
  have hLM : L ≤ M := by nlinarith
  have t := twice (by linarith : 0 < E) hM (hm _ hs) (hm _ ha') hv (hv' a ha') hLM hw
    (c⁻¹*x)
  have t' := twice (by linarith : 0 < E) hM (hm _ ha') (hm _ hs) hv (hv' s hs) hLM hw
    (c⁻¹*x)
  rw [smooth_shift] at t t'
  change |delta _ (smooth A f n) x| ≤ _
  rw [delta_bracket]
  exact (abs_sub ..).trans ((add_le_add t t').trans (by ring_nf; exact le_rfl))

end MathlibExt.GraphTheory.CayleyReturn
