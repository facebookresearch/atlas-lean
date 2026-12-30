/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.RootLemma
import MathlibExt.GroupTheory.ThreeClassesNoReal.HNNTree

/-!
# One-relator groups without torsion (Karrass–Magnus–Solitar)
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.KMS

open MathlibExt.GroupTheory.Internal.Freiheitssatz
open MathlibExt.GroupTheory.Internal.Freiheitssatz.Magnus
open FreeGroup Approx GroupCoherence RootLemma

-- No nonidentity element has finite order.
def TF (G : Type*) [Group G] : Prop := ∀ g : G, IsOfFinOrder g → g = 1

private theorem TF.of_injective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (h : TF H) : TF G := by
  intro g hg
  apply hf
  rw [_root_.map_one]
  exact h _ (MonoidHom.isOfFinOrder f hg)

private theorem tf_freeGroup (Y : Type*) : TF (FreeGroup Y) := by
  intro g hg
  obtain ⟨N, hN, hgN⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
  have : g ^ N = 1 ^ N := by rw [hgN, one_pow]
  exact pow_left_injective hN.ne' this

private theorem tf_hnn {H : Type} [Group H] {A B : Subgroup H} (φ : A ≃* B) (hH : TF H) :
    TF (HNNExtension H A B φ) :=
  ThreeClassesNoReal.HNN.torsion φ hH

private theorem tf_step {X : Type} [DecidableEq X] [Finite X] (r : FreeGroup X)
    (hr : IsCyclicallyReduced r.toWord) (t : X) (hσ : (toSplit t r).right = 1)
    (hx : ∃ p ∈ r.toWord, p.1 ≠ t)
    (hroot : ∀ (v : FreeGroup X) (k : ℕ), v ^ k = r → k ≤ 1)
    (IH : ∀ (W : Type) [DecidableEq W] [Finite W] (s : FreeGroup W),
      IsCyclicallyReduced s.toWord → s.toWord.length = r.toWord.countP (fun p => p.1 ≠ t) →
        (∀ (v : FreeGroup W) (k : ℕ), v ^ k = s → k ≤ 1) →
          TF (PresentedGroup ({s} : Set (FreeGroup W)))) :
    TF (PresentedGroup ({r} : Set (FreeGroup X))) := by
  obtain ⟨W, _, _, rI, A, B, φ, e, hcr, hlen, -, -, hpow⟩ := exists_magnus_hnn r hr t hσ hx
  have hH := IH W rI hcr hlen (fun v k hv => by
    obtain ⟨w, hw⟩ := hpow v k hv.symm
    exact hroot w k hw.symm)
  exact TF.of_injective e.toMonoidHom e.injective (tf_hnn φ hH)

variable {X : Type} [DecidableEq X]

omit [DecidableEq X] in
private theorem tf_of_zpow (y : X) (k : ℤ) (hk : k = 1 ∨ k = -1) :
    TF (PresentedGroup ({FreeGroup.of y ^ k} : Set (FreeGroup X))) := by
  classical
  set r := FreeGroup.of y ^ k
  have hFS : FS r y := fs_of_only r y (by
    intro p hp
    rcases hk with rfl | rfl
    · have hp' : p = (y, true) := by simpa [r, FreeGroup.toWord_of] using hp
      rw [hp']
    · have hp' : p = (y, false) := by
        simpa [r, FreeGroup.toWord_inv, FreeGroup.toWord_of, FreeGroup.invRev] using hp
      rw [hp'])
  have hy : (PresentedGroup.of y : PresentedGroup ({r} : Set (FreeGroup X))) = 1 := by
    have h1 : (PresentedGroup.mk ({r} : Set (FreeGroup X)) r) = 1 :=
      PresentedGroup.one_of_mem (Set.mem_singleton _)
    rcases hk with rfl | rfl
    · have h2 := h1
      simp only [r, zpow_one] at h2
      exact h2
    · have h2 := h1
      simp only [r, zpow_neg, zpow_one, _root_.map_inv, inv_eq_one] at h2
      exact h2
  have hsurj : ∀ g : PresentedGroup ({r} : Set (FreeGroup X)), ∃ a, magnusMap r y a = g := by
    intro g
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ g
    induction w using FreeGroup.induction_on with
    | one => exact ⟨1, by simp⟩
    | of z =>
      by_cases hz : z = y
      · subst hz
        exact ⟨1, by rw [_root_.map_one]; exact hy.symm⟩
      · exact ⟨FreeGroup.of ⟨z, hz⟩, rfl⟩
    | inv_of z ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨a⁻¹, by rw [_root_.map_inv, ha, _root_.map_inv]⟩
    | mul a b ha hb =>
      obtain ⟨a', ha'⟩ := ha
      obtain ⟨b', hb'⟩ := hb
      exact ⟨a' * b', by rw [_root_.map_mul, ha', hb', _root_.map_mul]⟩
  intro g hg
  obtain ⟨a, rfl⟩ := hsurj g
  have ha : IsOfFinOrder a := by
    obtain ⟨N, hN, hN1⟩ := isOfFinOrder_iff_pow_eq_one.mp hg
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hFS ?_⟩
    rw [_root_.map_pow, hN1, _root_.map_one]
  rw [tf_freeGroup _ a ha, _root_.map_one]

variable {X : Type} [DecidableEq X]

private theorem nielsen_psi (x y : X) (hxy : x ≠ y) (α β : ℤ) :
    (FreeGroup.lift fun o : Option X => if o = some y then FreeGroup.of (some y) *
      FreeGroup.of none ^ α else FreeGroup.of o).comp (psi x y α β) = psi0 x β := by
  apply FreeGroup.ext_hom
  intro w
  simp only [MonoidHom.comp_apply, psi, psi0, FreeGroup.lift_apply_of, psiGen]
  by_cases hw : w = x
  · subst hw
    simp [_root_.map_zpow]
  · by_cases hwy : w = y
    · subst hwy
      simp [hw, _root_.map_zpow, mul_assoc]
    · simp [hw, hwy]

-- For distinct letters x and y, β ≠ 0 and cyclically reduced r containing a letter other than x,
-- the substitution preserves the condition of not being a proper power.
theorem psi_not_pow (x y : X) (hxy : x ≠ y) (α β : ℤ) (hβ : β ≠ 0) (r : FreeGroup X)
    (hr : IsCyclicallyReduced r.toWord) (hroot : ∀ (v : FreeGroup X) (k : ℕ), v ^ k = r → k ≤ 1)
    (hy : ∃ p ∈ r.toWord, p.1 ≠ x) :
    ∀ (v : FreeGroup (Option X)) (k : ℕ), v ^ k = psi x y α β r → k ≤ 1 := by
  intro v k hv
  set N := FreeGroup.lift fun o : Option X => if o = some y then FreeGroup.of (some y) *
      FreeGroup.of none ^ α else FreeGroup.of o
  refine psi0_not_pow hβ r hr hroot hy (N v) k ?_
  rw [← _root_.map_pow, hv, ← MonoidHom.comp_apply, nielsen_psi x y hxy α β]

private theorem tf_of_isCyclicallyReduced (n : ℕ) :
    ∀ (X : Type) [DecidableEq X] [Finite X] (r : FreeGroup X), IsCyclicallyReduced r.toWord →
      r.toWord.length = n → (∀ (v : FreeGroup X) (k : ℕ), v ^ k = r → k ≤ 1) →
        TF (PresentedGroup ({r} : Set (FreeGroup X))) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X _ _ r hr hn hroot
    rcases hw : r.toWord with _ | ⟨p₀, w⟩
    · have hr1 : r = 1 := FreeGroup.toWord_eq_nil_iff.mp hw
      subst hr1
      exact TF.of_injective trivialEquiv.symm.toMonoidHom trivialEquiv.symm.injective
        (tf_freeGroup X)
    · have hp₀ : p₀ ∈ r.toWord := by rw [hw]; exact List.mem_cons_self
      set y := p₀.1 with hy
      have hyocc : Occurs r y := ⟨p₀.2, hp₀⟩
      by_cases honly : ∀ p ∈ r.toWord, p.1 = y
      · obtain ⟨k, rfl⟩ := exists_zpow_of_only r y honly
        have hk : k = 1 ∨ k = -1 := by
          have hk0 : k ≠ 0 := by
            rintro rfl
            rw [zpow_zero, FreeGroup.toWord_one] at hw
            exact absurd hw (by simp)
          have h1 := hroot ((FreeGroup.of y) ^ (Int.sign k)) k.natAbs (by
            rw [← zpow_natCast, ← zpow_mul]
            congr 1
            rcases lt_trichotomy k 0 with h | h | h
            · rw [Int.sign_eq_neg_one_of_neg h]; omega
            · exact absurd h hk0
            · rw [Int.sign_eq_one_of_pos h]; omega)
          have h2 : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk0
          omega
        exact tf_of_zpow y k hk
      · push Not at honly
        obtain ⟨p, hp, hpy⟩ := honly
        by_cases hzero : ∃ t, Occurs r t ∧ (toSplit t r).right = 1
        · obtain ⟨t, ⟨c, hc⟩, hσ⟩ := hzero
          have hx : ∃ q ∈ r.toWord, q.1 ≠ t := by
            by_cases ht : t = y
            · exact ⟨p, hp, by rw [ht]; exact hpy⟩
            · exact ⟨p₀, hp₀, fun h => ht (h.symm.trans hy.symm)⟩
          refine tf_step r hr t hσ hx hroot fun W _ _ s hs hlen hsroot => ?_
          exact ih s.toWord.length (by
            rw [hlen, ← hn]
            exact countP_ne_lt t _ ⟨c, hc⟩) W s hs rfl hsroot
        · push Not at hzero
          have hxocc : Occurs r p.1 := ⟨p.2, hp⟩
          set x := p.1 with hx
          set α := Multiplicative.toAdd (expSumHom x r) with hαdef
          set β := Multiplicative.toAdd (expSumHom y r) with hβdef
          have hβ : β ≠ 0 := by
            intro h
            apply hzero y hyocc
            rw [toSplit_right_eq]
            have : expSumHom y r = Multiplicative.ofAdd β := rfl
            rw [this, h]
            rfl
          obtain ⟨v, c, hvcr, hvc, hvsub⟩ := exists_cyclicallyReduced_conj (psi x y α β r)
          have hσv : (toSplit none v).right = 1 := by
            rw [toSplit_right_eq, ← expSumHom_conj none c v, ← hvc,
              expSumHom_none_psi x y α β hpy]
            have h1 : expSumHom x r = Multiplicative.ofAdd α := rfl
            have h2 : expSumHom y r = Multiplicative.ofAdd β := rfl
            rw [h1, h2, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
            simp only [smul_eq_mul]
            rw [show β * α + -α * β = 0 by ring]
            rfl
          have hyv : Occurs v (some y) := by
            apply occurs_of_expSumHom_ne
            rw [← expSumHom_conj (some y) c v, ← hvc, expSumHom_some_psi x y α β hpy]
            intro h
            apply hzero y hyocc
            rw [toSplit_right_eq, h]
          have hlt := shorter_rewriting x y α β r v hxocc hvsub n hn
          rw [length_rewriteAux_eq_countP] at hlt
          have hvroot : ∀ (w : FreeGroup (Option X)) (k : ℕ), w ^ k = v → k ≤ 1 := by
            intro w k hwk
            refine psi_not_pow x y hpy α β hβ r hr hroot ⟨p₀, hp₀, fun h => hpy (h ▸ hy)⟩
              (c * w * c⁻¹) k ?_
            rw [conj_pow, hwk, hvc]
          have htfv : TF (PresentedGroup ({v} : Set (FreeGroup (Option X)))) := by
            obtain ⟨d, hd⟩ := hyv
            refine tf_step v hvcr none hσv ⟨_, hd, Option.some_ne_none y⟩ hvroot
              fun W _ _ s hs hlen hsroot => ?_
            exact ih s.toWord.length (by rw [hlen]; exact hlt) W s hs rfl hsroot
          have htf1 : TF (PresentedGroup ({psi x y α β r} : Set (FreeGroup (Option X)))) := by
            rw [hvc]
            exact TF.of_injective (conjEquiv v c).symm.toMonoidHom
              (conjEquiv v c).symm.injective htfv
          exact TF.of_injective _ (caseBRho_injective x y α β hβ r) htf1

-- Torsion-freeness for a root relator.
theorem tf_of_root {n : ℕ} (u : FreeGroup (Fin n))
    (hroot : ∀ (v : FreeGroup (Fin n)) (k : ℕ), v ^ k = u → k ≤ 1) :
    TF (PresentedGroup ({u} : Set (FreeGroup (Fin n)))) := by
  classical
  obtain ⟨v, c, hvcr, hvc, -⟩ := exists_cyclicallyReduced_conj u
  have hvroot : ∀ (w : FreeGroup (Fin n)) (k : ℕ), w ^ k = v → k ≤ 1 := by
    intro w k hwk
    refine hroot (c * w * c⁻¹) k ?_
    rw [conj_pow, hwk, hvc]
  have htf := tf_of_isCyclicallyReduced _ (Fin n) v hvcr rfl hvroot
  rw [hvc]
  exact TF.of_injective (conjEquiv v c).symm.toMonoidHom (conjEquiv v c).symm.injective htf

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.KMS
