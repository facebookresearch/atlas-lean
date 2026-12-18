/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.Pow
public import CSLibExt.Computability.Complexity.BinReg.Lib.Test
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.Model

/-!
# Integer roots and the perfect-power test

`rootProg` computes integer roots by binary search (`rootSearch`), and `ppProg` runs the
perfect-power test `perfectPowerRef`.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/-- **Integer roots by binary search.** Register `107` becomes
`rootSearch n b fuel 0 (n + 1)` for `n, b, fuel` in registers `104, 105, 106`; registers `104` to
`127` may be clobbered. -/
def rootProg : Stmt 128 :=
  .seq (.zero 107) (.seq (.copy 108 104) (.seq (.inc 108) (forLoop 0 1 106
    (.seq (.copy 109 107) (.seq (.inc 109) (.ite (.lt 109 108)
      (.seq (.add 110 107 108) (.seq (.half 110) (.seq (.copy 112 110) (.seq (.copy 113 105)
        (.seq powProg (.ite (.lt 104 114) (.copy 108 110) (.copy 107 110)))))))
      skip))))))

/-- **Specification of `rootProg`.** -/
theorem root_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : σ 104 < 2 ^ K) (hb : σ 105 ≤ K)
    (hf : σ 106 ≤ K) :
    WP rootProg σ (40 * (K + 1) ^ 3) fun σ' =>
      σ' 107 = rootSearch (σ 104) (σ 105) (σ 106) 0 (σ 104 + 1) ∧ Frame 104 σ σ' := by
  wp_apply WP.le
  · wp_apply WP.seq (WP.zero' 107)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.copy' 108 104)
    rintro σ₂ rfl
    wp_apply WP.seq (WP.inc' 108)
    rintro σ₃ rfl
    norm_regs
    wp_apply WP.forLoop' (by decide) (by decide)
      (fun (p : ℕ × ℕ) τ => Consts τ ∧ Frame 104 σ τ ∧ τ 104 = σ 104 ∧ τ 105 = σ 105 ∧
        τ 107 = p.1 ∧ τ 108 = p.2 ∧ p.1 < p.2 ∧ p.2 ≤ σ 104 + 1)
      (rootStep (σ 104) (σ 105)) _ K (a := (0, σ 104 + 1))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      simp_all
    · intro i _ τ
      generalize (rootStep (σ 104) (σ 105))^[i] (0, σ 104 + 1) = p
      obtain ⟨lo, hi⟩ := p
      rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ hz ho hpos
      dsimp only at h5 h6 h7 h8
      wp_apply WP.seq (WP.copy' 109 107)
      rintro τ₁ rfl
      wp_apply WP.seq (WP.inc' 109)
      rintro τ₂ rfl
      norm_regs
      wp_apply WP.ite
      · intro hlt
        have hlt' : lo + 1 < hi := by simpa [Cond.eval, h5, h6] using hlt
        wp_apply WP.seq (WP.add' 110 107 108)
        rintro τ₃ rfl
        wp_apply WP.seq (WP.half' 110)
        rintro τ₄ rfl
        wp_apply WP.seq (WP.copy' 112 110)
        rintro τ₅ rfl
        wp_apply WP.seq (WP.copy' 113 105)
        rintro τ₆ rfl
        norm_regs
        wp_apply WP.seq (pow_spec (K := K) (E := K) (by simpa using h1) ?_ ?_)
        · rintro τ₇ ⟨hp, hf7⟩
          norm_regs at hp
          have hc7 : Consts τ₇ := hf7.consts (by norm_num) (by simpa using h1)
          have hF7 : Frame 104 σ τ₇ := Frame.trans_mono (by simpa using h2) hf7 (by norm_num)
          unfold Frame at hf7
          wp_apply WP.ite
          · intro hcnd
            apply WP.copy
            have : σ 104 < ((lo + hi) / 2) ^ σ 105 := by
              simpa [Cond.eval, hf7, hp, h3, h4, h5, h6] using hcnd
            have hs : rootStep (σ 104) (σ 105) (lo, hi) = (lo, (lo + hi) / 2) := by
              simp [rootStep, hlt', not_le.mpr this]
            rw [hs]
            refine ⟨⟨by simpa using hc7, by simpa using hF7, ?_⟩, ?_⟩ <;>
              simp [hf7, h3, h4, h5, h6, hz, ho]
            omega
          · intro hcnd
            apply WP.copy
            have : ((lo + hi) / 2) ^ σ 105 ≤ σ 104 := by
              simpa [Cond.eval, hf7, hp, h3, h4, h5, h6] using hcnd
            have hs : rootStep (σ 104) (σ 105) (lo, hi) = ((lo + hi) / 2, hi) := by
              simp [rootStep, hlt', this]
            rw [hs]
            refine ⟨⟨by simpa using hc7, by simpa using hF7, ?_⟩, ?_⟩ <;>
              simp [hf7, h3, h4, h5, h6, hz, ho]
            omega
        · have : (lo + hi) / 2 < 2 ^ K := lt_of_le_of_lt (by omega) hn
          simpa [h5, h6] using this
        · simpa [h4] using hb
      · intro hcnd
        apply WP.skip
        have : ¬ lo + 1 < hi := by simpa [Cond.eval, h5, h6] using hcnd
        have hs : rootStep (σ 104) (σ 105) (lo, hi) = (lo, hi) := by
          simp only [rootStep, this, ↓reduceIte]
        rw [hs]
        refine ⟨⟨by simpa using h1, by simpa using h2, ?_⟩, ?_⟩ <;>
          simp [h3, h4, h5, h6, hz, ho, h7, h8]
    · refine ⟨by simpa using hc, by simp, ?_⟩
      simp
    · simp [hc.1]
    · simp [hc.2]
    · exact hf
    · rintro σ' ⟨_, hF, -, -, h5, -⟩ - -
      refine ⟨?_, hF⟩
      rw [h5, rootSearch_eq_iterate]
      simp
  · ring_nf
    omega

/-- **The perfect-power test.** Register `100` becomes nonzero exactly when
`perfectPowerRef n` holds, for `n` in register `96` and `Nat.size n` in register `97`; registers
`96` to `127` may be clobbered. -/
def ppProg : Stmt 128 :=
  .seq (.copy 98 97) (.seq (.sub 98 98 1) (.seq (.zero 99) (.seq (.inc 99) (.seq (.inc 99)
  (.seq (.zero 100) (.seq (.copy 101 97) (.seq (.inc 101) (forLoop 0 1 98
    (.seq (.copy 104 96) (.seq (.copy 105 99) (.seq (.copy 106 101) (.seq rootProg
    (.seq (.copy 112 107) (.seq (.copy 113 99) (.seq powProg (.seq (eqT 102 114 96)
    (.seq (.add 100 100 102) (.inc 99))))))))))))))))))

/-- **Specification of `ppProg`.** -/
theorem pp_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : σ 96 < 2 ^ K)
    (hS : σ 97 = Nat.size (σ 96)) :
    WP ppProg σ (400 * (K + 1) ^ 4) fun σ' =>
      decide (σ' 100 ≠ 0) = perfectPowerRef (σ 96) ∧ Frame 96 σ σ' := by
  have hSK : σ 97 ≤ K := hS ▸ size_le_of_lt hn
  set f : ℕ → Bool := fun b => rootFloor (σ 96) b ^ b == σ 96 with hfdef
  wp_apply WP.le
  · wp_apply WP.seq (WP.copy' 98 97)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.sub' 98 98 1)
    rintro σ₂ rfl
    wp_apply WP.seq (WP.zero' 99)
    rintro σ₃ rfl
    wp_apply WP.seq (WP.inc' 99)
    rintro σ₄ rfl
    wp_apply WP.seq (WP.inc' 99)
    rintro σ₅ rfl
    wp_apply WP.seq (WP.zero' 100)
    rintro σ₆ rfl
    wp_apply WP.seq (WP.copy' 101 97)
    rintro σ₇ rfl
    wp_apply WP.seq (WP.inc' 101)
    rintro σ₈ rfl
    norm_regs
    wp_apply WP.forLoop' (by decide) (by decide)
      (fun (p : ℕ × Bool) τ => Consts τ ∧ Frame 96 σ τ ∧ τ 96 = σ 96 ∧ τ 101 = σ 97 + 1 ∧
        τ 99 = p.1 ∧ decide (τ 100 ≠ 0) = p.2)
      (anyStep f) _ K (a := (2, false))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6⟩
      simp_all
    · intro i hi τ
      rw [anyStep_iterate]
      rintro ⟨h1, h2, h3, h4, h5, h6⟩ hz ho hpos
      norm_regs at hi
      rw [hc.2] at hi
      dsimp only at h5 h6
      wp_apply WP.seq (WP.copy' 104 96)
      rintro τ₁ rfl
      wp_apply WP.seq (WP.copy' 105 99)
      rintro τ₂ rfl
      wp_apply WP.seq (WP.copy' 106 101)
      rintro τ₃ rfl
      norm_regs
      wp_apply WP.seq (root_spec (K := K + 1) (by simpa using h1) ?_ ?_ ?_)
      · rintro τ₄ ⟨hr4, hf4⟩
        norm_regs at hr4
        have hc4 : Consts τ₄ := hf4.consts (by norm_num) (by simpa using h1)
        have hF4 : Frame 96 σ τ₄ := Frame.trans_mono (by simpa using h2) hf4 (by norm_num)
        unfold Frame at hf4
        wp_apply WP.seq (WP.copy' 112 107)
        rintro τ₅ rfl
        wp_apply WP.seq (WP.copy' 113 99)
        rintro τ₆ rfl
        norm_regs
        wp_apply WP.seq (pow_spec (K := K) (E := K) (by simpa using hc4) ?_ ?_)
        · rintro τ₇ ⟨hp7, hf7⟩
          norm_regs at hp7
          have hc7 : Consts τ₇ := hf7.consts (by norm_num) (by simpa using hc4)
          have hF7 : Frame 96 σ τ₇ := Frame.trans_mono (by simpa using hF4) hf7 (by norm_num)
          unfold Frame at hf7
          wp_apply WP.seq (eqT_spec 102 114 96 _)
          rintro τ₈ rfl
          wp_apply WP.seq (WP.add' 100 100 102)
          rintro τ₉ rfl
          apply WP.inc
          norm_regs
          have e100 : τ₇ 100 = τ 100 := by simp [hf7, hf4]
          have e96 : τ₇ 96 = σ 96 := by simp [hf7, hf4, h3]
          have e114 : τ₇ 114 = rootFloor (σ 96) (2 + i) ^ (2 + i) := by
            rw [hp7]
            simp [hf4, hr4, h3, h4, h5, rootFloor, hS]
          refine ⟨⟨by simpa using hc7, by simpa using hF7, by simpa using e96, ?_, ?_, ?_⟩,
            ?_, ?_, ?_⟩
          · simp [hf7, hf4, h4]
          · simp [hf7, hf4, h5, anyStep]
          · simp only [anyStep, e100, e96, e114]
            rw [← h6, hfdef]
            by_cases h0 : τ 100 = 0 <;>
              by_cases hb : rootFloor (σ 96) (2 + i) ^ (2 + i) = σ 96 <;> simp [h0, hb]
          · simp [hf7, hf4]
          · exact hc7.1
          · exact hc7.2
        · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, hr4, h3,
            h4, hS]
          exact lt_of_le_of_lt (rootFloor_le _ _) hn
        · simp [hf4, h5]
          omega
      · simpa [h3] using lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega))
      · simp [h5]
        omega
      · simp [h4]
        omega
    · refine ⟨by simpa using hc, by simp, by simp, by simp, by simp, by simp⟩
    · simp [hc.1]
    · simp [hc.2]
    · simp [hc.2]
      omega
    · rintro σ' ⟨_, hF, -, -, -, h6⟩ - -
      refine ⟨?_, hF⟩
      norm_regs at h6
      rw [h6, anyStep_iterate, perfectPowerRef, hc.2, hS]
      simp [hfdef]
  · ring_nf
    omega
end Cslib.Complexity.BinReg
