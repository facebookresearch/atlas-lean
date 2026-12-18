/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.Mul
public import CSLibExt.Computability.Complexity.BinReg.Lib.Test

/-!
# Division with remainder

`divModProg` divides register `120` by register `121` by binary long division, in a number of
steps linear in the bit length of register `120`.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **Division with remainder.** Registers `122` and `123` become the quotient and the remainder
of register `120` divided by register `121`, by binary long division: the divisor is doubled in
register `124` until it exceeds the dividend, counting the doublings in register `125`, and then
halved back once per doubling, subtracting it from the remainder whenever it fits; registers
`120` to `127` may be clobbered. -/
def divModProg : Stmt 128 :=
  .seq (.copy 123 120) (.seq (.zero 122) (.seq (.copy 124 121) (.seq (.zero 125)
    (.seq (.copy 126 120) (.seq (.inc 126) (.seq
      (.loop (.lt 124 126) (.seq (.dbl 124) (.inc 125)))
      (.loop (.lt 0 125) (.seq (.half 124) (.seq (.dbl 122)
        (.seq (.ite (.lt 123 124) skip (.seq (.sub 123 123 124) (.inc 122)))
          (.sub 125 125 1)))))))))))

/-- **Specification of `divModProg`.** With register `121` positive and register `120` below
`2 ^ K`, registers `122` and `123` end holding the quotient and the remainder of register `120`
divided by register `121` within `20 * K + 20` steps; registers below `120` are unchanged. -/
theorem divMod_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hd : 0 < σ 121) (ha : σ 120 < 2 ^ K) :
    WP divModProg σ (20 * K + 20) fun σ' =>
      σ' 122 = σ 120 / σ 121 ∧ σ' 123 = σ 120 % σ 121 ∧ Frame 120 σ σ' := by
  wp_apply WP.le
  · wp_apply WP.seq (WP.copy' 123 120)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.zero' 122)
    rintro σ₂ rfl
    wp_apply WP.seq (WP.copy' 124 121)
    rintro σ₃ rfl
    wp_apply WP.seq (WP.zero' 125)
    rintro σ₄ rfl
    wp_apply WP.seq (WP.copy' 126 120)
    rintro σ₅ rfl
    wp_apply WP.seq (WP.inc' 126)
    rintro σ₆ rfl
    wp_apply WP.seq (P := fun τ => Consts τ ∧ Frame 120 σ τ ∧ τ 124 = σ 121 * 2 ^ τ 125 ∧
      τ 125 ≤ K ∧ τ 122 = 0 ∧ τ 123 = σ 120 ∧ σ 120 < τ 124)
    · wp_apply WP.loop' (fun τ => Consts τ ∧ Frame 120 σ τ ∧ τ 122 = 0 ∧ τ 123 = σ 120 ∧
          τ 126 = σ 120 + 1 ∧ τ 124 = σ 121 * 2 ^ τ 125 ∧ τ 125 ≤ K) (fun τ => K - τ 125) K
      · rintro τ ⟨hcτ, hfτ, h2, h3, h6, h4, h5⟩ hcond
        have hlt : τ 124 < τ 126 := by simpa [Cond.eval] using hcond
        have hck : τ 125 < K := by
          have h1 : 2 ^ τ 125 ≤ σ 121 * 2 ^ τ 125 := Nat.le_mul_of_pos_left _ hd
          have h2 : 2 ^ τ 125 < 2 ^ K := by omega
          exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
        wp_apply WP.seq (WP.dbl' 124)
        rintro τ₁ rfl
        apply WP.inc
        refine ⟨⟨(hcτ.upd 124 _).upd 125 _, (hfτ.upd 124 _).upd 125 _, by simp [h2],
          by simp [h3], by simp [h6], ?_, by simp; omega⟩, by simp; omega⟩
        simp [h4, pow_succ]
        ring
      · exact ⟨((((((hc.upd 123 _).upd 122 _).upd 124 _).upd 125 _).upd 126 _).upd 126 _),
          ((((((Frame.refl _ _).upd 123 _).upd 122 _).upd 124 _).upd 125 _).upd 126 _).upd 126 _,
          by simp, by simp, by simp, by simp, by simp⟩
      · omega
      · rintro τ ⟨hcτ, hfτ, h2, h3, h6, h4, h5⟩ hcond
        have : ¬ τ 124 < τ 126 := by simpa [Cond.eval] using hcond
        exact ⟨hcτ, hfτ, h4, h5, h2, h3, by omega⟩
    · rintro τ₀ ⟨hc₀, hf₀, h4₀, h5₀, h2₀, h3₀, hlt₀⟩
      wp_apply WP.loop' (fun τ => Consts τ ∧ Frame 120 σ τ ∧ τ 124 = σ 121 * 2 ^ τ 125 ∧
          τ 122 * τ 124 + τ 123 = σ 120 ∧ τ 123 < τ 124) (fun τ => τ 125) K
      · rintro τ ⟨hcτ, hfτ, h4, hinv, hr⟩ hcond
        have hpos : 0 < τ 125 := by simpa [Cond.eval, hcτ.1] using hcond
        obtain ⟨j, hj⟩ : ∃ j, τ 125 = j + 1 := ⟨τ 125 - 1, by omega⟩
        have hD : τ 124 = 2 * (σ 121 * 2 ^ j) := by rw [h4, hj, pow_succ]; ring
        wp_apply WP.seq (WP.half' 124)
        rintro τ₁ rfl
        wp_apply WP.seq (WP.dbl' 122)
        rintro τ₂ rfl
        wp_apply WP.seq (P := fun τ' => Consts τ' ∧ Frame 120 σ τ' ∧ τ' 125 = j + 1 ∧
          τ' 124 = σ 121 * 2 ^ j ∧ τ' 122 * τ' 124 + τ' 123 = σ 120 ∧ τ' 123 < τ' 124)
        · wp_apply WP.ite
          · intro h
            apply WP.skip
            have h' : τ 123 < σ 121 * 2 ^ j := by simpa [Cond.eval, hD] using h
            refine ⟨(hcτ.upd 124 _).upd 122 _, (hfτ.upd 124 _).upd 122 _, by simp [hj], ?_, ?_,
              ?_⟩
            · simp [hD]
            · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
              rw [hD] at hinv
              rw [hD, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
              linarith
            · simpa [hD] using h'
          · intro h
            have h' : σ 121 * 2 ^ j ≤ τ 123 := by simpa [Cond.eval, hD] using h
            wp_apply WP.seq (WP.sub' 123 123 124)
            rintro τ₃ rfl
            apply WP.inc
            refine ⟨((hcτ.upd 124 _).upd 122 _).upd 123 _ |>.upd 122 _,
              ((hfτ.upd 124 _).upd 122 _).upd 123 _ |>.upd 122 _, by simp [hj], ?_, ?_, ?_⟩
            · simp [hD]
            · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
              rw [hD] at hinv hr
              rw [hD, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
              have : τ 123 - σ 121 * 2 ^ j + σ 121 * 2 ^ j = τ 123 := by omega
              nlinarith
            · simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne]
              rw [hD] at hr
              rw [hD, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
              omega
        · rintro τ₃ ⟨hc₃, hf₃, h5, h4', hinv', hr'⟩
          apply WP.sub
          refine ⟨⟨hc₃.upd 125 _, hf₃.upd 125 _, ?_, by simpa using hinv', by simpa using hr'⟩,
            by simp [hc₃.2, h5, hj]⟩
          simp [h4', h5, hc₃.2]
      · exact ⟨hc₀, hf₀, h4₀, by simp [h2₀, h3₀], by omega⟩
      · exact h5₀
      · rintro σ' ⟨hc', hf, h4, hinv, hr⟩ hcond
        have h0 : σ' 125 = 0 := by simpa [Cond.eval, hc'.1] using hcond
        rw [h0, pow_zero, mul_one] at h4
        rw [h4] at hinv hr
        have := (Nat.div_mod_unique (a := σ 120) (d := σ' 122) (c := σ' 123) hd).mpr
          ⟨by linarith, hr⟩
        exact ⟨this.1.symm, this.2.symm, hf⟩
  · omega

end Cslib.Complexity.BinReg
