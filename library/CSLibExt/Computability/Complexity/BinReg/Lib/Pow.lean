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
# Powers

`pow2Prog` computes powers of two by repeated doubling, and `powProg` computes powers by
repeated multiplication.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **Powers of two.** Register `121` becomes `2` to the power of register `120`, by doubling
register `121` once per unit of register `120`; registers `120` to `127` may be clobbered. -/
def pow2Prog : Stmt 128 :=
  .seq (.zero 121) (.seq (.inc 121) (forLoop 0 1 120 (.dbl 121)))

private theorem iterate_mul_right (x b n : ℕ) : (fun a => a * x)^[n] b = b * x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply', ih, pow_succ, mul_assoc]

/-- **Specification of `pow2Prog`.** With register `120` at most `K`, register `121` ends holding
`2` to the power of register `120` within `4 * K + 8` steps; registers below `120` are
unchanged. -/
theorem pow2_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hk : σ 120 ≤ K) :
    WP pow2Prog σ (4 * K + 8) fun σ' => σ' 121 = 2 ^ σ 120 ∧ Frame 120 σ σ' := by
  wp_apply WP.le
  · wp_apply WP.seq (WP.zero' 121)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.inc' 121)
    rintro σ₂ rfl
    refine (WP.forLoop (k := 120) (by decide) (by decide)
      (fun a τ => Consts τ ∧ Frame 120 σ τ ∧ τ 121 = a) (fun a => a * 2) 1 (σ 120) (a := 1)
      ?_ ?_ ?_ (by simp) (by simp [hc.1]) (by simp [hc.2])).post ?_
    · rintro a τ v ⟨hcτ, hfτ, h⟩
      exact ⟨hcτ.upd 120 _, hfτ.upd 120 _, by simp [h]⟩
    · rintro a τ ⟨hcτ, hfτ, h⟩ hz ho hpos
      apply WP.dbl
      refine ⟨⟨hcτ.upd 121 _, hfτ.upd 121 _, by simp [h, mul_comm]⟩, by simp, by simp [hz],
        by simp [ho]⟩
    · exact ⟨(hc.upd 121 _).upd 121 _, ((Frame.refl _ _).upd 121 _).upd 121 _, by simp⟩
    · rintro σ' ⟨⟨_, hf, h⟩, -⟩
      exact ⟨by simpa [iterate_mul_right] using h, hf⟩
  · nlinarith

/-- **Powers.** Register `114` becomes register `112` to the power of register `113`, by
multiplying register `114` by register `112` once per unit of register `113`; registers `112` to
`127` may be clobbered. -/
def powProg : Stmt 128 :=
  .seq (.zero 114) (.seq (.inc 114) (forLoop 0 1 113
    (.seq (.copy 120 114) (.seq (.copy 121 112) (.seq mulProg (.copy 114 122))))))

/-- **Specification of `powProg`.** With register `112` below `2 ^ K` and register `113` at most
`E`, register `114` ends holding register `112` to the power of register `113` within
`(E + 1) * (6 * K + 16)` steps; registers below `112` are unchanged. -/
theorem pow_spec {K E : ℕ} {σ : Rg} (hc : Consts σ) (hx : σ 112 < 2 ^ K) (he : σ 113 ≤ E) :
    WP powProg σ ((E + 1) * (6 * K + 16)) fun σ' =>
      σ' 114 = σ 112 ^ σ 113 ∧ Frame 112 σ σ' := by
  wp_apply WP.le
  · wp_apply WP.seq (WP.zero' 114)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.inc' 114)
    rintro σ₂ rfl
    refine (WP.forLoop (k := 113) (by decide) (by decide)
      (fun a τ => Consts τ ∧ Frame 112 σ τ ∧ τ 112 = σ 112 ∧ τ 114 = a) (fun a => a * σ 112)
      (1 + (1 + (6 * K + 7 + 1))) (σ 113) (a := 1) ?_ ?_ ?_ (by simp) (by simp [hc.1])
      (by simp [hc.2])).post ?_
    · rintro a τ v ⟨hcτ, hfτ, h2, h4⟩
      exact ⟨hcτ.upd 113 _, hfτ.upd 113 _, by simp [h2], by simp [h4]⟩
    · rintro a τ ⟨hcτ, hfτ, h2, h4⟩ hz ho hpos
      wp_apply WP.seq (WP.copy' 120 114)
      rintro τ₁ rfl
      wp_apply WP.seq (WP.copy' 121 112)
      rintro τ₂ rfl
      wp_apply WP.seq (mul_spec (Bn := K) ((hcτ.upd 120 _).upd 121 _) (by simpa [h2] using hx))
      rintro τ₃ ⟨hm, hf₃⟩
      have hf : Frame 112 σ τ₃ := ((hfτ.upd 120 _).upd 121 _).trans (hf₃.mono (by omega))
      apply WP.copy
      refine ⟨⟨(hf₃.consts (by omega) ((hcτ.upd 120 _).upd 121 _)).upd 114 _, hf.upd 114 _,
        ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp [hf₃ 112 (by decide), h2]
      · simp [hm, h2, h4]
      · simp [hf₃ 113 (by decide)]
      · simp [hf₃ 0 (by decide), hz]
      · simp [hf₃ 1 (by decide), ho]
    · exact ⟨(hc.upd 114 _).upd 114 _, ((Frame.refl _ _).upd 114 _).upd 114 _, by simp, by simp⟩
    · rintro σ' ⟨⟨_, hf, -, h⟩, -⟩
      exact ⟨by simpa [iterate_mul_right] using h, hf⟩
  · nlinarith

end Cslib.Complexity.BinReg
