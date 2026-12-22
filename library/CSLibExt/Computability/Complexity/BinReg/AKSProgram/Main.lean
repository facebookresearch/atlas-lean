/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.Size
public import CSLibExt.Computability.Complexity.BinReg.Lib.Sqrt
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.Root
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.Modulus
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.SmallFactor
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.PolyPow
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.Bounds

/-!
# The AKS program

`aksProg` runs the arithmetic AKS test `aksRef` phase by phase: the bound `n < 2`, the
perfect-power test, the modulus search, the small-factor test, the comparison `n ≤ r` and the
packed congruences. Its specification `aksProg_spec` bounds its number of steps by a polynomial
in `Nat.size n`.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS Cslib.Algorithms.Lean.AKS.Ref
  Cslib.Complexity.BinReg.AKSModel

/- **The congruence phase.** With `n`, `Nat.size n`, `Nat.size n ^ 2` and `r` in registers
`64, 67, 68, 70`, compute the packed width, `2 ^ width n r`, its `r`-th power and
`congBound n r`, run the congruence loop, and set register `65` to `1` if every congruence
holds and to `0` otherwise. -/
def congPart : Stmt 128 :=
  .seq (.copy 120 70) (.seq sizeProg (.seq (.copy 71 121) (.seq (.add 71 71 67)
  (.seq (.add 71 71 67) (.seq (.inc 71)
  (.seq (.copy 120 71) (.seq pow2Prog (.seq (.copy 72 121)
  (.seq (.copy 112 72) (.seq (.copy 113 70) (.seq powProg (.seq (.copy 73 114)
  (.seq (.copy 120 70) (.seq (.copy 121 68) (.seq mulProg (.seq (.copy 112 122)
  (.seq sqrtProg (.seq (.copy 74 113) (.seq (.inc 74)
  (.seq (.copy 80 64) (.seq (.copy 81 70) (.seq (.copy 82 72) (.seq (.copy 83 73)
  (.seq (.copy 84 67) (.seq (.copy 85 74) (.seq congProg (eqT 65 87 0)))))))))))))))))))))))))))

/- **Specification of `congPart`.** -/
theorem congPart_spec {n r : ℕ} {σ : Rg} (hc : Consts σ) (h64 : σ 64 = n)
    (h67 : σ 67 = Nat.size n) (h68 : σ 68 = Nat.size n ^ 2) (h70 : σ 70 = r) (hn : 2 ≤ n)
    (hr : 2 ≤ r) (hr' : r ≤ Nat.size n ^ 5 + 4) :
    WP congPart σ (2100 * (bitBudget n + 1) ^ 4) fun σ' =>
      decide (σ' 65 ≠ 0) = (List.range' 1 (congBound n r)).all (polyCheckRef n r) := by
  set M := bitBudget n with hM
  have hwr := width_mul_le hr'
  have hw : width n r < M := by
    have : width n r ≤ width n r * r := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hrM : r ≤ M := by have := size_le_bitBudget n; omega
  have hSM : Nat.size n ≤ M := size_le_bitBudget' n
  have hvM := sq_bound_le hr'
  wp_apply WP.le
  · wp_apply WP.seq (WP.copy' 120 70)
    rintro σ₁ rfl
    norm_regs
    have hr2 : r < 2 ^ M := lt_two_pow_of_le_bitBudget hrM
    wp_apply WP.seq (size_spec (K := M) (by simpa using hc) (by simpa [h70] using hr2))
    rintro σ₂ ⟨hs2, hf2⟩
    norm_regs at hs2
    have hc2 : Consts σ₂ := hf2.consts (by norm_num) (by simpa using hc)
    unfold Frame at hf2
    wp_apply WP.seq (WP.copy' 71 121)
    rintro σ₃ rfl
    wp_apply WP.seq (WP.add' 71 71 67)
    rintro σ₄ rfl
    wp_apply WP.seq (WP.add' 71 71 67)
    rintro σ₅ rfl
    wp_apply WP.seq (WP.inc' 71)
    rintro σ₆ rfl
    wp_apply WP.seq (WP.copy' 120 71)
    rintro σ₇ rfl
    norm_regs
    have ew : σ₂ 121 + σ₂ 67 + σ₂ 67 + 1 = width n r := by
      rw [hs2, hf2 67 (by simp)]
      simp [h70, h67, width]
      ring
    rw [ew]
    wp_apply WP.seq (pow2_spec (K := M) (by simpa using hc2) (by simpa using hw.le))
    rintro σ₈ ⟨hp8, hf8⟩
    norm_regs at hp8
    have hc8 : Consts σ₈ := hf8.consts (by norm_num) (by simpa using hc2)
    unfold Frame at hf8
    wp_apply WP.seq (WP.copy' 72 121)
    rintro σ₉ rfl
    wp_apply WP.seq (WP.copy' 112 72)
    rintro σ₁₀ rfl
    wp_apply WP.seq (WP.copy' 113 70)
    rintro σ₁₁ rfl
    norm_regs
    have e70 : σ₈ 70 = r := by simp [hf8, hf2, h70]
    have hpwM : 2 ^ width n r < 2 ^ M := Nat.pow_lt_pow_right (by norm_num) hw
    wp_apply WP.seq (pow_spec (K := M) (E := M) (by simpa using hc8) (by simpa [hp8] using hpwM)
      (by simpa [e70] using hrM))
    rintro σ₁₂ ⟨hp12, hf12⟩
    norm_regs at hp12
    have hc12 : Consts σ₁₂ := hf12.consts (by norm_num) (by simpa using hc8)
    unfold Frame at hf12
    wp_apply WP.seq (WP.copy' 73 114)
    rintro σ₁₃ rfl
    wp_apply WP.seq (WP.copy' 120 70)
    rintro σ₁₄ rfl
    wp_apply WP.seq (WP.copy' 121 68)
    rintro σ₁₅ rfl
    norm_regs
    have e68 : σ₁₂ 68 = Nat.size n ^ 2 := by simp [hf12, hf8, hf2, h68]
    have hS2 : Nat.size n ^ 2 < 2 ^ M := lt_two_pow_of_le_bitBudget (sq_size_le_bitBudget n)
    wp_apply WP.seq (mul_spec (Bn := M) (by simpa using hc12) (by simpa [e68] using hS2))
    rintro σ₁₆ ⟨hm16, hf16⟩
    norm_regs at hm16
    have hc16 : Consts σ₁₆ := hf16.consts (by norm_num) (by simpa using hc12)
    unfold Frame at hf16
    wp_apply WP.seq (WP.copy' 112 122)
    rintro σ₁₇ rfl
    have e122 : σ₁₆ 122 = r * Nat.size n ^ 2 := by
      rw [hm16]
      simp [hf12, hf8, hf2, h70, h68]
    wp_apply WP.seq (sqrt_spec (K := M) (by simpa using hc16) (by simpa [e122] using hvM))
    rintro σ₁₈ ⟨hq18, hf18⟩
    norm_regs at hq18
    have hc18 : Consts σ₁₈ := hf18.consts (by norm_num) (by simpa using hc16)
    unfold Frame at hf18
    wp_apply WP.seq (WP.copy' 74 113)
    rintro σ₁₉ rfl
    wp_apply WP.seq (WP.inc' 74)
    rintro σ₂₀ rfl
    wp_apply WP.seq (WP.copy' 80 64)
    rintro σ₂₁ rfl
    wp_apply WP.seq (WP.copy' 81 70)
    rintro σ₂₂ rfl
    wp_apply WP.seq (WP.copy' 82 72)
    rintro σ₂₃ rfl
    wp_apply WP.seq (WP.copy' 83 73)
    rintro σ₂₄ rfl
    wp_apply WP.seq (WP.copy' 84 67)
    rintro σ₂₅ rfl
    wp_apply WP.seq (WP.copy' 85 74)
    rintro σ₂₆ rfl
    norm_regs
    have r64 : σ₁₈ 64 = n := by simp [hf18, hf16, hf12, hf8, hf2, h64]
    have r70 : σ₁₈ 70 = r := by simp [hf18, hf16, hf12, hf8, hf2, h70]
    have r72 : σ₁₈ 72 = 2 ^ width n r := by simp [hf18, hf16, hf12, hp8]
    have r73 : σ₁₈ 73 = (2 ^ width n r) ^ r := by
      simp [hf18, hf16, hp12, hp8, e70]
    have r67 : σ₁₈ 67 = Nat.size n := by simp [hf18, hf16, hf12, hf8, hf2, h67]
    have hcb : σ₁₈ 113 = Nat.sqrt (r * Nat.size n ^ 2) := by rw [hq18, e122]
    rw [r64, r70, r72, r73, r67, hcb]
    wp_apply WP.seq (cong_spec (K := M) (by simpa using hc18) (by simp; omega)
      (by simpa using lt_two_pow_bitBudget n) (by simp; omega) (by simpa using hrM) (by simp)
      (by simp) (by simpa using pr_sq_add_lt hr') (by simp) (by simpa using hSM) ?_)
    · rintro σ₂₇ ⟨hcg, hf27⟩
      wp_apply WP.le (eqT_spec 65 87 0 _) le_rfl |>.post
      rintro σ' rfl
      have hc27 : Consts σ₂₇ := hf27.consts (by norm_num) (by simpa using hc18)
      norm_regs
      norm_regs at hcg
      rw [hc27.1, congBound, ← hcg]
      by_cases h : σ₂₇ 87 = 0 <;> simp [h]
    · have : Nat.sqrt (r * Nat.size n ^ 2) ≤ r * Nat.size n ^ 2 := Nat.sqrt_le_self _
      simp only [update_self]
      omega
  · ring_nf
    omega

/- **The modulus phase.** With `n` and `Nat.size n` in registers `64` and `67`, compute the AKS
modulus `r = aksRRef n`, run the small-factor test, and set register `65` as `aksRef` decides
from there on. -/
def modulusPart : Stmt 128 :=
  .seq (.copy 120 67) (.seq (.copy 121 67) (.seq mulProg (.seq (.copy 68 122)
  (.seq (.copy 112 67) (.seq (.zero 113) (.seq (.inc 113) (.seq (.inc 113) (.seq (.inc 113)
  (.seq (.inc 113) (.seq (.inc 113) (.seq powProg (.seq (.copy 69 114) (.seq (.inc 69)
  (.seq (.inc 69)
  (.seq (.copy 96 64) (.seq (.copy 97 68) (.seq (.copy 98 69) (.seq findRProg
  (.seq (.copy 70 99)
  (.seq (.copy 96 64) (.seq (.copy 97 70) (.seq sfProg
  (.ite (.lt 0 101) (.zero 65)
    (.ite (.lt 70 64) congPart (.seq (.zero 65) (.inc 65))))))))))))))))))))))))))

/- **Specification of `modulusPart`.** -/
theorem modulusPart_spec {n : ℕ} {σ : Rg} (hc : Consts σ) (h64 : σ 64 = n)
    (h67 : σ 67 = Nat.size n) (hn : 2 ≤ n) :
    WP modulusPart σ (2500 * (bitBudget n + 1) ^ 4) fun σ' =>
      decide (σ' 65 ≠ 0) = (if smallFactorRef n (aksRRef n) then false
        else if n ≤ aksRRef n then true
        else (List.range' 1 (congBound n (aksRRef n))).all fun a =>
          polyCheckRef n (aksRRef n) a) := by
  set M := bitBudget n with hM
  have hSM : Nat.size n ≤ M := size_le_bitBudget' n
  have hS5 := size_le_bitBudget n
  have hS2 := sq_size_le_bitBudget n
  have hr2 : 2 ≤ aksRRef n := (findR_bounds n _ 2).1
  have hr5 := aksRRef_le n
  have hM64 : 64 ≤ M := by
    have := Nat.one_le_pow 10 (Nat.size n + 1) (by omega)
    simp only [hM, bitBudget]
    omega
  wp_apply WP.le
  · wp_apply WP.seq (WP.copy' 120 67)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.copy' 121 67)
    rintro σ₂ rfl
    norm_regs
    wp_apply WP.seq (mul_spec (Bn := M) (by simpa using hc)
      (by simpa [h67] using lt_two_pow_of_le_bitBudget hSM))
    rintro σ₃ ⟨hm3, hf3⟩
    norm_regs at hm3
    have hc3 : Consts σ₃ := hf3.consts (by norm_num) (by simpa using hc)
    unfold Frame at hf3
    wp_apply WP.seq (WP.copy' 68 122)
    rintro σ₄ rfl
    wp_apply WP.seq (WP.copy' 112 67)
    rintro σ₅ rfl
    wp_apply WP.seq (WP.zero' 113)
    rintro σ₆ rfl
    wp_apply WP.seq (WP.inc' 113)
    rintro σ₇ rfl
    wp_apply WP.seq (WP.inc' 113)
    rintro σ₈ rfl
    wp_apply WP.seq (WP.inc' 113)
    rintro σ₉ rfl
    wp_apply WP.seq (WP.inc' 113)
    rintro σ₁₀ rfl
    wp_apply WP.seq (WP.inc' 113)
    rintro σ₁₁ rfl
    norm_regs
    have e67 : σ₃ 67 = Nat.size n := by simp [hf3, h67]
    wp_apply WP.seq (pow_spec (K := M) (E := M) (by simpa using hc3)
      (by simpa [e67] using lt_two_pow_of_le_bitBudget hSM) (by simp; omega))
    rintro σ₁₂ ⟨hp12, hf12⟩
    norm_regs at hp12
    have hc12 : Consts σ₁₂ := hf12.consts (by norm_num) (by simpa using hc3)
    unfold Frame at hf12
    wp_apply WP.seq (WP.copy' 69 114)
    rintro σ₁₃ rfl
    wp_apply WP.seq (WP.inc' 69)
    rintro σ₁₄ rfl
    wp_apply WP.seq (WP.inc' 69)
    rintro σ₁₅ rfl
    wp_apply WP.seq (WP.copy' 96 64)
    rintro σ₁₆ rfl
    wp_apply WP.seq (WP.copy' 97 68)
    rintro σ₁₇ rfl
    wp_apply WP.seq (WP.copy' 98 69)
    rintro σ₁₈ rfl
    norm_regs
    have e68 : σ₁₂ 68 = Nat.size n ^ 2 := by
      simp [hf12, hm3, hf3, h67]
      ring
    have e64 : σ₁₂ 64 = n := by simp [hf12, hf3, h64]
    have e114 : σ₁₂ 114 = Nat.size n ^ 5 := by rw [hp12, e67]
    rw [e68, e64, e114]
    wp_apply WP.seq (findR_spec (K := M) (by simpa using hc12) (by simp) (by simpa using hS2)
      (by simp; omega) (by simpa using fuel_mul_lt n))
    rintro σ₁₉ ⟨hr19, hf19⟩
    norm_regs at hr19
    have hc19 : Consts σ₁₉ := hf19.consts (by norm_num) (by simpa using hc12)
    unfold Frame at hf19
    have hr : σ₁₉ 99 = aksRRef n := hr19
    wp_apply WP.seq (WP.copy' 70 99)
    rintro σ₂₀ rfl
    wp_apply WP.seq (WP.copy' 96 64)
    rintro σ₂₁ rfl
    wp_apply WP.seq (WP.copy' 97 70)
    rintro σ₂₂ rfl
    norm_regs
    have f64 : σ₁₉ 64 = n := by simp [hf19, e64]
    rw [f64, hr]
    wp_apply WP.seq (sf_spec (K := M) (by simpa using hc19)
      (by simpa using lt_two_pow_bitBudget n) (by simp; omega))
    rintro σ₂₃ ⟨hs23, hf23⟩
    norm_regs at hs23
    have hc23 : Consts σ₂₃ := hf23.consts (by norm_num) (by simpa using hc19)
    unfold Frame at hf23
    wp_apply WP.ite
    · intro hq
      apply WP.zero
      have : smallFactorRef n (aksRRef n) = true := by
        rw [← hs23]
        simpa [Cond.eval, hc23.1, Nat.pos_iff_ne_zero] using hq
      simp [this]
    · intro hq
      have hsf : smallFactorRef n (aksRRef n) = false := by
        rw [← hs23]
        simpa [Cond.eval, hc23.1] using hq
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      have g64 : σ₂₃ 64 = n := by simp [hf23, f64]
      have g70 : σ₂₃ 70 = aksRRef n := by simp [hf23]
      wp_apply WP.ite
      · intro hlt
        have : aksRRef n < n := by simpa [Cond.eval, g64, g70] using hlt
        simp only [not_le.mpr this, ↓reduceIte]
        exact congPart_spec hc23 g64 (by simp [hf23, hf19, hf12, hf3, h67])
          (by simp [hf23, hf19, e68]) g70 hn hr2 hr5
      · intro hlt
        have : n ≤ aksRRef n := by simpa [Cond.eval, g64, g70] using hlt
        simp only [this, ↓reduceIte]
        wp_apply WP.seq (WP.zero' 65)
        rintro σ' rfl
        apply WP.inc
        simp
  · simp only [← hM]
    ring_nf
    omega

/- **The AKS program.** Started with `n` in register `64` and `0` everywhere else, it sets
register `65` to a nonzero value exactly when `aksRef n` holds. -/
def aksProg : Stmt 128 :=
  .seq (.inc 1) (.seq (.copy 66 1) (.seq (.inc 66) (.ite (.lt 64 66) (.zero 65)
    (.seq (.copy 120 64) (.seq sizeProg (.seq (.copy 67 121) (.seq (.copy 96 64)
    (.seq (.copy 97 67) (.seq ppProg (.ite (.lt 0 100) (.zero 65) modulusPart))))))))))

/- **Specification of `aksProg`.** The AKS program computes `aksRef` within
`3000 * (bitBudget n + 1) ^ 4` steps. -/
theorem aksProg_spec (n : ℕ) :
    WP aksProg (initRegs 64 n) (3000 * (bitBudget n + 1) ^ 4) fun σ' =>
      decide (σ' 65 ≠ 0) = aksRef n := by
  have hSM : Nat.size n ≤ bitBudget n := size_le_bitBudget' n
  wp_apply WP.le
  · unfold initRegs
    wp_apply WP.seq (WP.inc' 1)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.copy' 66 1)
    rintro σ₂ rfl
    wp_apply WP.seq (WP.inc' 66)
    rintro σ₃ rfl
    norm_regs
    have hc : Consts (update (update (update (fun _ => 0) 64 n) 1 1) 66 2) := by
      simp [Consts]
    wp_apply WP.ite
    · intro h
      apply WP.zero
      have : n < 2 := by simpa [Cond.eval] using h
      simp [aksRef, this]
    · intro h
      have hn : 2 ≤ n := by
        have : 1 < n := by simpa [Cond.eval] using h
        omega
      wp_apply WP.seq (WP.copy' 120 64)
      rintro σ₄ rfl
      norm_regs
      wp_apply WP.seq (size_spec (K := bitBudget n) (by simpa using hc)
        (by simpa using lt_two_pow_bitBudget n))
      rintro σ₅ ⟨hs5, hf5⟩
      norm_regs at hs5
      have hc5 : Consts σ₅ := hf5.consts (by norm_num) (by simpa using hc)
      unfold Frame at hf5
      wp_apply WP.seq (WP.copy' 67 121)
      rintro σ₆ rfl
      wp_apply WP.seq (WP.copy' 96 64)
      rintro σ₇ rfl
      wp_apply WP.seq (WP.copy' 97 67)
      rintro σ₈ rfl
      norm_regs
      have e64 : σ₅ 64 = n := by simp [hf5]
      rw [e64, hs5]
      wp_apply WP.seq (pp_spec (K := bitBudget n) (by simpa using hc5)
        (by simpa using lt_two_pow_bitBudget n) (by simp))
      rintro σ₉ ⟨hp9, hf9⟩
      norm_regs at hp9
      have hc9 : Consts σ₉ := hf9.consts (by norm_num) (by simpa using hc5)
      unfold Frame at hf9
      wp_apply WP.ite
      · intro hq
        apply WP.zero
        have hpp : perfectPowerRef n = true := by
          rw [← hp9]
          simpa [Cond.eval, hc9.1, Nat.pos_iff_ne_zero] using hq
        simp [aksRef, hpp, not_lt.mpr hn]
      · intro hq
        have hpp : perfectPowerRef n = false := by
          rw [← hp9]
          simpa [Cond.eval, hc9.1] using hq
        refine (modulusPart_spec hc9 (by simp [hf9, e64]) (by simp [hf9]) hn).post ?_
        intro σ' h
        rw [h]
        simp only [aksRef, not_lt.mpr hn, hpp, Bool.false_eq_true, ↓reduceIte]
  · ring_nf
    omega
end Cslib.Complexity.BinReg
