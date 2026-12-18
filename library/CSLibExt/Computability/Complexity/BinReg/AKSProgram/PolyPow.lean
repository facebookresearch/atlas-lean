/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.Normalize
public import CSLibExt.Computability.Complexity.BinReg.Lib.Pow
public import CSLibExt.Computability.Complexity.BinReg.Lib.Test
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.Model

/-!
# The packed AKS congruences

`ppowProg` raises a packed polynomial to a power by repeated squaring (`polyPowLoop`),
`pcProg` runs the packed congruence test `polyCheckRef`, and `congProg` runs it for every `a`
in a range.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/-- **Products of packed polynomials on staged arguments.** Copy registers `96` to `99` (`n`,
`r`, `pw` and `pw ^ r`) and registers `a` and `b` to registers `104` to `109` and run
`pmmProg`. -/
def pmmCall (a b : Fin 128) : Stmt 128 :=
  .seq (.copy 104 96) (.seq (.copy 105 97) (.seq (.copy 106 98) (.seq (.copy 107 99)
    (.seq (.copy 108 a) (.seq (.copy 109 b) pmmProg)))))

/-- **Specification of `pmmCall`.** Register `110` ends holding
`polyMulMod n r pw x y` for `n, r, pw` in registers `96, 97, 98` and `x, y` in registers `a, b`,
within `200 * (K + 1) ^ 2 + 6` steps; registers below `104` are unchanged. -/
theorem pmmCall_spec {K : ℕ} {τ : Rg} {a b : Fin 128} (ha : a.val < 104) (hb : b.val < 104)
    (hc : Consts τ) (hn : 0 < τ 96) (hn' : τ 96 < 2 ^ K) (hr : τ 97 ≤ K) (hpw : 0 < τ 98)
    (hpw' : τ 98 < 2 ^ K) (hPR : τ 99 = τ 98 ^ τ 97) (hK : τ 99 * τ 99 < 2 ^ K)
    (hx : τ a < τ 99) (hy : τ b < τ 99) :
    WP (pmmCall a b) τ (200 * (K + 1) ^ 2 + 6) fun τ' =>
      τ' 110 = polyMulMod (τ 96) (τ 97) (τ 98) (τ a) (τ b) ∧ Frame 104 τ τ' := by
  have na : ∀ j : Fin 128, 104 ≤ j.val → a ≠ j := fun j hj h => by subst h; omega
  have nb : ∀ j : Fin 128, 104 ≤ j.val → b ≠ j := fun j hj h => by subst h; omega
  have a4 := na 104 (by decide)
  have a5 := na 105 (by decide)
  have a6 := na 106 (by decide)
  have a7 := na 107 (by decide)
  have b4 := nb 104 (by decide)
  have b5 := nb 105 (by decide)
  have b6 := nb 106 (by decide)
  have b7 := nb 107 (by decide)
  have b8 := nb 108 (by decide)
  unfold pmmCall
  wp_apply WP.le
  · wp_apply WP.seq (WP.copy' 104 96)
    rintro τ₁ rfl
    wp_apply WP.seq (WP.copy' 105 97)
    rintro τ₂ rfl
    wp_apply WP.seq (WP.copy' 106 98)
    rintro τ₃ rfl
    wp_apply WP.seq (WP.copy' 107 99)
    rintro τ₄ rfl
    wp_apply WP.seq (WP.copy' 108 a)
    rintro τ₅ rfl
    wp_apply WP.seq (WP.copy' 109 b)
    rintro τ₆ rfl
    norm_regs
    refine (pmm_spec (K := K) (by simpa using hc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).post ?_ <;>
      simp only [update_self, ne_eq, Fin.reduceEq, not_false_eq_true, update_of_ne, a4, a5, a6,
        a7, b4, b5, b6, b7, b8]
    all_goals try assumption
    · rintro τ' ⟨h, hf⟩
      exact ⟨h, Frame.trans_mono (L := 104) (by simp) hf le_rfl⟩
  · omega

/-- **Repeated squaring of packed polynomials.** Register `103` becomes
`polyPowLoop n r pw fuel e base acc` for `n, r, pw, fuel, e, base, acc` in registers
`96, 97, 98, 100, 101, 102, 103`, where register `99` holds `pw ^ r`; registers `96` to `127`
may be clobbered. -/
def ppowProg : Stmt 128 :=
  forLoop 0 1 100 (.seq (.ite (.odd 101) (.seq (pmmCall 103 102) (.copy 103 110)) skip)
    (.seq (pmmCall 102 102) (.seq (.copy 102 110) (.half 101))))

/-- **Specification of `ppowProg`.** -/
theorem ppow_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 96) (hn' : σ 96 < 2 ^ K)
    (hr : σ 97 ≤ K) (hpw : 0 < σ 98) (hpw' : σ 98 < 2 ^ K) (hPR : σ 99 = σ 98 ^ σ 97)
    (hK : σ 99 * σ 99 < 2 ^ K) (hf : σ 100 ≤ K) (hb : σ 102 < σ 99) (ha : σ 103 < σ 99) :
    WP ppowProg σ (500 * (K + 1) ^ 3) fun σ' =>
      σ' 103 = polyPowLoop (σ 96) (σ 97) (σ 98) (σ 100) (σ 101) (σ 102) (σ 103) ∧
        Frame 96 σ σ' := by
  have hlt : ∀ x y, polyMulMod (σ 96) (σ 97) (σ 98) x y < σ 99 := fun x y =>
    hPR ▸ polyMulMod_lt hpw x y
  wp_apply WP.le
  · wp_apply WP.forLoop' (by decide) (by decide)
      (fun (p : ℕ × ℕ × ℕ) τ => Consts τ ∧ Frame 96 σ τ ∧ τ 96 = σ 96 ∧ τ 97 = σ 97 ∧
        τ 98 = σ 98 ∧ τ 99 = σ 99 ∧ τ 101 = p.1 ∧ τ 102 = p.2.1 ∧ τ 103 = p.2.2 ∧
        p.2.1 < σ 99 ∧ p.2.2 < σ 99)
      (powStep (σ 96) (σ 97) (σ 98)) _ K (a := (σ 101, σ 102, σ 103))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      simp_all
    · intro i _ τ
      generalize (powStep (σ 96) (σ 97) (σ 98))^[i] (σ 101, σ 102, σ 103) = p
      obtain ⟨e, base, acc⟩ := p
      rintro ⟨h1, h2, h96, h97, h98, h99, he, hbs, hac, hbl, hal⟩ hz ho hpos
      dsimp only at he hbs hac hbl hal
      wp_apply WP.seq (P := fun τ' => Consts τ' ∧ Frame 96 σ τ' ∧ τ' 96 = σ 96 ∧ τ' 97 = σ 97 ∧
        τ' 98 = σ 98 ∧ τ' 99 = σ 99 ∧ τ' 100 = τ 100 ∧ τ' 101 = e ∧ τ' 102 = base ∧
        τ' 103 = (if e % 2 = 1 then polyMulMod (σ 96) (σ 97) (σ 98) acc base else acc) ∧
        τ' 0 = 0 ∧ τ' 1 = 1)
      · wp_apply WP.ite
        · intro hodd
          have hodd' : e % 2 = 1 := by simpa [Cond.eval, he] using hodd
          wp_apply WP.seq (pmmCall_spec (K := K) (by decide) (by decide) h1 (by rwa [h96])
            (by rwa [h96]) (by rwa [h97]) (by rwa [h98]) (by rwa [h98]) (by rw [h99, h98, h97, hPR])
            (by rwa [h99]) (by rw [hac, h99]; exact hal) (by rw [hbs, h99]; exact hbl))
          rintro τ₁ ⟨hm, hf1⟩
          have hc1 := hf1.consts (by norm_num) h1
          have hF1 := Frame.trans_mono h2 hf1 (by norm_num)
          unfold Frame at hf1
          apply WP.copy
          refine ⟨by simpa using hc1, by simpa using hF1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
            ?_⟩ <;>
            simp [hf1, h96, h97, h98, h99, he, hbs, hac, hm, hodd', hz, ho]
        · intro hev
          have hev' : ¬ e % 2 = 1 := by simpa [Cond.eval, he] using hev
          apply WP.skip
          exact ⟨h1, h2, h96, h97, h98, h99, rfl, he, hbs, by simp [hev', hac], hz, ho⟩
      · rintro τ₁ ⟨h1', h2', h96', h97', h98', h99', h100', he', hbs', hac', hz', ho'⟩
        wp_apply WP.seq (pmmCall_spec (K := K) (by decide) (by decide) h1' (by rwa [h96'])
          (by rwa [h96']) (by rwa [h97']) (by rwa [h98']) (by rwa [h98'])
          (by rw [h99', h98', h97', hPR]) (by rwa [h99']) (by rw [hbs', h99']; exact hbl)
          (by rw [hbs', h99']; exact hbl))
        rintro τ₂ ⟨hm, hf2⟩
        have hc2 := hf2.consts (by norm_num) h1'
        have hF2 := Frame.trans_mono h2' hf2 (by norm_num)
        unfold Frame at hf2
        wp_apply WP.seq (WP.copy' 102 110)
        rintro τ₃ rfl
        apply WP.half
        have hacc : (if e % 2 = 1 then polyMulMod (σ 96) (σ 97) (σ 98) acc base else acc) <
            σ 99 := by
          split_ifs
          · exact hlt _ _
          · exact hal
        refine ⟨⟨by simpa using hc2, by simpa using hF2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          ?_, ?_, ?_⟩ <;>
          simp [hf2, h96', h97', h98', h99', h100', he', hbs', hac', hm, hz', ho', powStep, hlt,
            hacc]
    · simpa using ⟨hc, hb, ha⟩
    · simp [hc.1]
    · simp [hc.2]
    · exact hf
    · rintro σ' ⟨_, hF, -, -, -, -, -, -, h, -⟩ - -
      exact ⟨by rw [h, polyPowLoop_eq_iterate], hF⟩
  · nlinarith

/-- **One side of the packed congruence.** Compute `x % r` for `r` in register `89`, raise
`pw` in register `90` to that power, add register `93` and take the normal form for `n, r, pw`
in registers `88, 89, 90`. -/
def pcTerm (x : Fin 128) : Stmt 128 :=
  .seq (divModCall x 89) (.seq (.copy 112 90) (.seq (.copy 113 123) (.seq powProg
    (.seq (.add 115 114 93) (.seq (.copy 112 88) (.seq (.copy 113 90) (.seq (.copy 114 89)
      normProg)))))))

/-- **Specification of `pcTerm`.** Register `116` ends holding
`normalize n r pw (pw ^ (y % r) + a)` for `n, r, pw, a` in registers `88, 89, 90, 93` and `y` in
register `x`; registers below `112` are unchanged. -/
theorem pcTerm_spec {K : ℕ} {τ : Rg} {x : Fin 128} (hc : Consts τ)
    (hn : 0 < τ 88) (hn' : τ 88 < 2 ^ K) (hr : 0 < τ 89) (hr' : τ 89 ≤ K) (hpw : 0 < τ 90)
    (hpw' : τ 90 < 2 ^ K) (hy : τ x < 2 ^ K) (hs : τ 90 ^ (τ x % τ 89) + τ 93 < 2 ^ K) :
    WP (pcTerm x) τ (20 * K + 28 + (K + 1) * (6 * K + 16) + 100 * (K + 1) ^ 2) fun τ' =>
      τ' 116 = normalize (τ 88) (τ 89) (τ 90) (τ 90 ^ (τ x % τ 89) + τ 93) ∧
        Frame 112 τ τ' := by
  unfold pcTerm
  wp_apply WP.le
  · wp_apply WP.seq (divModCall_spec (K := K) (by decide) hc hr hy)
    rintro τ₁ ⟨-, hr1, hf1⟩
    have hc1 := hf1.consts (by norm_num) hc
    have hF1 : Frame 112 τ τ₁ := hf1.mono (by norm_num)
    unfold Frame at hf1
    wp_apply WP.seq (WP.copy' 112 90)
    rintro τ₂ rfl
    wp_apply WP.seq (WP.copy' 113 123)
    rintro τ₃ rfl
    norm_regs
    wp_apply WP.seq (pow_spec (K := K) (E := K) (by simpa using hc1) (by simpa [hf1] using hpw')
      (by simpa [hr1] using (Nat.mod_lt _ hr).le.trans hr'))
    rintro τ₄ ⟨hp4, hf4⟩
    have hc4 := hf4.consts (by norm_num) (by simpa using hc1)
    have hF4 := Frame.trans_mono (L := 112) (by simpa using hF1) hf4 (by norm_num)
    norm_regs at hp4
    unfold Frame at hf4
    have e88 : τ₄ 88 = τ 88 := by simp [hf4, hf1]
    have e89 : τ₄ 89 = τ 89 := by simp [hf4, hf1]
    have e90 : τ₄ 90 = τ 90 := by simp [hf4, hf1]
    have e93 : τ₄ 93 = τ 93 := by simp [hf4, hf1]
    have e114 : τ₄ 114 = τ 90 ^ (τ x % τ 89) := by rw [hp4, hr1, hf1 90 (by decide)]
    wp_apply WP.seq (WP.add' 115 114 93)
    rintro τ₅ rfl
    wp_apply WP.seq (WP.copy' 112 88)
    rintro τ₆ rfl
    wp_apply WP.seq (WP.copy' 113 90)
    rintro τ₇ rfl
    wp_apply WP.seq (WP.copy' 114 89)
    rintro τ₈ rfl
    refine (norm_spec (K := K) (by simpa using hc4) ?_ ?_ ?_ ?_ ?_ ?_).post ?_ <;> norm_regs
    · rwa [e88]
    · rwa [e88]
    · rwa [e90]
    · rwa [e90]
    · rwa [e89]
    · rwa [e114, e93]
    · rintro τ' ⟨h, hf⟩
      refine ⟨by rw [h, e88, e89, e90, e93, e114], ?_⟩
      exact Frame.trans_mono (L := 112) (by simpa using hF4) hf le_rfl
  · omega

/-- **The packed congruence test.** Register `94` becomes `1` if `polyCheckRef n r a` holds and
`0` otherwise, for `n, r, a` in registers `88, 89, 93`, where registers `90, 91, 92` hold
`2 ^ width n r`, its `r`-th power and `Nat.size n`; registers `88` to `127` may be
clobbered. -/
def pcProg : Stmt 128 :=
  .seq (pcTerm 88) (.seq (.copy 95 116) (.seq (pcTerm 1) (.seq (.copy 102 116)
    (.seq (.copy 112 88) (.seq (.copy 113 90) (.seq (.copy 114 89) (.seq (.copy 115 1)
      (.seq normProg (.seq (.copy 103 116) (.seq (.copy 96 88) (.seq (.copy 97 89)
        (.seq (.copy 98 90) (.seq (.copy 99 91) (.seq (.copy 100 92) (.seq (.copy 101 88)
          (.seq ppowProg (eqT 94 103 95)))))))))))))))))

private theorem toNat_beq (x y : ℕ) : (x == y).toNat = if x = y then 1 else 0 := by
  by_cases h : x = y <;> simp [h]

/-- **Specification of `pcProg`.** -/
theorem pc_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 88) (hn' : σ 88 < 2 ^ K)
    (hr : 0 < σ 89) (hr' : σ 89 ≤ K) (hpw : σ 90 = 2 ^ width (σ 88) (σ 89))
    (hPR : σ 91 = σ 90 ^ σ 89) (hK : σ 91 * σ 91 + K < 2 ^ K) (hS : σ 92 = Nat.size (σ 88))
    (hSK : σ 92 ≤ K) (ha : σ 93 ≤ K) :
    WP pcProg σ (1000 * (K + 1) ^ 3) fun σ' =>
      σ' 94 = (polyCheckRef (σ 88) (σ 89) (σ 93)).toNat ∧ Frame 88 σ σ' := by
  have hpw0 : 0 < σ 90 := hpw ▸ Nat.two_pow_pos _
  have hP0 : 0 < σ 91 := hPR ▸ pow_pos hpw0 _
  have hPP : σ 91 ≤ σ 91 * σ 91 := Nat.le_mul_of_pos_left _ hP0
  have hpowle : ∀ y, y ≤ σ 89 → σ 90 ^ y ≤ σ 91 := fun y hy =>
    hPR ▸ Nat.pow_le_pow_right hpw0 hy
  have hpwK : σ 90 < 2 ^ K := by
    have := hpowle 1 hr
    rw [pow_one] at this
    omega
  have hK1 : 1 < 2 ^ K := Nat.one_lt_two_pow (by omega)
  wp_apply WP.le
  · wp_apply WP.seq (pcTerm_spec (K := K) hc hn hn' hr hr' hpw0 hpwK hn' (by
      have := hpowle _ (Nat.mod_lt (σ 88) hr).le
      omega))
    rintro τ₁ ⟨h1, hf1⟩
    have hc1 := hf1.consts (by norm_num) hc
    have hF1 : Frame 88 σ τ₁ := hf1.mono (by norm_num)
    unfold Frame at hf1
    wp_apply WP.seq (WP.copy' 95 116)
    rintro τ₂ rfl
    have hc2 : Consts (update τ₁ 95 (τ₁ 116)) := by simpa using hc1
    wp_apply WP.seq (pcTerm_spec (K := K) hc2 (by simpa [hf1] using hn) (by simpa [hf1] using hn')
      (by simpa [hf1] using hr) (by simpa [hf1] using hr') (by simpa [hf1] using hpw0)
      (by simpa [hf1] using hpwK) (by rw [hc2.2]; exact hK1) (by
        have := hpowle _ (Nat.mod_lt 1 hr).le
        simp [hf1, hc.2]
        omega))
    rintro τ₃ ⟨h3, hf3⟩
    have hc3 := hf3.consts (by norm_num) hc2
    have hF3 := Frame.trans_mono (L := 88) (by simpa using hF1) hf3 (by norm_num)
    unfold Frame at hf3
    norm_regs at h3
    rw [hf1 88 (by decide), hf1 89 (by decide), hf1 90 (by decide), hf1 93 (by decide), hc1.2]
      at h3
    have e : ∀ j : Fin 128, j.val < 112 → j ≠ 95 → τ₃ j = σ j := fun j hj hj' => by
      rw [hf3 j hj, update_of_ne hj']
      exact hf1 j hj
    wp_apply WP.seq (WP.copy' 102 116)
    rintro τ₄ rfl
    wp_apply WP.seq (WP.copy' 112 88)
    rintro τ₅ rfl
    wp_apply WP.seq (WP.copy' 113 90)
    rintro τ₆ rfl
    wp_apply WP.seq (WP.copy' 114 89)
    rintro τ₇ rfl
    wp_apply WP.seq (WP.copy' 115 1)
    rintro τ₈ rfl
    norm_regs
    have e88 := e 88 (by decide) (by decide)
    have e89 := e 89 (by decide) (by decide)
    have e90 := e 90 (by decide) (by decide)
    have e91 := e 91 (by decide) (by decide)
    have e92 := e 92 (by decide) (by decide)
    have e93 := e 93 (by decide) (by decide)
    have e95 : τ₃ 95 = τ₁ 116 := by simp [hf3]
    wp_apply WP.seq (norm_spec (K := K) (by simpa using hc3) (by rwa [e88]) (by rwa [e88])
      (by rwa [e90]) (by rwa [e90]) (by rwa [e89]) (by rw [hc3.2]; exact hK1))
    rintro τ₉ ⟨h9, hf9⟩
    have hc9 := hf9.consts (by norm_num) (by simpa using hc3)
    have hF9 := Frame.trans_mono (L := 88) (by simpa using hF3) hf9 (by norm_num)
    norm_regs at h9
    unfold Frame at hf9
    wp_apply WP.seq (WP.copy' 103 116)
    rintro τ₁₀ rfl
    wp_apply WP.seq (WP.copy' 96 88)
    rintro τ₁₁ rfl
    wp_apply WP.seq (WP.copy' 97 89)
    rintro τ₁₂ rfl
    wp_apply WP.seq (WP.copy' 98 90)
    rintro τ₁₃ rfl
    wp_apply WP.seq (WP.copy' 99 91)
    rintro τ₁₄ rfl
    wp_apply WP.seq (WP.copy' 100 92)
    rintro τ₁₅ rfl
    wp_apply WP.seq (WP.copy' 101 88)
    rintro τ₁₆ rfl
    norm_regs
    have f88 : τ₉ 88 = σ 88 := by simp [hf9, e88]
    have f89 : τ₉ 89 = σ 89 := by simp [hf9, e89]
    have f90 : τ₉ 90 = σ 90 := by simp [hf9, e90]
    have f91 : τ₉ 91 = σ 91 := by simp [hf9, e91]
    have f92 : τ₉ 92 = σ 92 := by simp [hf9, e92]
    have f93 : τ₉ 93 = σ 93 := by simp [hf9, e93]
    have f95 : τ₉ 95 = τ₁ 116 := by simp [hf9, e95]
    have f102 : τ₉ 102 = τ₃ 116 := by simp [hf9]
    wp_apply WP.seq (ppow_spec (K := K) (by simpa using hc9) (by norm_regs; rwa [f88])
      (by norm_regs; rwa [f88]) (by norm_regs; rwa [f89]) (by norm_regs; rwa [f90])
      (by norm_regs; rwa [f90]) (by norm_regs; rw [f91, f90, f89, hPR])
      (by norm_regs; rw [f91]; omega) (by norm_regs; rwa [f92])
      (by norm_regs; rw [f102, f91, h3, hPR]; exact normalize_lt hpw0 _)
      (by norm_regs; rw [h9, f91, e88, e89, e90, hPR]; exact normalize_lt hpw0 _))
    rintro τ₁₇ ⟨h17, hf17⟩
    have hF17 := Frame.trans_mono (L := 88) (by simpa using hF9) hf17 (by norm_num)
    unfold Frame at hf17
    norm_regs at h17
    refine (eqT_spec 94 103 95 _).post ?_
    rintro σ' rfl
    refine ⟨?_, by simpa using hF17⟩
    simp only [update_self]
    rw [h17, hf17 95 (by decide)]
    norm_regs
    rw [f95, f88, f89, f90, f92, f102, h3, h9, e88, e89, e90, hc3.2, h1, polyCheckRef, toNat_beq,
      ← hpw, ← hS]
  · nlinarith

/-- **The congruence loop.** Register `87` becomes `0` exactly when `polyCheckRef n r a` holds
for every `a` in `List.range' 1 cb`, for `n, r, cb` in registers `80, 81, 85`, where registers
`82, 83, 84` hold `2 ^ width n r`, its `r`-th power and `Nat.size n`; registers `80` to `127`
may be clobbered. -/
def congProg : Stmt 128 :=
  .seq (.zero 87) (.seq (.zero 86) (.seq (.inc 86) (forLoop 0 1 85
    (.seq (.copy 88 80) (.seq (.copy 89 81) (.seq (.copy 90 82) (.seq (.copy 91 83)
      (.seq (.copy 92 84) (.seq (.copy 93 86) (.seq pcProg (.seq (.sub 94 1 94)
        (.seq (.add 87 87 94) (.inc 86)))))))))))))

/-- **Specification of `congProg`.** -/
theorem cong_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 80) (hn' : σ 80 < 2 ^ K)
    (hr : 0 < σ 81) (hr' : σ 81 ≤ K) (hpw : σ 82 = 2 ^ width (σ 80) (σ 81))
    (hPR : σ 83 = σ 82 ^ σ 81) (hK : σ 83 * σ 83 + K < 2 ^ K) (hS : σ 84 = Nat.size (σ 80))
    (hSK : σ 84 ≤ K) (hcb : σ 85 ≤ K) :
    WP congProg σ (2000 * (K + 1) ^ 4) fun σ' =>
      decide (σ' 87 = 0) = (List.range' 1 (σ 85)).all (polyCheckRef (σ 80) (σ 81)) ∧
        Frame 80 σ σ' := by
  wp_apply WP.le
  · wp_apply WP.seq (WP.zero' 87)
    rintro σ₁ rfl
    wp_apply WP.seq (WP.zero' 86)
    rintro σ₂ rfl
    wp_apply WP.seq (WP.inc' 86)
    rintro σ₃ rfl
    norm_regs
    wp_apply WP.forLoop' (by decide) (by decide)
      (fun (p : ℕ × Bool) τ => Consts τ ∧ Frame 80 σ τ ∧ τ 80 = σ 80 ∧ τ 81 = σ 81 ∧
        τ 82 = σ 82 ∧ τ 83 = σ 83 ∧ τ 84 = σ 84 ∧ τ 86 = p.1 ∧ decide (τ 87 = 0) = p.2)
      (allStep (polyCheckRef (σ 80) (σ 81))) _ K (a := (1, true))
    · rintro p τ v ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      simp_all
    · intro i hi τ
      norm_regs at hi
      rw [allStep_iterate]
      rintro ⟨h1, h2, h80, h81, h82, h83, h84, h86, h87⟩ hz ho hpos
      dsimp only at h86 h87
      wp_apply WP.seq (WP.copy' 88 80)
      rintro τ₁ rfl
      wp_apply WP.seq (WP.copy' 89 81)
      rintro τ₂ rfl
      wp_apply WP.seq (WP.copy' 90 82)
      rintro τ₃ rfl
      wp_apply WP.seq (WP.copy' 91 83)
      rintro τ₄ rfl
      wp_apply WP.seq (WP.copy' 92 84)
      rintro τ₅ rfl
      wp_apply WP.seq (WP.copy' 93 86)
      rintro τ₆ rfl
      norm_regs
      wp_apply WP.seq (pc_spec (K := K) (by simpa using h1) (by norm_regs; rwa [h80])
        (by norm_regs; rwa [h80]) (by norm_regs; rwa [h81]) (by norm_regs; rwa [h81])
        (by norm_regs; rw [h82, h80, h81, hpw]) (by norm_regs; rw [h83, h82, h81, hPR])
        (by norm_regs; rwa [h83]) (by norm_regs; rw [h84, h80, hS]) (by norm_regs; rwa [h84])
        (by norm_regs; rw [h86]; omega))
      rintro τ₇ ⟨h94, hf7⟩
      have hc7 := hf7.consts (by norm_num) (by simpa using h1)
      have hF7 := Frame.trans_mono (L := 80) (by simpa using h2) hf7 (by norm_num)
      unfold Frame at hf7
      norm_regs at h94
      rw [h80, h81, h86] at h94
      wp_apply WP.seq (WP.sub' 94 1 94)
      rintro τ₈ rfl
      wp_apply WP.seq (WP.add' 87 87 94)
      rintro τ₉ rfl
      apply WP.inc
      have key : (decide (τ 87 = 0) && decide (1 - τ₇ 94 = 0)) =
          ((List.range' 1 i).all (polyCheckRef (σ 80) (σ 81)) &&
            polyCheckRef (σ 80) (σ 81) (1 + i)) := by
        simp only [Bool.true_and] at h87
        rw [h94, h87]
        generalize (List.range' 1 i).all (polyCheckRef (σ 80) (σ 81)) = c
        cases polyCheckRef (σ 80) (σ 81) (1 + i) <;> cases c <;> simp
      refine ⟨⟨by simpa using hc7, by simpa using hF7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
        simp [hf7, h80, h81, h82, h83, h84, h86, hz, ho, allStep, key]
    · simpa using hc
    · simp [hc.1]
    · simp [hc.2]
    · simpa using hcb
    · rintro σ' ⟨_, hF, -, -, -, -, -, -, h⟩ - -
      refine ⟨?_, hF⟩
      rw [h, allStep_iterate]
      simp
  · have h1 : 1 ≤ (K + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h2 : (K + 1) ^ 4 = (K + 1) * (K + 1) ^ 3 := by ring
    nlinarith

end Cslib.Complexity.BinReg
