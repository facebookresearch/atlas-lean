/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # An exit plateau under capped participation and voluntary conversion -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CappedParticipationExit

/-- **Holder's exit payment with a capped participating preference.** From exit cash $x≥0$
the holder first takes up to face $F$, then share $s$ of the positive residual. The
result cannot exceed the money cap $C$. Alternatively, the holder can convert, receiving
$sx$ instead of the entire preferred payment. Conversion and participation do not stack.
There is one preferred holder, no other priority claim, and no repricing of its share.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, concerns ownership
units. The capped participation and the conversion alternative are defined here. -/
def pay (F C s x : ℝ) := max (s * x) (min C (min x F + s * max 0 (x - F)))

/-- **The plateau width identifies face independently of the participation cap.** Assume
$0<F<C$ and $0<s<1$. The preferred payment reaches the cap at $L=F+(C-F)/s$, but
conversion first matches that payment at $U=C/s>L$. At positive exits the holder receives
exactly $C$ on $[L,U]$ and can take the conversion payment without loss exactly at exits
at least $U$. Between face and the plateau the holder receives $F+s(x-F)$. Thus observed
endpoints and the common fraction identify the cap as $sU$ and face as $s(U-L)/(1-s)$.
Conversely no other strictly capped positive face and cap can yield the same endpoints
at that common fraction. At zero exit the two choices both pay zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, describes equity
holdings. The two distinct exit thresholds and their inverse are derived here. -/
theorem plateau (F C s : ℝ) (face : 0 < F) (cap : F < C) (sh : s ∈ Set.Ioo 0 1) :
    let L := F + (C - F) / s; let U := C / s
    F < L ∧ L < U ∧ (∀ x ∈ Set.Icc F L, pay F C s x=F + s * (x - F)) ∧
      (∀ x > 0, (pay F C s x=C ↔ x ∈ Set.Icc L U) ∧ (pay F C s x=s * x ↔ U ≤ x)) ∧
      C=s * U ∧ F=s * (U - L) / (1 - s) ∧
      ∀ f c : ℝ, (f + (c - f) / s=L ∧ c / s=U) ↔ f=F ∧ c=C := by
  intro L U
  have sp := sh.1; have lp := sub_pos.mpr sh.2
  have start : s * L=s * F + C - F := by dsimp [L]; field_simp; ring
  have stop : s * U=C := by dsimp [U]; field_simp
  have fl : F < L := lt_add_of_pos_right _ (div_pos (sub_pos.mpr cap) sp)
  have lu : L < U := by
    apply (mul_lt_mul_iff_right₀ sp).1
    nlinarith only [start, stop, mul_pos face lp]
  have above x : s * x < F + s * (x - F) := by nlinarith only [mul_pos face lp]
  have toL x : F + s * (x - F) ≤ C ↔ x ≤ L := by
    rw [← mul_le_mul_iff_right₀ sp (b := x) (c := L), start]; constructor <;> intro h <;> linarith
  have toU x : C ≤ s * x ↔ U ≤ x := by rw [← stop, mul_le_mul_iff_right₀ sp]
  have middle x (hx : x ∈ Set.Icc F L) : pay F C s x=F + s * (x - F) := by
    dsimp [pay]; rw [min_eq_right hx.1, max_eq_right (sub_nonneg.mpr hx.1),
      min_eq_right ((toL x).2 hx.2), max_eq_right (above x).le]
  have plateau' x (xl : L ≤ x) : pay F C s x=max (s * x) C := by
    have fx := fl.le.trans xl; have z := mul_le_mul_of_nonneg_left xl sp.le
    dsimp [pay]; rw [min_eq_right fx, max_eq_right (sub_nonneg.mpr fx),
      min_eq_left (by linarith only [z, start])]
  refine ⟨fl, lu, middle, ?_, stop.symm, ?_, ?_⟩
  · intro x pos; rcases lt_or_ge x F with below|fx
    · have sx := mul_lt_mul_of_pos_right sh.2 pos
      have payx : pay F C s x=x := by
        dsimp [pay]; rw [min_eq_left below.le, max_eq_left (sub_nonpos.mpr below.le),
          mul_zero, add_zero,
          min_eq_right (below.trans cap).le, max_eq_right (by linarith only [sx])]
      rw [payx]; simp only [Set.mem_Icc]; constructor <;> constructor <;> intro z <;> linarith [sx]
    · rcases lt_or_ge x L with xl|xl
      · rw [middle x ⟨fx, xl.le⟩]; have strict := mul_lt_mul_of_pos_left xl sp
        simp only [Set.mem_Icc]; constructor <;> constructor <;> intro z <;> linarith [above x]
      · rw [plateau' x xl]; constructor
        · rw [max_eq_right_iff,← stop, mul_le_mul_iff_right₀ sp]; exact (and_iff_right xl).symm
        · rw [max_eq_left_iff, toU]
  · apply (eq_div_iff lp.ne').2; linarith only [start, stop]
  · intro f c; constructor
    · rintro ⟨lo, hi⟩; have e := (div_eq_iff sp.ne').1 hi
      have h := div_mul_cancel₀ (c - f) sp.ne'; have z := congrArg (fun v : ℝ => v * s) lo
      change (f + (c - f) / s) * s=L * s at z; refine ⟨?_, by linarith only [e, stop]⟩
      apply mul_right_cancel₀ lp.ne'; linarith only [e, h, z, start, stop]
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

end MathlibExt.GameTheory.CappedParticipationExit
