/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.HippocratesLunes
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Oriented-area probes on folded word windows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan groups evaluations into folded symbols. The signed area
scanner on a two-channel real word and the missing-probe experiment are introduced here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.PuncturedBracketWordShears
open MathlibExt.Geometry.HippocratesLunesWanted.Geometry.HippocratesLunes (det2)

private def frame (a b c d : ℝ) (p : ℝ × ℝ) := (a*p.1+b*p.2,c*p.1+d*p.2)
private theorem scale (a b c d : ℝ) (p q : ℝ × ℝ) :
    det2 (frame a b c d p) (frame a b c d q)=(a*d-b*c)*det2 p q := by
  dsimp [det2,frame]; ring

private theorem resolve (p q v w : ℝ × ℝ) (live : det2 p q ≠ 0)
    (a : det2 p v = det2 p w) (b : det2 q v = det2 q w) : v = w := by
  dsimp only [det2] at live a b; apply Prod.ext
  · apply mul_left_cancel₀ live; linear_combination q.1*a-p.1*b
  · apply mul_left_cancel₀ live; linear_combination q.2*a-p.2*b

private theorem initial (p q P Q : ℝ × ℝ) (nz : det2 p q ≠ 0) (h : det2 P Q = det2 p q) :
    ∃ a b c d : ℝ, a*d-b*c=1 ∧ frame a b c d p=P ∧ frame a b c d q=Q := by
  let Z := det2 p q
  let a := (P.1*q.2-Q.1*p.2)/Z; let b := (Q.1*p.1-P.1*q.1)/Z
  let c := (P.2*q.2-Q.2*p.2)/Z; let d := (Q.2*p.1-P.2*q.1)/Z
  have fit : frame a b c d p=P ∧ frame a b c d q=Q := by
    constructor <;> apply Prod.ext <;> dsimp only [frame,a,b,c,d] <;>
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div] <;>
      apply (div_eq_iff (show Z≠0 from nz)).mpr <;> dsimp [Z,det2] <;> ring
  have e := scale a b c d p q; rw [fit.1,fit.2,h] at e
  exact ⟨a,b,c,d,by apply mul_right_cancel₀ nz; linear_combination -e,fit⟩

/-- **Every interior skip is needed to force one global area-preserving calibration.**
Use real two-channel words on sites zero through $n+1$, for any natural $n$.
Every consecutive reference pair has nonzero area. All nearest-neighbor areas
and all distance-two areas agree exactly when the rival is obtained on those
sites by a single linear map of determinant one. At any omitted distance-two
start below $n$, a real shear parameter can leave every other listed report
unchanged while changing the missing area by the parameter times the product
of the two adjacent areas. Thus even a single missing skip gives a continuum
of possibilities; the statement puts no restriction on sites outside the word.

The report on an ordered pair of symbols $u,v$ is their signed area $u_1v_2-u_2v_1$.
Swapping their order negates the report. Neither coordinate of either symbol is itself
reported.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.2.4, Construction 5.23, p. 148. Vadhan uses folded groups of ordered symbols. The overlap and
necessity of distance-two area reports here concern finite real vector words. -/
theorem synchronize (n : ℕ) (p q : ℕ → ℝ × ℝ) (live : ∀ i ≤ n, det2 (p i) (p (i + 1)) ≠ 0) :
    (((∀ i≤n,det2 (p i) (p (i+1))=det2 (q i) (q (i+1))) ∧
      (∀ i<n,det2 (p i) (p (i+2))=det2 (q i) (q (i+2)))) ↔
      ∃ a b c d : ℝ,a*d-b*c=1 ∧ ∀ i≤n+1,q i=(a*(p i).1+b*(p i).2,c*(p i).1+d*(p i).2)) ∧
    ∀ k<n,∀ t : ℝ,∃ r : ℕ → ℝ × ℝ,
      (∀ i≤n,det2 (r i) (r (i+1))=det2 (p i) (p (i+1))) ∧
      (∀ i<n,i≠k → det2 (r i) (r (i+2))=det2 (p i) (p (i+2))) ∧
      det2 (r k) (r (k+2))=det2 (p k) (p (k+2))+t*det2 (p k) (p (k+1))*det2 (p (k+1)) (p (k+2))
          := by
  constructor
  · constructor
    · rintro ⟨short,skip⟩
      obtain ⟨a,b,c,d,unit,h0,h1⟩ := initial _ _ _ _ (live 0 (by omega)) (short 0 (by omega)).symm
      let T := frame a b c d
      have keep v w : det2 (T v) (T w)=det2 v w := by
        rw [scale,unit,one_mul]
      have fit i (hi : i≤n) : q i=T (p i) ∧ q (i+1)=T (p (i+1)) := by
        induction i with
        | zero => exact ⟨h0.symm,h1.symm⟩
        | succ i ih =>
          obtain ⟨l,r⟩ := ih (by omega); refine ⟨r,?_⟩
          apply resolve (q i) (q (i+1)) _ _ ((short i (by omega)) ▸ live i (by omega))
          · rw [←skip i (by omega),l,keep]
          · rw [←short (i+1) hi,r,keep]
      refine ⟨a,b,c,d,unit,?_⟩; intro i hi
      cases i with
      | zero => exact h0.symm
      | succ i => exact (fit i (by omega)).2
    · rintro ⟨a,b,c,d,unit,h⟩
      have e i j (hi : i≤n+1) (hj : j≤n+1) : det2 (p i) (p j)=det2 (q i) (q j) := by
        rw [h i hi,h j hj]
        change _=det2 (frame a b c d _) (frame a b c d _)
        rw [scale,unit,one_mul]
      exact ⟨fun i hi ↦ e i _ (by omega) (by omega),fun i hi ↦ e i _ (by omega) (by omega)⟩
  · intro k hk t; let u := p (k+1)
    let T := fun w : ℝ × ℝ ↦ (w.1+t*det2 u w*u.1,w.2+t*det2 u w*u.2)
    have fix : T u=u := by apply Prod.ext <;> dsimp [T,det2] <;> ring
    have keep v w : det2 (T v) (T w)=det2 v w := by dsimp [T,det2]; ring
    let r := fun i ↦ if i≤k+1 then p i else T (p i)
    have left i (h : i≤k+1) : r i=p i := by simp [r,h]
    have right i (h : k+1 ≤ i) : r i=T (p i) := by
      rcases h.eq_or_lt with e|e
      · subst i; simpa only [r,le_refl,ite_true] using fix.symm
      · simp [r,not_le.mpr e]
    refine ⟨r,?_,?_,?_⟩
    · intro i _; by_cases e : i≤k
      · rw [left i (by omega),left (i+1) (by omega)]
      · rw [right i (by omega),right (i+1) (by omega),keep]
    · intro i _ ne; by_cases e : i<k
      · rw [left i (by omega),left (i+2) (by omega)]
      · rw [right i (by omega),right (i+2) (by omega),keep]
    · rw [left k (by omega),right (k+2) (by omega)]; dsimp [T,u,det2]; ring

end MathlibExt.InformationTheory.PuncturedBracketWordShears
