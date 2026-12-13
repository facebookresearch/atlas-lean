/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Stratified mean effort under a single variance surge

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan asks for uniform oracle-mean estimation. The
adversarial variance surcharge and its three-regime continuous effort allocation are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SingleStratumSurgeAllocation

/-- **Two-stratum variance at a given effort ratio.** Out of a unit effort budget,
the first stratum receives $z/(1+z)$ and the second $1/(1+z)$, where $z>0$.
The independent contributions to variance are inversely proportional to the effort
in the corresponding stratum. $A$ and $B$ are the effective variance loads.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates the uniform mean of a bounded
function. This variance-load allocation model for a stratified estimator is defined here. -/
noncomputable def bill (A B z : ℝ) := A*(1+1/z)+B*(1+z)

private theorem uphill (a b m x y : ℝ) (pb : 0 < b) (pm : 0 < m) (px : 0 < x) (py : 0 < y)
    (opt : a = b * m ^ 2) (order : (m ≤ x ∧ x < y) ∨ (y < x ∧ x ≤ m)) :
    bill a b x < bill a b y := by
  have diff : (bill a b y-bill a b x)*(x*y)=b*(y-x)*(x*y-m^2) := by
    dsimp only [bill]; rw [opt]; field_simp; ring
  have pos : 0<b*((y-x)*(x*y-m^2)) := by
    apply mul_pos pb; rcases order with ⟨l,r⟩|⟨l,r⟩
    · apply mul_pos (sub_pos.mpr r); have t := mul_le_mul_of_nonneg_right l px.le
      have u := mul_lt_mul_of_pos_left (lt_of_le_of_lt l r) pm
      nlinarith only [t,u,mul_pos px (sub_pos.mpr r),
        mul_nonneg (sub_nonneg.mpr l) (show 0≤x+m by linarith)]
    · apply mul_pos_of_neg_of_neg (sub_neg.mpr l); have u := mul_lt_mul_of_pos_left l px
      nlinarith only [u,mul_nonneg (sub_nonneg.mpr r) (show 0≤x+m by linarith)]
  rw [←mul_assoc,←diff] at pos; exact sub_pos.mp ((mul_pos_iff_of_pos_right (mul_pos px py)).mp pos)

/-- **The unique robust split is the crossover ratio clipped to the two oracle ratios.**
For strictly positive baseline loads $a,b$ and increments $u,v$, only one load can surge: the
first increases by $u$ or the second by $v$. The two single-scenario optimal effort ratios are
$H=\sqrt{(a+u)/b}$ and $L=\sqrt{a/(b+v)}$. Take $z$ equal to $u/v$ clipped to $[L,H]$. Its
worst-case variance is the first-surge bill when $z\le u/v$, the second-surge bill otherwise;
every other positive effort ratio has strictly larger worst-case variance. Thus a worst case may
be unique at an oracle split or tied at an interior crossover.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan formulates oracle sampling of a bounded mean.
The mutually exclusive variance surges and the three-regime minimax allocation are derived here.
-/
theorem design (a b u v : ℝ) (pa : 0 < a) (pb : 0 < b) (pu : 0 < u) (pv : 0 < v) :
    let H := Real.sqrt ((a+u)/b); let L := Real.sqrt (a/(b+v)); let c := u/v
    let z := max L (min c H); let R := fun x ↦ max (bill (a+u) b x) (bill a (b+v) x)
    0<L ∧ L<H ∧ 0<z ∧ (R z=if z≤c then bill (a+u) b z else bill a (b+v) z) ∧
      ∀ x>0,x≠z → R z<R x := by
  intro H L c z R; have pH : 0<H := Real.sqrt_pos.2 (by positivity)
  have pL : 0<L := Real.sqrt_pos.2 (by positivity); have pc : 0<c := div_pos pu pv
  have eH : a+u=b*H^2 := by dsimp only [H]; rw [Real.sq_sqrt (by positivity)]; field_simp
  have eL : a=(b+v)*L^2 := by dsimp only [L]; rw [Real.sq_sqrt (by positivity)]; field_simp
  have ord : L<H := by
    by_contra! no; have h := mul_nonneg (sub_nonneg.mpr no) (show 0≤L+H by linarith)
    nlinarith only [mul_nonneg pb.le h,mul_pos pv (sq_pos_of_pos pL),pu,eH,eL]
  have cz : u=c*v := (div_mul_cancel₀ u pv.ne').symm
  have arms x (hx : 0<x) : bill a (b+v) x≤bill (a+u) b x ↔ x≤c := by
    have t : (bill (a+u) b x-bill a (b+v) x)*x=v*(1+x)*(c-x) := by
      dsimp only [bill]; field_simp; linear_combination (1+x)*cz
    rw [←sub_nonneg,←mul_nonneg_iff_of_pos_right hx,t,
      mul_nonneg_iff_of_pos_left (by positivity : 0<v*(1+x)),sub_nonneg]
  have pz : 0<z := lt_of_lt_of_le pL (le_max_left ..)
  have value (x : ℝ) (px : 0<x) : R x=if x≤c then bill (a+u) b x else bill a (b+v) x := by
    split_ifs with h
    · exact max_eq_left ((arms x px).mpr h)
    · exact max_eq_right (le_of_lt (lt_of_not_ge (fun e ↦ h ((arms x px).mp e))))
  refine ⟨pL,ord,pz,value z pz,?_⟩; intro x px ne; rw [value z pz]
  by_cases lo : c≤L
  · have zz : z=L := max_eq_left (le_trans (min_le_left ..) lo)
    rw [zz] at ne ⊢
    have act : (if L≤c then bill (a+u) b L else bill a (b+v) L)=bill a (b+v) L := by
      split_ifs with l
      · have h := le_antisymm l lo; have eq : u=L*v := by rw [h]; exact cz
        dsimp only [bill]; field_simp; linear_combination (1+L)*eq
      · rfl
    rw [act]; apply lt_of_lt_of_le _ (le_max_right ..)
    exact uphill a (b+v) L L x (by positivity) pL pL px eL
      (by rcases lt_or_gt_of_ne ne with h|h <;> grind)
  · by_cases hi : H≤c
    · have zz : z=H := by dsimp only [z]; rw [min_eq_right hi,max_eq_right ord.le]
      rw [zz] at ne ⊢; rw [ite_eq_left hi]; apply lt_of_lt_of_le _ (le_max_left ..)
      exact uphill (a+u) b H H x pb pH pH px eH (by rcases lt_or_gt_of_ne ne with h|h <;> grind)
    · have lc := lt_of_not_ge lo; have ch := lt_of_not_ge hi
      have zz : z=c := by dsimp only [z]; rw [min_eq_left ch.le,max_eq_right lc.le]
      rw [zz] at ne ⊢; rw [ite_eq_left le_rfl]; rcases lt_or_gt_of_ne ne with left|right
      · exact lt_of_lt_of_le (uphill _ _ H c x pb pH pc px eH (.inr ⟨left,ch.le⟩)) (le_max_left ..)
      · have eq : bill (a+u) b c=bill a (b+v) c := by
          dsimp only [bill]; field_simp; linear_combination (1+c)*cz
        rw [eq]
        exact lt_of_lt_of_le (uphill _ _ L c x (by positivity) pL pc px eL (.inl ⟨lc.le,right⟩))
          (le_max_right ..)

end MathlibExt.Probability.SingleStratumSurgeAllocation
