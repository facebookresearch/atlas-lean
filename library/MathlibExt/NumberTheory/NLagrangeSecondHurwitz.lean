/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrum
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.ContinuedFractions.Computation.ApproximationCorollaries
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The second Hurwitz constant and a gap for mixed continued-fraction tails

## References

* E. B. Burger et al., [*On a quantitative refinement of the Lagrange spectrum*](https://afolsom.people.amherst.edu/AFolsomLagrange02.pdf),
  §§1–2, pp. 55–59.
* C. Matheus, [*The Lagrange and Markov spectra from the dynamical point of view*](https://arxiv.org/abs/1703.01748v1),
  §1.4, Proposition 21, p. 7.
-/

namespace MetaMathlibExt

section SecondHurwitz

open Filter Topology

private noncomputable def cq (ξ : ℝ) : ℕ → ℝ :=
  fun k => (fun x : ℝ => (Int.fract x)⁻¹)^[k] ξ

private theorem irr_fract (y : ℝ) (hy : Irrational y) : Irrational (Int.fract y) := by
  unfold Irrational
  intro hmem
  obtain ⟨q, hq⟩ := hmem
  apply hy
  exact ⟨(⌊y⌋ : ℚ) + q, by
    push_cast
    rw [hq]
    exact Int.floor_add_fract y⟩

private theorem cq_irr {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) : Irrational (cq ξ k) := by
  induction k with
  | zero => exact hξ
  | succ k ih =>
    have hstep : cq ξ (k + 1) = (Int.fract (cq ξ k))⁻¹ := by
      simp [cq, Function.iterate_succ_apply']
    rw [hstep]
    exact (irr_fract _ ih).inv

private theorem fract_cq_ne {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    Int.fract (cq ξ k) ≠ 0 := by
  intro h0
  apply (cq_irr hξ k)
  exact ⟨(⌊cq ξ k⌋ : ℚ), by
    push_cast
    have h1 := Int.floor_add_fract (cq ξ k)
    rw [h0, add_zero] at h1
    exact h1⟩

private noncomputable def revFn (a : ℕ → ℤ) : ℕ → ℝ := fun k =>
  ((List.range (k - 1)).reverse.map (fun i => a (i + 1))).foldr
    (fun b acc => 1 / ((b : ℝ) + acc)) 0

private theorem revFn_one (a : ℕ → ℤ) : revFn a 1 = 0 := rfl

private theorem revFn_succ {a : ℕ → ℤ} (k : ℕ) :
    revFn a (k + 2) = 1 / ((a (k + 1) : ℝ) + revFn a (k + 1)) := by
  have e1 : k + 2 - 1 = k + 1 := by omega
  have e2 : k + 1 - 1 = k := by omega
  simp only [revFn, e1, e2, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.cons_append, List.nil_append, List.map_cons]
  rfl

private theorem cq_gt_one {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ} (hk : 1 ≤ k) :
    1 < cq ξ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hstep : cq ξ (k + 1) = (Int.fract (cq ξ k))⁻¹ := by
    simp [cq, Function.iterate_succ_apply']
  rw [hstep]
  have h0 : 0 < Int.fract (cq ξ k) :=
    lt_of_le_of_ne' (Int.fract_nonneg _) (fract_cq_ne hξ k)
  have h1 : Int.fract (cq ξ k) < 1 := Int.fract_lt_one _
  exact one_lt_inv_iff₀.mpr ⟨h0, h1⟩

private theorem floor_cq_ge_one {ξ : ℝ} (hξ : Irrational ξ) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ ⌊cq ξ k⌋ := by
  rw [Int.le_floor]
  simpa using (cq_gt_one hξ hk).le

private theorem rev_nonneg {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    0 ≤ revFn (fun i => ⌊cq ξ i⌋) k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [revFn_succ k]
    have ha : (1 : ℝ) ≤ ((⌊cq ξ (k + 1)⌋ : ℤ) : ℝ) := by
      exact_mod_cast floor_cq_ge_one hξ (by omega : 1 ≤ k + 1)
    exact one_div_nonneg.mpr (by linarith)

private theorem cut_eq {ξ : ℝ} (k : ℕ) :
    (⌊cq ξ k⌋ : ℝ) + revFn (fun i => ⌊cq ξ i⌋) k + Int.fract (cq ξ k) =
      cq ξ k + revFn (fun i => ⌊cq ξ i⌋) k := by
  linear_combination Int.floor_add_fract (cq ξ k)

private theorem tendsto_convergent {ξ : ℝ} (hξ : Irrational ξ) :
    Filter.Tendsto (fun k : ℕ => ((ξ.convergent k : ℚ) : ℝ)) Filter.atTop (𝓝[≠] ξ) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (GenContFract.of_convergence ξ).congr (Real.convs_eq_convergent ξ)
  · exact Filter.Eventually.of_forall fun k heq => hξ ⟨ξ.convergent k, heq⟩

private noncomputable def quality (ξ : ℝ) (q : ℚ) : ℝ :=
  1 / ((q.den : ℝ) ^ 2 * |(q : ℝ) - ξ|)

private theorem lt_quality_iff {ξ c : ℝ} (hξ : Irrational ξ) (hc : 0 < c) (q : ℚ) :
    c < quality ξ q ↔ |ξ - q| < 1 / (c * (q.den : ℝ) ^ 2) := by
  have hdist := abs_pos.mpr (sub_ne_zero.mpr (hξ.ne_rat q))
  rw [quality, abs_sub_comm (q : ℝ), lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  ring_nf

private theorem quality_convergent {ξ : ℝ} (hξ : Irrational ξ) (k : ℕ) :
    quality ξ (ξ.convergent k) =
      (⌊cq ξ (k + 1)⌋ : ℝ) + revFn (fun i => ⌊cq ξ i⌋) (k + 1) + Int.fract (cq ξ (k + 1)) := by
  have h := (convergent_quality_and_lagrange_limsup ξ hξ).1 (k + 1) (by omega)
  change (-1 : ℝ) ^ (k + 1) / (((ξ.convergent (k + 1 - 1)).den : ℝ) ^ 2 *
    ((ξ.convergent (k + 1 - 1) : ℝ) - ξ)) = (⌊cq ξ (k + 1)⌋ : ℝ) +
      revFn (fun i ↦ ⌊cq ξ i⌋) (k + 1) + Int.fract (cq ξ (k + 1)) at h
  rw [Nat.add_sub_cancel] at h
  have hpos : 0 < (⌊cq ξ (k + 1)⌋ : ℝ) + revFn (fun i => ⌊cq ξ i⌋) (k + 1) +
      Int.fract (cq ξ (k + 1)) := by
    have h1 : 1 < cq ξ (k + 1) := cq_gt_one hξ (by omega)
    have h2 := rev_nonneg hξ (k + 1)
    rw [cut_eq]
    linarith [h1, h2]
  have hdenpos : 0 < ((ξ.convergent k).den : ℝ) := by exact_mod_cast (ξ.convergent k).pos
  rw [quality, ← abs_of_pos hpos, ← h, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_mul,
    abs_of_pos (pow_pos hdenpos 2)]

-- The public limsup formula indexes cuts starting at zero, and convergent k uses cut k+1.
private theorem limsup_quality_convergent {x : ℝ} (hx : Irrational x) :
    nLagrangeApproximability 1 x = limsup (fun k ↦ (quality x (x.convergent k) : EReal)) atTop := by
  let cut (k : ℕ) := (⌊cq x k⌋ : ℝ) + revFn (fun i ↦ ⌊cq x i⌋) k + Int.fract (cq x k)
  have h : nLagrangeApproximability 1 x = limsup (fun k ↦ (cut k : EReal)) atTop :=
    (convergent_quality_and_lagrange_limsup x hx).2
  rw [h, ← limsup_nat_add (fun k ↦ (cut k : EReal)) 1]
  exact limsup_congr (.of_forall fun k ↦ congrArg Real.toEReal (quality_convergent hx k).symm)

private noncomputable abbrev back (x : ℝ) (k : ℕ) := revFn (fun i ↦ ⌊cq x i⌋) k
private noncomputable abbrev digit (x : ℝ) (k : ℕ) := ⌊cq x k⌋
private noncomputable abbrev qual (x : ℝ) (k : ℕ) := quality x (x.convergent k)

private lemma cut_at {x : ℝ} (hx : Irrational x) (k : ℕ) :
    qual x k = cq x (k+1) + back x (k+1) := (quality_convergent hx k).trans (cut_eq _)

private lemma tail_rec (x : ℝ) (k : ℕ) : cq x (k+1) = (Int.fract (cq x k))⁻¹ := by
  simp [cq,Function.iterate_succ_apply']

private lemma back_rat (x : ℝ) (k : ℕ) : ∃ r : ℚ, (r:ℝ) = back x (k+1) := by
  induction k with
  | zero => exact ⟨0,by rw [back,revFn_one]; norm_num⟩
  | succ k ih =>
    obtain ⟨r,hr⟩ := ih; refine ⟨1/((digit x (k+1):ℚ)+r),?_⟩
    push_cast; rw [back,revFn_succ,hr]

private lemma back_pos {x : ℝ} (hx : Irrational x) (k : ℕ) : 0 < back x (k+2) := by
  rw [back,revFn_succ]; have h : (1 : ℝ) ≤ (digit x (k+1):ℝ) := by
    exact_mod_cast floor_cq_ge_one hx (by omega : 1 ≤ k+1)
  apply one_div_pos.mpr; change 0 < (digit x (k+1):ℝ) + back x (k+1)
  linarith [rev_nonneg hx (k+1)]

private lemma back_le {x : ℝ} (hx : Irrational x) (k : ℕ) : back x (k+1) ≤ 1 := by
  cases k with
  | zero => rw [back,revFn_one]; norm_num
  | succ k =>
    rw [back,revFn_succ]; have h : (1 : ℝ) ≤ (digit x (k+1):ℝ) := by
      exact_mod_cast floor_cq_ge_one hx (by omega : 1 ≤ k+1)
    have hh := rev_nonneg hx (k+1)
    apply (div_le_iff₀ (by dsimp [digit] at h; linarith)).mpr; dsimp [digit] at h; linarith

private lemma neighbor_gt {u v b : ℝ} (hu : 0 < u) (hb : 2 ≤ b) (hv : 0 ≤ v)
    (hcut : b + u + v ≤ Real.sqrt 8) (hsmall : u < Real.sqrt 2 - 1) :
    Real.sqrt 8 < 1/u + 1/(b+v) := by
  let w := Real.sqrt 8; let t := Real.sqrt 2 - 1
  have e₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have e₈ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)
  have ew : w = 2*Real.sqrt 2 := by dsimp [w]; nlinarith [Real.sqrt_nonneg 8,Real.sqrt_nonneg 2]
  have et : t*(w-t) = 1 := by rw [ew]; dsimp [t]; nlinarith
  have hw : 0 < w := by dsimp [w]; positivity
  have hprod : u*(w-u) < 1 := by
    have h₁ : 0 < t-u := sub_pos.mpr hsmall
    have h₂ : 0 < w-t-u := by rw [ew]; dsimp [t]; linarith
    nlinarith [mul_pos h₁ h₂]
  have hpos : 0 < w-u := by change b+u+v ≤ w at hcut; linarith
  have hb' : 0 < b+v := by linarith
  calc
    w < w/(u*(w-u)) := (lt_div_iff₀ (mul_pos hu hpos)).mpr
      (by nlinarith [mul_lt_mul_of_pos_left hprod hw])
    _ = 1/u + 1/(w-u) := by field_simp; ring
    _ ≤ _ := add_le_add_right (one_div_le_one_div_of_le hb'
      (by change b+u+v ≤ w at hcut; linarith)) _

private lemma three_cuts {x : ℝ} (hx : Irrational x) (k : ℕ) (hd : 2 ≤ digit x (k + 2)) :
    Real.sqrt 8 < qual x k ∨ Real.sqrt 8 < qual x (k+1) ∨ Real.sqrt 8 < qual x (k+2) := by
  let u := back x (k+2); let v := Int.fract (cq x (k+2)); let b : ℝ := digit x (k+2)
  have hu : 0 < u := back_pos hx k
  have hv : 0 < v := lt_of_le_of_ne' (Int.fract_nonneg _) (fract_cq_ne hx _)
  have hb : 2 ≤ b := by change 2 ≤ (digit x (k+2) : ℝ); exact_mod_cast hd
  have hQ : cq x (k+2) = b+v := (Int.floor_add_fract _).symm
  have hmid : qual x (k+1) = b+u+v := by rw [cut_at hx,hQ]; dsimp [u]; ring
  by_cases h : Real.sqrt 8 < qual x (k+1)
  · exact Or.inr (Or.inl h)
  have hcut : b+u+v ≤ Real.sqrt 8 := hmid ▸ le_of_not_gt h
  have hr : u ≠ Real.sqrt 2-1 := by
    obtain ⟨r,hr⟩ := back_rat x (k+1)
    intro hh; apply irrational_sqrt_two ⟨r+1,?_⟩; push_cast; change (r:ℝ) = u at hr; linarith
  have hrange : u < Real.sqrt 2-1 ∨ v < Real.sqrt 2-1 := by
    have e₂ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have e₈ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8)
    have he : Real.sqrt 8 = 2*Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2,Real.sqrt_nonneg 8]
    rw [he] at hcut; rcases lt_or_gt_of_ne hr with h|h <;> first | exact Or.inl h | right; linarith
  rcases hrange with hs|hs
  · left; have eq₁ : 1/u = (digit x (k+1):ℝ)+back x (k+1) := by
      dsimp only [u,back]; rw [revFn_succ,one_div,one_div,inv_inv]
    have eq₂ : 1/(b+v) = Int.fract (cq x (k+1)) := by rw [← hQ,tail_rec,one_div,inv_inv]
    have hg := neighbor_gt hu hb hv.le hcut hs
    rw [eq₁,eq₂] at hg; rw [cut_at hx]; dsimp [digit] at hg
    linarith [Int.floor_add_fract (cq x (k+1))]
  · right; right; have hg := neighbor_gt hv hb hu.le (by linarith : b+v+u ≤ Real.sqrt 8) hs
    rw [cut_at hx,tail_rec x (k+2),back,revFn_succ]; simpa only [one_div] using hg

private noncomputable abbrev phi := Real.goldenRatio

private lemma ones_value {x : ℝ} (hx : Irrational x) (N : ℕ) (H : ∀ k ≥ N, digit x k = 1) :
    cq x N = phi := by
  have hp : 1 < phi := Real.one_lt_goldenRatio
  have hφ : phi ^ 2 = phi + 1 := Real.goldenRatio_sq
  have hi : 1 + 1/phi = phi := by
    have he : 1/phi = phi-1 := (div_eq_iff (by linarith : phi ≠ 0)).mpr (by nlinarith)
    linarith
  have hrec k (hk : N ≤ k) : cq x k = 1+1/cq x (k+1) := by
    rw [tail_rec,one_div,inv_inv]
    simpa only [H k hk,Int.cast_one] using (Int.floor_add_fract (cq x k)).symm
  have step k (hk : N ≤ k) : |cq x k-phi| ≤ (1/phi)*|cq x (k+1)-phi| := by
    have hpos := cq_gt_one hx (k := k+1) (by omega)
    have he : cq x k-phi = (phi-cq x (k+1))/(phi*cq x (k+1)) := by
      rw [hrec k hk]; nth_rw 1 [← hi]; field_simp; ring
    rw [he,abs_div,abs_mul,abs_of_pos (by linarith : 0<phi),abs_of_pos (by linarith : 0<cq x (k+1)),
      abs_sub_comm phi,div_mul_eq_div_div,one_div_mul_eq_div]
    apply div_le_self (by positivity) hpos.le
  have bound k (hk : N ≤ k) : |cq x k-phi| ≤ 2 := by
    have h := H k hk; dsimp [digit] at h
    have h₁ := Int.floor_le (cq x k); have h₂ := Int.lt_floor_add_one (cq x k)
    rw [h] at h₁ h₂; norm_num at h₁ h₂; rw [abs_le]
    constructor <;> linarith [Real.goldenRatio_lt_two]
  have Hn : ∀ n k : ℕ, N ≤ k → |cq x k-phi| ≤ (1/phi)^n*2 := by
    intro n; induction n with
    | zero => intro k hk; simpa using bound k hk
    | succ n ih =>
      intro k hk; rw [pow_succ',mul_assoc]
      exact (step k hk).trans
        (mul_le_mul_of_nonneg_left (ih (k+1) (by omega)) (by positivity))
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 1/phi)
    ((div_lt_one (by linarith)).mpr hp)).mul_const 2
  have hle := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := |cq x N-phi|)) hl
    (fun n ↦ Hn n N le_rfl)
  have h0 : |cq x N-phi|=0 := le_antisymm (by simpa using hle) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

private lemma golden_orbit_of_tail {x : ℝ} (hx : Irrational x) (N : ℕ) (h : cq x N = phi) :
    ∃ a b c d : ℤ, |a*d-b*c|=1 ∧ x=(a*phi+b)/(c*phi+d) := by
  have aux : ∀ k : ℕ, (∃ a b c d : ℤ, |a*d-b*c|=1 ∧ cq x k=(a*phi+b)/(c*phi+d)) →
      ∃ a b c d : ℤ, |a*d-b*c|=1 ∧ x=(a*phi+b)/(c*phi+d) := by
    intro k; induction k with
    | zero => exact id
    | succ k ih =>
      rintro ⟨a,b,c,d,hdet,hxk⟩; apply ih
      let z := digit x k
      refine ⟨z*a+c,z*b+d,a,b,?_,?_⟩
      · rw [show (z*a+c)*b-(z*b+d)*a = -(a*d-b*c) by ring,abs_neg,hdet]
      · have hpos := cq_gt_one hx (k := k+1) (by omega)
        have hbot : (c:ℝ)*phi+d ≠ 0 := by intro hz; rw [hz,div_zero] at hxk; linarith
        have htop : (a:ℝ)*phi+b ≠ 0 := by intro hz; rw [hz,zero_div] at hxk; linarith
        have hrec : cq x k = (z:ℝ)+1/cq x (k+1) := by
          rw [tail_rec,one_div,inv_inv]; exact (Int.floor_add_fract _).symm
        rw [hrec,hxk,one_div,inv_div]; push_cast
        apply (eq_div_iff htop).mpr; rw [add_mul,div_mul_cancel₀ _ htop]; ring
  apply aux N; exact ⟨1,0,0,1,by decide,by simpa using h⟩

/-- **Second Hurwitz constant outside the golden-ratio class.** If an irrational real $x$
is not $(a\varphi+b)/(c\varphi+d)$ for any integers $a,b,c,d$ with $|ad-bc|=1$, then
infinitely many reduced rationals $p/q$ satisfy $|x-p/q|<1/(\sqrt8\,q^2)$.

Source: E. B. Burger et al., [*On a quantitative refinement of the Lagrange spectrum*](https://afolsom.people.amherst.edu/AFolsomLagrange02.pdf),
§1, pp. 55–56, second constant and exceptional class; §2, p. 59, unimodular equivalence.
The strict inequality is derived here from the three neighboring convergent qualities. -/
public theorem infinite_sqrt_eight_approximants_of_not_golden {x : ℝ} (hx : Irrational x)
    (hng : ¬ ∃ a b c d : ℤ, |a*d-b*c| = 1 ∧
      x = (a*Real.goldenRatio+b)/(c*Real.goldenRatio+d)) :
    {r : ℚ | |x-r| < 1/(Real.sqrt 8*(r.den:ℝ)^2)}.Infinite := by
  have h : ∃ᶠ k : ℕ in atTop, 2 ≤ digit x k := by
    by_contra! H
    obtain ⟨N,hN⟩ := eventually_atTop.mp H
    apply hng (golden_orbit_of_tail hx (N+1) (ones_value hx _ (fun k hk ↦ by
      have := hN k (by omega); have := floor_cq_ge_one hx (k := k) (by omega)
      dsimp [digit] at *; omega)))
  have hf : ∃ᶠ k : ℕ in atTop, Real.sqrt 8 < qual x k := by
    apply frequently_atTop.mpr; intro N
    obtain ⟨k,hk,hD⟩ := frequently_atTop.mp h (N+2)
    obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
    rcases three_cuts hx j hD with hs|hs|hs
    · exact ⟨j,by omega,hs⟩
    · exact ⟨j+1,by omega,hs⟩
    · exact ⟨j+2,by omega,hs⟩
  intro hfin
  have ht := (tendsto_convergent hx).mono_right nhdsWithin_le_nhds
  have avoid : ∀ᶠ k : ℕ in atTop, ∀ q ∈ hfin.toFinset, (x.convergent k : ℝ) ≠ (q:ℝ) :=
    (eventually_all_finset _).mpr fun q _ ↦ ht.eventually_ne (hx.ne_rat q)
  obtain ⟨k,hk,hA⟩ := (hf.and_eventually avoid).exists
  exact hA _ (hfin.mem_toFinset.mpr ((lt_quality_iff hx (by positivity) _).mp hk)) rfl


private lemma transition_cut {x : ℝ} (hx : Irrational x) {k : ℕ} (hk : 1 ≤ k)
    (h₁ : digit x k = 1) (h₂ : digit x (k + 1) = 2) (h₃ : digit x (k + 2) ≤ 2) :
    (17/6 : ℝ) ≤ qual x k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hR : (1/2 : ℝ) ≤ back x (j+1+1) := by
    rw [back,revFn_succ]; change 1/2 ≤ 1/((digit x (j+1):ℝ)+back x (j+1))
    rw [h₁,Int.cast_one]; apply one_div_le_one_div_of_le _ (by linarith [back_le hx j])
    linarith [rev_nonneg hx (j+1)]
  have hC : cq x (j+1+2) < 3 := by
    have hl := Int.lt_floor_add_one (cq x (j+1+2))
    have H : (digit x (j+1+2):ℝ) ≤ 2 := by exact_mod_cast h₃
    dsimp [digit] at H; linarith
  have hv : (1/3 : ℝ) ≤ Int.fract (cq x (j+1+1)) := by
    have hpos := cq_gt_one hx (k := j+1+2) (by omega)
    have H := one_div_le_one_div_of_le (by linarith : 0 < cq x (j+1+2)) hC.le
    rwa [tail_rec x (j+1+1),one_div (Int.fract _ )⁻¹,inv_inv] at H
  rw [qual,quality_convergent hx]; change _ ≤ (digit x (j+1+1):ℝ) + back x (j+1+1) + _
  rw [h₂,Int.cast_ofNat]; linarith

/-- **A gap for mixed tails with digits one and two.** Let $x$ be irrational. If its regular
continued-fraction digits are eventually at most two, and both one and two occur arbitrarily
late, then its classical Lagrange value is at least $17/6$, strictly greater than $\sqrt8$.

Source: C. Matheus, [*The Lagrange and Markov spectra from the dynamical point of view*](https://arxiv.org/abs/1703.01748v1),
§1.4, Proposition 21, p. 7; the explicit bound is derived here by evaluating transitions
from a one to a two. -/
public theorem lagrange_mixed_one_two_lower_bound {x : ℝ} (hx : Irrational x)
    (H : ∀ᶠ k : ℕ in atTop, ⌊(fun y : ℝ ↦ (Int.fract y)⁻¹)^[k] x⌋ ≤ 2)
    (H₁ : ∃ᶠ k : ℕ in atTop, ⌊(fun y : ℝ ↦ (Int.fract y)⁻¹)^[k] x⌋ = 1)
    (H₂ : ∃ᶠ k : ℕ in atTop, ⌊(fun y : ℝ ↦ (Int.fract y)⁻¹)^[k] x⌋ = 2) :
    ((17/6 : ℝ) : EReal) ≤ nLagrangeApproximability 1 x := by
  change ∀ᶠ k in atTop, digit x k ≤ 2 at H
  change ∃ᶠ k in atTop, digit x k = 1 at H₁
  change ∃ᶠ k in atTop, digit x k = 2 at H₂
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  rw [limsup_quality_convergent hx]; refine le_limsup_of_frequently_le ?_
  apply frequently_atTop.mpr; intro n
  obtain ⟨s,hs,hs₁⟩ := frequently_atTop.mp H₁ (max N n+1)
  have ht : ∃ i : ℕ, s ≤ i ∧ digit x i = 2 := frequently_atTop.mp H₂ s
  let i := Nat.find ht
  obtain ⟨hsi,hi₂⟩ := Nat.find_spec ht
  change s ≤ i at hsi; change digit x i = 2 at hi₂
  have hlt : s < i := lt_of_le_of_ne hsi (fun h ↦ by have hh := congrArg (digit x) h; omega)
  have he : i-1+1=i := by omega
  have ha : digit x (i-1) ≠ 2 := fun h ↦ (Nat.find_min ht (m := i-1) (by omega)) ⟨by omega,h⟩
  have ha₀ := floor_cq_ge_one hx (k := i-1) (by omega)
  change 1 ≤ digit x (i-1) at ha₀
  refine ⟨i-1,by omega,EReal.coe_le_coe_iff.mpr (transition_cut hx (by omega) ?_ ?_ ?_)⟩
  · have := hN (i-1) (by omega); omega
  · rwa [he]
  · exact hN _ (by omega)

/-- **Large partial quotients force Lagrange value at least three.** If partial quotients
at least three occur arbitrarily late in the continued fraction of an irrational real $x$,
then its classical Lagrange value is at least three.

Source: C. Matheus, [*The Lagrange and Markov spectra from the dynamical point of view*](https://arxiv.org/abs/1703.01748v1),
§1.4, Proposition 21, p. 7; the inequality is derived here by retaining the integer part. -/
public theorem three_le_lagrange_of_frequent_large_digits {x : ℝ} (hx : Irrational x)
    (H : ∃ᶠ k : ℕ in atTop, 3 ≤ ⌊(fun y : ℝ ↦ (Int.fract y)⁻¹)^[k] x⌋) :
    3 ≤ nLagrangeApproximability 1 x := by
  change ∃ᶠ k in atTop, 3 ≤ digit x k at H
  rw [limsup_quality_convergent hx]; refine le_limsup_of_frequently_le ?_
  apply frequently_atTop.mpr; intro n
  obtain ⟨k,hk,he⟩ := frequently_atTop.mp H (n+1)
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  refine ⟨j,by omega,?_⟩
  change ((3 : ℝ) : EReal) ≤ _; apply EReal.coe_le_coe_iff.mpr
  rw [quality_convergent hx]
  have hh : (3:ℝ) ≤ ⌊cq x (j+1)⌋ := by exact_mod_cast he
  linarith [rev_nonneg hx (j+1),Int.fract_nonneg (cq x (j+1))]

end SecondHurwitz

end MetaMathlibExt
