/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# A disjoint-population ambiguity test for a saturating counter

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference using event tests. The
summability and mean-audit criterion for the saturating undercount is local.
-/

@[expose] public section

namespace MathlibExt.Probability.SaturatingCounterAudit
open Finset Filter Topology

/-- **Histogram of a counter which sometimes reports one tick too few.**
For all real sequences $p$ and $w$, the sequence `display p w` is given by
$\mathrm{display}(p,w)_0 = w_0 + (1 - p_0)\,w_1$ and
$\mathrm{display}(p,w)_{k+1} = p_k\,w_{k+1} + (1 - p_{k+1})\,w_{k+2}$.
When every $p_k$ lies in $[0, 1]$ and $w$ is a law of the true count, this is the law of the
report: zero always reports zero, and a true count $k+1$ reports itself with probability $p_k$
and otherwise reports $k$. The same formula applies to signed changes $w$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan describes comparing finite laws by event probabilities.
The count-dependent one-tick reporting channel is defined here. -/
def display (p w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0+(1-p 0)*w 1
  | k+1 => p k*w (k+1)+(1-p (k+1))*w (k+2)

/-- **Signed invisible count profile fixed by a unit perturbation at zero.**
For every real sequence $p$, the sequence $d = $ `profile p` is given by $d_0 = 1$,
$d_1 = -1/(1 - p_0)$ and $d_{k+2} = -p_k\,d_{k+1}/(1 - p_{k+1})$, where division by zero
gives zero. So if $k$ is the first index with $p_k = 1$, then $d_j = 0$ for every $j > k$.
When $p_k \ne 1$ for every $k$, each new entry is the unique value that makes the
corresponding bin of `display p d` vanish, starting from the value one at zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan discusses distinguishing distributions by tests. The
infinite invisible profile of this saturating counter is defined here. -/
-- For interior `p` the profile need not be summable and then is not a probability law.
-- For `p ≡ 1/2` it starts at `1` and from index `1` alternates between `-2` and `+2`.
noncomputable def profile (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -1/(1-p 0)
  | k+2 => -(p k*profile p (k+1))/(1-p (k+1))

private theorem invisible (p : ℕ → ℝ) (ok : ∀ k, p k < 1) (k : ℕ) : display p (profile p) k = 0
    := by
  cases k with
  | zero => simp only [display,profile]; field_simp [(sub_pos.mpr (ok 0)).ne']; ring
  | succ k => simp only [display,profile]; field_simp [(sub_pos.mpr (ok (k+1))).ne']; ring

private theorem alone (p f g : ℕ → ℝ) (ok : ∀ k, p k < 1) (eq : display p f = display p g) :
    ∀ k, f k-g k=(f 0-g 0)*profile p k := by
  have start : f 1-g 1=(f 0-g 0)*profile p 1 := by
    have v := congrFun eq 0; dsimp only [display] at v
    simp only [profile]; field_simp [(sub_pos.mpr (ok 0)).ne']; linarith only [v]
  intro k; cases k with
  | zero => simp [profile]
  | succ k =>
    induction k with
    | zero => exact start
    | succ k ih =>
      have v := congrFun eq (k+1); dsimp only [display] at v
      change f (k+2)-g (k+2)=(f 0-g 0)*(-(p k*profile p (k+1))/(1-p (k+1)))
      field_simp [(sub_pos.mpr (ok (k+1))).ne']; nlinarith only [v,congrArg (p k*·) ih]

private theorem zeroSum (p : ℕ → ℝ) (ok : ∀ i, 0 < p i ∧ p i < 1) (s : Summable (profile p)) :
    HasSum (profile p) 0 := by
  let d := profile p
  have eq (n : ℕ) : (∑ i∈range (n+1),d i) = -(1-p n)*d (n+1) := by
    induction n with
    | zero =>
      have h := invisible p (fun k ↦ (ok k).2) 0
      simp only [display] at h; simp [d]; linarith
    | succ n ih =>
      rw [sum_range_succ,ih]; have h := invisible p (fun k ↦ (ok k).2) (n+1)
      change p n*d (n+1)+(1-p (n+1))*d (n+2)=0 at h; linarith only [h]
  have tend : Tendsto (fun n ↦ d (n+1)) atTop (𝓝 0) := ((summable_nat_add_iff 1).2
      s).tendsto_atTop_zero
  have small : Tendsto (fun n ↦ -(1-p n)*d (n+1)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (a := fun n ↦ |d (n+1)|)
    · intro n; rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_of_pos (sub_pos.mpr (ok n).2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [(ok n).1])
    · simpa using tend.abs
  have shift : Tendsto (fun n : ℕ ↦ n+1) atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ
      n) tendsto_id
  have limit := s.hasSum.tendsto_sum_nat.comp shift
  apply (tendsto_nhds_unique limit (small.congr (fun n ↦ (eq n).symm))) ▸ s.hasSum

/-- **One signed series decides whether an extra mean audit resolves a saturating count.**
Assume $0 < p_i < 1$ for every $i$ and let $c$ be a real score of the true count. Call
$x, y$ a fitting pair when both are probability laws on ℕ (nonnegative entries summing to
one), `display p x = display p y`, and the series $\sum_i c_i x_i$ and $\sum_i c_i y_i$
converge absolutely to a common value. There exist two different laws forming a fitting pair
exactly when `profile p` is absolutely summable and its score-weighted series
$\sum_i c_i\,\mathrm{profile}(p)_i$ converges absolutely to zero. Moreover, whenever two
different laws form a fitting pair, two disjointly supported laws ($x_i y_i = 0$ for every
$i$) do too, possibly with a different shared histogram.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference using event probabilities.
The summability obstruction and disjoint witnesses for this infinite reporting problem are
derived here. -/
theorem ambiguity (p c : ℕ → ℝ) (ok : ∀ i, 0 < p i ∧ p i < 1) :
    let pair := fun (x y : ℕ → ℝ) ↦ (∀ i,0≤x i ∧ 0≤y i) ∧ HasSum x 1 ∧ HasSum y 1 ∧
      display p x=display p y ∧ ∃ a, HasSum (fun i ↦ c i*x i) a ∧ HasSum (fun i ↦ c i*y i) a
    ((∃ x y, pair x y ∧ x≠y) ↔ Summable (profile p) ∧ HasSum (fun i ↦ c i*profile p i) 0) ∧
      ((∃ x y, pair x y ∧ x≠y) → ∃ x y, pair x y ∧ ∀ i,x i*y i=0) := by
  classical
  intro pair
  let d := profile p
  have one : d 0=1 := rfl
  have forward : (∃ x y,pair x y ∧ x≠y) → Summable d ∧ HasSum (fun i ↦ c i*d i) 0 := by
    rintro ⟨x,y,⟨_,sx,sy,eq,a,hx,hy⟩,ne⟩
    have e := alone p x y (fun i ↦ (ok i).2) eq
    let t := x 0-y 0; have nz : t≠0 := by
      intro h
      apply ne
      funext i
      exact sub_eq_zero.mp (by simpa only [show x 0-y 0=t from rfl,h,zero_mul] using e i)
    have val (i) : d i=t⁻¹*(x i-y i) := by
      rw [e]; change d i=t⁻¹*(t*d i); rw [←mul_assoc,inv_mul_cancel₀ nz,one_mul]
    have A := (sx.sub sy).mul_left t⁻¹; have B := (hx.sub hy).mul_left t⁻¹
    rw [sub_self,mul_zero] at B
    refine ⟨(A.congr_fun val).summable,B.congr_fun ?_⟩; intro i; rw [val]; ring
  have back (sd : Summable d) (sc : HasSum (fun i ↦ c i*d i) 0) :
      ∃ x y,pair x y ∧ x≠y ∧ ∀ i,x i*y i=0 := by
    let z := ∑' i, |d i|; have za : HasSum (fun i ↦ |d i|) z := sd.abs.hasSum
    have zp : 0<z := by
      have v := sd.abs.le_tsum 0 (fun i _ ↦ abs_nonneg _)
      rw [one,abs_one] at v; exact zero_lt_one.trans_le v
    let x := fun i ↦ (|d i| + d i)/z; let y := fun i ↦ (|d i| - d i)/z
    have sumD := zeroSum p ok sd
    have pos (i) : 0≤x i ∧ 0≤y i := by
      exact ⟨div_nonneg (by linarith only [neg_abs_le (d i)]) zp.le,div_nonneg (sub_nonneg.mpr
          (le_abs_self _)) zp.le⟩
    have raw (i) : x i-y i=(2/z)*d i := by dsimp [x,y]; ring
    have ro : display p x=display p y := by
      funext i; have e := invisible p (fun k ↦ (ok k).2) i
      cases i with
      | zero =>
        change x 0+(1-p 0)*x 1=y 0+(1-p 0)*y 1
        change d 0+(1-p 0)*d 1=0 at e
        nlinarith only [raw 0,congrArg ((1-p 0)*·) (raw 1),congrArg ((2/z)*·) e]
      | succ k =>
        dsimp only [display] at e ⊢
        change p k*d (k+1)+(1-p (k+1))*d (k+2)=0 at e
        nlinarith only [congrArg (p k*·) (raw (k+1)),congrArg ((1-p (k+1))*·) (raw
            (k+2)),congrArg ((2/z)*·) e]
    have aux : Summable (fun i ↦ c i * |d i|) := by
      apply summable_abs_iff.mp
      simpa [abs_mul] using sc.summable.abs
    let a := ∑' i,c i * |d i|
    refine ⟨x,y,⟨pos,?_,?_,ro,a/z,?_,?_⟩,?_,?_⟩
    · simpa [x,div_eq_mul_inv,zp.ne'] using (za.add sumD).mul_right z⁻¹
    · simpa [y,div_eq_mul_inv,zp.ne'] using (za.sub sumD).mul_right z⁻¹
    · have h := (aux.hasSum.add sc).mul_right z⁻¹; simp only [add_zero] at h
      apply h.congr_fun; intro i; dsimp [x]; ring
    · have h := (aux.hasSum.sub sc).mul_right z⁻¹; simp only [sub_zero] at h
      apply h.congr_fun; intro i; dsimp [y]; ring
    · intro h; have e := raw 0; rw [h,sub_self,one,mul_one] at e; exact (by positivity : 0<2/z).ne e
    · intro i; rcases le_total 0 (d i) with h|h
      · simp [x,y,abs_of_nonneg h]
      · simp [x,y,abs_of_nonpos h]
  exact ⟨⟨forward,fun ⟨a,b⟩ ↦ by obtain ⟨x,y,h,n,_⟩ := back a b; exact ⟨x,y,h,n⟩⟩,
    fun h ↦ by obtain ⟨x,y,g,_,v⟩ := back (forward h).1 (forward h).2; exact ⟨x,y,g,v⟩⟩

end MathlibExt.Probability.SaturatingCounterAudit
