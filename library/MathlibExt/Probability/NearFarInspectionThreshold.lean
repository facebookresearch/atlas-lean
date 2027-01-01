/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-!
# Moment threshold for near-or-far inspection reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines samplers on finite seed sets. The
inspected-interval law, dyadic tail test and matching examples are local.
-/

@[expose] public section

namespace MathlibExt.Probability.NearFarInspectionThreshold
open Filter Finset Topology

private noncomputable def hat (l k : ℕ) : ℝ := max 0 (1-(k:ℝ)/l)

/-- **One-sided survival counts from a uniformly located inspection in a random interval.**
`feasible h f` holds when there are weights $w_i\ge0$ ($i\in\mathbb N$) with $\sum_i w_i=1$
and positive integer lengths $l_i$ with $\sum_i w_i l_i^h<\infty$ such that
$f(k)=\sum_i w_i\max(0,1-k/l_i)$ for every $k\in\mathbb N$. Here $h$ is the order of the length
moment, and $f(k)$ is the probability that a given side of the inspected slot holds at least
$k$ slots: the weights describe the length of the interval seen by the inspection, already
weighted by length, and given length $l$ the inspected slot is uniform among its $l$
positions. At order zero the moment condition adds nothing to normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan models sampling from finite uniform seeds. The uniformly
inspected slot and mixing of length types are used here. -/
def feasible (h : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ (w : ℕ → ℝ) (l : ℕ → ℕ), (∀ i, 0 ≤ w i ∧ 0 < l i) ∧ HasSum w 1 ∧
    Summable (fun i ↦ w i*(l i : ℝ)^h) ∧
    ∀ k, f k=∑' i,w i*max 0 (1-(k:ℝ)/l i)

private theorem hatRange (l k : ℕ) : 0≤hat l k ∧ hat l k≤1 := by
  have ratio : 0 ≤ (k:ℝ)/l := by positivity
  dsimp [hat]; exact ⟨le_max_left ..,max_le (by norm_num) (by linarith)⟩

private theorem vanishes {h : ℕ} {f : ℕ → ℝ} (hf : feasible h f) :
    Tendsto (fun k : ℕ ↦ (k:ℝ)^h*f k) atTop (𝓝 0) := by
  obtain ⟨w,l,ok,_,sum,rep⟩ := hf
  have bound (k i : ℕ) : ‖(k:ℝ)^h*(w i*hat (l i) k)‖≤w i*(l i:ℝ)^h := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (ok i).1
        (hatRange ..).1))]
    by_cases le : k≤l i
    · have p : (k:ℝ)^h≤(l i:ℝ)^h := pow_le_pow_left₀ (by positivity) (by exact_mod_cast le) h
      calc
        _ ≤ (k:ℝ)^h*(w i*1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hatRange
            ..).2 (ok i).1) (by positivity)
        _ ≤ _ := by rw [mul_one,mul_comm]; exact mul_le_mul_of_nonneg_left p (ok i).1
    · have e : hat (l i) k=0 := by
        apply max_eq_left
        apply sub_nonpos.mpr
        apply (one_le_div (by exact_mod_cast (ok i).2 : (0:ℝ)<l i)).2
        exact_mod_cast (le_of_lt (lt_of_not_ge le))
      rw [e,mul_zero,mul_zero]; exact mul_nonneg (ok i).1 (by positivity)
  have each (i : ℕ) : Tendsto (fun k : ℕ ↦ (k:ℝ)^h*(w i*hat (l i) k)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop (l i)] with k hk
    have e : hat (l i) k=0 := by
      apply max_eq_left
      apply sub_nonpos.mpr
      apply (one_le_div (by exact_mod_cast (ok i).2 : (0:ℝ)<l i)).2
      exact_mod_cast hk
    simp [e]
  have cv := tendsto_tsum_of_dominated_convergence sum each (Eventually.of_forall bound)
  simp only [tsum_zero] at cv; apply cv.congr; intro k; rw [rep,←tsum_mul_left]; rfl

private theorem sameZero {h : ℕ} {f : ℕ → ℝ} (hf : feasible h f) : f 0=1 := by
  obtain ⟨w,l,_,sum,_,rep⟩ := hf; simpa [sum.tsum_eq] using rep 0

private theorem detect {h : ℕ} {a : ℝ} (ap : 0 < a) (ao : a < 1) (hi : 1 - a ≤ (2 : ℝ) ^ h * a)
    {f g : ℕ → ℝ} (hf : feasible h f) (hg : feasible h g)
    (eq : ∀ k, a * f k + (1 - a) * f (2 * k) = a * g k + (1 - a) * g (2 * k)) : f = g := by
  let d := fun k : ℕ ↦ (k:ℝ)^h*(f k-g k)
  have lim : Tendsto d atTop (𝓝 0) := by
    simpa only [d,mul_sub,sub_zero] using (vanishes hf).sub (vanishes hg)
  have step (k : ℕ) : |d k| ≤ |d (2*k)| := by
    have id : (1-a)*d (2*k) = -((2:ℝ)^h*a)*d k := by
      dsimp [d]
      push_cast
      rw [mul_pow]
      nlinarith only [congrArg (fun x ↦ ((2:ℝ)^h*(k:ℝ)^h)*x) (eq k)]
    have norm := congrArg abs id
    simp only [abs_mul,abs_neg,abs_of_pos (sub_pos.mpr ao),abs_of_pos ap,abs_of_pos (by
        positivity : (0:ℝ)<2^h)] at norm
    apply (mul_le_mul_iff_right₀ (sub_pos.mpr ao)).1
    exact (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans_eq norm.symm
  funext k; rcases eq_or_ne k 0 with rfl|nz
  · rw [sameZero hf,sameZero hg]
  · have mono (i : ℕ) : |d k| ≤ |d (2^i*k)| := by
      induction i with
      | zero => simp
      | succ i ih => simpa [pow_succ,mul_left_comm,mul_comm,mul_assoc] using ih.trans (step (2^i*k))
    have bound (i : ℕ) : 2^i ≤ 2^i*k := by
      simpa using Nat.mul_le_mul_left (2^i) (Nat.one_le_iff_ne_zero.mpr nz)
    have grow : Tendsto (fun i : ℕ ↦ 2^i*k) atTop atTop :=
      tendsto_atTop_mono bound (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
    have z : |d k|≤0 := le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using (lim.comp
        grow).abs) (Eventually.of_forall mono)
    have zz := abs_nonpos_iff.mp z
    exact sub_eq_zero.mp ((mul_eq_zero.mp zz).resolve_left (pow_ne_zero _ (by exact_mod_cast nz)))

private def twins : ℕ → ℕ × ℕ
  | 0 => (2,1)
  | j+1 => (2*(twins j).2,2*(twins j).1)

private theorem lengths (j : ℕ) :
    0<(twins j).1 ∧ 0<(twins j).2 ∧ (twins j).1≤2*2^j ∧ (twins j).2≤2*2^j := by
  induction j with
  | zero => decide
  | succ j ih => simp only [twins,pow_succ]; omega

private theorem counter {h : ℕ} {a : ℝ} (ap : 0 < a) (ao : a < 1) (low : (2 : ℝ) ^ h * a < 1 - a) :
    ∃ f g,feasible h f ∧ feasible h g ∧ f≠g ∧
      ∀ k,a*f k+(1-a)*f (2*k)=a*g k+(1-a)*g (2*k) := by
  let r := a/(1-a)
  have rp : 0<r := div_pos ap (sub_pos.mpr ao)
  have mult : r*(2:ℝ)^h<1 := by
    dsimp [r]
    rw [div_mul_eq_mul_div]
    apply (div_lt_one (sub_pos.mpr ao)).2
    linarith only [low]
  have r1 : r<1 := (le_mul_of_one_le_right rp.le (one_le_pow₀ (by norm_num :
      (1:ℝ)≤2))).trans_lt mult
  have scale : (1-a)*r=a := mul_div_cancel₀ _ (sub_pos.mpr ao).ne'
  let w := fun j : ℕ ↦ (1-r)*r^j
  have wn (i : ℕ) : 0≤w i := mul_nonneg (sub_nonneg.mpr r1.le) (pow_nonneg rp.le _)
  have law : HasSum w 1 := by
    have e := (hasSum_geometric_of_lt_one rp.le r1).mul_left (1-r)
    simpa only [mul_inv_cancel₀ (sub_pos.mpr r1).ne'] using e
  let mix := fun (L : ℕ → ℕ) (k : ℕ) ↦ ∑' i,w i*hat (L i) k
  have sm (L : ℕ → ℕ) (k : ℕ) : Summable (fun i ↦ w i*hat (L i) k) :=
    law.summable.of_nonneg_of_le (fun i ↦ mul_nonneg (wn i) (hatRange ..).1)
      (fun i ↦ mul_le_of_le_one_right (wn i) (hatRange ..).2)
  have valid (L : ℕ → ℕ) (lim : ∀ i,0<L i ∧ L i≤2*2^i) : feasible h (mix L) := by
    refine ⟨w,L,fun i ↦ ⟨wn i,(lim i).1⟩,law,?_,fun _ ↦ rfl⟩
    have major := (summable_geometric_of_lt_one (mul_nonneg rp.le (by positivity))
        mult).mul_left ((1-r)*2^h)
    apply major.of_nonneg_of_le (fun i ↦ mul_nonneg (wn i) (by positivity))
    intro i; calc
      _ ≤ w i*(((2:ℝ)*2^i)^h) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (lim i).2) h) (wn i)
      _ = _ := by
        dsimp only [w]
        rw [mul_pow,mul_pow,←pow_mul,←pow_mul (2:ℝ) h i,Nat.mul_comm i h]
        ring
  let U := fun i ↦ (twins i).1; let V := fun i ↦ (twins i).2
  let F := mix U; let G := mix V
  have hF := valid U (fun i ↦ ⟨(lengths i).1,(lengths i).2.2.1⟩)
  have hG := valid V (fun i ↦ ⟨(lengths i).2.1,(lengths i).2.2.2⟩)
  have twice (l k : ℕ) : hat (2*l) (2*k)=hat l k := by
    dsimp only [hat]; push_cast; congr 2; ring
  have relay (L M : ℕ → ℕ) (sw : ∀ i,L (i+1)=2*M i) (k : ℕ) :
      mix L (2*k)=w 0*hat (L 0) (2*k)+r*mix M k := by
    rw [show mix L (2*k)=_ from (sm L (2*k)).tsum_eq_zero_add]
    dsimp only [mix]; rw [←tsum_mul_left]; congr 1; apply tsum_congr; intro i
    rw [sw,twice]; dsimp [w]; rw [pow_succ]; ring
  have near (l : ℕ) (hi : 2≤l) : 2*hat l 1-hat l 2=1 := by
    have z : (2:ℝ)≤l := by exact_mod_cast hi
    have p : (0:ℝ)<l := by linarith
    simp only [hat,Nat.cast_one,Nat.cast_ofNat]
    rw [max_eq_right (sub_nonneg.mpr ((div_le_one p).2 (by linarith))),max_eq_right
        (sub_nonneg.mpr ((div_le_one p).2 z))]
    ring
  have diff : F≠G := by
    intro eq
    have term (j : ℕ) : w j*(2*hat (U j) 1-hat (U j) 2-(2*hat (V j) 1-hat (V j) 2)) =
        if j=0 then w 0 else 0 := by
      cases j with
      | zero => norm_num [U,V,twins,hat]
      | succ j =>
        have ⟨u,v,_,_⟩ := lengths j
        have left : 2 ≤ U (j+1) := by change 2 ≤ 2*(twins j).2; omega
        have right : 2 ≤ V (j+1) := by change 2 ≤ 2*(twins j).1; omega
        rw [near _ left,near _ right]
        simp
    have packing := (((sm U 1).hasSum.mul_left 2).sub (sm U 2).hasSum).sub (((sm V
        1).hasSum.mul_left 2).sub (sm V 2).hasSum)
    have e := packing.congr_fun (g := fun j ↦ if j=0 then w 0 else 0) (fun j ↦ by
      rw [←term j]; ring)
    have v := e.unique (hasSum_ite_eq 0 (w 0))
    change 2*F 1-F 2-(2*G 1-G 2)=w 0 at v
    rw [eq,sub_self] at v; exact (sub_pos.mpr r1).ne' (by simpa [w] using v.symm)
  refine ⟨F,G,hF,hG,diff,?_⟩; intro k
  rcases eq_or_ne k 0 with rfl|nk
  · change a*F 0+(1-a)*F 0=a*G 0+(1-a)*G 0
    rw [show F 0=1 from sameZero hF,show G 0=1 from sameZero hG]
  · have drop (l : ℕ) (lp : 0<l) (lim : l≤2) : hat l (2*k)=0 := by
      apply max_eq_left
      apply sub_nonpos.mpr
      apply (one_le_div (by exact_mod_cast lp : (0:ℝ)<l)).2
      exact_mod_cast (show l≤2*k by omega)
    have f := relay U V (fun _ ↦ rfl) k; have g := relay V U (fun _ ↦ rfl) k
    change F (2*k)=w 0*hat 2 (2*k)+r*G k at f
    change G (2*k)=w 0*hat 1 (2*k)+r*F k at g
    rw [drop _ (by decide : 0<2) (by decide : 2≤2),mul_zero,zero_add] at f
    rw [drop _ (by decide : 0<1) (by decide : 1≤2),mul_zero,zero_add] at g
    change F (2*k)=r*G k at f; change G (2*k)=r*F k at g
    rw [f,g,←mul_assoc,←mul_assoc,scale]; ring

/-- **A length moment determines the sharp reporting threshold for a hidden inspection side.**
Let $h\in\mathbb N$ and $0<q<1/2$. Let $f$ and $g$ be one-sided tails satisfying `feasible h`.
Choose a uniform slot in the interval. Conditional on each length and inspected slot, report
the larger of the elapsed and remaining slot counts with probability $q$, and otherwise the
smaller, without saying which. The report is at least
$k$ with probability $2qf(k)+(1-2q)f(2k)$ under $f$, and likewise under $g$. For all such $f$
and $g$, equality of these report tails for every $k\in\mathbb N$ forces $f=g$ if and only if
$1\le 2q(1+2^h)$. So below this cutoff some two such tails $f\ne g$ have equal report tails.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan discusses sampling with finite uniform seeds. The near/far
observation formula and moment-dependent sharp identifiability threshold are local. -/
-- Below the cutoff, the ambiguous pair built in the proof uses unbounded lengths.
theorem threshold (h : ℕ) (q : ℝ) (pos : 0 < q) (minority : q < 1 / 2) :
    (∀ f g : ℕ → ℝ,feasible h f → feasible h g →
      (∀ k,2*q*f k+(1-2*q)*f (2*k)=2*q*g k+(1-2*q)*g (2*k)) → f=g) ↔
      1≤2*q*(1+(2:ℝ)^h) := by
  have ap : 0<2*q := by positivity
  have ao : 2*q<1 := by linarith
  constructor
  · intro unique; by_contra! small
    obtain ⟨f,g,hf,hg,ne,eq⟩ := counter ap ao (show (2:ℝ)^h*(2*q)<1-2*q by linarith only [small])
    exact ne (unique _ _ hf hg eq)
  · intro big f g hf hg eq; exact detect ap ao (by linarith only [big]) hf hg eq

end MathlibExt.Probability.NearFarInspectionThreshold
