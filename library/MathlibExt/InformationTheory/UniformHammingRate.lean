/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import MathlibExt.InformationTheory.FiniteRateDistortion
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import MathlibExt.InformationTheory.LogSum
import MathlibExt.Probability.ProbabilityMassFunction.Marginal
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real
open scoped NNReal ENNReal

/-- **Uniform finite sources have an explicit Hamming rate–distortion curve.**
For a uniform source on $m\ge2$ symbols and a positive probability-of-error budget $D$,
put $s=\min(D,1-1/m)$. The least mutual information of a reproduction on the same alphabet
is $\log m+(1-s)\log(1-s)+s\log(s/(m-1))$ nats, and this least value is attained. Above the
threshold, $D \ge 1-1/m$, the value is zero. Competitors may use any reproduction weights and
posterior rows whose mixture is the source, including zero weights or entries.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.6, displayed uniform-source formula, p. 546. The exercise
asks for the uniform memoryless source's piecewise rate–distortion function. The attained finite
posterior-law minimum in nats for positive budgets, including an explicit attaining
reconstruction, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_hamming_rate {X : Type*} [Fintype X]
    (card : 2 ≤ Fintype.card X) (D : ℝ) (dp : 0 < D) :
    let m : ℝ := Fintype.card X
    let s := min D (1 - 1 / m)
    let law := fun f : X → ℝ => (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1
    let info := fun (w : X → ℝ) (r : X → X → ℝ) => log m - ∑ y, w y * ∑ x, negMulLog (r y x)
    let err := fun (w : X → ℝ) (r : X → X → ℝ) => ∑ y, w y * (1 - r y y)
    let v := log m + (1 - s) * log (1 - s) + s * log (s / (m - 1))
    IsLeast {a | ∃ w r, law w ∧ (∀ y, law (r y)) ∧ (∀ x, ∑ y, w y * r y x = 1 / m) ∧
      err w r ≤ D ∧ a = info w r} v ∧ (1 - 1 / m ≤ D → v = 0) := by
  classical
  intro m s law info err v
  -- The attaining pair: uniform reconstruction weights, posterior rows `1 - s` on the matching
  -- symbol and `s / (m - 1)` on each other symbol.
  have m2 : (2:ℝ)≤m := by dsimp only [m]; exact_mod_cast card
  have m0 : 0<m := by linarith
  have t0 : 0<1-1/m := by rw [sub_pos,div_lt_one m0]; linarith
  have sp : 0<s := lt_min dp t0
  have ss : s≤1-1/m := min_le_right _ _
  have s1 : 0<1-s := by linarith [one_div_pos.mpr m0]
  have mm : m-1≠0 := by linarith
  let o := s/(m-1); have op : 0<o := div_pos sp (by linarith)
  let k := fun y x : X => if x=y then 1-s else o
  have count (x : X) (a b : ℝ) : (∑ j : X, if j=x then a else b) = a+(m-1)*b := by
    have e j : (if j=x then a else b)=(if j=x then a-b else 0)+b := by split <;> ring
    simp_rw [e,sum_add_distrib]; simp [m]; ring
  have on : (m-1)*o=s := by dsimp [o]; field_simp [mm]
  have kn y : law (k y) :=
    ⟨fun x => by dsimp [k]; split <;> first | exact s1.le | exact op.le,
      by dsimp [k]; rw [count,on]; ring⟩
  let u := fun _ : X => 1/m
  have un : law u := ⟨fun _ => (one_div_pos.mpr m0).le,by simp [u,m,m0.ne']⟩
  have col x : ∑ y,u y*k y x=1/m := by
    dsimp only [u,k]
    rw [← mul_sum]
    rw [show (∑ y : X, if x=y then 1-s else o) = ∑ y : X, if y=x then 1-s else o by
      apply sum_congr rfl; intro y _; by_cases h : x=y <;> simp [h,Ne.symm],count,on]; ring
  have ke : err u k=s := by
    dsimp only [err,k]
    simp only [ite_true,sub_sub_cancel,← sum_mul,un.2,one_mul]
  let A := log (1-s); let B := log o
  have cost y (r : X → ℝ) (rn : ∑ x,r x=1) : (∑ x,r x*log (k y x))=r y*A+(1-r y)*B := by
    have atom x : r x*log (k y x) = (if x=y then r y*(A-B) else 0)+r x*B := by
      by_cases h : x=y <;> simp [k,h,A,B]; ring
    simp_rw [atom,sum_add_distrib,← sum_mul,rn,one_mul]; simp; ring
  have H y (r : X → ℝ) (rl : law r) : (∑ x,negMulLog (r x)) ≤ -(r y*A+(1-r y)*B) := by
    have kp x : 0<k y x := by dsimp [k]; split <;> assumption
    have kl := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ r (k y)
      (fun x _ => (rl.1 x)) (fun x _ => kp x)
    have term x : r x*log (r x/k y x) = -negMulLog (r x)-r x*log (k y x) := by
      rcases (rl.1 x).eq_or_lt with h|h
      · simp [← h]
      · rw [log_div h.ne' (kp x).ne',negMulLog_def]; ring
    rw [rl.2,(kn y).2,div_one,log_one,mul_zero] at kl
    simp_rw [term,sum_sub_distrib,sum_neg_distrib,cost y r rl.2] at kl
    linarith
  have val : info u k=v := by
    have hh y : (∑ x,negMulLog (k y x)) = -((1-s)*A+s*B) := by
      simp only [negMulLog_def,neg_mul,sum_neg_distrib]; rw [cost y (k y) (kn y).2]; simp [k]
    dsimp only [info]; simp_rw [hh,← sum_mul,un.2,one_mul]; dsimp [v,A,B,o]; ring
  have slope : B≤A := log_le_log op (by
    dsimp [o]; apply (div_le_iff₀ (by linarith : 0<m-1)).mpr
    have sm := le_sub_iff_add_le.mp ss; field_simp at sm; nlinarith)
  have high (h : 1-1/m≤D) : s=1-1/m := min_eq_right h
  have equal (h : 1-1/m≤D) : o=1-s := by rw [high h]; dsimp [o]; rw [high h]; field_simp [mm]; ring
  refine ⟨⟨⟨u,k,un,kn,col,ke.trans_le (min_le_left _ _),val.symm⟩,?_⟩,?_⟩
  · rintro _ ⟨w,r,wl,rl,_,feas,rfl⟩
    have le := sum_le_sum (s := univ) fun y _ =>
      mul_le_mul_of_nonneg_left (H y (r y) (rl y)) (wl.1 y)
    have iden : (∑ y,w y*(-(r y y*A+(1-r y y)*B))) = -A+(err w r)*(A-B) := by
      have atom y : w y*(-(r y y*A+(1-r y y)*B))=w y*(-A)+(w y*(1-r y y))*(A-B) := by ring
      simp_rw [atom,sum_add_distrib,← sum_mul,wl.2,one_mul]; rfl
    rw [iden] at le; change log m+(1-s)*A+s*B ≤ log m-_; rcases le_total D (1-1/m) with h|h
    · have h' : err w r≤s := by rw [show s=D from min_eq_left h]; exact feas
      nlinarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr slope)]
    · have same : B=A := congrArg log (equal h); rw [same] at le ⊢; linarith
  · intro h
    change log m+(1-s)*A+s*B=0
    rw [show B=A from congrArg log (equal h)]
    dsimp [A]
    rw [high h,sub_sub_cancel,one_div,log_inv]
    ring

private lemma joint_apply {X : Type*} (p : PMF X) (W : X → PMF X) (x y : X) :
    (p.bind fun x ↦ (W x).map (Prod.mk x)) (x, y) = p x * W x y := by
  classical
  rw [PMF.bind_apply, tsum_eq_single x]
  · congr 1
    rw [PMF.map_apply, tsum_eq_single y]
    · simp
    · intro z hz
      simp [Ne.symm hz]
  · intro a ha
    simp [PMF.map_apply, Ne.symm ha]

private lemma joint_fst {X : Type*} (p : PMF X) (W : X → PMF X) :
    (p.bind fun x ↦ (W x).map (Prod.mk x)).map Prod.fst = p := by
  rw [PMF.map_bind]
  calc
    (p.bind fun x => ((W x).map (Prod.mk x)).map Prod.fst) = p.bind PMF.pure := by
      congr 1
      funext x
      rw [PMF.map_comp]
      exact PMF.map_const _ _
    _ = p := PMF.bind_pure _

-- The joint law of a posterior description: information in nats and Hamming error.
private lemma bridge {X : Type*} [Fintype X] [Nonempty X] [DecidableEq X] (q : PMF (X × X))
    (w : X → ℝ) (r : X → X → ℝ) (rs : ∀ y, ∑ x, r y x = 1)
    (hq : ∀ x y, (q (x, y)).toReal = w y * r y x)
    (hX : ∀ x, ((q.map Prod.fst) x).toReal = 1 / (Fintype.card X : ℝ)) :
    finiteMutualInformation q * log 2 =
        log (Fintype.card X : ℝ) - ∑ y, w y * ∑ x, negMulLog (r y x) ∧
      distortionMean (fun x y : X => if x = y then (0 : ℝ≥0) else 1) q =
        ∑ y, w y * (1 - r y y) := by
  have hY (y : X) : ((q.map Prod.snd) y).toReal = w y := by
    rw [PMF.toReal_map_snd_apply]; simp_rw [hq, ← mul_sum, rs, mul_one]
  have e (s : PMF X) : shannonEntropy s * log 2 = ∑ a, negMulLog (s a).toReal := by
    rw [shannonEntropy, div_mul_cancel₀ _ (log_pos one_lt_two).ne']
  have e2 : shannonEntropy q * log 2 =
      ∑ y, negMulLog (w y) + ∑ y, w y * ∑ x, negMulLog (r y x) := by
    rw [shannonEntropy, div_mul_cancel₀ _ (log_pos one_lt_two).ne', Fintype.sum_prod_type,
      sum_comm]
    simp_rw [hq, negMulLog_mul, sum_add_distrib, ← sum_mul, rs, one_mul, ← mul_sum]
  constructor
  · rw [finiteMutualInformation_eq, add_sub_assoc, add_mul, sub_mul, e, e, e2]
    simp_rw [hX, hY]
    simp only [sum_const, card_univ, nsmul_eq_mul, negMulLog, one_div, log_inv]
    have : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
    ring
  · rw [distortionMean, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    have t (x : X) : (q (x, y)).toReal * ((if x = y then (0 : ℝ≥0) else 1 : ℝ≥0) : ℝ) =
        w y * r y x - (if x = y then w y * r y x else 0) := by
      rw [hq]; split_ifs <;> simp
    simp_rw [t, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, ← mul_sum, rs]; ring

/-- **The Hamming rate–distortion function of a uniform finite source.**
Let $X$ be a finite alphabet with $m \ge 2$ symbols, let $p$ be the uniform law on $X$ and let
$d(x,y)$ be $0$ if $x = y$ and $1$ otherwise. For a budget $D > 0$, put $s=\min(D,1-1/m)$. Then
`finiteRateDistortion p d D`, the infimum in bits of the mutual information over reconstruction
channels with expected distortion at most $D$, equals
$(\log m+(1-s)\log(1-s)+s\log(s/(m-1)))/\log 2$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.6, displayed uniform-source formula, p. 546. The
evaluation of this finite rate–distortion function for positive budgets is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_hamming_finiteRateDistortion {X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] (card : 2 ≤ Fintype.card X) (D : ℝ) (dp : 0 < D) :
    let m : ℝ := Fintype.card X
    let s := min D (1 - 1 / m)
    finiteRateDistortion (PMF.uniformFintype X) (fun x y : X => if x = y then (0 : ℝ≥0) else 1)
        D = ENNReal.ofReal ((log m + (1 - s) * log (1 - s) + s * log (s / (m - 1))) / log 2) := by
  intro m s
  obtain ⟨⟨mem, low⟩, -⟩ := uniform_hamming_rate card D dp
  have m0 : (0 : ℝ) < m := Nat.cast_pos.mpr Fintype.card_pos
  have l2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  set p := PMF.uniformFintype X
  have pm (x : X) : (p x).toReal = 1 / m := by
    simp [p, PMF.uniformFintype_apply, m]
  apply le_antisymm
  · obtain ⟨w, r, wl, rl, col, feas, hv⟩ := mem
    have Wsum (x : X) : ∑ y, ENNReal.ofReal (m * w y * r y x) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦
        mul_nonneg (mul_nonneg m0.le (wl.1 y)) ((rl y).1 x)]
      simp_rw [mul_assoc, ← mul_sum, col x]; rw [mul_one_div_cancel m0.ne', ENNReal.ofReal_one]
    let W (x : X) : PMF X := PMF.ofFintype (fun y ↦ ENNReal.ofReal (m * w y * r y x)) (Wsum x)
    let q := p.bind fun x ↦ (W x).map (Prod.mk x)
    have hq (x y : X) : (q (x, y)).toReal = w y * r y x := by
      rw [joint_apply, ENNReal.toReal_mul, pm]
      change 1 / m * (ENNReal.ofReal (m * w y * r y x)).toReal = _
      rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg m0.le (wl.1 y)) ((rl y).1 x))]
      field_simp
    have hX (x : X) : ((q.map Prod.fst) x).toReal = 1 / m := by rw [joint_fst, pm]
    obtain ⟨hI, hd⟩ := bridge q w r (fun y ↦ (rl y).2) hq hX
    refine iInf_le_of_le W (iInf_le_of_le (hd.trans_le feas) ?_)
    apply ENNReal.ofReal_le_ofReal
    rw [hv]; change finiteMutualInformation q ≤ _
    rw [le_div_iff₀ l2, hI]
  · refine le_iInf fun W ↦ le_iInf fun hD ↦ ?_
    let q := p.bind fun x ↦ (W x).map (Prod.mk x)
    let w (y : X) : ℝ := ∑ x, (q (x, y)).toReal
    let r (y x : X) : ℝ := if w y = 0 then 1 / m else (q (x, y)).toReal / w y
    have qn (x y : X) : 0 ≤ (q (x, y)).toReal := ENNReal.toReal_nonneg
    have wn (y : X) : 0 ≤ w y := sum_nonneg fun x _ ↦ qn x y
    have zero (x y : X) (h : w y = 0) : (q (x, y)).toReal = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun x _ ↦ qn x y)).mp h x (mem_univ x)
    have hq (x y : X) : (q (x, y)).toReal = w y * r y x := by
      by_cases h : w y = 0
      · rw [zero x y h, h, zero_mul]
      · simp only [r, h, ite_false]; field_simp
    have rn (y x : X) : 0 ≤ r y x := by
      by_cases h : w y = 0
      · simp only [r, h, ite_true]; positivity
      · simp only [r, h, ite_false]; exact div_nonneg (qn x y) (wn y)
    have rs (y : X) : ∑ x, r y x = 1 := by
      by_cases h : w y = 0
      · simp only [r, h, ite_true, sum_const, card_univ, nsmul_eq_mul]
        exact mul_one_div_cancel m0.ne'
      · simp only [r, h, ite_false, ← sum_div]; exact div_self h
    have hX (x : X) : ((q.map Prod.fst) x).toReal = 1 / m := by rw [joint_fst, pm]
    obtain ⟨hI, hd⟩ := bridge q w r rs hq hX
    have col (x : X) : ∑ y, w y * r y x = 1 / m := by
      simp_rw [← hq]; rw [← PMF.toReal_map_fst_apply, hX]
    have wsum : ∑ y, w y = 1 := by
      have := sum_congr rfl fun x (_ : x ∈ univ) ↦ col x
      rw [sum_comm] at this; simp_rw [← mul_sum, rs, mul_one] at this
      rw [this, sum_const, card_univ, nsmul_eq_mul]; exact mul_one_div_cancel m0.ne'
    have bound := low ⟨w, r, ⟨wn, wsum⟩, fun y ↦ ⟨rn y, rs y⟩, col, hd.symm.trans_le hD, rfl⟩
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ l2, hI]; exact bound

end InformationTheory
