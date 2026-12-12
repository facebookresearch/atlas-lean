/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real Filter
open scoped Topology

/-- **Sharp residual-entropy asymptotics for repeated asymmetric erasures.**
Let a hidden bit be zero with probability $p$ and one with probability $1-p$, where
$0<p<1$. Conditional on this bit, transmissions are independent, and each reveals it or
erases it. The conditional erasure probabilities are $a$ given zero and $b$ given one,
with $0<a<b<1$.
Only an all-erasure transcript has positive posterior entropy. For $n$ transmissions put
$A=pa^n$, $B=(1-p)b^n$. After division by $A$, conditional entropy in nats differs from
$n\log(b/a)+\log((1-p)/p)+1$ by a nonnegative error at most $A/B$. Thus the rarer
erasure branch controls the exponential factor, and the leading correction grows linearly
in the number of transmissions.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.13, p. 177 (information under erasure).
Proved here: the asymmetric-repeat residual entropy and its uniform remainder bound.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem persistent_erasure_ambiguity (p a b : ℝ) (hp : p ∈ Set.Ioo 0 1)
    (ha : 0 < a) (ab : a < b) (hb : b < 1) :
    let A := fun n : ℕ => p*a^n
    let B := fun n : ℕ => (1-p)*b^n
    let H := fun n => -(A n)*log (A n/(A n+B n))-(B n)*log (B n/(A n+B n))
    let E := fun n : ℕ => H n/A n-n*log (b/a)-log ((1-p)/p)-1
    (∀ n : ℕ,0≤E n ∧ E n ≤ p/(1-p)*(a/b)^n) ∧
      Tendsto E atTop (𝓝 0) ∧ Tendsto H atTop (𝓝 0) := by
  intro A B H E
  have bp := ha.trans ab; have q := sub_pos.mpr hp.2
  have ap n : 0<A n := mul_pos hp.1 (pow_pos ha n)
  have bp' n : 0<B n := mul_pos q (pow_pos bp n)
  have factor n : A n/B n=p/(1-p)*(a/b)^n := by dsimp [A,B]; rw [div_pow]; field_simp [q.ne',bp.ne']
  have logs n : log (B n/A n) = n*log (b/a)+log ((1-p)/p) := by
    dsimp only [A,B]; rw [log_div (mul_pos q (pow_pos bp n)).ne' (mul_pos hp.1 (pow_pos ha n)).ne',
      log_mul q.ne' (pow_pos bp n).ne',log_mul hp.1.ne' (pow_pos ha n).ne',log_pow,log_pow,
      log_div bp.ne' ha.ne',log_div q.ne' hp.1.ne']; ring
  have cert (n : ℕ) : 0≤E n ∧ E n ≤ p/(1-p)*(a/b)^n := by
    let x := A n/B n
    have xp : 0<x := div_pos (ap _) (bp' _); have plus : 0<1+x := by linarith
    have h₁ := log_le_sub_one_of_pos plus
    have h₂ := log_le_sub_one_of_pos (inv_pos.mpr plus)
    rw [log_inv] at h₂
    have ratio : H n/A n = log (B n/A n)+(1+1/x)*log (1+x) := by
      have s : A n+B n=B n*(1+x) := by dsimp [x]; field_simp [(bp' n).ne']; ring
      dsimp only [H]; rw [log_div (ap n).ne' (add_pos (ap n) (bp' n)).ne',
        log_div (bp' n).ne' (add_pos (ap n) (bp' n)).ne',log_div (bp' n).ne' (ap n).ne',s,
        log_mul (bp' n).ne' plus.ne']; dsimp only [x]; field_simp [(ap n).ne',(bp' n).ne']; ring
    dsimp only [E]; rw [ratio,logs]; rw [←factor]; change _ ∧ _ ≤ x
    have l : x ≤ (1+x)*log (1+x) := by
      have h := mul_le_mul_of_nonneg_right h₂ plus.le; rw [sub_mul,inv_mul_cancel₀ plus.ne'] at h
      linarith only [h]
    have u := mul_le_mul_of_nonneg_left h₁ plus.le
    constructor <;> field_simp [xp] <;> linarith only [l,u]
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos ha bp).le ((div_lt_one bp).mpr ab)
  have ez : Tendsto E atTop (𝓝 0) := squeeze_zero (fun n => (cert n).1) (fun n => (cert n).2)
    (by simpa using decay.const_mul (p/(1-p)))
  refine ⟨cert,ez,?_⟩
  have ent (n : ℕ) : H n = -(A n)*log (A n)-(B n)*log (B n)+(A n+B n)*log (A n+B n) := by
    dsimp only [H]; rw [log_div (ap n).ne' (add_pos (ap n) (bp' n)).ne',
      log_div (bp' n).ne' (add_pos (ap n) (bp' n)).ne']; ring
  have az : Tendsto A atTop (𝓝 0) := by simpa [A] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le (ab.trans hb)).const_mul p
  have bz : Tendsto B atTop (𝓝 0) := by simpa [B] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one bp.le hb).const_mul (1-p)
  have cont := Real.continuous_mul_log.continuousAt (x:=0)
  have term (f : ℕ → ℝ) (h : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun n => f n*log (f n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using cont.tendsto.comp h
  have sum : Tendsto (fun n => A n+B n) atTop (𝓝 0) := by simpa using az.add bz
  simp_rw [funext ent]; simpa [neg_mul] using ((term _ az).neg.sub (term _ bz)).add (term _ sum)

end InformationTheory
