/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace InformationTheory

open Real Filter

private lemma geomEntropyCore (a : ℝ) (ha : 0 < a) (la : a < 1) (p : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (pn : HasSum p 1) (mean : HasSum (fun i : ℕ => i*p i) ((1-a)/a)) :
    let q := fun i : ℕ => a*(1-a)^i
    Summable (fun i => negMulLog (p i)) ∧ (∑' i,negMulLog (p i)) ≤ binEntropy a/a ∧
      ((∑' i,negMulLog (p i)) = binEntropy a/a ↔ p=q) := by
  intro q
  have rt := sub_pos.mpr la
  have qp i : 0<q i := mul_pos ha (pow_pos rt i)
  have qn : HasSum q 1 := by
    simpa [q,mul_inv_cancel₀ ha.ne'] using
      (hasSum_geometric_of_lt_one rt.le (by linarith : 1-a<1)).mul_left a
  let cross := fun i => -p i*log (q i)
  have cx : HasSum cross (binEntropy a/a) := by
    have z := (pn.mul_right (-log a)).add (mean.mul_right (-log (1-a)))
    convert z using 1
    · funext i; dsimp [cross,q];rw [log_mul ha.ne' (pow_ne_zero _ rt.ne'),log_pow];ring
    · rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub];simp only [negMulLog_def];field_simp
  let g := fun i => q i - p i + cross i - negMulLog (p i)
  have gap i : 0≤g i ∧ (g i=0 ↔ p i=q i) := by
    let u := p i/q i
    have u0 : 0≤u := div_nonneg (hp i) (qp _).le
    have pu : q i*u=p i := by dsimp [u];field_simp [(qp i).ne']
    have eq : g i=q i*(u*log u-(u-1)) := by
      rcases (hp i).eq_or_lt with e|e
      · simp [g,u,cross,← e]
      · have L : log u=log (p i)-log (q i) := log_div e.ne' (qp i).ne'
        rw [L];dsimp only [g,cross,negMulLog]
        nlinarith [congrArg (fun t => t*(log (p i)-log (q i))) pu]
    rw [eq];refine ⟨mul_nonneg (qp i).le (sub_nonneg.mpr (self_sub_one_le_mul_log u0)),?_⟩
    constructor
    · intro e;by_contra ne;have u1 : u≠1 := by intro v;rw [v,mul_one] at pu;exact ne pu.symm
      exact (mul_pos (qp i) (sub_pos.mpr (self_sub_one_lt_mul_log u0 u1))).ne' e
    · intro e;have u1 : u=1 := by simp [u,e,(qp i).ne']
      simp [u1]
  have total := (qn.sub pn).add cx
  have non i : 0 ≤ negMulLog (p i) :=
    negMulLog_nonneg (hp i) (pn.tsum_eq ▸ pn.summable.le_tsum i (fun i _ => hp i))
  have ent : Summable (fun i => negMulLog (p i)) :=
    total.summable.of_nonneg_of_le non (fun i => by have := (gap i).1;dsimp [g] at this;linarith)
  have z : HasSum g (1-1+binEntropy a/a-(∑' i,negMulLog (p i))) := total.sub ent.hasSum
  have nn : 0≤∑' i,g i := tsum_nonneg (fun i => (gap i).1)
  rw [z.tsum_eq] at nn;refine ⟨ent,by linarith,?_⟩;constructor
  · intro he;funext i;apply (gap i).2.mp;have le := z.summable.le_tsum i (fun k _ => (gap k).1)
    rw [z.tsum_eq,he] at le;linarith [(gap i).1]
  · intro he;have e : g=0 := funext fun i => (gap i).2.mpr (congrFun he i)
    have v := z.tsum_eq;rw [e] at v;simp at v;linarith

/-- **The geometric law uniquely maximizes entropy at a fixed positive-integer mean.**
Let $p_i$ be the mass at $i+1$, $i\ge0$, of a probability law with finite mean $m$. Then
$m\ge1$ and its Shannon entropy converges and is at most $m h(1/m)$ in nats, where $h$ is
binary entropy. Equality holds exactly when $p_i=m^{-1}(1-m^{-1})^i$. This geometric mass
vector itself has mean $m$; for $m=1$ it is the point mass at the first integer.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part I, Exercise I.4, p. 175, asks for the entropy bound, which makes the
entropy finite, and the unique geometric maximizer for positive-integer-valued laws with finite
mean. Example 1.2, p. 10 (not read; unverified), of the same book gives the geometric law
$P(i)=s(1-s)^i$ on $\{0,1,\dots\}$ and its mean $(1-s)/s$. Derived here: the reindexing of
Exercise I.4 to zero-based indices and the description of the $m=1$ maximizer as the point mass
at the first integer.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem geometric_fixed_mean_entropy (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (mass : HasSum p 1)
    (m : ℝ) (mean : HasSum (fun i : ℕ => ((i : ℝ) + 1)*p i) m) :
    let a := 1/m
    let q := fun i : ℕ => a * (1-a)^i
    1 ≤ m ∧ HasSum q 1 ∧ HasSum (fun i : ℕ => ((i:ℝ)+1)*q i) m ∧
      Summable (fun i => negMulLog (p i)) ∧ (∑' i, negMulLog (p i)) ≤ m*binEntropy a ∧
        ((∑' i,negMulLog (p i)) = m*binEntropy a ↔ p=q) := by
  intro a q
  have z : HasSum (fun i : ℕ => (i:ℝ)*p i) (m-1) := by
    convert mean.sub mass using 1;funext i;ring
  have lb : 0≤∑' (i:ℕ),(i:ℝ)*p i :=
    tsum_nonneg (fun i : ℕ => mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (hp i))
  rw [z.tsum_eq] at lb;have hm : 1≤m := by linarith
  rcases hm.eq_or_lt with he|lt
  · subst m;have all (i : ℕ) : (i:ℝ)*p i=0 := by
      have h := z.summable.le_tsum i (fun j _ => mul_nonneg (Nat.cast_nonneg j) (hp j))
      rw [z.tsum_eq] at h;linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (hp i)]
    have tail i : p (i+1)=0 := (mul_eq_zero.mp (all (i+1))).resolve_left (by positivity)
    have val : p 0=1 := by
      have h := mass.tsum_eq;rw [mass.summable.tsum_eq_zero_add] at h
      simpa [tail] using h
    have pq : p=q := by funext i;cases i <;> simp [a,q,val,tail]
    have ent : (fun i => negMulLog (p i))=0 := by funext i;cases i <;> simp [val,tail]
    rw [← pq,ent]
    simpa [mass,mean,a] using
      (show Summable (0 : ℕ → ℝ) ∧ tsum (0 : ℕ → ℝ) ≤ 0 ∧ tsum (0 : ℕ → ℝ) = 0 from
        ⟨summable_zero,tsum_zero.le,tsum_zero⟩)
  · have mp : 0<m := by linarith
    have ap : 0<a := one_div_pos.mpr mp
    have a1 : a<1 := (div_lt_one mp).mpr lt
    have r0 := sub_pos.mpr a1
    have r1 : 1-a<1 := by linarith
    have qmass := (hasSum_geometric_of_lt_one r0.le r1).mul_left a
    have qn : HasSum q 1 := by simpa [q,mul_inv_cancel₀ ap.ne'] using qmass
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one
      (show ‖1-a‖<1 by rwa [Real.norm_eq_abs,abs_of_pos r0])).mul_left a
    have qm : HasSum (fun i : ℕ => ((i:ℝ)+1)*q i) m := by
      convert h.add qn using 1
      · funext i;dsimp [q];ring
      · dsimp [a];field_simp;ring
    have mean' : m-1=(1-a)/a := by dsimp [a];field_simp
    have H := geomEntropyCore a ap a1 p hp mass (mean' ▸ z)
    have eq : binEntropy a/a=m*binEntropy a := by dsimp [a];field_simp
    rw [eq] at H;exact ⟨hm,qn,qm,H⟩

end InformationTheory
