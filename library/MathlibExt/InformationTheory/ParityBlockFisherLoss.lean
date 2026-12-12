/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Fisher information per trial decreases with parity block length.**
Only the parity of a block of independent Bernoulli trials is retained. At an interior
bias $p$, put $z=(1-2p)^2$. For a block of size $n+1$, the retained fraction of the full
block information is $(n+1)z^n/(1+z+\cdots+z^n)$. Off the fair bias this falls strictly
at every increment in block size. At the fair bias one trial retains everything, but
every longer parity block is locally uninformative.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §2.6.2, pp. 38–39 (Fisher information of a parametrized law).
Proved here: the parity-output information fraction and its dependence on block length.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem parity_block_fisher_loss (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    let Q := fun n (x : ℝ) => Nat.rec 0 (fun _ u => u*(1-x)+(1-u)*x) n
    let z := (1-2*p)^2
    let R := fun n : ℕ => ((n+1:ℕ):ℝ)*z^n / (∑ j ∈ range (n+1), z^j)
    (∀ n x, Q n x=(1-(1-2*x)^n)/2) ∧ (∀ n : ℕ,
      (deriv (Q (n+1)) p)^2/(Q (n+1) p*(1-Q (n+1) p)) = ((n+1:ℕ):ℝ)/(p*(1-p))*R n) ∧
      R 0=1 ∧ (∀ n, R (n+1) ≤ R n ∧ (R (n+1)<R n ↔ p≠1/2 ∨ n=0)) := by
  intro Q z R
  have form (n : ℕ) (x : ℝ) : Q n x=(1-(1-2*x)^n)/2 := by
    induction n with
    | zero => dsimp [Q]; ring
    | succ n ih => change Q n x*(1-x)+(1-Q n x)*x=_; rw [ih,pow_succ]; ring
  have zn : 0 ≤ z := sq_nonneg _
  have zl : z < 1 := by dsimp [z]; nlinarith only [mul_pos hp.1 (sub_pos.mpr hp.2)]
  let S := fun n : ℕ => ∑ j ∈ range (n+1),z^j
  have sum_pos (n : ℕ) : 0 < S n := sum_pos' (fun j _ => pow_nonneg zn j)
    ⟨0,mem_range.mpr (by omega),by simp⟩
  have next (n : ℕ) : S (n+1)=1+z*S n := by
    dsimp only [S]; rw [sum_range_succ',mul_sum]; simp [pow_succ,mul_comm,add_comm]
  refine ⟨form,?_,by simp [R],?_⟩
  · intro n; have eq : Q (n+1) = fun x : ℝ => (1-(1-2*x)^(n+1))/2 := funext (fun x => form (n+1) x)
    have derivative : HasDerivAt (Q (n+1)) (((n+1:ℕ):ℝ)*(1-2*p)^n) p := by
      rw [eq]; convert ((hasDerivAt_const p (1:ℝ)).sub
        (((hasDerivAt_const p (1:ℝ)).sub ((hasDerivAt_id p).const_mul 2)).pow (n+1))).div_const 2
        using 1
      · rfl
      · simp
    rw [derivative.deriv,form (n+1) p]; dsimp only [R]
    have g := geom_sum_mul z (n+1)
    have den : 0 < 1-z^(n+1) := sub_pos.mpr (pow_lt_one₀ zn zl (by omega))
    have sq (k : ℕ) : ((1-2*p)^k)^2=z^k := by dsimp [z]; rw [←pow_mul,←pow_mul,Nat.mul_comm]
    have pp : 0 < p*(1-p) := mul_pos hp.1 (sub_pos.mpr hp.2)
    have d : (1-(1-2*p)^(n+1))/2*(1-(1-(1-2*p)^(n+1))/2)=(1-z^(n+1))/4 := by
      linarith only [sq (n+1)]
    rw [d,mul_pow,sq n]; change _ = _ * (_/S n)
    have g' : 1-z^(n+1)=4*(p*(1-p))*S n := by
      change S n*(z-1)=_ at g; dsimp only [z] at g; linarith only [g]
    rw [g']; field_simp [pp.ne',(sum_pos n).ne']
  · intro n
    have bound : S n ≤ (n+1:ℕ) := calc
      _ ≤ ∑ _j ∈ range (n+1),(1:ℝ) := sum_le_sum fun j _ => pow_le_one₀ zn zl.le
      _ = _ := by simp
    have strict : z*S n < (n+1:ℕ) := (mul_lt_of_lt_one_left (sum_pos n) zl).trans_le bound
    have gap : ((n+1:ℕ):ℝ)*S (n+1)-((n+2:ℕ):ℝ)*z*S n = (n+1:ℕ)-z*S n := by
      rw [next]; push_cast; ring
    have ge (a : ℝ) (hn : 0 ≤ a) : 0 ≤ a*((n+1:ℕ)-z*S n) := mul_nonneg hn (sub_nonneg.mpr strict.le)
    have sign : R (n+1) < R n ↔ 0 < z^n := by
      dsimp only [R]; change _/S (n+1) < _/S n ↔ _
      rw [div_lt_div_iff₀ (sum_pos _) (sum_pos _),pow_succ]; constructor
      · intro lt; by_contra h
        have e := le_antisymm (le_of_not_gt h) (pow_nonneg zn n); rw [e] at lt; linarith
      · intro pos; have h := mul_pos pos (sub_pos.mpr strict); rw [←gap] at h; nlinarith only [h]
    have le : R (n+1) ≤ R n := by
      dsimp only [R]; change _/S (n+1) ≤ _/S n
      rw [div_le_div_iff₀ (sum_pos _) (sum_pos _),pow_succ]
      have h := ge _ (pow_nonneg zn n); rw [←gap] at h; nlinarith only [h]
    refine ⟨le,sign.trans ?_⟩; by_cases h : p=1/2
    · subst p; have zero : z=0 := by norm_num [z]
      rw [zero]; cases n <;> simp
    · have zp : 0 < z := sq_pos_of_ne_zero (by intro e; apply h; linarith)
      exact ⟨fun _ => Or.inl h,fun _ => pow_pos zp _⟩

end InformationTheory
