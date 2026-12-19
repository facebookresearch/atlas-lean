/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Real Finset

private lemma splitDraw {X : Type*} [Fintype X] (p : X → ℝ) {n : ℕ} (j : Fin (n + 1))
    (F : X → (Fin n → X) → ℝ) :
    (∑ c : Fin (n+1) → X, (∏ k, p (c k))*F (c j) (fun k => c (j.succAbove k))) =
      ∑ x, p x*∑ c : Fin n → X, (∏ k, p (c k))*F x c := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => X) j),Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _; rw [mul_sum]; apply sum_congr rfl; intro c _
  simp only [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  rw [Fin.prod_univ_succAbove _ j]; simp [mul_assoc]

private lemma biasedLog {X : Type*} [Fintype X] (p u : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hu : ∀ x, 0 < u x) (pn : ∑ x, p x = 1) (un : ∑ x, p x * u x = 1) (n : ℕ) :
    let N := (n:ℝ)+1
    let S := fun c : Fin (n+1) → X => ∑ i, u (c i)
    (∑ c, (∏ i, p (c i))*(S c/N*log (S c/N))) ≤ ∑ x, p x*u x*log (1+u x/N) := by
  intro N S
  let w := fun {k : ℕ} (c : Fin k → X) => ∏ i, p (c i)
  have norm k : (∑ c : Fin k → X, w c)=1 := by
    dsimp only [w]; rw [← Fintype.prod_sum (fun (_ : Fin k) x => p x)]; simp [pn]
  have w0 {k} (c : Fin k → X) : 0≤w c := prod_nonneg fun i _ => hp _
  have mean {k} (j : Fin k) : (∑ c : Fin k → X, w c*u (c j)) = 1 := by
    cases k with
    | zero => exact Fin.elim0 j
    | succ k =>
      have e := splitDraw p j (fun x _ => u x)
      simp only [← sum_mul,show ∑ c : Fin k → X, (∏ i, p (c i))=1 from norm _,one_mul,un] at e
      exact e
  let rest := fun c : Fin n → X => ∑ i, u (c i)
  have er : (∑ c, w c*rest c) = n := by
    dsimp only [rest]; simp_rw [mul_sum]; rw [sum_comm]; simp [mean]
  have N0 : 0<N := by dsimp [N]; positivity
  have avg (x) : (∑ c : Fin n → X, w c*log ((u x+rest c)/N)) ≤ log (1+u x/N) := by
    have pos c : 0 < (u x+rest c)/N := div_pos (add_pos_of_pos_of_nonneg (hu x)
      (sum_nonneg fun i _ => (hu _).le)) N0
    have j := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ)
      (w := fun c : Fin n → X => w c)
      (p := fun c => (u x+rest c)/N) (fun c _ => w0 c) (norm n) (fun c _ => pos c)
    simp only [smul_eq_mul,mul_div_assoc',← sum_div,mul_add,sum_add_distrib,← sum_mul,
      norm,one_mul,er] at j
    apply j.trans
    apply log_le_log (div_pos (add_pos_of_pos_of_nonneg (hu x) (Nat.cast_nonneg n)) N0)
    rw [add_div]; dsimp only [N]
    have k : (n:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  let rhs := ∑ x, p x*u x*log (1+u x/N)
  have single (j : Fin (n + 1)) : (∑ c, w c*(u (c j)*log (S c/N))) ≤ rhs := by
    have e := splitDraw p j (fun x c => u x*log ((u x+rest c)/N))
    change (∑ c, w c*(u (c j)*log ((u (c j)+∑ i, u (c (j.succAbove i)))/N))) = _ at e
    have de (c : Fin (n+1) → X) : u (c j)+∑ i, u (c (j.succAbove i)) = S c :=
      (Fin.sum_univ_succAbove (fun i => u (c i)) j).symm
    simp_rw [de] at e
    change (∑ c, w c*(u (c j)*log (S c/N))) = _ at e; rw [e]; apply sum_le_sum; intro x _
    change p x*(∑ c : Fin n → X, w c*(u x*log ((u x+rest c)/N))) ≤ _
    simp_rw [mul_left_comm (w _) (u x),← mul_sum]; rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (avg x) (mul_nonneg (hp _) (hu _).le)
  have sum := sum_le_sum (s := univ) fun j _ => single j
  rw [sum_comm] at sum; simp_rw [← mul_sum,← sum_mul] at sum
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at sum
  change (∑ c, w c*(S c*log (S c/N))) ≤ N*rhs at sum
  change (∑ c, w c*(S c/N*log (S c/N))) ≤ rhs
  simp_rw [div_mul_eq_mul_div,mul_div_assoc',← sum_div]
  exact (div_le_iff₀ N0).mpr (by simpa [mul_comm N] using sum)

/-- **Fractional-order soft covering for a finite random codebook.**
Fix a law $p$ on a finite nonempty input alphabet and strictly positive channel rows $W_x$
on a finite nonempty output alphabet. Draw $N\ge1$ inputs independently from $p$ and average
their output rows to obtain $Q_C$. With $q=\sum_x p_x W_x$ and $0<t\le1$, the expected KL
divergence $E D(Q_C\Vert q)$ is at most $\log(1+M_t/N^t)/t$, where
$M_t=\sum_{x,y}p_xW_x(y)(W_x(y)/q_y)^t$. Thus any Rényi order $1+t$ up to two can be used;
the estimate is for the sampled codebook itself, not just an existential construction.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §25.4, Theorem 25.9, (25.27), pp. 504–505, for positive finite rows.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fractional_output_soft_covering {X Y : Type*} [Fintype X]
    [Fintype Y] (p : X → ℝ) (W : X → Y → ℝ) (hp : ∀ x, 0 ≤ p x)
    (pn : ∑ x, p x = 1) (hw : ∀ x y, 0 < W x y) (wn : ∀ x, ∑ y, W x y = 1)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    let N := (n:ℝ)+1
    let q := fun y => ∑ x, p x*W x y
    let r := fun x y => W x y/q y
    let C := fun (c : Fin (n+1) → X) y => (∑ j, W (c j) y)/N
    let M := ∑ x, ∑ y, p x*W x y*(r x y)^t
    (∑ c, (∏ i, p (c i))*∑ y, C c y*log (C c y/q y)) ≤ log (1+M/N^t)/t := by
  classical
  intro N q r C M
  have n0 : 0<N := by dsimp [N]; positivity
  have ex : ∃ x, 0<p x := by by_contra! h; have := sum_nonpos (s := univ) fun x _ => h x; linarith
  obtain ⟨i,hi⟩ := ex
  have q0 y : 0<q y := sum_pos' (fun x _ => mul_nonneg (hp _) (hw _ _).le)
    ⟨i,mem_univ _,mul_pos hi (hw _ _)⟩
  have r0 x y : 0<r x y := div_pos (hw _ _) (q0 _)
  have norm y : ∑ x, p x*r x y=1 := by
    dsimp only [r]; simp_rw [mul_div_assoc',← sum_div]; exact div_self (q0 y).ne'
  let L := fun (c : Fin (n+1) → X) y => (∑ j, r (c j) y)/N
  have den c y : C c y=q y*L c y := by
    dsimp only [C,L,r]; rw [← sum_div]; field_simp [(q0 y).ne',n0.ne']
  let g := fun x y => 1+(r x y/N)^t
  have g0 x y : 0<g x y := add_pos_of_pos_of_nonneg one_pos (rpow_nonneg (div_pos (r0 _ _) n0).le _)
  have point x y : t*log (1+r x y/N) ≤ log (g x y) := by
    have a0 := add_pos one_pos (div_pos (r0 x y) n0)
    rw [← log_rpow a0]; apply log_le_log (rpow_pos_of_pos a0 _)
    simpa [g] using rpow_add_le_add_rpow (by norm_num : (0:ℝ)≤1) (div_pos (r0 _ _) n0).le ht.le ht1
  have Jensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := univ)
    (w := fun z : X × Y => p z.1*W z.1 z.2) (p := fun z => g z.1 z.2)
    (fun z _ => mul_nonneg (hp _) (hw _ _).le)
    (by rw [Fintype.sum_prod_type]; simp [← mul_sum,wn,pn])
    (fun z _ => g0 _ _)
  simp only [smul_eq_mul,Fintype.sum_prod_type] at Jensen
  have mg : (∑ x, ∑ y, p x*W x y*g x y)=1+M/N^t := by
    dsimp only [g]
    simp only [div_rpow (r0 _ _).le n0.le,mul_add,mul_one,mul_div_assoc',sum_add_distrib,
      ← sum_div,← mul_sum,wn,pn]; dsimp [M]
  rw [mg] at Jensen
  let T := ∑ x, ∑ y, p x*W x y*log (1+r x y/N)
  have jt : t*T ≤ log (1+M/N^t) := by
    apply le_trans _ Jensen; dsimp only [T]; simp_rw [mul_sum]
    apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
    calc _ = (p x*W x y)*(t*log (1+r x y/N)) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (point _ _) (mul_nonneg (hp _) (hw _ _).le)
  refine le_trans ?_ ((le_div_iff₀ ht).mpr (by linarith only [jt] : T*t ≤ _))
  simp_rw [mul_sum]; rw [sum_comm]; dsimp only [T]
  rw [sum_comm (f := fun x y => p x*W x y*log (1+r x y/N))]
  apply sum_le_sum; intro y _
  have bound := biasedLog p (fun x => r x y) hp (fun x => r0 x y) pn (norm y) n
  have eq c : (∏ i, p (c i))*(C c y*log (C c y/q y)) =
      q y*((∏ i, p (c i))*(L c y*log (L c y))) := by
    rw [den,mul_div_cancel_left₀ _ (q0 y).ne']; ring
  simp_rw [eq,← mul_sum]; apply le_trans (mul_le_mul_of_nonneg_left bound (q0 y).le)
  rw [mul_sum]; apply sum_le_sum
  intro x _; apply le_of_eq; dsimp only [r]; field_simp [(q0 y).ne']; ring

end InformationTheory
