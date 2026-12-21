/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Real Finset

private noncomputable def col {U : Type*} [Fintype U] (v : U → ℝ) :=
  (∑ u, negMulLog (v u)) - negMulLog (∑ u, v u)

private lemma col_scale {U : Type*} [Fintype U] (a : ℝ) (v : U → ℝ) :
    col (fun u => a*v u)=a*col v := by
  dsimp only [col];simp_rw [← mul_sum,negMulLog_mul,sum_add_distrib,← sum_mul,← mul_sum];ring

private noncomputable def cost {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (q : U → X → ℝ) (W : X → Y → ℝ) := ∑ y,col (fun u => ∑ x,q u x*W x y)

private lemma compareSlice {U X Y S : Type*} [Fintype U] [Fintype X] [Fintype Y] [Fintype S]
    (f : S → X) (W T : X → Y → ℝ) (a : U → S → ℝ) (an : ∀ u s, 0 ≤ a u s)
    (less : ∀ q : U → X → ℝ, (∀ u x,0≤q u x) → (∑ u,∑ x,q u x)=1 → cost q T≤cost q W) :
    cost a (fun s => T (f s)) ≤ cost a (fun s => W (f s)) := by
  classical
  let q := fun u x => ∑ s,if f s=x then a u s else 0
  have qp u x : 0≤q u x := sum_nonneg (fun s _ => by split <;> simp_all)
  have map (K : X → Y → ℝ) : cost q K=cost a (fun s => K (f s)) := by
    dsimp only [cost];apply sum_congr rfl;intro y _;congr 1;funext u
    dsimp [q];simp_rw [sum_mul];rw [sum_comm];simp [ite_mul]
  rw [← map T,← map W]
  let c := ∑ u,∑ x,q u x
  have cn : 0≤c := sum_nonneg fun u _ => sum_nonneg fun x _ => qp u x
  rcases cn.eq_or_lt with e|positive
  · have zero u x : q u x=0 := by
      have l := single_le_sum (s := univ) (fun x _ => qp u x) (mem_univ x)
      have k := single_le_sum (s := univ)
        (fun t _ => sum_nonneg (s := univ) (fun y _ => qp t y)) (mem_univ u)
      exact le_antisymm ((l.trans k).trans_eq e.symm) (qp u x)
    simp [cost,col,zero]
  · let q' := fun u x => q u x/c
    have norm : (∑ u,∑ x,q' u x)=1 := by dsimp [q'];simp_rw [← sum_div];exact div_self positive.ne'
    have sc (K : X → Y → ℝ) : cost q K=c*cost q' K := by
      have pt u x : q u x=c*q' u x := by dsimp [q'];field_simp
      dsimp only [cost];rw [mul_sum];apply sum_congr rfl;intro y _;rw [← col_scale];congr 1
      funext u;rw [mul_sum];apply sum_congr rfl;intro x _;rw [← mul_assoc,← pt]
    rw [sc T,sc W];exact mul_le_mul_of_nonneg_left
      (less q' (fun u x => div_nonneg (qp _ _) positive.le) norm) positive.le

private noncomputable def full {U S Y : Type*} [Fintype U] [Fintype S] [Fintype Y] (n : ℕ)
    (K : Fin n → S → Y → ℝ) (p : U → S → ℝ) := ∑ w : Fin n → Y,
      col (fun u => ∑ s,p u s * ∏ i,K i s (w i))

private lemma headSplit {U S Y : Type*} [Fintype U] [Fintype S] [Fintype Y] (n : ℕ)
    (K : Fin (n + 1) → S → Y → ℝ) (p : U → S → ℝ) : full (n + 1) K p =
      ∑ y,full n (fun i => K i.succ) (fun u s => p u s*K 0 s y) := by
  dsimp only [full];rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Y)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl;intro y _;apply sum_congr rfl;intro w _;congr 1;funext u
  apply sum_congr rfl;intro s _;rw [Fin.prod_univ_succ];simp [mul_assoc]

private lemma hybrid {U S X Y : Type*} [Fintype U] [Fintype S] [Fintype X] [Fintype Y]
    (n : ℕ) (f : Fin n → S → X) (W T : Fin n → X → Y → ℝ)
    (wn : ∀ i x y, 0 ≤ W i x y) (tn : ∀ i x y, 0 ≤ T i x y) (p : U → S → ℝ) (pn : ∀ u s, 0 ≤ p u s)
    (h : ∀ i, ∀ q : U → X → ℝ, (∀ u x, 0 ≤ q u x) → (∑ u, ∑ x, q u x) = 1 →
      cost q (T i) ≤ cost q (W i)) :
    full n (fun i s => T i (f i s)) p ≤ full n (fun i s => W i (f i s)) p := by
  induction n generalizing p with
  | zero => simp [full]
  | succ n ih =>
    rw [headSplit,headSplit]
    let K := fun (i : Fin n) s => W i.succ (f i.succ s)
    have swap (A : X → Y → ℝ) : (∑ y,full n K (fun u s => p u s*A (f 0 s) y))=
        ∑ w : Fin n → Y,cost (fun u s => p u s*∏ i,K i s (w i)) (fun s => A (f 0 s)) := by
      dsimp only [full,cost];rw [sum_comm];apply sum_congr rfl;intro w _
      apply sum_congr rfl;intro y _
      congr 1;funext u;apply sum_congr rfl;intro s _;ring
    refine (sum_le_sum (s := univ) (g := fun y => full n K (fun u s => p u s * T 0 (f 0 s) y))
      (fun y _ => ih (fun i => f i.succ) (fun i => W i.succ) (fun i => T i.succ)
        (fun i => wn i.succ) (fun i => tn i.succ) _ (fun u s => mul_nonneg (pn u s) (tn _ _ _))
        (fun i => h i.succ))).trans ?_
    change _ ≤ ∑ y,full n K (fun u s => p u s*W 0 (f 0 s) y)
    rw [swap,swap];apply sum_le_sum;intro w _;apply compareSlice (f 0) _ _ _ _ (h 0)
    intro u s;exact mul_nonneg (pn _ _) (prod_nonneg (fun i _ => wn _ _ _))

/-- **Less-noisy edge observations increase information even after conditioning.**
Let finitely many vertices carry arbitrarily dependent finite-alphabet labels. At each listed
edge observe its endpoint pair through one of two finite channels. Outputs are independent
given all vertex labels. For every joint law of an auxiliary target and one endpoint pair,
assume the second channel gives at least the mutual information of the first. Then it also
gives at least as much information about the target from the full transcript, conditionally on
any finite side observation jointly distributed with the labels and target. The result includes
coordinates of the vertex labels as target or side information. Entropies are in nats. For an
unnormalized mass column $v$, its weighted entropy is $\sum_u -v_u\log v_u+m\log m$, with
$m=\sum_u v_u$ and zero terms contributing zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.8, Theorem 33.19, p. 650, compares edge observations for target and
conditioning subsets of vertices. The finite-alphabet statement with a joint auxiliary target
and side observation and indexed edge list is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem edge_observation_less_noisy {V X U B Y : Type*} [Fintype V] [DecidableEq V]
    [Fintype X] [Fintype U]
    [Fintype B] [Fintype Y] (n : ℕ) (edge : Fin n → V × V)
    (p : B → U → (V → X) → ℝ) (pn : ∀ b u s, 0 ≤ p b u s) (norm : (∑ b, ∑ u, ∑ s, p b u s) = 1)
    (W T : Fin n → (X × X) → Y → ℝ) (wn : ∀ i x, (∀ y, 0 ≤ W i x y) ∧ (∑ y, W i x y) = 1)
    (tn : ∀ i x, (∀ y, 0 ≤ T i x y) ∧ (∑ y, T i x y) = 1) :
    let H := fun v : U → ℝ => (∑ u,negMulLog (v u))-negMulLog (∑ u,v u)
    let I := fun (q : U → (X × X) → ℝ) (K : (X × X) → Y → ℝ) =>
      H (fun u => ∑ x,q u x) - ∑ y,H (fun u => ∑ x,q u x*K x y)
    let input := fun (i : Fin n) (s : V → X) => (s (edge i).1,s (edge i).2)
    let joint := fun (K : Fin n → (X × X) → Y → ℝ) b u (w : Fin n → Y) =>
      ∑ s,p b u s * ∏ i,K i (input i s) (w i)
    let cmi := fun K => (∑ b,H (fun u => ∑ s,p b u s)) - ∑ b,∑ w,H (fun u => joint K b u w)
    (∀ i,∀ q, (∀ u x,0≤q u x) → (∑ u,∑ x,q u x)=1 → I q (W i) ≤ I q (T i)) →
      (∑ b,∑ u,∑ w,joint W b u w)=1 ∧ (∑ b,∑ u,∑ w,joint T b u w)=1 ∧ cmi W≤cmi T := by
  intro H I input joint cmi less
  have N (K) (row : ∀ i x, (∑ y,K i x y)=1) : (∑ b,∑ u,∑ w,joint K b u w)=1 := by
    have one s : (∑ w : Fin n → Y,∏ i,K i (input i s) (w i))=1 := by
      rw [← Fintype.prod_sum (fun i y => K i (input i s) y)];simp [row]
    have eq b u : (∑ w,joint K b u w)=∑ s,p b u s := by
      dsimp only [joint];rw [sum_comm];simp_rw [← mul_sum,one,mul_one]
    simp_rw [eq,norm]
  refine ⟨N _ (fun i x => (wn i x).2),N _ (fun i x => (tn i x).2),?_⟩
  apply sub_le_sub_left;apply sum_le_sum;intro b _
  apply hybrid n input W T (fun i x => (wn i x).1) (fun i x => (tn i x).1) (p b) (pn b)
  intro i q hq nq;exact (sub_le_sub_iff_left _).mp (less i q hq nq)

end InformationTheory
