/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LoadBalancing
import Mathlib.Tactic

/-! # Sharp pure scheduling bounds on identical machines -/

@[expose] public section

namespace MathlibExt.GameTheory.LoadBalancing

open Finset

variable {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]

private theorem sum_over_others (f : Fin m → ℝ) (j : Fin m) (c : ℝ)
    (h : ∀ k ≠ j, c ≤ f k) : f j + (m-1 : ℝ)*c ≤ ∑ k, f k := by
  classical
  have low := sum_le_sum (s := univ.erase j) (fun k hk => h k (ne_of_mem_erase hk))
  rw [sum_const,card_erase_of_mem (mem_univ j),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub (NeZero.one_le),Nat.cast_one] at low
  rw [← add_sum_erase univ f (mem_univ j)]; linarith

/-- **Critical-machine occupancy bounds the equilibrium makespan.**
Give finitely many jobs nonnegative real processing times. Each chooses one of $m\ge1$
identical machines and pays the total processing time assigned there. Let $A$ be a pure
Nash assignment (no job benefits by moving alone), let $C$ be its maximum load, and choose
any machine of load $C$ holding $r\ge1$ jobs. Every schedule of makespan $O$ satisfies
$((r-1)m+1)C\le rmO$. If $r=1$, the equilibrium is itself optimal.

Source: Brueggemann, Hurink, Vredeveld and Woeginger, [author-institution memorandum](https://cris.maastrichtuniversity.nl/ws/files/882130/guid-4fc740cb-08cc-4875-baff-ba6edfd449b5-ASSET1.0.pdf),
2006, §2, Theorem 1 (Finn–Horowitz bound for a most populated critical machine). Its
pure-equilibrium form for any chosen nonempty critical machine is proved here. -/
theorem critical_count_bound (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (A B : ι → Fin m)
    (eq : IsPureNash w A) (j : Fin m) (hj : load w A j = makespan w A)
    (r : ℕ) (hc : (univ.filter fun i => A i = j).card = r) (hr : 0 < r) :
    (((r : ℝ)-1)*m+1)*makespan w A ≤ r*m*makespan w B ∧
      (r = 1 → makespan w A ≤ makespan w B) := by
  classical
  let T := univ.filter fun i => A i = j
  have card : T.card = r := hc
  have pos : T.Nonempty := card_pos.mp (show 0 < T.card by rwa [card])
  obtain ⟨i, hi, hmin⟩ := T.exists_min_image w pos
  have ij : A i = j := (mem_filter.mp hi).2
  have light : r * w i ≤ makespan w A := by
    rw [← hj]; change _ ≤ ∑ k ∈ T, w k
    simpa only [sum_const,card,nsmul_eq_mul] using sum_le_sum (s := T) hmin
  have lower := sum_over_others (load w A) j (makespan w A - w i) (by
    intro k ne; have pref := eq i k (ij ▸ ne); rw [ij,hj] at pref; linarith)
  rw [hj,sum_load] at lower
  have hvol := sum_weight_le_mul_makespan w B
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (NeZero.one_le (n := m))
  constructor
  · have g := mul_le_mul_of_nonneg_left (lower.trans hvol) (show (0 : ℝ) ≤ r by positivity)
    have t := mul_le_mul_of_nonneg_left light (sub_nonneg.mpr hm)
    linarith
  · intro e
    obtain ⟨u,hu⟩ := card_eq_one.mp (card.trans e)
    have iu : i = u := mem_singleton.mp (hu ▸ hi)
    have single : load w A j = w i := by change ∑ k ∈ T, w k = w i; rw [hu,sum_singleton,iu]
    rw [← hj,single]; exact weight_le_makespan hw B i

/-- **An additive makespan guarantee for bounded jobs.**
On $m\ge1$ identical machines, each of finitely many jobs chooses a machine and pays its
whole load. Suppose every real job weight is between zero and a nonnegative bound $b$.
If no one job can improve by switching machines, the maximum load is at most
$O+(1-1/m)b$ for the makespan $O$ of any other assignment, in particular an optimal one.

Source: Brueggemann et al., [2006 memorandum](https://cris.maastrichtuniversity.nl/ws/files/882130/guid-4fc740cb-08cc-4875-baff-ba6edfd449b5-ASSET1.0.pdf),
§2, Theorem 1, for the related multiplicative critical-machine guarantee. The additive
finite-job inequality is proved here. -/
theorem additive_makespan_bound (w : ι → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ b) (A B : ι → Fin m) (eq : IsPureNash w A) :
    makespan w A ≤ makespan w B + (1 - 1/(m : ℝ))*b := by
  classical
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (NeZero.one_le (n := m))
  have mpos : (0 : ℝ) < m := by linarith
  obtain ⟨j,_,maximal⟩ := exists_max_image univ (load w A) univ_nonempty
  have hj : makespan w A = load w A j := le_antisymm
    (sup'_le _ _ maximal) (load_le_makespan w A j)
  have Cnn k : 0 ≤ load w A k := load_nonneg (fun i => (hw i).1) _ _
  have low := sum_over_others (load w A) j (load w A j-b) (by
    intro k hk
    by_cases h : ∃ i, A i = j
    · obtain ⟨i,hi⟩ := h; have p := eq i k (hi ▸ hk); rw [hi] at p; linarith [(hw i).2]
    · have emp : univ.filter (fun i => A i = j) = ∅ := by ext i; simpa using fun hi => h ⟨i,hi⟩
      have z : load w A j = 0 := by simp [load,emp]
      rw [z]; linarith [Cnn k])
  rw [sum_load,← hj] at low
  have v := low.trans (sum_weight_le_mul_makespan w B)
  field_simp [mpos.ne']; linarith

/-- **Three jobs on two identical machines lose nothing at equilibrium.**
Three jobs of arbitrary nonnegative real weights may each choose either of two identical
machines. Each pays its machine's total assigned weight. If no unilateral switch strictly
reduces a job's load, this assignment has the least possible maximum load.

Source: Brueggemann et al., [2006 memorandum](https://cris.maastrichtuniversity.nl/ws/files/882130/guid-4fc740cb-08cc-4875-baff-ba6edfd449b5-ASSET1.0.pdf),
§2, Theorem 1, for the broader critical-machine bound. The precise three-job assertion is
proved here. -/
theorem three_jobs_optimal (w : Fin 3 → ℝ) (hw : ∀ i, 0 ≤ w i) (A B : Fin 3 → Fin 2)
    (eq : IsPureNash w A) : makespan w A ≤ makespan w B := by
  classical
  have L (D : Fin 3 → Fin 2) (k) : load w D k = (if D 0 = k then w 0 else 0) +
      (if D 1 = k then w 1 else 0) + (if D 2 = k then w 2 else 0) := by
    simp [load,sum_filter,Fin.sum_univ_three,add_assoc]
  have both (i) : load w A (A i) ≤ load w A (1-A i) + w i :=
    eq i _ (by generalize A i = x; fin_cases x <;> decide)
  have opt (i : Fin 2) := load_le_makespan w B i
  have bound (i) := weight_le_makespan hw B i
  have cases2 (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  apply sup'_le; intro j _
  have p0 := both 0; have p1 := both 1; have p2 := both 2
  have b0 := opt 0; have b1 := opt 1
  simp only [L] at *
  rcases cases2 (A 0) with h0|h0 <;> rcases cases2 (A 1) with h1|h1 <;>
    rcases cases2 (A 2) with h2|h2 <;> rcases cases2 j with hj|hj <;>
    norm_num [h0,h1,h2,hj] at p0 p1 p2 ⊢ <;>
    try linarith [bound 0,bound 1,bound 2,hw 0,hw 1,hw 2]
  all_goals rcases cases2 (B 0) with e0|e0 <;> rcases cases2 (B 1) with e1|e1 <;>
    rcases cases2 (B 2) with e2|e2 <;> simp [e0,e1,e2] at b0 b1 <;> linarith [hw 0,hw 1,hw 2]

private def weight (x : Bool × Fin (m + 1)) : ℝ :=
  if x.1 then (m+1 : ℝ)-x.2.val else x.2.val+1

private def equilibriumMachine (x : Bool × Fin (m + 1)) := if x.1 then x.2 else x.2+1

private theorem tot_of (n : ℕ) (t : Bool × Fin (n + 1) → Fin (n + 1)) (j : Fin (n + 1)) :
    load weight t j = (∑ i : Fin (n + 1), if t (true,i) = j then ((n+1 : ℝ)-i.val) else 0) +
      (∑ i : Fin (n + 1), if t (false,i) = j then (i.val+1 : ℝ) else 0) := by
  simp only [load,sum_filter,Fintype.sum_prod_type,Fintype.sum_bool,weight,
    Bool.false_eq_true,ite_true,ite_false]

private theorem eq_load {n : ℕ} (j : Fin (n + 1)) : load weight equilibriumMachine j =
    if j = 0 then 2*(n+1 : ℝ) else (n+1 : ℝ) := by
  rw [tot_of]; simp only [equilibriumMachine,Bool.false_eq_true,ite_true,ite_false,
    Finset.sum_ite_eq',mem_univ,ite_true]
  have shift (i : Fin (n + 1)) : i + 1 = j ↔ i = j-1 := eq_sub_iff_add_eq.symm
  simp only [shift,Finset.sum_ite_eq',mem_univ,ite_true]
  have add : (j-1 : Fin (n + 1))+1 = j := sub_add_cancel ..
  have hj := congrArg Fin.val add; rw [Fin.val_add_one] at hj
  by_cases hz : j = 0
  · rw [ite_eq_left hz]; have hlast : j-1 = Fin.last n := by
      by_contra hn; rw [ite_eq_right hn,hz] at hj; simp at hj
    rw [hlast,hz]; simp; ring
  · rw [ite_eq_right hz]
    have ne : j-1 ≠ Fin.last n := by
      intro last; rw [ite_eq_left last] at hj; exact hz (Fin.ext hj.symm)
    rw [ite_eq_right ne] at hj
    have num : ((j-1 : Fin (n + 1)).val : ℝ)+1 = j.val := by exact_mod_cast hj
    linarith

/-- **Sharp pure price of anarchy with exactly twice as many jobs as machines.**
For each positive machine count $m$, there are exactly $2m$ jobs of positive real weights,
with two copies of each integer weight from $1$ to $m$. Each chooses one of the $m$ identical
machines and pays its machine's total load. Some pure Nash assignment has makespan $2m$;
an optimal assignment has makespan $m+1$. Thus the ratio $2m/(m + 1)$ is attained without
fractional jobs or a limiting sequence of instances.

Source: Brueggemann et al., [2006 memorandum](https://cris.maastrichtuniversity.nl/ws/files/882130/guid-4fc740cb-08cc-4875-baff-ba6edfd449b5-ASSET1.0.pdf),
§2, Theorem 1 and Figure 1 (tight worst-case ratio, with tightness attributed to Schuurman
and Vredeveld). The explicit pure-equilibrium construction and endpoint are proved here. -/
theorem tight_identical_schedules (m : ℕ) [NeZero m] : ∃ w : Bool × Fin m → ℝ,
    (∀ i, 0 < w i) ∧ (∀ k : Fin m, (univ.filter fun i => w i = (k.val+1 : ℝ)).card = 2) ∧
    ∃ A B : Bool × Fin m → Fin m, IsPureNash w A ∧ makespan w A = 2*m ∧
      makespan w B = m+1 ∧ ∀ D : Bool × Fin m → Fin m, makespan w B ≤ makespan w D := by
  classical
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    let B (x : Bool × Fin (n + 1)) := x.2
    have positive (i : Bool × Fin (n + 1)) : 0 < weight i := by
      rcases i with ⟨b,i⟩
      have h : (i.val : ℝ) < n+1 := by exact_mod_cast i.isLt
      cases b <;> simp [weight] <;> linarith
    have opt j : load weight B j = (n+1 : ℝ)+1 := by
      rw [tot_of]; simp only [B,Finset.sum_ite_eq',mem_univ,ite_true]; ring
    have large (x : Bool × Fin (n + 1)) (hx : equilibriumMachine x = 0) : weight x = n+1 := by
      obtain ⟨b,i⟩ := x; cases b
      · change i+1 = 0 at hx; have h := congrArg Fin.val hx; rw [Fin.val_add_one] at h
        split_ifs at h with e
        · subst i; simp [weight]
        · simp at h
      · change i = 0 at hx; subst i; simp [weight]
    have eq : IsPureNash weight (@equilibriumMachine n) := by
      intro i j _; rw [eq_load,eq_load]; split_ifs with h g <;>
        first | linarith [large i h,positive i] | linarith [positive i]
    have dup (k : Fin (n + 1)) : (univ.filter fun i : Bool × Fin (n + 1) =>
        weight i = (k.val+1 : ℝ)).card = 2 := by
      have H : (univ.filter fun i : Bool × Fin (n + 1) => weight i = (k.val+1 : ℝ)) =
          {(true,k.rev),(false,k)} := by
        ext ⟨b,i⟩; simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Prod.mk.injEq]
        cases b
        · simp [weight,Fin.ext_iff]
        · simp only [weight,ite_true,Bool.true_eq_false,false_and,or_false,true_and,Fin.ext_iff]
          have lk : k.val ≤ n := by omega
          rw [show k.rev.val = n-k.val by dsimp [Fin.rev]; omega]
          rw [← Nat.cast_inj (R := ℝ),Nat.cast_sub lk]; constructor <;> intro h <;> linarith
      rw [H,card_pair (by simp)]
    refine ⟨weight,positive,dup,equilibriumMachine,B,eq,?_,?_,?_⟩
    · push_cast; apply le_antisymm
      · apply sup'_le; intro j _; rw [eq_load]; split_ifs <;> linarith
      · simpa only [eq_load,ite_true,Nat.cast_add,Nat.cast_one] using
          load_le_makespan weight (@equilibriumMachine n) 0
    · push_cast; apply le_antisymm
      · apply sup'_le; intro j _; exact (opt j).le
      · simpa only [opt] using load_le_makespan weight B 0
    · intro D
      have total := sum_weight_le_mul_makespan weight D; rw [← sum_load weight B] at total
      simp only [opt,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        at total
      apply sup'_le; intro j _; rw [opt]
      exact (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < n+1)).mp total

end MathlibExt.GameTheory.LoadBalancing
