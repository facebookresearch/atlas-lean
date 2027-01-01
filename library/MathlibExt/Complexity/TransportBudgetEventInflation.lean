/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Event inflation at a mean transport budget has an attained one-price certificate.**
On a finite space with nonnegative costs and zero diagonal, a source law can be moved by a
randomized coupling; only the source marginal is fixed. Keep the mean displacement
cost at most $B\ge0$; staying put costs zero. For each source $i$ let $d_i$ be the cheapest
move into a nonempty target event. Its largest attainable final probability equals the
minimum over $\lambda\ge0$ of $\lambda B+\sum_i p_i(1-\lambda d_i)_+$. An optimal coupling
attains this bound. Before saturation it moves all nearer sources into the event and the
same fraction of every source at the critical cost. At saturation all mass can enter.
No symmetry or triangle inequality is required for the costs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, measures differences in event
probabilities. The budgeted event inflation and inverse distance-histogram formulas is proved
here. -/
theorem transport_budget_event_inflation {I : Type*} [Fintype I] (p : I → ℝ)
    (nn : ∀ i, 0 ≤ p i) (one : (∑ i, p i) = 1) (c : I → I → ℝ) (nc : ∀ i j, 0 ≤ c i j)
    (diag : ∀ i, c i i = 0) (A : Finset I) (non : A.Nonempty) (B : ℝ) (budget : 0 ≤ B) :
    let d := fun i => A.inf' non (c i)
    let cost := fun (K : I → I → ℝ) => ∑ i,∑ j,K i j*c i j
    let v := fun (K : I → I → ℝ) => ∑ i,∑ j∈A,K i j
    let ok := fun K => (∀ i j,0≤K i j) ∧ (∀ i,(∑ j,K i j)=p i) ∧ cost K≤B
    let U := fun l => l*B+∑ i,p i*max (1-l*d i) 0
    ∃ K,ok K ∧ ∃ l : ℝ,0≤l ∧ v K=U l ∧ (∀ H,ok H → v H≤v K) ∧
      (∀ a,0≤a → U l≤U a) ∧ ((∑ i,p i*d i)≤B → v K=1) ∧
      (B<(∑ i,p i*d i) → ∃ r>0,∃ h∈Set.Icc (0:ℝ) 1,l=1/r ∧ cost K=B ∧
        ∀ i,(∑ j∈A,K i j)=p i*(if d i<r then 1 else if d i=r then h else 0)) := by
  classical
  intro d cost v ok U
  have dn i : 0≤d i := le_inf' _ _ (fun j _ => nc i j)
  have hit i (h : i∈A) : d i=0 := le_antisymm ((inf'_le _ h).trans_eq (diag i)) (dn i)
  choose dest destmem desteq using fun i => exists_mem_eq_inf' non (c i)
  have dual K (valid : ok K) l (pl : 0≤l) : v K≤U l := by
    have point i j : (if j∈A then K i j else 0)≤K i j*(max (1-l*d i) 0+l*c i j) := by
      by_cases m : j∈A
      · rw [ite_eq_left m]; have cmp := mul_le_mul_of_nonneg_left (inf'_le (c i) m) pl
        have le : 1≤max (1-l*d i) 0+l*c i j := by linarith only [le_max_left (1-l*d i) 0,cmp]
        simpa using mul_le_mul_of_nonneg_left le (valid.1 i j)
      · rw [ite_eq_right m]
        exact mul_nonneg (valid.1 ..) (add_nonneg (le_max_right ..) (mul_nonneg pl (nc ..)))
    have all := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ => point i j))
    simp only [←sum_filter,filter_mem_eq_inter,univ_inter,mul_add,sum_add_distrib,←sum_mul,
      valid.2.1,mul_left_comm _ l,←mul_sum] at all
    dsimp only [U]; linarith only [all,mul_le_mul_of_nonneg_left valid.2.2 pl]
  let ker := fun (q : I → ℝ) i j => (if j=dest i then p i*q i else 0)+(if j=i then p i*(1-q i) else
    0)
  have rows q i : (∑ j,ker q i j)=p i := by simp [ker,sum_add_distrib]; ring
  have bill q : cost (ker q)=∑ i,(p i*d i)*q i := by
    dsimp only [cost,ker]
    simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,diag,
      mul_zero,add_zero]; apply sum_congr rfl; intro i _
    rw [show c i (dest i)=d i from (desteq i).symm]
    ring
  have event q (fill : ∀ i∈A,q i=1) i : (∑ j∈A,ker q i j)=p i*q i := by
    simp only [ker,sum_add_distrib,sum_ite_eq',destmem,ite_true]; by_cases h : i∈A <;> simp [h,fill]
  have feasible q (unit : ∀ i,q i∈Set.Icc (0:ℝ) 1) (cst : cost (ker q)≤B) : ok (ker q) := by
    refine ⟨fun i j => ?_,rows q,cst⟩; dsimp only [ker]
    split_ifs <;> nlinarith only [mul_nonneg (nn i) (unit i).1,
      mul_nonneg (nn i) (sub_nonneg.mpr (unit i).2)]
  have finish K (h : ok K) l (pl : 0≤l) (eq : v K=U l) : (∀ H,ok H → v H≤v K) ∧ ∀ a,
    0≤a → U l≤U a := ⟨fun H h => (dual H h l pl).trans_eq eq.symm,fun a pa => eq ▸ dual K h a pa⟩
  by_cases saturated : (∑ i,p i*d i)≤B
  · let q := fun _ : I => (1:ℝ)
    have v1 : v (ker q)=1 := by
      dsimp only [v]; simp_rw [event q (fun _ _ => rfl)]; simpa [q] using one
    have h := feasible q (fun _ => ⟨zero_le_one,le_rfl⟩) (by simpa [bill,q] using saturated)
    have eq : v (ker q)=U 0 := by simp [U,v1,one]
    have a := finish _ h 0 le_rfl eq
    exact ⟨_,h,0,le_rfl,eq,a.1,a.2,fun _ => v1,fun v => False.elim (v.not_ge saturated)⟩
  · have full := lt_of_not_ge saturated; let C := fun r => ∑ i with d i≤r,p i*d i
    obtain ⟨top,_,high⟩ := exists_max_image univ d ⟨_,mem_univ non.choose⟩
    have topC : C (d top)=∑ i,p i*d i := by dsimp only [C]; rw [filter_eq_self.mpr high]
    obtain ⟨j,mem,small⟩ := exists_min_image (univ.filter fun j => B<C (d j)) d
      ⟨top,mem_filter.mpr ⟨mem_univ _,topC ▸ full⟩⟩
    let r := d j; let L := univ.filter (fun i => d i<r); let M := univ.filter (fun i => d i=r)
    let left := ∑ i∈L,p i*d i; let m := ∑ i∈M,p i*d i
    have split : C r=left+m := by
      have e : univ.filter (fun i => d i≤r)=L∪M := by ext i; simp [L,M,le_iff_lt_or_eq]
      dsimp only [C]; rw [e]
      exact sum_union (disjoint_left.mpr (fun _ a b => (mem_filter.mp a).2.ne (mem_filter.mp b).2))
    have above : B<left+m := split ▸ (mem_filter.mp mem).2
    have low : left≤B := by
      by_cases e : L.Nonempty
      · obtain ⟨i,hi,largest⟩ := exists_max_image L d e; have di := (mem_filter.mp hi).2
        have eq : C (d i)=left := by
          dsimp only [C,left]; congr 1; ext k; simp only [L,mem_filter,mem_univ,true_and]
          exact ⟨fun u => u.trans_lt di,fun l => largest k (mem_filter.mpr ⟨mem_univ _,l⟩)⟩
        by_contra! bad; exact di.not_ge (small i (mem_filter.mpr ⟨mem_univ i,eq ▸ bad⟩))
      · simpa [left,not_nonempty_iff_eq_empty.mp e] using budget
    have pm : 0<m := by linarith only [above,low]
    have pr : 0<r := by
      by_contra! nr; have eq := le_antisymm nr (dn j)
      have h : m=0 := sum_eq_zero fun i hi => by rw [(mem_filter.mp hi).2,eq,mul_zero]
      exact pm.ne' h
    let h := (B-left)/m
    have uh : h∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr low) pm.le,
      (div_le_one pm).mpr (by linarith only [above])⟩
    let q := fun i => if d i<r then (1:ℝ) else if d i=r then h else 0
    have unit i : q i∈Set.Icc (0:ℝ) 1 := by
      dsimp only [q]; split_ifs <;> first | exact uh | constructor <;> norm_num
    have fill i (mem : i∈A) : q i=1 := by simp [q,hit i mem,pr]
    have billB : cost (ker q)=B := by
      rw [bill]; dsimp only [q]; have eq i : p i*d i*(if d i<r then 1 else if d i=r then h else 0)=
          (if d i<r then p i*d i else 0)+(if d i=r then p i*d i*h else 0) := by
            split_ifs <;> simp_all
      simp_rw [eq,sum_add_distrib,←sum_filter,←sum_mul]; change left+m*h=B; dsimp only [h]
      field_simp; ring
    have valid := feasible q unit billB.le
    have eq : v (ker q)=U (1/r) := by
      have cell i : p i*q i=(1/r)*((p i*d i)*q i)+p i*max (1-(1/r)*d i) 0 := by
        dsimp only [q]; rcases lt_trichotomy (d i) r with a|a|a
        · have le := sub_nonneg.mpr ((div_le_one pr).mpr a.le)
          simp only [ite_eq_left a,one_div_mul_eq_div,max_eq_left le]; ring
        · rw [a]; simp [pr.ne']; field_simp
        · have le := sub_nonpos.mpr ((one_le_div₀ pr).mpr a.le)
          simp only [ite_eq_right (not_lt.mpr a.le),ite_eq_right a.ne',one_div_mul_eq_div,
            max_eq_right le,mul_zero,add_zero]
      dsimp only [v]; simp_rw [event q fill,cell,sum_add_distrib,←mul_sum,←bill,billB]; rfl
    obtain ⟨a,b⟩ := finish _ valid _ (one_div_pos.mpr pr).le eq
    exact ⟨_,valid,_,(one_div_pos.mpr pr).le,eq,a,b,fun h => False.elim (full.not_ge h),
      fun _ => ⟨r,pr,h,uh,rfl,billB,event q fill⟩⟩

/-- **Adjacent transport prices recover the source mass at each nearest-event distance.**
On a finite space take nonnegative costs with zero diagonal and a nonempty event. Penalize each
unit of displacement at cost and reward each final hit by $r\ge0$. The
largest net reward over all couplings, with only the source marginal fixed, is the weighted sum of
$(r-d_i)_+$. If no source distance lies strictly between two prices $r<s$, their optimal
net rewards differ by $(s-r)$ times the source mass at distances at most $r$. Thus prices
at successive distinct distances, with one further price above the largest distance,
recover the entire distance histogram, even though the destination costs need not be a metric.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, measures differences in event
probabilities. The budgeted event inflation and inverse distance-histogram formulas is proved
here. -/
theorem event_transport_prices_recover_distance_mass {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ)
    (nn : ∀ i, 0 ≤ p i) (c : I → I → ℝ) (nc : ∀ i j, 0 ≤ c i j) (diag : ∀ i, c i i = 0)
    (A : Finset I) (non : A.Nonempty) :
    let d := fun i => A.inf' non (c i)
    let ok := fun (K : I → I → ℝ) => (∀ i j, 0 ≤ K i j) ∧ ∀ i, (∑ j, K i j) = p i
    let net := fun r (K : I → I → ℝ) => ∑ i, ∑ j, K i j * ((if j ∈ A then r else 0) - c i j)
    let H := fun r => ∑ i, p i * max (r - d i) 0
    (∀ r ≥ 0, IsGreatest {z | ∃ K, ok K ∧ z = net r K} (H r)) ∧
      ∀ r s : ℝ, 0 ≤ r → r < s → (∀ i, d i ≤ r ∨ s ≤ d i) →
        (H s - H r) / (s - r) = ∑ i with d i ≤ r, p i := by
  classical
  intro d ok net H
  choose target inside nearest using fun i => exists_mem_eq_inf' non (c i)
  have dn i : 0 ≤ d i := le_inf' _ _ (fun j _ => nc i j)
  constructor
  · intro r pr
    let f := fun i => if d i ≤ r then target i else i
    let K := fun i j => if j = f i then p i else 0
    have val i : (if f i ∈ A then r else 0) - c i (f i) = max (r - d i) 0 := by
      by_cases h : d i ≤ r
      · simp only [f, ite_eq_left h, ite_eq_left (inside i), max_eq_left (sub_nonneg.mpr h)]
        exact congrArg (r - ·) (nearest i).symm
      · have m : i ∉ A := fun v => h (((inf'_le (c i) v).trans_eq (diag i)).trans pr)
        simp [f,h,m,diag,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    refine ⟨⟨K, ⟨fun i j => by dsimp [K]; split_ifs <;> first | exact nn _ | rfl,
      fun i => by simp [K]⟩, ?_⟩, ?_⟩
    · simp [net, K, ite_mul, val, H]
    · rintro z ⟨Q, h, rfl⟩; dsimp only [net, H]; apply sum_le_sum; intro i _
      rw [← h.2 i, sum_mul]; apply sum_le_sum; intro j _
      apply mul_le_mul_of_nonneg_left _ (h.1 i j); split_ifs with m
      · exact (sub_le_sub_left (inf'_le (c i) m) r).trans (le_max_left ..)
      · exact (sub_nonpos.mpr (nc i j)).trans (le_max_right ..)
  · intro r s _ lt sep; apply (div_eq_iff (sub_pos.mpr lt).ne').mpr
    dsimp only [H]; rw [← sum_sub_distrib, sum_mul, sum_filter]; apply sum_congr rfl; intro i _
    rcases sep i with lo | hi
    · rw [ite_eq_left lo, max_eq_left (sub_nonneg.mpr lo), max_eq_left (sub_nonneg.mpr
        (lo.trans lt.le))]; ring
    · rw [ite_eq_right (not_le.mpr (lt.trans_le hi)), max_eq_right (sub_nonpos.mpr hi),
        max_eq_right (sub_nonpos.mpr (lt.le.trans hi))]; ring

end MathlibExt.Probability
