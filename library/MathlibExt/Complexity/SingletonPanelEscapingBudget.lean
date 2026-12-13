/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter Topology
open scoped BigOperators

/-- **A mean singleton-survey budget escapes to the largest allowed panel.**
Conditional on panel size $j$, take independent trials with common failure probability
$0<r<1$. The probability of exactly one success is $((1-r)/r)j r^j$, so the score is $j r^j$.
Assume a unique best positive integer size $k$ and prescribe a mean strictly above it. At
every sufficiently large hard cap $N$, the optimal design mixes just $k$ and $N$;
all other supported sizes strictly lower success. The exact deficit at that optimum
goes to zero with first-order coefficient $(m-k)k r^k$ in these score units. Thus
removing the cap gives the best single-size score as an unattained supremum.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies product sampling inside each panel. The
optimal random-size law and its cap price are proved here. -/
theorem singleton_panel_escaping_budget (k : ℕ) (r m : ℝ) (pk : 0 < k)
    (pr : r ∈ Set.Ioo (0 : ℝ) 1) (low : k * (1 - r) < 1) (high : 1 < (k + 1) * (1 - r))
    (mean : (k : ℝ) < m) :
    let f := fun n : ℕ => (n:ℝ)*r^n
    let b := fun N : ℕ => (m-k)/((N:ℝ)-k)
    let V := fun N => (1-b N)*f k+b N*f N
    (∀ᶠ N : ℕ in atTop,0<b N ∧ b N<1 ∧
      (∃ w : Fin (N+1) → ℝ,(∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧ (∑ i,w i*i.val)=m ∧
        (∑ i,w i*f i.val)=V N) ∧ ∀ w : Fin (N+1) → ℝ,(∀ i,0≤w i) → (∑ i,w i)=1 → (∑ i,w i*i.val)=m →
        (∑ i,w i*f i.val)≤V N ∧ ((∑ i,w i*f i.val)=V N ↔
          ∀ i,i.val≠k → i.val≠N → w i=0)) ∧
      Tendsto (fun N : ℕ => ((N:ℝ)-k)*(f k-V N)) atTop (𝓝 ((m-k)*f k)) := by
  intro f b V; let s := fun n : ℕ => (f k-f n)/((n:ℝ)-k)
  have p := pr.1; have q := sub_pos.mpr pr.2; have kk : (0:ℝ)<k := by exact_mod_cast pk
  have pos : 0<f k := mul_pos kk (pow_pos p _)
  have diff n : f (n+1)-f n=r^n*(1-((n:ℝ)+1)*(1-r)) := by
    dsimp only [f]; rw [pow_succ,Nat.cast_succ]; ring
  have peak (n : ℕ) (ne : n≠k) : f n<f k := by
    rcases lt_or_gt_of_ne ne with l|l
    · have inc j (hj : j<k) : f j<f (j+1) := by
        apply sub_pos.mp; rw [diff]; have bound : (j:ℝ)+1≤k := by exact_mod_cast hj
        exact mul_pos (pow_pos p _) (sub_pos.mpr
          ((mul_le_mul_of_nonneg_right bound q.le).trans_lt low))
      have span z (zpos : 0<z) (le : n+z≤k) : f n<f (n+z) := by
        induction z with
        | zero => omega
        | succ z ih => rcases Nat.eq_zero_or_pos z with eq|gt
                       · simpa [eq] using inc n l
                       · exact (ih gt (by omega)).trans (inc _ (by omega))
      simpa [Nat.add_sub_of_le l.le] using span (k-n) (by omega) (by omega)
    · have down j (hj : k≤j) : f (j+1)<f j := by
        apply sub_neg.mp; rw [diff]
        have bound : (k:ℝ)+1≤(j:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hj
        exact mul_neg_of_pos_of_neg (pow_pos p _) (sub_neg.mpr
          (high.trans_le (mul_le_mul_of_nonneg_right bound q.le)))
      have span z (zpos : 0<z) : f (k+z)<f k := by
        induction z with
        | zero => omega
        | succ z ih => rcases Nat.eq_zero_or_pos z with eq|gt
                       · simpa [eq] using down k le_rfl
                       · exact (down (k+z) (Nat.le_add_right k z)).trans (ih gt)
      simpa [Nat.add_sub_of_le l.le] using span (n-k) (by omega)
  have fz : Tendsto f atTop (𝓝 0) := by
    simpa [f] using tendsto_pow_const_mul_const_pow_of_lt_one 1 p.le pr.2
  have nz : Tendsto (fun n : ℕ => ((n:ℝ)+1)*f n) atTop (𝓝 0) := by
    have e := (tendsto_pow_const_mul_const_pow_of_lt_one 2 p.le pr.2).add fz
    rw [zero_add] at e; apply e.congr; intro n; dsimp only [f]; ring
  have den : Tendsto (fun n : ℕ => (n:ℝ)-k) atTop atTop := by
    apply tendsto_atTop.mpr; intro b
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (b+(k:ℝ))] with i hi
    linarith only [hi]
  have sz : Tendsto s atTop (𝓝 0) := (tendsto_const_nhds.sub fz).div_atTop den
  have dec : ∀ᶠ n : ℕ in atTop,s (n+1)<s n := by
    filter_upwards [eventually_gt_atTop k,nz.eventually_lt_const pos] with n gt lim
    have l : (k:ℝ)<n := by exact_mod_cast gt
    apply (div_lt_div_iff₀ (by push_cast; linarith only [l] : 0<((n+1:ℕ):ℝ)-k) (sub_pos.mpr l)).mpr
    push_cast; have z : 0≤f (n+1) := by dsimp only [f]; positivity
    nlinarith only [lim,mul_nonneg z (sub_nonneg.mpr l.le),
      mul_nonneg kk.le (show 0≤f n by dsimp [f]; positivity)]
  obtain ⟨J,beyond⟩ := eventually_atTop.mp dec
  have late : ∀ j≥J,∀ N>j,s N<s j := by
    intro j hj N lt; induction N,lt using Nat.le_induction with
    | base => exact beyond j hj
    | succ i h ih => exact (beyond i (by omega)).trans ih
  have early : ∀ᶠ N : ℕ in atTop,∀ j∈range J,k<j → s N<s j := by
    apply (eventually_all_finset _).mpr; intro j _; by_cases h : k<j
    · have l : (k:ℝ)<j := by exact_mod_cast h
      exact (sz.eventually_lt_const (div_pos (sub_pos.mpr (peak j h.ne')) (sub_pos.mpr l))).mono
        fun N t _ => t
    · exact Eventually.of_forall fun _ bad => (h bad).elim
  constructor
  · filter_upwards [early,eventually_gt_atTop k,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop m] with N all gt lM
    have kn : (k:ℝ)<N := by exact_mod_cast gt
    have ps : 0<s N := div_pos (sub_pos.mpr (peak N gt.ne')) (sub_pos.mpr kn)
    have eN : s N*((N:ℝ)-k)=f k-f N := div_mul_cancel₀ _ (sub_pos.mpr kn).ne'
    have bb : 0<b N := div_pos (sub_pos.mpr mean) (sub_pos.mpr kn)
    have upper := (div_lt_one (sub_pos.mpr kn)).mpr (show m-k<(N:ℝ)-k by linarith only [lM])
    refine ⟨bb,upper,?_,?_⟩
    · let i : Fin (N+1) := ⟨k,by omega⟩; let j := Fin.last N
      let w := fun l : Fin (N+1) => (if l=i then 1-b N else 0)+(if l=j then b N else 0)
      have contract (g : Fin (N+1) → ℝ) : (∑ l,w l*g l)=(1-b N)*g i+b N*g j := by
        dsimp only [w]; simp_rw [add_mul,ite_mul,zero_mul,sum_add_distrib]; simp
      refine ⟨w,fun l => add_nonneg (ite_nonneg (sub_pos.mpr upper).le le_rfl)
        (ite_nonneg bb.le le_rfl),?_,?_,?_⟩
      · simpa using contract (fun _ => 1)
      · rw [contract]; change (1-b N)*k+b N*N=m; dsimp only [b]; field_simp; ring
      · exact contract _
    let cost := fun j : ℕ => f k-s N*((j:ℝ)-k)-f j
    have gap j (le : j≤N) : 0≤cost j ∧ (cost j=0 ↔ j=k ∨ j=N) := by
      by_cases a : j=k
      · subst j; simp [cost]
      by_cases b : j=N
      · subst j; simp [cost,eN]
      have strict : 0<cost j := by
        rcases lt_or_gt_of_ne a with lt|lt
        · have l : (j:ℝ)<k := by exact_mod_cast lt
          dsimp only [cost]; linarith only [peak j a,mul_neg_of_pos_of_neg ps (sub_neg.mpr l)]
        · have l : (k:ℝ)<j := by exact_mod_cast lt
          have low : s N<s j :=
            if h : j<J then all j (mem_range.mpr h) lt else late j (by omega) N (by omega)
          have z := (lt_div_iff₀ (sub_pos.mpr l)).mp low; dsimp only [cost]; linarith only [z]
      simp [strict.le,strict.ne',a,b]
    intro w non unit avg; have dual : V N-(∑ i,w i*f i.val)=∑ i,w i*cost i.val := by
      have id i : w i*cost i.val=(f k+s N*k)*w i-s N*(w i*i.val)-w i*f i.val := by
        dsimp only [cost]; ring
      simp_rw [id,sum_sub_distrib,←mul_sum]; rw [unit,avg]; dsimp only [V,b,s]; field_simp; ring
    have nn i := mul_nonneg (non i) (gap i.val (by omega)).1
    refine ⟨by linarith only [dual,sum_nonneg (s := univ) fun i _ => nn i],?_⟩; constructor
    · intro eq i ne diff; have h := single_le_sum (s := univ) (fun j _ => nn j) (mem_univ i)
      have z : w i*cost i.val=0 := le_antisymm (by linarith only [h,dual,eq]) (nn i)
      exact (mul_eq_zero.mp z).resolve_right (fun e => ((gap _ (by omega)).2.mp e).elim ne diff)
    · intro off; have z : ∑ i,w i*cost i.val=0 := sum_eq_zero fun i _ => by
        by_cases l : i.val=k ∨ i.val=N
        · rw [(gap _ (by omega)).2.mpr l,mul_zero]
        · rw [off i (fun e => l (Or.inl e)) (fun e => l (Or.inr e)),zero_mul]
      linarith only [z,dual]
  · have z := (tendsto_const_nhds (x := (m-k:ℝ))).mul (tendsto_const_nhds (x := f k) |>.sub fz)
    rw [sub_zero] at z; apply z.congr'; filter_upwards [eventually_gt_atTop k] with N gt
    have h : (k:ℝ)<N := by exact_mod_cast gt
    dsimp only [V,b]; field_simp [(sub_pos.mpr h).ne']; ring

end MathlibExt.Probability
