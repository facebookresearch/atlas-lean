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
open Set Filter Topology

private def fourth (x : ℝ) (n : ℕ) := (x+4)^n-4*(x+3)^n+6*(x+2)^n-4*(x+1)^n+x^n

private theorem fourthPos (x : ℝ) (px : 0 < x) (n : ℕ) (hn : 4 ≤ n) : 0<fourth x n := by
  let A := fun j : ℕ => (x+1)^j-x^j
  let B := fun j : ℕ => (x+2)^j-2*(x+1)^j+x^j
  let C := fun j : ℕ => (x+3)^j-3*(x+2)^j+3*(x+1)^j-x^j
  have all j (hj : 4≤j) : 0<A j ∧ 0<B j ∧ 0<C j ∧ 0<fourth x j := by
    induction j,hj using Nat.le_induction with
    | base => dsimp [A,B,C,fourth]; constructor <;> (repeat' constructor) <;> ring_nf <;> positivity
    | succ j hj ih =>
      have a : A (j+1)=(x+1)*A j+x^j := by dsimp [A]; simp only [pow_succ]; ring
      have b : B (j+1)=(x+2)*B j+2*A j := by dsimp [A,B]; simp only [pow_succ]; ring
      have c : C (j+1)=(x+3)*C j+3*B j := by dsimp [B,C]; simp only [pow_succ]; ring
      have d : fourth x (j+1)=(x+4)*fourth x j+4*C j := by
        dsimp [C,fourth]; simp only [pow_succ]; ring
      obtain ⟨ha,hb,hc,hd⟩ := ih; rw [a,b,c,d]
      exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  exact (all n hn).2.2.2

private def psum (L : List ℝ) (n : ℕ) := (L.map (·^n)).sum
private theorem vanish {L : List ℝ} {z : ℝ} (pz : 0 < z) (small : ∀ t ∈ L, t ∈ Ico (0 : ℝ) z) :
    Tendsto (fun n : ℕ => psum L n/z^n) atTop (𝓝 0) := by
  induction L with
  | nil => simp [psum]
  | cons a L ih =>
    have h := small a (by simp); have one := tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg h.1 pz.le) ((div_lt_one pz).mpr h.2)
    have rest := ih (fun t mem => small t (by simp [mem])); have sum := one.add rest
    simpa [psum,div_pow,add_div] using sum

-- Intended reading (not proved here): for n ≥ 1 and weights with total sixteen, `F a b c d n`
-- divided by 16^n should be the chance that n independent draws from the law with these
-- weights collect all four names, and the first clause says the two laws have the same
-- two-draw collision chance. Note that `F` omits the 0^n term, so `F _ _ _ _ 0 = -1`.

/-- **Two explicit four-weight sums can cross after any prescribed deadline.**
For real $a,b,c,d$ and a natural number $n$ put
$F(a,b,c,d;n)=16^n-\big((16-a)^n+(16-b)^n+(16-c)^n+(16-d)^n\big)
+\big((a+b)^n+(a+c)^n+(a+d)^n+(b+c)^n+(b+d)^n+(c+d)^n\big)-(a^n+b^n+c^n+d^n)$.
For every natural number $H$ and every real $e>0$ there is a real $z$ with
$0<z<\min(e,1/2)$ such that, writing $A(n)=F(1-z,4,4+z,7;n)$ and $B(n)=F(1,3-z,6,6+z;n)$,
the weight vectors have equal sums of squares,
$(1-z)^2+4^2+(4+z)^2+7^2=1^2+(3-z)^2+6^2+(6+z)^2$, $B(n)<A(n)$ for every $n$ with
$4\le n\le H$, and $A(n)<B(n)$ for all sufficiently large $n$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent draws from a fixed label
law. The deadline-uniform initial lead and eventual reversal with matched collision
probabilities are proved here. -/
theorem four_name_collection_reversal (H : ℕ) (e : ℝ) (pe : 0 < e) :
    let F := fun (a b c d : ℝ) (n : ℕ) => (16:ℝ)^n-
      ((16-a)^n+(16-b)^n+(16-c)^n+(16-d)^n)+
      ((a+b)^n+(a+c)^n+(a+d)^n+(b+c)^n+(b+d)^n+(c+d)^n)-(a^n+b^n+c^n+d^n)
    ∃ z∈Ioo (0:ℝ) (min e (1/2)),let A := F (1-z) 4 (4+z) 7
      let B := F 1 (3-z) 6 (6+z)
      (1-z)^2+4^2+(4+z)^2+7^2=1+(3-z)^2+6^2+(6+z)^2 ∧
        (∀ n,4≤n → n≤H → B n<A n) ∧ ∀ᶠ n : ℕ in atTop,A n<B n := by
  intro F
  let A := fun z : ℝ => F (1-z) 4 (4+z) 7
  let B := fun z : ℝ => F 1 (3-z) 6 (6+z)
  have leads n (hn : 4 ≤ n) : B 0 n<A 0 n := by
    have eq : A 0 n-B 0 n=fourth 3 n+fourth 4 n+fourth 8 n+fourth 9 n := by
      dsimp only [A,B,F,fourth]; norm_num; ring
    apply sub_pos.mp; rw [eq]
    exact add_pos (add_pos (add_pos (fourthPos 3 (by norm_num) n hn)
      (fourthPos 4 (by norm_num) n hn)) (fourthPos 8 (by norm_num) n hn))
      (fourthPos 9 (by norm_num) n hn)
  let C := fun n => (fun z : ℝ => B z n<A z n)
  have stay n (hn : 4 ≤ n) : ∀ᶠ z in 𝓝 (0:ℝ),C n z := by
    have a : ContinuousAt (fun z => A z n) 0 := by dsimp [A,F]; fun_prop
    have b : ContinuousAt (fun z => B z n) 0 := by dsimp [B,F]; fun_prop
    exact b.eventually_lt a (leads _ hn)
  have fits N : ∀ᶠ z in 𝓝 (0:ℝ),∀ n,4≤n → n≤N → C n z := by
    induction N with
    | zero => filter_upwards with z n hn hi; omega
    | succ N ih =>
      by_cases low : N+1<4
      · filter_upwards with z n hn hi; omega
      filter_upwards [ih,stay (N+1) (by omega)] with z past now n hn hi
      rcases Nat.lt_or_eq_of_le hi with lt|eq
      · exact past n hn (by omega)
      · simpa only [eq] using now
  let h := min e (1/2:ℝ); have ph : 0<h := lt_min pe (by norm_num)
  obtain ⟨δ,pδ,inside⟩ := Metric.eventually_nhds_iff.mp (fits H)
  let z := min δ h/2; have pz : 0<z := half_pos (lt_min pδ ph)
  have zd : z<δ := (half_lt_self (lt_min pδ ph)).trans_le (min_le_left ..)
  have zh : z<h := (half_lt_self (lt_min pδ ph)).trans_le (min_le_right ..)
  have uz : z<1/2 := zh.trans_le (min_le_right ..)
  refine ⟨z,⟨pz,zh⟩,by ring,inside (by
    simpa only [Real.dist_eq,sub_zero,abs_of_pos pz] using zd),?_⟩
  let t := 15+z
  let U : List ℝ := [15,13+z,10,10-z,5-z,5,8-z,8+z,11,11+z,1,3-z,6,6+z]
  let V : List ℝ := [12,12-z,9,4-z,7,7+z,9-z,9,12+z,1-z,4,4+z,7]
  have pu : ∀ x∈U,x∈Ico (0:ℝ) t := by
    simp only [U,List.mem_cons,List.not_mem_nil,or_false]
    rintro x h; dsimp only [t]
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> constructor <;> linarith
  have pv : ∀ x∈V,x∈Ico (0:ℝ) t := by
    simp only [V,List.mem_cons,List.not_mem_nil,or_false]
    rintro x h; dsimp only [t]
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst x <;> constructor <;> linarith
  have limU := vanish (by dsimp only [t]; linarith : 0<t) pu
  have gap n : B z n-A z n=t^n+psum V n-psum U n := by
    dsimp only [A,B,F,t,V,U,psum,List.map,List.sum_cons,List.sum_nil]
    simp only [show 16-(1-z)=15+z by ring,show 16-(4+z)=12-z by ring,
      show 16-(3-z)=13+z by ring,show 16-(6+z)=10-z by ring]; ring_nf
  have tt : 0<t := by dsimp only [t]; linarith
  filter_upwards [limU.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hu
  have nn : 0≤psum V n := List.sum_nonneg (fun x hx => by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx; exact pow_nonneg (pv v hv).1 n)
  apply sub_pos.mp; rw [gap]; have l := (div_lt_iff₀ (pow_pos tt n)).mp hu; linarith

end MathlibExt.Probability
