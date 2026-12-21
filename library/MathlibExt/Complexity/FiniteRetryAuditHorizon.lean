/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set Filter Topology

private theorem twoReadings (x y z e : ℝ) (px : x ∈ Icc (0 : ℝ) 1)
    (pz : z ∈ Icc (0 : ℝ) 1) (one : |x - z| ≤ e) (two : |y - z ^ 2| ≤ e) : y - x ^ 2 ≤ 3 * e := by
  have pe := (abs_nonneg _).trans one
  have l : z-x≤e := (abs_sub_le_iff.mp one).2
  have f := mul_nonneg (sub_nonneg.mpr l) (add_nonneg pz.1 px.1)
  have g := mul_nonneg pe (show 0≤2-(z+x) by linarith only [px.2,pz.2])
  nlinarith only [f,g,(abs_sub_le_iff.mp two).1]

/-- **A finite retry audit can certify all deadlines, but its required length is unbounded.**
At the start of each job choose one of two per-attempt miss rates $0<a<b<1$, with
strictly positive mixing weights summing to one. Given that choice the attempts are
independent. A proposed memoryless replacement uses one fixed rate $q$. For each such
mixture there is a finite audit horizon, independent of both $q\in[a,b]$ and the error
allowance, for which passing every survival check through that horizon is equivalent
to passing all deadlines. There is no universal audit horizon even at absolute error
$1/1000$: for every proposed finite cap, some equal mixture of rates $r^2,r$
passes with one rate through the cap, yet two later deadlines, one twice the other,
jointly reject every single rate between zero and one. A survival reading is the chance
that every attempt through the stated deadline missed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite draws once the miss
rate is fixed. The finite audit certificate and the obstruction to a universal cutoff are proved
here. -/
theorem finite_retry_audit_horizon :
    let S := fun (a b w : ℝ) (n : ℕ) => w*a^n+(1-w)*b^n
    let fits := fun a b w q e (N : ℕ) => ∀ n≤N,|S a b w n-q^n|≤e
    (∀ a b w : ℝ,0<a → a<b → b<1 → w∈Ioo (0:ℝ) 1 → ∃ N : ℕ,2≤N ∧
      ∀ q∈Icc a b,∀ e : ℝ,fits a b w q e N ↔ ∀ n,|S a b w n-q^n|≤e) ∧
      ∀ H : ℕ,∃ r∈Ioo (0:ℝ) 1,∃ K : ℕ,H<K ∧ fits (r^2) r (1/2) r (1/1000) H ∧
        ∀ q∈Icc (0:ℝ) 1,1/1000 < |S (r^2) r (1/2) K-q^K| ∨
          1/1000 < |S (r^2) r (1/2) (K+K)-q^(K+K)| := by
  intro S fits; constructor
  · intro a b w pa ab ub pw
    let v := w*(1-w)*(b-a)^2
    have pv : 0<v := mul_pos (mul_pos pw.1 (sub_pos.mpr pw.2)) (sq_pos_of_pos (sub_pos.mpr ab))
    have B := pa.trans ab
    have hS n : 0≤S a b w n ∧ S a b w n≤b^n := by
      dsimp only [S]; constructor
      · exact add_nonneg (mul_nonneg pw.1.le (pow_nonneg pa.le _))
          (mul_nonneg (sub_nonneg.mpr pw.2.le) (pow_nonneg B.le _))
      · nlinarith only [mul_nonneg pw.1.le (sub_nonneg.mpr (pow_le_pow_left₀ pa.le ab.le n))]
    have var : S a b w 2-(S a b w 1)^2=v := by dsimp [S,v]; ring
    have conv := tendsto_pow_atTop_nhds_zero_of_lt_one B.le ub
    obtain ⟨k,cut⟩ := eventually_atTop.mp (conv.eventually_lt_const (show 0<v/3 by positivity))
    refine ⟨max k 2,le_max_right _ _,?_⟩; intro q hq e; constructor
    · intro ok; have one := ok 1 (by omega); have two := ok 2 (le_max_right _ _)
      simp only [pow_one] at one
      have low := twoReadings (S a b w 1) (S a b w 2) q e
        ⟨(hS 1).1,(hS 1).2.trans (by simpa using ub.le)⟩ ⟨pa.le.trans hq.1,hq.2.trans ub.le⟩ one two
      rw [var] at low; intro n; by_cases small : n≤max k 2
      · exact ok n small
      · have u := cut n (by omega); have T := hS n
        have Q := pow_le_pow_left₀ (pa.le.trans hq.1) hq.2 n
        have nn := pow_nonneg (pa.le.trans hq.1) n
        apply abs_sub_le_iff.mpr; constructor <;> linarith only [low,u,T.1,T.2,Q,nn]
    · exact fun all n _ => all n
  · intro H; let d : ℝ := 1/(1000*((H:ℝ)+1)); let r := 1-d
    have dp : 0<d := by dsimp only [d]; positivity
    have hm : (0:ℝ)≤H := by positivity
    have den : d*((H:ℝ)+1)=1/1000 := by dsimp only [d]; field_simp
    have near : 1/2<r := by dsimp only [r]; nlinarith only [den,dp,mul_nonneg dp.le hm]
    have pr : 0<r := by linarith
    have ur : r<1 := by dsimp only [r]; linarith only [dp]
    have early (n : ℕ) : 1-r^n≤(n:ℝ)*d := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ,Nat.cast_succ]; have e := pow_le_one₀ pr.le ur.le (n:=n)
                     have eq : 1-r=d := by dsimp only [r]; ring
                     have z := mul_nonneg (sub_nonneg.mpr e) dp.le
                     nlinarith only [ih,z,show r^n*(1-r)=r^n*d by rw [eq]]
    have high n (hn : n≤H) : 1-1/1000<r^n := by
      have l : (n:ℝ)≤H := by exact_mod_cast hn
      nlinarith only [den,early n,dp,mul_nonneg (sub_nonneg.mpr l) dp.le]
    have E n : S (r^2) r (1/2) n=((r^n)^2+r^n)/2 := by
      dsimp only [S]; rw [←pow_mul,Nat.mul_comm,pow_mul]; ring
    have good : fits (r^2) r (1/2) r (1/1000) H := by
      intro n hn; rw [E]; apply abs_sub_le_iff.mpr
      have h := high n hn; have pos := pow_nonneg pr.le n
      have bound := pow_le_one₀ pr.le ur.le (n:=n)
      constructor <;> nlinarith only [h,mul_nonneg pos (sub_nonneg.mpr bound),sq_nonneg (1-r^n)]
    have existsK : ∃ k : ℕ,r^k≤1/2 := by
      have cv := tendsto_pow_atTop_nhds_zero_of_lt_one pr.le ur
      obtain ⟨N,lo⟩ := eventually_atTop.mp (cv.eventually_lt_const (by norm_num : (0:ℝ)<1/2))
      exact ⟨N,(lo N le_rfl).le⟩
    let K := Nat.find existsK; have half : r^K≤1/2 := Nat.find_spec existsK
    have late : H<K := lt_of_not_ge fun h => by linarith only [half,high K h]
    have quarter : 1/4≤r^K := by
      have posK : 0<K := by omega
      have h := lt_of_not_ge (Nat.find_min existsK (show K-1<K by omega))
      have e : r^K=r^(K-1)*r := by rw [←pow_succ]; congr 1; omega
      rw [e]; nlinarith only [mul_pos (sub_pos.mpr h) pr,near]
    refine ⟨r,⟨pr,ur⟩,K,late,good,?_⟩; intro q box; by_contra! fail
    let z := r^K; have zlo : 1/4≤z := quarter; have zhi : z≤1/2 := half
    have pq := pow_nonneg box.1 K; have uq := pow_le_one₀ box.1 box.2 (n:=K)
    rw [E] at fail; rw [E,pow_add q,pow_add r] at fail
    change |(z^2+z)/2-q^K|≤1/1000 ∧ |((z*z)^2+z*z)/2-q^K*q^K|≤1/1000 at fail
    have x : (z^2+z)/2∈Icc (0:ℝ) 1 := by
      have h := mul_nonneg (sub_nonneg.mpr zhi) (show 0≤z by linarith)
      constructor <;> nlinarith only [zlo,zhi,sq_nonneg z,h]
    have a := twoReadings _ _ _ _ x ⟨pq,uq⟩ (fail.1) (by simpa only [pow_two] using fail.2)
    have var : (z*z*(z*z)+z*z)/2-((z^2+z)/2)^2=(z*(1-z))^2/4 := by ring
    have first : 1/8≤z*(1-z) := by
      nlinarith only [mul_nonneg (show 0≤z-1/4 by linarith) (show 0≤1-z by linarith),zhi]
    rw [var] at a; nlinarith only [a,first,sq_nonneg (z*(1-z)-1/8)]

end MathlibExt.Probability
