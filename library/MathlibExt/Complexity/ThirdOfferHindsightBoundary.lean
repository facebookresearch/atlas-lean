/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private theorem twoStops {I : Type*} (E : (I → ℝ) → ℝ) (s : I → ℝ)
    (mono : ∀ f g : I → ℝ, (∀ i, f i ≤ g i) → E f ≤ E g) :
    let m := E s; let B := fun v => E fun i => max (s i) v
    let cost := fun (f : I → Bool) (g : I → I → Bool) =>
      E fun i => if f i then s i else E fun j => if g i j then s j else m
    IsGreatest {v : ℝ | ∃ f g,v=cost f g} (B (B m)) := by
  classical
  intro m B cost; constructor
  · refine ⟨fun i => decide (B m≤s i),fun _ j => decide (m≤s j),?_⟩
    unfold cost; simp only [decide_eq_true_eq]; unfold B; apply congrArg E; funext i
    by_cases h : (E fun j => max (s j) m)≤s i
    · rw [ite_eq_left h,max_eq_left h]
    · rw [ite_eq_right h,max_eq_right (le_of_not_ge h)]; apply congrArg E; funext j
      by_cases p : m≤s j
      · rw [ite_eq_left p,max_eq_left p]
      · rw [ite_eq_right p,max_eq_right (le_of_not_ge p)]
  · rintro _ ⟨f,g,rfl⟩; unfold B cost; apply mono; intro i; split_ifs
    · exact le_max_left ..
    · apply le_trans _ (le_max_right ..); apply mono; intro j; split_ifs
      · exact le_max_left ..
      · exact le_max_right ..

/-- **One extra online offer can replace two-offer hindsight on three grades, not four.**
Offers are independent with one common law. A holder without recall can accept one of
three sequential offers and must take the third if still waiting. With three possible
rewards $0,u,1$, the same rule works without knowing their frequencies: take only a top
reward on the first offer, and take anything above the bottom on the second. For every
strictly interior middle reward, it strictly beats the expected better of two offers
seen together, provided all three grades occur. With rewards $0,2/3,3/4,1$ of respective
probabilities $t,t,1-3t,t$, there is a sharp reversal. For $0<t\le1/4$ the optimal
three-offer return is below two-offer hindsight for $t<1/7$, equal at $1/7$, and above
for $t>1/7$. The difference on each side is given below. Second decisions may depend
on the rejected first grade as well as the current one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent offer draws. The law-blind
three-grade rule and the four-grade reversal with an extra draw are proved here. -/
theorem third_offer_hindsight_boundary :
    (∀ p q u : ℝ,0<p → 0<q → p+q<1 → u∈Ioo (0:ℝ) 1 →
      let E := fun f : Fin 3 → ℝ => p*f 0+(1-p-q)*f 1+q*f 2
      let s : Fin 3 → ℝ := ![0,u,1]
      let stop := E fun i => if i=2 then s i else E fun j => if j=0 then E s else s j
      let peek := E fun i => E fun j => max (s i) (s j)
      0<stop-peek ∧ stop-peek=p*q*(p*u+(1-q)*(1-u))) ∧
      ∀ t∈Ioc (0:ℝ) (1/4),
        let E := fun f : Fin 4 → ℝ => t*f 0+t*f 1+(1-3*t)*f 2+t*f 3
        let s : Fin 4 → ℝ := ![0,2/3,3/4,1]
        let stop := fun (f : Fin 4 → Bool) (g : Fin 4 → Fin 4 → Bool) =>
          E fun i => if f i then s i else E fun j => if g i j then s j else E s
        let peek := E fun i => E fun j => max (s i) (s j)
        let gain := if t≤1/7 then t^2*(7*t-1)/6 else t*(7*t-1)*(t+1)/12
        IsGreatest {v : ℝ | ∃ f g,v=stop f g} (peek+gain) ∧
          (gain<0 ↔ t<1/7) ∧ (gain=0 ↔ t=1/7) ∧ (0<gain ↔ 1/7<t) := by
  constructor
  · intro p q u hp hq room hu E s stop peek
    have eq : stop-peek=p*q*(p*u+(1-q)*(1-u)) := by
      dsimp [stop,peek,E,s]; simp [max_eq_right hu.1.le,max_eq_right hu.2.le,
        max_eq_left hu.1.le,max_eq_left hu.2.le]; ring
    exact ⟨eq ▸ mul_pos (mul_pos hp hq) (add_pos (mul_pos hp hu.1)
      (mul_pos (by linarith) (sub_pos.mpr hu.2))),eq⟩
  · intro t box E s stop peek gain
    have ht := box.1; have cap := box.2
    have mono {f g : Fin 4 → ℝ} (h : ∀ i,f i≤g i) : E f≤E g := by
      dsimp only [E]
      exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h 0) ht.le)
        (mul_le_mul_of_nonneg_left (h 1) ht.le)) (mul_le_mul_of_nonneg_left (h 2) (by linarith)))
        (mul_le_mul_of_nonneg_left (h 3) ht.le)
    let m := E s; let B := fun v : ℝ => E fun i => max (s i) v
    have opt : IsGreatest {v : ℝ | ∃ f g,v=stop f g} (B (B m)) :=
      twoStops E s (fun _ _ h => mono h)
    have mu : m=3/4-7*t/12 := by norm_num [m,E,s]; ring
    have off : peek=3/4+t/2-5*t^2/4 := by norm_num [peek,E,s]; ring
    have b1 : B m=if t≤1/7 then 3/4+t/4-7*t^2/6 else 3/4+t/6-7*t^2/12 := by
      change t*max 0 m+t*max (2/3) m+(1-3*t)*max (3/4) m+t*max 1 m=_
      rw [max_eq_right (show 0≤m by linarith),max_eq_left (show m≤3/4 by linarith),
        max_eq_left (show m≤1 by linarith)]
      by_cases h : t≤1/7
      · rw [ite_eq_left h,max_eq_right (show 2/3≤m by linarith),mu]; ring
      · rw [ite_eq_right h,max_eq_left (show m≤2/3 by linarith),mu]; ring
    have a : 3/4≤B m := by
      rw [b1]; split_ifs with h
      · nlinarith only [ht,mul_nonneg ht.le (show 0≤1-7*t by linarith)]
      · nlinarith only [ht,mul_nonneg ht.le (show 0≤1-4*t by linarith)]
    have b : B m≤1 := by rw [b1]; split_ifs <;> nlinarith only [cap,sq_nonneg t]
    have b2 : B (B m) = peek+gain := by
      change t*max 0 (B m)+t*max (2/3) (B m)+(1-3*t)*max (3/4) (B m)+t*max 1 (B m)=_
      rw [max_eq_right (by linarith),max_eq_right (by linarith),max_eq_right a,max_eq_left b,
        b1,off]; dsimp only [gain]; split_ifs <;> ring
    rw [b2] at opt; refine ⟨opt,?_⟩
    have pos : 0<t*(t+1)/12 := by positivity
    have sq : 0<t^2/6 := by positivity
    dsimp only [gain]; split_ifs with h
    · rw [show t^2*(7*t-1)/6=(t^2/6)*(7*t-1) by ring]
      rcases lt_or_eq_of_le h with l|e
      · have neg := mul_neg_of_pos_of_neg sq (show 7*t-1<0 by linarith)
        exact ⟨iff_of_true neg l,iff_of_false neg.ne l.ne,iff_of_false neg.not_gt l.not_gt⟩
      · subst t; norm_num
    · rw [show t*(7*t-1)*(t+1)/12=(t*(t+1)/12)*(7*t-1) by ring]
      have live := mul_pos pos (show 0<7*t-1 by linarith); have lt := lt_of_not_ge h
      exact ⟨iff_of_false live.not_gt lt.not_gt,iff_of_false live.ne' lt.ne',iff_of_true live lt⟩

end MathlibExt.Probability
