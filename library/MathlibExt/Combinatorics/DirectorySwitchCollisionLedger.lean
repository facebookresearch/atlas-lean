/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.LimitTheorem
import Mathlib.Tactic

/-!
# Coordinated directory changes and collision counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67; Problem 3.6, frequency moments, pp. 75–76.
Vadhan discusses dictionary collisions and the second frequency moment. The two-directory switch
protocol and collision comparison are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DirectorySwitchCollisionLedger
open Finset
open SimpleGraph.GraphLimitsWanted (labelCount)
variable {I B Ω : Type*} [Fintype I] [Fintype B] [Fintype Ω] [DecidableEq B]

/-- **One bucket's load.** Count keys whose current address is the given bucket,
using real-valued counts to allow averages across migration schedules.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67; Problem 3.6, frequency moments, pp. 75–76.
Vadhan studies dictionary addresses and frequency moments. The load is the number `labelCount` of
keys labelled by the bucket. -/
noncomputable abbrev load (a : I → B) (b : B) : ℝ := labelCount a b

/-- **Collision cost of a partly synchronized directory switch.** There are finitely many keys and
buckets. At each random schedule, every key uses either its old or its new address. Assume a
normalized schedule law, a common marginal switch probability $t$ and a common joint switch
probability $u$ for distinct keys. Compared with switching everyone at once with probability $t$,
the excess expected ordered collision count is $(t-u)(D-L)$, where $D$ is twice the number of
address changes and $L$ is the squared load displacement. If $u<t$ this determines the sign and
equality exactly. Bucket loads need not be balanced and no higher-order independence is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, dictionary hashing and collisions, pp. 66–67; Problem 3.6, frequency moments, pp. 75–76.
Vadhan discusses dictionary collisions and squared frequencies. The correlated switch comparison
and its exact sign criterion are proved here. -/
theorem migration (a z : I → B) (p : Ω → ℝ) (move : Ω → I → Bool)
    (unit : (∑ s, p s) = 1) (t u : ℝ)
    (one : ∀ i, (∑ s, p s * (if move s i then 1 else 0)) = t)
    (two : ∀ i j, i ≠ j → (∑ s, p s * (if move s i && move s j then 1 else 0)) = u) :
    let table := fun s i ↦ if move s i then z i else a i
    let coll := fun h : I → B ↦ (∑ b,(load h b)^2)-(Fintype.card I:ℝ)
    let drift := ∑ b,(load z b-load a b)^2
    let twice := 2*((univ.filter (fun i ↦ a i≠z i)).card:ℝ)
    let excess := (∑ s,p s*coll (table s))-((1-t)*coll a+t*coll z)
    excess=(t-u)*(twice-drift) ∧ (u<t → (0≤excess ↔ drift≤twice) ∧ (excess=0 ↔ drift=twice)) := by
  classical
  intro table coll drift twice excess
  let v := fun (b : B) (i : I) ↦ (if z i=b then (1:ℝ) else 0)-(if a i=b then 1 else 0)
  let m := fun (s : Ω) (i : I) ↦ if move s i then (1:ℝ) else 0
  let d := fun b ↦ ∑ i,v b i; let x := fun s b ↦ ∑ i,m s i*v b i
  have dl b : d b=load z b-load a b := by simp [d,v,load,labelCount,sum_sub_distrib]
  have row s b : load (table s) b=load a b+x s b := by
    dsimp [load,labelCount,x]; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
    cases h : move s i <;> simp [table,m,v,h]
  have mx b : (∑ s,p s*x s b)=t*d b := by
    dsimp [x,d]; simp_rw [mul_sum,← mul_assoc]; rw [sum_comm]; apply sum_congr rfl
    intro i _; rw [← sum_mul]; change (∑ s,p s*(if move s i then 1 else 0))*_=_; rw [one]
  have mom i j : (∑ s,p s*(m s i*m s j))=(if i=j then t else u) := by
    have same s : m s i*m s j=if move s i && move s j then 1 else 0 := by
      cases h : move s i <;> cases k : move s j <;> simp [m,h,k]
    by_cases eq : i=j
    · subst j; simpa [same] using one i
    · simp_rw [same]; rw [ite_eq_right eq,two i j eq]
  have xx b : (∑ s,p s*(x s b)^2)=u*(d b)^2+(t-u)*(∑ i,(v b i)^2) := by
    have expand s : (x s b)^2=∑ i,∑ j,(m s i*m s j)*(v b i*v b j) := by
      dsimp [x]; rw [sq,sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum]
      exact sum_congr rfl (fun j _ ↦ by ring)
    have mixed i j : (∑ s,p s*((m s i*m s j)*(v b i*v b j)))=
        (if i=j then t else u)*(v b i*v b j) := by
      simp_rw [← mul_assoc (p _) _ (v b i*v b j),← sum_mul,mom]
    simp_rw [expand,mul_sum]; rw [sum_comm]; conv_lhs => arg 2; ext i; rw [sum_comm]
    simp_rw [mixed]
    have terms i j : (if i=j then t else u)*(v b i*v b j)=
        u*(v b i*v b j)+(if j=i then (t-u)*(v b i)^2 else 0) := by
      by_cases eq : i=j; · subst j; simp; ring
      simp [eq,Ne.symm eq]
    simp_rw [terms,sum_add_distrib]; simp only [sum_ite_eq',mem_univ,ite_true]; dsimp [d]
    simp_rw [← mul_sum]; rw [sq,sum_mul]
  have bucket b : (∑ s,p s*(load (table s) b)^2)-((1-t)*(load a b)^2+t*(load z b)^2)=
      (t-u)*((∑ i,(v b i)^2)-(d b)^2) := by
    have cell s : p s*(load (table s) b)^2=
        p s*(load a b)^2+2*load a b*(p s*x s b)+p s*(x s b)^2 := by
      rw [row]; ring
    simp_rw [cell,sum_add_distrib,← sum_mul,← mul_sum,unit,one_mul,xx,mx]
    have rel := dl b; rw [show load z b=load a b+d b by linarith only [rel]]; ring
  have per i : (∑ b,(v b i)^2)=if a i=z i then 0 else 2 := by
    by_cases eq : a i=z i; · simp [v,eq]
    have e b : (v b i)^2=(if b=z i then 1 else 0)+(if b=a i then 1 else 0) := by
      by_cases az : b=z i
      · subst b; simp [v,eq,Ne.symm eq]
      · by_cases aa : b=a i
        · subst b; norm_num [v,eq,Ne.symm eq]
        · simp [v,az,aa,Ne.symm az,Ne.symm aa]
    simp_rw [e,sum_add_distrib]; norm_num [eq]
  have total : (∑ b,∑ i,(v b i)^2)=twice := by
    rw [sum_comm]; simp_rw [per]; dsimp only [twice]
    have form i : (if a i=z i then (0:ℝ) else 2)=if a i≠z i then 2 else 0 := by
      split_ifs <;> simp_all
    simp_rw [form,← sum_filter]; simp; ring
  have gap : excess=(t-u)*(twice-drift) := by
    dsimp only [excess,coll]; simp_rw [mul_sub,mul_sum,sum_sub_distrib,← sum_mul,unit,one_mul]
    rw [sum_comm]; have e := sum_congr (s₁ := univ) rfl (fun b _ ↦ bucket b)
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at e
    simp only [total,dl] at e
    dsimp only [drift]; simp only [← mul_sum]; linear_combination e
  refine ⟨gap,?_⟩; intro lt; rw [gap]; constructor
  · rw [mul_nonneg_iff_of_pos_left (sub_pos.mpr lt),sub_nonneg]
  · rw [mul_eq_zero,or_iff_right (sub_pos.mpr lt).ne',sub_eq_zero,eq_comm]

end MathlibExt.Combinatorics.DirectorySwitchCollisionLedger
