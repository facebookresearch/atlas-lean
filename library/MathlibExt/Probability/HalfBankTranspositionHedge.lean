/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Sampling exposure under budgeted pair interchanges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan defines averaging samplers. The two-slot proposal design
with an unknown limited set of transpositions is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.HalfBankTranspositionHedge
open Finset Filter Topology

/-- **Second-moment bill for paired proposals with fixed stratum totals.** For
positive coefficients and $|d_i|<1$ the proposal fractions in stratum $i$ are
$(1+d_i)/2$ and $(1-d_i)/2$, and the coefficients absorb the stratum total and
common factor two. On the named fault
set the two score coefficients are interchanged after the design has been chosen.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan studies samplers for oracle averages. The within-pair
allocation and adverse limited interchanges define this different risk. -/
noncomputable def bill {I : Type*} [Fintype I] [DecidableEq I] (a b d : I → ℝ) (S : Finset I) :=
  ∑ i,if i∈S then b i/(1+d i)+a i/(1-d i) else a i/(1+d i)+b i/(1-d i)

/-- **Balancing every pair is minimax exactly when the swap budget is at least half the number of
strata.** In every stratum $0<b_i<a_i$: both coefficients are positive and the first-slot one
strictly exceeds its second-slot partner. When $2k$ is at least the number of strata, for a swap
budget $k$, no other interior allocation even ties the balanced bill against all allowed faults.
Below this threshold a single interior allocation strictly beats balance simultaneously for every
permissible swap set. The threshold does not depend on the size of the gaps or on their ordering
between strata.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan treats averaging through multiple oracle observations.
This budget threshold for interchanges of heterogeneous scores and its strict alternatives are
derived here. -/
theorem phase {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℝ) (k : ℕ)
    (order : ∀ i, 0 < b i ∧ b i < a i) :
    let C := ∑ i,(a i+b i); let legal := fun d : I → ℝ ↦ ∀ i,|d i|<1
    ((Fintype.card I≤2*k) → ∀ d,legal d → ((∀ S : Finset I,S.card≤k → bill a b d S≤C) ↔ d=0)) ∧
      ((2*k<Fintype.card I) → ∃ d,legal d ∧ ∀ S : Finset I,S.card≤k → bill a b d S<C) := by
  classical
  intro C legal; have pos i := (order i).1.trans (order i).2
  constructor
  · intro many d ok; constructor
    · intro safe; obtain ⟨S,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset I))
        (n:=min k (Fintype.card I)) (by simp)
      have u := safe S (size ▸ min_le_left ..); have v := safe Sᶜ (by rw [card_compl,size]; omega)
      let z := fun i ↦ (a i+b i)*(d i)^2/(1-(d i)^2)
      have den i : 0<1-(d i)^2 := by
        obtain ⟨l,r⟩ := abs_lt.mp (ok i)
        nlinarith only [mul_pos (sub_pos.mpr r) (by linarith only [l] : 0<1+d i)]
      have nn i : 0≤z i :=
        div_nonneg (mul_nonneg (add_pos (pos i) (order i).1).le (sq_nonneg _)) (den i).le
      have id : bill a b d S+bill a b d Sᶜ=2*C+2*(∑ i,z i) := by
        dsimp only [bill,C]; rw [←sum_add_distrib,mul_sum,mul_sum,←sum_add_distrib]
        apply sum_congr rfl
        intro i _; obtain ⟨lo,hi⟩ := abs_lt.mp (ok i); dsimp only [z]; simp only [mem_compl]
        split_ifs <;> field_simp [show 1+d i≠0 by linarith,
          show 1-d i≠0 by linarith,(den i).ne'] <;> ring
      have zero := (sum_eq_zero_iff_of_nonneg (s:=(univ : Finset I)) (fun i _ ↦ nn i)).mp
        (le_antisymm (by linarith only [id,u,v]) (sum_nonneg (fun i _ ↦ nn i)))
      funext i; have x := zero i (mem_univ _); dsimp only [z] at x
      rcases div_eq_zero_iff.mp x with l|l
      · have e := (mul_eq_zero.mp l).resolve_left (add_pos (pos i) (order i).1).ne'
        exact pow_eq_zero_iff (by decide : 2≠0) |>.mp e
      · exact False.elim ((den i).ne' l)
    · rintro rfl S _; simp [bill,C,add_comm]
  · intro few; let g := fun i ↦ a i-b i; have pg i : 0<g i := sub_pos.mpr (order i).2
    let d := fun (t : ℝ) i ↦ t/g i
    let sign := fun (S : Finset I) i ↦ if i∈S then (1:ℝ) else -1
    let h := fun S (t : ℝ) ↦ ∑ i,((a i+b i)*t/(g i)^2+sign S i)/(1-(d t i)^2)
    have cont S : ContinuousAt (h S) 0 := by dsimp [h,d]; fun_prop (disch := simp [(pg _).ne'])
    have start S (sz : S.card≤k) : h S 0<0 := by
      have sg i : sign S i=(if i∈S then (2:ℝ) else 0)-1 := by dsimp [sign]; split_ifs <;> norm_num
      have card : (S.card:ℝ)*2<Fintype.card I := by
        exact_mod_cast (show S.card*2<Fintype.card I by omega)
      simpa [h,d,sg,sum_sub_distrib,sum_ite_mem] using card
    have first : ∀ᶠ t in 𝓝 (0:ℝ),legal (d t) := by
      apply Filter.eventually_all.mpr; intro i
      exact (isOpen_lt ((continuous_id.div_const (g i)).abs) continuous_const).mem_nhds (by simp)
    have second : ∀ᶠ t in 𝓝 (0:ℝ),∀ S : Finset I,S.card≤k → h S t<0 := by
      apply Filter.eventually_all.mpr; intro S; by_cases e : S.card≤k
      · exact ((cont S).eventually_lt continuousAt_const (start S e)).mono fun t ht _ ↦ ht
      · exact Filter.Eventually.of_forall fun _ s ↦ False.elim (e s)
    have both := (first.and second).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
    obtain ⟨t,pt,ok,neg⟩ := (both.and (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ),0<t)).exists.imp
      (fun t e ↦ And.intro e.2 e.1)
    refine ⟨d t,ok,?_⟩; intro S sz
    have id : bill a b (d t) S-C=t*h S t := by
      dsimp only [bill,C,h]; rw [←sum_sub_distrib,mul_sum]; apply sum_congr rfl
      intro i _; have lo := (abs_lt.mp (ok i)).1; have hi := (abs_lt.mp (ok i)).2
      have den : 1-(d t i)^2≠0 := by
        nlinarith only [mul_pos (sub_pos.mpr hi) (by linarith only [lo] : 0<1+d t i)]
      have e : d t i*g i=t := div_mul_cancel₀ _ (pg i).ne'
      have alg (A B g t v : ℝ) (G : g=A-B) (ng : g≠0) (h : v*g=t) (lo : -1<v) (hi : v<1)
          (den : 1-v^2≠0) :
          (A/(1+v)+B/(1-v)-(A+B)=t*((A+B)*t/g^2-1)/(1-v^2)) ∧
          (B/(1+v)+A/(1-v)-(A+B)=t*((A+B)*t/g^2+1)/(1-v^2)) := by
        subst t; subst g
        constructor <;> field_simp [ng,show 1+v≠0 by linarith,
          show 1-v≠0 by linarith,den] <;> ring
      have z := alg _ _ _ _ _ (rfl : g i=a i-b i) (pg i).ne' e lo hi den
      dsimp only [sign]; split_ifs
      · simpa only [mul_div_assoc] using z.2
      · simpa only [mul_div_assoc,sub_eq_add_neg] using z.1
    linarith only [id,mul_neg_of_pos_of_neg pt (neg S sz)]

end MathlibExt.Probability.HalfBankTranspositionHedge
