/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Decay of distinct-label observables under empirical resampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling, p. 24; §4.1.1, collision probability, p. 85. Vadhan uses
independent sampling from a finite domain and the pair collision statistic. The resampling
generation operator and its action on higher-order distinct-label tests are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.ResampledTripleDiversityDecay
open Finset
open scoped BigOperators
variable {I K A : Type*} [Fintype I] [Nonempty I] [Fintype K] [DecidableEq K] [DecidableEq I]

/-- **Distinct-label panel test.** For each position of a finite test, draw one slot of a nonempty
finite panel, independently and uniformly with replacement, and average the ordered payoff. The
theorem below uses payoffs zero on repeated labels; values at distinct tuples may be signed or
asymmetric.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling, p. 24; §4.1.1, collision probability, p. 85. Vadhan studies
independent sampling from finite sets. This readout uses the empirical output labels of a panel.
-/
noncomputable def test (w : (K → A) → ℝ) (x : I → A) := 𝔼 f : K → I,w (x ∘ f)

/-- **Decay under repeated uniform resampling.** Each new panel has the same positive finite size,
and in each generation every child draws its parent independently and uniformly, afresh given the
history. For an ordered payoff supported on distinct labels, averaging the new panel test multiplies
its old value by the probability that the test selects distinct slots of the new panel, before
tracing them to their parents. After $t$ generations the multiplier is its $t$-th power. Taking
three test positions and the indicator of three distinct labels gives the triple diversity law. The
statement includes a test larger than the panel and the empty test.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite oracle sampling, p. 24; §4.1.1, collision probability, p. 85. Vadhan uses iid
oracle queries and defines pair collision probability. The higher-order distinct-label test and
its exact generational decay are proved here. -/
theorem decay (w : (K → A) → ℝ) (vanish : ∀ f, ¬Function.Injective f → w f = 0) :
    let T := fun (h : (I → A) → ℝ) x ↦ 𝔼 r : I → I,h (x ∘ r)
    let Z := (Fintype.card (K ↪ I):ℝ)/Fintype.card (K → I)
    (∀ x,T (test w) x=Z*test w x) ∧ ∀ t x,(T^[t]) (test w) x=Z^t*test w x := by
  classical
  intro T Z
  have project (u : K ↪ I) (g : (K → I) → ℝ) : (𝔼 r : I → I,g (r ∘ u))=𝔼 a,g a := by
    let P := Set.range u
    let e : (I → I) ≃ (K → I) × ((↥Pᶜ) → I) :=
      (Equiv.piEquivPiSubtypeProd (fun i ↦ i ∈ P) (fun _ ↦ I)).trans
        ((u.toEquivRange.symm.arrowCongr (Equiv.refl I)).prodCongr (Equiv.refl _))
    have calcEq := Fintype.expect_equiv e (fun r : I → I ↦ g (r ∘ u)) (fun z ↦ g z.1) (fun _ ↦ rfl)
    rw [calcEq,Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.card_prod]
    simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
    rw [← mul_sum,Fintype.expect_eq_sum_div_card]
    field_simp
  have one x : T (test w) x=Z*test w x := by
    dsimp only [T,test]; rw [expect_comm]
    have cell (f : K → I) :
        (𝔼 r : I → I,w ((x ∘ r) ∘ f))=if Function.Injective f then test w x else 0 := by
      split_ifs with h
      · exact project ⟨f,h⟩ (fun a ↦ w (x ∘ a))
      · have zero r : w ((x ∘ r) ∘ f)=0 := vanish _ (fun inj ↦ h inj.of_comp)
        simp only [zero,Fintype.expect_const]
    simp_rw [cell]; rw [Fintype.expect_eq_sum_div_card,← sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    let s := univ.filter (fun f : K → I ↦ Function.Injective f)
    let e : (↥s) ≃ (K ↪ I) :=
      { toFun := fun f ↦ ⟨f.val,(mem_filter.mp f.property).2⟩
        invFun := fun f ↦ ⟨f,mem_filter.mpr ⟨mem_univ _,f.injective⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have size : s.card=Fintype.card (K ↪ I) := by simpa using Fintype.card_congr e
    change (s.card:ℝ)*test w x/(Fintype.card (K → I):ℝ)=Z*test w x
    rw [size]; dsimp [Z]; ring
  refine ⟨one,?_⟩; intro t; induction t with
  | zero => intro x; simp
  | succ t ih =>
    intro x; rw [Function.iterate_succ_apply']
    change (𝔼 r : I → I,(T^[t]) (test w) (x ∘ r))=_; simp_rw [ih]
    have factor (v : (I → I) → ℝ) : (𝔼 r,Z^t*v r)=Z^t*(𝔼 r,v r) := by
      simp only [Fintype.expect_eq_sum_div_card,← mul_sum]; ring
    rw [factor]; change Z^t*T (test w) x=_; rw [one,pow_succ]; ring

end MathlibExt.Probability.ResampledTripleDiversityDecay
