/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private def err (a b : Bool) : ℝ := if a=b then 0 else 1
private def rev (a b : Bool) : ℝ := if a && !b then 1 else 0
private noncomputable def up {n : ℕ} (f : (Fin n → Bool) → Bool) (i : Fin n) :=
  𝔼 x : Fin n → Bool, rev (f (Function.update x i false)) (f (Function.update x i true))
private noncomputable def loss {n : ℕ} (f g : (Fin n → Bool) → Bool) := 𝔼 x,err (f x) (g x)
private lemma half {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    (𝔼 x,F x)=((𝔼 x,F (Fin.cons false x))+(𝔼 x,F (Fin.cons true x)))/2 := by
  rw [← Fintype.expect_equiv (Fin.consEquiv (fun _ => Bool)) _ F (fun _ => rfl),
    ← univ_product_univ,expect_product,Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
  simp only [Fin.consEquiv_apply,Fintype.card_bool,Nat.cast_ofNat]; ring

private lemma repair {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∃ g, Monotone g ∧ loss f g ≤ ∑ i,up f i := by
  induction n with
  | zero => exact ⟨f,fun x y _ => (congrArg f (Subsingleton.elim x y)).le,by simp [loss,err]⟩
  | succ n ih =>
    let a (x : Fin n → Bool) := f (Fin.cons false x); let b x := f (Fin.cons true x)
    obtain ⟨u,mu,eu⟩ := ih a; obtain ⟨v,mv,ev⟩ := ih b
    let g (x : Fin (n + 1) → Bool) := if x 0 then u (Fin.tail x) || v (Fin.tail x)
      else u (Fin.tail x) && v (Fin.tail x)
    have mg : Monotone g := by
      intro x y h; have htail : Fin.tail x ≤ Fin.tail y := fun j => h j.succ
      have hu := mu htail; have hv := mv htail; have hz := h 0
      have rule : ∀ i j a b c d : Bool, i≤j → a≤c → b≤d →
          (if i then a || b else a && b) ≤ (if j then c || d else c && d) := by decide
      exact rule _ _ _ _ _ _ hz hu hv
    have pt (A B U V : Bool) : err A (U && V)+err B (U || V) ≤
        err A U+err B V+2*rev A B := by
      cases A <;> cases B <;> cases U <;> cases V <;> norm_num [err,rev]
    have changeCost : loss f g ≤ (loss a u+loss b v)/2 + (𝔼 x,rev (a x) (b x)) := by
      rw [loss,half]
      simp only [g,Fin.cons_zero,Fin.tail_cons,Bool.false_eq_true,ite_false,ite_true]
      have E := expect_le_expect (s := univ) (fun x _ => pt (a x) (b x) (u x) (v x))
      simp only [expect_add_distrib, ← mul_expect] at E; dsimp only [loss,a,b] at *; linarith
    have head : up f 0 = 𝔼 x,rev (a x) (b x) := by
      rw [up,half]; simp only [Fin.update_cons_zero]; ring
    have tail i : up f i.succ=(up a i+up b i)/2 := by
      rw [up,half]; simp only [← Fin.cons_update]; rfl
    refine ⟨g,mg,changeCost.trans ?_⟩; rw [Fin.sum_univ_succ,head]
    simp_rw [tail, ← sum_div,sum_add_distrib]
    linarith

/-- **Reversed coordinate edges bound the cost of repairing a Boolean rule.**
On uniform $n$-bit strings order false below true. For each coordinate $i$, let $v_i$
be the chance, over the other bits, that changing bit $i$ from false to true changes the
output from true to false. There is a monotone Boolean rule differing from the original
on at most a fraction $\sum_i v_i$ of the inputs. Conversely every monotone rule differs
on at least $v_i/2$ of inputs for each $i$. No balance or symmetry is required.

Sources: O. Goldreich, S. Goldwasser, E. Lehman, D. Ron and A. Samorodnitsky, *Testing
monotonicity*, Combinatorica 20 (2000), 301–337, §3, proof of Theorem 2, inequality (6), p. 310,
for the repair upper bound (not read; unverified), and Proposition 3, p. 311, for the averaged
lower bound by the same endpoint argument (not read; unverified). R. O'Donnell,
[*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition,
Exercise 2.52, p. 65, for the monotonicity of coordinate sorting used in the construction. The
per-coordinate lower bound in this form is derived here. -/
theorem reversed_edge_repair {n : ℕ} (f : (Fin n → Bool) → Bool) :
    let D := fun g : (Fin n → Bool) → Bool => 𝔼 x,if f x=g x then (0:ℝ) else 1
    let V := fun i => 𝔼 x : Fin n → Bool, if f (Function.update x i false) &&
      !(f (Function.update x i true)) then (1:ℝ) else 0
    (∃ g, Monotone g ∧ D g ≤ ∑ i,V i) ∧ ∀ g, Monotone g → ∀ i, V i ≤ 2*D g := by
  intro D V; refine ⟨repair f,?_⟩; intro g mg i
  let e := Equiv.piSplitAt i (fun _ : Fin n => Bool)
  have split (h : (Fin n → Bool) → ℝ) : (𝔼 x,h x)=
      𝔼 y,(h (e.symm (false,y))+h (e.symm (true,y)))/2 := by
    rw [← Fintype.expect_equiv e.symm _ h (fun _ => rfl), ← univ_product_univ,
      expect_product,expect_comm]
    apply expect_congr rfl; intro y _; rw [Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    norm_num; ring
  have view b y c : Function.update (e.symm (b,y)) i c=e.symm (c,y) := by
    funext j; by_cases eq : j=i
    · subst j; simp [e,Equiv.piSplitAt]
    · simp [e,Equiv.piSplitAt,eq]
  change up f i ≤ 2*loss f g; rw [up,loss,split,split (fun x => err (f x) (g x)),mul_expect]
  apply expect_le_expect; intro y _; simp only [view]
  have m : g (e.symm (false,y)) ≤ g (e.symm (true,y)) := by
    apply mg; intro j; by_cases h : j=i <;> simp [e,Equiv.piSplitAt,h]
  generalize f (e.symm (false,y)) = a; generalize f (e.symm (true,y)) = b
  generalize hu : g (e.symm (false,y))=u at *; generalize hv : g (e.symm (true,y))=v at *
  cases a <;> cases b <;> cases u <;> cases v <;> norm_num [rev,err] at *; contradiction

end MathlibExt.Complexity
