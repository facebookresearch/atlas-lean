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
public import Mathlib.Analysis.Convex.Jensen

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

private lemma jensen {R : Type*} [Fintype R] [Nonempty R] (g : R → ℝ) (ψ : ℝ → ℝ)
    (cv : ConvexOn ℝ Set.univ ψ) : ψ (𝔼 i,g i) ≤ 𝔼 i,ψ (g i) := by
  let w := (Fintype.card R : ℝ)⁻¹
  have sum : (∑ _ : R,w)=1 := by simp [w,Fintype.card_ne_zero]
  simpa only [smul_eq_mul, ← mul_sum,Fintype.expect_eq_sum_div_card,w,div_eq_inv_mul] using
    cv.map_sum_le (w := fun _ => w) (p := g) (fun _ _ => by dsimp [w]; positivity) sum
      (fun _ _ => Set.mem_univ _)

private lemma one {R : Type*} [Fintype R] [Nonempty R] (X : R → ℝ) (zero : (𝔼 a, X a) = 0)
    (ψ : ℝ → ℝ) (cv : ConvexOn ℝ Set.univ ψ) (a b : ℝ) :
    (𝔼 u,ψ (a+b*(X u/2))) ≤ 𝔼 v : Bool × R,ψ (a+b*(if v.1 then X v.2 else -X v.2)) := by
  have split (g : Bool × R → ℝ) : (𝔼 v,g v)=((𝔼 t,g (true,t))+(𝔼 t,g (false,t)))/2 := by
    rw [← univ_product_univ,expect_product,Fintype.expect_eq_sum_div_card,Fintype.sum_bool]
    norm_num
  let V (u : R) (v : Bool × R) := if v.1 then X u else -X v.2
  have m u : (𝔼 v,(a+b*V u v))=a+b*(X u/2) := by
    rw [expect_add_distrib,Fintype.expect_const, ← mul_expect,split]
    simp [V,zero,expect_neg_distrib]
  have h := expect_le_expect (s := univ) (fun u _ => jensen (fun v => a+b*V u v) ψ cv)
  simp_rw [m] at h; apply h.trans_eq; rw [split]; simp_rw [split (fun v => ψ (a+b*V _ v))]
  simp only [V,ite_true,Bool.false_eq_true,ite_false,Fintype.expect_const, ← expect_div,
    expect_add_distrib]

private lemma headMean {R : Type*} [Fintype R] {n : ℕ} (F : (Fin (n + 1) → R) → ℝ) :
    (𝔼 x,F x) = 𝔼 a : R,𝔼 t : Fin n → R,F (Fin.cons a t) := by
  rw [← expect_product',univ_product_univ]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ => R)) _ F (fun _ => rfl)).symm

/-- **Random signs dominate half-strength centered inputs for convex tests.**
Take $n$ independent real inputs, each obtained from its own mean-zero generator on a
finite nonempty uniform seed set. Let $F$ be affine in each coordinate when the others
are fixed, and let $\psi$ be a convex real test function. Its expected value on $F$ with
every input halved is at most its expected value on $F$ with each input multiplied by a
fresh independent fair sign. Neither symmetric inputs nor a common input law is needed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Lemma 10.15, p. 290, and Theorem 10.42, equation (10.16), pp. 302–303. The
book compares norms under half-strength inputs and sign randomization. The comparison for
arbitrary convex tests of separately affine scores on finite generators is proved here. -/
theorem half_signal_convex_order {R : Type*} [Fintype R] [Nonempty R] (n : ℕ) (X : Fin n → R → ℝ)
    (center : ∀ i, (𝔼 a, X i a) = 0) (F : (Fin n → ℝ) → ℝ)
    (aff : ∀ i x, ∃ a b : ℝ, ∀ t, F (Function.update x i t) = a + b * t)
    (ψ : ℝ → ℝ) (cv : ConvexOn ℝ Set.univ ψ) :
    (𝔼 u : Fin n → R, ψ (F (fun i => X i (u i)/2))) ≤
      𝔼 v : Fin n → Bool × R, ψ (F (fun i => if (v i).1 then X i (v i).2 else -X i (v i).2)) := by
  induction n with
  | zero => simp [Subsingleton.elim (α := Fin 0 → ℝ) _ (fun _ => 0)]
  | succ n ih =>
    let G (a : ℝ) (t : Fin n → ℝ) := F (Fin.cons a t)
    let lo (u : Fin n → R) i := X i.succ (u i)/2
    let hi (v : Fin n → Bool × R) i := if (v i).1 then X i.succ (v i).2 else -X i.succ (v i).2
    let signed (p : Bool × R) := if p.1 then X 0 p.2 else -X 0 p.2
    have slice a : (𝔼 u, ψ (G a (lo u))) ≤ 𝔼 v, ψ (G a (hi v)) := by
      apply ih (X ∘ Fin.succ) (fun i => center i.succ) (G a)
      intro i x; obtain ⟨s,t,h⟩ := aff i.succ (Fin.cons a x)
      exact ⟨s,t,fun b => by simpa [G,Fin.cons_update] using h b⟩
    have first v : (𝔼 u,ψ (G (X 0 u/2) (hi v))) ≤ 𝔼 p,ψ (G (signed p) (hi v)) := by
      obtain ⟨a,b,h⟩ := aff 0 (Fin.cons 0 (hi v)); simp only [Fin.update_cons_zero] at h
      simpa only [G,h,signed] using one (X 0) (center 0) ψ cv a b
    have left (a : R) (u : Fin n → R) :
        (fun i => X i (Fin.cons (α := fun _ => R) a u i)/2) = Fin.cons (X 0 a/2) (lo u) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    have right (a : Bool × R) (v : Fin n → Bool × R) :
        (fun i => if (Fin.cons (α := fun _ => Bool × R) a v i).1
          then X i (Fin.cons (α := fun _ => Bool × R) a v i).2
          else -X i (Fin.cons (α := fun _ => Bool × R) a v i).2) =
          Fin.cons (signed a) (hi v) := by
      funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [headMean,headMean (R := Bool × R)]
    simp_rw [left,right]
    change (𝔼 a,𝔼 u,ψ (G (X 0 a/2) (lo u))) ≤ 𝔼 p,𝔼 v,ψ (G (signed p) (hi v))
    apply (expect_le_expect (s := univ) (fun a _ => slice (X 0 a/2))).trans
    rw [expect_comm,expect_comm (f := fun p v => ψ (G (signed p) (hi v)))]
    exact expect_le_expect fun v _ => first v

end MathlibExt.Complexity
