/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

private lemma av3 (f : BoolCube 3 → ℝ) :
    (𝔼 x,f x)=(∑ a : Bool,∑ b : Bool,∑ c : Bool,f ![a,b,c])/8 := by
  have split {k : ℕ} (v : BoolCube (k+1) → ℝ) : (∑ x,v x)=∑ b : Bool,∑ y,v (Fin.cons b y) := by
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp v,Fintype.sum_prod_type]; rfl
  have eq (a b c : Bool) (u : Fin 0 → Bool) :
      Fin.cons (α := fun _ : Fin 3 => Bool) a (Fin.cons b (Fin.cons c u))=![a,b,c] := by
    funext i; fin_cases i <;> rfl
  rw [expect_eq_sum_div_two_pow,split]; simp_rw [split (k := 1),split (k := 0),eq]; norm_num

/-- **The revealment-weighted Boolean variance bound fails for real leaf scores.**
On three fair bits the root queries bit 2. Its false branch reads bit 1, then bit 0 only
if bit 1 is false; its true branch reads bit 0, then bit 1 only if bit 0 is true. With
inputs $(x_0,x_1,x_2)$ in lexicographic order, $x_0$ most significant and false before
true, the eight scores are $b+a v$ for $v=(0,0,0,0,2,2,0,1)$. For all real $a,b$ the
variance equals the revealment-weighted sum of quadratic influences plus $a^2/64$, so it
is strictly larger whenever $a \ne 0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.47, pp. 243–244, which asks for a real-valued counterexample
to the Boolean OSSS inequality. The tree has the shape of the source's Figure 8.2 (p. 244);
its leaf scores and the exact gap $a^2/64$ are derived here. -/
theorem real_revealment_separation (a b : ℝ) :
    let leaf := fun (v : ℝ) (_ : BoolCube 3) => (b+a*v, (∅ : Finset (Fin 3)))
    let ask := fun (i : Fin 3) (l r : BoolCube 3 → ℝ × Finset (Fin 3)) (x : BoolCube 3) =>
      let res := if x i then r x else l x
      (res.1, insert i res.2)
    let run := ask 2 (ask 1 (ask 0 (leaf 0) (leaf 2)) (leaf 0))
      (ask 0 (leaf 0) (ask 1 (leaf 2) (leaf 1)))
    let f := fun x => (run x).1
    let q := fun i => 𝔼 x, if i ∈ (run x).2 then (1:ℝ) else 0
    boolVariance f = (∑ i, q i * boolInfluence f i) + a^2/64 ∧
      (a ≠ 0 → (∑ i, q i * boolInfluence f i) < boolVariance f) := by
  intro leaf ask run f q
  have eq : boolVariance f=(∑ i,q i*boolInfluence f i)+a^2/64 := by
    rw [boolVariance_eq_expect_sq_sub_sq]; simp only [boolInfluence,q,av3]
    simp only [Fin.sum_univ_three,Fintype.sum_bool]
    norm_num [f,run,ask,leaf,flipCoord,Function.update,Matrix.cons_val_succ]; ring
  exact ⟨eq,fun ne => by rw [eq]; linarith [sq_pos_of_ne_zero ne]⟩

end BooleanCube
