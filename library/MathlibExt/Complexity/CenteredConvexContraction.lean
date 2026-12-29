/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real Set

private lemma convexAbsPow {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ univ (fun x : ℝ => |x|^q) := by
  refine ⟨convex_univ,?_⟩; intro x _ y _ a b ha hb h
  simp only [smul_eq_mul]
  have tri : |a*x+b*y| ≤ a*|x|+b*|y| := by
    simpa [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  exact (rpow_le_rpow (abs_nonneg _) tri (by linarith)).trans
    ((convexOn_rpow hq).2 (abs_nonneg x) (abs_nonneg y) ha hb h)

/-- **Shrinking deviations lowers all convex tests exactly for centered finitely supported real
laws.**
For finitely many nonnegative weights $w_i$ summing to one, consider the mean of $G(b+rX_i)$.
For every convex real $G$ and every offset $b$, these means are nondecreasing for $r\ge0$ if and
only if the weighted mean of $X$ is zero. Thus, when the weighted mean is zero, for every real
$q\ge1$ an upper bound for the $q$th absolute moment at any multiplier remains valid at every
smaller nonnegative one.
Atoms of zero probability are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.11(a–c), p. 272. With $G(x)=|x|^q$, the forward direction
and the moment comparison are the finitely supported case of Exercise 9.11(a,b), same-exponent
affine hypercontractivity of centered variables. The exercise does not state the extension to all
convex $G$ or the converse. -/
theorem centered_convex_contraction {I : Type*} [Fintype I] (w X : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (norm : ∑ i, w i = 1) :
    let E := fun (G : ℝ → ℝ) (b r : ℝ) => ∑ i,w i*G (b+r*X i)
    ((∑ i,w i*X i)=0 ↔ ∀ G : ℝ → ℝ, ConvexOn ℝ univ G → ∀ b, MonotoneOn (E G b) (Ici 0)) ∧
      ((∑ i,w i*X i)=0 → ∀ q ≥ (1:ℝ), ∀ b M r s : ℝ, 0 ≤ r → r ≤ s →
        E (fun x => |x|^q) b s ≤ M → E (fun x => |x|^q) b r ≤ M) := by
  intro E
  have forward (hz : (∑ i,w i*X i)=0) (G : ℝ → ℝ) (cv : ConvexOn ℝ univ G) b :
      MonotoneOn (E G b) (Ici 0) := by
    intro r hr s hs rs; change 0≤r at hr; change 0≤s at hs
    obtain h|sp := hs.eq_or_lt
    · have e : r=s := by linarith
      rw [e]
    let t := r/s; have tp : 0≤t := div_nonneg hr hs; have up : t≤1 := (div_le_one sp).mpr rs
    have mean : (∑ i,w i*(b+s*X i))=b := by
      simp_rw [mul_add,← mul_assoc,show ∀ i,w i*s*X i=s*(w i*X i) by intro i; ring,
        sum_add_distrib,← sum_mul,← mul_sum,norm,hz]; ring
    have j := cv.map_sum_le (t := Finset.univ) (fun i _ => hw i) norm
      (fun i _ => mem_univ (b+s*X i)); simp only [smul_eq_mul,mean] at j
    have one i : G (b+r*X i) ≤ (1-t)*G b+t*G (b+s*X i) := by
      have a := cv.2 (mem_univ b) (mem_univ (b+s*X i)) (sub_nonneg.mpr up) tp (by ring : 1-t+t=1)
      simp only [smul_eq_mul] at a; convert a using 2; dsimp [t]; field_simp; ring
    have hle := sum_le_sum (s := Finset.univ) fun i _ => mul_le_mul_of_nonneg_left (one i) (hw i)
    dsimp only [E]; apply hle.trans
    simp_rw [mul_add,
      show ∀ i,w i*(t*G (b+s*X i))=t*(w i*G (b+s*X i)) by intro i; ring,
      sum_add_distrib,← sum_mul,← mul_sum,norm,one_mul]
    nlinarith only [mul_le_mul_of_nonneg_left j (sub_nonneg.mpr up)]
  refine ⟨⟨forward,?_⟩,?_⟩
  · intro h; have A := h id (convexOn_id convex_univ) 0 (show (0:ℝ)∈Set.Ici 0 by simp)
      (show (1:ℝ)∈Set.Ici 0 by simp) zero_le_one
    have cv : ConvexOn ℝ univ (fun x : ℝ => -x) := by
      refine ⟨convex_univ,?_⟩; intro x _ y _ a b _ _ _; simp [smul_eq_mul]
    have B := h _ cv 0 (show (0:ℝ)∈Set.Ici 0 by simp) (show (1:ℝ)∈Set.Ici 0 by simp) zero_le_one
    simp [E] at A B; linarith
  · intro hz q hq b M r s hr rs h
    exact (forward hz _ (convexAbsPow hq) b hr (hr.trans rs) rs).trans h

end MathlibExt.Complexity
