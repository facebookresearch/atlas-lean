/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.QuadraticAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Gaussian codifferent and the conductor of a Gaussian order

We use the coordinates $x+yi$ in the rational quadratic algebra with $i^2=-1$.

## References

* A. Sutherland, MIT 18.785, Fall 2021, [Lecture 2](https://math.mit.edu/classes/18.785/2021fa/LectureNotes2.pdf),
  Example 2.21, p. 7; [Lecture 12](https://math.mit.edu/classes/18.785/2021fa/LectureNotes12.pdf),
  Definition 12.2, p. 1, and Example 12.13, p. 4.
-/

namespace MetaMathlibExt

private abbrev G := QuadraticAlgebra ℚ (-1) 0
private def zi (a b : ℤ) : G := ⟨a,b⟩

/-- **The Gaussian order of conductor $f$.** In $\mathbb Q(i)$ this is the set of elements
$a+fbi$ with $a,b$ integral. At $f=1$ it gives the full Gaussian integer lattice.

Source: A. Sutherland, [MIT 18.785, Lecture 2](https://math.mit.edu/classes/18.785/2021fa/LectureNotes2.pdf),
Fall 2021, Example 2.21, p. 7; the parameterized description extends the displayed $f=2$ case. -/
@[expose] public def gaussianOrderLattice (f : ℕ) : Set (QuadraticAlgebra ℚ (-1) 0) :=
  {z | ∃ a b : ℤ, z.re = a ∧ z.im = (f:ℚ)*b}

private lemma mem_full (x : G) : x ∈ gaussianOrderLattice 1 ↔ ∃ a b : ℤ, x = zi a b := by
  constructor
  · rintro ⟨a,b,h,k⟩; exact ⟨a,b,by ext <;> simp_all [zi]⟩
  · rintro ⟨a,b,rfl⟩; exact ⟨a,b,rfl,by simp [zi]⟩

private lemma re_prod (x y : G) : (x*y).re = x.re*y.re - x.im*y.im := by
  simp [QuadraticAlgebra.re_mul]; ring

private lemma im_prod (x y : G) : (x*y).im = x.re*y.im + x.im*y.re := by
  simp [QuadraticAlgebra.im_mul]

private lemma re_scale (f : ℕ) (x : G) : ((f:G)*x).re = f*x.re := by simp
private lemma im_scale (f : ℕ) (x : G) : ((f:G)*x).im = f*x.im := by simp
private lemma one_mem_full : (1:G) ∈ gaussianOrderLattice 1 :=
  (mem_full _).2 ⟨1,0,by ext <;> simp [zi]⟩
private lemma i_mem_full : zi 0 1 ∈ gaussianOrderLattice 1 := (mem_full _).2 ⟨0,1,rfl⟩

/-- **The colon of a Gaussian conductor ideal.** Let $B=\mathbb Z[i]$, $f>0$ and
$A=\mathbb Z+fi\mathbb Z$. In $\mathbb Q(i)$, the elements $x$ satisfying $xfB\subseteq A$
are exactly $B$. Thus $(A:fB)=B$; this includes $(\mathbb Z[2i]:2\mathbb Z[i])=\mathbb Z[i]$.

Source: A. Sutherland, [MIT 18.785, Lecture 2](https://math.mit.edu/classes/18.785/2021fa/LectureNotes2.pdf),
Fall 2021, Example 2.21, p. 7. The formula for all positive conductors is derived here. -/
public theorem gaussian_order_conductor_colon {f : ℕ} (hf : 0 < f) :
    {x : QuadraticAlgebra ℚ (-1) 0 | ∀ y ∈ gaussianOrderLattice 1,
      x*((f : QuadraticAlgebra ℚ (-1) 0)*y) ∈ gaussianOrderLattice f} = gaussianOrderLattice 1 := by
  ext x; constructor
  · intro H
    obtain ⟨a,b,_,hb⟩ := H 1 one_mem_full
    obtain ⟨c,d,_,hd⟩ := H (zi 0 1) i_mem_full
    have hfi : (f:ℚ) ≠ 0 := by exact_mod_cast hf.ne'
    rw [im_prod,re_scale,im_scale] at hb hd
    change x.re*(f*0)+x.im*(f*1)=(f:ℚ)*b at hb
    simp only [zi,Int.cast_zero,Int.cast_one,mul_zero,mul_one,add_zero,zero_add] at hb hd
    exact ⟨d,b,mul_left_cancel₀ hfi (by linarith),by simpa using mul_left_cancel₀ hfi (by linarith :
      (f:ℚ)*x.im = f*b)⟩
  · intro hx y hy; obtain ⟨a,b,rfl⟩ := (mem_full x).1 hx
    obtain ⟨c,d,rfl⟩ := (mem_full y).1 hy
    refine ⟨(f:ℤ)*(a*c-b*d),a*d+b*c,?_,?_⟩ <;>
      simp only [re_prod,im_prod,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,zi,
        Int.cast_mul,Int.cast_add,Int.cast_sub,
        Int.cast_natCast] <;> ring

/-- **The codifferent of the Gaussian integers.** A rational Gaussian number $x$ has
$\operatorname{Tr}_{\mathbb Q(i)/\mathbb Q}(xy)\in\mathbb Z$ for every Gaussian integer $y$
if and only if $2x$ is a Gaussian integer. Thus the trace-dual lattice is $\frac12\mathbb Z[i]$.

Source: A. Sutherland, [MIT 18.785, Lecture 12](https://math.mit.edu/classes/18.785/2021fa/LectureNotes12.pdf),
Fall 2021, Definition 12.2, p. 1, and Example 12.13, p. 4. The explicit dual lattice is derived
here from the trace pairing on the basis $(1,i)$. -/
public theorem gaussian_trace_dual_iff (x : QuadraticAlgebra ℚ (-1) 0) :
    (∀ y ∈ gaussianOrderLattice 1, ∃ k : ℤ, Algebra.trace ℚ _ (x*y) = (k:ℚ)) ↔
      2*x ∈ gaussianOrderLattice 1 := by
  have ht (y : G) : Algebra.trace ℚ G (x*y) = 2*(x.re*y.re-x.im*y.im) := by
    rw [Algebra.trace_quadraticAlgebra_apply,QuadraticAlgebra.trace_def,re_prod]; ring
  constructor
  · intro H; obtain ⟨k,hk⟩ := H 1 one_mem_full; obtain ⟨l,hl⟩ := H (zi 0 1) i_mem_full
    rw [ht] at hk hl
    change 2*(x.re*1-x.im*0) = k at hk; simp [zi] at hk hl
    refine ⟨k,-l,?_,?_⟩
    · simpa using (re_scale 2 x).trans hk
    · rw [show (2:G) = ((2:ℕ):G) by rfl,im_scale]; push_cast; linarith
  · rintro ⟨a,b,ha,hb⟩ y hy; obtain ⟨c,d,rfl⟩ := (mem_full y).1 hy
    refine ⟨a*c-b*d,?_⟩
    change (((2:ℕ):G)*x).re = (a:ℚ) at ha
    change (((2:ℕ):G)*x).im = (1:ℚ)*b at hb
    rw [re_scale] at ha; rw [im_scale] at hb; rw [ht]; dsimp [zi]; push_cast
    linear_combination (c:ℚ)*ha - (d:ℚ)*hb

end MetaMathlibExt
