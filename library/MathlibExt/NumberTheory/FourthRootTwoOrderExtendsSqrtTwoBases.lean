/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic

/-!
# Even and odd parts in the real fourth-root-of-two order

Split a polynomial in the fourth root into even and odd powers. To see the split is direct,
square a putative relation $x=-\alpha y$ and apply the quadratic norm. A square of an
integer cannot be minus twice another nonzero square. This argument concerns the generated
orders and does not require identifying the full rings of integers.
-/

namespace MathlibExt.NumberTheory
noncomputable section
open Algebra Module

private abbrev s := Real.sqrt 2
private abbrev α := Real.sqrt s
private abbrev N := Algebra.adjoin ℤ ({s} : Set ℝ)
private abbrev M := Algebra.adjoin ℤ ({α} : Set ℝ)
private lemma ss : s^2 = 2 := Real.sq_sqrt (by norm_num)
private lemma aa : α^2 = s := Real.sq_sqrt (Real.sqrt_nonneg _)
private lemma inc : N ≤ M := by
  apply Algebra.adjoin_le; rintro _ (rfl : _ = _); rw [← aa]
  exact M.pow_mem (Algebra.self_mem_adjoin_singleton ℤ α) 2
private lemma reprN (x : N) : ∃ a b : ℤ, (x:ℝ)=a+b*s := by
  rcases x with ⟨x,hx⟩; induction hx using Algebra.adjoin_induction with
  | mem x h => obtain rfl : x=s := h; exact ⟨0,1,by simp⟩
  | algebraMap r => exact ⟨r,0,by simp⟩
  | add x y _ _ hx hy => obtain ⟨a,b,rfl⟩ := hx; obtain ⟨c,d,rfl⟩ := hy
                         exact ⟨a+c,b+d,by push_cast; ring⟩
  | mul x y _ _ hx hy => obtain ⟨a,b,rfl⟩ := hx; obtain ⟨c,d,rfl⟩ := hy
                         exact ⟨a*c+2*b*d,a*d+b*c,by push_cast; linear_combination b*d*ss⟩
private lemma independent {a b : ℤ} (h : (a : ℝ) + b * s = 0) : a = 0 ∧ b = 0 := by
  have hb : b=0 := by
    by_contra hn
    apply (irrational_iff_ne_rational _).mp irrational_sqrt_two (-a) b hn
    apply (eq_div_iff (by exact_mod_cast hn)).mpr; push_cast; linarith
  subst b; simpa using h
private lemma normZero {a b : ℤ} (h : a ^ 2 - 2 * b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have hr : (a:ℝ)^2-2*b^2=0 := by exact_mod_cast h
  have z : ((a:ℝ)+b*s)*(a+(-b:ℤ)*s)=0 := by push_cast; linear_combination hr-b^2*ss
  rcases mul_eq_zero.mp z with h|h
  · exact independent h
  · simpa using independent h
private lemma oddIndependent {x y : N} (h : (x : ℝ) + (y : ℝ) * α = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨a,b,hx⟩ := reprN x; obtain ⟨c,d,hy⟩ := reprN y
  rw [hx,hy] at h
  have h' : ((a:ℝ)+b*s)^2=((c:ℝ)+d*s)^2*s := by
    linear_combination ((a:ℝ)+b*s-((c:ℝ)+d*s)*α)*h + ((c:ℝ)+d*s)^2*aa
  have E : ((a^2+2*b^2-4*c*d:ℤ):ℝ)+((2*a*b-c^2-2*d^2:ℤ):ℝ)*s=0 := by
    push_cast; linear_combination h' + (-b^2 + 2*c*d + d^2*s)*ss
  obtain ⟨h1,h2⟩ := independent E
  have norms : (a^2-2*b^2)^2 + 2*(c^2-2*d^2)^2 = 0 := by
    linear_combination (a^2+2*b^2+4*c*d)*h1 - 2*(2*a*b+c^2+2*d^2)*h2
  have hc : c^2-2*d^2=0 := by nlinarith [sq_nonneg (a^2-2*b^2),sq_nonneg (c^2-2*d^2)]
  obtain ⟨rfl,rfl⟩ := normZero hc
  have ha : a=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
  have hb : b=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
  constructor <;> apply Subtype.ext <;> simp_all
private def evenOdd : N × N →ₗ[ℤ] M where
  toFun v := ⟨v.1.val + v.2.val*α, M.add_mem (inc v.1.property)
    (M.mul_mem (inc v.2.property) (Algebra.self_mem_adjoin_singleton ℤ α))⟩
  map_add' u v := by ext; change _+_+(_+_)*α=_+_; push_cast; ring
  map_smul' c v := by apply Subtype.ext; dsimp; ring
private lemma onto : Function.Surjective evenOdd := by
  rintro ⟨x,hx⟩
  suffices ∃ a b : N, (a:ℝ)+(b:ℝ)*α=x by
    obtain ⟨a,b,e⟩ := this; exact ⟨(a,b),Subtype.ext e⟩
  induction hx using Algebra.adjoin_induction with
  | mem x h => obtain rfl : x=α := h; exact ⟨0,1,by simp⟩
  | algebraMap r => exact ⟨r,0,by simp⟩
  | add x y _ _ hx hy => obtain ⟨a,b,rfl⟩ := hx; obtain ⟨c,d,rfl⟩ := hy
                         exact ⟨a+c,b+d,by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,b,rfl⟩ := hx; obtain ⟨c,d,rfl⟩ := hy
    let t : N := ⟨s,Algebra.self_mem_adjoin_singleton ℤ s⟩
    exact ⟨a*c+b*d*t,a*d+b*c,by push_cast; dsimp [t]; linear_combination -(b:ℝ)*d*aa⟩

/-- **Every quadratic-order basis extends in the real fourth-root-of-two order.**
Let $\alpha$ be the real fourth root of $2$, $M=\mathbb Z[\alpha]$ and $N=\mathbb
Z[\alpha^2]=\mathbb Z[\sqrt2]$. Then $M=N\oplus\alpha N$, so $M/N\cong\mathbb Z^2$ as additive
groups (in particular it is torsion-free) and every $\mathbb Z$-basis of $N$ extends to one of
$M$. The quotient is additive, not a quotient of rings; the assertion refers to these orders, not
their normalizations.

Source: Keith Conrad, *Modules over a PID*, Example 2.10, p. 4,
<https://kconrad.math.uconn.edu/blurbs/linmultialg/modulesoverPID.pdf>. -/
public theorem fourthRootTwo_order_extends_sqrtTwo_bases :
    let β := Real.sqrt 2
    let t := Real.sqrt β
    let Q := Algebra.adjoin ℤ ({β} : Set ℝ)
    let T := Algebra.adjoin ℤ ({t} : Set ℝ)
    ∃ e : (Q × Q) ≃ₗ[ℤ] T, (∀ x, (e x : ℝ) = x.1.val + x.2.val * t) ∧
      Nonempty ((T ⧸ Q.toSubmodule.comap T.val.toLinearMap) ≃ₗ[ℤ] (ℤ × ℤ)) ∧
      ∀ b : Basis (Fin 2) ℤ Q, ∃ B : Basis (Fin 2 ⊕ Fin 2) ℤ T,
        (∀ i, (B (.inl i) : ℝ) = b i) ∧ ∀ i, (B (.inr i) : ℝ) = (b i : ℝ)*t := by
  intro β t Q T
  let e := LinearEquiv.ofBijective evenOdd ⟨(injective_iff_map_eq_zero _).mpr (fun x hx ↦
    Prod.ext (oddIndependent (congrArg Subtype.val hx)).1
      (oddIndependent (congrArg Subtype.val hx)).2),onto⟩
  let q : (ℤ × ℤ) →ₗ[ℤ] N := {
    toFun := fun z ↦ ⟨z.1+z.2*s, N.add_mem (N.intCast_mem _) (N.mul_mem (N.intCast_mem _)
      (Algebra.self_mem_adjoin_singleton ℤ s))⟩
    map_add' := fun x y ↦ Subtype.ext (by dsimp; push_cast; ring)
    map_smul' := fun r x ↦ Subtype.ext (by dsimp; push_cast; ring) }
  have iq : Function.Injective q := (injective_iff_map_eq_zero _).mpr fun z hz ↦
    Prod.ext (independent (congrArg Subtype.val hz)).1 (independent (congrArg Subtype.val hz)).2
  have sq : Function.Surjective q := fun z ↦ by
    obtain ⟨a,b,h⟩ := reprN z; exact ⟨(a,b),Subtype.ext h.symm⟩
  let proj := (LinearMap.snd ℤ N N).comp e.symm.toLinearMap
  have ker : Q.toSubmodule.comap T.val.toLinearMap = LinearMap.ker proj := by
    ext y; obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective y
    change (a.val + b.val*α ∈ N) ↔ (e.symm (e (a,b))).2=0; rw [e.symm_apply_apply]
    constructor
    · intro h; let v : N := ⟨_,h⟩
      exact (oddIndependent (x := a-v) (y := b) (by change (_-(_+_*α))+_*α=0; ring)).2
    · rintro rfl; simp
  refine ⟨e,fun _ ↦ rfl,⟨(Submodule.quotEquivOfEq _ _ ker).trans
    ((proj.quotKerEquivOfSurjective (fun y ↦ ⟨e (0,y),by simp [proj]⟩)).trans
      (LinearEquiv.ofBijective q ⟨iq,sq⟩).symm)⟩,?_⟩
  intro b; refine ⟨(b.prod b).map e,?_,?_⟩ <;> intro i <;>
    simp [Basis.map_apply,Basis.prod_apply,e,evenOdd,t,β,α,s]

end
end MathlibExt.NumberTheory
