/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The point-line incidence construction for sum-product sets

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §8.3, proof of Theorem 8.4.
-/

namespace Finset
open scoped Pointwise
variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
private lemma distinct_lines {u v w z : K} (hv : v ≠ 0)
    (h : {p : K × K | u*p.1+v*p.2=1} = {p : K × K | w*p.1+z*p.2=1}) : u=w ∧ v=z := by
  have test (x : K) : w*x+z*((1-u*x)/v)=1 := by
    have hh : (x,(1-u*x)/v) ∈ {p : K × K | u*p.1+v*p.2=1} := by
      change u*x+v*((1-u*x)/v)=1; field_simp; ring
    rw [h] at hh; exact hh
  have eq₀ := test 0; have eq₁ := test 1
  field_simp [hv] at eq₀ eq₁; grind

/-- **The rich incidence configuration for sums and products.**
Let $A$ be a finite set of $n$ nonzero elements of a field $K$. Form the point set
$P=\{(1/b,-1/(ab)):a,b\in A\}$ and the lines $ux+vy=1$ indexed by pairs
$(u,v)\in(A+A)\times(A\cdot A)$, where $A\cdot A$ is the product set. Then $|P|=n^2$,
distinct coefficient pairs give distinct lines, and there are at least $n^3$ incidences
between these points and lines.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §8.3, proof of Theorem 8.4, p. 43. The incidence count over arbitrary fields is derived here from the construction. -/
public theorem elekes_rich_incidence_configuration (A : Finset K) (hA : 0 ∉ A) :
    let p := fun a b : K => (b⁻¹, -(a * b)⁻¹)
    let P := (A ×ˢ A).image fun x => p x.1 x.2
    let L := (A + A) ×ˢ (A * A)
    let line := fun l : K × K => {x : K × K | l.1 * x.1 + l.2 * x.2 = 1}
    P.card = A.card ^ 2 ∧ (L : Set _).InjOn line ∧
      A.card ^ 3 ≤ ((P ×ˢ L).filter fun z => z.1 ∈ line z.2).card := by
  intro p P L line
  have hn {a : K} (ha : a ∈ A) : a ≠ 0 := fun e => hA (e ▸ ha)
  have pinj : ((A ×ˢ A : Finset _) : Set _).InjOn (fun x : K × K => p x.1 x.2) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    have hb := hn (mem_product.mp hab).2
    change (b⁻¹, -(a*b)⁻¹) = (d⁻¹, -(c*d)⁻¹) at h
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj h
    have e := inv_injective e₁; subst d
    have e' := inv_injective (neg_injective e₂)
    exact Prod.ext (mul_right_cancel₀ hb e') rfl
  refine ⟨(card_image_of_injOn pinj).trans (by rw [card_product,pow_two]),?_,?_⟩
  · intro l hl l' _ h
    obtain ⟨a,ha,b,hb,e⟩ := mem_mul.mp (mem_product.mp hl).2
    have hv : l.2 ≠ 0 := e ▸ mul_ne_zero (hn ha) (hn hb)
    exact Prod.ext (distinct_lines hv h).1 (distinct_lines hv h).2
  · let g := fun abc : (K × K) × K => (p abc.1.1 abc.1.2,(abc.1.2+abc.2,abc.1.1*abc.2))
    calc A.card^3 = ((A ×ˢ A) ×ˢ A).card := by rw [card_product,card_product]; ring
         _ ≤ _ := by
          apply card_le_card_of_injOn g
          · rintro ⟨⟨a,b⟩,t⟩ ht
            obtain ⟨hab,ht⟩ := mem_product.mp ht; obtain ⟨ha,hb⟩ := mem_product.mp hab
            refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image.mpr ⟨(a,b),hab,rfl⟩,
              mem_product.mpr ⟨add_mem_add hb ht,mul_mem_mul ha ht⟩⟩,?_⟩
            change (b+t)*b⁻¹ + (a*t)*(-(a*b)⁻¹) = 1; field_simp [hn ha,hn hb]; ring
          · intro x hx y hy h
            have e := pinj (mem_product.mp hx).1 (mem_product.mp hy).1 (congrArg Prod.fst h)
            apply Prod.ext e
            have eqn := congrArg (fun z : (K × K) × (K × K) => z.2.1) h
            change x.1.2+x.2 = y.1.2+y.2 at eqn; rw [e] at eqn
            exact add_left_cancel eqn

end Finset
