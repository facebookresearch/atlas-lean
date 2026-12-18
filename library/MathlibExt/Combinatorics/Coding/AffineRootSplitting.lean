/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Splitting two polynomial roots by a random affine change of variable

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, §D.7, Proposition D.7.7(2)–(3) and Algorithm D.7.2, pp. 539–540, use a random
nonzero slope and a shift over an odd finite field; the proof gives pair-separation probability
$(q+1)/(2q)$; the distinct transformations are counted here. -/

public section

namespace Polynomial.AffineRootSplitting

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma half_card {h : ℕ} (hq : Fintype.card F = 2 * h + 1) :
    (univ.filter (fun x : F ↦ x ^ h = 1)).card = h := by
  classical
  have hpos := Fintype.one_lt_card (α := F)
  have hh : h ≠ 0 := by omega
  have hu : h ∣ Fintype.card Fˣ := by rw [Fintype.card_units, hq]; exact ⟨2, by omega⟩
  calc _ = (univ.filter (fun u : Fˣ ↦ u ^ h = 1)).card := by
         symm
         apply card_bij (fun (u : Fˣ) _ ↦ (u : F))
         · intro u hmem; exact mem_filter.mpr ⟨mem_univ _, by
             simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
               congrArg Units.val (mem_filter.mp hmem).2⟩
         · intro _ _ _ _ he; exact Units.ext he
         · intro x hx; have hx' := (mem_filter.mp hx).2
           have hn : x ≠ 0 := by rintro rfl; simp [hh] at hx'
           exact ⟨Units.mk0 x hn, mem_filter.mpr ⟨mem_univ _, Units.ext hx'⟩, rfl⟩
       _ = h := by
         rw [← sum_card_orderOf_eq_card_pow_eq_one hh]
         apply Eq.trans _ (Nat.sum_totient h)
         apply sum_congr rfl; intro d hd
         exact IsCyclic.card_orderOf_eq_totient ((Nat.dvd_of_mem_divisors hd).trans hu)

private lemma cross_count (x y : F) (hne : x ≠ y) (U : Finset F) :
    (univ.filter fun ab : Fˣ × F ↦
      ((ab.1 : F) * x + ab.2 ∈ U ↔ (ab.1 : F) * y + ab.2 ∉ U)).card =
      2 * U.card * (Fintype.card F - U.card) := by
  classical
  let f (ab : Fˣ × F) : F × F := ((ab.1 : F) * x + ab.2, (ab.1 : F) * y + ab.2)
  let V := (U ×ˢ Uᶜ) ∪ (Uᶜ ×ˢ U)
  have hv (z : F × F) : z ∈ V ↔ (z.1 ∈ U ↔ z.2 ∉ U) := by simp [V]; tauto
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have h : ((a : F) - c) * (x - y) = 0 := by linear_combination h₁ - h₂
    have ac := Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)))
    subst c; simp_all [f]
  calc _ = V.card := by
         apply card_bij (fun z _ ↦ f z)
         · intro z hz; exact (hv _).2 (mem_filter.mp hz).2
         · intro _ _ _ _ he; exact inj he
         · rintro ⟨u,v⟩ hw
           have hne' : u ≠ v := by rintro rfl; simpa using (hv _).mp hw
           let a := (u - v) / (x - y)
           have ha : a ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne') (sub_ne_zero.mpr hne)
           let ab : Fˣ × F := (Units.mk0 a ha, u - a * x)
           have him : f ab = (u,v) := by
             change (a * x + (u - a * x), a * y + (u - a * x)) = _
             have he : a * (x - y) = u - v := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
             refine Prod.ext (by dsimp; ring) (by dsimp; linear_combination -he)
           exact ⟨ab, mem_filter.mpr ⟨mem_univ _, (hv _).mp (him ▸ hw)⟩, him⟩
       _ = _ := by
         have hd : Disjoint (U ×ˢ Uᶜ) (Uᶜ ×ˢ U) := by
           apply disjoint_left.mpr; intro a h₁ h₂
           exact (mem_compl.mp (mem_product.mp h₂).1) (mem_product.mp h₁).1
         simp only [V, card_union_of_disjoint hd, card_product, card_compl]; ring

omit [Fintype F] in
/-- **Affine splitting factor.** For a polynomial $g$ over a field with decidable equality,
choose a nonzero slope $a$, an offset $b$ and an integer $h\ge0$. Substitute $(X-b)/a$ in
$g$ and take its polynomial greatest common divisor with $X^h-1$. A transformed root is
retained in this factor exactly when its $h$th power equals one.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, §D.7, Proposition D.7.7(2)–(3) and Algorithm D.7.2, pp. 539–540, use a random
nonzero slope and a shift over an odd finite field; the gcd construction with an arbitrary
exponent over a field is defined here. -/
@[expose] noncomputable def splitFactor (g : F[X]) (a : Fˣ) (b : F) (h : ℕ) : F[X] :=
  EuclideanDomain.gcd (g.comp (C (a : F)⁻¹ * (X - C b))) (X ^ h - 1)

omit [Fintype F] in
private lemma root_factor {g : F[X]} {x : F} (hx : g.IsRoot x) (a : Fˣ) (b : F) (h : ℕ) :
    (splitFactor g a b h).eval ((a : F) * x + b) = 0 ↔ ((a : F) * x + b) ^ h = 1 := by
  change IsRoot (EuclideanDomain.gcd (g.comp (C (a : F)⁻¹ * (X - C b))) (X ^ h - 1)) _ ↔ _
  rw [isRoot_gcd_iff_isRoot_left_right]
  simp [IsRoot.def, eval_comp, a.ne_zero, IsRoot.def.mp hx, sub_eq_zero]

/-- **Exact split probability for two roots.** Suppose the finite field $F$ has odd size
$q=2h+1$ and decidable equality. If $x\ne y$ are roots of $g\in F[X]$, exactly $2h(h+1)$
pairs $(a,b)\in F^\times\times F$ produce a splitting factor with exactly one of the
affine images $ax+b,ay+b$ as a root. Thus uniform independent choices of $a,b$ separate
the pair with probability $(q+1)/(2q)$, greater than one half.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, §D.7, Proposition D.7.7(2)–(3) and Algorithm D.7.2, pp. 539–540, use a random
nonzero slope and a shift over an odd finite field; the proof gives $(q+1)/(2q)$; the exact
count of separating transformations is proved here. -/
theorem card_separating_affine_changes {h : ℕ} (hq : Fintype.card F = 2 * h + 1)
    {g : F[X]} {x y : F} (hx : g.IsRoot x) (hy : g.IsRoot y) (hne : x ≠ y) :
    (univ.filter fun ab : Fˣ × F ↦
      ((splitFactor g ab.1 ab.2 h).eval ((ab.1 : F) * x + ab.2) = 0 ↔
       (splitFactor g ab.1 ab.2 h).eval ((ab.1 : F) * y + ab.2) ≠ 0)).card =
      2 * h * (h + 1) := by
  have H := cross_count x y hne (univ.filter fun z : F ↦ z ^ h = 1)
  simpa only [mem_filter, mem_univ, true_and, root_factor hx, ne_eq, root_factor hy,
    half_card hq, hq, show 2 * h + 1 - h = h + 1 by omega] using H

open scoped Classical in
/-- **Success count for the proper-factor step.** Let a polynomial $g$ have distinct roots $x,y$
in a finite field of size $2h+1$ with decidable equality. Choose a nonzero slope $a$ and any
shift $b$. At least $2h(h+1)$ choices give a nonunit greatest common divisor of the transformed
polynomial $g((X-b)/a)$ and $X^h-1$ that is not divisible by the entire transformed polynomial.
Thus this factor is proper even if $g$ has further roots or repeated factors.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, §D.7, Proposition D.7.7(2)–(3) and Algorithm D.7.2, pp. 539–540, use a random
nonzero slope and a shift over an odd finite field; the lower bound on transformations producing
a proper gcd, also with repeated roots elsewhere, is proved here. -/
theorem le_card_proper_factors {h : ℕ} (hq : Fintype.card F = 2 * h + 1)
    {g : F[X]} {x y : F} (hx : g.IsRoot x) (hy : g.IsRoot y) (hne : x ≠ y) :
    2 * h * (h + 1) ≤ (univ.filter fun ab : Fˣ × F ↦
      let d := splitFactor g ab.1 ab.2 h
      ¬ IsUnit d ∧ ¬ g.comp (C (ab.1 : F)⁻¹ * (X - C ab.2)) ∣ d).card := by
  classical
  rw [← card_separating_affine_changes hq hx hy hne]; apply card_le_card
  intro ab hab; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
  let f := g.comp (C (ab.1 : F)⁻¹ * (X - C ab.2))
  let d := splitFactor g ab.1 ab.2 h
  let u (z : F) := (ab.1 : F) * z + ab.2
  have hr {z} (hz : g.IsRoot z) : f.IsRoot (u z) := by
    simp [f, u, IsRoot.def, eval_comp, ab.1.ne_zero, IsRoot.def.mp hz]
  have nonunit {z} (hz : d.IsRoot z) : ¬ IsUnit d := fun hd ↦ by
    have hu := hz.dvd (show d ∣ (1 : F[X]) from hd.dvd)
    simp [IsRoot.def] at hu
  have sep : d.IsRoot (u x) ↔ ¬ d.IsRoot (u y) := (mem_filter.mp hab).2
  by_cases hh : d.IsRoot (u x)
  · exact ⟨nonunit hh, fun hd ↦ (sep.mp hh) ((hr hy).dvd hd)⟩
  · have hh' : d.IsRoot (u y) := Classical.byContradiction (fun H ↦ hh (sep.mpr H))
    exact ⟨nonunit hh', fun hd ↦ hh ((hr hx).dvd hd)⟩

end Polynomial.AffineRootSplitting
