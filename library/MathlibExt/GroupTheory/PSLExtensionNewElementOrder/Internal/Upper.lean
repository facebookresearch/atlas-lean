/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Flags
public import MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Internal.Jet

/-!
# The unitriangular group over a field

Upper unitriangular matrices over any field, their elementary matrices and exchange relations, the
propagation of invariance from the simple roots (`generate`), and dilation by height.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Jet

open Matrix

variable {n : ℕ} {K : Type} [Field K]

/-- Upper unitriangular matrices, also over infinite extension fields. -/
def upper (n : ℕ) (K : Type) [Field K] : Submonoid (Matrix (Fin n) (Fin n) K) where
  carrier := {g | Flags.Upper g}
  one_mem' := Flags.upper_one
  mul_mem' := Flags.upper_mul

/-- A positive root, specified by a pair of indices. -/
abbrev Root (n : ℕ) := {ij : Fin n × Fin n // ij.1 < ij.2}

/-- The root is simple if its indices are consecutive. -/
def adjacent (r : Root n) : Prop := r.1.2.val = r.1.1.val + 1

/-- An elementary upper triangular matrix. -/
noncomputable def elt (r : Root n) (a : K) : upper n K :=
  ⟨transvection r.1.1 r.1.2 a, by
    change Flags.Upper _
    intro i j hij
    have hz : ¬(r.1.1 = i ∧ r.1.2 = j) := by
      intro h; exact (not_lt_of_ge hij) (by rw [← h.1, ← h.2]; exact r.2)
    simp [transvection, Matrix.one_apply, hz]⟩

/-- The zero root parameter gives the identity. -/
lemma elt_zero (r : Root n) : elt r (0 : K) = 1 := Subtype.ext (transvection_zero _ _)

private lemma elt_plus (r : Root n) (a b : K) : elt r a * elt r b = elt r (a + b) :=
  Subtype.ext (transvection_mul_transvection_same _ _ r.2.ne a b)

private lemma forward {i j k : Fin n} (hij : i < j) (hjk : j < k) (a b : K) :
    elt ⟨(i, j), hij⟩ a * elt ⟨(j, k), hjk⟩ b =
    elt ⟨(i, k), hij.trans hjk⟩ (a * b) * elt ⟨(j, k), hjk⟩ b * elt ⟨(i, j), hij⟩ a := by
  apply Subtype.ext
  simp [elt, transvection, Matrix.add_mul, Matrix.mul_add, hjk.ne',
    (hij.trans hjk).ne', add_assoc, add_comm, add_left_comm]

private lemma exchange (r s : Root n) (a b : K) : ∃ w : List (Root n × K),
    ∀ t, elt r a * elt s (b * t) = walk elt w t * elt r a := by
  rcases r with ⟨⟨i,j⟩,hij⟩
  rcases s with ⟨⟨k,l⟩,hkl⟩
  change i < j at hij; change k < l at hkl
  by_cases h : j = k
  · subst k
    refine ⟨[(⟨(i,l),hij.trans hkl⟩,a*b), (⟨(j,l),hkl⟩,b)], ?_⟩
    intro t
    simpa only [walk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      mul_assoc] using forward hij hkl a (b*t)
  by_cases h' : l = i
  · subst l
    refine ⟨[(⟨(k,j),hkl.trans hij⟩,-(b*a)),(⟨(k,i),hkl⟩,b)], ?_⟩
    intro t
    simp only [walk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_assoc, forward hkl hij, ← mul_assoc, ← mul_assoc, elt_plus,
      show -(b * a) * t + b * t * a = 0 by ring, elt_zero, one_mul]
  refine ⟨[(⟨(k,l),hkl⟩,b)], ?_⟩
  intro t
  simp only [walk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  apply Subtype.ext
  simp [elt, transvection, Matrix.add_mul, Matrix.mul_add, h, h', add_comm, add_left_comm]

private lemma exchange_list (r : Root n) (a : K) (w : List (Root n × K)) :
    ∃ w' : List (Root n × K), ∀ t, elt r a * walk elt w t = walk elt w' t * elt r a := by
  induction w with
  | nil => exact ⟨[], by simp [walk]⟩
  | cons b w ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨u,hu⟩ := exchange r b.1 a b.2
    refine ⟨u ++ v, ?_⟩
    intro t
    have he : walk elt (u ++ v) t = walk elt u t * walk elt v t := by simp [walk]
    rw [he, show walk elt (b :: w) t = elt b.1 (b.2*t) * walk elt w t from rfl,
        ← mul_assoc, hu, mul_assoc, hv, mul_assoc]

private lemma induction_upper (P : upper n K → Prop) (one : P 1)
    (step : ∀ g r a, P g → P (g * elt r a)) (g : upper n K) : P g := by
  classical
  let S (A : upper n K) := Finset.univ.filter fun r : Root n => A.val r.1.1 r.1.2 ≠ 0
  induction he : (S g).card using Nat.strong_induction_on generalizing g with
  | ind m ih =>
    rcases (S g).eq_empty_or_nonempty with h | h
    · have hg : g = 1 := by
        apply Subtype.ext; ext i j
        rcases lt_or_ge i j with hij | hij
        · change g.val i j = (1 : Matrix (Fin n) (Fin n) K) i j
          rw [Matrix.one_apply, ite_eq_right hij.ne]
          by_contra hn
          have : (⟨(i,j),hij⟩ : Root n) ∈ S g := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
          simp [h] at this
        exact (g.2 i j hij).trans Matrix.one_apply.symm
      rwa [hg]
    obtain ⟨⟨⟨i,j⟩,hij⟩,hmem,hmin⟩ := Finset.exists_min_image (S g) (fun r => r.1.1) h
    change i < j at hij
    let r : Root n := ⟨(i,j),hij⟩
    let a := g.val i j
    let u := g * elt r (-a)
    have hu (k l : Fin n) : u.val k l = if k = i ∧ l = j then 0 else g.val k l := by
      change (g.val * transvection i j (-a)) k l = _
      by_cases hl : l = j
      · subst l; rw [mul_transvection_apply_same]
        by_cases hk : k = i
        · subst k; simp [g.2 i i le_rfl, a]
        have hz : g.val k i = 0 := by
          rcases lt_or_gt_of_ne hk with hk' | hk'
          · by_contra hn
            exact hk'.not_ge (hmin ⟨(k,i),hk'⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
          exact (g.2 k i hk'.le).trans (ite_eq_right hk)
        simp [hk,hz]
      rw [mul_transvection_apply_of_ne i j k l hl]; simp [hl]
    have hlt : (S u).card < m := by
      rw [← he]; apply Finset.card_lt_card
      refine ⟨?_,fun hs => ?_⟩
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        rw [hu] at hx
        split at hx
        · exact False.elim (hx.2 rfl)
        exact hx
      have hx := (Finset.mem_filter.mp (hs hmem)).2
      exact hx (by simp [hu])
    have hp := step u r a (ih _ hlt u rfl)
    simpa only [u, mul_assoc, elt_plus, neg_add_cancel, elt_zero, mul_one] using hp

/-- Move an elementary factor to the left as a word in root subgroups. -/
lemma conjugate (g : upper n K) (i : Root n) :
    ∃ w : List (Root n × K), ∀ t, g * elt i t = walk elt w t * g := by
  have aux (h : upper n K) (w : List (Root n × K)) :
      ∃ v : List (Root n × K), ∀ t, h * walk elt w t = walk elt v t * h := by
    induction h using induction_upper generalizing w with
    | one => exact ⟨w, by simp⟩
    | step h r a ih =>
      obtain ⟨v,hv⟩ := exchange_list r a w
      obtain ⟨u,hu⟩ := ih v
      exact ⟨u,fun t => by rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]⟩
  simpa [walk] using aux g [(i,1)]

/-- Invariance under the simple roots propagates vanishing at the identity. -/
lemma generate (H : upper n K → K) (ho : H 1 = 0)
    (hs : ∀ g r, adjacent r → ∀ t, H (g * elt r t) = H g) (g) : H g = 0 := by
  have all (r : Root n) (a : K) (u : upper n K) : H (u * elt r a) = H u := by
    induction he : r.1.2.val - r.1.1.val using Nat.strong_induction_on generalizing r a u with
    | ind d ih =>
      obtain ⟨⟨i,k⟩,hi⟩ := r
      change i < k at hi
      change k.val - i.val = d at he
      by_cases h : k.val = i.val + 1
      · exact hs u ⟨(i,k),hi⟩ h a
      let j : Fin n := ⟨i.val+1,by omega⟩
      have hj : i < j := by change i.val < i.val+1; omega
      have hk : j < k := by change i.val+1 < k.val; omega
      let r : Root n := ⟨(i,j),hj⟩
      let s : Root n := ⟨(j,k),hk⟩
      have he' : elt r a * elt s 1 = elt ⟨(i,k),hi⟩ a * elt s 1 * elt r a := by
        simpa only [mul_one] using forward hj hk a 1
      have h₁ (v : upper n K) := hs v r (by rfl) a
      have h₂ (v : upper n K) := ih (k.val - j.val) (by change k.val - (i.val+1) < d; omega)
        s 1 v rfl
      have hv := congrArg (fun y => H (u*y)) he'
      simpa only [← mul_assoc, h₁, h₂] using hv.symm
  induction g using induction_upper with
  | one => exact ho
  | step g r a ih => exact (all r a g).trans ih

/-- Dilation by height on the upper triangular unipotent group. -/
noncomputable def scale (n : ℕ) (z : K) : upper n K →* upper n K where
  toFun g := ⟨Matrix.of fun i j => z ^ (j.val - i.val) * g.val i j, by
    intro i j hj
    rw [Matrix.of_apply, g.2 i j hj]
    split_ifs with h
    · subst j; simp
    simp⟩
  map_one' := by
    apply Subtype.ext; ext i j
    change z ^ (j.val - i.val) * (1 : Matrix (Fin n) (Fin n) K) i j =
      (1 : Matrix (Fin n) (Fin n) K) i j
    rw [Matrix.one_apply]
    split_ifs with h
    · subst j; simp
    simp
  map_mul' g h := by
    apply Subtype.ext; ext i j
    change z ^ (j.val - i.val) * (g.val * h.val) i j =
      (Matrix.of (fun i j : Fin n => z ^ (j.val-i.val) * g.val i j) *
        Matrix.of (fun i j : Fin n => z ^ (j.val-i.val) * h.val i j)) i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.of_apply, Matrix.of_apply]
    by_cases hk : k < i
    · rw [g.2 i k hk.le, ite_eq_right hk.ne']; simp
    by_cases hk' : j < k
    · rw [h.2 k j hk'.le, ite_eq_right hk'.ne']; simp
    rw [show j.val - i.val = k.val-i.val + (j.val-k.val) by omega, pow_add, mul_mul_mul_comm]

/-- Dilation multiplies the parameter by a power given by the root height. -/
lemma scale_elt (r : Root n) (z a : K) :
    scale n z (elt r a) = elt r (z ^ (r.1.2.val - r.1.1.val) * a) := by
  apply Subtype.ext; ext i j
  simp only [scale, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, elt, transvection,
    Matrix.add_apply, Matrix.one_apply, single_apply]
  split_ifs with h h'
  · exact False.elim (r.2.ne (h'.1.trans (h.trans h'.2.symm)))
  · subst j; simp
  · rename_i h₀
    rw [h₀.1,h₀.2]; simp
  simp

/-- Dilation by one fixes each matrix. -/
lemma scale_one (g : upper n K) : scale n 1 g = g := by
  apply Subtype.ext; ext i j
  change (1 : K) ^ (j.val-i.val) * g.val i j = g.val i j
  simp

variable {F : Type} [Field F] [Finite F]

/-- Extend scalars on the finite unitriangular group. -/
noncomputable def cast (n : ℕ) (φ : F →+* K) : Flags.U n F →* upper n K where
  toFun g := ⟨g.val.val.map φ, by
    intro i j hj
    rw [Matrix.map_apply, g.2 i j hj]; split <;> simp⟩
  map_one' := Subtype.ext (show (1 : Matrix (Fin n) (Fin n) F).map φ = 1 by simp)
  map_mul' g h := Subtype.ext (show (g.val.val * h.val.val).map φ = _ by
    exact Matrix.map_mul)

/-- Elementary matrices with parameters in the embedded finite base field descend to that field. -/
lemma cast_root (φ : F →+* K) (r : Root n) (a : F) : ∃ g, cast n φ g = elt r (φ a) := by
  let g : Flags.U n F := ⟨Matrix.SpecialLinearGroup.transvection r.2.ne a, Flags.tr_upper r.2 a⟩
  refine ⟨g, Subtype.ext ?_⟩
  change (transvection r.1.1 r.1.2 a).map φ = transvection r.1.1 r.1.2 (φ a)
  ext i j
  simp [transvection, Matrix.one_apply, single_apply, apply_ite φ]

end MathlibExt.GroupTheory.PSLExtensionNewElementOrder.Jet
