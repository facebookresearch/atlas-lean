/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.RelativeComplement
public import MathlibExt.ModelTheory.Internal.TupleProbe
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import MathlibExt.ModelTheory.Internal.MarkerAlphabet
import MathlibExt.ModelTheory.Internal.OneVariableWidth

/-! # Relative rank of minimal tuples, and the wide piece in a minimal pair -/

@[expose] public section

namespace Palette.Internal.Diagram
open Merz Monoid
variable {r n k m M : ℕ} {I : Type}

private lemma close_palette {E : Finset C} {b : ℕ} (hE : E.card ≤ b) :
    ∃ z : Fin b → C, ∀ a ∈ E, a ∈ Set.range z := by
  let z := fun i : Fin b => E.toList[i.val]?.getD 1
  refine ⟨z,fun a ha => ?_⟩
  have h := List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr ha)
  refine ⟨⟨E.toList.idxOf a,h.trans_le (by simpa using hE)⟩,?_⟩
  simp [z,List.getElem?_idxOf (Finset.mem_toList.mpr ha)]

private lemma naturality (v : Fin n → F r) (y : Fin k → Formal r n) :
    (specialize v).comp (substHom (base r n) y) = specialize (specialize v ∘ y) := by
  apply hom_ext <;> intro i <;> simp

private lemma word_map (v : Fin n → F r) (y : Fin k → Formal r n) (t : F k) :
    specialize v (FreeGroup.lift y t) = FreeGroup.lift (specialize v ∘ y) t := by
  have he : (specialize v).comp (FreeGroup.lift y) = FreeGroup.lift (specialize v ∘ y) := by
    ext; simp
  exact DFunLike.congr_fun he t

private lemma eval_mark {d : C → C} {v : Fin n → F r} {R : Fin r → C → Formal r n}
    (l : Word r) (hl : Val l) (he : ∀ p ∈ l, specialize v (R p.1 p.2) = atom p.1 (d p.2)) :
    specialize v (pr R l) = sub d (eval l) := by
  rw [map_pr]
  change _ = pr (fun i a => atom i (d a)) (word (eval l))
  rw [word_eval hl]; exact pr_congr he

private lemma symmetrize (E : Finset C) : ∃ T : Finset C,
    E ⊆ T ∧ T.card ≤ 2 * E.card ∧ ∀ a ∈ T, a⁻¹ ∈ T := by
  refine ⟨E ∪ E.image Inv.inv,Finset.subset_union_left,?_,?_⟩
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
  · intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ h))
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    rw [inv_inv]; exact Finset.mem_union.mpr (Or.inl hb)

/-- A lower-arity expression valid under all relabellings fixing the exceptional syllables. -/
private def Reduces (E : Finset C) (x : Fin m → F r) (w : Fin m → Formal r k) : Prop :=
  (∀ d, Fixes E d → ∃ y : Fin k → F r, ∀ i, specialize y (w i) = sub d (x i)) ∧
  ∀ i, E.card < size (x i) → ∃ (a : F r) (b : F k), a ≠ 1 ∧
    ∀ d, Fixes E d → ∃ y : Fin k → F r,
      (∀ i, specialize y (w i) = sub d (x i)) ∧ FreeGroup.lift y b = sub d a

/-- A tuple whose marking satisfies a nontrivial relation has a lower-arity expression. -/
private theorem code_words {E : Finset C} {x : Fin m → F r} {q : ℕ} (u : I → C) (c : Code E x n)
    (hE : E.card ≤ q) (h : ¬ Function.Injective (substHom (base r n) (mark c.R ∘ x))) :
    ∃ (z : Fin q → C) (k : ℕ) (_ : k < m) (w : Fin m → Formal r k),
      (∀ i, Over (Sum.elim u z) (w i)) ∧ Reduces E x w := by
  classical
  obtain ⟨z,hz⟩ := close_palette hE
  have ho : ∀ i, Over (Sum.elim u z) (mark c.R (x i)) := by
    intro i
    apply c.over
    intro a ha; obtain ⟨t,ht⟩ := hz _ ha; exact ⟨.inr t,ht⟩
  obtain ⟨k,hk,y,w,hw,he,hp⟩ := lower_arity _ _ ho h
  have hstep : ∀ (d : C → C) (v : Fin n → F r),
      (∀ i, ∀ p ∈ word (x i), specialize v (c.R p.1 p.2) = atom p.1 (d p.2)) →
      ∀ i, specialize (specialize v ∘ y) (w i) = sub d (x i) := by
    intro d v h i
    rw [← naturality, MonoidHom.comp_apply, he]
    simpa only [eval_word,mark] using eval_mark (word (x i)) (val_word _) (h i)
  refine ⟨z,k,hk,w,hw,?_,?_⟩
  · intro d hd
    obtain ⟨v,hv⟩ := c.recovery d hd
    exact ⟨_,hstep d v hv⟩
  · intro i hi
    have bad : ∃ p ∈ word (x i), p.2 ∉ E := by
      by_contra! h
      apply (not_le.mpr hi)
      unfold size width; apply Finset.card_le_card
      intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      exact h t ht
    obtain ⟨s,t,hs,hn,hsub,ht⟩ := hp E c.R c.adm.2 c.other i _ (val_word _) rfl bad
    have hne : eval s ≠ 1 := by
      intro eq; exact hn ((word_eval hs).symm.trans (by rw [eq,word_one]))
    refine ⟨eval s,t,hne,fun d hd => ?_⟩
    obtain ⟨v,hv⟩ := c.recovery d hd
    refine ⟨_,hstep d v hv,?_⟩
    rw [← word_map,ht]
    exact eval_mark s hs (fun p h => hv i p (hsub h))

/-- Wide minimal tuples have lower-arity formal expressions with bounded coefficient palette. -/
private theorem rigid_words (hr : 2 ≤ r) (M m : ℕ) (I : Type) [Finite I] :
    ∃ b : ℕ, ∀ (u : I → C) (x : Fin m → F r), Rigid M u x →
      m * (2 * (3 * M + 1) + 1) < cost x →
      ∃ (E : Finset C) (z : Fin b → C) (k : ℕ) (_ : k < m) (w : Fin m → Formal r k),
        E.card ≤ b ∧ (∀ i, Over (Sum.elim u z) (w i)) ∧ Reduces E x w := by
  classical
  obtain ⟨b,hb⟩ := lift_rigid hr M m I
  refine ⟨2*b,fun u x hx hc => ?_⟩
  obtain ⟨A,hA,hdep⟩ := hb u x hx hc
  obtain ⟨E,hsub,hcard,hsym⟩ := symmetrize A
  have hE : E.card ≤ 2*b := by omega
  obtain ⟨n,⟨c⟩⟩ := has_code E hsym x
  obtain ⟨z,k,hk,w,hw,H⟩ := code_words u c hE
    (hdep n c.R ⟨c.adm.1,fun i a ha => c.adm.2 i a (hsub ha)⟩)
  exact ⟨E,z,k,hk,w,hE,hw,H⟩

private lemma low_power (hk : k ≤ 1) (b : F k) :
    b = 1 ∨ ∃ (i : Fin k) (t : ℤ), t ≠ 0 ∧ ∀ y : Fin k → F r,
      FreeGroup.lift y b = y i ^ t := by
  by_cases hb : b = 1
  · exact .inl hb
  have h : ∃ i : Fin k, ∃ t : ℤ, b = FreeGroup.of i ^ t := by
    by_cases he : k = 0
    · subst k
      exfalso; apply hb
      clear hb
      induction b using FreeGroup.induction_on with
      | one => rfl
      | of i | inv_of i => exact Fin.elim0 i
      | mul _ _ h h' => rw [h,h',mul_one]
    let i : Fin k := ⟨0,by omega⟩
    refine ⟨i,?_⟩
    clear hb
    induction b using FreeGroup.induction_on with
    | one => exact ⟨0,(zpow_zero _).symm⟩
    | of j => exact ⟨1,by rw [zpow_one,show i = j by omega]⟩
    | inv_of j => exact ⟨-1,by rw [zpow_neg_one,show i = j by omega]⟩
    | mul _ _ ha hb =>
      obtain ⟨s,hs⟩ := ha; obtain ⟨t,ht⟩ := hb
      exact ⟨s+t,by rw [hs,ht,zpow_add]⟩
  obtain ⟨i,t,ht⟩ := h
  exact Or.inr ⟨i,t,fun h => hb (by rw [ht,h,zpow_zero]),
    fun y => by rw [ht,map_zpow,FreeGroup.lift_apply_of]⟩

/-- Commuting with a nonidentity word bounds the number of distinct exponent values. -/
private lemma central_bound {x y : F r} (hx : x ≠ 1) (hc : Commute x y) :
    size y ≤ 2 * (3 * size x + 3) + 1 := by
  by_contra! h
  have h0 : size (1 : F r) ≤ size x := by simp [size,width]
  have tail := Tail.step (x := y) true (c := x) le_rfl hx (Tail.last false h0)
  have he := tail.large h
  change size x < size (y * (x * (y⁻¹ * 1))) at he
  rw [mul_one,← mul_assoc,← hc.eq,mul_inv_cancel_right] at he
  omega

/-- A wide tuple with a cyclic reduction has a wide generating element. -/
private lemma recover_one {E : Finset C} {x : Fin m → F r} {w : Fin m → Formal r k}
    (hk : k ≤ 1) (h : Reduces E x w) (i : Fin m) (b : ℕ) (d : ℕ) (hE : E.card ≤ b)
    (hi : 2 * (b + (2 * (3 * d + 3) + 1)) + 3 < size (x i)) :
    ∃ (_ : k = 1) (y : Fin k → F r), (∀ j, d < size (y j)) ∧ ∀ j, specialize y (w j) = x j := by
  classical
  obtain ⟨a,t,ha,H⟩ := h.2 i (by omega)
  have hid : ∀ v : F r, sub id v = v := fun v => syl_prod v
  obtain ⟨y,hy,ht⟩ := H id ⟨⟨fun _ => rfl,fun _ => Iff.rfl⟩,fun _ _ => rfl⟩
  simp only [hid] at hy ht
  rcases low_power (r := r) hk t with ht1 | ⟨j,l,hl,hpow⟩
  · exact False.elim (ha (by rw [←ht,ht1,map_one]))
  have hj := j.isLt
  refine ⟨by omega,y,?_,hy⟩
  intro j'
  have ej : j' = j := by omega
  subst j'
  by_contra! hsmall
  have ha' : a = y j ^ l := ht.symm.trans (hpow y)
  have hyne : y j ≠ 1 := fun h => ha (by rw [ha',h,one_zpow])
  have hc : Commute (y j) a := by rw [ha']; exact (Commute.refl _).zpow_right _
  have hbound := central_bound hyne hc
  let N := 2 * (3 * d + 3) + 1
  have hN : size a ≤ N := by unfold N; omega
  obtain ⟨z,hz⟩ := close_palette hE
  obtain ⟨z',hz'⟩ := small_covers z hN
  obtain ⟨f,v,hf,hfix,hv⟩ := compress (Sum.elim z z')
  have hfe : Fixes E f := by
    refine ⟨hf,fun a h => ?_⟩
    obtain ⟨q,rfl⟩ := hz _ h; exact hfix (.inl q)
  obtain ⟨y',hy',ht'⟩ := H f hfe
  rw [sub_fixes hz' hfix, hpow, ha'] at ht'
  have eq : y' = y := by
    funext p; rw [show p = j by omega]; exact zpow_left_injective hl ht'
  have hxi : sub f (x i) = x i := by rw [← hy' i,eq,hy]
  have hle := size_sub hf hv (x i)
  rw [hxi] at hle
  simp only [Fintype.card_sum,Fintype.card_fin,N] at hle
  omega

/-- For `r ≥ 2` and every `d`, a minimal pair whose first coordinate is wide enough, depending on
`d`, consists of the values of two words in one variable at one element of width more than `d`. The
coefficients of these words use the palette and boundedly many further values. -/
theorem rigid_pair_piece (hr : 2 ≤ r) (M : ℕ) (I : Type) [Finite I] :
    ∃ b : ℕ, ∀ d : ℕ, ∃ K : ℕ, ∀ (u : I → C) (x : Fin 2 → F r),
      Rigid M u x → K < size (x 0) → ∃ (z : Fin b → C) (y : Fin 1 → F r)
        (w : Fin 2 → Formal r 1), (∀ i, Over (Sum.elim u z) (w i)) ∧
          d < size (y 0) ∧ ∀ i, specialize y (w i) = x i := by
  obtain ⟨b,hb⟩ := rigid_words hr M 2 I
  refine ⟨b,fun d => ⟨max (2 * (2 * (3 * M + 1) + 1)) (2 * (b + (2 * (3 * d + 3) + 1)) + 3),?_⟩⟩
  intro u x hx h0
  have hle : size (x 0) ≤ cost x := Finset.single_le_sum (f := fun i => size (x i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  obtain ⟨E,z,k,hk,w,hE,hw,H⟩ := hb u x hx (by omega)
  obtain ⟨e,y,hy,he⟩ := recover_one (by omega) H 0 b d hE (by omega)
  subst k; exact ⟨z,y,w,hw,hy 0,he⟩

end Palette.Internal.Diagram
