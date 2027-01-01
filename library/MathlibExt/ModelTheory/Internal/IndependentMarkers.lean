/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.CoefficientDiagram
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Group
import MathlibExt.ModelTheory.Internal.MarkerSubstitution

/-! # Independent markers for a tuple over a fixed syllable palette -/

@[expose] public section

namespace Palette.Internal.Diagram
open Merz Monoid
variable {r m M : ℕ} {I : Type}

private def inj (r m : ℕ) := base r m ∘ FreeGroup.of

private lemma remaining {a b : Fin r} (hab : a ≠ b) (s k : ℕ) :
    ∀ p ∈ wg a b s k, p.1 = b → s < (ex p.2).toAdd.natAbs := by
  induction k with
  | zero => simp [wg,hab]
  | succ k ih =>
    intro p hp h
    simp only [wg,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with hp | rfl | rfl
    · exact ih p hp h
    · rw [ex_pow]; omega
    · exact False.elim (hab h)

private lemma restore (w : Fin m → F r) (b : Fin r) (D : Finset ℕ) (u : ℕ → Formal r m)
    (hu : ∀ j ∈ D, specialize w (u j) = FreeGroup.of b ^ j) (x : F r) :
    specialize w (LD (inj r m) b D u x) = x := by
  rw [LD,map_pr]
  conv_rhs => rw [← syl_prod x]
  apply pr_congr
  rintro ⟨i,a⟩ _
  simp only [fD,inj, Function.comp_apply]
  split
  next h =>
    rw [map_zpow,hu _ h.2,h.1,← zpow_natCast,← zpow_mul]
    congr 1
    have eq : ∀ z : ℤ, (z.natAbs : ℤ) * z.sign = z := by
      intro z; rw [mul_comm,Int.sign_mul_natAbs]
    exact eq _
  next => rw [map_zpow,specialize_base]

private lemma unmarked (l : Word r) (b : Fin r) (D : Finset ℕ) (u : ℕ → Formal r m)
    (hl : ∀ p ∈ l, p.1 = b → (ex p.2).toAdd.natAbs ∉ D) :
    pr (fD (inj r m) b D u) l = base r m (eval l) := by
  rw [eval,map_pr]
  apply pr_congr
  intro p hp
  rw [fD,ite_eq_right (fun h => hl p hp h.1 h.2),atom,map_zpow]; rfl

private lemma assign (w : Fin m → F r) (i : Fin m) (l : Word r) (b : Fin r) (j : ℕ)
    (hj : 0 < j) (h : Once b j l) (hw : w i = eval l) :
    ∃ U : Formal r m, specialize w U = FreeGroup.of b ^ j ∧
      ∀ (D : Finset ℕ) (u : ℕ → Formal r m), j ∈ D → u j = U →
      (∀ p ∈ l, p.1 = b → (ex p.2).toAdd.natAbs ∈ D → (ex p.2).toAdd.natAbs = j) →
      LD (inj r m) b D u (w i) = sym r i := by
  obtain ⟨hv,A,B,rfl,hAB⟩ := h
  let U := (base r m (eval A))⁻¹ * sym r i * (base r m (eval B))⁻¹
  refine ⟨U,?_,?_⟩
  · have eq : w i = eval A * (FreeGroup.of b ^ j * eval B) := by
      rw [hw,eval_append]
      congr 1
      change pr atom _ = _
      simp only [eval,pr,List.map_cons,List.prod_cons,atom,ex_pow,zpow_natCast]
    simp only [U,map_mul,map_inv,specialize_base,specialize_sym,eq]
    group
  intro D u hjD hu huniq
  have hA : ∀ p ∈ A, p.1 = b → (ex p.2).toAdd.natAbs ∉ D := by
    intro p hp he hD
    exact hAB p (List.mem_append_left _ hp) ⟨he,huniq p (List.mem_append_left _ hp) he hD⟩
  have hB : ∀ p ∈ B, p.1 = b → (ex p.2).toAdd.natAbs ∉ D := by
    intro p hp he hD
    exact hAB p (List.mem_append_right _ hp)
      ⟨he,huniq p (List.mem_append_right _ (List.mem_cons_of_mem _ hp)) he hD⟩
  have hfj : fD (inj r m) b D u b (FreeGroup.of () ^ j) = U := by
    rw [fD,ex_pow,Int.natAbs_natCast,ite_eq_left ⟨rfl,hjD⟩,hu,
      Int.sign_eq_one_of_pos (by omega),zpow_one]
  rw [hw]
  change LD _ _ _ _ (pr (fun i a => FreeGroup.of i ^ (ex a).toAdd) _) = _
  rw [LD_list _ _ _ _ _ hv,pr_append,unmarked _ _ _ _ hA]
  have eq : pr (fD (inj r m) b D u) (⟨b,FreeGroup.of () ^ j⟩ :: B) =
      U * base r m (eval B) := by
    rw [← unmarked B b D u hB]
    simp only [pr,List.map_cons,List.prod_cons,hfj]
  rw [eq]; unfold U; group

private lemma bad [Nonempty (Fin r)] (m : ℕ) (S : List (F r × F r)) :
    ∃ B : Finset ℕ, B.card ≤ 3 * S.length ∧ ∀ D : Finset ℕ, Disjoint D B →
      ∀ (b : Fin r) (u : ℕ → Formal r m), ∀ q ∈ S, Resp (LD (inj r m) b D u) q := by
  induction S with
  | nil => exact ⟨∅,by simp⟩
  | cons p S ih =>
    obtain ⟨B,hb,h⟩ := ih
    obtain ⟨C,hc,h'⟩ := LD_mul p.1 p.2
    refine ⟨B ∪ C,(Finset.card_union_le _ _).trans (by rw [List.length_cons]; omega),?_⟩
    intro D hd b u q hq
    rw [Finset.disjoint_union_right] at hd
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h' D hd.2 _ (inj r m) b u
    exact h D hd.1 b u _ hq

private lemma interval {s k : ℕ} {i j : Fin m} {t : ℕ} (hi : s + i.val * k < t)
    (hi' : t ≤ s + i.val * k + k) (hj : s + j.val * k < t)
    (hj' : t ≤ s + j.val * k + k) : i = j := by
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · have e := Nat.mul_le_mul_right k (show i.val + 1 ≤ j.val from h)
    rw [Nat.add_mul,one_mul] at e; omega
  · exact h
  · have e := Nat.mul_le_mul_right k (show j.val + 1 ≤ i.val from h)
    rw [Nat.add_mul,one_mul] at e; omega

/-- For `r ≥ 2`, there are `m` words `w i` of bounded width such that, for any `M` products, some
map to formal words sends each `w i` to an indeterminate, is undone by substituting the `w i` back,
fixes the covered elements and respects these products. -/
theorem test_words (hr : 2 ≤ r) (M m : ℕ) (u : I → C) [Finite I] :
    ∃ w : Fin m → F r, (∀ i, size (w i) ≤ 2 * (3 * M + 1) + 1) ∧
      ∀ S : List (F r × F r), S.length ≤ M → ∃ L : F r → Formal r m,
        (∀ x, specialize w (L x) = x) ∧ (∀ x, Covers u x → L x = base r m x) ∧
        (∀ i, L (w i) = sym r i) ∧ ∀ q ∈ S, Resp L q := by
  classical
  let _ := Fintype.ofFinite I
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let _ : Nonempty (Fin r) := ⟨a⟩
  let s := ∑ i, (ex (u i)).toAdd.natAbs
  let k := 3 * M + 1
  let d := fun i : Fin m => s + i.val * k
  let l := fun i => wg a b (d i) k
  let w := fun i => eval (l i)
  have hw : ∀ i, word (w i) = l i := fun i => word_eval (wg_val hab _ _)
  refine ⟨w,?_,?_⟩
  · intro i; rw [size,hw]; exact (width_len (l i)).trans (wg_length _ _ _ _).le
  intro S hS
  obtain ⟨B,hB,hbad⟩ := bad m S
  have choose_j : ∀ i, ∃ j ∈ Finset.Ioc (d i) (d i + k), j ∉ B := by
    intro i
    by_contra! he
    have h := Finset.card_le_card (show Finset.Ioc (d i) (d i + k) ⊆ B from fun _ hx => he _ hx)
    rw [Nat.card_Ioc] at h
    unfold k at h; omega
  choose j hj hn using choose_j
  have bounds := fun i => Finset.mem_Ioc.mp (hj i)
  have hi : Function.Injective j := by
    intro i i' e
    have h := bounds i; rw [e] at h
    exact interval (i := i) (j := i') h.1 h.2 (bounds i').1 (bounds i').2
  let D := Finset.univ.image j
  have hjD : ∀ i, j i ∈ D := fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hdis : Disjoint D B := by
    apply Finset.disjoint_left.mpr
    intro t ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht; exact hn i
  choose V hV hv using fun i => assign w i (l i) b (j i) (Nat.zero_le _ |>.trans_lt (bounds i).1)
    (wg_once hab _ _ (bounds i).1 (bounds i).2) rfl
  let U := Function.extend j V (1 : ℕ → Formal r m)
  have hU : ∀ i, U (j i) = V i := fun i => hi.extend_apply _ _ _
  refine ⟨LD (inj r m) b D U, restore w b D U ?_,?_,?_,hbad D hdis b U⟩
  · intro t ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    rw [hU,hV]
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := hx
    rw [LD,syl_ev _ _ hv]
    apply unmarked
    intro p hp _ hpD
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,_,h⟩ := Finset.mem_image.mp hpD
    have he : j i = (ex (u q.2)).toAdd.natAbs := h
    have hs : (ex (u q.2)).toAdd.natAbs ≤ s := Finset.single_le_sum
      (f := fun i => (ex (u i)).toAdd.natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    have hi := (bounds i).1
    unfold d at hi; omega
  · intro i; refine hv i _ _ (hjD i) (hU i) ?_
    intro p hp he hD
    obtain ⟨i',_,eq⟩ := Finset.mem_image.mp hD
    have hl := remaining hab _ _ p hp he
    have hu := (wg_mem hab _ _ p hp).2 he
    rw [← eq] at hl hu
    have e : i = i' := interval hl hu (bounds i').1 (bounds i').2
    rw [e,eq]

end Palette.Internal.Diagram
