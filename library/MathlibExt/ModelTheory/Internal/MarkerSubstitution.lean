/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.Internal.SyllableWidth
import Mathlib.Tactic.Group
import MathlibExt.ModelTheory.Internal.OneVariableWidth

/-! # Syllable substitutions that reflect nonidentity -/

@[expose] public section

namespace Palette.Internal
open Merz
variable {r m j : ℕ} {b : Fin r} {X : F r}

private def Mark (b : Fin r) (j : ℕ) (p : Letter r) := p.1 = b ∧ (ex p.2).toAdd.natAbs = j

private lemma cut_mark (b : Fin r) (j : ℕ) (l : Word r) :
    (∀ p ∈ l, ¬ Mark b j p) ∨ ∃ (A : Word r) (p : Letter r) (B : Word r),
      l = A ++ p :: B ∧ Mark b j p ∧ ∀ t ∈ A, ¬ Mark b j t := by
  induction l with
  | nil => exact Or.inl (by simp)
  | cons t l ih =>
    by_cases ht : Mark b j t
    · exact Or.inr ⟨[], t, l, rfl, ht, by simp⟩
    rcases ih with h | ⟨A,p,B,rfl,hp,hA⟩
    · exact Or.inl (List.forall_mem_cons.mpr ⟨ht,h⟩)
    · exact Or.inr ⟨t :: A,p,B,rfl,hp,List.forall_mem_cons.mpr ⟨ht,hA⟩⟩

private lemma fj_plain (l : Word r) (h : ∀ p ∈ l, ¬ Mark b j p) :
    pr (fj FreeGroup.of b j X) l = eval l := by
  apply pr_congr
  intro p hp
  have h₁ : ¬ (p.1 = b ∧ (ex p.2).toAdd = (j : ℤ)) := by
    rintro ⟨e,f⟩; exact h p hp ⟨e,by omega⟩
  have h₂ : ¬ (p.1 = b ∧ (ex p.2).toAdd = -(j : ℤ)) := by
    rintro ⟨e,f⟩; exact h p hp ⟨e,by omega⟩
  rw [fj,ite_eq_right h₁,ite_eq_right h₂]; rfl
private lemma fj_sign {p : Letter r} (h : Mark b j p) (X : F r) :
    ∃ s, fj FreeGroup.of b j X p.1 p.2 = orient X s := by
  obtain ⟨e,f⟩ := h
  by_cases h : (ex p.2).toAdd = (j : ℤ)
  · exact ⟨true,by simp [orient,fj,e,h]⟩
  · have h' : (ex p.2).toAdd = -(j : ℤ) := by omega
    exact ⟨false,by rw [fj,ite_eq_right (fun k => h k.2),ite_eq_left ⟨e,h'⟩]; rfl⟩
private lemma eval_ne {l : Word r} (h : Val l) (hn : l ≠ []) : eval l ≠ 1 := by
  intro he; exact hn ((word_eval h).symm.trans (by rw [he, word_one]))

private lemma tail_decode (b : Fin r) (j : ℕ) (X : F r) (s : Bool) (l : Word r)
    (h : Val l) (hh : ∀ p ∈ l.head?, p.1 ≠ b) (hw : width l ≤ m) :
    Tail X m s (orient X s * pr (fj FreeGroup.of b j X) l) := by
  rcases cut_mark b j l with hp | ⟨A,p,B,e,hp,hA⟩
  · rw [fj_plain _ hp]
    exact Tail.last s (by rwa [size, word_eval h])
  subst l
  have v := val_right h
  have hB : Val B := ⟨fun t ht => v.1 t (List.mem_cons_of_mem _ ht), v.2.tail⟩
  have hl : A ≠ [] := by rintro rfl; exact hh p (by simp) hp.1
  have hk : ∀ t ∈ B.head?, t.1 ≠ b := by
    intro t ht; rw [← hp.1]; exact ((List.isChain_cons.mp v.2).1 t ht).symm
  have hwA : width A ≤ m := (width_le (k := A ++ p :: B)
    (fun _ ht => List.mem_append_left _ ht)).trans hw
  have hwB : width B ≤ m := (width_le (k := A ++ p :: B)
    (fun _ ht => List.mem_append_right _ (List.mem_cons_of_mem _ ht))).trans hw
  obtain ⟨t,ht⟩ := fj_sign hp X
  have ih := tail_decode b j X t B hB hk hwB
  rw [pr_append,fj_plain _ hA]
  have e : pr (fj FreeGroup.of b j X) (p :: B) = orient X t * pr (fj FreeGroup.of b j X) B := by
    simp [pr, ht]
  rw [e]
  exact Tail.step s (by rwa [size,word_eval (val_left h)]) (eval_ne (val_left h) hl) ih
termination_by l.length
decreasing_by
  subst_vars
  simp only [List.length_append, List.length_cons]
  omega

lemma decode_ne (b : Fin r) (j : ℕ) (X : F r) (hx : 2 * (3 * m + 3) + 1 < size X)
    {w : F r} (hw : size w ≤ m) (hn : w ≠ 1) : Lj FreeGroup.of b j X w ≠ 1 := by
  change pr (fj FreeGroup.of b j X) (word w) ≠ 1
  rcases cut_mark b j (word w) with hp | ⟨A,p,B,e,hp,hA⟩
  · rwa [fj_plain _ hp,eval_word]
  have h := val_word w
  rw [e] at h
  rw [size,e] at hw
  have v := val_right h
  have hB : Val B := ⟨fun t ht => v.1 t (List.mem_cons_of_mem _ ht), v.2.tail⟩
  have hk : ∀ t ∈ B.head?, t.1 ≠ b := by
    intro t ht; rw [← hp.1]; exact ((List.isChain_cons.mp v.2).1 t ht).symm
  have hwA : width A ≤ m := (width_le (k := A ++ p :: B)
    (fun _ ht => List.mem_append_left _ ht)).trans hw
  have hwB : width B ≤ m := (width_le (k := A ++ p :: B)
    (fun _ ht => List.mem_append_right _ (List.mem_cons_of_mem _ ht))).trans hw
  obtain ⟨t,ht⟩ := fj_sign hp X
  have hlarge := (tail_decode b j X t B hB hk hwB).large hx
  rw [e,pr_append,fj_plain _ hA]
  have ep : pr (fj FreeGroup.of b j X) (p :: B) = orient X t * pr (fj FreeGroup.of b j X) B := by
    simp [pr,ht]
  rw [ep]
  intro he
  rw [← inv_eq_of_mul_eq_one_right he, size_inv,size,word_eval (val_left h)] at hlarge
  omega

lemma width_len (l : Word r) : width l ≤ l.length := by
  simpa only [width, List.length_map] using (l.map Sigma.snd).toFinset_card_le

lemma solve_large {l : Word r} (ho : Once b j l) {y : F r}
    (hy : 2 * (3 * m + 3) + 1 + l.length + 2 < size y) :
    ∃ X : F r, 2 * (3 * m + 3) + 1 < size X ∧ Lj FreeGroup.of b j X (eval l) = y := by
  obtain ⟨hv,A,B,rfl,h⟩ := ho
  let X := (eval A)⁻¹ * y * (eval B)⁻¹
  have he : eval A * (X * eval B) = y := by unfold X; group
  refine ⟨X, ?_, ?_⟩
  · have hA : size (eval A) ≤ A.length := by rw [size, word_eval (val_left hv)]; exact width_len _
    have v := val_right hv
    have hB : Val B := ⟨fun p hp => v.1 p (List.mem_cons_of_mem _ hp), v.2.tail⟩
    have hb : size (eval B) ≤ B.length := by rw [size,word_eval hB]; exact width_len _
    have h₁ := size_mul (eval A) (X * eval B)
    rw [he] at h₁
    have h₂ := size_mul X (eval B)
    rw [List.length_append, List.length_cons] at hy
    omega
  · change pr (fj FreeGroup.of b j X) (word (eval _)) = y
    rw [word_eval hv, pr_append, fj_plain _ (fun p hp => h p (List.mem_append_left _ hp))]
    have hB := fj_plain (b := b) (j := j) (X := X) B (fun p hp => h p (List.mem_append_right _ hp))
    have hf : fj FreeGroup.of b (j : ℤ) X b (FreeGroup.of () ^ j) = X := by
      rw [fj,ite_eq_left ⟨rfl,ex_pow j⟩]
    simpa only [pr,List.map_cons,List.prod_cons,hf] using
      (show eval A * (X * pr (fj FreeGroup.of b j X) B) = y by rw [hB,he])

end Palette.Internal
