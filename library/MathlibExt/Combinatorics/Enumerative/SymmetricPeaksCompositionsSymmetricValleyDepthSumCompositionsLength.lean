/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SymmetricPeaksCompositions
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import MathlibExt.Combinatorics.Enumerative.CompositionsOddParts

/-!
# Total symmetric valley depth over compositions with a fixed number of parts

For `k > 3`, this module sums the depths by position and by the valley's middle and
outer parts. A marked positive word is removed and reinserted to count the remaining
cuts, giving the binomial coefficient in the total depth formula.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 4(a).
-/

namespace MetaMathlibExt

open Finset

private def valleyAt (l : List ℕ) (i : ℕ) : ℕ :=
  match l.drop i with
  | a :: b :: c :: _ => if a = c then a - b else 0
  | _ => 0

private theorem valleyDepth_positions (l : List ℕ) :
    symmetricValleyDepthSum l = ∑ i ∈ range (l.length - 2), valleyAt l i := by
  induction l with
  | nil => simp [symmetricValleyDepthSum]
  | cons a l ih =>
    rcases l with _ | ⟨b, _ | ⟨c, t⟩⟩
    · simp [symmetricValleyDepthSum]
    · simp [symmetricValleyDepthSum]
    rw [show (a :: b :: c :: t).length - 2 = (b :: c :: t).length - 2 + 1 by simp,
      sum_range_succ', symmetricValleyDepthSum, ih]
    simp only [valleyAt, List.drop_zero, List.drop_succ_cons]
    by_cases hac : a = c
    · subst c
      by_cases hba : b < a
      · simp [hba, Nat.add_comm]
      · simp [hba, Nat.sub_eq_zero_of_le (by omega : a ≤ b)]
    · simp [hac]

private theorem markedWord_card (n k i : ℕ) (word : List ℕ)
    (hpos : ∀ a ∈ word, 0 < a) (hk : word.length < k)
    (hi : i ≤ k - word.length) (hn : word.sum + (k - word.length) ≤ n) :
    (univ.filter (fun c : Composition n => c.length = k ∧
      (c.blocks.drop i).take word.length = word)).card =
      (n - word.sum - 1).choose (k - word.length - 1) := by
  let s := n - word.sum - 1
  have htotal : word.sum + (s + 1) = n := by dsimp [s]; omega
  let e := (compositionEquiv (s + 1)).trans (compositionAsSetEquiv (s + 1))
  have hcuts (S : Finset (Fin s)) : (e.symm S).length = S.card + 1 :=
    compositionCuts_length s S
  have hsplit (c : Composition n)
      (h : (c.blocks.drop i).take word.length = word) :
      c.blocks.take i ++ word ++ (c.blocks.drop i).drop word.length = c.blocks := by
    rw [List.append_assoc]
    nth_rw 1 [← h]
    rw [List.take_append_drop, List.take_append_drop]
  let remove (c : Composition n) (h : (c.blocks.drop i).take word.length = word) :
      Composition (s + 1) :=
    ⟨c.blocks.take i ++ (c.blocks.drop i).drop word.length, fun {a} ha => by
      apply c.blocks_pos
      rw [← hsplit c h]
      simp only [List.mem_append] at ha ⊢
      tauto, by
      have H := congrArg List.sum (hsplit c h)
      simp only [List.sum_append, c.blocks_sum] at H ⊢
      omega⟩
  let insertWord (d : Composition (s + 1)) : Composition n :=
    ⟨d.blocks.take i ++ word ++ d.blocks.drop i, fun {a} ha => by
      simp only [List.mem_append] at ha
      rcases ha with (ha | ha) | ha
      · exact d.blocks_pos (List.mem_of_mem_take ha)
      · exact hpos a ha
      · exact d.blocks_pos (List.mem_of_mem_drop ha), by
      have H := congrArg List.sum (List.take_append_drop i d.blocks)
      simp only [List.sum_append, d.blocks_sum] at H ⊢
      omega⟩
  have hinsert (d : Composition (s + 1)) (hd : d.length = k - word.length) :
      (insertWord d).blocks.drop i = word ++ d.blocks.drop i := by
    have hp : (d.blocks.take i).length = i := by
      simp [List.length_take, d.blocks_length, hd, hi]
    simp only [insertWord, List.append_assoc, List.drop_left' hp]
  change _ = s.choose (k - word.length - 1)
  rw [← show ((univ : Finset (Fin s)).powersetCard (k - word.length - 1)).card =
      s.choose (k - word.length - 1) by simp]
  refine card_bij' (fun c hc => e (remove c (mem_filter.mp hc).2.2))
    (fun S _ => insertWord (e.symm S)) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hl, hw⟩ := (mem_filter.mp hc).2
    have H := congrArg List.length (hsplit c hw)
    simp only [List.length_append, c.blocks_length, hl] at H
    have hr : (remove c hw).length + word.length = k := by
      rw [← Composition.blocks_length]
      simp only [remove, List.length_append]
      omega
    have Hcuts := hcuts (e (remove c hw))
    rw [e.symm_apply_apply] at Hcuts
    simp only [mem_powersetCard, subset_univ, true_and]
    omega
  · intro S hS
    have hS' := (mem_powersetCard.mp hS).2
    have hd : (e.symm S).length = k - word.length := by
      have := hcuts S
      omega
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · rw [← Composition.blocks_length]
      have H := congrArg List.length (List.take_append_drop i (e.symm S).blocks)
      simp only [List.length_append, hd] at H
      simp only [insertWord, List.length_append]
      omega
    · rw [hinsert _ hd, List.take_left]
  · intro c hc
    obtain ⟨hl, hw⟩ := (mem_filter.mp hc).2
    have hp : (c.blocks.take i).length = i := by
      rw [List.length_take, c.blocks_length, hl, min_eq_left (by omega)]
    rw [e.symm_apply_apply]
    apply Composition.ext
    simp only [remove, insertWord, List.take_left' hp, List.drop_left' hp]
    exact hsplit c hw
  · intro S hS
    apply e.symm.injective
    rw [e.symm_apply_apply]
    have hd : (e.symm S).length = k - word.length := by
      have := hcuts S
      have := (mem_powersetCard.mp hS).2
      omega
    have hp : ((e.symm S).blocks.take i).length = i := by
      simp [List.length_take, hd, hi]
    apply Composition.ext
    simp only [remove, insertWord, List.append_assoc, List.take_left' hp, List.drop_left' hp,
      List.drop_append_of_le_length (le_refl word.length), List.drop_length, List.nil_append]
    exact List.take_append_drop i (e.symm S).blocks

private theorem valley_parameters (n k i b m : ℕ) (c : Composition n)
    (hl : c.length = k) (hw : (c.blocks.drop i).take 3 = [b, m, b]) (hmb : m < b) :
    m ∈ Icc 1 ((n - k + 1) / 3) ∧
      b ∈ Icc (m + 1) ((n - m - (k - 3)) / 2) := by
  have hsplit : c.blocks.take i ++ [b, m, b] ++ (c.blocks.drop i).drop 3 =
      c.blocks := by
    rw [List.append_assoc, ← hw, List.take_append_drop, List.take_append_drop]
  have hm : 0 < m := c.blocks_pos (by rw [← hsplit]; simp)
  let rest := c.blocks.take i ++ (c.blocks.drop i).drop 3
  have hrest : ∀ a ∈ rest, 1 ≤ a := by
    intro a ha
    apply c.one_le_blocks
    rw [← hsplit]
    simp only [rest, List.mem_append] at ha ⊢
    tauto
  have hlength : rest.length + 3 = k := by
    have H := congrArg List.length hsplit
    simp only [List.length_append, List.length_cons, List.length_nil, c.blocks_length, hl] at H
    simp only [rest, List.length_append]
    omega
  have hsum : rest.sum + (2 * b + m) = n := by
    have H := congrArg List.sum hsplit
    simp only [List.sum_append, List.sum_cons, List.sum_nil, c.blocks_sum] at H
    simp only [rest, List.sum_append]
    omega
  have := List.length_le_sum_of_one_le rest hrest
  simp only [mem_Icc]
  omega

private theorem sum_valleyAt (n k i : ℕ) (hi : i < k - 2) (hk : 3 < k) :
    ∑ c ∈ univ.filter (fun c : Composition n => c.length = k), valleyAt c.blocks i =
      ∑ m ∈ Icc 1 ((n - k + 1) / 3),
        ∑ b ∈ Icc (m + 1) ((n - m - (k - 3)) / 2),
          (n - 2 * b - m - 1).choose (k - 4) * (b - m) := by
  let mids := Icc 1 ((n - k + 1) / 3)
  let bases (m : ℕ) := Icc (m + 1) ((n - m - (k - 3)) / 2)
  let cs := univ.filter (fun c : Composition n => c.length = k)
  let w (c : Composition n) := valleyAt c.blocks i
  let s := cs.filter (fun c => w c ≠ 0)
  let key (c : Composition n) : Σ _ : ℕ, ℕ :=
    ⟨((c.blocks.drop i).drop 1).headD 0, (c.blocks.drop i).headD 0⟩
  have hmap : ∀ c ∈ s, key c ∈ mids.sigma bases := by
    intro c hc
    have hl := (mem_filter.mp (mem_filter.mp hc).1).2
    have hw := (mem_filter.mp hc).2
    rcases he : c.blocks.drop i with _ | ⟨b, _ | ⟨m, _ | ⟨a, t⟩⟩⟩
    · exact (hw (by simp [w, valleyAt, he])).elim
    · exact (hw (by simp [w, valleyAt, he])).elim
    · exact (hw (by simp [w, valleyAt, he])).elim
    have hpos : (if b = a then b - m else 0) ≠ 0 := by
      simpa only [w, valleyAt, he] using hw
    have hba : b = a := by
      by_contra h
      apply hpos
      simp [h]
    subst a
    have hmb : m < b := by
      have hne : b - m ≠ 0 := by simpa using hpos
      omega
    have hw' : (c.blocks.drop i).take 3 = [b, m, b] := by rw [he]; rfl
    have H := valley_parameters n k i b m c hl hw' hmb
    dsimp only [key]
    rw [he]
    simpa only [mem_sigma, List.drop_succ_cons, List.drop_zero, List.headD_cons] using H
  calc
    ∑ c ∈ cs, w c = ∑ c ∈ s, w c := (sum_filter_ne_zero cs).symm
    _ = ∑ p ∈ mids.sigma bases, ∑ c ∈ s.filter (fun c => key c = p), w c :=
      (sum_fiberwise_of_maps_to hmap w).symm
    _ = _ := by
      rw [sum_sigma]
      refine sum_congr rfl fun m hm => sum_congr rfl fun b hb => ?_
      have hm' := mem_Icc.mp hm
      have hb' := mem_Icc.mp hb
      have hmb : m < b := by omega
      let fiber := s.filter (fun c => key c = ⟨m, b⟩)
      have hF : fiber = univ.filter (fun c : Composition n => c.length = k ∧
          (c.blocks.drop i).take 3 = [b, m, b]) := by
        ext c
        simp only [fiber, s, cs, w, mem_filter, mem_univ, true_and]
        simp only [valleyAt, key]
        rcases he : c.blocks.drop i with _ | ⟨a, _ | ⟨v, _ | ⟨z, t⟩⟩⟩ <;>
          simp
        grind only
      have hconst : ∀ c ∈ fiber, w c = b - m := by
        intro c hc
        have H := (mem_filter.mp (hF ▸ hc)).2.2
        have he : c.blocks.drop i = [b, m, b] ++ (c.blocks.drop i).drop 3 := by
          rw [← H, List.take_append_drop]
        change valleyAt c.blocks i = _
        unfold valleyAt
        rw [he]
        simp
      have hcard : (univ.filter (fun c : Composition n => c.length = k ∧
          (c.blocks.drop i).take 3 = [b, m, b])).card =
          (n - 2 * b - m - 1).choose (k - 4) := by
        have H := markedWord_card n k i [b, m, b]
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            omega)
          (by simpa using hk) (by simpa using (show i ≤ k - 3 by omega))
          (by simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]; omega)
        simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil,
          Nat.add_zero] at H
        convert H using 1
        congr 1
        omega
      change ∑ c ∈ fiber, w c = _
      rw [sum_eq_card_nsmul hconst, hF, hcard, nsmul_eq_mul]
      simp


@[expose] public section

/-- **Total depth of symmetric valleys over compositions with $k > 3$ parts.** For natural
numbers $n$ and $k$ with $k > 3$, the sum, over all compositions $c$ of $n$ with exactly $k$
parts, of the total depth of the symmetric valleys of the sequence of parts of $c$ equals
$$(k-2) \sum_{m=1}^{\lfloor (n-k+1)/3 \rfloor} \sum_{b=m+1}^{\lfloor (n-m-(k-3))/2 \rfloor}
\binom{n-2b-m-1}{k-4}(b-m),$$
where a difference of natural numbers that would be negative is read as $0$.

Source: Walaa Asakly and Noor Kezil, *The Heights of Symmetric Peaks and the Depths of
Symmetric Valleys over Compositions of an Integer*, INTEGERS 26 (2026), Article A65,
Theorem 4(a) (`integers-2026-A65-thm-4`). -/
public theorem symmetricValleyDepthSum_compositions_length (n k : ℕ) (hk : 3 < k) :
    ∑ c ∈ Finset.univ.filter (fun c : Composition n => c.length = k),
        symmetricValleyDepthSum c.blocks =
      (k - 2) * ∑ m ∈ Finset.Icc 1 ((n - k + 1) / 3),
        ∑ b ∈ Finset.Icc (m + 1) ((n - m - (k - 3)) / 2),
          (n - 2 * b - m - 1).choose (k - 4) * (b - m)
    := by
  calc
    _ = ∑ c ∈ univ.filter (fun c : Composition n => c.length = k),
        ∑ i ∈ range (k - 2), valleyAt c.blocks i := by
      refine sum_congr rfl fun c hc => ?_
      rw [valleyDepth_positions, c.blocks_length, (mem_filter.mp hc).2]
    _ = ∑ i ∈ range (k - 2),
        ∑ c ∈ univ.filter (fun c : Composition n => c.length = k),
          valleyAt c.blocks i := sum_comm
    _ = _ := by
      trans ∑ _i ∈ range (k - 2),
        ∑ m ∈ Icc 1 ((n - k + 1) / 3),
          ∑ b ∈ Icc (m + 1) ((n - m - (k - 3)) / 2),
            (n - 2 * b - m - 1).choose (k - 4) * (b - m)
      · exact sum_congr rfl fun i hi => sum_valleyAt n k i (mem_range.mp hi) hk
      · simp

end

end MetaMathlibExt
