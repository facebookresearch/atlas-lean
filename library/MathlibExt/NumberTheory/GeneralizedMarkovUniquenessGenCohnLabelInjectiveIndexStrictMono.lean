/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree
import Mathlib.Tactic.LinearCombination


/-!
# Injectivity and ordering of generalized Cohn labels

Fraction labels of generalized Cohn matrices are unique, and their matrix indices
increase with the order of the fractions, including the endpoint labels.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Corollary 3.23.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Fraction labels of generalized Cohn matrices.** Let $k$ be a natural number and $\ell$ an
integer, and write a pair $(a, b)$ of natural numbers as the fraction $a/b$. An integer
$2 \times 2$ matrix $C$ is labeled by the fraction $q$, written $C = C_q(k, \ell)$, if there is a
path $w$ from the root such that, for one of the three positions (first, second or third), $C$
is the entry in that position of the vertex of the generalized Cohn tree $\mathrm{GCT}(k, \ell)$
at $w$ and $q$ is the entry in that position of the vertex of the Farey tree at $w$.

The paper labels only second entries; here first and third entries carry the labels of the vertex
where they were created, which gives $C_{0/1}$ and $C_{1/0}$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Section 3.2. -/
public def IsGenCohnLabel (k : ℕ) (ℓ : ℤ) (q : ℕ × ℕ) (C : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∃ w, ((fareyTree w).1 = q ∧ (genCohnTree k ℓ w).1 = C) ∨
    ((fareyTree w).2.1 = q ∧ (genCohnTree k ℓ w).2.1 = C) ∨
    ((fareyTree w).2.2 = q ∧ (genCohnTree k ℓ w).2.2 = C)

private def treeEnds {α : Type*} (T : List Bool → α × α × α) : Prop :=
  ∀ w, (T (w ++ [false])).1 = (T w).1 ∧
    (T (w ++ [false])).2.2 = (T w).2.1 ∧
    (T (w ++ [true])).1 = (T w).2.1 ∧
    (T (w ++ [true])).2.2 = (T w).2.2

private def treeOrdered {α : Type*} [LT α] (T : List Bool → α × α × α) : Prop :=
  ∀ w, (T w).1 < (T w).2.1 ∧ (T w).2.1 < (T w).2.2

private theorem tree_bounds {α : Type*} [LinearOrder α] (T : List Bool → α × α × α)
    (he : treeEnds T) (ho : treeOrdered T) (u v : List Bool) :
    (T u).1 ≤ (T (u ++ v)).1 ∧ (T (u ++ v)).2.2 ≤ (T u).2.2 := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v d ih =>
    rw [← List.append_assoc]
    cases d
    · rw [(he (u ++ v)).1, (he (u ++ v)).2.1]
      exact ⟨ih.1, (ho (u ++ v)).2.le.trans ih.2⟩
    · rw [(he (u ++ v)).2.2.1, (he (u ++ v)).2.2.2]
      exact ⟨ih.1.trans (ho (u ++ v)).1.le, ih.2⟩

private theorem tree_branches {α : Type*} [LinearOrder α] (T : List Bool → α × α × α)
    (he : treeEnds T) (ho : treeOrdered T) (u v : List Bool) :
    (T (u ++ false :: v)).2.1 < (T u).2.1 ∧
      (T u).2.1 < (T (u ++ true :: v)).2.1 := by
  have hl := (ho ((u ++ [false]) ++ v)).2.trans_le
    (tree_bounds T he ho (u ++ [false]) v).2
  have hr := (tree_bounds T he ho (u ++ [true]) v).1.trans_lt
    (ho ((u ++ [true]) ++ v)).1
  rw [(he u).2.1] at hl
  rw [(he u).2.2.1] at hr
  simpa only [List.append_assoc, List.singleton_append] using And.intro hl hr

private theorem tree_middle_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (A : List Bool → α × α × α) (B : List Bool → β × β × β)
    (ha : treeEnds A) (hb : treeEnds B) (oa : treeOrdered A) (ob : treeOrdered B)
    (u v w : List Bool) :
    (A (u ++ v)).2.1 < (A (u ++ w)).2.1 ↔
      (B (u ++ v)).2.1 < (B (u ++ w)).2.1 := by
  induction v generalizing u w with
  | nil =>
    cases w with
    | nil => simp
    | cons d w =>
      simp only [List.append_nil]
      cases d
      · simp only [not_lt_of_gt (tree_branches A ha oa u w).1,
          not_lt_of_gt (tree_branches B hb ob u w).1]
      · simp only [(tree_branches A ha oa u w).2, (tree_branches B hb ob u w).2]
  | cons d v ih =>
    cases w with
    | nil =>
      simp only [List.append_nil]
      cases d
      · simp only [(tree_branches A ha oa u v).1, (tree_branches B hb ob u v).1]
      · simp only [not_lt_of_gt (tree_branches A ha oa u v).2,
          not_lt_of_gt (tree_branches B hb ob u v).2]
    | cons e w =>
      cases d <;> cases e
      · simpa only [List.append_assoc, List.singleton_append] using ih (u ++ [false]) w
      · exact iff_of_true ((tree_branches A ha oa u v).1.trans
          (tree_branches A ha oa u w).2) ((tree_branches B hb ob u v).1.trans
          (tree_branches B hb ob u w).2)
      · exact iff_of_false (not_lt_of_gt ((tree_branches A ha oa u w).1.trans
          (tree_branches A ha oa u v).2)) (not_lt_of_gt
          ((tree_branches B hb ob u w).1.trans (tree_branches B hb ob u v).2))
      · simpa only [List.append_assoc, List.singleton_append] using ih (u ++ [true]) w

private def treeValue {α : Type*} (T : List Bool → α × α × α)
    (c : Bool ⊕ List Bool) : α :=
  match c with
  | .inl false => (T []).1
  | .inl true => (T []).2.2
  | .inr w => (T w).2.1

private theorem tree_middle_bounds {α : Type*} [LinearOrder α]
    (T : List Bool → α × α × α) (he : treeEnds T) (ho : treeOrdered T) (w : List Bool) :
    (T []).1 < (T w).2.1 ∧ (T w).2.1 < (T []).2.2 := by
  have h := tree_bounds T he ho [] w
  simp only [List.nil_append] at h
  exact ⟨h.1.trans_lt (ho w).1, (ho w).2.trans_le h.2⟩

private theorem tree_value_lt_iff {α β : Type*} [LinearOrder α] [LinearOrder β]
    (A : List Bool → α × α × α) (B : List Bool → β × β × β)
    (ha : treeEnds A) (hb : treeEnds B) (oa : treeOrdered A) (ob : treeOrdered B)
    (c d : Bool ⊕ List Bool) : treeValue A c < treeValue A d ↔ treeValue B c < treeValue B d := by
  cases c with
  | inl c =>
    cases d with
    | inl d =>
      cases c <;> cases d
      · simp [treeValue]
      · exact iff_of_true ((oa []).1.trans (oa []).2) ((ob []).1.trans (ob []).2)
      · exact iff_of_false (not_lt_of_gt ((oa []).1.trans (oa []).2))
          (not_lt_of_gt ((ob []).1.trans (ob []).2))
      · simp [treeValue]
    | inr w =>
      cases c
      · exact iff_of_true (tree_middle_bounds A ha oa w).1 (tree_middle_bounds B hb ob w).1
      · exact iff_of_false (not_lt_of_gt (tree_middle_bounds A ha oa w).2)
          (not_lt_of_gt (tree_middle_bounds B hb ob w).2)
  | inr v =>
    cases d with
    | inl d =>
      cases d
      · exact iff_of_false (not_lt_of_gt (tree_middle_bounds A ha oa v).1)
          (not_lt_of_gt (tree_middle_bounds B hb ob v).1)
      · exact iff_of_true (tree_middle_bounds A ha oa v).2 (tree_middle_bounds B hb ob v).2
    | inr w =>
      simpa only [treeValue, List.nil_append] using tree_middle_lt_iff A B ha hb oa ob [] v w

private theorem tree_canonical {α : Type*} (T : List Bool → α × α × α)
    (he : treeEnds T) (w : List Bool) :
    (∃ c, treeValue T c = (T w).1) ∧
    (∃ c, treeValue T c = (T w).2.1) ∧ (∃ c, treeValue T c = (T w).2.2) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨⟨.inl false, rfl⟩, ⟨.inr [], rfl⟩, ⟨.inl true, rfl⟩⟩
  | append_singleton w d ih =>
    refine ⟨?_, ⟨.inr (w ++ [d]), rfl⟩, ?_⟩
    · cases d
      · simpa only [(he w).1] using ih.1
      · simpa only [(he w).2.2.1] using ih.2.1
    · cases d
      · simpa only [(he w).2.1] using ih.2.1
      · simpa only [(he w).2.2.2] using ih.2.2

private def mapTree {α β : Type*} (f : α → β) (T : List Bool → α × α × α) :
    List Bool → β × β × β :=
  fun w => (f (T w).1, f (T w).2.1, f (T w).2.2)

private theorem mapTree_ends {α β : Type*} (f : α → β) (T : List Bool → α × α × α)
    (h : treeEnds T) : treeEnds (mapTree f T) := by
  intro w
  exact ⟨congrArg f (h w).1, congrArg f (h w).2.1,
    congrArg f (h w).2.2.1, congrArg f (h w).2.2.2⟩

private theorem mapTree_value {α β : Type*} (f : α → β) (T : List Bool → α × α × α)
    (c : Bool ⊕ List Bool) : treeValue (mapTree f T) c = f (treeValue T c) := by
  cases c with
  | inl b => cases b <;> rfl
  | inr w => rfl

private def fractionValue (q : ℕ × ℕ) : ℚ := (q.1 : ℚ) / (q.1 + q.2)

private theorem fraction_sum_pos (q : ℕ × ℕ) (h : Nat.Coprime q.1 q.2) :
    0 < (q.1 : ℚ) + q.2 := by
  have hn : 0 < q.1 + q.2 := by
    by_contra hn
    have hz : q.1 = 0 ∧ q.2 = 0 := by omega
    simp only [hz.1, hz.2, Nat.coprime_zero_left] at h
    omega
  exact_mod_cast hn

private theorem fraction_lt (q r : ℕ × ℕ) (hq : Nat.Coprime q.1 q.2)
    (hr : Nat.Coprime r.1 r.2) :
    fractionValue q < fractionValue r ↔ q.1 * r.2 < r.1 * q.2 := by
  rw [fractionValue, fractionValue, div_lt_div_iff₀ (fraction_sum_pos q hq) (fraction_sum_pos r hr)]
  have hc : (q.1 : ℚ) * r.2 < r.1 * q.2 ↔ q.1 * r.2 < r.1 * q.2 := by
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    apply hc.mp
    nlinarith
  · intro h
    have h := hc.mpr h
    nlinarith

private theorem fraction_eq (q r : ℕ × ℕ) (hq : Nat.Coprime q.1 q.2)
    (hr : Nat.Coprime r.1 r.2) (h : fractionValue q = fractionValue r) : q = r := by
  have hc : q.1 * r.2 = r.1 * q.2 := by
    have h' := (div_eq_div_iff (fraction_sum_pos q hq).ne'
      (fraction_sum_pos r hr).ne').mp h
    have he : (q.1 : ℚ) * r.2 = r.1 * q.2 := by nlinarith
    exact_mod_cast he
  apply Prod.ext
  · apply Nat.dvd_antisymm
    · exact hq.dvd_mul_right.mp ⟨r.2, hc.symm⟩
    · exact hr.dvd_mul_right.mp ⟨q.2, hc⟩
  · apply Nat.dvd_antisymm
    · exact hq.symm.dvd_mul_left.mp ⟨r.1, by simpa [Nat.mul_comm] using hc⟩
    · exact hr.symm.dvd_mul_left.mp ⟨q.1, by simpa [Nat.mul_comm] using hc.symm⟩

private theorem farey_ends : treeEnds fareyTree := by
  intro w
  simp only [fareyTree_append_singleton]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem farey_ordered : treeOrdered (mapTree fractionValue fareyTree) := by
  intro w
  have hc := fareyTree_properties.2.1 w
  have ho := fareyTree_properties.2.2.2 w
  exact ⟨(fraction_lt _ _ hc.1 hc.2.1).mpr ho.1,
    (fraction_lt _ _ hc.2.1 hc.2.2.1).mpr ho.2⟩

private def matrixIndex (M : Matrix (Fin 2) (Fin 2) ℤ) : ℚ := (M 0 0 : ℚ) / M 0 1

private theorem cohn_ends (k : ℕ) (ℓ : ℤ) : treeEnds (genCohnTree k ℓ) := by
  intro w
  simp only [genCohnTree_eq_wideGenCohnTree, ← List.cons_append,
    wideGenCohnTree_append_singleton]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem matrix_triple_order (k : ℕ) (P Q R : Matrix (Fin 2) (Fin 2) ℤ)
    (hP : IsGenCohnMatrix k P) (hQ : IsGenCohnMatrix k Q) (hR : IsGenCohnMatrix k R)
    (hrel : Q = P * R - genCohnS k) (ha : 0 < P 0 1) (hb : 0 < Q 0 1) (hc : 0 < R 0 1) :
    matrixIndex P < matrixIndex Q ∧ matrixIndex Q < matrixIndex R := by
  obtain ⟨a, hpa, _, tp⟩ := hP.2
  obtain ⟨b, hqb, _, tq⟩ := hQ.2
  rw [← hpa, Matrix.trace_fin_two] at tp
  rw [← hqb, Matrix.trace_fin_two] at tq
  have hl : P.adjugate * (Q + genCohnS k) = R := by
    rw [← (eq_sub_iff_add_eq.mp hrel).symm, ← mul_assoc, Matrix.adjugate_mul,
      hP.det_eq_one, one_smul, one_mul]
  have hr' : (Q + genCohnS k) * R.adjugate = P := by
    rw [← (eq_sub_iff_add_eq.mp hrel).symm, mul_assoc, Matrix.mul_adjugate,
      hR.det_eq_one, one_smul, mul_one]
  have hl' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hl
  have hr'' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) hr'
  simp only [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.add_apply, genCohnS_apply] at hl' hr''
  norm_num at hl' hr''
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hgap : Q 0 0 * P 0 1 - P 0 0 * Q 0 1 = R 0 1 + k * Q 0 1 := by
    linear_combination (P 0 1) * tq - (Q 0 1) * tp + hl'
  have hg₁ : P 0 0 * Q 0 1 < Q 0 0 * P 0 1 := by
    linarith only [hgap, hc, mul_nonneg hk hb.le]
  have hg₂ : Q 0 0 * R 0 1 < R 0 0 * Q 0 1 := by
    nlinarith only [hr'', ha, mul_nonneg hk hc.le]
  have ha' : (0 : ℚ) < P 0 1 := by exact_mod_cast ha
  have hb' : (0 : ℚ) < Q 0 1 := by exact_mod_cast hb
  have hc' : (0 : ℚ) < R 0 1 := by exact_mod_cast hc
  exact ⟨(div_lt_div_iff₀ ha' hb').mpr (by exact_mod_cast hg₁),
    (div_lt_div_iff₀ hb' hc').mpr (by exact_mod_cast hg₂)⟩

private theorem cohn_ordered (k : ℕ) (ℓ : ℤ) :
    treeOrdered (mapTree matrixIndex (genCohnTree k ℓ)) := by
  intro w
  have ht := (wideGenCohnTree_isGenCohnTriple k ℓ).1 (false :: w)
  obtain ⟨hP, hQ, hR, hrel, hp, hq, hr, hm⟩ := ht
  apply matrix_triple_order k _ _ _ hP hQ hR hrel
  · rw [hp]
    exact_mod_cast hm.1
  · rw [hq]
    exact_mod_cast hm.2.1
  · rw [hr]
    exact_mod_cast hm.2.2.1

private def pairTree {α β : Type*} (A : List Bool → α × α × α)
    (B : List Bool → β × β × β) : List Bool → (α × β) × (α × β) × (α × β) :=
  fun w => (((A w).1, (B w).1), ((A w).2.1, (B w).2.1), ((A w).2.2, (B w).2.2))

private theorem pairTree_ends {α β : Type*} (A : List Bool → α × α × α)
    (B : List Bool → β × β × β) (ha : treeEnds A) (hb : treeEnds B) :
    treeEnds (pairTree A B) := by
  intro w
  exact ⟨congrArg₂ Prod.mk (ha w).1 (hb w).1,
    congrArg₂ Prod.mk (ha w).2.1 (hb w).2.1,
    congrArg₂ Prod.mk (ha w).2.2.1 (hb w).2.2.1,
    congrArg₂ Prod.mk (ha w).2.2.2 (hb w).2.2.2⟩

private theorem pairTree_value {α β : Type*} (A : List Bool → α × α × α)
    (B : List Bool → β × β × β) (c : Bool ⊕ List Bool) :
    treeValue (pairTree A B) c = (treeValue A c, treeValue B c) := by
  cases c with
  | inl b => cases b <;> rfl
  | inr w => rfl

private theorem label_canonical (k : ℕ) (ℓ : ℤ) (q : ℕ × ℕ)
    (C : Matrix (Fin 2) (Fin 2) ℤ) (h : IsGenCohnLabel k ℓ q C) :
    ∃ c, treeValue fareyTree c = q ∧ treeValue (genCohnTree k ℓ) c = C := by
  rcases h with ⟨w, h | h | h⟩
  · obtain ⟨c, hc⟩ := (tree_canonical (pairTree fareyTree (genCohnTree k ℓ))
      (pairTree_ends _ _ farey_ends (cohn_ends k ℓ)) w).1
    rw [pairTree_value] at hc
    exact ⟨c, (congrArg Prod.fst hc).trans h.1, (congrArg Prod.snd hc).trans h.2⟩
  · obtain ⟨c, hc⟩ := (tree_canonical (pairTree fareyTree (genCohnTree k ℓ))
      (pairTree_ends _ _ farey_ends (cohn_ends k ℓ)) w).2.1
    rw [pairTree_value] at hc
    exact ⟨c, (congrArg Prod.fst hc).trans h.1, (congrArg Prod.snd hc).trans h.2⟩
  · obtain ⟨c, hc⟩ := (tree_canonical (pairTree fareyTree (genCohnTree k ℓ))
      (pairTree_ends _ _ farey_ends (cohn_ends k ℓ)) w).2.2
    rw [pairTree_value] at hc
    exact ⟨c, (congrArg Prod.fst hc).trans h.1, (congrArg Prod.snd hc).trans h.2⟩

private theorem label_coprime (k : ℕ) (ℓ : ℤ) (q : ℕ × ℕ)
    (C : Matrix (Fin 2) (Fin 2) ℤ) (h : IsGenCohnLabel k ℓ q C) : Nat.Coprime q.1 q.2 := by
  rcases h with ⟨w, h | h | h⟩
  · rw [← h.1]
    exact (fareyTree_properties.2.1 w).1
  · rw [← h.1]
    exact (fareyTree_properties.2.1 w).2.1
  · rw [← h.1]
    exact (fareyTree_properties.2.1 w).2.2.1

private theorem label_comparison (k : ℕ) (ℓ : ℤ) (q q' : ℕ × ℕ)
    (C C' : Matrix (Fin 2) (Fin 2) ℤ)
    (h : IsGenCohnLabel k ℓ q C) (h' : IsGenCohnLabel k ℓ q' C') :
    fractionValue q < fractionValue q' ↔ matrixIndex C < matrixIndex C' := by
  obtain ⟨c, hc, hC⟩ := label_canonical k ℓ q C h
  obtain ⟨d, hd, hD⟩ := label_canonical k ℓ q' C' h'
  have he := tree_value_lt_iff (mapTree fractionValue fareyTree)
    (mapTree matrixIndex (genCohnTree k ℓ))
    (mapTree_ends _ _ farey_ends) (mapTree_ends _ _ (cohn_ends k ℓ))
    farey_ordered (cohn_ordered k ℓ) c d
  simpa only [mapTree_value, hc, hd, hC, hD] using he

/-- **The Cohn labeling is injective and increasing.** Fix a natural number $k$ and an integer
$\ell$. Write fractions $a/b$, with $a$ and $b$ natural numbers, as pairs $(a, b)$, compared by
cross multiplication ($a/b < c/d$ means $ad < cb$), and write $C = C_q(k, \ell)$ when the
matrix $C$ carries the fraction label $q$ in the $k$-generalized Cohn tree $\mathrm{GCT}(k, \ell)$.
For an integer $2 \times 2$ matrix $M = (m_{ij})$ let $I_M = m_{11}/m_{12} \in \mathbb{Q}$.
(1) If $C = C_q(k, \ell)$ and $C = C_{q'}(k, \ell)$, then $q = q'$. (2) If $C = C_q(k, \ell)$,
$C' = C_{q'}(k, \ell)$ and $q < q'$, then $I_C < I_{C'}$.

Source: Y. Gyoda and S. Maruyama, *Uniqueness Theorem of Generalized Markov Numbers That
Are Prime Powers*, INTEGERS 26 (2026), Article A91, Corollary 3.23. -/
public theorem genCohnLabel_injective_index_strictMono (k : ℕ) (ℓ : ℤ) :
    (∀ q q' C, IsGenCohnLabel k ℓ q C → IsGenCohnLabel k ℓ q' C → q = q') ∧
    ∀ q q' C C', IsGenCohnLabel k ℓ q C → IsGenCohnLabel k ℓ q' C' → q.1 * q'.2 < q'.1 * q.2 →
      (C 0 0 : ℚ) / C 0 1 < (C' 0 0 : ℚ) / C' 0 1
    := by
  constructor
  · intro q q' C h h'
    have hq := label_coprime k ℓ q C h
    have hq' := label_coprime k ℓ q' C h'
    rcases lt_trichotomy (fractionValue q) (fractionValue q') with hl | he | hr
    · exact ((lt_irrefl (matrixIndex C)) ((label_comparison k ℓ q q' C C h h').mp hl)).elim
    · exact fraction_eq q q' hq hq' he
    · exact ((lt_irrefl (matrixIndex C)) ((label_comparison k ℓ q' q C C h' h).mp hr)).elim
  · intro q q' C C' h h' hlt
    exact (label_comparison k ℓ q q' C C' h h').mp
      ((fraction_lt q q' (label_coprime k ℓ q C h) (label_coprime k ℓ q' C' h')).mpr hlt)

end

end MetaMathlibExt
