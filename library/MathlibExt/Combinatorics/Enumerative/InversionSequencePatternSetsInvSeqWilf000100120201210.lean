/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.InversionSequencePatternSets
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.List.Triplewise

/-!
# Exchanging 201 and 210 alongside 000, 100 and 120

We prove both equivalences, with either `101` or `110` forbidden, by reversing the
strictly monotone runs below a leading record. The map preserves multiplicities,
positional inversion bounds and the remaining pattern restrictions, and is an involution.

## References

* Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
  (2024), Article A76, Theorem 8.
-/

namespace MetaMathlibExt

private def Allowed (no110 asc : Bool) (a x y : ℕ) : Prop :=
  (x = y → a ≤ x) ∧ (a < x → a ≤ y) ∧
    (x < a → y < a → (if asc then x < y else y < x)) ∧
    if no110 then a = x → a ≤ y else a = y → a ≤ x

private def No000 (x y z : ℕ) : Prop := ¬ (x = y ∧ y = z)

private theorem no000_perm {l r : List ℕ} (h : l.Perm r)
    (ht : l.Triplewise No000) : r.Triplewise No000 := by
  induction h with
  | nil => exact ht
  | cons a h ih =>
    obtain ⟨hp, ht⟩ := List.triplewise_cons.mp ht
    exact List.Triplewise.cons (h.pairwise hp (fun {x y} hxy => by
      dsimp [No000] at hxy ⊢
      omega)) (ih ht)
  | swap a b l =>
    obtain ⟨hp, hq, ht⟩ := (by
      simpa only [List.triplewise_cons, List.pairwise_cons] using ht)
    apply List.Triplewise.cons
    · apply List.pairwise_cons.mpr
      exact ⟨fun x hx => by have := hp.1 x hx; dsimp [No000] at this ⊢; omega, hq⟩
    · exact List.Triplewise.cons hp.2 ht
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂ (ih₁ ht)

private theorem allowed_above (b s : Bool) {a x y : ℕ} (hx : a ≤ x) (hy : a ≤ y) :
    Allowed b s a x y := by
  cases b <;> simp [Allowed] <;> omega

private theorem split_descent {b s : Bool} {a x : ℕ} {r : List ℕ} (hxa : x < a)
    (hp : (x :: r).Pairwise (Allowed b s a)) :
    ∃ v w, x :: r = v ++ w ∧ (∀ y ∈ v, y < a) ∧ v.Pairwise (fun x y => if s then x < y else y < x) ∧
      (∀ y ∈ w, a ≤ y) ∧ (b = false → ∀ y ∈ w, a < y) := by
  have hpersist : (x :: r).Pairwise fun y z => a ≤ y → a ≤ z := by
    apply hp.imp_of_mem
    intro y z hy hz h hay
    by_cases hay' : a < y
    · exact h.2.1 hay'
    · have he : y = a := by omega
      cases b
      · have hymem : y ∈ r := by
          rcases List.mem_cons.mp hy with heq | hy
          · subst y; omega
          · exact hy
        have hxy := (List.pairwise_cons.mp hp).1 y hymem
        simp only [Allowed, Bool.false_eq_true, ↓reduceIte] at hxy
        omega
      · exact h.2.2.2 he.symm
  have split {l : List ℕ} (h : l.Pairwise fun y z => a ≤ y → a ≤ z) :
      ∃ v w, l = v ++ w ∧ (∀ y ∈ v, y < a) ∧ ∀ y ∈ w, a ≤ y := by
    induction l with
    | nil => exact ⟨[], [], rfl, by simp, by simp⟩
    | cons y l ih =>
      obtain ⟨hy, hl⟩ := List.pairwise_cons.mp h
      by_cases hya : y < a
      · obtain ⟨v, w, rfl, hv, hw⟩ := ih hl
        exact ⟨y :: v, w, rfl, by simpa using And.intro hya hv, hw⟩
      · exact ⟨[], y :: l, rfl, by simp,
          by simpa using And.intro (Nat.le_of_not_gt hya) (fun z hz => hy z hz (by omega))⟩
  obtain ⟨v, w, he, hv, hw⟩ := split hpersist
  have hpair := hp
  rw [he] at hpair
  refine ⟨v, w, he, hv, (List.pairwise_append.mp hpair).1.imp_of_mem ?_, hw, ?_⟩
  · intro y z hy hz h
    exact h.2.2.1 (hv y hy) (hv z hz)
  · intro hb y hy
    subst b
    have hxw : y ∈ r := by
      have hmem : y ∈ x :: r := by rw [he]; exact List.mem_append_right _ hy
      rcases List.mem_cons.mp hmem with h | h
      · subst y; have := hw x hy; omega
      · exact h
    have hxy := (List.pairwise_cons.mp hp).1 y hxw
    simp only [Allowed, Bool.false_eq_true, ↓reduceIte] at hxy
    have := hw y hy
    omega

open scoped Classical in
private noncomputable def flip : List ℕ → List ℕ
  | [] => []
  | a :: r =>
    if ∃ x t, r = x :: t ∧ x < a then
      a :: ((r.takeWhile (· < a)).reverse ++ flip (r.dropWhile (· < a)))
    else a :: flip r
termination_by l => l.length
decreasing_by
  · exact Nat.lt_succ_of_le (List.length_dropWhile_le _ _)
  · simp

private theorem flip_block {a : ℕ} {v w : List ℕ} (hv : ∀ x ∈ v, x < a)
    (hw : ∀ x ∈ w, a ≤ x) (hne : v ≠ []) :
    flip (a :: (v ++ w)) = a :: (v.reverse ++ flip w) := by
  have hcut : (v ++ w).takeWhile (· < a) = v ∧ (v ++ w).dropWhile (· < a) = w := by
    rw [List.takeWhile_append_of_pos (fun x hx => decide_eq_true (hv x hx)),
      List.dropWhile_append_of_pos (fun x hx => decide_eq_true (hv x hx))]
    cases w with
    | nil => simp
    | cons x w => simp [(hw x (by simp)).not_gt]
  have hfirst : ∃ x t, v ++ w = x :: t ∧ x < a := by
    cases v with
    | nil => contradiction
    | cons x v => exact ⟨x, v ++ w, rfl, hv x (by simp)⟩
  rw [flip, ite_eq_left hfirst, hcut.1, hcut.2]

private theorem flip_head (a : ℕ) (r : List ℕ) : ∃ t, flip (a :: r) = a :: t := by
  rw [flip]
  split <;> exact ⟨_, rfl⟩

private theorem ordered_triples {b s : Bool} {v : List ℕ}
    (h : v.Pairwise (fun x y => if s then x < y else y < x)) :
    v.Triplewise (Allowed b s) := by
  rw [List.triplewise_iff_getElem]
  intro i j k hij hjk hk
  have hxy := List.pairwise_iff_getElem.mp h i j (by omega) (by omega) hij
  have hyz := List.pairwise_iff_getElem.mp h j k (by omega) hk hjk
  cases b <;> cases s <;> simp [Allowed] at * <;> omega

private theorem block_triples {b s : Bool} {a : ℕ} {v : List ℕ}
    (hv : ∀ x ∈ v, x < a) (hs : v.Pairwise (fun x y => if s then x < y else y < x)) :
    (a :: v).Triplewise (Allowed b s) := by
  apply List.Triplewise.cons _ (ordered_triples hs)
  apply hs.imp_of_mem
  intro x y hx hy hxy
  have := hv x hx
  have := hv y hy
  cases b <;> cases s <;> simp [Allowed] at * <;> omega

private theorem join_block {b s : Bool} {a : ℕ} {v w : List ℕ}
    (hv : ∀ x ∈ v, x < a) (hs : v.Pairwise (fun x y => if s then x < y else y < x))
    (ht : w.Triplewise (Allowed b s)) (hw : ∀ x ∈ w, a ≤ x)
    (hw' : b = false → ∀ x ∈ w, a < x) :
    ((a :: v) ++ w).Triplewise (Allowed b s) := by
  refine List.triplewise_append.mpr ⟨block_triples hv hs, ht, ?_, ?_⟩
  · intro x hx
    apply List.pairwise_of_forall_mem_list
    intro y hy z hz
    have hxa : x ≤ a := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact (hv x hx).le
    exact allowed_above b s (hxa.trans (hw y hy)) (hxa.trans (hw z hz))
  · intro z hz
    apply List.pairwise_cons.mpr
    constructor
    · intro x hx
      have := hv x hx
      have := hw z hz
      cases b
      · have := hw' rfl z hz
        simp [Allowed]
        omega
      · simp [Allowed]
        omega
    · apply hs.imp_of_mem
      intro x y hx hy hxy
      have := hv x hx
      have := hv y hy
      have := hw z hz
      cases b <;> cases s <;> simp [Allowed] at * <;> omega

private theorem flip_spec {b s : Bool} {m : ℕ} {l : List ℕ}
    (ht : l.Triplewise (Allowed b s)) (hb : ∀ i (hi : i < l.length), l[i] ≤ m + i) :
    (flip l).Perm l ∧ (flip l).Triplewise (Allowed b (!s)) ∧
      (∀ i (hi : i < (flip l).length), (flip l)[i] ≤ m + i) ∧ flip (flip l) = l := by
  cases l with
  | nil => simp [flip, hb]
  | cons a r =>
    obtain ⟨hp, ht'⟩ := List.triplewise_cons.mp ht
    cases r with
    | nil =>
      have ha : a ≤ m := hb 0 (by simp)
      simpa [flip] using ha
    | cons x r =>
      by_cases hx : x < a
      · obtain ⟨v, w, he, hv, hs, hw, hw'⟩ := split_descent hx hp
        have hne : v ≠ [] := by
          intro hvnil
          have hxw : x ∈ w := by simpa [hvnil] using congrArg (fun l => x ∈ l) he
          have := hw x hxw
          omega
        have htw : ((a :: v) ++ w).Triplewise (Allowed b s) := by
          simpa [← he] using ht
        have hbw : ∀ i (hi : i < ((a :: v) ++ w).length),
            ((a :: v) ++ w)[i] ≤ m + i := by simpa [← he] using hb
        have ⟨hperm, htrip, hbound, hinv⟩ :=
          flip_spec (m := m + (a :: v).length) (List.triplewise_append.mp htw).2.1 (by
            intro i hi
            have h := hbw ((a :: v).length + i) (by simp; omega)
            rw [List.getElem_append_right (by omega)] at h
            simpa only [Nat.add_sub_cancel_left, Nat.add_assoc] using h)
        have hv' (y) (hy : y ∈ v.reverse) := hv y (List.mem_reverse.mp hy)
        have hwf (y) (hy : y ∈ flip w) := hw y (hperm.mem_iff.mp hy)
        have hwf' : b = false → ∀ y ∈ flip w, a < y :=
          fun hb y hy => hw' hb y (hperm.mem_iff.mp hy)
        have hrev : v.reverse.Pairwise (fun x y => if !s then x < y else y < x) := by
          rw [List.pairwise_reverse]
          cases s <;> exact hs
        have hqperm : (a :: v.reverse).Perm (a :: v) := (List.reverse_perm v).cons a
        have hfirst : flip (a :: x :: r) = a :: (v.reverse ++ flip w) := by
          rw [he]
          exact flip_block hv hw hne
        rw [hfirst]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [← he] using hqperm.append hperm
        · exact join_block hv' hrev htrip hwf hwf'
        · change ∀ i (hi : i < ((a :: v.reverse) ++ flip w).length),
            ((a :: v.reverse) ++ flip w)[i] ≤ m + i
          intro i hi
          by_cases h : i < (a :: v.reverse).length
          · rw [List.getElem_append_left h]
            have ha : a ≤ m := hb 0 (by simp)
            have hle : ((a :: v.reverse)[i]) ≤ a := by
              rcases List.mem_cons.mp (List.getElem_mem h) with heq | hm
              · exact heq.le
              · exact (hv' _ hm).le
            omega
          · rw [List.getElem_append_right (by omega)]
            have hb' := hbound (i - (a :: v.reverse).length) (by
              simp only [List.length_append] at hi
              omega)
            simp only [List.length_cons, List.length_reverse] at h hb' ⊢
            omega
        · rw [flip_block hv' hwf (by simpa using hne), hinv, List.reverse_reverse, ← he]
      · have hnot : ¬ ∃ y t, x :: r = y :: t ∧ y < a := by simpa using hx
        have ⟨hperm, htrip, hbound, hinv⟩ := flip_spec (m := m + 1) ht' (by
          intro i hi
          have h := hb (i + 1) (by
            simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hi)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
        have hfirst : flip (a :: x :: r) = a :: flip (x :: r) := by rw [flip, ite_eq_right hnot]
        obtain ⟨t, he⟩ := flip_head x r
        have hpa : (flip (x :: r)).Pairwise (Allowed b (!s) a) := by
          by_cases hax : a < x
          · have hall : ∀ y ∈ x :: r, a ≤ y := by
              intro y hy
              rcases List.mem_cons.mp hy with rfl | hy
              · exact hax.le
              · exact ((List.pairwise_cons.mp hp).1 y hy).2.1 hax
            apply List.pairwise_of_forall_mem_list
            intro y hy z hz
            exact allowed_above b (!s) (hall y (hperm.mem_iff.mp hy))
              (hall z (hperm.mem_iff.mp hz))
          · have hxa : x = a := by omega
            subst x
            cases b
            · rw [he] at htrip ⊢
              apply List.pairwise_cons.mpr
              exact ⟨fun y _ => by simp [Allowed], (List.triplewise_cons.mp htrip).1⟩
            · have hall : ∀ y ∈ a :: r, a ≤ y := by
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy
                · exact le_rfl
                · exact ((List.pairwise_cons.mp hp).1 y hy).2.2.2 rfl
              apply List.pairwise_of_forall_mem_list
              intro y hy z hz
              exact allowed_above true (!s) (hall y (hperm.mem_iff.mp hy))
                (hall z (hperm.mem_iff.mp hz))
        rw [hfirst]
        refine ⟨hperm.cons a, List.Triplewise.cons hpa htrip, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => exact hb 0 (by simp)
          | succ i =>
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
              hbound i (by simpa using hi)
        · have hnot' : ¬ ∃ y u, flip (x :: r) = y :: u ∧ y < a := by simpa [he] using hx
          rw [flip, ite_eq_right hnot', hinv]
termination_by l.length
decreasing_by
  · subst_vars
    simp_all only [List.length_cons, List.length_append]
    omega
  · subst_vars
    simp

private def patterns (b s : Bool) : Set (Fin 3 → ℕ) :=
  {![0, 0, 0], ![1, 0, 0], if b then ![1, 1, 0] else ![1, 0, 1], ![1, 2, 0],
    if s then ![2, 1, 0] else ![2, 0, 1]}

private def Relation (b s : Bool) (x y z : ℕ) : Prop :=
  No000 x y z ∧ Allowed b s x y z

private theorem relation_no101_iff (s : Bool) (x y z : ℕ) :
    Relation false s x y z ↔ ∀ p ∈ patterns false s, ¬ InvSeqPatternSameOrder x y z p := by
  simp only [patterns, Set.forall_mem_insert, Set.forall_mem_singleton]
  cases s <;>
    simp [Relation, No000, Allowed, invSeqPatternSameOrder_iff] <;> omega

private theorem relation_no110_descending_iff (x y z : ℕ) :
    Relation true false x y z ↔ ∀ p ∈ patterns true false, ¬ InvSeqPatternSameOrder x y z p := by
  simp only [patterns, Set.forall_mem_insert, Set.forall_mem_singleton]
  simp [Relation, No000, Allowed, invSeqPatternSameOrder_iff]
  omega

private theorem relation_no110_ascending_iff (x y z : ℕ) :
    Relation true true x y z ↔ ∀ p ∈ patterns true true, ¬ InvSeqPatternSameOrder x y z p := by
  simp only [patterns, Set.forall_mem_insert, Set.forall_mem_singleton]
  simp [Relation, No000, Allowed, invSeqPatternSameOrder_iff]
  omega

private theorem relation_iff (b s : Bool) (x y z : ℕ) :
    Relation b s x y z ↔ ∀ p ∈ patterns b s, ¬ InvSeqPatternSameOrder x y z p := by
  cases b
  · exact relation_no101_iff s x y z
  · cases s
    · exact relation_no110_descending_iff x y z
    · exact relation_no110_ascending_iff x y z

private theorem triplewise_relation {b s : Bool} {l : List ℕ} :
    l.Triplewise (Relation b s) ↔ l.Triplewise No000 ∧ l.Triplewise (Allowed b s) := by
  simp only [List.triplewise_iff_getElem, Relation, forall_and]

private theorem avoidance_iff {n : ℕ} (b s : Bool) (e : Fin n → ℕ) :
    (List.ofFn e).Triplewise (Relation b s) ↔
      ∀ p ∈ patterns b s, ¬ InvSeqContainsPattern e p := by
  rw [List.triplewise_iff_getElem]
  constructor
  · intro h p hp hc
    obtain ⟨i, j, k, hij, hjk, horder⟩ :=
      (invSeqContainsPattern_iff_exists_indices e p).mp hc
    have hrel : Relation b s (e i) (e j) (e k) := by
      simpa using h i.val j.val k.val hij hjk (by simp)
    exact (relation_iff b s _ _ _).mp hrel p hp horder
  · intro h i j k hij hjk hk
    have hk' : k < n := by simpa using hk
    let a : Fin n := ⟨i, by omega⟩
    let c : Fin n := ⟨j, by omega⟩
    let d : Fin n := ⟨k, hk'⟩
    have hrel : Relation b s (e a) (e c) (e d) :=
      (relation_iff b s _ _ _).mpr fun p hp horder => h p hp
        ((invSeqContainsPattern_iff_exists_indices e p).mpr ⟨a, c, d, hij, hjk, horder⟩)
    simpa [a, c, d] using hrel

private abbrev Words (b s : Bool) (n : ℕ) :=
  {l : List ℕ // l.Triplewise (Relation b s) ∧
    (∀ i (hi : i < l.length), l[i] ≤ i) ∧ l.length = n}

private noncomputable def listEquiv (b s : Bool) (n : ℕ) :
    {e : Fin n → ℕ // (∀ i, e i ≤ i) ∧ ∀ p ∈ patterns b s, ¬ InvSeqContainsPattern e p} ≃
      Words b s n := by
  have bound (e : Fin n → ℕ) :
      (∀ i (hi : i < (List.ofFn e).length), (List.ofFn e)[i] ≤ i) ↔ ∀ i, e i ≤ i := by
    simp [Fin.forall_iff]
  refine Equiv.ofBijective (fun e => ⟨List.ofFn e.1, (avoidance_iff b s e.1).mpr e.2.2,
    (bound e.1).mpr e.2.1, List.length_ofFn⟩) ⟨?_, ?_⟩
  · exact fun _ _ h => Subtype.ext (List.ofFn_injective (congrArg Subtype.val h))
  · rintro ⟨l, ht, hb, rfl⟩
    refine ⟨⟨l.get, (bound l.get).mp ?_, (avoidance_iff b s l.get).mp ?_⟩,
      Subtype.ext (List.ofFn_get l)⟩
    · simpa using hb
    · simpa using ht

private noncomputable def flipWord {b s : Bool} {n : ℕ} (w : Words b s n) : Words b (!s) n :=
  let ht := triplewise_relation.mp w.2.1
  let h := flip_spec (m := 0) ht.2 (by simpa using w.2.2.1)
  ⟨flip w.1, triplewise_relation.mpr ⟨no000_perm h.1.symm ht.1, h.2.1⟩,
    by simpa using h.2.2.1, h.1.length_eq.trans w.2.2.2⟩

private noncomputable def flipEquiv (b : Bool) (n : ℕ) : Words b false n ≃ Words b true n where
  toFun := flipWord
  invFun := flipWord
  left_inv w := Subtype.ext
    (flip_spec (m := 0) (triplewise_relation.mp w.2.1).2 (by simpa using w.2.2.1)).2.2.2
  right_inv w := Subtype.ext
    (flip_spec (m := 0) (triplewise_relation.mp w.2.1).2 (by simpa using w.2.2.1)).2.2.2

private theorem count_eq (b : Bool) (n : ℕ) :
    invSeqAvoidCount ({![0, 0, 0], ![1, 0, 0], if b then ![1, 1, 0] else ![1, 0, 1],
      ![1, 2, 0], ![2, 0, 1]} : Set (Fin 3 → ℕ)) n =
    invSeqAvoidCount ({![0, 0, 0], ![1, 0, 0], if b then ![1, 1, 0] else ![1, 0, 1],
      ![1, 2, 0], ![2, 1, 0]} : Set (Fin 3 → ℕ)) n := by
  exact Nat.card_congr ((listEquiv b false n).trans
    ((flipEquiv b n).trans (listEquiv b true n).symm))

@[expose] public section

/-- **Two I-Wilf equivalences exchanging $201$ and $210$ in five-pattern sets.** Write
length-3 patterns as digit strings ($101$ is the pattern $(1, 0, 1)$) and let $|I_n(B)|$ be the
number of inversion sequences of length $n$ that avoid every pattern in the set $B$. For a pattern
$\tau$ let $A_\tau = \{000, 100, 101, 120, \tau\}$ and $B_\tau = \{000, 100, 110, 120, \tau\}$.
Then for every $n \ge 0$, $|I_n(A_{201})| = |I_n(A_{210})|$ and $|I_n(B_{201})| = |I_n(B_{210})|$.

Source: Toufik Mansour, *Inversion Sequences Avoiding a Set of Length-3 Patterns*, INTEGERS 24
(2024), Article A76, Theorem 8 (`integers-2024-A76-thm-8`). -/
public theorem invSeq_wilf_000_100_120_201_210 :
    invSeqAvoidCount ({![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![1, 0, 0], ![1, 0, 1], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ)) ∧
    invSeqAvoidCount ({![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 0, 1]}
        : Set (Fin 3 → ℕ)) =
      invSeqAvoidCount ({![0, 0, 0], ![1, 0, 0], ![1, 1, 0], ![1, 2, 0], ![2, 1, 0]}
          : Set (Fin 3 → ℕ))
    := by
  constructor <;> funext n
  · exact count_eq false n
  · exact count_eq true n

end

end MetaMathlibExt
