/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacement
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.GetD

/-!
# Unlucky cars of an extremely lucky Stirling permutation

For a Stirling permutation of order `n` with exactly `n` lucky cars, the `i`th
unlucky car, where `1 ≤ i ≤ n`, prefers spot `n - i + 1` and has displacement
`2 * i - 1`. The proof verifies the greedy parking outcome from the decreasing
order of second occurrences, then counts the larger letters before the given
unlucky car.

## References

L. Colmenarejo, A. Dawkins, J. Elder, P. E. Harris, K. J. Harry,
S. Kara, D. Smith, and B. E. Tenner, *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7
(arXiv:2403.03280).
-/

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

private theorem park_from_spec {m : ℕ} (l s : List (Fin m)) (occ : Finset (Fin m))
    (hlen : s.length = l.length)
    (hspec : ∀ (i : ℕ) (hi : i < l.length),
      l[i] ≤ s[i] ∧ s[i] ∉ occ ∧ s[i] ∉ (s.take i).toFinset ∧
      ∀ q, l[i] ≤ q → q < s[i] → q ∈ occ ∨ q ∈ (s.take i).toFinset) :
    parkSpotsFrom l occ = s := by
  induction l generalizing s occ with
  | nil =>
    have : s = [] := List.length_eq_zero_iff.mp hlen
    simp [this, parkSpotsFrom]
  | cons a l ih =>
    cases s with
    | nil => simp at hlen
    | cons b s =>
      have hb := hspec 0 (by simp)
      simp only [List.getElem_cons_zero, List.take_zero, List.toFinset_nil,
        Finset.notMem_empty, or_false, not_false_eq_true, true_and] at hb
      have hnext : nextFreeSpot occ a = b := by
        let free := Finset.univ.filter fun q : Fin m => a ≤ q ∧ q ∉ occ
        have hbf : b ∈ free := by simp [free, hb.1, hb.2.1]
        have hfree : free.Nonempty := ⟨b, hbf⟩
        rw [nextFreeSpot, dite_eq_left hfree]
        apply le_antisymm (Finset.min'_le _ _ hbf)
        apply le_of_not_gt
        intro hlt
        have hmin := (Finset.mem_filter.mp (Finset.min'_mem free hfree)).2
        exact hmin.2 (hb.2.2 _ hmin.1 hlt)
      rw [parkSpotsFrom, hnext]
      congr 1
      apply ih s (insert b occ) (by simpa using hlen)
      intro i hi
      have h := hspec (i + 1) (by simpa using Nat.succ_lt_succ hi)
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.toFinset_cons,
        Finset.mem_insert, not_or, and_left_comm, and_assoc, or_left_comm, or_assoc] using h

private theorem park_spec {m : ℕ} (f p : Fin m → Fin m)
    (hspec : ∀ i, f i ≤ p i ∧
      (∀ k < i, p k ≠ p i) ∧
      ∀ q, f i ≤ q → q < p i → ∃ k < i, p k = q) :
    parkSpots f = p := by
  have hlist : parkSpotsFrom (List.ofFn f) ∅ = List.ofFn p := by
    apply park_from_spec _ _ _ (by simp)
    intro i hi
    have him : i < m := by simpa using hi
    let j : Fin m := ⟨i, him⟩
    have h := hspec j
    simp only [List.getElem_ofFn, Finset.notMem_empty, not_false_eq_true, true_and, false_or]
    refine ⟨h.1, ?_, ?_⟩
    · intro hp
      obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
      have hki : k < i := (by simpa using hk : k < min i m).trans_le (min_le_left ..)
      have hkm : k < m := hki.trans him
      rw [List.getElem_take, List.getElem_ofFn] at heq
      exact h.2.1 ⟨k, hkm⟩ hki heq
    · intro q hq hqp
      obtain ⟨k, hk, heq⟩ := h.2.2 q hq hqp
      apply List.mem_toFinset.mpr
      apply List.mem_iff_getElem.mpr
      refine ⟨k.val, ?_, ?_⟩
      · simpa only [List.length_take, List.length_ofFn, lt_min_iff] using
          And.intro (show k.val < i from hk) k.isLt
      · simpa only [List.getElem_take, List.getElem_ofFn, Fin.eta] using heq
  funext i
  rw [parkSpots, hlist, List.getD_eq_getElem _ _ (by simp),
    List.getElem_ofFn, Fin.eta]

private theorem occurrence_pair {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (v : ℕ) (hv : v ∈ Finset.Icc 1 n) :
    ∃ a b : Fin (2 * n), a < b ∧ ∀ k, w k = v ↔ k = a ∨ k = b := by
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp (hw.2.1 v hv)
  have hf (k : Fin (2 * n)) : w k = v ↔ k = a ∨ k = b := by
    have := congrArg (fun t : Finset (Fin (2 * n)) => k ∈ t) hset
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] using Iff.of_eq this
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact ⟨a, b, hlt, hf⟩
  · exact ⟨b, a, hlt, fun k => (hf k).trans or_comm⟩

private theorem parking_formula {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hl : (stirlingLuckySet w).card = n)
    (j : Fin (2 * n)) :
    stirlingParkSpot w j =
      if ∃ c < j, w c = w j then 2 * n - w j + 1 else w j := by
  classical
  let second (k : Fin (2 * n)) : Prop := ∃ c < k, w c = w k
  have bounds (k : Fin (2 * n)) := Finset.mem_Icc.mp (hw.1 k)
  have dec := (stirlingLuckySet_card_eq_iff n w hw).mp hl
  have pair (v : ℕ) (hv : v ∈ Finset.Icc 1 n) :
      ∃ a b : Fin (2 * n), a < b ∧ w a = v ∧ w b = v ∧ ¬ second a ∧ second b := by
    obtain ⟨a, b, hab, hf⟩ := occurrence_pair hw v hv
    have ha : w a = v := (hf a).mpr (Or.inl rfl)
    have hb : w b = v := (hf b).mpr (Or.inr rfl)
    refine ⟨a, b, hab, ha, hb, ?_, ⟨a, hab, ha.trans hb.symm⟩⟩
    rintro ⟨c, hca, heq⟩
    rcases (hf c).mp (heq.trans ha) with rfl | rfl
    · exact hca.false
    · exact (hca.trans hab).false
  have second_inj (a b : Fin (2 * n)) (ha : second a) (hb : second b)
      (heq : w a = w b) : a = b := by
    rcases lt_trichotomy a b with hab | hab | hab
    · exact ((dec a b ha hb hab).ne heq.symm).elim
    · exact hab
    · exact ((dec b a hb ha hab).ne heq).elim
  let p : Fin (2 * n) → Fin (2 * n) := fun k =>
    ⟨if second k then 2 * n - w k else w k - 1, by
      have := bounds k
      have := k.isLt
      split_ifs <;> omega⟩
  have pinj : Function.Injective p := by
    intro a b heq
    have he := congrArg Fin.val heq
    change (if second a then 2 * n - w a else w a - 1) =
      (if second b then 2 * n - w b else w b - 1) at he
    have ba := bounds a
    have bb := bounds b
    by_cases ha : second a <;> by_cases hb : second b
    · simp only [ha, hb, ite_true] at he
      exact second_inj a b ha hb (by omega)
    · simp only [ha, hb, ite_true, ite_false] at he
      omega
    · simp only [ha, hb, ite_true, ite_false] at he
      omega
    · simp only [ha, hb, ite_false] at he
      have hwab : w a = w b := by omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hab | hab
      · exact hb ⟨a, hab, hwab⟩
      · exact ha ⟨b, hab, hwab.symm⟩
  have hp : parkSpots (stirlingPref w) = p := by
    apply park_spec
    intro k
    have bk := bounds k
    have hmod : w k - 1 < 2 * n := by have := k.isLt; omega
    have hpref : (stirlingPref w k).val = w k - 1 := Nat.mod_eq_of_lt hmod
    have hpval : (p k).val = if second k then 2 * n - w k else w k - 1 := rfl
    refine ⟨?_, fun a hak he => hak.ne (pinj he), ?_⟩
    · change (stirlingPref w k).val ≤ (p k).val
      rw [hpref, hpval]
      split_ifs <;> omega
    · intro q hq hqk
      have hqv := q.isLt
      change (stirlingPref w k).val ≤ q.val at hq
      change q.val < (p k).val at hqk
      rw [hpref] at hq
      rw [hpval] at hqk
      by_cases hk : second k
      · rw [ite_eq_left hk] at hqk
        by_cases hlow : q.val < n
        · obtain ⟨a, b, hab, ha, hb, hfirst, hsecond⟩ :=
            pair (q.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hbk : b ≤ k := by
            by_contra! hkb
            have hlt := dec k b hk hsecond hkb
            omega
          refine ⟨a, hab.trans_le hbk, ?_⟩
          apply Fin.ext
          change (if second a then 2 * n - w a else w a - 1) = q.val
          rw [ite_eq_right hfirst, ha]
          omega
        · obtain ⟨a, b, hab, ha, hb, hfirst, hsecond⟩ :=
            pair (2 * n - q.val) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          have hbk : b < k := by
            rcases lt_trichotomy b k with hbk | hbk | hkb
            · exact hbk
            · subst b
              omega
            · have hlt := dec k b hk hsecond hkb
              omega
          refine ⟨b, hbk, ?_⟩
          apply Fin.ext
          change (if second b then 2 * n - w b else w b - 1) = q.val
          rw [ite_eq_left hsecond, hb]
          omega
      · rw [ite_eq_right hk] at hqk
        omega
  rw [stirlingParkSpot, hp]
  change (if second j then 2 * n - w j else w j - 1) + 1 =
    if second j then 2 * n - w j + 1 else w j
  split_ifs
  · rfl
  · have := bounds j
    omega

/-- **Unlucky cars of an extremely lucky Stirling permutation.** Let $w = w_1 \cdots w_{2n}$ be a
Stirling permutation of order $n$ that is extremely lucky, that is, its set $\mathrm{Lucky}(w)$
of lucky cars has exactly $n$ elements, and let $1 \le i \le n$. If car $j$ is unlucky and
exactly $i - 1$ of the cars $1, \dots, j - 1$ are unlucky, then car $j$ prefers spot
$w_j = n - i + 1$ and has displacement $d(j) = 2i - 1$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Lemma 5.7 (`jis-2024-24.6.7-lem-42`). -/
public theorem extremely_lucky_unlucky_car (n : ℕ) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) (hl : (stirlingLuckySet w).card = n) (i : ℕ)
    (hi : i ∈ Finset.Icc 1 n) (j : Fin (2 * n)) (hj : j.val + 1 ∉ stirlingLuckySet w)
    (hcount : (Finset.univ.filter fun k : Fin (2 * n) =>
      k < j ∧ k.val + 1 ∉ stirlingLuckySet w).card = i - 1) :
    w j = n - i + 1 ∧ stirlingDisplacement w j = 2 * i - 1 := by
  classical
  let second (k : Fin (2 * n)) : Prop := ∃ c < k, w c = w k
  have unlucky (k : Fin (2 * n)) : k.val + 1 ∉ stirlingLuckySet w ↔ second k := by
    rw [mem_stirlingLuckySet_iff, parking_formula hw hl]
    change (¬(if second k then 2 * n - w k + 1 else w k) = w k) ↔ second k
    by_cases hk : second k
    · simp only [hk, ite_true, iff_true]
      have := Finset.mem_Icc.mp (hw.1 k)
      omega
    · simp [hk]
  have hjsecond : second j := (unlucky j).mp hj
  have dec := (stirlingLuckySet_card_eq_iff n w hw).mp hl
  let s := Finset.univ.filter fun k : Fin (2 * n) => k < j ∧ second k
  have hs : s.card = i - 1 := by
    simpa only [s, ← unlucky] using hcount
  have hinj : Set.InjOn w (↑s) := by
    intro a ha b hb heq
    have has := (Finset.mem_filter.mp ha).2.2
    have hbs := (Finset.mem_filter.mp hb).2.2
    rcases lt_trichotomy a b with hab | hab | hab
    · exact ((dec a b has hbs hab).ne heq.symm).elim
    · exact hab
    · exact ((dec b a hbs has hab).ne heq).elim
  have himage : s.image w = Finset.Icc (w j + 1) n := by
    ext v
    constructor
    · intro hv
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
      have hks := (Finset.mem_filter.mp hk).2
      have hlt := dec k j hks.2 hjsecond hks.1
      exact Finset.mem_Icc.mpr ⟨hlt, (Finset.mem_Icc.mp (hw.1 k)).2⟩
    · intro hv
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hv
      obtain ⟨a, b, hab, hf⟩ := occurrence_pair hw v
        (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)
      have ha : w a = v := (hf a).mpr (Or.inl rfl)
      have hb : w b = v := (hf b).mpr (Or.inr rfl)
      have hbs : second b := ⟨a, hab, ha.trans hb.symm⟩
      have hbj : b < j := by
        rcases lt_trichotomy b j with hbj | hbj | hjb
        · exact hbj
        · subst b
          omega
        · have hlt := dec j b hjsecond hbs hjb
          omega
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj, hbs⟩, hb⟩
  have hrank : n - w j = i - 1 := by
    have hc := Finset.card_image_of_injOn hinj
    rw [himage, Nat.card_Icc, hs] at hc
    omega
  have hpos := (Finset.mem_Icc.mp hi).1
  have hbound := Finset.mem_Icc.mp (hw.1 j)
  refine ⟨by omega, ?_⟩
  rw [stirlingDisplacement, parking_formula hw hl, ite_eq_left hjsecond]
  omega

end

end MetaMathlibExt
