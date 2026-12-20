/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Find

/-!
# A median preserving a common adjacency

For block interchanges and transpositions, replacing each letter by a fixed list
and adding fixed endpoints does not increase the number of moves needed.
Contract a common ordered pair to one letter and expand it at that letter's
position. All input rows stay unchanged, while the resulting optimum has the pair.
At either sentinel, move the incident interior letter to the corresponding end.
The decision model follows Cunha, Sau and Souza, arXiv:2311.17224 v1.
-/

namespace Cslib.Complexity.PermutationConsensus

private def Exchange (m : Move) (x y : List ℕ) : Prop :=
  ∃ p u g v q : List ℕ, u ≠ [] ∧ v ≠ [] ∧ (m = .transposition → g = []) ∧
    x = p ++ u ++ g ++ v ++ q ∧ y = p ++ v ++ g ++ u ++ q

private def cutMove (xs : List ℕ) (i j k l : ℕ) : List ℕ :=
  xs.take i ++ (xs.drop k).take (l - k) ++ (xs.drop j).take (k - j) ++
    (xs.drop i).take (j - i) ++ xs.drop l

private def HasCuts (m : Move) (x y : List ℕ) : Prop :=
  ∃ i j k l : ℕ, i < j ∧ j ≤ k ∧ k < l ∧ l ≤ x.length ∧
    (m = .transposition → j = k) ∧ y = cutMove x i j k l

private lemma mem_guarded_singleton {x y : List ℕ} {b : Prop} [Decidable b] :
    x ∈ (if b then [y] else []) ↔ b ∧ x = y := by
  by_cases h : b <;> simp [h]

private lemma neighbor_cuts {m : Move} (hm : m = .blockInterchange ∨ m = .transposition)
    {x y : List ℕ} : y ∈ neighbors m x ↔ HasCuts m x y := by
  rcases hm with rfl | rfl
  · simp only [neighbors, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range,
      List.mem_range'_1, List.pure_def, ite_true, List.mem_singleton]
    constructor
    · rintro ⟨i, hi, j, hj, k, hk, l, hl, hy⟩
      exact ⟨i, j, k, l, by omega, by omega, by omega, by omega,
        (fun hn => by cases hn), hy⟩
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hn, _, he⟩
      exact ⟨i, by omega, j, by omega, k, by omega, l, by omega, he⟩
  · simp only [neighbors, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range,
      List.mem_range'_1, List.pure_def, mem_guarded_singleton, beq_iff_eq]
    constructor
    · rintro ⟨i, hi, j, hj, k, hk, l, hl, hjk, hy⟩
      exact ⟨i, j, k, l, by omega, by omega, by omega, by omega, fun _ => hjk, hy⟩
    · rintro ⟨i, j, k, l, hij, hjk, hkl, hn, hgap, he⟩
      exact ⟨i, by omega, j, by omega, k, by omega, l, by omega, hgap rfl, he⟩

private lemma extract_append_drop (x : List ℕ) {i j : ℕ} (h : i ≤ j) :
    x.extract i j ++ x.drop j = x.drop i := by
  have he : i + (j - i) = j := by omega
  rw [List.extract_eq_take_drop]
  simpa only [he] using List.drop_take_append_drop x i (j - i)

private lemma cuts_exchange {m : Move} {x y : List ℕ} (h : HasCuts m x y) : Exchange m x y := by
  obtain ⟨i, j, k, l, hij, hjk, hkl, hl, hgap, rfl⟩ := h
  refine ⟨x.take i, x.extract i j, x.extract j k, x.extract k l, x.drop l, ?_, ?_, ?_, ?_, ?_⟩
  · intro e
    have he := congrArg List.length e
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_nil] at he
    omega
  · intro e
    have he := congrArg List.length e
    simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_nil] at he
    omega
  · intro hs
    rw [← hgap hs, List.extract_eq_take_drop, Nat.sub_self, List.take_zero]
  · simp only [List.append_assoc, extract_append_drop x hkl.le, extract_append_drop x hjk,
      extract_append_drop x hij.le, List.take_append_drop]
  · rfl

private lemma exchange_cuts {m : Move} {x y : List ℕ} (h : Exchange m x y) : HasCuts m x y := by
  obtain ⟨p, u, g, v, q, hu, hv, hg, rfl, rfl⟩ := h
  let i := p.length
  let j := i + u.length
  let k := j + g.length
  let l := k + v.length
  have hun := List.length_pos_iff_ne_nil.mpr hu
  have hvn := List.length_pos_iff_ne_nil.mpr hv
  refine ⟨i, j, k, l, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · simp only [i, j, k, l, List.length_append]
    omega
  · intro hm
    simp only [k, hg hm, List.length_nil, Nat.add_zero]
  · let w := p ++ u ++ g ++ v ++ q
    have hp : w.take i = p := by
      simpa only [w, i, List.append_assoc] using
        (List.take_append_length (l₁ := p) (l₂ := u ++ g ++ v ++ q))
    have hi : w.drop i = u ++ g ++ v ++ q := by
      simpa only [w, i, List.append_assoc] using
        (List.drop_append_length (l₁ := p) (l₂ := u ++ g ++ v ++ q))
    have hj : w.drop j = g ++ v ++ q := by
      simpa only [w, i, j, List.length_append, List.append_assoc] using
        (List.drop_append_length (l₁ := p ++ u) (l₂ := g ++ v ++ q))
    have hk : w.drop k = v ++ q := by
      simpa only [w, i, j, k, List.length_append, List.append_assoc, Nat.add_assoc] using
        (List.drop_append_length (l₁ := p ++ u ++ g) (l₂ := v ++ q))
    have hl' : w.drop l = q := by
      simpa only [w, i, j, k, l, List.length_append] using
        (List.drop_append_length (l₁ := p ++ u ++ g ++ v) (l₂ := q))
    change _ = cutMove w i j k l
    simp only [cutMove, hp, hk, hj, hi, hl', j, k, l, Nat.add_sub_cancel_left,
      List.append_assoc, List.take_append_length]

private lemma exchange_neighbor {m : Move} (hm : m = .blockInterchange ∨ m = .transposition)
    {x y : List ℕ} : y ∈ neighbors m x ↔ Exchange m x y :=
  (neighbor_cuts hm).trans ⟨cuts_exchange, exchange_cuts⟩

private def replaceLetters (f : ℕ → List ℕ) (pre post : List ℕ) (x : List ℕ) : List ℕ :=
  pre ++ x.flatMap f ++ post

private lemma replace_letters_neighbor {m : Move} (hm : m = .blockInterchange ∨ m = .transposition)
    {x y : List ℕ} (h : y ∈ neighbors m x) (f : ℕ → List ℕ) (p q : List ℕ) :
    replaceLetters f p q x = replaceLetters f p q y ∨
      replaceLetters f p q y ∈ neighbors m (replaceLetters f p q x) := by
  obtain ⟨a, b, c, d, e, _, _, hg, rfl, rfl⟩ := (exchange_neighbor hm).mp h
  let P := p ++ a.flatMap f
  let U := b.flatMap f
  let G := c.flatMap f
  let V := d.flatMap f
  let Q := e.flatMap f ++ q
  have hp : replaceLetters f p q (a ++ b ++ c ++ d ++ e) = P ++ U ++ G ++ V ++ Q := by
    simp only [replaceLetters, P, U, G, V, Q, List.flatMap_append, List.append_assoc]
  have hq : replaceLetters f p q (a ++ d ++ c ++ b ++ e) = P ++ V ++ G ++ U ++ Q := by
    simp only [replaceLetters, P, U, G, V, Q, List.flatMap_append, List.append_assoc]
  rw [hp, hq, exchange_neighbor hm]
  have hG : m = .transposition → G = [] := fun h => by simp only [G, hg h, List.flatMap_nil]
  by_cases hU : U = []
  · rw [hU]
    simp only [List.append_nil]
    by_cases hV : V = []
    · exact Or.inl (by simp only [hV, List.append_nil])
    by_cases he : G = []
    · exact Or.inl (by simp only [he, List.append_nil])
    right
    exact ⟨P, G, [], V, Q, he, hV, fun _ => rfl, by simp only [List.append_nil],
      by simp only [List.append_nil]⟩
  by_cases hV : V = []
  · rw [hV]
    simp only [List.append_nil]
    by_cases he : G = []
    · exact Or.inl (by simp only [he, List.append_nil])
    right
    exact ⟨P, U, [], G, Q, hU, he, fun _ => rfl, by simp only [List.append_nil],
      by simp only [List.append_nil]⟩
  exact Or.inr ⟨P, U, G, V, Q, hU, hV, hG, rfl, rfl⟩

private lemma within_succ_iff (m : Move) (x y : List ℕ) (n : ℕ) :
    within (.moves m) x y (n + 1) = true ↔
      x = y ∨ ∃ z ∈ neighbors m x, within (.moves m) z y n = true := by
  rw [within]
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true]

private lemma within_mono_succ (m : Move) (x y : List ℕ) (n : ℕ)
    (h : within (.moves m) x y n = true) : within (.moves m) x y (n + 1) = true := by
  induction n generalizing x with
  | zero =>
    have he : x = y := by simpa only [within, beq_iff_eq] using h
    exact (within_succ_iff m x y 0).mpr (Or.inl he)
  | succ n ih =>
    obtain he | ⟨z, hz, ht⟩ := (within_succ_iff m x y n).mp h
    · exact (within_succ_iff m x y (n + 1)).mpr (Or.inl he)
    · exact (within_succ_iff m x y (n + 1)).mpr (Or.inr ⟨z, hz, ih z ht⟩)

private lemma within_replace_letters {m : Move} (hm : m = .blockInterchange ∨ m = .transposition)
    {x y : List ℕ} {n : ℕ} (h : within (.moves m) x y n = true)
    (f : ℕ → List ℕ) (p q : List ℕ) :
    within (.moves m) (replaceLetters f p q x) (replaceLetters f p q y) n = true := by
  induction n generalizing x with
  | zero =>
    have he : x = y := by simpa only [within, beq_iff_eq] using h
    simp only [he, within, beq_self_eq_true]
  | succ n ih =>
    obtain he | ⟨z, hz, hz'⟩ := (within_succ_iff m x y n).mp h
    · exact (within_succ_iff m _ _ n).mpr (Or.inl (congrArg (replaceLetters f p q) he))
    · obtain he | hm' := replace_letters_neighbor hm hz f p q
      · rw [he]
        exact within_mono_succ m _ _ n (ih hz')
      · exact (within_succ_iff m _ _ n).mpr (Or.inr ⟨replaceLetters f p q z, hm', ih hz'⟩)

private lemma mem_zip_tail_iff_infix {a b : ℕ} {l : List ℕ} :
    (a, b) ∈ l.zip l.tail ↔ [a, b] <:+: l := by
  induction l with
  | nil => simp
  | cons c l ih =>
    cases l with
    | nil => simp [List.infix_cons_iff]
    | cons d l =>
      simp [List.infix_cons_iff (a := c), ← ih]

private lemma frame_pair_cases {x : List ℕ} {n a b : ℕ}
    (hlen : x.length = n) (hne : x ≠ []) (h : [a, b] <:+: frame x) :
    (a = 0 ∧ ∃ t, x = b :: t) ∨ (b = n + 1 ∧ ∃ t, x = t ++ [a]) ∨ [a, b] <:+: x := by
  rw [frame, hlen, List.infix_cons_iff, List.infix_concat_iff] at h
  rcases h with hp | hs | hi
  · obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil hne
    simp only [List.cons_append, List.cons_prefix_cons, List.nil_prefix, and_true] at hp
    exact Or.inl ⟨hp.1, t, by rw [hp.2]⟩
  · have hb : b = n + 1 := List.singleton_suffix_append_singleton_iff.mp
      ((List.suffix_append [a] [b]).trans hs)
    obtain ⟨t, ht⟩ := hs
    refine Or.inr (Or.inl ⟨hb, t, (List.append_left_inj [n + 1]).mp ?_⟩)
    simpa only [hb, List.append_assoc, List.singleton_append] using ht.symm
  · exact Or.inr (Or.inr hi)

private lemma flatMap_eq_self_of_singletons {f : ℕ → List ℕ} {l : List ℕ}
    (hf : ∀ c ∈ l, f c = [c]) : l.flatMap f = l := by
  rw [List.flatMap_congr hf, List.flatMap_singleton']

private def omitLetter (a c : ℕ) : List ℕ := if c = a then [] else [c]

private lemma flatMap_omitLetter {a : ℕ} {l : List ℕ} (ha : a ∉ l) :
    l.flatMap (omitLetter a) = l := by
  apply flatMap_eq_self_of_singletons
  intro c hc
  have hca : c ≠ a := fun h => ha (h ▸ hc)
  simp [omitLetter, hca]

private def joinPair (a b c : ℕ) : List ℕ :=
  if c = a then [a, b] else if c = b then [] else [c]

private lemma flatMap_joinPair {a b : ℕ} {x : List ℕ}
    (hnd : x.Nodup) (h : [a, b] <:+: x) : x.flatMap (joinPair a b) = x := by
  obtain ⟨p, q, rfl⟩ := h
  have hnd' := List.nodup_append.mp (List.nodup_append.mp hnd).1
  have hab : a ≠ b := (List.nodup_cons.mp hnd'.2.1).1 ∘ List.mem_singleton.mpr
  have hp : p.flatMap (joinPair a b) = p := by
    apply flatMap_eq_self_of_singletons
    intro c hc
    have hca := hnd'.2.2 c hc a (by simp)
    have hcb := hnd'.2.2 c hc b (by simp)
    simp [joinPair, hca, hcb]
  have hq : q.flatMap (joinPair a b) = q := by
    apply flatMap_eq_self_of_singletons
    intro c hc
    have hsep := (List.nodup_append.mp hnd).2.2
    have hca := (hsep a (by simp) c hc).symm
    have hcb := (hsep b (by simp) c hc).symm
    simp [joinPair, hca, hcb]
  simp [List.flatMap_append, hp, hq, joinPair, hab.symm]

private lemma exists_normalizer (rows : List (List ℕ)) (hrows : wellFormed rows = true)
    (e : ℕ × ℕ) (he : ∀ x ∈ rows, e ∈ (frame x).zip (frame x).tail) :
    ∃ (f : ℕ → List ℕ) (pre post : List ℕ),
      (∀ x ∈ rows, pre ++ x.flatMap f ++ post = x) ∧
      ∀ (s : List ℕ), s.Perm (List.range' 1 (rows.headD []).length) →
        let u := pre ++ s.flatMap f ++ post
        e ∈ (frame u).zip (frame u).tail := by
  cases rows with
  | nil => simp [wellFormed] at hrows
  | cons r rs =>
    have hperm (x) (hx : x ∈ r :: rs) : x.Perm (List.range' 1 r.length) := by
      exact of_decide_eq_true (List.all_eq_true.mp hrows x hx)
    by_cases hr : r = []
    · subst r
      refine ⟨fun c => [c], [], [], by simp, ?_⟩
      intro s hs
      have hs' : s = [] := hs.eq_nil
      subst s
      exact he [] (by simp)
    have hlen (x) (hx : x ∈ r :: rs) : x.length = r.length := by
      simpa using (hperm x hx).length_eq
    have hbound (x) (hx : x ∈ r :: rs) (c) (hc : c ∈ x) : 0 < c ∧ c ≤ r.length := by
      obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp ((hperm x hx).mem_iff.mp hc)
      omega
    obtain ⟨a, b⟩ := e
    have hc (x) (hx : x ∈ r :: rs) :=
      frame_pair_cases (hlen x hx) (fun h => hr (List.eq_nil_of_length_eq_zero (by
        simpa [h] using (hlen x hx).symm))) (mem_zip_tail_iff_infix.mp (he x hx))
    by_cases ha : a = 0
    · refine ⟨omitLetter b, [b], [], ?_, ?_⟩
      · intro x hx
        have ⟨t, ht⟩ : ∃ t, x = b :: t := by
          rcases hc x hx with hl | ⟨_, t, ht⟩ | hi
          · exact hl.2
          · have ham : a ∈ x := by simp [ht]
            exact (Nat.ne_of_gt (hbound x hx a ham).1 ha).elim
          · exact (Nat.ne_of_gt (hbound x hx a (hi.subset (by simp))).1 ha).elim
        have hnd := (hperm x hx).symm.nodup List.nodup_range'
        rw [ht] at hnd ⊢
        simp [omitLetter, flatMap_omitLetter (List.nodup_cons.mp hnd).1]
      · intro s _
        apply mem_zip_tail_iff_infix.mpr
        rw [ha]
        exact (List.prefix_append [0, b] _).isInfix
    · by_cases hb : b = r.length + 1
      · have hfix : ∀ x ∈ r :: rs, x.flatMap (omitLetter a) ++ [a] = x := by
          intro x hx
          have ⟨t, ht⟩ : ∃ t, x = t ++ [a] := by
            rcases hc x hx with hl | hs | hi
            · exact (ha hl.1).elim
            · exact hs.2
            · have hle := (hbound x hx b (hi.subset (by simp))).2
              omega
          have hnd := (hperm x hx).symm.nodup List.nodup_range'
          rw [ht] at hnd ⊢
          have hna : a ∉ t := fun hat => ((List.nodup_append.mp hnd).2.2 a hat a (by simp)) rfl
          simp [List.flatMap_append, flatMap_omitLetter hna, omitLetter]
        refine ⟨omitLetter a, [], [a], ?_, ?_⟩
        · simpa using hfix
        · intro s hs
          have hsr := hs.trans (hperm r (by simp)).symm
          have hp := ((hsr.flatMap_right (omitLetter a)).append_right [a]).length_eq
          rw [hfix r (by simp)] at hp
          apply mem_zip_tail_iff_infix.mpr
          simp only [List.nil_append, frame, hp, hb, List.append_assoc]
          exact (List.suffix_append (0 :: s.flatMap (omitLetter a)) [a, r.length + 1]).isInfix
      · have hinfix (x) (hx : x ∈ r :: rs) : [a, b] <:+: x := by
          rcases hc x hx with hl | hs | hi
          · exact (ha hl.1).elim
          · exact (hb hs.1).elim
          · exact hi
        refine ⟨joinPair a b, [], [], ?_, ?_⟩
        · intro x hx
          simpa only [List.nil_append, List.append_nil] using
            flatMap_joinPair ((hperm x hx).symm.nodup List.nodup_range') (hinfix x hx)
        · intro s hs
          have hsr := hs.trans (hperm r (by simp)).symm
          have ham : a ∈ s := hsr.mem_iff.mpr ((hinfix r (by simp)).subset (by simp))
          have hi : [a, b] <:+: s.flatMap (joinPair a b) := by
            simpa [joinPair] using List.infix_flatMap_of_mem ham (joinPair a b)
          apply mem_zip_tail_iff_infix.mpr
          simp only [List.nil_append, List.append_nil, frame]
          exact List.infix_cons (List.infix_append_of_infix_left hi)

private lemma fits_budget_mono (m : Metric) (s : List ℕ) (rows : List (List ℕ))
    {t u : ℕ} (h : t ≤ u) (ht : fits m .median s rows t = true) :
    fits m .median s rows u = true := by
  induction rows generalizing t u with
  | nil => rfl
  | cons a rows ih =>
    simp only [fits, List.any_eq_true, List.mem_range, Bool.and_eq_true] at ht ⊢
    obtain ⟨b, hb, hx, hr⟩ := ht
    exact ⟨b, by omega, hx, ih (by omega) hr⟩

private lemma fits_replace_letters {m : Move} (hm : m = .blockInterchange ∨ m = .transposition)
    {s : List ℕ} {rows : List (List ℕ)} {t : ℕ}
    {f : ℕ → List ℕ} {p q : List ℕ}
    (fixed : ∀ x ∈ rows, replaceLetters f p q x = x)
    (h : fits (.moves m) .median s rows t = true) :
    fits (.moves m) .median (replaceLetters f p q s) rows t = true := by
  induction rows generalizing t with
  | nil => rfl
  | cons a rows ih =>
    simp only [fits, List.any_eq_true, Bool.and_eq_true] at h ⊢
    obtain ⟨b, hb, hrow, htail⟩ := h
    have hdist := within_replace_letters hm hrow f p q
    rw [fixed a (List.mem_cons_self)] at hdist
    exact ⟨b, hb, hdist, ih (fun x hx => fixed x (List.mem_cons_of_mem _ hx)) htail⟩

private lemma exists_optimum (m : Metric) (rows : List (List ℕ)) (hrows : wellFormed rows = true) :
    ∃ s, IsOptimal m .median s rows := by
  classical
  let alphabet := List.range' 1 (rows.headD []).length
  by_cases h : ∃ d : ℕ, accepts m .median none (rows, d) = true
  · have hmin := Nat.find_spec h
    change (wellFormed rows && true && alphabet.permutations.any
      (fun s => fits m .median s rows (Nat.find h))) = true at hmin
    simp only [Bool.and_eq_true] at hmin
    obtain ⟨s, hs, hsfit⟩ := List.any_eq_true.mp hmin.2
    refine ⟨s, hrows, List.mem_permutations.mp hs, ?_⟩
    intro t ht
    exact fits_budget_mono m s rows (Nat.find_min' h ht) hsfit
  · refine ⟨alphabet, hrows, List.Perm.refl _, ?_⟩
    exact fun t ht => (h ⟨t, ht⟩).elim

private lemma perm_replace_letters {x y : List ℕ} (h : x.Perm y)
    (f : ℕ → List ℕ) (p q : List ℕ) :
    (replaceLetters f p q x).Perm (replaceLetters f p q y) :=
  ((List.Perm.refl p).append (h.flatMap_right f)).append (List.Perm.refl q)

private lemma normalize_optimum {m : Move} (hm : m = .blockInterchange ∨ m = .transposition)
    {rows : List (List ℕ)} {s : List ℕ} {f : ℕ → List ℕ} {p q : List ℕ}
    (hs : IsOptimal (.moves m) .median s rows)
    (fixed : ∀ x ∈ rows, replaceLetters f p q x = x) :
    IsOptimal (.moves m) .median (replaceLetters f p q s) rows := by
  cases rows with
  | nil => exact (Bool.false_ne_true hs.1).elim
  | cons a rows =>
    refine ⟨hs.1, ?_, fun t h => fits_replace_letters hm fixed (hs.2.2 t h)⟩
    have ha : a.Perm (List.range' 1 ((a :: rows).headD []).length) := by
      have hw := hs.1
      simp only [wellFormed, List.all_eq_true, decide_eq_true_eq] at hw
      exact hw a List.mem_cons_self
    have hp := perm_replace_letters (hs.2.1.trans ha.symm) f p q
    rw [fixed a List.mem_cons_self] at hp
    exact hp.trans ha

/-- A common framed adjacency is retained by some median under block interchange or
transposition. The rows are well formed (`wellFormed`): a nonempty list of permutations of
$1, \dots, n$, where $n$ is the length of the first row. Each permutation $x$ is framed by the
sentinels $0$ and $n + 1$ (`frame x`, the list `0 :: (x ++ [n + 1])`), and an ordered pair
$(a, b)$ is an ordered adjacency of $x$ when $b$ immediately follows $a$ in `frame x`. If an
ordered pair $e$ is an ordered adjacency of every row, then some median $s$ of the rows, a
permutation of $1, \dots, n$ whose total distance to the rows under the chosen move is least
(`IsOptimal`), also has $e$ as an ordered adjacency. The existential is not a claim about
*every* median.

Source: L. Cunha, I. Sau and U. Souza, "On the parameterized complexity of the median and closest
problems under some permutation metrics", Algorithms Mol. Biol. 19 (2024),
doi:10.1186/s13015-024-00269-z, Lemma 4.1 (not read; unverified). -/
public theorem exists_median_preserving_adjacency (m : Move)
    (hm : m = .blockInterchange ∨ m = .transposition) (rows : List (List ℕ))
    (hrows : wellFormed rows = true) (e : ℕ × ℕ)
    (he : ∀ x ∈ rows, e ∈ (frame x).zip (frame x).tail) :
    ∃ s, IsOptimal (.moves m) .median s rows ∧ e ∈ (frame s).zip (frame s).tail := by
  obtain ⟨s, hs⟩ := exists_optimum (.moves m) rows hrows
  obtain ⟨f, pre, post, hfixed, hadj⟩ := exists_normalizer rows hrows e he
  exact ⟨replaceLetters f pre post s,
    normalize_optimum hm hs hfixed, hadj s hs.2.1⟩

end Cslib.Complexity.PermutationConsensus
