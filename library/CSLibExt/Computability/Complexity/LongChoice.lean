/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.LongChoiceDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# LONG CHOICE is in TFNP

* `Cslib.LongChoiceWanted.long_choice_tfnp_wanted`: for every polynomial bound on the circuit
  sizes, LONG CHOICE is a total search problem.
-/

public section

namespace Cslib.LongChoiceWanted

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.CircuitSat
open Cslib.SearchProblemsWanted

-- Totality: on every instance, the entries are chosen one at a time, each in the larger class of
-- the next predicate (`exists_suffix`), so `n + 1` of the `2 ^ n` bit strings of length `n`
-- suffice. Polynomial time: the relation is a Boolean test (`check`) on the decoded instance and
-- answer, built from the raw polynomial-time maps of
-- `CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw`. Circuits are evaluated gate by
-- gate (`PolyRaw.foldl`), and the encoding of the answer is compared with its canonical form
-- (`polyCanonical_list`).

/-! ### Every instance has a solution -/

-- The predicates `Q i` are constant on the entries past position `i`, for `lo ≤ i < hi`.
private def Homogeneous {X : Type*} (Q : ℕ → List X → X → Bool) (a : List X) (lo hi : ℕ) :
    Prop :=
  ∀ i, lo ≤ i → i < hi → ∀ j k (hj : j < a.length) (hk : k < a.length), i < j → i < k →
    Q i (a.take (i + 1)) a[j] = Q i (a.take (i + 1)) a[k]

-- The halving argument. From a set `S` of at least `2 ^ (r + 1) - 1` candidates outside a
-- nonempty prefix `pre`, choose the next entry in the larger class of the predicate of the last
-- position of `pre`, keep only that class, and go on: this gives `r + 1` further distinct entries
-- on which the `r` predicates from the last position of `pre` on are constant.
private theorem exists_suffix {X : Type*} (Q : ℕ → List X → X → Bool) :
    ∀ (r : ℕ) (pre : List X) (S : Finset X), pre ≠ [] → pre.Nodup → (∀ x ∈ S, x ∉ pre) →
      2 ^ (r + 1) ≤ S.card + 1 →
      ∃ suf : List X, suf.length = r + 1 ∧ (∀ x ∈ suf, x ∈ S) ∧ (pre ++ suf).Nodup ∧
        Homogeneous Q (pre ++ suf) (pre.length - 1) (pre.length - 1 + r) := by
  classical
  intro r
  induction r with
  | zero =>
    intro pre S _ hnd hdisj hcard
    obtain ⟨x, hx⟩ : S.Nonempty := by
      rw [← Finset.card_pos]
      simp only [zero_add, pow_one] at hcard
      omega
    refine ⟨[x], rfl, by simpa using hx, ?_, fun i h₁ h₂ => by omega⟩
    exact List.nodup_append.2 ⟨hnd, List.nodup_singleton x, by
      intro a ha b hb hab
      rw [List.mem_singleton] at hb
      subst hb hab
      exact hdisj _ hx ha⟩
  | succ r ih =>
    intro pre S hpre hnd hdisj hcard
    have hlen : pre.length - 1 + 1 = pre.length := by
      have := List.length_pos_of_ne_nil hpre
      omega
    set i := pre.length - 1 with hi
    -- the larger class `T` of the predicate `Q i pre` on `S`, where it takes the value `b`
    obtain ⟨b, T, hTS, hTb, hTcard⟩ : ∃ b : Bool, ∃ T : Finset X, T ⊆ S ∧
        (∀ u ∈ T, Q i pre u = b) ∧ 2 ^ (r + 1) ≤ T.card := by
      have hsplit : (S.filter fun u => Q i pre u = true).card +
          (S.filter fun u => ¬ Q i pre u = true).card = S.card :=
        Finset.card_filter_add_card_filter_not _
      by_cases h : 2 ^ (r + 1) ≤ (S.filter fun u => Q i pre u = true).card
      · exact ⟨true, _, Finset.filter_subset _ _, fun u hu => (Finset.mem_filter.1 hu).2, h⟩
      · refine ⟨false, S.filter fun u => ¬ Q i pre u = true, Finset.filter_subset _ _,
          fun u hu => ?_, ?_⟩
        · simpa using (Finset.mem_filter.1 hu).2
        · rw [pow_succ] at hcard
          omega
    obtain ⟨x, hx⟩ : T.Nonempty := by
      rw [← Finset.card_pos]
      have := Nat.one_le_two_pow (n := r + 1)
      omega
    have hxS := hTS hx
    obtain ⟨suf, hlen', hmem, hnd', hhom⟩ := ih (pre ++ [x]) (T.erase x) (by simp)
      (List.nodup_append.2 ⟨hnd, List.nodup_singleton x, by
        intro a ha c hc hac
        rw [List.mem_singleton] at hc
        subst hc hac
        exact hdisj _ hxS ha⟩)
      (by
        intro y hy hy'
        obtain ⟨hyx, hyT⟩ := Finset.mem_erase.1 hy
        rcases List.mem_append.1 hy' with h | h
        · exact hdisj _ (hTS hyT) h
        · exact hyx (List.mem_singleton.1 h))
      (by rw [Finset.card_erase_of_mem hx]; omega)
    have hassoc : pre ++ [x] ++ suf = pre ++ x :: suf := by simp
    rw [hassoc] at hnd' hhom
    refine ⟨x :: suf, by simp [hlen'], ?_, hnd', ?_⟩
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hxS
      · exact hTS (Finset.mem_of_mem_erase (hmem y hy))
    · intro i' h₁ h₂ j k hj hk hij hik
      simp only [List.length_append, List.length_singleton] at hhom
      by_cases hi' : i' = i
      · -- past the prefix every entry lies in `T`, where `Q i pre` takes the value `b`
        subst hi'
        have htake : (pre ++ x :: suf).take (i + 1) = pre := by
          rw [hlen, List.take_left' rfl]
        have hT : ∀ m (hm : m < (pre ++ x :: suf).length), i < m →
            (pre ++ x :: suf)[m] ∈ T := by
          intro m hm him
          rw [List.getElem_append_right (by omega)]
          have hm' : m - pre.length < (x :: suf).length := by
            simp only [List.length_append] at hm
            omega
          rcases Nat.eq_zero_or_pos (m - pre.length) with h0 | h0
          · simp only [h0, List.getElem_cons_zero]
            exact hx
          · obtain ⟨t, ht⟩ : ∃ t, m - pre.length = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
            simp only [ht, List.getElem_cons_succ]
            exact Finset.mem_of_mem_erase (hmem _ (List.getElem_mem _))
        rw [htake, hTb _ (hT j hj hij), hTb _ (hT k hk hik)]
      · exact hhom i' (by omega) (by omega) j k hj hk hij hik

-- The bit strings of length `n`, as a set of `2 ^ n` lists.
private def cube (n : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin n → Bool)).image List.ofFn

private theorem card_cube (n : ℕ) : (cube n).card = 2 ^ n := by
  rw [cube, Finset.card_image_of_injective _ List.ofFn_injective]
  simp

private theorem length_of_mem_cube {n : ℕ} {u : List Bool} (hu : u ∈ cube n) : u.length = n := by
  obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hu
  simp

private theorem replicate_mem_cube (n : ℕ) : List.replicate n false ∈ cube n :=
  Finset.mem_image.2 ⟨fun _ => false, Finset.mem_univ _, by simp [List.ofFn_const]⟩

private theorem exists_isSolution (I : LongChoiceInstance) : ∃ a, IsSolution I a := by
  rcases Nat.eq_zero_or_pos I.1.length with h0 | hpos
  · refine ⟨[List.replicate I.1.length false], by simp [h0], List.nodup_singleton _, by simp, ?_⟩
    intro i hi
    omega
  · obtain ⟨suf, hlen, hmem, hnd, hhom⟩ :=
      exists_suffix (fun i pre u => evalPredicate I i (pre ++ [u])) (I.1.length - 1)
        [List.replicate I.1.length false]
        ((cube I.1.length).erase (List.replicate I.1.length false)) (by simp)
        (List.nodup_singleton _)
        (fun x hx h => (Finset.mem_erase.1 hx).1 (List.mem_singleton.1 h))
        (by
          rw [Finset.card_erase_of_mem (replicate_mem_cube _), card_cube,
            show I.1.length - 1 + 1 = I.1.length by omega]
          have := Nat.one_le_two_pow (n := I.1.length)
          omega)
    refine ⟨List.replicate I.1.length false :: suf, by simp [hlen]; omega, hnd, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · simp
      · exact length_of_mem_cube (Finset.mem_of_mem_erase (hmem u hu))
    · intro i hi j hj k hk hij hik
      simp only [List.singleton_append] at hhom
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
      exact hhom i (by simp) (by simp; omega) j k hj hk hij hik

/-! ### The relation as Boolean tests -/

-- The test that `t` holds on every element of `l`.
private def allB {δ : Type*} (l : List δ) (t : δ → Bool) : Bool := decide (∀ d ∈ l, t d = true)

@[simp] private theorem allB_iff {δ : Type*} (l : List δ) (t : δ → Bool) :
    allB l t = true ↔ ∀ d ∈ l, t d = true :=
  decide_eq_true_iff

-- The bit at position `i`, `false` past the end.
private def bitAt (l : List Bool) (i : ℕ) : Bool := !allB ((l.drop i).take 1) fun d => !d

private theorem bitAt_eq (l : List Bool) (i : ℕ) : bitAt l i = l.getD i false := by
  unfold bitAt allB
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h, List.drop_eq_getElem_cons h]
    cases l[i] <;> simp
  · rw [List.getD_eq_default _ _ (not_lt.1 h), List.drop_eq_nil_of_le (not_lt.1 h)]
    simp

-- The value of the last gate, `false` for the empty circuit.
private theorem bitAt_last (vals : List Bool) :
    bitAt vals (vals.length - 1) = vals.getLast?.getD false := by
  rw [bitAt_eq, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]

-- The entry at position `i` of a list of lists, the empty list past the end.
private theorem flatten_take_drop {β : Type*} (L : List (List β)) (i : ℕ) :
    ((L.drop i).take 1).flatten = L.getD i [] := by
  by_cases h : i < L.length
  · rw [List.getD_eq_getElem _ _ h, List.take_one, List.head?_drop, List.getElem?_eq_getElem h]
    simp
  · rw [List.getD_eq_default _ _ (not_lt.1 h), List.drop_eq_nil_of_le (not_lt.1 h)]
    simp

-- Equality of bit strings.
private def eqBits (u v : List Bool) : Bool :=
  decide (u.length = v.length) && allB (u.zip v) fun d => d.1 == d.2

private theorem eqBits_iff (u v : List Bool) : eqBits u v = true ↔ u = v := by
  simp only [eqBits, Bool.and_eq_true, decide_eq_true_eq, allB_iff, beq_iff_eq]
  constructor
  · rintro ⟨hl, hz⟩
    induction u generalizing v with
    | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
    | cons b u ih =>
      cases v with
      | nil => simp at hl
      | cons c v =>
        simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hz
        rw [hz.1, ih v (by simpa using hl) hz.2]
  · rintro rfl
    refine ⟨rfl, fun d hd => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    simp

-- The first `m` entries of a list of lists, concatenated, read off its positions.
private theorem flatMap_zipIdx_lt {β : Type*} (m : ℕ) :
    ∀ (L : List (List β)) (s : ℕ),
      (L.zipIdx s).flatMap (fun c => if c.2 < m then c.1 else []) = (L.take (m - s)).flatten
  | [], _ => by simp
  | x :: L, s => by
    rw [List.zipIdx_cons, List.flatMap_cons, flatMap_zipIdx_lt m L (s + 1)]
    by_cases h : s < m
    · simp only [h, ↓reduceIte]
      rw [show m - s = m - (s + 1) + 1 by omega, List.take_succ_cons, List.flatten_cons]
    · simp only [h, ↓reduceIte]
      rw [show m - s = 0 by omega, show m - (s + 1) = 0 by omega]
      simp

-- CIRCUIT SAT's well-formedness condition on one gate `g.1` at position `g.2`, after `N` inputs.
private def gateOk (N : ℕ) (g : (ℕ × ℕ × ℕ) × ℕ) : Bool :=
  decide (g.1.1 < 6) &&
    (!(decide (g.1.1 = 0) || decide (g.1.1 = 1)) ||
      (decide (g.1.2.1 < N + g.2) && decide (g.1.2.2 < N + g.2))) &&
    (!decide (g.1.1 = 2) || decide (g.1.2.1 < N + g.2)) &&
    (!decide (g.1.1 = 3) || decide (g.1.2.1 < N))

private theorem wellFormed_iff (N : ℕ) (gates : List (ℕ × ℕ × ℕ)) :
    WellFormed (N, gates) ↔ ∀ g ∈ gates.zipIdx, gateOk N g = true := by
  refine forall₂_congr fun g _ => ?_
  simp only [gateOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq]
  omega

-- The conditions on one circuit `c.1` at position `c.2`.
private def circuitOk (p : Polynomial ℕ) (I : LongChoiceInstance) (c : List (ℕ × ℕ × ℕ) × ℕ) :
    Bool :=
  decide (0 < c.1.length) && decide (c.1.length < p.eval I.1.length + 1) &&
    allB c.1.zipIdx (gateOk ((c.2 + 2) * I.1.length))

-- `ValidInstance` as a Boolean test.
private def validB (p : Polynomial ℕ) (I : LongChoiceInstance) : Bool :=
  decide (0 < I.1.length) && decide (I.2.length = I.1.length - 1) &&
    allB I.2.zipIdx (circuitOk p I)

private theorem validB_iff (p : Polynomial ℕ) (I : LongChoiceInstance) :
    validB p I = true ↔ ValidInstance p I := by
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq, allB_iff, ValidInstance, and_assoc]
  refine and_congr (by omega) (and_congr Iff.rfl ⟨fun h i hi => ?_, fun h c hc => ?_⟩)
  · have hc := h (I.2[i], i)
      ((List.mem_zipIdx_iff_getElem? (x := (I.2[i], i)) (l := I.2)).2 (by simp))
    simp only [circuitOk, Bool.and_eq_true, decide_eq_true_eq, allB_iff] at hc
    rw [List.getD_eq_getElem _ _ hi]
    exact ⟨List.ne_nil_of_length_pos hc.1.1, by omega, (wellFormed_iff _ _).2 hc.2⟩
  · have hget := List.mem_zipIdx_iff_getElem?.1 hc
    obtain ⟨hi, hci⟩ := List.getElem?_eq_some_iff.1 hget
    obtain ⟨h1, h2, h3⟩ := h c.2 hi
    rw [List.getD_eq_getElem _ _ hi, hci] at h1 h2 h3
    simp only [circuitOk, Bool.and_eq_true, decide_eq_true_eq, allB_iff]
    exact ⟨⟨List.length_pos_of_ne_nil h1, by omega⟩, (wellFormed_iff _ _).1 h3⟩

-- The value of the circuit `Pᵢ` on the first `i + 1` entries of `a` followed by `u`.
private def predVal (I : LongChoiceInstance) (a : List (List Bool)) (i : ℕ) (u : List Bool) :
    Bool :=
  let vals := EvalCircuit ((a.zipIdx.flatMap fun c => if c.2 < i + 1 then c.1 else []) ++ u)
    ((I.2.drop i).take 1).flatten
  bitAt vals (vals.length - 1)

private theorem predVal_eq (I : LongChoiceInstance) (a : List (List Bool)) (i : ℕ)
    (u : List Bool) : predVal I a i u = evalPredicate I i (a.take (i + 1) ++ [u]) := by
  simp only [predVal, evalPredicate, bitAt_last, flatten_take_drop, flatMap_zipIdx_lt,
    Nat.sub_zero, List.flatten_append, List.flatten_singleton]

-- Pairwise distinct entries.
private def nodupB (a : List (List Bool)) : Bool :=
  allB a.zipIdx fun u => allB a.zipIdx fun v => !decide (u.2 < v.2) || !eqBits u.1 v.1

private theorem nodupB_iff (a : List (List Bool)) : nodupB a = true ↔ a.Nodup := by
  simp only [nodupB, allB_iff, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  rw [List.nodup_iff_getElem?_ne_getElem?]
  constructor
  · intro h i j hij hj heq
    have hi : i < a.length := by omega
    have hu := (List.mem_zipIdx_iff_getElem? (x := (a[i], i)) (l := a)).2 (by simp)
    have hv := (List.mem_zipIdx_iff_getElem? (x := (a[j], j)) (l := a)).2 (by simp)
    rcases h _ hu _ hv with h' | h'
    · exact h' hij
    · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq] at heq
      rw [(eqBits_iff _ _).2 heq] at h'
      exact Bool.noConfusion h'
  · intro h u hu v hv
    by_cases huv : u.2 < v.2
    · refine Or.inr ?_
      have hu' := List.mem_zipIdx_iff_getElem?.1 hu
      have hv' := List.mem_zipIdx_iff_getElem?.1 hv
      have hvl : v.2 < a.length := (List.getElem?_eq_some_iff.1 hv').1
      cases he : eqBits u.1 v.1
      · rfl
      · exact absurd (by rw [hu', hv', (eqBits_iff _ _).1 he]) (h u.2 v.2 huv hvl)
    · exact Or.inl huv

-- The homogeneity conditions, with the predicates evaluated by `predVal`.
private def homB (I : LongChoiceInstance) (a : List (List Bool)) : Bool :=
  allB I.1.zipIdx fun c => !decide (c.2 + 1 < I.1.length) ||
    allB a.zipIdx fun u => allB a.zipIdx fun v =>
      !(decide (c.2 < u.2) && decide (c.2 < v.2)) || (predVal I a c.2 u.1 == predVal I a c.2 v.1)

private theorem homB_iff (I : LongChoiceInstance) (a : List (List Bool)) :
    homB I a = true ↔ ∀ i < I.1.length - 1, ∀ j < a.length, ∀ k < a.length, i < j → i < k →
      evalPredicate I i (a.take (i + 1) ++ [a.getD j []]) =
        evalPredicate I i (a.take (i + 1) ++ [a.getD k []]) := by
  simp only [homB, allB_iff, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_iff_eq, predVal_eq]
  constructor
  · intro h i hi j hj k hk hij hik
    have hc := (List.mem_zipIdx_iff_getElem? (x := (I.1[i], i)) (l := I.1)).2 (by simp)
    rcases h _ hc with h' | h'
    · exact absurd (by omega) h'
    · have hu := (List.mem_zipIdx_iff_getElem? (x := (a[j], j)) (l := a)).2 (by simp)
      have hv := (List.mem_zipIdx_iff_getElem? (x := (a[k], k)) (l := a)).2 (by simp)
      rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
      rcases h' _ hu _ hv with (h'' | h'') | h''
      · exact absurd hij h''
      · exact absurd hik h''
      · exact h''
  · intro h c hc
    by_cases hc' : c.2 + 1 < I.1.length
    · refine Or.inr fun u hu v hv => ?_
      by_cases huv : c.2 < u.2 ∧ c.2 < v.2
      · refine Or.inr ?_
        obtain ⟨hul, hu'⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hu)
        obtain ⟨hvl, hv'⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 hv)
        have := h c.2 (by omega) u.2 hul v.2 hvl huv.1 huv.2
        rwa [List.getD_eq_getElem _ _ hul, List.getD_eq_getElem _ _ hvl, hu', hv'] at this
      · exact Or.inl (not_and_or.1 huv)
    · exact Or.inl hc'

-- `IsSolution` as a Boolean test.
private def solB (I : LongChoiceInstance) (a : List (List Bool)) : Bool :=
  decide (a.length = I.1.length + 1) && nodupB a &&
    allB a (fun u => decide (u.length = I.1.length)) && homB I a

private theorem solB_iff (I : LongChoiceInstance) (a : List (List Bool)) :
    solB I a = true ↔ IsSolution I a := by
  simp only [solB, Bool.and_eq_true, decide_eq_true_eq, allB_iff, nodupB_iff, homB_iff,
    IsSolution, and_assoc]

/-! ### The relation on bit strings -/

-- The decoded value, as a list with at most one element.
private def decList (α : Type) [BitstringEncoding α] (x : List Bool) : List α :=
  (bitDecode (α := α) x).elim [] fun a => [a]

-- The relation, for a map `C` sending a bit string that decodes as a list of bit strings to the
-- encoding of that list.
private def check (p : Polynomial ℕ) (C : List Bool → List Bool) (q : List Bool × List Bool) :
    Bool :=
  if decide ((decList LongChoiceInstance q.1).length = 0) then decide (q.2.length = 0)
  else allB (decList LongChoiceInstance q.1) fun I =>
    if validB p I then
      decide (0 < (decList (List (List Bool)) q.2).length) && eqBits (C q.2) q.2 &&
        allB (decList (List (List Bool)) q.2) (solB I)
    else decide (q.2.length = 0)

private theorem check_eq (p : Polynomial ℕ) {C : List Bool → List Bool}
    (hC : ∀ y (a : List (List Bool)), bitDecode y = some a → C y = bitEncode a)
    (x y : List Bool) : longChoice p x y = check p C (x, y) := by
  unfold longChoice check decList
  cases hx : bitDecode (α := LongChoiceInstance) x with
  | none => simp
  | some I =>
    simp only [Option.elim_some, List.length_singleton, one_ne_zero, decide_false,
      Bool.false_eq_true, ↓reduceIte, allB, List.mem_singleton, forall_eq]
    by_cases hv : ValidInstance p I
    · have hv' := (validB_iff p I).2 hv
      simp only [hv, hv', ↓reduceIte]
      cases hy : bitDecode (α := List (List Bool)) y with
      | none => simp
      | some a =>
        simp only [Option.elim_some, List.length_singleton, zero_lt_one, decide_true,
          Bool.true_and, List.mem_singleton, forall_eq, hC y a hy]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.and_eq_true, eqBits_iff, solB_iff]
        exact ⟨fun h => ⟨h.1.symm, h.2⟩, fun h => ⟨h.1.symm, h.2⟩⟩
    · have hv' : validB p I = false := by
        cases h : validB p I
        · rfl
        · exact absurd ((validB_iff p I).1 h) hv
      simp only [hv, hv', ↓reduceIte, Bool.false_eq_true]
      simp

/-! ### Solutions are short -/

private theorem length_encode_bits (u : List Bool) : (bitEncode u).length = 3 * u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, PolyRaw.encode_bool, ih]
    simp only [List.length_cons, List.length_nil]
    ring

private theorem length_encode_solution {n : ℕ} :
    ∀ a : List (List Bool), (∀ u ∈ a, u.length = n) →
      (bitEncode a).length = a.length * (6 * n + 1)
  | [], _ => by rw [PolyRaw.encode_nil]; simp
  | u :: a, h => by
    rw [PolyRaw.encode_cons, List.length_append, length_delimit, length_encode_bits,
      h u (List.mem_cons_self ..),
      length_encode_solution a fun v hv => h v (List.mem_cons_of_mem _ hv), List.length_cons]
    ring

private theorem length_le_of_longChoice {p : Polynomial ℕ} {x y : List Bool}
    (h : longChoice p x y = true) :
    y.length ≤ ((Polynomial.X + 1) * (Polynomial.C 6 * Polynomial.X + 1)).eval x.length := by
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C]
  unfold longChoice at h
  cases hx : bitDecode (α := LongChoiceInstance) x with
  | none =>
    simp only [hx, decide_eq_true_eq] at h
    simp [h]
  | some I =>
    have hn : I.1.length ≤ x.length := decoded_fst_list_length_le (as := I.1) (b := I.2) hx
    by_cases hv : ValidInstance p I
    · simp only [hx, hv, ↓reduceIte] at h
      cases hy : bitDecode (α := List (List Bool)) y with
      | none => simp [hy] at h
      | some a =>
        simp only [hy, decide_eq_true_eq] at h
        obtain ⟨rfl, hs⟩ := h
        rw [length_encode_solution a hs.2.2.1, hs.1]
        exact Nat.mul_le_mul (by omega) (by omega)
    · simp only [hx, hv, ↓reduceIte, decide_eq_true_eq] at h
      simp [h]

/-! ### The relation is decidable in polynomial time -/

-- A test on every element of a list, as the absence of failures.
private theorem polyAll {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]
    {h : α → List δ} {t : α → δ → Bool} (hh : PolyRaw h)
    (ht : PolyRaw (fun r : α × δ => t r.1 r.2)) : PolyRaw (fun a => allB (h a) (t a)) := by
  have hf : PolyRaw (fun r : α × δ => if t r.1 r.2 then ([] : List Bool) else [true]) :=
    PolyRaw.ite ht PolyRaw.nil (PolyRaw.const [true])
  refine (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.listFlatMap
    (f := fun a d => if t a d then ([] : List Bool) else [true]) hh hf) PolyRaw.length)
    (PolyRaw.const 0)) PolyRaw.natEq).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff, allB_iff]
  refine forall₂_congr fun d _ => ?_
  cases t a d <;> simp

private theorem polyBitAt : PolyRaw (fun r : List Bool × ℕ => bitAt r.1 r.2) := by
  have hd : PolyRaw (fun r : (List Bool × ℕ) × Bool => !r.2) :=
    PolyRaw.boolOp (fun x _ => !x) PolyRaw.snd PolyRaw.snd
  have h := polyAll (h := fun r : List Bool × ℕ => (r.1.drop r.2).take 1) (t := fun _ d => !d)
    PolyRaw.dropTakeOne hd
  exact PolyRaw.boolOp (fun x _ => !x) h h

private theorem polyEqBits : PolyRaw (fun r : List Bool × List Bool => eqBits r.1 r.2) := by
  have h1 : PolyRaw (fun r : (List Bool × List Bool) × (Bool × Bool) => r.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have h2 : PolyRaw (fun r : (List Bool × List Bool) × (Bool × Bool) => r.2.2) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hz := polyAll (h := fun r : List Bool × List Bool => r.1.zip r.2)
    (t := fun _ d => d.1 == d.2) PolyRaw.zip (PolyRaw.boolOp (· == ·) h1 h2)
  have hl1 : PolyRaw (fun r : List Bool × List Bool => r.1.length) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.length
  have hl2 : PolyRaw (fun r : List Bool × List Bool => r.2.length) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.length
  have h := PolyRaw.boolOp (· && ·) (PolyRaw.comp (PolyRaw.pair hl1 hl2) PolyRaw.natEq) hz
  exact h

private theorem polyGateValue :
    PolyRaw (fun r : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => GateValue r.1.1 r.1.2 r.2) := by
  have hA : PolyRaw (fun r : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => r.1.1) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hV : PolyRaw (fun r : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => r.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hG : PolyRaw (fun r : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => r.2) := PolyRaw.snd
  have hO : PolyRaw (fun r : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => r.2.1) :=
    PolyRaw.comp hG PolyRaw.fst
  have hX : PolyRaw (fun r : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => r.2.2.1) :=
    (PolyRaw.comp hG PolyRaw.snd_fst :)
  have hY : PolyRaw (fun r : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => r.2.2.2) :=
    (PolyRaw.comp hG PolyRaw.snd_snd :)
  have hlen : PolyRaw (fun r : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => r.1.1.length) :=
    PolyRaw.comp hA PolyRaw.length
  have hRef : ∀ {ix : (List Bool × List Bool) × (ℕ × ℕ × ℕ) → ℕ}, PolyRaw ix →
      PolyRaw (fun r => CircuitRef r.1.1 r.1.2 (ix r)) := by
    intro ix hix
    have h := PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hix hlen) PolyRaw.natLt)
      (PolyRaw.comp (PolyRaw.pair hA hix) polyBitAt)
      (PolyRaw.comp (PolyRaw.pair hV (PolyRaw.natSub hix hlen)) polyBitAt)
    refine h.congr fun r => ?_
    simp only [CircuitRef, bitAt_eq, decide_eq_true_eq]
  have hIs : ∀ k : ℕ, PolyRaw (fun r : (List Bool × List Bool) × (ℕ × ℕ × ℕ) =>
      decide (r.2.1 = k)) :=
    fun k => PolyRaw.comp (PolyRaw.pair hO (PolyRaw.const k)) PolyRaw.natEq
  have hRX := hRef hX
  have hRY := hRef hY
  have hT : PolyRaw (fun _ : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => true) := PolyRaw.const true
  have hF : PolyRaw (fun _ : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => false) :=
    PolyRaw.const false
  have h := PolyRaw.ite (hIs 0) (PolyRaw.boolOp (· && ·) hRX hRY)
    (PolyRaw.ite (hIs 1) (PolyRaw.boolOp (· || ·) hRX hRY)
      (PolyRaw.ite (hIs 2) (PolyRaw.boolOp (fun x _ => !x) hRX hRX)
        (PolyRaw.ite (hIs 3) (PolyRaw.comp (PolyRaw.pair hA hX) polyBitAt)
          (PolyRaw.ite (hIs 4) hT hF))))
  refine h.congr fun r => ?_
  obtain ⟨⟨assign, vals⟩, o, x, y⟩ := r
  rcases o with _ | _ | _ | _ | _ | o <;> simp [GateValue, bitAt_eq]

-- One gate, evaluated after the gates before it.
private def gateStep (c : List Bool × List Bool) (g : ℕ × ℕ × ℕ) : List Bool × List Bool :=
  (c.1, c.2 ++ [GateValue c.1 c.2 g])

private theorem foldl_gateStep (assign : List Bool) :
    ∀ (gates : List (ℕ × ℕ × ℕ)) (vals : List Bool),
      gates.foldl gateStep (assign, vals) =
        (assign, gates.foldl (fun vals g => vals ++ [GateValue assign vals g]) vals)
  | [], _ => rfl
  | _ :: gates, _ => foldl_gateStep assign gates _

private theorem length_encode_foldl_gateStep :
    ∀ (gates : List (ℕ × ℕ × ℕ)) (c : List Bool × List Bool),
      (bitEncode (gates.foldl gateStep c)).length = (bitEncode c).length + 3 * gates.length
  | [], _ => by simp
  | g :: gates, ⟨c₁, c₂⟩ => by
    rw [List.foldl_cons, length_encode_foldl_gateStep gates, gateStep]
    simp only [PolyRaw.encode_pair, PolyRaw.encode_append, PolyRaw.encode_cons,
      PolyRaw.encode_nil, PolyRaw.encode_bool, List.length_append, length_delimit,
      List.length_cons, List.length_nil]
    ring

private theorem polyEvalCircuit :
    PolyRaw (fun r : List Bool × List (ℕ × ℕ × ℕ) => EvalCircuit r.1 r.2) := by
  have hA : PolyRaw (fun q : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => q.1.1) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.fst
  have hV : PolyRaw (fun q : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => q.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hstep : PolyRaw (fun q : (List Bool × List Bool) × (ℕ × ℕ × ℕ) => gateStep q.1 q.2) :=
    PolyRaw.pair hA (PolyRaw.append hV (PolyRaw.singleton polyGateValue))
  have hfold := PolyRaw.foldl hstep (Polynomial.C 3 * Polynomial.X) (fun c l => by
    change (bitEncode (l.foldl gateStep c)).length ≤ _
    rw [length_encode_foldl_gateStep, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      PolyRaw.encode_pair c l, List.length_append, length_delimit]
    have := PolyRaw.length_le_encode_list l
    omega)
  have hin : PolyRaw (fun r : List Bool × List (ℕ × ℕ × ℕ) => ((r.1, ([] : List Bool)), r.2)) :=
    PolyRaw.pair (PolyRaw.pair PolyRaw.fst PolyRaw.nil) PolyRaw.snd
  have h := PolyRaw.comp (PolyRaw.comp hin hfold) PolyRaw.snd
  refine h.congr fun r => ?_
  change (r.2.foldl gateStep (r.1, [])).2 = _
  rw [foldl_gateStep]
  rfl

private abbrev PredArg := (LongChoiceInstance × List (List Bool)) × (ℕ × List Bool)

private theorem polyPredVal : PolyRaw (fun r : PredArg => predVal r.1.1 r.1.2 r.2.1 r.2.2) := by
  have hj : PolyRaw (fun q : PredArg × (List Bool × ℕ) => q.2.2) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hu : PolyRaw (fun q : PredArg × (List Bool × ℕ) => q.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hi : PolyRaw (fun q : PredArg × (List Bool × ℕ) => q.1.2.1 + 1) :=
    PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.fst) PolyRaw.succ
  have hf : PolyRaw (fun q : PredArg × (List Bool × ℕ) =>
      if q.2.2 < q.1.2.1 + 1 then q.2.1 else []) := by
    have h := PolyRaw.ite (PolyRaw.comp (PolyRaw.pair hj hi) PolyRaw.natLt) hu
      (PolyRaw.nil (α := PredArg × (List Bool × ℕ)) (β := Bool))
    exact h.congr fun q => by simp
  have ha : PolyRaw (fun r : PredArg => r.1.2) := PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hpre : PolyRaw (fun r : PredArg =>
      r.1.2.zipIdx.flatMap fun c => if c.2 < r.2.1 + 1 then c.1 else []) :=
    PolyRaw.listFlatMapIdx (h := fun r : PredArg => r.1.2)
      (f := fun r c => if c.2 < r.2.1 + 1 then c.1 else []) ha hf
  have hC : PolyRaw (fun r : PredArg => r.1.1.2) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd
  have hI : PolyRaw (fun r : PredArg => r.2.1) := PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hU : PolyRaw (fun r : PredArg => r.2.2) := PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hgates : PolyRaw (fun r : PredArg => ((r.1.1.2.drop r.2.1).take 1).flatten) :=
    (PolyRaw.comp (PolyRaw.comp (PolyRaw.pair hC hI) PolyRaw.dropTakeOne) PolyRaw.flatten :)
  have hvals := PolyRaw.comp (PolyRaw.pair (PolyRaw.append hpre hU) hgates) polyEvalCircuit
  have h := PolyRaw.comp (PolyRaw.pair hvals (PolyRaw.natSub (PolyRaw.comp hvals PolyRaw.length)
    (PolyRaw.const 1))) polyBitAt
  exact h

private theorem polyGateOk : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => gateOk q.1 q.2) := by
  have hN : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => q.1) := PolyRaw.fst
  have hG : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => q.2.1) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.fst
  have hO : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => q.2.1.1) := (PolyRaw.comp hG PolyRaw.fst :)
  have hX : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => q.2.1.2.1) :=
    (PolyRaw.comp hG PolyRaw.snd_fst :)
  have hY : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => q.2.1.2.2) :=
    (PolyRaw.comp hG PolyRaw.snd_snd :)
  have hJ : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => q.2.2) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.snd
  have hNJ : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => q.1 + q.2.2) := PolyRaw.natAdd hN hJ
  have hIs : ∀ k : ℕ, PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => decide (q.2.1.1 = k)) :=
    fun k => PolyRaw.comp (PolyRaw.pair hO (PolyRaw.const k)) PolyRaw.natEq
  have hNot : ∀ {f : ℕ × ((ℕ × ℕ × ℕ) × ℕ) → Bool}, PolyRaw f → PolyRaw (fun q => !f q) :=
    fun hf => PolyRaw.boolOp (fun x _ => !x) hf hf
  have h6 : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => decide (q.2.1.1 < 6)) :=
    PolyRaw.comp (PolyRaw.pair hO (PolyRaw.const 6)) PolyRaw.natLt
  have hXNJ : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => decide (q.2.1.2.1 < q.1 + q.2.2)) :=
    PolyRaw.comp (PolyRaw.pair hX hNJ) PolyRaw.natLt
  have hYNJ : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => decide (q.2.1.2.2 < q.1 + q.2.2)) :=
    PolyRaw.comp (PolyRaw.pair hY hNJ) PolyRaw.natLt
  have hXN : PolyRaw (fun q : ℕ × ((ℕ × ℕ × ℕ) × ℕ) => decide (q.2.1.2.1 < q.1)) :=
    PolyRaw.comp (PolyRaw.pair hX hN) PolyRaw.natLt
  have h := PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) h6
    (PolyRaw.boolOp (· || ·) (hNot (PolyRaw.boolOp (· || ·) (hIs 0) (hIs 1)))
      (PolyRaw.boolOp (· && ·) hXNJ hYNJ)))
    (PolyRaw.boolOp (· || ·) (hNot (hIs 2)) hXNJ)) (PolyRaw.boolOp (· || ·) (hNot (hIs 3)) hXN)
  exact h

private theorem polyValid (p : Polynomial ℕ) : PolyRaw (validB p) := by
  have hn : PolyRaw (fun I : LongChoiceInstance => I.1.length) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.length
  have hc : PolyRaw (fun r : LongChoiceInstance × (List (ℕ × ℕ × ℕ) × ℕ) =>
      circuitOk p r.1 r.2) := by
    have hgs : PolyRaw (fun r : LongChoiceInstance × (List (ℕ × ℕ × ℕ) × ℕ) => r.2.1) :=
      PolyRaw.comp PolyRaw.snd PolyRaw.fst
    have hlen : PolyRaw (fun r : LongChoiceInstance × (List (ℕ × ℕ × ℕ) × ℕ) => r.2.1.length) :=
      PolyRaw.comp hgs PolyRaw.length
    have hN : PolyRaw (fun r : LongChoiceInstance × (List (ℕ × ℕ × ℕ) × ℕ) => r.1.1.length) :=
      (PolyRaw.comp (PolyRaw.fst (β := List (ℕ × ℕ × ℕ) × ℕ)) hn :)
    have hpos : PolyRaw (fun r : LongChoiceInstance × (List (ℕ × ℕ × ℕ) × ℕ) => r.2.2) :=
      PolyRaw.comp PolyRaw.snd PolyRaw.snd
    have hpos' : PolyRaw (fun s : (LongChoiceInstance × (List (ℕ × ℕ × ℕ) × ℕ)) ×
        ((ℕ × ℕ × ℕ) × ℕ) => s.1.2.2) :=
      (PolyRaw.comp (PolyRaw.fst (β := (ℕ × ℕ × ℕ) × ℕ)) hpos :)
    have hN' : PolyRaw (fun s : (LongChoiceInstance × (List (ℕ × ℕ × ℕ) × ℕ)) ×
        ((ℕ × ℕ × ℕ) × ℕ) => s.1.1.1.length) :=
      (PolyRaw.comp (PolyRaw.fst (β := (ℕ × ℕ × ℕ) × ℕ)) hN :)
    have hW : PolyRaw (fun s : (LongChoiceInstance × (List (ℕ × ℕ × ℕ) × ℕ)) ×
        ((ℕ × ℕ × ℕ) × ℕ) => (s.1.2.2 + 2) * s.1.1.1.length) :=
      PolyRaw.natMul (PolyRaw.natAdd hpos' (PolyRaw.const 2)) hN'
    have hgates := polyAll (h := fun r : LongChoiceInstance × (List (ℕ × ℕ × ℕ) × ℕ) =>
        r.2.1.zipIdx) (t := fun r g => gateOk ((r.2.2 + 2) * r.1.1.length) g)
      (PolyRaw.comp hgs PolyRaw.zipIdx)
      (PolyRaw.comp (PolyRaw.pair hW PolyRaw.snd) polyGateOk)
    have h := PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
      (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) hlen) PolyRaw.natLt)
      (PolyRaw.comp (PolyRaw.pair hlen (PolyRaw.comp (PolyRaw.polyEval p hN) PolyRaw.succ))
        PolyRaw.natLt)) hgates
    exact h
  have hall := polyAll (h := fun I : LongChoiceInstance => I.2.zipIdx) (t := circuitOk p)
    (PolyRaw.comp PolyRaw.snd PolyRaw.zipIdx) hc
  have hl2 : PolyRaw (fun I : LongChoiceInstance => I.2.length) :=
    PolyRaw.comp PolyRaw.snd PolyRaw.length
  have h := PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) hn) PolyRaw.natLt)
    (PolyRaw.comp (PolyRaw.pair hl2 (PolyRaw.natSub hn (PolyRaw.const 1))) PolyRaw.natEq)) hall
  exact h

private abbrev Ctx0 := LongChoiceInstance × List (List Bool)

private theorem polyNodup : PolyRaw (fun q : Ctx0 => nodupB q.2) := by
  have hu : PolyRaw (fun w : (Ctx0 × (List Bool × ℕ)) × (List Bool × ℕ) => w.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hv : PolyRaw (fun w : (Ctx0 × (List Bool × ℕ)) × (List Bool × ℕ) => w.2) := PolyRaw.snd
  have hlt : PolyRaw (fun w : (Ctx0 × (List Bool × ℕ)) × (List Bool × ℕ) =>
      decide (w.1.2.2 < w.2.2)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hu PolyRaw.snd) (PolyRaw.comp hv PolyRaw.snd))
      PolyRaw.natLt
  have heq : PolyRaw (fun w : (Ctx0 × (List Bool × ℕ)) × (List Bool × ℕ) =>
      eqBits w.1.2.1 w.2.1) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hu PolyRaw.fst) (PolyRaw.comp hv PolyRaw.fst))
      polyEqBits
  have ht : PolyRaw (fun w : (Ctx0 × (List Bool × ℕ)) × (List Bool × ℕ) =>
      !decide (w.1.2.2 < w.2.2) || !eqBits w.1.2.1 w.2.1) :=
    PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (fun x _ => !x) hlt hlt)
      (PolyRaw.boolOp (fun x _ => !x) heq heq)
  have hzip : PolyRaw (fun r : Ctx0 × (List Bool × ℕ) => r.1.2.zipIdx) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.zipIdx
  have hinner := polyAll (h := fun r : Ctx0 × (List Bool × ℕ) => r.1.2.zipIdx)
    (t := fun r v => !decide (r.2.2 < v.2) || !eqBits r.2.1 v.1) hzip ht
  have h := polyAll (h := fun q : Ctx0 => q.2.zipIdx)
    (t := fun q u => allB q.2.zipIdx fun v => !decide (u.2 < v.2) || !eqBits u.1 v.1)
    (PolyRaw.comp PolyRaw.snd PolyRaw.zipIdx) hinner
  exact h

private abbrev Ctx1 := Ctx0 × (Bool × ℕ)
private abbrev Ctx2 := Ctx1 × (List Bool × ℕ)

private theorem polyHom : PolyRaw (fun q : Ctx0 => homB q.1 q.2) := by
  -- the innermost test, on the context, a position `c` and two entries `u` and `v`
  have hc : PolyRaw (fun w : Ctx2 × (List Bool × ℕ) => w.1.1.2.2) :=
    PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd) PolyRaw.snd
  have hq : PolyRaw (fun w : Ctx2 × (List Bool × ℕ) => w.1.1.1) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.fst
  have hu : PolyRaw (fun w : Ctx2 × (List Bool × ℕ) => w.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hv : PolyRaw (fun w : Ctx2 × (List Bool × ℕ) => w.2) := PolyRaw.snd
  have hcu : PolyRaw (fun w : Ctx2 × (List Bool × ℕ) => decide (w.1.1.2.2 < w.1.2.2)) :=
    PolyRaw.comp (PolyRaw.pair hc (PolyRaw.comp hu PolyRaw.snd)) PolyRaw.natLt
  have hcv : PolyRaw (fun w : Ctx2 × (List Bool × ℕ) => decide (w.1.1.2.2 < w.2.2)) :=
    PolyRaw.comp (PolyRaw.pair hc (PolyRaw.comp hv PolyRaw.snd)) PolyRaw.natLt
  have hpu : PolyRaw (fun w : Ctx2 × (List Bool × ℕ) =>
      predVal w.1.1.1.1 w.1.1.1.2 w.1.1.2.2 w.1.2.1) :=
    (PolyRaw.comp (PolyRaw.pair hq (PolyRaw.pair hc (PolyRaw.comp hu PolyRaw.fst))) polyPredVal :)
  have hpv : PolyRaw (fun w : Ctx2 × (List Bool × ℕ) =>
      predVal w.1.1.1.1 w.1.1.1.2 w.1.1.2.2 w.2.1) :=
    (PolyRaw.comp (PolyRaw.pair hq (PolyRaw.pair hc (PolyRaw.comp hv PolyRaw.fst))) polyPredVal :)
  have hand := PolyRaw.boolOp (· && ·) hcu hcv
  have h3 := PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (fun x _ => !x) hand hand)
    (PolyRaw.boolOp (· == ·) hpu hpv)
  have h2 := polyAll (h := fun s : Ctx2 => s.1.1.2.zipIdx)
    (t := fun s v => !(decide (s.1.2.2 < s.2.2) && decide (s.1.2.2 < v.2)) ||
      (predVal s.1.1.1 s.1.1.2 s.1.2.2 s.2.1 == predVal s.1.1.1 s.1.1.2 s.1.2.2 v.1))
    (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.snd)
      PolyRaw.zipIdx) h3
  have h1 := polyAll (h := fun r : Ctx1 => r.1.2.zipIdx)
    (t := fun r u => allB r.1.2.zipIdx fun v =>
      !(decide (r.2.2 < u.2) && decide (r.2.2 < v.2)) ||
        (predVal r.1.1 r.1.2 r.2.2 u.1 == predVal r.1.1 r.1.2 r.2.2 v.1))
    (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.snd) PolyRaw.zipIdx) h2
  have hlast : PolyRaw (fun r : Ctx1 => decide (r.2.2 + 1 < r.1.1.1.length)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp (PolyRaw.comp PolyRaw.snd PolyRaw.snd) PolyRaw.succ)
      (PolyRaw.comp (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.fst)
        PolyRaw.length)) PolyRaw.natLt
  have h := polyAll (h := fun q : Ctx0 => q.1.1.zipIdx)
    (t := fun q c => !decide (c.2 + 1 < q.1.1.length) || allB q.2.zipIdx fun u =>
      allB q.2.zipIdx fun v => !(decide (c.2 < u.2) && decide (c.2 < v.2)) ||
        (predVal q.1 q.2 c.2 u.1 == predVal q.1 q.2 c.2 v.1))
    (PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.zipIdx)
    (PolyRaw.boolOp (· || ·) (PolyRaw.boolOp (fun x _ => !x) hlast hlast) h1)
  exact h

private theorem polySol : PolyRaw (fun q : Ctx0 => solB q.1 q.2) := by
  have hn : PolyRaw (fun q : Ctx0 => q.1.1.length) :=
    PolyRaw.comp (PolyRaw.comp PolyRaw.fst PolyRaw.fst) PolyRaw.length
  have hlen : PolyRaw (fun r : Ctx0 × List Bool => decide (r.2.length = r.1.1.1.length)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.length)
      (PolyRaw.comp PolyRaw.fst hn)) PolyRaw.natEq
  have hlens := polyAll (h := fun q : Ctx0 => q.2)
    (t := fun q u => decide (u.length = q.1.1.length)) PolyRaw.snd hlen
  have hcount : PolyRaw (fun q : Ctx0 => decide (q.2.length = q.1.1.length + 1)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.length)
      (PolyRaw.comp hn PolyRaw.succ)) PolyRaw.natEq
  have h := PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·)
    hcount polyNodup) hlens) polyHom
  exact h

-- Decoding into a list with at most one element.
private theorem polyDecList {α : Type} [BitstringEncoding α] (hc : PolyCanonical α)
    (hd : FrameLoop.PolyDecodable α) : PolyRaw (decList α) :=
  PolyRaw.of_bits (PolyRaw.decodeElim hc hd (PolyRaw.singleton PolyRaw.id) [])

private theorem polyCheck (p : Polynomial ℕ) {C : List Bool → List Bool} (hC : IsPolyTime C) :
    PolyRaw (check p C) := by
  have hcI : PolyCanonical LongChoiceInstance :=
    polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))
  have hdI : FrameLoop.PolyDecodable LongChoiceInstance :=
    FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_bool)
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod
        FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          FrameLoop.polyDecodable_nat))))
  have hcA : PolyCanonical (List (List Bool)) :=
    polyCanonical_list (polyCanonical_list polyCanonical_bool)
  have hdA : FrameLoop.PolyDecodable (List (List Bool)) :=
    FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_bool)
  have hI : PolyRaw (fun q : List Bool × List Bool => decList LongChoiceInstance q.1) :=
    PolyRaw.comp PolyRaw.fst (polyDecList hcI hdI)
  have hy : PolyRaw (fun r : (List Bool × List Bool) × LongChoiceInstance => r.1.2) :=
    PolyRaw.comp PolyRaw.fst PolyRaw.snd
  have hJ : PolyRaw (fun r : (List Bool × List Bool) × LongChoiceInstance => r.2) := PolyRaw.snd
  have hA : PolyRaw (fun r : (List Bool × List Bool) × LongChoiceInstance =>
      decList (List (List Bool)) r.1.2) := PolyRaw.comp hy (polyDecList hcA hdA)
  have hsol := polyAll (h := fun r : (List Bool × List Bool) × LongChoiceInstance =>
      decList (List (List Bool)) r.1.2) (t := fun r a => solB r.2 a) hA
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.fst hJ) PolyRaw.snd) polySol)
  have hempty : PolyRaw (fun r : (List Bool × List Bool) × LongChoiceInstance =>
      decide (r.1.2.length = 0)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hy PolyRaw.length) (PolyRaw.const 0)) PolyRaw.natEq
  have hsome : PolyRaw (fun r : (List Bool × List Bool) × LongChoiceInstance =>
      decide (0 < (decList (List (List Bool)) r.1.2).length)) :=
    (PolyRaw.comp (PolyRaw.pair (PolyRaw.const 0) (PolyRaw.comp hA PolyRaw.length)) PolyRaw.natLt :)
  have hcanon : PolyRaw (fun r : (List Bool × List Bool) × LongChoiceInstance =>
      eqBits (C r.1.2) r.1.2) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hy (PolyRaw.of_bits hC)) hy) polyEqBits
  have ht := PolyRaw.ite (PolyRaw.comp hJ (polyValid p))
    (PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) hsome hcanon) hsol) hempty
  have hall := polyAll (h := fun q : List Bool × List Bool => decList LongChoiceInstance q.1)
    (t := fun q I => if validB p I then
      decide (0 < (decList (List (List Bool)) q.2).length) && eqBits (C q.2) q.2 &&
        allB (decList (List (List Bool)) q.2) (solB I)
    else decide (q.2.length = 0)) hI ht
  have hnone : PolyRaw (fun q : List Bool × List Bool =>
      decide ((decList LongChoiceInstance q.1).length = 0)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp hI PolyRaw.length) (PolyRaw.const 0)) PolyRaw.natEq
  have hy0 : PolyRaw (fun q : List Bool × List Bool => decide (q.2.length = 0)) :=
    PolyRaw.comp (PolyRaw.pair (PolyRaw.comp PolyRaw.snd PolyRaw.length) (PolyRaw.const 0))
      PolyRaw.natEq
  have h := PolyRaw.ite hnone hy0 hall
  exact h

/-- **LONG CHOICE is in TFNP.** For every fixed polynomial circuit-size bound, LONG CHOICE
is a total search problem: iterated majority choices in `{0,1}ⁿ` yield `n + 1` distinct
objects with the suffix homogeneity specified by `IsSolution`.

We use the positive dimension convention `n ≥ 1`, a standard Boolean gate basis,
and unary storage of the dimension so solution length is polynomial in input length.
Malformed inputs receive the empty answer to make the bitstring relation total.

Source: Amol Pasarkar, Christos Papadimitriou and Mihalis Yannakakis,
"Extremal Combinatorics, Iterated Pigeonhole Arguments and Generalizations of PPP",
ITCS 2023, arXiv:2209.07625, Theorem 2. -/
public theorem long_choice_tfnp_wanted (p : Polynomial ℕ) : longChoice p ∈ TFNP := by
  obtain ⟨C, hC, hCe⟩ := polyCanonical_list (polyCanonical_list polyCanonical_bool)
  refine ⟨⟨⟨_, fun x y h => length_le_of_longChoice h⟩, ?_⟩, fun x => ?_⟩
  · exact ((polyCheck p hC).congr fun q => (check_eq p hCe q.1 q.2).symm).isPolyTime
  · unfold longChoice
    cases hx : bitDecode (α := LongChoiceInstance) x with
    | none => exact ⟨[], by simp⟩
    | some I =>
      by_cases hv : ValidInstance p I
      · obtain ⟨a, ha⟩ := exists_isSolution I
        exact ⟨bitEncode a, by simp [hv, bitDecode_bitEncode, ha]⟩
      · exact ⟨[], by simp [hv]⟩

end Cslib.LongChoiceWanted
