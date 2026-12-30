/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# DODGSON SCORE belongs to NP

Source:
J. J. Bartholdi III, C. A. Tovey and M. A. Trick, "Voting schemes for which it can be difficult
to tell who won the election", Social Choice and Welfare 6 (1989), 157-165,
doi:10.1007/BF00303169;
E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, "Exact analysis of Dodgson elections: Lewis
Carroll's 1876 voting system is complete for parallel access to NP", Journal of the ACM 44
(1997), 806-825, doi:10.1145/268999.269002 (arXiv:cs/9907036), Section 3 (the decision problem
DodgsonScore and its NP-completeness, due to Bartholdi, Tovey and Trick).
-/
module

public import CSLibExt.Complexity.NPComplete.DodgsonScoreDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# DODGSON SCORE belongs to NP

For an instance `(m, c, V, k)`, a certificate lists the switch positions for each voter in order.
The verifier checks that `c < m`, that the ballots are permutations of the `m` candidates and that
`k` is positive. It checks that each voter has one list of switches, each switch exchanges two
adjacent positions on the ballot and the total number of switches is at most `k`. It applies the
switches and checks, for each rival, that a strict majority ranks `c` ahead of that rival.
Without voters, this last condition holds for a valid candidate exactly when `m = 1`.

On a well-formed yes-instance, `exists_positions` bounds the number of switches by `m |V|` as
well as by `k`: if the given sequence is longer, move `c` to the front of every ballot instead.
There are `m |V|` entries in the ballots, and each switch position takes no more bits than `m`.
This gives a quadratic bound on the certificate length in the length of the encoded instance.
`mem_NP_of_polyRaw` turns the check on decoded data into a verifier on bit strings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DodgsonScore

open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

/-! ### Switches -/

private theorem switchAt_append (A B : List ℕ) (x y : ℕ) :
    switchAt (A ++ x :: y :: B) A.length = A ++ y :: x :: B := by
  have h₁ : (A ++ x :: y :: B).getD (A.length + 1) 0 = y := by
    simp [List.getD_eq_getElem?_getD]
  have h₂ : (A ++ x :: y :: B).getD A.length 0 = x := by
    simp [List.getD_eq_getElem?_getD]
  rw [switchAt, h₁, h₂]
  simp [List.set_append_right]

private theorem perm_switchAt {l : List ℕ} {p : ℕ} (hp : p + 1 < l.length) :
    (switchAt l p).Perm l := by
  have h₀ : p < l.length := by omega
  simpa [switchAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp,
    List.getElem?_eq_getElem h₀] using List.set_set_perm h₀ hp

/-- The switches at positions `|A| - 1, …, 1, 0` move the entry after `A` to the front. -/
private theorem foldl_switchAt_moveTop (A : List ℕ) (c : ℕ) (B : List ℕ) :
    (List.range A.length).reverse.foldl switchAt (A ++ c :: B) = c :: (A ++ B) := by
  induction A using List.reverseRecOn generalizing B with
  | nil => rfl
  | append_singleton A a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.reverse_append,
      List.reverse_singleton, List.singleton_append, List.foldl_cons, List.append_assoc,
      List.singleton_append, switchAt_append, ih]
    simp

/-! ### Switch sequences voter by voter -/

-- The positions of the switches of `S` in voter `v`'s list, in order.
private def positionsOf (S : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  (S.filter fun s => decide (s.1 = v)).map (·.2)

private theorem getD_applySwitch {V : List (List ℕ)} {s : ℕ × ℕ} (hs : s.1 < V.length)
    (v : ℕ) : (applySwitch V s).getD v [] =
      if s.1 = v then switchAt (V.getD v []) s.2 else V.getD v [] := by
  simp only [applySwitch, List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h
  · subst h
    simp [hs]
  · rfl

/-- The switches of `S` act on each voter's list separately. -/
private theorem foldl_applySwitch : ∀ (S : List (ℕ × ℕ)) (V : List (List ℕ)),
    (∀ s ∈ S, s.1 < V.length) →
      (S.foldl applySwitch V).length = V.length ∧
        ∀ v, (S.foldl applySwitch V).getD v [] = (positionsOf S v).foldl switchAt (V.getD v [])
  | [], V, _ => ⟨rfl, fun _ => rfl⟩
  | s :: S, V, hS => by
    have hs := hS s (List.mem_cons_self ..)
    have hlen : (applySwitch V s).length = V.length := by simp [applySwitch]
    obtain ⟨ih₁, ih₂⟩ := foldl_applySwitch S (applySwitch V s)
      (fun t ht => hlen ▸ hS t (List.mem_cons_of_mem _ ht))
    refine ⟨by rw [List.foldl_cons, ih₁, hlen], fun v => ?_⟩
    rw [List.foldl_cons, ih₂, getD_applySwitch hs]
    by_cases h : s.1 = v
    · simp [positionsOf, h]
    · simp [positionsOf, h]

private theorem positionsOf_append (S T : List (ℕ × ℕ)) (v : ℕ) :
    positionsOf (S ++ T) v = positionsOf S v ++ positionsOf T v := by
  simp [positionsOf]

-- The switch sequence that applies, in voter `v`'s list, the switches at the positions `P[v]`.
private def ofPositions (P : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range P.length).flatMap fun v => (P.getD v []).map fun p => (v, p)

private theorem positionsOf_ofPositions (P : List (List ℕ)) (v : ℕ) :
    positionsOf (ofPositions P) v = P.getD v [] := by
  suffices h : ∀ n ≤ P.length, positionsOf ((List.range n).flatMap fun u =>
      (P.getD u []).map fun p => (u, p)) v = if v < n then P.getD v [] else [] by
    rw [ofPositions, h _ le_rfl]
    split_ifs with hv
    · rfl
    · have : P[v]? = none := List.getElem?_eq_none (by omega)
      simp [List.getD_eq_getElem?_getD, this]
  intro n hn
  induction n with
  | zero => simp [positionsOf]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, positionsOf_append, ih (by omega)]
    by_cases h : n = v
    · subst h
      simp [positionsOf, List.filter_map, Function.comp_def]
    · have : positionsOf ((P.getD n []).map fun p => (n, p)) v = [] := by
        simp [positionsOf, List.filter_map, Function.comp_def, h]
      rw [List.flatMap_singleton, this, List.append_nil]
      split_ifs <;> first | rfl | omega

private theorem length_ofPositions (P : List (List ℕ)) :
    (ofPositions P).length = (P.map List.length).sum := by
  rw [ofPositions, List.length_flatMap]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h₁)]

private theorem sum_length_positionsOf : ∀ (S : List (ℕ × ℕ)) (n : ℕ), (∀ s ∈ S, s.1 < n) →
    ((List.range n).map fun v => (positionsOf S v).length).sum = S.length
  | [], n, _ => by simp [positionsOf]
  | s :: S, n, hS => by
    have ih := sum_length_positionsOf S n fun t ht => hS t (List.mem_cons_of_mem _ ht)
    have hs := hS s (List.mem_cons_self ..)
    have e : (fun v => (positionsOf (s :: S) v).length) =
        fun v => (if s.1 = v then 1 else 0) + (positionsOf S v).length := by
      funext v
      by_cases h : s.1 = v <;> simp [positionsOf, h, Nat.add_comm]
    have hone : ∀ k, ((List.range k).map fun v => if s.1 = v then 1 else 0).sum =
        if s.1 < k then 1 else 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [List.range_succ, List.map_append, List.sum_append, ihk]
        by_cases h₁ : s.1 < k
        · simp [h₁, show s.1 < k + 1 by omega, show s.1 ≠ k by omega]
        · by_cases h₂ : s.1 = k
          · simp [h₂]
          · simp [h₁, h₂, show ¬ s.1 < k + 1 by omega]
    rw [e, List.sum_map_add, ih, List.length_cons, Nat.add_comm, hone]
    simp [hs]

/-! ### Condorcet winners of profiles of permutations -/

private theorem perm_range_iff {m : ℕ} {l : List ℕ} :
    l.Perm (List.range m) ↔ l.length = m ∧ (∀ a ∈ l, a < m) ∧ l.Nodup := by
  constructor
  · intro h
    refine ⟨by simpa using h.length_eq, fun a ha => List.mem_range.mp (h.subset ha),
      h.nodup_iff.mpr List.nodup_range⟩
  · rintro ⟨hl, ha, hn⟩
    exact (hn.subperm fun a h => List.mem_range.mpr (ha a h)).perm_of_length_le (by simp [hl])

private theorem perm_foldl_switchAt {m : ℕ} : ∀ {l : List ℕ} (P : List ℕ),
    l.Perm (List.range m) → (∀ p ∈ P, p + 1 < m) → (P.foldl switchAt l).Perm (List.range m)
  | _, [], hl, _ => hl
  | l, p :: P, hl, hP => by
    have hp := hP p (List.mem_cons_self ..)
    have hlen : l.length = m := by simpa using hl.length_eq
    exact perm_foldl_switchAt P ((perm_switchAt (by omega)).trans hl)
      fun q hq => hP q (List.mem_cons_of_mem _ hq)

/-- A profile of permutations of the candidates has `c` as Condorcet winner exactly when, for every
other candidate `d`, more than half of the voters rank `c` before `d`. -/
private theorem isCondorcetWinner_iff {m c : ℕ} {F : List (List ℕ)}
    (hF : ∀ l ∈ F, l.Perm (List.range m)) (hc : c < m) :
    IsCondorcetWinner m F c ↔
      ∀ d < m, d ≠ c → F.length < 2 * F.countP fun l => decide (l.idxOf c < l.idxOf d) := by
  have hmem : ∀ (v : Fin F.length) (a : Fin m), a.1 ∈ F.get v := fun v a =>
    (hF _ (List.get_mem F v)).mem_iff.mpr (List.mem_range.mpr a.2)
  have hcard : ∀ (R : Profile (Fin m) (Fin F.length))
      (_ : ∀ v a b, (R v).lt a b ↔ (F.get v).idxOf a.1 < (F.get v).idxOf b.1) (a d : Fin m),
      (supporters R a d).card = F.countP fun l => decide (l.idxOf a.1 < l.idxOf d.1) := by
    intro R hR a d
    have hc := List.countP_ofFn F.get fun l => decide (l.idxOf a.1 < l.idxOf d.1)
    rw [List.ofFn_get] at hc
    rw [hc]
    congr 1
    ext v
    simp [supporters, hR]
  constructor
  · rintro ⟨R, hR, hwin⟩ d hd hdc
    have h := hwin ⟨c, hc⟩ ⟨d, hd⟩ rfl fun e => hdc (congrArg Fin.val e)
    unfold MajorityPrefers at h
    rwa [Fintype.card_fin, hcard R hR] at h
  · intro h
    refine ⟨fun v => MathlibExt.Order.StrictTotalOrder.mk
      (fun a b => (F.get v).idxOf a.1 < (F.get v).idxOf b.1) (fun _ => Nat.lt_irrefl _)
      (fun h₁ h₂ => Nat.lt_trans h₁ h₂) (fun {a b} hab => ?_), fun _ _ _ => Iff.rfl, ?_⟩
    · have hne : (F.get v).idxOf a.1 ≠ (F.get v).idxOf b.1 := fun e =>
        hab (Fin.ext ((List.idxOf_inj (hmem v a)).mp e))
      omega
    · intro a d ha hda
      unfold MajorityPrefers
      rw [Fintype.card_fin, hcard _ (fun _ _ _ => Iff.rfl), ha]
      exact h d.1 d.2 fun e => hda (Fin.ext (e.trans ha.symm))

private theorem eq_of_getD {α : Type} {l₁ l₂ : List α} (d : α) (h : l₁.length = l₂.length)
    (h' : ∀ q < l₁.length, l₁.getD q d = l₂.getD q d) : l₁ = l₂ := by
  apply List.ext_getElem h
  intro q h₁ h₂
  have := h' q h₁
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂]
    using this

/-! ### Checking the switch positions -/

-- The final list of each voter after the switches at the positions `P`.
private def finals (V P : List (List ℕ)) : List (List ℕ) :=
  (V.zip P).map fun q => q.2.foldl switchAt q.1

-- Enumerate the candidates from a ballot, not from the binary number `m`.
private def condorcetOk (m c : ℕ) (F : List (List ℕ)) : Bool :=
  if F = [] then decide (m = 1) else
    (F.headD []).all fun d => decide (d = c) ||
      decide (F.length < 2 * F.countP fun l => decide (l.idxOf c < l.idxOf d))

private theorem condorcetOk_iff {m c : ℕ} {F : List (List ℕ)}
    (hF : ∀ l ∈ F, l.Perm (List.range m)) (hc : c < m) :
    condorcetOk m c F = true ↔ IsCondorcetWinner m F c := by
  rw [isCondorcetWinner_iff hF hc]
  cases F with
  | nil =>
    simp only [condorcetOk, ↓reduceIte, decide_eq_true_eq]
    constructor
    · intro hm d hd hdc
      omega
    · intro h
      by_contra hm
      have := h (if c = 0 then 1 else 0) (by split_ifs <;> omega) (by split_ifs <;> omega)
      simp at this
  | cons l F =>
    have hl := hF l (List.mem_cons_self ..)
    simp only [condorcetOk, reduceCtorEq, ↓reduceIte, List.headD_cons, List.all_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, hl.mem_iff, List.mem_range, or_iff_not_imp_left]

private def check (i : DodgsonScoreInstance) (P : List (List ℕ)) : Bool :=
  let m := i.1
  let c := i.2.1
  let V := i.2.2.1
  let k := i.2.2.2
  decide (c < m) &&
    (V.all fun l => decide (l.length = m) && l.all (fun a => decide (a < m)) && decide l.Nodup) &&
    decide (0 < k) && decide (P.length = V.length) &&
    (P.all fun ps => ps.all fun p => decide (p + 1 < m)) &&
    decide (P.flatten.length ≤ k) && condorcetOk m c (finals V P)

private theorem check_iff {i : DodgsonScoreInstance} {P : List (List ℕ)} :
    check i P = true ↔ WellFormed i ∧ P.length = i.2.2.1.length ∧
      (∀ ps ∈ P, ∀ p ∈ ps, p + 1 < i.1) ∧ (P.map List.length).sum ≤ i.2.2.2 ∧
      IsCondorcetWinner i.1 (finals i.2.2.1 P) i.2.1 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_flatten,
    WellFormed, and_assoc, ← perm_range_iff, and_congr_right_iff]
  intro hc hperm _ _ hpos _
  apply condorcetOk_iff _ hc
  intro l hl
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hl
  exact perm_foldl_switchAt _ (hperm _ (List.of_mem_zip hq).1) (hpos _ (List.of_mem_zip hq).2)

private theorem check_sound {i : DodgsonScoreInstance} {P : List (List ℕ)}
    (h : check i P = true) : WellFormed i ∧ DodgsonScoreFeasible i := by
  obtain ⟨hw, hP, hpos, hsum, hwin⟩ := check_iff.mp h
  have hS : ∀ s ∈ ofPositions P, s.1 < i.2.2.1.length ∧ s.2 + 1 < i.1 := by
    intro s hs
    obtain ⟨v, hv, hs⟩ := List.mem_flatMap.mp hs
    rw [List.mem_range] at hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    rw [List.getD_eq_getElem _ _ hv] at hp
    exact ⟨hP ▸ hv, hpos _ (List.getElem_mem hv) p hp⟩
  refine ⟨hw, ofPositions P, by rwa [length_ofPositions], hS, ?_⟩
  have hfold := foldl_applySwitch (ofPositions P) i.2.2.1 fun s hs => (hS s hs).1
  convert hwin using 1
  refine eq_of_getD [] (by simp [finals, hfold.1, hP]) fun v hv => ?_
  rw [hfold.1] at hv
  rw [hfold.2, positionsOf_ofPositions]
  simp [finals, List.getD_eq_getElem?_getD, hv, show v < P.length by omega]

/-! ### Completeness -/

/-- Switches making `c` a Condorcet winner can be taken voter by voter, at most `k` and at most
`m |V|` in all: the switches themselves when they are at most `m |V|`, and otherwise those moving
`c` to the top of every voter's list. -/
private theorem exists_positions {i : DodgsonScoreInstance} (hw : WellFormed i)
    (hf : DodgsonScoreFeasible i) :
    ∃ P : List (List ℕ), P.length = i.2.2.1.length ∧ (∀ ps ∈ P, ∀ p ∈ ps, p + 1 < i.1) ∧
      (P.map List.length).sum ≤ i.2.2.2 ∧ (P.map List.length).sum ≤ i.1 * i.2.2.1.length ∧
        IsCondorcetWinner i.1 (finals i.2.2.1 P) i.2.1 := by
  obtain ⟨m, c, V, k⟩ := i
  obtain ⟨hc, hperm, hk⟩ := hw
  obtain ⟨S, hSk, hSv, hwin⟩ := hf
  dsimp only at hc hperm hk hSk hSv hwin ⊢
  by_cases hsmall : S.length ≤ m * V.length
  · have hsum : (((List.range V.length).map (positionsOf S)).map List.length).sum = S.length := by
      rw [List.map_map]
      exact sum_length_positionsOf S _ fun t ht => (hSv t ht).1
    refine ⟨(List.range V.length).map (positionsOf S), by simp, ?_, by omega, by omega, ?_⟩
    · intro ps hps p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hps
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      exact (hSv t (List.mem_filter.mp ht).1).2
    · have hfold := foldl_applySwitch S V fun t ht => (hSv t ht).1
      convert hwin using 1
      refine eq_of_getD [] (by simp [finals, hfold.1]) fun v hv => ?_
      simp only [finals, List.length_map, List.length_zip, List.length_range, Nat.min_self]
        at hv
      rw [hfold.2 v]
      simp [finals, List.getD_eq_getElem?_getD, hv]
  · -- move `c` to the top of every voter's list
    replace hsmall : m * V.length < S.length := Nat.lt_of_not_le hsmall
    have hV : 0 < V.length := by
      obtain ⟨t, ht⟩ : ∃ t, t ∈ S := List.exists_mem_of_length_pos (by omega)
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hSv t ht).1
    have hcl : ∀ l ∈ V, l.idxOf c < m := fun l hl => by
      have := List.idxOf_lt_length_iff.mpr ((hperm l hl).mem_iff.mpr (List.mem_range.mpr hc))
      simpa [(hperm l hl).length_eq] using this
    have hsumP : ((V.map fun l => (List.range (l.idxOf c)).reverse).map List.length).sum ≤
        m * V.length := by
      have key : ∀ W : List (List ℕ), (∀ l ∈ W, l.idxOf c < m) →
          ((W.map fun l => (List.range (l.idxOf c)).reverse).map List.length).sum ≤
            m * W.length := by
        intro W hW
        induction W with
        | nil => simp
        | cons l W ih =>
          have h₁ := hW l (List.mem_cons_self ..)
          have h₂ := ih fun l' hl' => hW l' (List.mem_cons_of_mem _ hl')
          simp only [List.map_cons, List.sum_cons, List.length_reverse, List.length_range,
            List.length_cons, Nat.mul_succ] at h₂ ⊢
          omega
      exact key V hcl
    refine ⟨V.map fun l => (List.range (l.idxOf c)).reverse, by simp, ?_, ?_, hsumP, ?_⟩
    · intro ps hps p hp
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hps
      have := List.mem_range.mp (List.mem_reverse.mp hp)
      have := hcl l hl
      omega
    · omega
    · -- every final list starts with `c`
      have hmove : ∀ l : List ℕ, c ∈ l → (List.range (l.idxOf c)).reverse.foldl switchAt l =
          c :: (l.take (l.idxOf c) ++ l.drop (l.idxOf c + 1)) := by
        intro l hcl
        have hcl' := List.idxOf_lt_length_iff.mpr hcl
        have hsplit : l.take (l.idxOf c) ++ c :: l.drop (l.idxOf c + 1) = l := by
          conv_rhs => rw [← List.take_append_drop (l.idxOf c) l]
          rw [List.drop_eq_getElem_cons hcl', List.getElem_idxOf hcl']
        have hlen : (l.take (l.idxOf c)).length = l.idxOf c := by
          rw [List.length_take]
          omega
        generalize l.take (l.idxOf c) = A at hsplit hlen ⊢
        generalize l.drop (l.idxOf c + 1) = B at hsplit ⊢
        generalize l.idxOf c = j at hlen ⊢
        subst hsplit hlen
        exact foldl_switchAt_moveTop A c B
      have hmap : ∀ (W : List (List ℕ)) (g : List ℕ → List ℕ),
          finals W (W.map g) = W.map fun l => (g l).foldl switchAt l := by
        intro W g
        induction W with
        | nil => rfl
        | cons l W ih => simpa [finals] using ih
      have hfin : finals V (V.map fun l => (List.range (l.idxOf c)).reverse) =
          V.map fun l => c :: (l.take (l.idxOf c) ++ l.drop (l.idxOf c + 1)) := by
        rw [hmap]
        exact List.map_congr_left fun l hl =>
          hmove l ((hperm l hl).mem_iff.mpr (List.mem_range.mpr hc))
      rw [hfin]
      have hF : ∀ l ∈ V.map fun l => c :: (l.take (l.idxOf c) ++ l.drop (l.idxOf c + 1)),
          l.Perm (List.range m) := by
        intro l' hl'
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
        have hcl' := List.idxOf_lt_length_iff.mpr
          ((hperm l hl).mem_iff.mpr (List.mem_range.mpr hc))
        refine List.perm_middle.symm.trans ?_
        have hsplit : l.take (l.idxOf c) ++ c :: l.drop (l.idxOf c + 1) = l := by
          conv_rhs => rw [← List.take_append_drop (l.idxOf c) l]
          rw [List.drop_eq_getElem_cons hcl', List.getElem_idxOf hcl']
        rw [hsplit]
        exact hperm l hl
      rw [isCondorcetWinner_iff hF hc]
      intro d hd hdc
      have hall : (V.map fun l => c :: (l.take (l.idxOf c) ++ l.drop (l.idxOf c + 1))).countP
          (fun l => decide (l.idxOf c < l.idxOf d)) = V.length := by
        rw [List.countP_eq_length.mpr, List.length_map]
        intro l' hl'
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl'
        simp [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hdc)]
      rw [hall, List.length_map]
      omega

/-! ### Polynomial time on decoded data -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

-- Even an out-of-range switch cannot increase the encoding length: at the last
-- position it writes zero, and beyond the list it changes nothing.
private theorem length_encode_switchAt (l : List ℕ) (p : ℕ) :
    (bitEncode (switchAt l p)).length ≤ (bitEncode l).length := by
  induction l generalizing p with
  | nil => simp [switchAt]
  | cons a l ih =>
    cases p with
    | zero =>
      cases l with
      | nil =>
        change (bitEncode [0]).length ≤ (bitEncode [a]).length
        simp [PolyRaw.encode_cons, length_delimit]
      | cons b l =>
        change (bitEncode (b :: a :: l)).length ≤ (bitEncode (a :: b :: l)).length
        simp only [PolyRaw.encode_cons, List.length_append]
        omega
    | succ p =>
      have e : switchAt (a :: l) (p + 1) = a :: switchAt l p := by simp [switchAt]
      rw [e, PolyRaw.encode_cons, PolyRaw.encode_cons, List.length_append, List.length_append]
      exact Nat.add_le_add_left (ih p) _

private theorem polyFoldSwitchAt :
    PolyRaw (fun q : List ℕ × List ℕ => q.2.foldl switchAt q.1) := by
  have hset (l : List ℕ) (j x : ℕ) : l.set j x =
      if j < l.length then l.take j ++ x :: l.drop (j + 1) else l := by
    split
    · exact List.set_eq_take_cons_drop _ ‹_›
    · exact List.set_eq_of_length_le (by omega)
  have hs : PolyRaw (fun q : List ℕ × ℕ => switchAt q.1 q.2) := by
    simp only [switchAt, hset]
    fun_prop
  refine PolyRaw.foldl hs Polynomial.X fun l ps => ?_
  rw [Polynomial.eval_X]
  refine le_trans ?_ (PolyRaw.length_encode_fst_le (l, ps))
  change (bitEncode (ps.foldl switchAt l)).length ≤ (bitEncode l).length
  induction ps generalizing l with
  | nil => exact le_rfl
  | cons p ps ih => exact (ih _).trans (length_encode_switchAt l p)

private theorem polyFinals {α : Type} [enc : BitstringEncoding α] {V P : α → List (List ℕ)}
    (hV : PolyRaw V) (hP : PolyRaw P) : PolyRaw (fun a => finals (V a) (P a)) :=
  PolyRaw.listMap (f := fun _ (q : List ℕ × List ℕ) => q.2.foldl switchAt q.1)
    ((hV.pair hP).comp PolyRaw.zip) (PolyRaw.snd.comp polyFoldSwitchAt)

attribute [local fun_prop] PolyRaw.le polyFinals

private theorem polyCheck :
    PolyRaw (fun z : DodgsonScoreInstance × List (List ℕ) => check z.1 z.2) := by
  simp only [check, condorcetOk, ← List.dedup_eq_self, List.countP_eq_length_filter]
  fun_prop

/-! ### The certificate is short -/

private theorem length_positions {i : DodgsonScoreInstance} (hw : WellFormed i)
    {P : List (List ℕ)} (hP : P.length = i.2.2.1.length)
    (hpos : ∀ ps ∈ P, ∀ p ∈ ps, p + 1 < i.1)
    (hsum : (P.map List.length).sum ≤ i.1 * i.2.2.1.length) :
    (bitEncode P).length ≤ 2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) +
      (bitEncode i).length := by
  set n := (bitEncode i).length
  have hV : (bitEncode i.2.2.1).length ≤ n :=
    (PolyRaw.length_encode_fst_le i.2.2).trans ((PolyRaw.length_encode_snd_le i.2).trans
      (PolyRaw.length_encode_snd_le i))
  -- Flattening drops just the outer layer of delimiters.
  have hlen (L : List (List ℕ)) :
      (bitEncode L).length = 2 * (bitEncode L.flatten).length + L.length := by
    induction L with
    | nil => rfl
    | cons l L ih =>
      rw [PolyRaw.encode_cons, List.length_append, length_delimit, List.flatten_cons,
        PolyRaw.encode_append, List.length_append, List.length_cons, ih]
      omega
  have hflat : P.flatten.length ≤ n := by
    have he : i.2.2.1.map List.length = i.2.2.1.map (fun _ => i.1) :=
      List.map_congr_left fun l hl => by simpa using (hw.2.1 l hl).length_eq
    have h := PolyRaw.length_le_encode_list i.2.2.1.flatten
    rw [List.length_flatten, he, List.map_const', List.sum_replicate_nat, Nat.mul_comm] at h
    rw [hlen] at hV
    rw [List.length_flatten]
    omega
  have henc := PolyRaw.length_encode_list_le P.flatten n fun p hp => by
    obtain ⟨ps, hps, hp⟩ := List.mem_flatten.mp hp
    have := hpos ps hps p hp
    exact (PolyRaw.length_encode_nat_mono (show p ≤ i.1 by omega)).trans
      (PolyRaw.length_encode_fst_le i)
  rw [hlen]
  exact Nat.add_le_add (Nat.mul_le_mul_left 2 (henc.trans (Nat.mul_le_mul_right _ hflat)))
    (hP ▸ (PolyRaw.length_le_encode_list i.2.2.1).trans hV)

/-- **DODGSON SCORE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem dodgsonScore_mem_NP :
    dodgsonScoreDec ∈ Cslib.Complexity.NP := by
  have hcan := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hdec := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ DodgsonScoreFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod hcan polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hdec polyDecodable_nat)))
    hcan hdec ?_ polyCheck (fun _ _ => check_sound)
    (Polynomial.C 2 * (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) + Polynomial.X) ?_
  · intro x
    cases hx : bitDecode (α := DodgsonScoreInstance) x <;> simp [dodgsonScoreDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨P, hP, hpos, hsk, hsum, hwin⟩ := exists_positions hw hf
    refine ⟨P, check_iff.mpr ⟨hw, hP, hpos, hsk, hwin⟩, ?_⟩
    simpa using length_positions hw hP hpos hsum

end MetaMathlibExt.Complexity.NPComplete.DodgsonScore
