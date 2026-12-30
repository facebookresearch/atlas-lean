/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.CalculationSolitaireDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.LucasPrimality

/-!
# GENERALIZED CALCULATION SOLITAIRE belongs to NP

The theorem `calculationSolitaire_mem_NP` uses a certificate containing a winning play and
a Lucas primality certificate for the number of ranks. The number of tableau cards plus twice
the number of stock cards strictly decreases at every move, bounding the length of a play.
Conservation of rank multiplicities lets the verifier check the deck at the final position.
The primality check uses prime factorizations and modular exponentiation by repeated squaring.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CalculationSolitaire

private def work (c : Position) : ℕ :=
  c.2.1.flatten.length + 2 * c.2.2.length

private theorem flatten_set_length {ps : List (List ℕ)} {j : ℕ} {p : List ℕ}
    (h : ps[j]? = some p) (q : List ℕ) :
    (ps.set j q).flatten.length + p.length = ps.flatten.length + q.length := by
  induction ps generalizing j with
  | nil => simp at h
  | cons a ps ih =>
    cases j with
    | zero =>
      simp at h
      subst a
      simp [Nat.add_left_comm, Nat.add_comm]
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp only [List.set_cons_succ, List.flatten_cons, List.length_append]
      omega

private theorem step_work {k : ℕ} {c d : Position} (h : Step k c d) :
    work d < work c := by
  rcases h with ⟨x, tail, j, a, hs, _, _, _, rfl⟩ |
    ⟨x, tail, j, p, hs, hp, rfl⟩ |
    ⟨x, p, j, f, a, hp, _, _, _, rfl⟩
  · simp [work, hs]
  · have := flatten_set_length hp (x :: p)
    simp [work, hs] at ⊢ this
    omega
  · have := flatten_set_length hp p
    simp [work] at ⊢ this
    omega

private theorem card_mod {k i t : ℕ} (hi : 0 < i) (ht : 0 < t) :
    card k i t ≡ i * t [MOD k] := by
  unfold card
  have h := (Nat.mod_modEq (i * t - 1) k).add_right 1
  rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hi.ne' ht.ne'))] at h

private theorem card_inj {k i t u : ℕ} (hk : k.Prime) (hi : 0 < i) (hik : i < k)
    (ht : 0 < t) (htk : t ≤ k) (hu : 0 < u) (huk : u ≤ k)
    (h : card k i t = card k i u) : t = u := by
  have hm := (card_mod (k := k) hi ht).symm.trans (h ▸ card_mod hi hu)
  have htu := Nat.ModEq.cancel_left_of_coprime (Nat.coprime_of_lt_prime hi.ne' hik hk) hm
  change t % k = u % k at htu
  rcases htk.eq_or_lt with rfl | ht' <;> rcases huk.eq_or_lt with rfl | hu'
  · rfl
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hu'] at htu
    omega
  · rw [Nat.mod_eq_of_lt ht', Nat.mod_self] at htu
    omega
  · rwa [Nat.mod_eq_of_lt ht', Nat.mod_eq_of_lt hu'] at htu

private theorem card_le {k i t : ℕ} (hk : 0 < k) : card k i t ≤ k := by
  unfold card
  exact Nat.mod_lt _ hk

private theorem card_rank_exists {k i r : ℕ} (hk : k.Prime) (hi : 0 < i) (hik : i < k)
    (hr : 0 < r) (hrk : r ≤ k) : ∃ t, 0 < t ∧ t ≤ k ∧ card k i t = r := by
  let f : Fin k → Fin k := fun j => ⟨card k i (j + 1) - 1, by
    have := card_le (i := i) (t := j + 1) hk.pos
    omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hab := congrArg Fin.val hab
    change card k i (a + 1) - 1 = card k i (b + 1) - 1 at hab
    have ha : 0 < card k i (a + 1) := Nat.succ_pos _
    have hb : 0 < card k i (b + 1) := Nat.succ_pos _
    have := card_inj hk hi hik (t := a + 1) (u := b + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    exact Fin.ext (by omega)
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hf) ⟨r - 1, by omega⟩
  have hh := congrArg Fin.val hj
  change card k i (j + 1) - 1 = r - 1 at hh
  have hp : 0 < card k i (j + 1) := Nat.succ_pos _
  exact ⟨j + 1, by omega, by omega, by omega⟩

private def holdsRank (k i r h : ℕ) : Bool :=
  (List.range' 1 h).any fun t => card k i t == r

private theorem holdsRank_iff {k i r h : ℕ} :
    holdsRank k i r h = true ↔ ∃ t, 0 < t ∧ t ≤ h ∧ card k i t = r := by
  simp only [holdsRank, List.any_eq_true, List.mem_range'_1, beq_iff_eq]
  exact exists_congr fun t => by omega

private def held (k r : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | i, h :: hs => (if holdsRank k i r h then 1 else 0) + held k r (i + 1) hs

private theorem held_eq (k r i : ℕ) (fs : List ℕ) :
    held k r (i + 1) fs =
      ((List.range fs.length).filter fun j => holdsRank k (i + j + 1) r (fs.getD j 0)).length :=
  by
    induction fs generalizing i with
    | nil => simp [held]
    | cons h fs ih =>
      rw [List.length_cons, List.range_succ_eq_map]
      simp only [List.filter_cons, List.getD_cons_zero, Nat.add_zero, List.filter_map,
        held, ih]
      have he : (fun j => holdsRank k (i + j + 1) r ((h :: fs).getD j 0)) ∘ Nat.succ =
          fun j => holdsRank k (i + 1 + j + 1) r (fs.getD j 0) := by
        funext j
        simp only [Function.comp_apply, Nat.succ_eq_add_one, List.getD_cons_succ]
        congr 1
        omega
      rw [he]
      split <;> simp [*, Nat.add_comm]

private theorem held_set {k r i j h : ℕ} {fs : List ℕ} (hk : k.Prime) (hi : 0 < i)
    (hf : i + fs.length ≤ k) (hj : fs[j]? = some h) (hh : h < k) :
    held k r i (fs.set j (h + 1)) =
      held k r i fs + (if card k (i + j) (h + 1) = r then 1 else 0) := by
  induction fs generalizing i j with
  | nil => simp at hj
  | cons a fs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst a
      have hik : i < k := by simp at hf; omega
      simp only [List.set_cons_zero, held, Nat.add_zero]
      by_cases hr : card k i (h + 1) = r
      · have hnew : holdsRank k i r (h + 1) = true :=
          holdsRank_iff.mpr ⟨h + 1, by omega, le_rfl, hr⟩
        have hold : holdsRank k i r h = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          obtain ⟨t, htp, hth, htr⟩ := holdsRank_iff.mp ht
          have := card_inj hk hi hik htp (hth.trans hh.le) (by omega) (by omega) (htr.trans hr.symm)
          omega
        simp [hr, hnew, hold, Nat.add_comm]
      · have he : holdsRank k i r (h + 1) = holdsRank k i r h := by
          apply Bool.eq_iff_iff.mpr
          rw [holdsRank_iff, holdsRank_iff]
          constructor
          · rintro ⟨t, ht, hle, ht'⟩
            have hne : t ≠ h + 1 := fun he => hr (he ▸ ht')
            exact ⟨t, ht, by omega, ht'⟩
          · rintro ⟨t, ht, hle, ht'⟩
            exact ⟨t, ht, by omega, ht'⟩
        simp [he, hr]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      have hnext := ih (i := i + 1) (by omega) (by simp at hf; omega) hj
      have hidx : i + (j + 1) = i + 1 + j := by omega
      simp only [List.set_cons_succ, held, hidx, hnext, Nat.add_assoc]

private theorem flatten_set_count {ps : List (List ℕ)} {j : ℕ} {p : List ℕ}
    (h : ps[j]? = some p) (q : List ℕ) (r : ℕ) :
    (ps.set j q).flatten.count r + p.count r = ps.flatten.count r + q.count r := by
  induction ps generalizing j with
  | nil => simp at h
  | cons a ps ih =>
    cases j with
    | zero =>
      simp at h
      subst a
      simp [List.count_append, Nat.add_left_comm, Nat.add_comm]
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp only [List.set_cons_succ, List.flatten_cons, List.count_append]
      omega

private def deckCount (k r : ℕ) (c : Position) : ℕ :=
  held k r 1 c.1 + c.2.1.flatten.count r + c.2.2.count r

private theorem step_deckCount {k r : ℕ} {c d : Position} (hk : k.Prime)
    (hf : c.1.length < k) (h : Step k c d) : deckCount k r d = deckCount k r c := by
  rcases h with ⟨x, tail, j, a, hs, hj, hh, hx, rfl⟩ |
    ⟨x, tail, j, p, hs, hp, rfl⟩ |
    ⟨x, p, j, f, a, hp, hj, hh, hx, rfl⟩
  · have he := held_set (r := r) hk (i := 1) (by decide) (by omega) hj hh
    rw [Nat.add_comm 1 j, ← hx] at he
    simp only [deckCount, hs, List.count_cons, beq_iff_eq, he]
    by_cases hxr : x = r <;> simp [hxr]
    omega
  · have he := flatten_set_count hp (x :: p) r
    simp only [deckCount, hs, List.count_cons] at ⊢ he
    omega
  · have he := held_set (r := r) hk (i := 1) (by decide) (by omega) hj hh
    rw [Nat.add_comm 1 f, ← hx] at he
    have hp' := flatten_set_count hp p r
    simp only [deckCount, he, List.count_cons, beq_iff_eq] at ⊢ hp'
    omega

private theorem step_lengths {k : ℕ} {c d : Position} (h : Step k c d) :
    d.1.length = c.1.length ∧ d.2.1.length = c.2.1.length := by
  rcases h with ⟨x, tail, j, a, hs, hj, hh, hx, rfl⟩ |
    ⟨x, tail, j, p, hs, hp, rfl⟩ |
    ⟨x, p, j, f, a, hp, hj, hh, hx, rfl⟩ <;> simp

private theorem step_sizes {k : ℕ} {c d : Position} (h : Step k c d)
    (hc : ∀ a ∈ c.1, 1 ≤ a ∧ a ≤ k) : ∀ a ∈ d.1, 1 ≤ a ∧ a ≤ k := by
  have change_size {j a : ℕ} (ha : a < k) :
      ∀ b ∈ c.1.set j (a + 1), 1 ≤ b ∧ b ≤ k := by
    intro b hb
    rcases List.mem_or_eq_of_mem_set hb with h | h
    · exact hc _ h
    · subst b
      omega
  rcases h with ⟨x, tail, j, a, hs, hj, hh, hx, rfl⟩ |
    ⟨x, tail, j, p, hs, hp, rfl⟩ |
    ⟨x, p, j, f, a, hp, hj, hh, hx, rfl⟩
  · exact change_size hh
  · exact hc
  · exact change_size hh

private theorem play_invariants {k : ℕ} {c d : Position}
    (h : Relation.ReflTransGen (Step k) c d) (hk : k.Prime) (hf : c.1.length < k)
    (hc : ∀ a ∈ c.1, 1 ≤ a ∧ a ≤ k) :
    d.1.length = c.1.length ∧ d.2.1.length = c.2.1.length ∧
      (∀ a ∈ d.1, 1 ≤ a ∧ a ≤ k) ∧ ∀ r, deckCount k r d = deckCount k r c := by
  induction h with
  | refl => exact ⟨rfl, rfl, hc, fun _ => rfl⟩
  | @tail e d _ hed ih =>
    obtain ⟨h₁, h₂, h₃, h₄⟩ := ih
    exact ⟨(step_lengths hed).1.trans h₁, (step_lengths hed).2.trans h₂, step_sizes hed h₃,
      fun r => (step_deckCount hk (h₁ ▸ hf) hed).trans (h₄ r)⟩

private theorem held_full {k r i n : ℕ} (hk : k.Prime) (hi : 0 < i) (hn : i + n ≤ k)
    (hr : 0 < r) (hrk : r ≤ k) :
    held k r i (List.replicate n k) = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨t, htp, htk, htr⟩ := card_rank_exists hk hi (by omega) hr hrk
    simp [List.replicate_succ, held, holdsRank_iff.mpr ⟨t, htp, htk, htr⟩,
      ih (i := i + 1) (by omega) (by omega), Nat.add_comm]

private theorem card_at_end {k i : ℕ} (hk : 0 < k) (hi : 0 < i) : card k i k = k := by
  have hm := (card_mod (k := k) hi hk).trans (show i * k ≡ 0 [MOD k] by
    simp [Nat.ModEq])
  change card k i k % k = 0 % k at hm
  have hc := card_le (i := i) (t := k) hk
  rcases hc.eq_or_lt with h | h
  · exact h
  · rw [Nat.mod_eq_of_lt h, Nat.zero_mod] at hm
    unfold card at hm
    omega

private theorem held_eq_length {k i : ℕ} {fs : List ℕ} (hk : k.Prime)
    (hi : 0 < i) (hn : i + fs.length ≤ k) (hf : ∀ a ∈ fs, a ≤ k) :
    held k k i fs = fs.length → fs = List.replicate fs.length k := by
  induction fs generalizing i with
  | nil => simp
  | cons a fs ih =>
    have aux : ∀ (j : ℕ) (xs : List ℕ), held k k j xs ≤ xs.length := by
      intro j xs
      induction xs generalizing j with
      | nil => rfl
      | cons b xs ih =>
        simp only [held, List.length_cons]
        have := ih (j + 1)
        split <;> omega
    intro h
    have hmax := aux (i + 1) fs
    have ht : holdsRank k i k a = true := by
      cases hb : holdsRank k i k a
      · simp [held, hb] at h; omega
      · rfl
    obtain ⟨t, htp, hta, ht⟩ := holdsRank_iff.mp ht
    have hak := hf a (by simp)
    have htk := card_inj hk hi (by simp at hn; omega) htp (hta.trans hak) hk.pos le_rfl
      (ht.trans (card_at_end hk.pos hi).symm)
    have ha : a = k := by omega
    have hr : held k k (i + 1) fs = fs.length := by simp [held, ‹_ = true›] at h; omega
    rw [List.length_cons, List.replicate_succ, ha,
      ← ih (i := i + 1) (by omega) (by simp at hn; omega) (fun b hb => hf b (by simp [hb])) hr]

private def BasicPosition (i : CalculationSolitaireInstance) : Prop :=
  i.1.Prime ∧ 0 < i.2.1.length ∧ i.2.1.length < i.1 ∧
    (∀ h ∈ i.2.1, 1 ≤ h ∧ h ≤ i.1) ∧ i.2.2.1.length = i.2.1.length ∧
    (∀ x ∈ i.2.2.1.flatten ++ i.2.2.2, 1 ≤ x ∧ x ≤ i.1)

private theorem flatten_empty_piles (n : ℕ) : (List.replicate n ([] : List ℕ)).flatten = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem playable_iff (i : CalculationSolitaireInstance) :
    WellFormed i ∧ CalculationSolitaireFeasible i ↔
      BasicPosition i ∧ Relation.ReflTransGen (Step i.1) i.2
        (List.replicate i.2.1.length i.1, List.replicate i.2.2.1.length [], []) := by
  have count_eq (r : ℕ) : deckCount i.1 r i.2 =
      onFoundations i r + (i.2.2.1.flatten ++ i.2.2.2).count r := by
    simp [deckCount, onFoundations, held_eq i.1 r 0, holdsRank, List.count_append, Nat.add_assoc]
  constructor
  · rintro ⟨⟨hp, hs, hsk, hf, hl, hz, hc⟩, f, hplay⟩
    refine ⟨⟨hp, hs, hsk, hf, hl, hz⟩, ?_⟩
    obtain ⟨h₁, _, h₃, h₄⟩ := play_invariants hplay hp hsk hf
    dsimp only at h₁ h₃
    have hcount := h₄ i.1
    rw [count_eq, hc _ hp.pos le_rfl] at hcount
    have he : held i.1 i.1 1 f = f.length := by
      simpa [deckCount, flatten_empty_piles, h₁] using hcount
    have hf' := held_eq_length hp (i := 1) (by decide) (by omega)
      (fun a ha => (h₃ a ha).2) he
    rwa [hf', h₁] at hplay
  · rintro ⟨⟨hp, hs, hsk, hf, hl, hz⟩, hplay⟩
    refine ⟨⟨hp, hs, hsk, hf, hl, hz, ?_⟩, _, hplay⟩
    intro r hr hrk
    rw [← count_eq, ← (play_invariants hplay hp hsk hf).2.2.2 r]
    simpa [deckCount, flatten_empty_piles] using
      held_full hp (i := 1) (by decide) (by omega) (by omega) hrk

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)

attribute [local fun_prop] PolyRaw.le BinaryNatGcd.mod2

-- Enumerate the possible foundation and tableau indices together with their current entries.
private def moveCheck (k : ℕ) (c d : Position) : Bool :=
  let x := c.2.2.headD 0
  let rest := c.2.2.tail
  decide ((∃ f ∈ c.1.zipIdx, c.2.2 = x :: rest ∧ f.1 < k ∧ x = card k (f.2 + 1) (f.1 + 1) ∧
      d = (c.1.set f.2 (f.1 + 1), c.2.1, rest)) ∨
    (∃ t ∈ c.2.1.zipIdx, c.2.2 = x :: rest ∧
      d = (c.1, c.2.1.set t.2 (x :: t.1), rest)) ∨
    (∃ t ∈ c.2.1.zipIdx, ∃ f ∈ c.1.zipIdx, t.1 = t.1.headD 0 :: t.1.tail ∧ f.1 < k ∧
      t.1.headD 0 = card k (f.2 + 1) (f.1 + 1) ∧
      d = (c.1.set f.2 (f.1 + 1), c.2.1.set t.2 t.1.tail, c.2.2)))

private theorem moveCheck_iff {k : ℕ} {c d : Position} : moveCheck k c d = true ↔ Step k c d := by
  simp only [moveCheck, decide_eq_true_eq, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro (⟨f, hf, hs, hl, hx, hd⟩ | ⟨t, ht, hs, hd⟩ | ⟨t, ht, f, hf, he, hl, hx, hd⟩)
    · exact Or.inl ⟨_, _, _, _, hs, hf, hl, hx, hd⟩
    · exact Or.inr (Or.inl ⟨_, _, _, _, hs, ht, hd⟩)
    · exact Or.inr (Or.inr ⟨_, _, t.2, _, _, ht.trans (congrArg some he), hf, hl, hx, hd⟩)
  · rintro (⟨x, rest, j, a, hs, ha, hl, hx, hd⟩ | ⟨x, rest, j, p, hs, ht, hd⟩ |
      ⟨x, p, j, f, a, ht, ha, hl, hx, hd⟩)
    · rw [hs]
      exact Or.inl ⟨(a, j), ha, rfl, hl, hx, hd⟩
    · rw [hs]
      exact Or.inr (Or.inl ⟨(p, j), ht, rfl, hd⟩)
    · exact Or.inr (Or.inr ⟨(x :: p, j), ht, (a, f), ha, rfl, hl, hx, hd⟩)

private theorem checksMove : PolyRaw (fun z : ℕ × Position × Position =>
    moveCheck z.1 z.2.1 z.2.2) := by
  simp only [moveCheck, Bool.decide_or, List.decide_exists_mem, Bool.decide_and, card,
    List.set_eq_take_append_cons_drop, ← List.drop_one]
  fun_prop

-- Only the successive positions need to be supplied. The empty trace checks the initial position.
private def gameCheck (i : CalculationSolitaireInstance) (cs : List Position) : Bool :=
  let last := (i.2 :: cs).getD cs.length ([], [], [])
  decide (0 < i.2.1.length ∧ i.2.1.length < i.1 ∧ (∀ a ∈ i.2.1, 1 ≤ a ∧ a ≤ i.1) ∧
    i.2.2.1.length = i.2.1.length ∧ (∀ a ∈ i.2.2.1.flatten ++ i.2.2.2, 1 ≤ a ∧ a ≤ i.1)) &&
  decide ((∀ a ∈ last.1, a = i.1) ∧ (∀ p ∈ last.2.1, p = []) ∧ last.2.2 = []) &&
  ((i.2 :: cs).dropLast.zip cs).all (fun z => moveCheck i.1 z.1 z.2)

private theorem checksGame : PolyRaw (fun z : CalculationSolitaireInstance × List Position =>
    gameCheck z.1 z.2) := by
  simp only [gameCheck, Bool.decide_and, List.decide_forall_mem, List.dropLast_eq_take]
  apply PolyRaw.and_comp (by fun_prop)
  apply PolyRaw.all_comp
  · exact PolyRaw.comp (PolyRaw.pair (by fun_prop) PolyRaw.snd) PolyRaw.zip
  · exact PolyRaw.comp (PolyRaw.pair (by fun_prop) PolyRaw.snd) checksMove

private theorem gameCheck_iff {i : CalculationSolitaireInstance} {cs : List Position}
    (hp : i.1.Prime) : gameCheck i cs = true ↔ BasicPosition i ∧ (i.2 :: cs).IsChain (Step i.1) ∧
      (i.2 :: cs).getLast (by simp) =
        (List.replicate i.2.1.length i.1, List.replicate i.2.2.1.length [], []) := by
  let last := (i.2 :: cs).getLast (by simp)
  have he : (i.2 :: cs).getD cs.length ([], [], []) = last := by
    simp [last, List.getLast_eq_getElem, List.getD_eq_getElem?_getD]
  have chain : ((i.2 :: cs).dropLast.zip cs).all (fun z => moveCheck i.1 z.1 z.2) = true ↔
      (i.2 :: cs).IsChain (Step i.1) := by
    simp only [List.all_eq_true, Prod.forall, moveCheck_iff, List.isChain_iff_forall₂,
      List.forall₂_iff_zip, List.length_dropLast_cons, List.tail_cons, true_and]
  simp only [gameCheck, Bool.and_eq_true, decide_eq_true_eq, he, chain]
  constructor
  · rintro ⟨⟨⟨hs, hsk, hf, hl, hc⟩, hfull, ht, hz⟩, hchain⟩
    have hplay : Relation.ReflTransGen (Step i.1) i.2 last :=
      List.relationReflTransGen_of_exists_isChain_cons cs hchain rfl
    obtain ⟨hflen, htlen, -, -⟩ := play_invariants hplay hp hsk hf
    refine ⟨⟨hp, hs, hsk, hf, hl, hc⟩, hchain, ?_⟩
    exact Prod.ext
      ((List.eq_replicate_length.mpr hfull).trans (congrArg (List.replicate · i.1) hflen))
      (Prod.ext ((List.eq_replicate_length.mpr ht).trans (congrArg (List.replicate · []) htlen)) hz)
  · rintro ⟨h, hchain, hlast⟩
    refine ⟨⟨h.2, ?_⟩, hchain⟩
    change last = _ at hlast
    simp [hlast, List.mem_replicate]

private def SmallList (k n : ℕ) (xs : List ℕ) : Prop :=
  xs.length ≤ n ∧ ∀ x ∈ xs, x ≤ k

private def SmallPiles (k n : ℕ) (ps : List (List ℕ)) : Prop :=
  ps.length ≤ n ∧ ∀ p ∈ ps, SmallList k n p

private def SmallPosition (k n : ℕ) (c : Position) : Prop :=
  SmallList k n c.1 ∧ c.2.1.length ≤ n ∧ work c ≤ n ∧
    ∀ x ∈ c.2.1.flatten ++ c.2.2, x ≤ k

private theorem smallStock {k n : ℕ} {c : Position} (hc : SmallPosition k n c) :
    SmallList k n c.2.2 :=
  ⟨by have := hc.2.2.1; unfold work at this; omega,
    fun x hx => hc.2.2.2 x (List.mem_append_right _ hx)⟩

private theorem smallTableau {k n : ℕ} {c : Position} (hc : SmallPosition k n c) :
    SmallPiles k n c.2.1 := by
  refine ⟨hc.2.1, fun p hp => ⟨?_, fun x hx => hc.2.2.2 x
    (List.mem_append_left _ (List.mem_flatten.mpr ⟨p, hp, hx⟩))⟩⟩
  have hlen := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hp)
  rw [← List.length_flatten] at hlen
  have := hc.2.2.1
  unfold work at this
  omega

private theorem step_small {k n : ℕ} {c d : Position} (h : Step k c d)
    (hc : SmallPosition k n c) : SmallPosition k n d := by
  have hlen := step_lengths h
  refine ⟨⟨by rw [hlen.1]; exact hc.1.1, ?_⟩, by rw [hlen.2]; exact hc.2.1,
    (step_work h).le.trans hc.2.2.1, ?_⟩
  · have aux {j a : ℕ} (ha : a < k) : ∀ b ∈ c.1.set j (a + 1), b ≤ k := by
      intro b hb
      rcases List.mem_or_eq_of_mem_set hb with hb | rfl
      · exact hc.1.2 b hb
      · omega
    rcases h with ⟨x, tail, j, a, hs, hj, ha, hx, rfl⟩ |
      ⟨x, tail, j, p, hs, hj, rfl⟩ |
      ⟨x, p, j, f, a, hj, hf, ha, hx, rfl⟩
    · exact aux ha
    · exact hc.1.2
    · exact aux ha
  have ht := smallTableau hc
  have hs := smallStock hc
  have aux {ps : List (List ℕ)} {j : ℕ} {p : List ℕ}
      (hw : ∀ p ∈ ps, ∀ x ∈ p, x ≤ k) (hp : ∀ x ∈ p, x ≤ k) :
      ∀ x ∈ (ps.set j p).flatten, x ≤ k := by
    intro x hx
    obtain ⟨a, ha, hx⟩ := List.mem_flatten.mp hx
    rcases List.mem_or_eq_of_mem_set ha with ha | ha
    · exact hw a ha x hx
    · exact hp x (ha ▸ hx)
  rcases h with ⟨x, tail, j, a, hst, hj, ha, hx, rfl⟩ |
    ⟨x, tail, j, p, hst, hj, rfl⟩ |
    ⟨x, p, j, f, a, hj, hf, ha, hx, rfl⟩
  · intro y hy
    apply hc.2.2.2
    rw [hst]
    exact List.mem_append.mpr ((List.mem_append.mp hy).imp id (List.mem_cons_of_mem x))
  · have hmem : p ∈ c.2.1 := List.mem_of_getElem? hj
    have hnew : ∀ y ∈ x :: p, y ≤ k := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hs.2 y (by simp [hst])
      · exact (ht.2 p hmem).2 y hy
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact aux (fun p hp => (ht.2 p hp).2) hnew y hy
    · exact hs.2 y (by simp [hst, hy])
  · have hmem : x :: p ∈ c.2.1 := List.mem_of_getElem? hj
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact aux (fun p hp => (ht.2 p hp).2)
        (fun y hy => (ht.2 _ hmem).2 y (by simp [hy])) y hy
    · exact hs.2 y hy

private theorem game_complete {i : CalculationSolitaireInstance} {n : ℕ}
    (h : WellFormed i ∧ CalculationSolitaireFeasible i) (hb : SmallPosition i.1 n i.2) :
    ∃ cs : List Position, gameCheck i cs = true ∧ cs.length ≤ n ∧
      ∀ c ∈ cs, SmallPosition i.1 n c := by
  obtain ⟨hi, hplay⟩ := (playable_iff i).mp h
  obtain ⟨cs, hc, hl⟩ := List.exists_isChain_cons_of_relationReflTransGen hplay
  have bound {c : Position} {xs : List Position} (hs : (c :: xs).IsChain (Step i.1)) :
      xs.length ≤ work c := by
    induction xs generalizing c with
    | nil => exact Nat.zero_le _
    | cons d xs ih =>
      obtain ⟨hd, ht⟩ := List.isChain_cons_cons.mp hs
      exact Nat.succ_le_of_lt ((ih ht).trans_lt (step_work hd))
  exact ⟨cs, (gameCheck_iff hi.1).mpr ⟨hi, hc, hl⟩, (bound hc).trans hb.2.2.1,
    hc.cons_induction (SmallPosition i.1 n) cs (fun _ _ => step_small) hb⟩

-- A Lucas node stores a candidate, a base and a factor list. The leaf for 3 ignores the last two.
private abbrev PrimeLine := ℕ × ℕ × List ℕ

-- Use a positive modulus even for malformed rows, so the modular powers have bounded size.
private abbrev primeLineCheck (z : List PrimeLine × PrimeLine) : Prop :=
  let (table, p, a, fs) := z
  p = 3 ∨ (1 < p ∧ fs.prod = p - 1 ∧ a ^ (p - 1) % (p - 1 + 1) = 1 ∧
    ∀ q ∈ fs, q < p ∧ a ^ ((p - 1) / q) % (p - 1 + 1) ≠ 1 ∧
      ∃ child ∈ table, q = child.1)

private abbrev primeCheck (z : ℕ × List PrimeLine) : Prop :=
  (∃ c ∈ z.2, z.1 = c.1) ∧ ∀ c ∈ z.2, primeLineCheck (z.2, c)

attribute [local fun_prop] PolyRaw.listProd PolyRaw.natPowMod

private theorem checksPrime : PolyRaw (fun z : ℕ × List PrimeLine => decide (primeCheck z)) := by
  simp only [primeCheck, primeLineCheck, Bool.decide_and, Bool.decide_or, List.decide_exists_mem,
    List.decide_forall_mem, ne_eq, decide_not]
  fun_prop (disch := intro x; exact Nat.succ_ne_zero _)

private theorem power_eq_one_iff {p a e : ℕ} (hp : 1 < p) :
    a ^ e % (p - 1 + 1) = 1 ↔ (a : ZMod p) ^ e = 1 := by
  rw [Nat.sub_add_cancel hp.le]
  simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hp] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p).symm

private theorem prime_sound {k : ℕ} {table : List PrimeLine}
    (h : primeCheck (k, table)) : k.Prime := by
  have nodes : ∀ p, ∀ c ∈ table, c.1 = p → p.Prime := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      rintro ⟨v, a, fs⟩ hc rfl
      rcases h.2 _ hc with rfl | ⟨hp, hprod, hpow, hfs⟩
      · exact (by decide : Nat.Prime 3)
      apply lucas_primality v (a : ZMod v) ((power_eq_one_iff hp).mp hpow)
      intro q hq hd
      rw [← hprod] at hd
      obtain ⟨b, hb, hdiv⟩ := hq.prime.exists_mem_multiset_dvd (s := (fs : Multiset ℕ)) hd
      obtain ⟨hlt, htest, child, hchild, heq⟩ := hfs b hb
      have hbp := ih b hlt child hchild heq.symm
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hbp).mp hdiv
      exact fun he => htest ((power_eq_one_iff hp).mpr he)
  obtain ⟨c, hc, he⟩ := h.1
  exact nodes k c hc he.symm

private def smallNode (n fuel : ℕ) (z : PrimeLine) : Prop :=
  z.1 ≤ n ∧ z.2.1 ≤ n ∧ SmallList n fuel z.2.2

private theorem sum_log_le_prod (xs : List ℕ) (h : ∀ x ∈ xs, 0 < x) :
    2 ^ (xs.map Nat.log2).sum ≤ xs.prod := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    apply Nat.mul_le_mul
    · exact Nat.log2_self_le (h x (by simp)).ne'
    · exact ih fun a ha => h a (by simp [ha])

private theorem prime_node {n : ℕ} (hn : n.Prime) (fuel : ℕ) (hbit : n < 2 ^ fuel) :
    ∃ c : PrimeLine, c.1 = n ∧ smallNode n fuel c ∧
      ∀ table, (∀ q ∈ (n - 1).primeFactorsList, ∃ child ∈ table, q = child.1) →
        primeLineCheck (table, c) := by
  have hpos := Nat.sub_pos_of_lt hn.one_lt
  let modulusNonzero : NeZero n := ⟨hn.ne_zero⟩
  obtain ⟨g, hg, hproper⟩ := reverse_lucas_primality n hn
  let ps := (n - 1).primeFactorsList
  have hProd : ps.prod = n - 1 := Nat.prod_primeFactorsList hpos.ne'
  have hlt (q : ℕ) (hq : q ∈ ps) : q < n := by
    have := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactorsList hq)
    omega
  have hlen : ps.length ≤ fuel := by
    have h := List.pow_length_le_prod ps 2 fun _ hq => (Nat.prime_of_mem_primeFactorsList hq).two_le
    rw [hProd] at h
    exact ((pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
      (h.trans_lt ((Nat.sub_le n 1).trans_lt hbit))).le
  refine ⟨(n, g.val, ps), rfl, ⟨le_rfl, (ZMod.val_lt g).le, hlen, fun q hq => (hlt q hq).le⟩,
    fun table hlinks => Or.inr ⟨hn.one_lt, hProd, (power_eq_one_iff hn.one_lt).mpr ?_, ?_⟩⟩
  · rwa [ZMod.natCast_zmod_val]
  intro q hq
  refine ⟨hlt q hq, ?_, hlinks q hq⟩
  rw [ne_eq, power_eq_one_iff hn.one_lt, ZMod.natCast_zmod_val]
  exact hproper q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq)

private theorem smallNode_mono {n m f : ℕ} (h : n ≤ m) {z : PrimeLine}
    (hz : smallNode n f z) : smallNode m f z :=
  ⟨hz.1.trans h, hz.2.1.trans h, hz.2.2.1, fun q hq => (hz.2.2.2 q hq).trans h⟩

private theorem primeLine_mono {a b : List PrimeLine} (h : ∀ c ∈ a, c ∈ b)
    {c : PrimeLine} (hc : primeLineCheck (a, c)) : primeLineCheck (b, c) := by
  rcases hc with hp | ⟨hp, hprod, hpow, hfs⟩
  · exact Or.inl hp
  refine Or.inr ⟨hp, hprod, hpow, fun q hq => ?_⟩
  obtain ⟨hlt, htest, z, hz, he⟩ := hfs q hq
  exact ⟨hlt, htest, z, h z hz, he⟩

private theorem prime_tree {n : ℕ} (hn : n.Prime) (fuel : ℕ) (hbit : n < 2 ^ fuel) :
    ∃ t : List PrimeLine, primeCheck (n, t) ∧
      t.length + 1 ≤ 2 * n.log2 ∧ ∀ z ∈ t, smallNode n fuel z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst n
      let z : PrimeLine := (3, 0, [])
      refine ⟨[z], ⟨⟨z, List.mem_cons_self, rfl⟩, ?_⟩, by decide, ?_⟩
      · intro c hc
        obtain rfl := List.mem_singleton.mp hc
        exact Or.inl rfl
      · intro c hc
        obtain rfl := List.mem_singleton.mp hc
        simp [z, smallNode, SmallList]
    obtain ⟨c, hc, hcb, hlocal⟩ := prime_node hn fuel hbit
    let ps := (n - 1).primeFactorsList
    have hpos := Nat.sub_pos_of_lt hn.one_lt
    have hProd : ps.prod = n - 1 := Nat.prod_primeFactorsList hpos.ne'
    have htrees : ∀ q ∈ ps, ∃ t : List PrimeLine, primeCheck (q, t) ∧
        t.length + 1 ≤ 2 * q.log2 ∧ ∀ z ∈ t, smallNode n fuel z := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactorsList hq
      have hqn := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactorsList hq)
      obtain ⟨t, hs, hl, hb⟩ := ih q (by omega) hqp (by omega)
      exact ⟨t, hs, hl, fun z hz => smallNode_mono (by omega) (hb z hz)⟩
    have combineTrees (qs : List ℕ) (ht : ∀ q ∈ qs, ∃ t : List PrimeLine,
        primeCheck (q, t) ∧ t.length + 1 ≤ 2 * q.log2 ∧
        ∀ z ∈ t, smallNode n fuel z) :
        ∃ ts : List PrimeLine,
          (∀ q ∈ qs, ∃ c ∈ ts, q = c.1) ∧
          (∀ c ∈ ts, primeLineCheck (ts, c) ∧ smallNode n fuel c) ∧
          ts.length + qs.length ≤ 2 * (qs.map Nat.log2).sum := by
      induction qs with
      | nil => exact ⟨[], by simp⟩
      | cons q qs ih =>
        obtain ⟨t, h, hl, hb⟩ := ht q (by simp)
        obtain ⟨ts, he, ht', hlen⟩ := ih fun q hq => ht q (by simp [hq])
        have hh : (∃ c ∈ t, q = c.1) ∧ ∀ c ∈ t, primeLineCheck (t, c) := h
        refine ⟨t ++ ts, ?_, ?_, by simp; omega⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · obtain ⟨d, hd, hr⟩ := hh.1
            exact ⟨d, List.mem_append_left _ hd, hr⟩
          · obtain ⟨d, hd, hr⟩ := he z hz
            exact ⟨d, List.mem_append_right _ hd, hr⟩
        · intro d hd
          rcases List.mem_append.mp hd with hd | hd
          · exact ⟨primeLine_mono (fun _ => List.mem_append_left _) (hh.2 d hd), hb d hd⟩
          · exact ⟨primeLine_mono (fun _ => List.mem_append_right _) (ht' d hd).1, (ht' d hd).2⟩
    obtain ⟨ts, hlinks, hts, hlen⟩ := combineTrees ps htrees
    refine ⟨c :: ts, ⟨⟨c, List.mem_cons_self, hc.symm⟩, ?_⟩, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · apply hlocal
        intro q hq
        obtain ⟨d, hd, hq⟩ := hlinks q hq
        exact ⟨d, List.mem_cons_of_mem _ hd, hq⟩
      · exact primeLine_mono (fun _ => List.mem_cons_of_mem _) (hts z hz).1
    · have hs := sum_log_le_prod ps fun x hx => (Nat.prime_of_mem_primeFactorsList hx).pos
      rw [hProd] at hs
      have hs' := (Nat.le_log2 hn.ne_zero).mpr (hs.trans (Nat.sub_le ..))
      by_cases ht : 2 ≤ ps.length
      · simp; omega
      -- A prime with at most one prime factor in its predecessor is 2 or 3.
      cases heq : ps with
      | nil =>
        simp [heq] at hProd hlen
        obtain rfl : n = 2 := by omega
        norm_num at hlen ⊢
        omega
      | cons q qs =>
        have hqtail : qs = [] := by
          apply List.length_eq_zero_iff.mp
          have hl : ps.length = qs.length + 1 := by rw [heq, List.length_cons]
          omega
        subst qs
        have hmem : q ∈ ps := by rw [heq]; simp
        have hqprime : q.Prime := Nat.prime_of_mem_primeFactorsList hmem
        have hqn : q + 1 = n := by simp [heq] at hProd; omega
        have hq2 : q = 2 := by
          by_contra hne
          obtain ⟨a, ha⟩ := hqprime.odd_of_ne_two hne
          have hn2 : n ≠ 2 := by have := hqprime.two_le; omega
          obtain ⟨b, hb⟩ := hn.odd_of_ne_two hn2
          omega
        subst q
        exact (hn3 (by omega)).elim
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hcb
      · exact (hts z hz).2

private abbrev Certificate := List Position × List PrimeLine

private def check (z : CalculationSolitaireInstance × Certificate) : Bool :=
  gameCheck z.1 z.2.1 && decide (primeCheck (z.1.1, z.2.2))

private theorem checksCertificate : PolyRaw check :=
  PolyRaw.and_comp ((PolyRaw.pair PolyRaw.fst (PolyRaw.snd.comp PolyRaw.fst)).comp checksGame)
    ((PolyRaw.pair (PolyRaw.fst.comp PolyRaw.fst) (PolyRaw.snd.comp PolyRaw.snd)).comp checksPrime)

open Decoded (list_bound pair_bound listSize pairSize)

-- Count the bits in the two lists, allowing twice the input length for the work of a play.
private noncomputable def certificateBound : Polynomial ℕ :=
  let n := 2 * Polynomial.X
  let l := listSize n n
  let pos := pairSize l (pairSize (listSize n l) l)
  let node := pairSize n (pairSize n l)
  pairSize (listSize n pos) (listSize (2 * n) node)

private theorem shortCertificate {i : CalculationSolitaireInstance}
    (h : WellFormed i ∧ CalculationSolitaireFeasible i) :
    ∃ c : Certificate, check (i, c) = true ∧
      (bitEncode c).length ≤ certificateBound.eval (bitEncode i).length := by
  let n := 2 * (bitEncode i).length
  have hF := PolyRaw.length_le_encode_list i.2.1
  have hP := PolyRaw.length_le_encode_list i.2.2.1
  have hS := PolyRaw.length_le_encode_list i.2.2.2
  have hflat := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le)
    (bitDecode_bitEncode i.2.2.1)
  rw [← List.length_flatten] at hflat
  have hn : n = 2 * (bitEncode i).length := rfl
  simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hn
  have hb : i.1 < 2 ^ n := Nat.size_le.mp (by omega)
  have hsmall : SmallPosition i.1 n i.2 := by
    unfold SmallPosition SmallList work
    exact ⟨⟨by omega, fun v hv => (h.1.2.2.2.1 v hv).2⟩,
      by omega, by omega, fun v hv => (h.1.2.2.2.2.2.1 v hv).2⟩
  obtain ⟨cs, hc, hlen, hcs⟩ := game_complete h hsmall
  obtain ⟨t, ht, htlen, hts⟩ := prime_tree h.1.1 n hb
  have hlog : i.1.log2 < n := (Nat.log2_lt h.1.1.ne_zero).mpr hb
  refine ⟨(cs, t), Bool.and_eq_true_iff.mpr ⟨hc, decide_eq_true ht⟩, ?_⟩
  have num {v : ℕ} (hv : v ≤ i.1) : (bitEncode v).length ≤ n := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.mpr (hv.trans_lt hb)
  have smallList {xs : List ℕ} (hx : SmallList i.1 n xs) :
      (bitEncode xs).length ≤ listSize n n := list_bound hx.1 fun v hv => num (hx.2 v hv)
  have game := list_bound hlen fun c hmem =>
    let hp := hcs c hmem
    let ht := smallTableau hp
    pair_bound (smallList hp.1) (pair_bound (list_bound ht.1 fun p h => smallList (ht.2 p h))
      (smallList (smallStock hp)))
  have tree := list_bound (show t.length ≤ 2 * n by omega) fun z hz =>
    let hs := hts z hz
    pair_bound (num hs.1) (pair_bound (num hs.2.1) (smallList hs.2.2))
  simpa [certificateBound, pairSize, listSize, n] using pair_bound game tree

/-- **GENERALIZED CALCULATION SOLITAIRE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem calculationSolitaire_mem_NP :
    calculationSolitaireDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CalculationSolitaireFeasible i)
    ?_ ?_ ?_ ?_ (fun x => ?_) checksCertificate (fun i c h => ?_) certificateBound
    (fun _ h => shortCertificate h)
  · repeat first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  · repeat first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · repeat first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  · repeat first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  · cases hx : bitDecode (α := CalculationSolitaireInstance) x <;>
      simp [calculationSolitaireDec, hx]
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi, hchain, hlast⟩ := (gameCheck_iff (prime_sound h.2)).mp h.1
    exact (playable_iff i).mpr ⟨hi,
      List.relationReflTransGen_of_exists_isChain_cons c.1 hchain hlast⟩

end MetaMathlibExt.Complexity.NPComplete.CalculationSolitaire
