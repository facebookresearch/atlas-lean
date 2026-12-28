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
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.Linarith
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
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

-- Nested certificate types require synthesis through several product and list encodings.
set_option synthInstance.maxSize 512

private abbrev Bits := List Bool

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

private theorem play_trace {k : ℕ} {c d : Position}
    (h : Relation.ReflTransGen (Step k) c d) :
    ∃ cs : List Position, (c :: cs).IsChain (Step k) ∧ cs.getLastD c = d ∧
      cs.length + work d ≤ work c := by
  induction h with
  | refl => exact ⟨[], List.IsChain.singleton _, rfl, by simp⟩
  | @tail e d _ hed ih =>
    obtain ⟨cs, hchain, hlast, hlen⟩ := ih
    refine ⟨cs ++ [d], ?_, by simp, ?_⟩
    · change ((c :: cs) ++ [d]).IsChain (Step k)
      apply hchain.append (List.IsChain.singleton _)
      intro x hx y hy
      rw [List.getLast?_cons, ← List.getLastD_eq_getLast?, hlast] at hx
      have he : e = x := Option.some.inj hx
      have hd : y = d := by simpa [eq_comm] using hy
      rwa [← he, hd]
    · have := step_work hed
      simp only [List.length_append, List.length_singleton]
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

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

-- These combinators keep the semantics of a test separate from the treatment of malformed frames.
private structure Field (A B : Type) [BitstringEncoding A] [BitstringEncoding B] where
  value : A → B
  read : Bits → Bits
  poly : IsPolyTime read
  decode {s a} : bitDecode s = some a → bitDecode (read s) = some (value a)

private structure Check (A : Type) [BitstringEncoding A] where
  accepts : A → Prop
  run : Bits → Bool
  poly : IsPolyTime run
  correct {s a} : bitDecode s = some a → (run s = true ↔ accepts a)

namespace Field

variable {A B C D : Type} [BitstringEncoding A] [BitstringEncoding B]
  [BitstringEncoding C] [BitstringEncoding D]

private def self : Field A A :=
  ⟨id, id, ⟨Turing.idComputableInPolyTime bitEncode⟩, id⟩

private def const (b : B) : Field A B :=
  ⟨fun _ => b, fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode _⟩

private def fst (f : Field A (B × C)) : Field A B :=
  ⟨fun a => (f.value a).1, fun s => firstFrame (f.read s), f.poly.comp polyFirstFrame,
    fun h => (decode_pair_fields (f.decode h)).1⟩

private def snd (f : Field A (B × C)) : Field A C :=
  ⟨fun a => (f.value a).2, fun s => afterFrame (f.read s), f.poly.comp polyAfterFrame,
    fun h => (decode_pair_fields (f.decode h)).2⟩

private theorem decode_pair_raw {a : A} {b : B} {x y : Bits}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (p, r) =>
      match bitDecode (α := A) p, bitDecode (α := B) r with
      | some a, some b => some (a, b)
      | _, _ => none) = some (a, b)
  simp only [undelimit_delimit, hx, hy]

private def pair (a : Field A B) (b : Field A C) : Field A (B × C) :=
  ⟨fun x => (a.value x, b.value x), fun s => delimit (a.read s) ++ b.read s,
    polyPack a.poly b.poly, fun h => decode_pair_raw (a.decode h) (b.decode h)⟩

private def add (a b : Field A ℕ) : Field A ℕ where
  value x := a.value x + b.value x
  read s := encodeNat (decodeNat (a.read s) + decodeNat (b.read s))
  poly := polyEncodeAdd a.poly b.poly
  decode h := by
    rw [show decodeNat (a.read _) = a.value _ from Option.some.inj (a.decode h)]
    rw [show decodeNat (b.read _) = b.value _ from Option.some.inj (b.decode h)]
    exact bitDecode_bitEncode _

private def mul (a b : Field A ℕ) : Field A ℕ where
  value x := a.value x * b.value x
  read s := encodeNat (decodeNat (a.read s) * decodeNat (b.read s))
  poly := polyEncodeMul a.poly b.poly
  decode h := by
    rw [show decodeNat (a.read _) = a.value _ from Option.some.inj (a.decode h)]
    rw [show decodeNat (b.read _) = b.value _ from Option.some.inj (b.decode h)]
    exact bitDecode_bitEncode _

private theorem decode_append_raw {x y : Bits} {as bs : List B}
    (hx : bitDecode x = some as) (hy : bitDecode y = some bs) :
    bitDecode (x ++ y) = some (as ++ bs) := by
  have aux (x : Bits) (as : List B) (hx : bitDecode x = some as) :
      bitDecode (x ++ y) = some (as ++ bs) := by
    induction hlen : x.length using Nat.strong_induction_on generalizing x as with
    | ind n ih =>
      cases x with
      | nil =>
        change some [] = some as at hx
        simpa [← Option.some.inj hx] using hy
      | cons b x =>
        cases hp : undelimit (b :: x) with
        | none => rw [decode_list_none_of_undelimit_none (by simp) hp] at hx; contradiction
        | some pair =>
          obtain ⟨p, r⟩ := pair
          have hr := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hp
          rw [hr, decode_list_delimit] at hx
          rw [hr, List.append_assoc, decode_list_delimit]
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
          obtain ⟨a, ha, rest, hrest, rfl⟩ := hx
          have hl := congrArg List.length hr
          simp only [List.length_append, length_delimit] at hl
          simp [ha, ih r.length (by omega) r rest hrest rfl]
  exact aux x as hx

private def append (a b : Field A (List B)) : Field A (List B) :=
  ⟨fun x => a.value x ++ b.value x, fun s => a.read s ++ b.read s,
    polyAppend a.poly b.poly, fun h => decode_append_raw (a.decode h) (b.decode h)⟩

private def cons (a : Field A B) (b : Field A (List B)) : Field A (List B) :=
  ⟨fun x => a.value x :: b.value x, fun s => delimit (a.read s) ++ b.read s,
    polyPack a.poly b.poly, fun h => by rw [decode_list_delimit, a.decode h, b.decode h]; rfl⟩

end Field

namespace Check

variable {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C]

private def eqNat (a b : Field A ℕ) : Check A where
  accepts x := a.value x = b.value x
  run s := decide (decodeNat (a.read s) = decodeNat (b.read s))
  poly := polyNatEq a.poly b.poly
  correct h := by
    simp [Option.some.inj (a.decode h : some (decodeNat _) = _),
      Option.some.inj (b.decode h : some (decodeNat _) = _)]

private def lt (a b : Field A ℕ) : Check A where
  accepts x := a.value x < b.value x
  run s := decide (decodeNat (a.read s) < decodeNat (b.read s))
  poly := polyNatLt a.poly b.poly
  correct h := by
    simp [Option.some.inj (a.decode h : some (decodeNat _) = _),
      Option.some.inj (b.decode h : some (decodeNat _) = _)]

private def both (a b : Check A) : Check A :=
  ⟨fun x => a.accepts x ∧ b.accepts x, fun s => a.run s && b.run s,
    IsPolyTime.combine Bool.and a.poly b.poly,
    fun h => by rw [Bool.and_eq_true, a.correct h, b.correct h]⟩

private def either (a b : Check A) : Check A :=
  ⟨fun x => a.accepts x ∨ b.accepts x, fun s => a.run s || b.run s,
    IsPolyTime.combine Bool.or a.poly b.poly,
    fun h => by rw [Bool.or_eq_true, a.correct h, b.correct h]⟩

private def neg (a : Check A) : Check A :=
  ⟨fun x => ¬a.accepts x, fun s => !a.run s, polyNotB a.poly,
    fun h => by simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, a.correct h]⟩

private def pre (f : Field A B) (test : Check B) : Check A :=
  ⟨fun x => test.accepts (f.value x), fun s => test.run (f.read s),
    f.poly.comp test.poly, fun h => test.correct (f.decode h)⟩

private def length (l : Field A (List B)) (n : Field A ℕ) : Check A where
  accepts x := (l.value x).length = n.value x
  run s := frameCountEq (n.read s) (l.read s)
  poly := polyFrameCountEq n.poly l.poly
  correct h := by
    rw [frameCountEq_decode (l.decode h), Option.some.inj (n.decode h : some (decodeNat _) = _)]
    simp only [decide_eq_true_eq]

private def all (c : Field A B) (l : Field A (List C)) (t : Check (B × C)) : Check A where
  accepts x := ∀ b ∈ l.value x, t.accepts (c.value x, b)
  run s := allF (fun raw b => t.run (delimit raw ++ b)) (c.read s) (l.read s)
  poly := polyAllF (by
    simpa [Function.comp_def] using
      (polyPack polyFirstFrame polyAfterFrame).comp t.poly) c.poly l.poly
  correct {_ x} h := by
    classical
    rw [allF_decode (l.decode h) (Q := fun b => decide (t.accepts (c.value x, b))) (by
      intro b v hb
      exact Bool.eq_iff_iff.mpr ((t.correct (Field.decode_pair_raw (c.decode h) hb)).trans
        (Iff.of_eq decide_eq_true_eq).symm))]
    simp only [List.all_eq_true, decide_eq_true_eq]

private def any (c : Field A B) (l : Field A (List C)) (t : Check (B × C)) : Check A where
  accepts x := ∃ b ∈ l.value x, t.accepts (c.value x, b)
  run s := anyF (fun raw b => t.run (delimit raw ++ b)) (c.read s) (l.read s)
  poly := polyAnyF (by
    simpa [Function.comp_def] using
      (polyPack polyFirstFrame polyAfterFrame).comp t.poly) c.poly l.poly
  correct {_ x} h := by
    classical
    rw [anyF_decode (l.decode h) (Q := fun b => decide (t.accepts (c.value x, b))) (by
      intro b v hb
      exact Bool.eq_iff_iff.mpr ((t.correct (Field.decode_pair_raw (c.decode h) hb)).trans
        (Iff.of_eq decide_eq_true_eq).symm))]
    simp only [List.any_eq_true, decide_eq_true_eq]

private def zip {D : Type} [BitstringEncoding D] (c : Field A B) (l : Field A (List C))
    (r : Field A (List D)) (t : Check (B × C × D)) : Check A where
  accepts x := List.Forall₂ (fun a b => t.accepts (c.value x, a, b)) (l.value x) (r.value x)
  run s := all2 (fun ctx a b => t.run (delimit ctx ++ (delimit a ++ b)))
    (c.read s) (l.read s) (r.read s)
  poly := polyAll2 (by
    simpa [Function.comp_def] using
      (polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
        (polyAfterFrame.comp polyAfterFrame))).comp t.poly) c.poly l.poly r.poly
  correct {_ x} h := by
    classical
    rw [all2_decode (l.decode h) (r.decode h) (Q := fun a b =>
      decide (t.accepts (c.value x, a, b))) (by
      intro rawA rawB a b ha hb
      exact Bool.eq_iff_iff.mpr ((t.correct (Field.decode_pair_raw (c.decode h)
        (Field.decode_pair_raw ha hb))).trans (Iff.of_eq decide_eq_true_eq).symm))]
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.forall₂_iff_zip,
      Prod.forall]

private def listEq (a b : Field A (List ℕ)) : Check A :=
  zip (Field.const (0 : ℕ)) a b (eqNat Field.self.snd.fst Field.self.snd.snd)

private def listsEq (a b : Field A (List (List ℕ))) : Check A :=
  zip (Field.const (0 : ℕ)) a b (listEq Field.self.snd.fst Field.self.snd.snd)

end Check

@[simp] private theorem listEq_accepts {A : Type} [BitstringEncoding A]
    (a b : Field A (List ℕ)) (x : A) :
    (Check.listEq a b).accepts x ↔ a.value x = b.value x :=
  by change List.Forall₂ Eq _ _ ↔ _; rw [List.forall₂_eq_eq_eq]

@[simp] private theorem listsEq_accepts {A : Type} [BitstringEncoding A]
    (a b : Field A (List (List ℕ))) (x : A) :
    (Check.listsEq a b).accepts x ↔ a.value x = b.value x := by
  change List.Forall₂ (fun a b => List.Forall₂ Eq a b) _ _ ↔ _
  simp only [List.forall₂_eq_eq_eq]

-- The padding before and after a changed entry is shared by both positions.
private abbrev FoundationChange := ℕ × ℕ × List ℕ × List ℕ × ℕ
private abbrev TableauChange := List (List ℕ) × List (List ℕ) × List ℕ
private abbrev MoveData := ℕ × ℕ × List ℕ × FoundationChange × TableauChange
private abbrev Row := Position × MoveData
private abbrev GameData := ℕ × List Row × Row

private def emptyMove : MoveData := (3, 0, [], (0, 0, [], [], 0), [], [], [])

private def positionEq {A : Type} [BitstringEncoding A] (p q : Field A Position) : Check A :=
  (Check.listEq p.fst q.fst).both
    ((Check.listsEq p.snd.fst q.snd.fst).both (Check.listEq p.snd.snd q.snd.snd))

@[simp] private theorem positionEq_accepts {A : Type} [BitstringEncoding A]
    (p q : Field A Position) (x : A) :
    (positionEq p q).accepts x ↔ p.value x = q.value x := by
  simp [positionEq, Check.both, Prod.ext_iff, Field.fst, Field.snd]

private def moveCheck : Check (ℕ × Row × Row) :=
  let input : Field (ℕ × Row × Row) (ℕ × Row × Row) := Field.self
  let src := input.snd.fst.fst
  let dst := input.snd.snd.fst
  let k := input.fst
  let info := input.snd.snd.snd
  let kind := info.fst
  let x := info.snd.fst
  let stockTail := info.snd.snd.fst
  let f := info.snd.snd.snd.fst
  let idx := f.fst
  let h := f.snd.fst
  let fpre := f.snd.snd.fst
  let fpost := f.snd.snd.snd.fst
  let quot := f.snd.snd.snd.snd
  let t := info.snd.snd.snd.snd
  let tpre := t.fst
  let tpost := t.snd.fst
  let pile := t.snd.snd
  let one := Field.const 1
  let succ := h.add one
  let full := (Check.lt (Field.const 0) x).both (Check.neg (Check.lt k x))
  let foundationEq := (Check.listEq src.fst (fpre.append (h.cons fpost))).both
    (Check.listEq dst.fst (fpre.append (succ.cons fpost)))
  let rankEq := Check.eqNat ((idx.add one).mul succ) (x.add (k.mul quot))
  let place := (Check.length fpre idx).both
    ((Check.lt h k).both (full.both (rankEq.both foundationEq)))
  let takeStock := (Check.listEq src.snd.snd (x.cons stockTail)).both
    (Check.listEq dst.snd.snd stockTail)
  let pileWithTop := tpre.append ((x.cons pile).cons tpost)
  let pileWithoutTop := tpre.append (pile.cons tpost)
  let stockToFoundation := (Check.eqNat kind (Field.const 0)).both
    (takeStock.both (place.both (Check.listsEq src.snd.fst dst.snd.fst)))
  let stockToTableau := (Check.eqNat kind (Field.const 1)).both
    (takeStock.both ((Check.listEq src.fst dst.fst).both
      ((Check.listsEq src.snd.fst pileWithoutTop).both (Check.listsEq dst.snd.fst pileWithTop))))
  let tableauToFoundation := (Check.eqNat kind (Field.const 2)).both
    (place.both ((Check.listEq src.snd.snd dst.snd.snd).both
      ((Check.listsEq src.snd.fst pileWithTop).both (Check.listsEq dst.snd.fst pileWithoutTop))))
  stockToFoundation.either (stockToTableau.either (tableauToFoundation.either (positionEq src dst)))

private theorem split_get_set {α : Type} (pre post : List α) (x y : α) :
    (pre ++ x :: post)[pre.length]? = some x ∧
      (pre ++ x :: post).set pre.length y = pre ++ y :: post := by
  induction pre with
  | nil => exact ⟨rfl, rfl⟩
  | cons a pre ih => simp

private theorem split_exists {α : Type} {xs : List α} {j : ℕ} {x : α} (h : xs[j]? = some x) :
    ∃ pre post, pre.length = j ∧ xs = pre ++ x :: post := by
  induction xs generalizing j with
  | nil => simp at h
  | cons a as ih =>
    cases j with
    | zero =>
      have ha : a = x := Option.some.inj h
      exact ⟨[], as, rfl, congrArg (· :: as) ha⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨pre, post, rfl, rfl⟩ := ih h
      exact ⟨a :: pre, post, rfl, rfl⟩

private theorem rank_of_quot {k j h x q : ℕ} (hx₀ : 0 < x) (hx : x ≤ k)
    (he : (j + 1) * (h + 1) = x + k * q) : x = card k (j + 1) (h + 1) := by
  unfold card
  rw [he, show x + k * q - 1 = x - 1 + k * q by omega, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : x - 1 < k)]
  omega

private theorem rank_quot {k j h x : ℕ}
    (hx : x = card k (j + 1) (h + 1)) :
    ∃ q, (j + 1) * (h + 1) = x + k * q := by
  let v := (j + 1) * (h + 1) - 1
  refine ⟨v / k, ?_⟩
  have hm := Nat.mod_add_div v k
  have hp : 0 < (j + 1) * (h + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  change x = v % k + 1 at hx
  change (j + 1) * (h + 1) = x + k * (v / k)
  have hv : v = (j + 1) * (h + 1) - 1 := rfl
  omega

private theorem moveCheck_spec (k : ℕ) (src dst : Row) :
    moveCheck.accepts (k, src, dst) ↔
      let (kind, x, tail, (idx, h, fpre, fpost, q), tpre, tpost, p) := dst.2
      let place := fpre.length = idx ∧ h < k ∧ (0 < x ∧ ¬k < x) ∧
        (idx + 1) * (h + 1) = x + k * q ∧
        src.1.1 = fpre ++ h :: fpost ∧ dst.1.1 = fpre ++ (h + 1) :: fpost
      let stock := src.1.2.2 = x :: tail ∧ dst.1.2.2 = tail
      let withTop := tpre ++ (x :: p) :: tpost
      let withoutTop := tpre ++ p :: tpost
      (kind = 0 ∧ stock ∧ place ∧ src.1.2.1 = dst.1.2.1) ∨
      (kind = 1 ∧ stock ∧ src.1.1 = dst.1.1 ∧
        src.1.2.1 = withoutTop ∧ dst.1.2.1 = withTop) ∨
      (kind = 2 ∧ place ∧ src.1.2.2 = dst.1.2.2 ∧
        src.1.2.1 = withTop ∧ dst.1.2.1 = withoutTop) ∨ src.1 = dst.1 := by
  obtain ⟨dst, kind, x, tail, ⟨idx, h, fpre, fpost, q⟩, tpre, tpost, p⟩ := dst
  simp [moveCheck, Check.both, Check.either, Check.neg, Check.eqNat, Check.lt, Check.length,
    Field.fst, Field.snd, Field.self, Field.add, Field.mul, Field.const, Field.append, Field.cons]

private theorem move_sound {k : ℕ} {src dst : Row} (hm : moveCheck.accepts (k, src, dst)) :
    Relation.ReflTransGen (Step k) src.1 dst.1 := by
  obtain ⟨d, m, x, tail, ⟨idx, h, fpre, fpost, q⟩, tpre, tpost, p⟩ := dst
  rw [moveCheck_spec] at hm
  dsimp only at hm
  rcases hm with ⟨_, ⟨hs, hd⟩, ⟨hidx, hh, ⟨hx, hxk⟩, hq, hsf, hdf⟩, ht⟩ |
    ⟨_, ⟨hs, hd⟩, hf, hst, hdt⟩ |
    ⟨_, ⟨hidx, hh, ⟨hx, hxk⟩, hq, hsf, hdf⟩, hs, hst, hdt⟩ | he
  · subst idx
    obtain ⟨hget, hset⟩ := split_get_set fpre fpost h (h + 1)
    apply Relation.ReflTransGen.single
    refine Or.inl ⟨x, tail, fpre.length, h, hs, hsf ▸ hget, hh,
      rank_of_quot hx (by omega) hq, ?_⟩
    exact Prod.ext (by rw [hdf, hsf, hset]) (Prod.ext ht.symm hd)
  · obtain ⟨hget, hset⟩ := split_get_set tpre tpost p (x :: p)
    apply Relation.ReflTransGen.single
    exact Or.inr (Or.inl ⟨x, tail, tpre.length, p, hs, hst ▸ hget,
      Prod.ext hf.symm (Prod.ext (by rw [hdt, hst, hset]) hd)⟩)
  · subst idx
    obtain ⟨hfget, hfset⟩ := split_get_set fpre fpost h (h + 1)
    obtain ⟨htget, htset⟩ := split_get_set tpre tpost (x :: p) p
    apply Relation.ReflTransGen.single
    refine Or.inr (Or.inr ⟨x, p, tpre.length, fpre.length, h, hst ▸ htget, hsf ▸ hfget,
      hh, rank_of_quot hx (by omega) hq, ?_⟩)
    exact Prod.ext (by rw [hdf, hsf, hfset]) (Prod.ext (by rw [hdt, hst, htset]) hs.symm)
  · exact he ▸ Relation.ReflTransGen.refl

private def SmallList (k n : ℕ) (xs : List ℕ) : Prop :=
  xs.length ≤ n ∧ ∀ x ∈ xs, x ≤ k

private def SmallPiles (k n : ℕ) (ps : List (List ℕ)) : Prop :=
  ps.length ≤ n ∧ ∀ p ∈ ps, SmallList k n p

private def SmallPosition (k n : ℕ) (c : Position) : Prop :=
  SmallList k n c.1 ∧ c.2.1.length ≤ n ∧ work c ≤ n ∧
    ∀ x ∈ c.2.1.flatten ++ c.2.2, x ≤ k

private def SmallMove (k n : ℕ) (m : MoveData) : Prop :=
  let (tag, x, tail, (idx, h, fpre, fpost, q), tpre, tpost, p) := m
  tag ≤ 3 ∧ x ≤ k ∧ SmallList k n tail ∧ idx ≤ n ∧ h ≤ k ∧
    SmallList k n fpre ∧ SmallList k n fpost ∧ q ≤ k ^ 2 ∧
    SmallPiles k n tpre ∧ SmallPiles k n tpost ∧ SmallList k n p

private theorem emptyMove_small (k n : ℕ) : SmallMove k n emptyMove := by
  simp [SmallMove, emptyMove, SmallList, SmallPiles]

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

private theorem small_segment {α : Type} {P : α → Prop} {n : ℕ} {xs pre post : List α}
    {a : α} (h : xs = pre ++ a :: post)
    (hlen : xs.length ≤ n) (hp : ∀ x ∈ xs, P x) :
    (pre.length ≤ n ∧ ∀ x ∈ pre, P x) ∧ P a ∧
      (post.length ≤ n ∧ ∀ x ∈ post, P x) := by
  subst xs
  simp only [List.length_append, List.length_cons] at hlen
  refine ⟨⟨by omega, fun x hx => hp x (List.mem_append_left _ hx)⟩,
    hp a (by simp), ⟨by omega, fun x hx => hp x (by simp [hx])⟩⟩

private theorem quotient_le {k j a x q : ℕ} (hk : 0 < k) (hj : j < k) (ha : a < k)
    (he : (j + 1) * (a + 1) = x + k * q) : q ≤ k ^ 2 := by
  have hb : (j + 1) * (a + 1) ≤ k ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (Nat.le_mul_of_pos_left q hk).trans (by omega)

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

private theorem move_complete {k n : ℕ} {src : Row} {d : Position} (hk : 0 < k)
    (hflen : src.1.1.length < k) (hsmall : SmallPosition k n src.1) (hs : Step k src.1 d) :
    ∃ m, moveCheck.accepts (k, src, (d, m)) ∧ SmallMove k n m := by
  have hstock := smallStock hsmall
  have htab := smallTableau hsmall
  rcases hs with ⟨x, tail, j, a, hs, hj, ha, hx, rfl⟩ |
    ⟨x, tail, j, p, hs, hj, rfl⟩ |
    ⟨x, p, j, f, a, hj, hf, ha, hx, rfl⟩
  · obtain ⟨pre, post, hlen, hsplit⟩ := split_exists hj
    obtain ⟨q, hq⟩ := rank_quot hx
    obtain ⟨hp, ha', hpost⟩ := small_segment hsplit hsmall.1.1 hsmall.1.2
    obtain ⟨_, hx', htail⟩ := small_segment (pre := []) hs hstock.1 hstock.2
    have hjk : j < k := by simp [hsplit] at hflen; omega
    refine ⟨(0, x, tail, (j, a, pre, post, q), [], [], []), ?_, ?_⟩
    swap
    · exact ⟨by decide, hx', htail, hlen ▸ hp.1, ha', hp, hpost,
        quotient_le hk hjk ha hq, by simp [SmallPiles], by simp [SmallPiles],
        by simp [SmallList]⟩
    rw [moveCheck_spec]
    refine Or.inl ⟨rfl, ⟨hs, rfl⟩, ⟨hlen, ha, ⟨hx ▸ Nat.succ_pos _, not_lt.mpr hx'⟩,
      hq, hsplit, ?_⟩, rfl⟩
    change src.1.1.set j (a + 1) = _
    rw [hsplit, ← hlen]
    exact (split_get_set pre post a (a + 1)).2
  · obtain ⟨pre, post, hlen, hsplit⟩ := split_exists hj
    obtain ⟨hp, hpile, hpost⟩ := small_segment hsplit htab.1 htab.2
    obtain ⟨_, hx', htail⟩ := small_segment (pre := []) hs hstock.1 hstock.2
    refine ⟨(1, x, tail, (0, 0, [], [], 0), pre, post, p), ?_, ?_⟩
    swap
    · simpa [SmallMove, SmallList, SmallPiles] using
        (show x ≤ k ∧ SmallList k n tail ∧ SmallPiles k n pre ∧ SmallPiles k n post ∧
          SmallList k n p from ⟨hx', htail, hp, hpost, hpile⟩)
    rw [moveCheck_spec]
    refine Or.inr (Or.inl ⟨rfl, ⟨hs, rfl⟩, rfl, hsplit, ?_⟩)
    change (src.1.2.1.set j (x :: p)) = _
    rw [hsplit, ← hlen]
    exact (split_get_set pre post p (x :: p)).2
  · obtain ⟨tpre, tpost, htlen, htsplit⟩ := split_exists hj
    obtain ⟨fpre, fpost, hflen', hfsplit⟩ := split_exists hf
    obtain ⟨q, hq⟩ := rank_quot hx
    obtain ⟨hp, ha', hpost⟩ := small_segment hfsplit hsmall.1.1 hsmall.1.2
    obtain ⟨htp, hpile, htpost⟩ := small_segment htsplit htab.1 htab.2
    obtain ⟨_, hx', hpile'⟩ := small_segment (pre := []) (xs := x :: p) rfl hpile.1 hpile.2
    have hm := hflen
    rw [hfsplit, List.length_append, List.length_cons, hflen'] at hm
    have hjk : f < k := by omega
    refine ⟨(2, x, [], (f, a, fpre, fpost, q), tpre, tpost, p), ?_, ?_⟩
    swap
    · exact ⟨by decide, hx', by simp [SmallList], hflen' ▸ hp.1, ha', hp, hpost,
        quotient_le hk hjk ha hq, htp, htpost, hpile'⟩
    rw [moveCheck_spec]
    refine Or.inr (Or.inr (Or.inl ⟨rfl, ⟨hflen', ha, ⟨hx ▸ Nat.succ_pos _, not_lt.mpr hx'⟩,
      hq, hfsplit, ?_⟩, rfl, htsplit, ?_⟩))
    · change src.1.1.set f (a + 1) = _
      rw [hfsplit, ← hflen']
      exact (split_get_set fpre fpost a (a + 1)).2
    · change src.1.2.1.set j p = _
      rw [htsplit, ← htlen]
      exact (split_get_set tpre tpost (x :: p) p).2

private def validRank : Check (ℕ × ℕ) :=
  (Check.lt (Field.const 0) Field.self.snd).both
    (Check.neg (Check.lt Field.self.fst Field.self.snd))

private def validPile : Check (ℕ × List ℕ) :=
  Check.all Field.self.fst Field.self.snd validRank

private def shapeCheck : Check (CalculationSolitaireInstance × ℕ) :=
  let input : Field (CalculationSolitaireInstance × ℕ) _ := Field.self
  let k := input.fst.fst
  let f := input.fst.snd.fst
  let p := input.fst.snd.snd.fst
  let t := input.fst.snd.snd.snd
  let s := input.snd
  (Check.length f s).both ((Check.lt (Field.const 0) s).both ((Check.lt s k).both
    ((Check.all k f validRank).both
      ((Check.length p s).both ((Check.all k p validPile).both (Check.all k t validRank))))))

private def finishCheck : Check (ℕ × Position) :=
  let input : Field (ℕ × Position) _ := Field.self
  let k := input.fst
  let f := input.snd.fst
  let p := input.snd.snd.fst
  let t := input.snd.snd.snd
  (Check.all k f (Check.eqNat Field.self.fst Field.self.snd)).both
    ((Check.all (Field.const 0) p (Check.length Field.self.snd Field.self.fst)).both
      (Check.length t (Field.const 0)))

private def gameCheck : Check (CalculationSolitaireInstance × GameData) :=
  let input : Field (CalculationSolitaireInstance × GameData) _ := Field.self
  let i := input.fst
  let s := input.snd.fst
  let rows := input.snd.snd.fst
  let last := input.snd.snd.snd
  let start := i.snd.pair (Field.const emptyMove)
  (Check.pre (i.pair s) shapeCheck).both ((Check.pre (i.fst.pair last.fst) finishCheck).both
    (Check.zip i.fst (start.cons rows) (rows.append (last.cons (Field.const []))) moveCheck))

private theorem gameCheck_spec (i : CalculationSolitaireInstance) (s : ℕ) (rows : List Row)
    (last : Row) :
    gameCheck.accepts (i, s, rows, last) ↔
      (i.2.1.length = s ∧ 0 < s ∧ s < i.1 ∧ (∀ a ∈ i.2.1, 1 ≤ a ∧ a ≤ i.1) ∧
        i.2.2.1.length = s ∧ (∀ a ∈ i.2.2.1.flatten ++ i.2.2.2, 1 ≤ a ∧ a ≤ i.1)) ∧
      ((∀ a ∈ last.1.1, a = i.1) ∧ (∀ p ∈ last.1.2.1, p = []) ∧ last.1.2.2 = []) ∧
      List.Forall₂ (fun a b => moveCheck.accepts (i.1, a, b))
        ((i.2, emptyMove) :: rows) (rows ++ [last]) := by
  simp only [gameCheck, shapeCheck, finishCheck, validRank, validPile, Check.pre, Check.both,
    Check.all, Check.length, Check.lt, Check.neg, Check.eqNat, Check.zip, Field.self, Field.fst,
    Field.snd, Field.pair, Field.cons, Field.append, Field.const, id_eq, List.length_eq_zero_iff,
    not_lt, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero, List.mem_append, List.mem_flatten]
  constructor
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅, hp, ht⟩, ⟨hf, he, hz⟩, hr⟩
    refine ⟨⟨h₁, h₂, h₃, h₄, h₅, ?_⟩, ⟨fun a ha => (hf a ha).symm, he, hz⟩, hr⟩
    rintro a (⟨p, hp', ha⟩ | ha)
    · exact hp p hp' a ha
    · exact ht a ha
  · rintro ⟨⟨h₁, h₂, h₃, h₄, h₅, hc⟩, ⟨hf, he, hz⟩, hr⟩
    exact ⟨⟨h₁, h₂, h₃, h₄, h₅, fun p hp a ha => hc a (Or.inl ⟨p, hp, ha⟩),
      fun a ha => hc a (Or.inr ha)⟩, ⟨fun a ha => (hf a ha).symm, he, hz⟩, hr⟩

private theorem chain_trans {α : Type} {r : α → α → Prop} [IsTrans α r]
    {a b : α} {xs : List α} (h : List.Forall₂ r (a :: xs) (xs ++ [b])) : r a b := by
  induction xs generalizing a with
  | nil => exact (List.forall₂_cons.mp h).1
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall₂_cons.mp h
    exact _root_.trans hx (ih ht)

private theorem game_sound {i : CalculationSolitaireInstance} {w : GameData}
    (hp : i.1.Prime) (h : gameCheck.accepts (i, w)) :
    WellFormed i ∧ CalculationSolitaireFeasible i := by
  obtain ⟨s, rows, last⟩ := w
  obtain ⟨⟨hs, hpos, hlt, hsize, hl, hcards⟩, ⟨hf, ht, hz⟩, htrace⟩ :=
    (gameCheck_spec i s rows last).mp h
  have hplay : Relation.ReflTransGen (Step i.1) i.2 last.1 :=
    chain_trans (r := fun a b : Row => Relation.ReflTransGen (Step i.1) a.1 b.1)
      (htrace.imp fun _ _ h => move_sound h)
  have hsk : i.2.1.length < i.1 := hs ▸ hlt
  obtain ⟨hflen, htlen, -, -⟩ := play_invariants hplay hp hsk hsize
  refine (playable_iff i).mpr ⟨⟨hp, hs ▸ hpos, hsk, hsize, hl.trans hs.symm, hcards⟩, ?_⟩
  have he : last.1 = (List.replicate i.2.1.length i.1, List.replicate i.2.2.1.length [], []) :=
    Prod.ext ((List.eq_replicate_length.mpr hf).trans (congrArg (List.replicate · i.1) hflen))
      (Prod.ext ((List.eq_replicate_length.mpr ht).trans (congrArg (List.replicate · []) htlen)) hz)
  exact he ▸ hplay

private theorem certify_chain {k n : ℕ} (hk : 0 < k) {cs : List Position} {start : Row}
    (hf : start.1.1.length < k) (hp : SmallPosition k n start.1)
    (h : (start.1 :: cs).IsChain (Step k)) :
    ∃ rows : List Row, rows.map Prod.fst = cs ∧
      List.Forall₂ (fun a b => moveCheck.accepts (k, a, b))
        (start :: rows) (rows ++ [(cs.getLastD start.1, emptyMove)]) ∧
      SmallPosition k n (cs.getLastD start.1) ∧
      ∀ r ∈ rows, SmallPosition k n r.1 ∧ SmallMove k n r.2 := by
  induction cs generalizing start with
  | nil =>
    refine ⟨[], rfl, List.Forall₂.cons ?_ List.Forall₂.nil, hp, by simp⟩
    exact (moveCheck_spec ..).mpr (Or.inr (Or.inr (Or.inr rfl)))
  | cons d cs ih =>
    obtain ⟨hd, hc⟩ := List.isChain_cons_cons.mp h
    have hdp := step_small hd hp
    obtain ⟨m, hm, hb⟩ := move_complete hk hf hp hd
    obtain ⟨rows, hmap, hrows, hlast, hfit⟩ :=
      ih (start := (d, m)) ((step_lengths hd).1 ▸ hf) hdp hc
    refine ⟨(d, m) :: rows, by simp [hmap], ?_, ?_, ?_⟩
    · simp only [List.cons_append, List.getLastD_cons]
      exact List.Forall₂.cons hm hrows
    · simpa only [List.getLastD_cons] using hlast
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hdp, hb⟩
      · exact hfit r hr

private theorem game_complete {i : CalculationSolitaireInstance} {n : ℕ}
    (h : WellFormed i ∧ CalculationSolitaireFeasible i) (hb : SmallPosition i.1 n i.2) :
    ∃ w : GameData, gameCheck.accepts (i, w) ∧ w.1 ≤ n ∧ w.2.1.length ≤ n ∧
      SmallPosition i.1 n w.2.2.1 ∧ SmallMove i.1 n w.2.2.2 ∧
      ∀ r ∈ w.2.1, SmallPosition i.1 n r.1 ∧ SmallMove i.1 n r.2 := by
  obtain ⟨⟨hp, hs, hlt, hf, hl, hc⟩, hplay⟩ := (playable_iff i).mp h
  obtain ⟨cs, hcs, hlast, hlen⟩ := play_trace hplay
  obtain ⟨rows, hmap, hrows, hlastb, hfit⟩ :=
    certify_chain hp.pos (start := (i.2, emptyMove)) hlt hb hcs
  refine ⟨(i.2.1.length, rows, cs.getLastD i.2, emptyMove), ?_, hb.1.1, ?_,
    hlastb, emptyMove_small _ _, hfit⟩
  · apply (gameCheck_spec ..).mpr
    refine ⟨⟨rfl, hs, hlt, hf, hl, hc⟩, ?_, hrows⟩
    change (∀ a ∈ (cs.getLastD i.2).1, a = i.1) ∧
      (∀ p ∈ (cs.getLastD i.2).2.1, p = []) ∧ (cs.getLastD i.2).2.2 = []
    rw [hlast]
    simp [List.mem_replicate]
  · rw [← hmap, List.length_map] at hlen
    exact (le_trans (Nat.le_add_right _ _) hlen).trans hb.2.2.1

-- A line in a modular exponentiation trace records exponent, residue, and quotient.
private abbrev PowerLine := ℕ × ℕ × ℕ
private abbrev PowerTrace := PowerLine × List PowerLine

private def powerUnit : PowerLine := (0, 1, 0)

private def powerEdge : Check ((ℕ × ℕ) × PowerLine × PowerLine) :=
  let input : Field ((ℕ × ℕ) × PowerLine × PowerLine) _ := Field.self
  let k := input.fst.fst
  let a := input.fst.snd
  let p := input.snd.fst
  let q := input.snd.snd
  let two := Field.const 2
  let one := Field.const 1
  let e := q.fst.mul two
  let square := q.snd.fst.mul q.snd.fst
  let total := p.snd.fst.add (k.mul p.snd.snd)
  ((Check.eqNat p.fst q.fst).both (Check.eqNat p.snd.fst q.snd.fst)).either
    ((Check.lt p.snd.fst k).both
      (((Check.eqNat p.fst e).both (Check.eqNat total square)).either
        ((Check.eqNat p.fst (e.add one)).both (Check.eqNat total (square.mul a)))))

private def powerCheck : Check (ℕ × ℕ × ℕ × PowerTrace) :=
  let x : Field (ℕ × ℕ × ℕ × PowerTrace) _ := Field.self
  let hd := x.snd.snd.snd.fst
  let tl := x.snd.snd.snd.snd
  (Check.eqNat x.snd.snd.fst hd.fst).both
    ((Check.lt hd.snd.fst x.fst).both
      (Check.zip (x.fst.pair x.snd.fst) (hd.cons tl)
        (tl.append (Field.const [powerUnit])) powerEdge))

private theorem power_edge_cast {k a : ℕ} {p q : PowerLine}
    (hs : powerEdge.accepts ((k, a), p, q)) (h : (q.2.1 : ZMod k) = (a : ZMod k) ^ q.1) :
    (p.2.1 : ZMod k) = (a : ZMod k) ^ p.1 := by
  change (p.1 = q.1 ∧ p.2.1 = q.2.1) ∨ (p.2.1 < k ∧
    ((p.1 = q.1 * 2 ∧ p.2.1 + k * p.2.2 = q.2.1 * q.2.1) ∨
      (p.1 = q.1 * 2 + 1 ∧ p.2.1 + k * p.2.2 = q.2.1 * q.2.1 * a))) at hs
  have cast {m n : ℕ} (he : m + k * p.2.2 = n) : (m : ZMod k) = n := by
    simpa using congrArg (fun x : ℕ => (x : ZMod k)) he
  rcases hs with ⟨he, hr⟩ | ⟨_, ⟨he, hr⟩ | ⟨he, hr⟩⟩
  · simpa [he, hr] using h
  · simpa [he, pow_mul, pow_two, h] using cast hr
  · simpa [he, pow_succ, pow_mul, pow_two, h] using cast hr

private theorem power_sound {k a e : ℕ} {p : PowerTrace}
    (h : powerCheck.accepts (k, a, e, p)) :
    (p.1.2.1 : ZMod k) = (a : ZMod k) ^ e := by
  change e = p.1.1 ∧ p.1.2.1 < k ∧ List.Forall₂ (fun b c => powerEdge.accepts ((k, a), b, c))
    (p.1 :: p.2) (p.2 ++ [powerUnit]) at h
  rw [h.1]
  have aux (hd : PowerLine) (tl : List PowerLine)
      (ht : List.Forall₂ (fun b c => powerEdge.accepts ((k, a), b, c))
        (hd :: tl) (tl ++ [powerUnit])) : (hd.2.1 : ZMod k) = (a : ZMod k) ^ hd.1 := by
    induction tl generalizing hd with
    | nil => exact power_edge_cast (List.forall₂_cons.mp ht).1 (by simp [powerUnit])
    | cons b tl ih =>
      exact power_edge_cast (List.forall₂_cons.mp ht).1 (ih b (List.forall₂_cons.mp ht).2)
  exact aux _ _ h.2.2

private def boundedLine (m : ℕ) (p : PowerLine) : Prop :=
  p.1 ≤ m ∧ p.2.1 ≤ m ∧ p.2.2 ≤ m

private theorem power_complete {k a e : ℕ} (hk : 1 < k) (ha : a < k) (he : e ≤ k)
    (fuel : ℕ) (hbit : e < 2 ^ fuel) :
    ∃ p : PowerTrace, powerCheck.accepts (k, a, e, p) ∧ p.1.2.1 < k ∧
      p.2.length ≤ fuel ∧ ∀ r ∈ p.1 :: p.2, boundedLine (k ^ 3) r := by
  have unitBound : ∀ r ∈ [powerUnit], boundedLine (k ^ 3) r := by
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨Nat.zero_le _, pow_pos (by omega : 0 < k) _, Nat.zero_le _⟩
  induction fuel generalizing e with
  | zero =>
    have : e = 0 := by simp at hbit; omega
    subst e
    refine ⟨(powerUnit, []), ⟨rfl, hk, .cons (Or.inl ⟨rfl, rfl⟩) .nil⟩, hk, by simp, unitBound⟩
  | succ fuel ih =>
    by_cases hzero : e = 0
    · subst e
      refine ⟨(powerUnit, []), ⟨rfl, hk, .cons (Or.inl ⟨rfl, rfl⟩) .nil⟩, hk, by simp, unitBound⟩
    have he' : e / 2 < 2 ^ fuel := by rw [pow_succ] at hbit; omega
    obtain ⟨⟨b, tl⟩, hb, hbk, htl, hbl⟩ := ih (e := e / 2) (by omega) he'
    have hbe : e / 2 = b.1 := hb.1
    let sq := b.2.1 * b.2.1
    let w := if e % 2 = 0 then sq else sq * a
    let r := w % k
    let q := w / k
    have hrk : r < k := Nat.mod_lt _ (by omega)
    have hrq : r + k * q = w := Nat.mod_add_div _ _
    have hpow : k ≤ k ^ 3 := by
      calc
        k = k ^ 1 := by simp
        _ ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have hw : w ≤ k ^ 3 := by
      have hs : sq ≤ k * k := Nat.mul_le_mul hbk.le hbk.le
      change (if e % 2 = 0 then sq else sq * a) ≤ _
      split
      · exact hs.trans (by simpa [pow_succ] using
          Nat.mul_le_mul_left (k * k) (show 1 ≤ k by omega))
      · simpa [pow_succ] using Nat.mul_le_mul hs ha.le
    have hestep : powerEdge.accepts ((k, a), (e, r, q), b) := by
      change (e = b.1 ∧ r = b.2.1) ∨ (r < k ∧
        ((e = b.1 * 2 ∧ r + k * q = sq) ∨ (e = b.1 * 2 + 1 ∧ r + k * q = sq * a)))
      apply Or.inr
      refine ⟨hrk, ?_⟩
      by_cases hb0 : e % 2 = 0
      · exact Or.inl ⟨by omega, by simpa [w, hb0] using hrq⟩
      · exact Or.inr ⟨by omega, by simpa [w, hb0] using hrq⟩
    refine ⟨((e, r, q), b :: tl), ⟨rfl, hrk, List.Forall₂.cons hestep hb.2.2⟩, hrk,
      by simpa using htl, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨he.trans hpow, hrk.le.trans hpow, (Nat.div_le_self _ _).trans hw⟩
    · exact hbl p hp

-- Each node checks Lucas's criterion using nodes for the listed prime factors.
private abbrev FactorLine := ℕ × ℕ × ℕ × PowerTrace
private abbrev PrimeLine := ℕ × ℕ × PowerTrace × List FactorLine × ℕ

private def factorEdge : Check (ℕ × FactorLine × FactorLine) :=
  let input : Field (ℕ × FactorLine × FactorLine) _ := Field.self
  let a := input.snd.fst.snd.snd.fst
  let b := input.snd.snd
  Check.eqNat (a.mul b.fst) b.snd.snd.fst

private def factorCheck : Check ((ℕ × ℕ) × FactorLine) :=
  let input : Field ((ℕ × ℕ) × FactorLine) _ := Field.self
  let p := input.fst.fst
  let a := input.fst.snd
  let q := input.snd.fst
  let e := input.snd.snd.fst
  let trace := input.snd.snd.snd.snd
  ((Check.lt (Field.const 1) q).both (Check.lt q p)).both
    ((Check.eqNat ((e.mul q).add (Field.const 1)) p).both
      ((Check.pre (p.pair (a.pair (e.pair trace))) powerCheck).both
        (Check.neg (Check.eqNat trace.fst.snd.fst (Field.const 1)))))

private def unusedPower : PowerTrace := (powerUnit, [])

private def primeLineCheck : Check (List PrimeLine × PrimeLine) :=
  let input : Field (List PrimeLine × PrimeLine) _ := Field.self
  let p := input.snd.fst
  let a := input.snd.snd.fst
  let tr := input.snd.snd.snd.fst
  let fs := input.snd.snd.snd.snd.fst
  let m := input.snd.snd.snd.snd.snd
  let last := (Field.const 1).pair
    ((Field.const 0).pair (m.pair (Field.const unusedPower)))
  let table := input.fst
  let links := Check.all table fs
    (Check.any Field.self.snd.fst Field.self.fst
      (Check.eqNat Field.self.fst Field.self.snd.fst))
  ((Check.lt (Field.const 1) p).both ((Check.lt a p).both
    ((Check.eqNat (m.add (Field.const 1)) p).both
      ((Check.pre (p.pair (a.pair (m.pair tr))) powerCheck).both
        ((Check.eqNat tr.fst.snd.fst (Field.const 1)).both
          ((Check.all (p.pair a) fs factorCheck).both (links.both
            (Check.zip (Field.const 0)
              ((Field.const (1, 0, 1, unusedPower)).cons fs)
              (fs.append (last.cons (Field.const []))) factorEdge)))))))).either
    (Check.eqNat p (Field.const 3))

private def primeCheck : Check (ℕ × List PrimeLine) :=
  (Check.any Field.self.fst Field.self.snd (Check.eqNat Field.self.fst Field.self.snd.fst)).both
    (Check.all Field.self.snd Field.self.snd primeLineCheck)

private theorem factor_product {n : ℕ} {a b : FactorLine} {fs : List FactorLine}
    (h : List.Forall₂ (fun a b => factorEdge.accepts (n, a, b)) (a :: fs) (fs ++ [b])) :
    a.2.2.1 * (fs.map Prod.fst).prod * b.1 = b.2.2.1 := by
  induction fs generalizing a with
  | nil => simpa [factorEdge, Check.eqNat, Field.mul, Field.self, Field.fst, Field.snd] using
      (List.forall₂_cons.mp h).1
  | cons c fs ih =>
    obtain ⟨hc, ht⟩ := List.forall₂_cons.mp h
    change a.2.2.1 * c.1 = c.2.2.1 at hc
    rw [List.map_cons, List.prod_cons, ← Nat.mul_assoc, hc]
    exact ih ht

private theorem primeLine_spec (table : List PrimeLine) (line : PrimeLine) :
    primeLineCheck.accepts (table, line) ↔
      let (p, a, tr, fs, m) := line
      p = 3 ∨
      (1 < p ∧ a < p ∧ m + 1 = p ∧ powerCheck.accepts (p, a, m, tr) ∧ tr.1.2.1 = 1 ∧
        (∀ z ∈ fs, factorCheck.accepts ((p, a), z)) ∧
        (∀ z ∈ fs, ∃ child ∈ table, z.1 = child.1) ∧
        List.Forall₂ (fun a b => factorEdge.accepts (0, a, b))
          ((1, 0, 1, unusedPower) :: fs) (fs ++ [(1, 0, m, unusedPower)])) :=
  or_comm

private theorem prime_sound {k : ℕ} {table : List PrimeLine}
    (h : primeCheck.accepts (k, table)) : k.Prime := by
  change (∃ c ∈ table, k = c.1) ∧ ∀ c ∈ table, primeLineCheck.accepts (table, c) at h
  have nodes : ∀ p, ∀ c ∈ table, c.1 = p → p.Prime := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      rintro ⟨v, a, tr, fs, m⟩ hc rfl
      rcases (primeLine_spec ..).mp (h.2 _ hc) with rfl |
        ⟨hp, ha, hm, hpow, hr, hfs, hlinks, hprod⟩
      · exact (by decide : Nat.Prime 3)
      · have hm' : m = v - 1 := by omega
        have ht := power_sound hpow
        rw [hr, hm'] at ht
        apply lucas_primality v (a : ZMod v) (by simpa using ht.symm)
        intro q hq hd
        have hfprod : (fs.map Prod.fst).prod = v - 1 := by
          simpa [hm'] using factor_product hprod
        rw [← hfprod] at hd
        obtain ⟨j, hj, hdiv⟩ := hq.prime.exists_mem_multiset_dvd
          (s := (fs.map Prod.fst : Multiset ℕ)) hd
        obtain ⟨⟨b, e, ac, ft⟩, hz, hb⟩ := List.mem_map.mp hj
        change b = j at hb
        subst j
        have hf := hfs (b, e, ac, ft) hz
        change (1 < b ∧ b < v) ∧ (e * b + 1 = v) ∧
          powerCheck.accepts (v, a, e, ft) ∧ ¬ft.1.2.1 = 1 at hf
        obtain ⟨child, hchild, heq⟩ := hlinks (b, e, ac, ft) hz
        have hbp := ih b hf.1.2 child hchild heq.symm
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hbp).mp hdiv
        have he : e = (v - 1) / q := by
          have he' : e * q = v - 1 := by omega
          rw [← he', Nat.mul_div_cancel _ hq.pos]
        rw [← he, ← power_sound hf.2.2.1]
        intro hcast
        have hbound : ft.1.2.1 < v := hf.2.2.1.2.1
        let modulusGtOne : Fact (1 < v) := ⟨hp⟩
        have := congrArg ZMod.val hcast
        exact hf.2.2.2 (by simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hbound,
          ZMod.val_one] using this)
  obtain ⟨c, hc, he⟩ := h.1
  exact nodes k c hc he.symm

private def smallPower (n fuel : ℕ) (tr : PowerTrace) : Prop :=
  tr.2.length ≤ fuel ∧ ∀ r ∈ tr.1 :: tr.2, boundedLine (n ^ 3) r

private def smallNode (n fuel : ℕ) (z : PrimeLine) : Prop :=
  z.1 ≤ n ∧ z.2.1 ≤ n ∧ smallPower n fuel z.2.2.1 ∧
    z.2.2.2.2 ≤ n ∧ z.2.2.2.1.length ≤ fuel ∧
    ∀ f ∈ z.2.2.2.1, f.1 ≤ n ∧ f.2.1 ≤ n ∧ f.2.2.1 ≤ n ∧ smallPower n fuel f.2.2.2

private theorem sum_log_le_prod (xs : List ℕ) (h : ∀ x ∈ xs, 0 < x) :
    2 ^ (xs.map Nat.log2).sum ≤ xs.prod := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    apply Nat.mul_le_mul
    · exact Nat.log2_self_le (h x (by simp)).ne'
    · exact ih fun a ha => h a (by simp [ha])

private theorem factor_rows {n a : ℕ} (hn : 1 < n) (ha : a < n) (fuel : ℕ)
    (hbit : n < 2 ^ fuel)
    (test : ∀ q, q.Prime → q ∣ n - 1 →
      (a : ZMod n) ^ ((n - 1) / q) ≠ 1)
    (factors : List ℕ) (hpr : ∀ q ∈ factors, q.Prime)
    (hdv : ∀ q ∈ factors, q ∣ n - 1) (initial : FactorLine)
    (hb : initial.2.2.1 * factors.prod ≤ n - 1) (hi : 0 < initial.2.2.1) :
    ∃ fs : List FactorLine, fs.map Prod.fst = factors ∧
      (∀ f ∈ fs, factorCheck.accepts ((n, a), f) ∧ f.1 ≤ n ∧ f.2.1 ≤ n ∧
        f.2.2.1 ≤ n ∧ smallPower n fuel f.2.2.2) ∧
      List.Forall₂ (fun x y => factorEdge.accepts (0, x, y))
        (initial :: fs) (fs ++ [(1, 0, initial.2.2.1 * factors.prod, unusedPower)]) := by
  induction factors generalizing initial with
  | nil =>
    refine ⟨[], rfl, by simp, List.Forall₂.cons ?_ .nil⟩
    rfl
  | cons q qs ih =>
    have hq := hpr q (by simp)
    have hqdiv := hdv q (by simp)
    have hql := Nat.le_of_dvd (by omega : 0 < n - 1) hqdiv
    let e := (n - 1) / q
    have hel : e ≤ n := (Nat.div_le_self ..).trans (Nat.sub_le ..)
    have he : e * q + 1 = n := by
      have h := Nat.div_mul_cancel hqdiv
      change e * q = n - 1 at h
      omega
    obtain ⟨tr, htr, htbound, htlen, htrows⟩ :=
      power_complete hn ha hel fuel (hel.trans_lt hbit)
    have hres : tr.1.2.1 ≠ 1 := by
      intro heq
      have h := power_sound htr
      rw [heq] at h
      exact test q hq hqdiv (by simpa [e] using h.symm)
    let f : FactorLine := (q, e, initial.2.2.1 * q, tr)
    have hprod : f.2.2.1 * qs.prod = initial.2.2.1 * (q :: qs).prod := by
      simp [f, Nat.mul_assoc]
    have hpos : 0 < f.2.2.1 := Nat.mul_pos hi hq.pos
    obtain ⟨fs, hmap, hfs, hedge⟩ := ih (fun q hq => hpr q (by simp [hq]))
      (fun q hq => hdv q (by simp [hq])) f (hprod ▸ hb) hpos
    refine ⟨f :: fs, by simp [f, hmap], ?_, ?_⟩
    swap
    · apply List.Forall₂.cons (by rfl)
      exact hprod ▸ hedge
    intro b hbmem
    rcases List.mem_cons.mp hbmem with rfl | hmem
    · have hprodpos : 0 < qs.prod := by
        apply List.prod_pos
        intro x hx
        exact (hpr x (by simp [hx])).pos
      have hqn : q < n := by omega
      exact ⟨⟨⟨hq.one_lt, hqn⟩, he, htr, hres⟩, hqn.le, hel,
        (Nat.le_mul_of_pos_right _ hprodpos).trans ((hprod ▸ hb).trans (Nat.sub_le ..)),
        htlen, htrows⟩
    · exact hfs b hmem

private theorem prime_node {n : ℕ} (hn : n.Prime) (fuel : ℕ) (hbit : n < 2 ^ fuel) :
    ∃ c : PrimeLine, c.1 = n ∧ smallNode n fuel c ∧
      c.2.2.2.1.map Prod.fst = (n - 1).primeFactorsList ∧
      ∀ table, (∀ q ∈ (n - 1).primeFactorsList, ∃ child ∈ table, q = child.1) →
        primeLineCheck.accepts (table, c) := by
  have hpos := Nat.sub_pos_of_lt hn.one_lt
  let modulusNonzero : NeZero n := ⟨hn.ne_zero⟩
  let modulusGtOne : Fact (1 < n) := ⟨hn.one_lt⟩
  obtain ⟨g, hg, hproper⟩ := reverse_lucas_primality n hn
  let a := g.val
  have ha : a < n := ZMod.val_lt g
  have hcast : (a : ZMod n) = g := ZMod.natCast_zmod_val g
  have ht : ∀ q, q.Prime → q ∣ n - 1 → (a : ZMod n) ^ ((n - 1) / q) ≠ 1 := by
    simpa only [hcast] using hproper
  obtain ⟨tr, htr, hr, htl, htrb⟩ :=
    power_complete hn.one_lt ha (Nat.sub_le n 1) fuel ((Nat.sub_le n 1).trans_lt hbit)
  have hone : tr.1.2.1 = 1 := by
    have h := power_sound htr
    rw [hcast, hg] at h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr, ZMod.val_one] using congrArg ZMod.val h
  let ps := (n - 1).primeFactorsList
  have hProd : ps.prod = n - 1 := Nat.prod_primeFactorsList hpos.ne'
  obtain ⟨fs, hmap, hfs, he⟩ := factor_rows hn.one_lt ha fuel hbit ht ps
    (fun _ => Nat.prime_of_mem_primeFactorsList) (fun _ => Nat.dvd_of_mem_primeFactorsList)
    (1, 0, 1, unusedPower) (by simp [hProd]) (by decide)
  have hlen : fs.length ≤ fuel := by
    have hlog := sum_log_le_prod ps fun q hq => (Nat.prime_of_mem_primeFactorsList hq).pos
    have hlogCount (qs : List ℕ) (hq : ∀ q ∈ qs, 2 ≤ q) :
        qs.length ≤ (qs.map Nat.log2).sum := by
      induction qs with
      | nil => simp
      | cons x xs ih =>
        have hx := hq x (by simp)
        have hlogx : 1 ≤ x.log2 := (Nat.le_log2 (by omega : x ≠ 0)).mpr hx
        have hrest := ih (fun v hv => hq v (by simp [hv]))
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    have hsum := hlogCount ps fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le
    have hc := (Nat.pow_le_pow_right (by decide : 0 < 2) hsum).trans hlog
    rw [hProd] at hc
    have hpw : 2 ^ ps.length < 2 ^ fuel := hc.trans_lt ((Nat.sub_le n 1).trans_lt hbit)
    have hl := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hpw
    simpa [← hmap] using hl.le
  refine ⟨(n, a, tr, fs, n - 1), rfl,
    ⟨le_rfl, ha.le, ⟨htl, htrb⟩, Nat.sub_le .., hlen, fun f hf => (hfs f hf).2⟩, hmap,
    fun table hlinks => ?_⟩
  apply (primeLine_spec ..).mpr
  exact Or.inr ⟨hn.one_lt, ha, by omega, htr, hone, fun f hf => (hfs f hf).1,
    fun f hf => hlinks _ (by
      change f.1 ∈ ps
      rw [← hmap]
      exact List.mem_map_of_mem hf), by simpa [hProd] using he⟩

private theorem smallNode_mono {n m f : ℕ} (h : n ≤ m) {z : PrimeLine}
    (hz : smallNode n f z) : smallNode m f z := by
  have liftPower {t : PowerTrace} (ht : smallPower n f t) : smallPower m f t :=
    ⟨ht.1, fun a ha =>
      let hb := ht.2 a ha
      let hp := Nat.pow_le_pow_left h 3
      ⟨hb.1.trans hp, hb.2.1.trans hp, hb.2.2.trans hp⟩⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hz
  refine ⟨h₁.trans h, h₂.trans h, liftPower h₃, h₄.trans h, h₅, fun a ha => ?_⟩
  obtain ⟨ha, hb, hc, hd⟩ := h₆ a ha
  exact ⟨ha.trans h, hb.trans h, hc.trans h, liftPower hd⟩

private theorem primeLine_mono {a b : List PrimeLine} (h : ∀ c ∈ a, c ∈ b)
    {c : PrimeLine} (hc : primeLineCheck.accepts (a, c)) : primeLineCheck.accepts (b, c) := by
  obtain ⟨n, g, tr, fs, m⟩ := c
  rcases (primeLine_spec ..).mp hc with hp | ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  · exact (primeLine_spec ..).mpr (Or.inl hp)
  refine (primeLine_spec ..).mpr (Or.inr ⟨h₁, h₂, h₃, h₄, h₅, h₆, ?_, h₈⟩)
  intro f hf
  obtain ⟨z, hz, he⟩ := h₇ f hf
  exact ⟨z, h z hz, he⟩

private theorem prime_tree {n : ℕ} (hn : n.Prime) (fuel : ℕ) (hbit : n < 2 ^ fuel) :
    ∃ t : List PrimeLine, primeCheck.accepts (n, t) ∧
      t.length + 1 ≤ 2 * n.log2 ∧ ∀ z ∈ t, smallNode n fuel z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn3 : n = 3
    · subst n
      let z : PrimeLine := (3, 0, unusedPower, [], 0)
      refine ⟨[z], ⟨⟨z, List.mem_cons_self, rfl⟩, ?_⟩, by decide, ?_⟩
      · intro c hc
        obtain rfl := List.mem_singleton.mp hc
        exact (primeLine_spec ..).mpr (Or.inl rfl)
      · intro c hc
        obtain rfl := List.mem_singleton.mp hc
        simp [z, smallNode, smallPower, unusedPower, boundedLine, powerUnit]
    obtain ⟨c, hc, hcb, hmap, hlocal⟩ := prime_node hn fuel hbit
    let ps := (n - 1).primeFactorsList
    have hpos := Nat.sub_pos_of_lt hn.one_lt
    have hProd : ps.prod = n - 1 := Nat.prod_primeFactorsList hpos.ne'
    have htrees : ∀ q ∈ ps, ∃ t : List PrimeLine, primeCheck.accepts (q, t) ∧
        t.length + 1 ≤ 2 * q.log2 ∧ ∀ z ∈ t, smallNode n fuel z := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactorsList hq
      have hqn := Nat.le_of_dvd hpos (Nat.dvd_of_mem_primeFactorsList hq)
      obtain ⟨t, hs, hl, hb⟩ := ih q (by omega) hqp (by omega)
      exact ⟨t, hs, hl, fun z hz => smallNode_mono (by omega) (hb z hz)⟩
    have combineTrees (qs : List ℕ) (ht : ∀ q ∈ qs, ∃ t : List PrimeLine,
        primeCheck.accepts (q, t) ∧ t.length + 1 ≤ 2 * q.log2 ∧
        ∀ z ∈ t, smallNode n fuel z) :
        ∃ ts : List PrimeLine,
          (∀ q ∈ qs, ∃ c ∈ ts, q = c.1) ∧
          (∀ c ∈ ts, primeLineCheck.accepts (ts, c) ∧ smallNode n fuel c) ∧
          ts.length + qs.length ≤ 2 * (qs.map Nat.log2).sum := by
      induction qs with
      | nil => exact ⟨[], by simp⟩
      | cons q qs ih =>
        obtain ⟨t, h, hl, hb⟩ := ht q (by simp)
        obtain ⟨ts, he, ht', hlen⟩ := ih fun q hq => ht q (by simp [hq])
        have hh : (∃ c ∈ t, q = c.1) ∧ ∀ c ∈ t, primeLineCheck.accepts (t, c) := h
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

private abbrev Certificate := GameData × List PrimeLine
private abbrev VerifierInput := CalculationSolitaireInstance × Certificate

private def certificateCheck : Check VerifierInput :=
  (Check.pre (Field.self.fst.pair Field.self.snd.fst) gameCheck).both
    (Check.pre (Field.self.fst.fst.pair Field.self.snd.snd) primeCheck)

private def verify (q : Bits × Bits) : Bool :=
  let s := delimit q.1 ++ q.2
  (bitDecode (α := VerifierInput) s).isSome && certificateCheck.run s

private theorem verify_poly : IsPolyTime verify := by
  have hdec : PolyDecodable VerifierInput := by
    unfold VerifierInput Certificate GameData Row MoveData FoundationChange TableauChange
      PrimeLine FactorLine PowerTrace PowerLine CalculationSolitaireInstance Position
    repeat first
      | apply polyDecodable_prod
      | apply polyDecodable_list
      | exact polyDecodable_nat
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hs := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw (IsPolyTime.combine Bool.and (hdec _ hs) (hs.comp certificateCheck.poly)) ?_
  rintro ⟨x, w⟩
  simp only [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl,
    Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private theorem verify_spec {x w : Bits} :
    verify (x, w) = true ↔
      ∃ (i : CalculationSolitaireInstance) (c : Certificate),
        bitDecode x = some i ∧ bitDecode w = some c ∧ certificateCheck.accepts (i, c) := by
  have raw : ∀ (i : CalculationSolitaireInstance) (c : Certificate),
      bitDecode (delimit x ++ w) = some (i, c) ↔ bitDecode x = some i ∧ bitDecode w = some c := by
    intro i c
    constructor
    · intro h
      simpa using decode_pair_fields h
    · rintro ⟨hi, hc⟩
      exact Field.decode_pair_raw hi hc
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨⟨i, c⟩, hd⟩ := Option.isSome_iff_exists.mp h₁
    exact ⟨i, c, (raw i c).mp hd |>.1, (raw i c).mp hd |>.2,
      (certificateCheck.correct hd).mp h₂⟩
  · rintro ⟨i, c, hi, hc, hok⟩
    have hd := (raw i c).mpr ⟨hi, hc⟩
    simp [verify, hd, (certificateCheck.correct hd).mpr hok]

private def codeSize {α : Type} [BitstringEncoding α] (a : α) : ℕ := (bitEncode a).length

private theorem size_pair {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (a : A) (b : B) :
    codeSize (a, b) = 2 * codeSize a + 1 + codeSize b := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, length_delimit]
  rfl

private theorem size_list {A : Type} [BitstringEncoding A] (xs : List A) (n m : ℕ)
    (hlen : xs.length ≤ n) (hm : ∀ x ∈ xs, codeSize x ≤ m) :
    codeSize xs ≤ n * (2 * m + 1) := by
  change ((xs.map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten, List.map_map, List.map_map]
  have h := List.sum_le_length_nsmul _ (2 * m + 1) (by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have hh := hm x hx
    change (delimit (bitEncode x)).length ≤ _
    rw [length_delimit]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _)
  exact h.trans (by simpa [smul_eq_mul] using Nat.mul_le_mul_right (2 * m + 1) hlen)

private theorem polynomial_bound {k n : ℕ} (hn : 0 < n) (hk : 1 < k) (hbit : k < 2 ^ n)
    {g : GameData} {ts : List PrimeLine}
    (hs : g.1 ≤ n) (hlen : g.2.1.length ≤ n)
    (hpos : SmallPosition k n g.2.2.1) (hmv : SmallMove k n g.2.2.2)
    (hrows : ∀ r ∈ g.2.1, SmallPosition k n r.1 ∧ SmallMove k n r.2)
    (ht : ts.length ≤ 2 * n) (hts : ∀ z ∈ ts, smallNode k n z) :
    codeSize (g, ts) ≤ 10000 * (n + 1) ^ 4 := by
  let B := 3 * n + 1
  let L := n * (2 * B + 1)
  let T := n * (2 * L + 1)
  have hk3 : k ^ 3 < 2 ^ (3 * n) := by
    rw [Nat.mul_comm 3 n, pow_mul]
    exact (pow_lt_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (3 : ℕ) ≠ 0)).mpr hbit
  have hnk : k ≤ k ^ 3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < k) (by decide : 1 ≤ 3)
  have hnk2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have num {v : ℕ} (hv : v ≤ k ^ 3) : codeSize v ≤ B := by
    rw [codeSize, BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr (hv.trans_lt hk3)).trans (by simp [B])
  have numN {v : ℕ} (hv : v ≤ n) : codeSize v ≤ B := by
    rw [codeSize, BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr (hv.trans_lt (Nat.lt_two_pow_self (n := n)))).trans (by simp [B]; omega)
  have numT {v : ℕ} (hv : v ≤ 3) : codeSize v ≤ B := by
    rw [codeSize, BinaryNatEncoding.length_bitEncode]
    have := Nat.size_le_size hv
    change v.size ≤ 2 at this
    simp [B]
    omega
  have smallList {xs : List ℕ} (h : SmallList k n xs) : codeSize xs ≤ L :=
    size_list xs n B h.1 fun v hv => num ((h.2 v hv).trans hnk)
  have smallPiles {xs : List (List ℕ)} (h : SmallPiles k n xs) : codeSize xs ≤ T :=
    size_list xs n L h.1 fun v hv => smallList (h.2 v hv)
  have posBound {c : Position} (h : SmallPosition k n c) : codeSize c ≤ 3 * L + 2 * T + 2 := by
    have h₁ := smallList h.1
    have h₂ := smallPiles (smallTableau h)
    have h₃ := smallList (smallStock h)
    obtain ⟨f, t, s⟩ := c
    simp only [size_pair] at *
    omega
  have moveBound {m : MoveData} (h : SmallMove k n m) :
      codeSize m ≤ 14 * B + 11 * L + 4 * T + 14 := by
    obtain ⟨tag, x, tail, ⟨idx, a, fp, fq, q⟩, tp, tq, p⟩ := m
    obtain ⟨h₀, hx, ht, hi, ha, hf₁, hf₂, hq, hp₁, hp₂, hp⟩ := h
    have h₀ := numT h₀
    have hx := num (hx.trans hnk)
    have ht := smallList ht
    have hi := numN hi
    have ha := num (ha.trans hnk)
    have hf₁ := smallList hf₁
    have hf₂ := smallList hf₂
    have hq := num (hq.trans hnk2)
    have hp₁ := smallPiles hp₁
    have hp₂ := smallPiles hp₂
    have hp := smallList hp
    simp only [size_pair]
    omega
  let R := 18 * B + 20 * L + 12 * T + 30
  have rowBound {r : Row} (hp : SmallPosition k n r.1) (hm : SmallMove k n r.2) :
      codeSize r ≤ R := by
    have h₁ := posBound hp
    have h₂ := moveBound hm
    obtain ⟨c, m⟩ := r
    simp only [size_pair, R]
    dsimp only at *
    omega
  have hG : codeSize g ≤ 2 * B + 2 * (n * (2 * R + 1)) + R + 2 := by
    have hr := size_list g.2.1 n R hlen (fun r hr => rowBound (hrows r hr).1 (hrows r hr).2)
    have hs := numN hs
    have he := rowBound hpos hmv
    obtain ⟨s, rows, last⟩ := g
    simp only [size_pair]
    dsimp only at *
    omega
  have lineBound {p : PowerLine} (hp : boundedLine (k ^ 3) p) :
      codeSize p ≤ 5 * B + 2 := by
    obtain ⟨a, b, c⟩ := p
    simpa only [size_pair] using (show 2 * codeSize a + 1 +
      (2 * codeSize b + 1 + codeSize c) ≤ 5 * B + 2 by
        have ha := num hp.1
        have hb := num hp.2.1
        have hc := num hp.2.2
        dsimp only at *
        omega)
  let P := 2 * (5 * B + 2) + 1 + n * (2 * (5 * B + 2) + 1)
  have powerBound {p : PowerTrace} (hp : smallPower k n p) : codeSize p ≤ P := by
    have ha := lineBound (hp.2 _ (List.mem_cons_self ..))
    have hb := size_list p.2 n (5 * B + 2) hp.1
      (fun r hr => lineBound (hp.2 r (List.mem_cons_of_mem _ hr)))
    obtain ⟨a, b⟩ := p
    simp only [size_pair, P]
    dsimp only at *
    omega
  let F := 6 * B + 3 + P
  have factorBound (r : FactorLine) (h₁ : r.1 ≤ k) (h₂ : r.2.1 ≤ k) (h₃ : r.2.2.1 ≤ k)
      (h₄ : smallPower k n r.2.2.2) : codeSize r ≤ F := by
    have h₁ := num (h₁.trans hnk)
    have h₂ := num (h₂.trans hnk)
    have h₃ := num (h₃.trans hnk)
    have h₄ := powerBound h₄
    obtain ⟨a, b, c, t⟩ := r
    simp only [size_pair, F]
    dsimp only at *
    omega
  let Q := 5 * B + 2 * P + 2 * (n * (2 * F + 1)) + 4
  have primeBound {z : PrimeLine} (hz : smallNode k n z) : codeSize z ≤ Q := by
    obtain ⟨hp, ha, htr, hm, hlen, hfs⟩ := hz
    have hp := num (hp.trans hnk)
    have ha := num (ha.trans hnk)
    have hm := num (hm.trans hnk)
    have htr := powerBound htr
    have hf := size_list z.2.2.2.1 n F hlen fun r hr =>
      let h := hfs r hr
      factorBound r h.1 h.2.1 h.2.2.1 h.2.2.2
    obtain ⟨p, a, tr, fs, m⟩ := z
    simp only [size_pair, Q]
    dsimp only at *
    omega
  have ht := size_list ts (2 * n) Q ht (fun z hz => primeBound (hts z hz))
  rw [size_pair]
  have hh := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hG) 1) ht
  refine hh.trans ?_
  dsimp [B, L, T, R, P, F, Q]
  nlinarith [Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 4)]

private theorem input_bounds {x : Bits} {i : CalculationSolitaireInstance}
    (hi : bitDecode x = some i) (hw : WellFormed i) :
    let n := 4 * (x.length + 1)
    i.1 < 2 ^ n ∧ SmallPosition i.1 n i.2 := by
  obtain ⟨k, f, p, s⟩ := i
  obtain ⟨hk, hrest⟩ := decode_pair_fields hi
  obtain ⟨hf, hrest⟩ := decode_pair_fields hrest
  obtain ⟨hp, hs⟩ := decode_pair_fields hrest
  have hx₁ := length_frames x
  have hx₂ := length_frames (afterFrame x)
  have hx₃ := length_frames (afterFrame (afterFrame x))
  have hK := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    (Option.some.inj hk : decodeNat (firstFrame x) = k), BinaryNatEncoding.length_encodeNat] at hK
  have hF := decoded_list_length_le hf
  have hP := decoded_list_length_le hp
  have hS := decoded_list_length_le hs
  have hflat := sum_le_of_decode List.length (fun _ _ => decoded_list_length_le) hp
  rw [← List.length_flatten] at hflat
  dsimp only [SmallPosition, SmallList, work]
  exact ⟨Nat.size_le.mp (by omega), ⟨by omega, fun v hv => (hw.2.2.2.1 v hv).2⟩,
    by omega, by omega, fun v hv => (hw.2.2.2.2.2.1 v hv).2⟩

/-- **GENERALIZED CALCULATION SOLITAIRE belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem calculationSolitaire_mem_NP :
    calculationSolitaireDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10000 * (Polynomial.C 4 * (Polynomial.X + 1) + 1) ^ 4,
    verify, verify_poly, fun x => ?_⟩
  constructor
  · intro hx
    cases hi : bitDecode (α := CalculationSolitaireInstance) x with
    | none => simp [calculationSolitaireDec, hi] at hx
    | some i =>
      have h : WellFormed i ∧ CalculationSolitaireFeasible i := by
        simpa [calculationSolitaireDec, hi] using hx
      obtain ⟨hb, hp⟩ := input_bounds hi h.1
      let n := 4 * (x.length + 1)
      obtain ⟨g, hg, hs, hlen, hpos, hmv, hrows⟩ := game_complete h hp
      obtain ⟨t, ht, htlen, hts⟩ := prime_tree h.1.1 n hb
      have hlog : i.1.log2 < n :=
        (Nat.log2_lt h.1.1.ne_zero).mpr hb
      refine ⟨bitEncode (g, t), ?_, (verify_spec (x := x)).mpr
        ⟨i, (g, t), hi, bitDecode_bitEncode _, hg, ht⟩⟩
      simpa [n, codeSize, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow] using
        polynomial_bound (by omega : 0 < n) h.1.1.one_lt hb hs hlen hpos hmv hrows
          (show t.length ≤ 2 * n by omega) hts
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, ⟨g, t⟩, hi, hc, hok⟩ := (verify_spec (x := x)).mp hw
    have h : WellFormed i ∧ CalculationSolitaireFeasible i :=
      game_sound (prime_sound hok.2) hok.1
    simpa [calculationSolitaireDec, hi] using h

end MetaMathlibExt.Complexity.NPComplete.CalculationSolitaire
