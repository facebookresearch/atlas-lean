/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62.Seeds
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic words that determine themselves

For each generator of a free group of rank at least three this module defines a periodic sequence of
letters, a *tape*. A period of it starts with the generator itself and otherwise consists of copies
of one finite word and of runs of one fixed generator, whose lengths identify the tape and the place
in the period. The tapes yield a `Seed` for a coding (`exists_seed`).
-/

namespace MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted

open FreeGroup hiding map_one map_mul map_inv

variable {n : ℕ}

/-! ### Streams of letters and their lines -/

/-- A letter for every integer. -/
private abbrev Stream (n : ℕ) : Type := ℤ → Letter n

/-- The stream is legal: none of its letters is the inverse of the letter before it. -/
private def Legal (d : Stream n) : Prop := ∀ t, invLetter (d (t - 1)) ≠ d t

/-- The stream run through backwards: its letter at `i` is the inverse of the letter of `d` at
`-i - 1`. -/
private def mirror (d : Stream n) : Stream n := fun i => invLetter (d (-i - 1))

/-- If `d` is legal, then so is `mirror d`. -/
private lemma mirror_legal {d : Stream n} (h : Legal d) : Legal (mirror d) := by
  intro t
  unfold mirror
  rw [show -(t - 1) - 1 = -t by omega]
  simpa [invLetter] using Ne.symm (h (-t))

/-- If `d` is regular with error `b`, then so is `mirror d`. -/
private lemma mirror_regular {d : Stream n} {b : ℕ} (h : IsRegular d b) :
    IsRegular (mirror d) b := by
  intro i j k hk hlen a c hac
  obtain ⟨f, hf, hg⟩ := h (-j) (-i) k hk (by omega) c a hac.symm
  refine ⟨fun t => -f t, fun x y hxy => hf (neg_injective hxy), fun t => ?_⟩
  obtain ⟨hi, hj, h₁, h₂⟩ := hg t
  dsimp only
  refine ⟨by omega, by omega, ?_, ?_⟩
  · unfold mirror; rw [show -(-f t - 1) - 1 = f t by omega, h₂]; simp [invLetter]
  · unfold mirror; rw [neg_neg]; exact h₁

/-- The element read on the first `k` letters of the stream from the index `0` on. -/
private def walkUp (d : Stream n) : ℕ → FreeRank n
  | 0 => 1
  | k + 1 => walkUp d k * FreeGroup.mk [d k]

/-- The inverse of the element read on the `k` letters of the stream just before the index `0`. -/
private def walkDown (d : Stream n) : ℕ → FreeRank n
  | 0 => 1
  | k + 1 => walkDown d k * (FreeGroup.mk [d (Int.negSucc k)])⁻¹

/-- The path in the free group that is at `1` at the index `0` and goes from its place at `i` to its
place at `i + 1` by the letter `d i`. -/
private def walk (d : Stream n) : ℤ → FreeRank n
  | .ofNat m => walkUp d m
  | .negSucc m => walkDown d (m + 1)

/-- The place of the path at `i + 1` is its place at `i` times the letter `d i`. -/
private lemma walk_step (d : Stream n) (i : ℤ) :
    walk d (i + 1) = walk d i * FreeGroup.mk [d i] := by
  cases i with
  | ofNat k => rfl
  | negSucc k =>
    rw [show Int.negSucc k + 1 = -(k : ℤ) by omega]
    cases k with
    | zero =>
      change (1 : FreeRank n) = 1 * (FreeGroup.mk [d (-1)])⁻¹ * FreeGroup.mk [d (-1)]
      rw [inv_mul_cancel_right]
    | succ k =>
      change walk d (Int.negSucc k) = walk d (Int.negSucc k) *
        (FreeGroup.mk [d (Int.negSucc (k + 1))])⁻¹ * FreeGroup.mk [d (Int.negSucc (k + 1))]
      rw [inv_mul_cancel_right]

/-- Two functions `v` and `w` on the integers with `v (i + 1) = v i * d i` and
`w (i + 1) = w i * d i` for all `i` are equal if they agree at `0`. -/
private lemma walk_unique (d : Stream n) (v w : ℤ → FreeRank n)
    (hv : ∀ i, v (i + 1) = v i * FreeGroup.mk [d i])
    (hw : ∀ i, w (i + 1) = w i * FreeGroup.mk [d i]) (h : v 0 = w 0) (i : ℤ) : v i = w i := by
  induction i using Int.induction_on with
  | zero => exact h
  | succ k ih => rw [hv, hw, ih]
  | pred k ih =>
    apply mul_right_cancel (b := FreeGroup.mk [d (-(k : ℤ) - 1)])
    rw [← hv, ← hw, sub_add_cancel, ih]

/-- The path of `mirror d` is at `i` where the path of `d` is at `-i`. -/
private lemma walk_mirror (d : Stream n) (i : ℤ) : walk (mirror d) i = walk d (-i) := by
  refine walk_unique (mirror d) _ (fun j => walk d (-j)) (walk_step _) ?_ rfl i
  intro j
  have h := walk_step d (-j - 1)
  rw [sub_add_cancel] at h
  rw [show -(j + 1) = -j - 1 by omega, h]
  exact (mul_inv_cancel_right _ _).symm

/-- If `d` is legal and `i < j`, then the direction from the place of the path at `i` to its place
at `j` is `d i`. -/
private lemma walk_forward {d : Stream n} (hd : Legal d) (i j : ℤ) (h : i < j) :
    direction (walk d i) (walk d j) = some (d i) := by
  by_cases he : i + 1 = j
  · subst j; rw [direction, walk_step, inv_mul_cancel_left]; rfl
  have ht := walk_forward hd (i + 1) j (by omega)
  rw [walk_step, direction, mul_inv_rev, mul_assoc] at ht
  by_contra hh
  have heq := (head?_inv_letter_mul_iff (d i) ((walk d i)⁻¹ * walk d j)).mpr hh
  rw [ht, Option.some.injEq] at heq
  exact hd (i + 1) (by rw [add_sub_cancel_right]; exact heq.symm)
termination_by (j - i).toNat
decreasing_by omega

/-- The line of a legal stream `d`: its labels are `d` and its vertices `walk d`. -/
private def streamLine (d : Stream n) (h : Legal d) : Line n where
  label := d
  vertex := walk d
  step := walk_step d
  forward := walk_forward h
  backward i j hij := by
    have ht := walk_forward (mirror_legal h) (-i) (-j) (by omega)
    rwa [walk_mirror, walk_mirror, neg_neg, neg_neg, mirror, neg_neg] at ht
  proper := h

/-- If `d` has the period `P`, then multiplication by `walk d P` on the left adds `P` to the indices
of the vertices of the line of `d`. -/
private lemma isTranslatedBy_walk (d : Stream n) (h : Legal d) (P : ℤ) (hp : ∀ i, d (i + P) = d i) :
    (streamLine d h).IsTranslatedBy (walk d P) P := by
  intro i
  refine walk_unique d (fun j => walk d (j + P)) (fun j => walk d P * walk d j) ?_ ?_ ?_ i
  · intro j; rw [show j + 1 + P = j + P + 1 by omega, walk_step, hp]
  · intro j; rw [walk_step, mul_assoc]
  · rw [zero_add, show walk d 0 = 1 from rfl, mul_one]

/-- If the `k` letters of `d` from the index `x` on are the letters of `f` at `0`, …, `k - 1`, then
`walk d (x + k) = walk d x * walk f k`. -/
private lemma walk_add {d f : Stream n} (x : ℤ) (k : ℕ)
    (h : ∀ j : ℤ, 0 ≤ j → j < k → d (x + j) = f j) : walk d (x + k) = walk d x * walk f k := by
  induction k with
  | zero => simp [show walk f 0 = 1 from rfl]
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, walk_step, walk_step, ih (by intros; apply h <;> omega),
      h _ (by omega) (by omega), mul_assoc]

/-! ### Fillers -/

/-- A filler of rank `n`: two different generators `main` and `edge`, a number
`mult ≥ 100000 * (n + turnCount n + 1)` and a stream, whose letters from `0` to
`turnCount n * mult - 1` we call a cell. A cell begins and ends with `edge`, and none of its letters
is the inverse of the letter before it. For any two different letters `a` and `c` there are
`mult - 6` different positions in the cell, other than the first, that carry `c` and are preceded by
the inverse of `a`. -/
private structure Filler (n : ℕ) where
  /-- The generator that fills the runs. -/
  main : Letter n
  /-- The generator at both ends of a cell. -/
  edge : Letter n
  main_sign : main.2 = true
  edge_sign : edge.2 = true
  diff : main ≠ edge
  /-- The length of a cell divided by `turnCount n`. -/
  mult : ℕ
  large : 100000 * (n + turnCount n + 1) ≤ mult
  /-- The stream whose first letters form the cell. -/
  stream : Stream n
  start : stream 0 = edge
  stop : stream (↑(turnCount n * mult) - 1) = edge
  ok : ∀ j, 0 < j → j < ↑(turnCount n * mult) → invLetter (stream (j - 1)) ≠ stream j
  rich : ∀ a c, a ≠ c → ∃ f : ℤ → ℤ, ∀ j, 0 ≤ j → j < (mult : ℤ) - 6 →
    0 < f j ∧ f j < ↑(turnCount n * mult) ∧ invLetter (stream (f j - 1)) = a ∧ stream (f j) = c ∧
      ∀ k, 0 ≤ k → k < (mult : ℤ) - 6 → f j = f k → j = k

/-- The inverse of the inverse of a letter is the letter. -/
private lemma invLetter_invLetter (d : Letter n) : invLetter (invLetter d) = d := by
    simp [invLetter]

/-- No letter is its own inverse. -/
private lemma invLetter_ne (d : Letter n) : invLetter d ≠ d := by simp [invLetter, Prod.ext_iff]

/-- The inverse of `a` at even indices and `b` at odd ones. -/
private def alternate (a b : Letter n) (t : ℤ) : Letter n := if t % 2 = 0 then invLetter a else b

/-- If `a ≠ b`, then `alternate a b` is legal. -/
private lemma alternate_legal {a b : Letter n} (h : a ≠ b) (t : ℤ) :
    invLetter (alternate a b (t - 1)) ≠ alternate a b t := by
  by_cases ht : t % 2 = 0
  · have hx : (t - 1) % 2 ≠ 0 := by omega
    simp only [alternate, ite_eq_left ht, ite_eq_right hx]
    exact fun e => h (by simpa [invLetter_invLetter] using congrArg invLetter e.symm)
  · have hx : (t - 1) % 2 = 0 := by omega
    simpa [alternate, ht, hx, invLetter_invLetter]

/-- If `n ≥ 3`, then for all letters `a` and `b` there is a letter `d` that is not the inverse of
`a` and whose inverse is not `b`. -/
private lemma exists_letter_between (hn : 3 ≤ n) (a b : Letter n) :
    ∃ d : Letter n, invLetter a ≠ d ∧ invLetter d ≠ b := by
  obtain ⟨d, ha, hb⟩ := exists_letter_ne_ne hn (some (invLetter a)) (some (invLetter b))
  refine ⟨d, fun h => ha (congrArg some h.symm), fun h => hb ?_⟩
  rw [← h, invLetter_invLetter]

/-- Let `n ≥ 3`, `a ≠ b` and `t ≥ 10`. Then there is a stream with the letter `Y` at `0` and at
`t - 1`, in which no letter at an index from `1` to `t - 1` is the inverse of the letter before it,
and which agrees with `alternate a b` at the indices from `2` to `t - 3`. -/
private lemma exists_tile (hn : 3 ≤ n) (Y a b : Letter n) (hab : a ≠ b) (t : ℤ) (ht : 10 ≤ t) :
    ∃ w : Stream n, w 0 = Y ∧ w (t - 1) = Y ∧ (∀ j, 0 < j → j < t → invLetter (w (j - 1)) ≠ w j) ∧
      ∀ j, 2 ≤ j → j ≤ t - 3 → w j = alternate a b j := by
  obtain ⟨p, hp, hp'⟩ := exists_letter_between hn Y (alternate a b 2)
  obtain ⟨q, hq, hq'⟩ := exists_letter_between hn (alternate a b (t - 3)) Y
  let w := fun j : ℤ => if j = 0 ∨ j = t - 1 then Y else if j = 1 then p else
    if j = t - 2 then q else alternate a b j
  have h₁ : w 0 = Y := by simp [w]
  have h₂ : w (t - 1) = Y := by simp [w]
  have h₃ : w 1 = p := by unfold w; split_ifs <;> first | rfl | omega
  have h₄ : w (t - 2) = q := by unfold w; split_ifs <;> first | rfl | omega
  have h₅ (j : ℤ) (hj : 2 ≤ j) (hj' : j ≤ t - 3) : w j = alternate a b j := by
    unfold w; split_ifs <;> first | rfl | omega
  refine ⟨w, h₁, h₂, ?_, h₅⟩
  intro j hj hj'
  by_cases e : j = 1
  · rw [e, h₃, sub_self, h₁]; exact hp
  by_cases e' : j = 2
  · rw [e', h₅ 2 (by omega) (by omega), show (2 : ℤ) - 1 = 1 by rfl, h₃]; exact hp'
  by_cases f : j = t - 1
  · rw [f, h₂, show t - 1 - 1 = t - 2 by omega, h₄]; exact hq'
  by_cases f' : j = t - 2
  · rw [f', h₄, show t - 2 - 1 = t - 3 by omega, h₅ _ (by omega) (by omega)]; exact hq
  rw [h₅ (j - 1) (by omega) (by omega), h₅ j (by omega) (by omega)]; exact alternate_legal hab j

/-- If `0 ≤ m < t`, then `q * t + m` has the quotient `q` and the remainder `m` on division by
`t`. -/
private lemma ediv_emod_eq {t : ℤ} (ht : 0 < t) (q m : ℤ) (hm : 0 ≤ m) (hm' : m < t) :
    (q * t + m) / t = q ∧ (q * t + m) % t = m :=
  (Int.ediv_emod_unique ht).2 ⟨by ring, hm, hm'⟩

/-- Let `t > 0`. Suppose that every stream `w q` has the letter `Y` at `0` and at `t - 1`, and that
none of its letters at an index from `1` to `t - 1` is the inverse of the letter before it. Then the
stream whose letter at `j` is that of `w (j / t)` at `j % t` is legal. -/
private lemma legal_of_blocks (t : ℤ) (ht : 0 < t) (Y : Letter n) (w : ℤ → Stream n)
    (h : ∀ q, w q 0 = Y ∧ w q (t - 1) = Y ∧ ∀ j, 0 < j → j < t → invLetter (w q (j - 1)) ≠ w q j) :
    Legal (fun j => w (j / t) (j % t)) := by
  intro j
  let q := j / t
  let r := j % t
  have hr : 0 ≤ r := Int.emod_nonneg _ ht.ne'
  have hr' : r < t := Int.emod_lt_of_pos _ ht
  have hj : j = q * t + r := by
    simpa [q, r, mul_comm, add_comm] using (Int.emod_add_ediv_mul j t).symm
  change invLetter (w ((j - 1) / t) ((j - 1) % t)) ≠ w q r
  by_cases he : r = 0
  · have hh : j - 1 = (q - 1) * t + (t - 1) := by rw [sub_mul, one_mul]; omega
    obtain ⟨h₁, h₂⟩ := ediv_emod_eq ht (q - 1) (t - 1) (by omega) (by omega)
    rw [hh, h₁, h₂, (h _).2.1, he, (h _).1]; exact invLetter_ne _
  · have hh : j - 1 = q * t + (r - 1) := by omega
    obtain ⟨h₁, h₂⟩ := ediv_emod_eq ht q (r - 1) (by omega) (by omega)
    rw [hh, h₁, h₂]; exact (h q).2.2 r (by omega) hr'

/-- If `n ≥ 3`, then there is a filler of rank `n`. -/
private lemma nonempty_filler (hn : 3 ≤ n) : Nonempty (Filler n) := by
  classical
  let X : Letter n := (⟨0, by omega⟩, true)
  let Y : Letter n := (⟨1, by omega⟩, true)
  let T := 100000 * (n + turnCount n + 1)
  let t : ℤ := T
  have ht : 10 ≤ t := by unfold t T; omega
  have ht' : 0 < t := by omega
  have hd : 0 < turnCount n := Nat.mul_pos (by omega) (by omega)
  let U := (Finset.univ : Finset (Letter n)).offDiag
  have hu : Fintype.card ↥U = turnCount n := by
    rw [Fintype.card_coe, Finset.offDiag_card, Finset.card_univ]
    simp [Letter, turnCount, Nat.mul_sub, Nat.mul_comm]
  let E : ↥U ≃ Fin (turnCount n) := Fintype.equivFinOfCardEq hu
  let key := fun k : ℤ => (E.symm ⟨k.toNat % turnCount n, Nat.mod_lt _ hd⟩).val
  have hkey (k : ℤ) : (key k).1 ≠ (key k).2 :=
    (Finset.mem_offDiag.mp (E.symm ⟨k.toNat % turnCount n, Nat.mod_lt _ hd⟩).property).2.2
  have onto (a b : Letter n) (hab : a ≠ b) : ∃ q : ℤ, 0 ≤ q ∧ q < turnCount n ∧ key q = (a, b) := by
    let z : ↥U := ⟨(a, b), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩⟩
    refine ⟨(E z).val, by omega, by exact_mod_cast (E z).isLt, ?_⟩
    unfold key
    simp [Nat.mod_eq_of_lt (E z).isLt, z]
  choose w hw using fun q => exists_tile hn Y _ _ (hkey q) t ht
  let d := fun j : ℤ => w (j / t) (j % t)
  have hword (q r : ℤ) (hr : 0 ≤ r) (hr' : r < t) : d (q * t + r) = w q r := by
    obtain ⟨h₁, h₂⟩ := ediv_emod_eq ht' q r hr hr'
    unfold d; rw [h₁, h₂]
  refine ⟨⟨X, Y, rfl, rfl, by simp [X, Y, Fin.ext_iff], T, le_rfl, d, ?_, ?_, ?_, ?_⟩⟩
  · simpa [d] using (hw 0).1
  · rw [show (↑(turnCount n * T) : ℤ) - 1 = ((turnCount n : ℤ) - 1) * t + (t - 1) by
      rw [Nat.cast_mul, sub_mul, one_mul]; unfold t; omega, hword _ _ (by omega) (by omega)]
    exact (hw _).2.1
  · exact fun j _ _ => legal_of_blocks t ht' Y w (fun q =>
      ⟨(hw q).1, (hw q).2.1, (hw q).2.2.1⟩) j
  · intro a c hac
    obtain ⟨q, hq, hq', hqk⟩ := onto a c hac
    obtain ⟨p, hp, hp', hpk⟩ := onto (invLetter c) (invLetter a) (fun he =>
      hac (by simpa only [invLetter_invLetter] using congrArg invLetter he.symm))
    let base := fun j : ℤ => if j % 2 = 0 then q else p
    let f := fun j : ℤ => base j * t + (j + 3)
    refine ⟨f, fun j hj hj' => ?_⟩
    change j < t - 6 at hj'
    have hbase : 0 ≤ base j ∧ base j < turnCount n := by unfold base; split <;> omega
    have hlow := mul_nonneg hbase.1 ht'.le
    have hhigh := mul_le_mul_of_nonneg_right (show base j + 1 ≤ turnCount n by omega) ht'.le
    rw [add_mul, one_mul] at hhigh
    have hd' (z : ℤ) (hz : 2 ≤ z) (hz' : z ≤ t - 3) :
        d (base j * t + z) = alternate (key (base j)).1 (key (base j)).2 z := by
      rw [hword _ _ (by omega) (by omega)]; exact (hw _).2.2.2 _ hz hz'
    refine ⟨by unfold f; omega, by
      rw [Nat.cast_mul]; change f j < (turnCount n : ℤ) * t; unfold f; omega, ?_⟩
    rw [show f j - 1 = base j * t + (j + 2) by unfold f; omega,
      show f j = base j * t + (j + 3) from rfl, hd' _ (by omega) (by omega),
      hd' _ (by omega) (by omega)]
    have hmatch : invLetter (alternate (key (base j)).1 (key (base j)).2 (j + 2)) = a ∧
        alternate (key (base j)).1 (key (base j)).2 (j + 3) = c := by
      by_cases h : j % 2 = 0
      · simp [base, h, hqk, alternate, show (j + 2) % 2 = 0 by omega, show (j + 3) % 2 ≠ 0 by omega,
          invLetter_invLetter]
      · simp [base, h, hpk, alternate, show (j + 3) % 2 = 0 by omega, invLetter_invLetter]
    refine ⟨hmatch.1, hmatch.2, ?_⟩
    intro k hk hk' he
    change k < t - 6 at hk'
    have eq := congrArg (fun z : ℤ => z % t) he
    change (base j * t + (j + 3)) % t = (base k * t + (k + 3)) % t at eq
    rw [(ediv_emod_eq ht' _ _ (by omega : 0 ≤ j + 3) (by omega)).2,
      (ediv_emod_eq ht' _ _ (by omega : 0 ≤ k + 3) (by omega)).2] at eq
    omega

/-! ### Tapes: one stream for each generator -/

namespace Filler
variable (F₀ : Filler n)

/-- The length `turnCount n * mult` of a cell, as a natural number. -/
private def size : ℕ := turnCount n * F₀.mult

/-- The length of a cell, as an integer. -/
private def cellLen : ℤ := F₀.size

/-- The number `1000 * (turnCount n + 1)`, the length of a chunk divided by that of a cell. -/
private def cellCount (n : ℕ) : ℤ := 1000 * ((turnCount n : ℤ) + 1)

/-- The length of a chunk: `cellCount n` times that of a cell. -/
private def chunkLen : ℤ := cellCount n * F₀.cellLen

/-- The period of the tapes: 10000 times the length of a chunk. -/
private def periodLen : ℤ := 10000 * F₀.chunkLen

/-- The error in the regularity of the tapes: 100 times the length of a cell. -/
private def error : ℕ := 100 * F₀.size

/-- The length of the intervals that identify a tape: 6 times the length of a chunk. -/
private def width : ℤ := 6 * F₀.chunkLen

/-- The number `9 * F₀.cellLen + 2 * (10000 * i + q % 10000)`. The first `F₀.runLen i q` letters of
the chunk `q` of the tape of `i` are `main`, except that the very first is the generator `i` if `q`
is a multiple of 10000. -/
private def runLen (i : Fin n) (q : ℤ) : ℤ := 9 * F₀.cellLen + 2 * (10000 * i.val + q % 10000)

/-- The letter at the position `r` of the chunk `q` of the tape of `i`. Below the position
`F₀.runLen i q` it is `main`, except at the position `0` if `q` is a multiple of 10000, where it is
the generator `i`. The next `F₀.cellLen` positions carry one cell, the following ones below
`12 * F₀.cellLen` carry `main`, and from there on the letter is that of the stream of the filler at
`r % F₀.cellLen`. -/
private def chunk (i : Fin n) (q r : ℤ) : Letter n :=
  if r < F₀.runLen i q then
    if r = 0 ∧ q % 10000 = 0 then (i, true) else F₀.main
  else if r < F₀.runLen i q + F₀.cellLen then F₀.stream (r - F₀.runLen i q)
  else if r < 12 * F₀.cellLen then F₀.main else F₀.stream (r % F₀.cellLen)

/-- The tape of the generator `i`: the stream whose letter at `z` is the one at the position
`z % F₀.chunkLen` of the chunk `z / F₀.chunkLen`. -/
private def tape (i : Fin n) (z : ℤ) : Letter n := F₀.chunk i (z / F₀.chunkLen) (z % F₀.chunkLen)

/-- If `n > 0`, then the length of a cell is at least `100000 * (n + turnCount n + 1)`. -/
private lemma le_cellLen (i : Fin n) : 100000 * ((n : ℤ) + turnCount n + 1) ≤ F₀.cellLen := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun he => by have := i.isLt; omega)
  have hd : 1 ≤ turnCount n := Nat.mul_pos (by omega) (by omega)
  have he := F₀.large.trans (Nat.le_mul_of_pos_left _ hd)
  unfold cellLen size
  exact_mod_cast he

/-- If `n > 0`, then a cell has more than 10 letters. -/
private lemma ten_lt_cellLen (i : Fin n) : 10 < F₀.cellLen := by have := F₀.le_cellLen i; omega

/-- If `n > 0`, then a chunk has at least the length of 1000 cells. -/
private lemma mul_cellLen_le_chunkLen (i : Fin n) : 1000 * F₀.cellLen ≤ F₀.chunkLen := by
  unfold chunkLen
  exact mul_le_mul_of_nonneg_right (by unfold cellCount; omega)
    (by have := F₀.ten_lt_cellLen i; omega)

/-- The number `F₀.runLen i q` is at least `9 * F₀.cellLen` and less than `10 * F₀.cellLen`. -/
private lemma runLen_bounds (i : Fin n) (q : ℤ) :
    9 * F₀.cellLen ≤ F₀.runLen i q ∧ F₀.runLen i q < 10 * F₀.cellLen := by
  have := F₀.le_cellLen i
  unfold runLen
  omega

/-- The letter of a tape at `q * F₀.chunkLen + r`, for `0 ≤ r < F₀.chunkLen`, is the one at the
position `r` of the chunk `q`. -/
private lemma tape_mul_add (i : Fin n) (q r : ℤ) (h : 0 ≤ r) (h' : r < F₀.chunkLen) :
    F₀.tape i (q * F₀.chunkLen + r) = F₀.chunk i q r := by
  have hB := F₀.ten_lt_cellLen i
  have hC := F₀.mul_cellLen_le_chunkLen i
  obtain ⟨h₁, h₂⟩ := ediv_emod_eq (show 0 < F₀.chunkLen by omega) q r h h'
  rw [tape, h₁, h₂]

/-- The first letter of the chunk `q` of the tape of `i` is the generator `i` if `q` is a multiple
of 10000, and `main` otherwise. -/
private lemma chunk_zero (i : Fin n) (q : ℤ) :
    F₀.chunk i q 0 = if q % 10000 = 0 then (i, true) else F₀.main := by
  have := F₀.runLen_bounds i q
  have := F₀.ten_lt_cellLen i
  simp [chunk, show 0 < F₀.runLen i q by omega]

/-- The letters of a chunk at the positions from `1` to `F₀.runLen i q - 1` are `main`. -/
private lemma chunk_of_lt_runLen (i : Fin n) (q r : ℤ) (h : 0 < r) (h' : r < F₀.runLen i q) :
    F₀.chunk i q r = F₀.main := by simp [chunk, h', h.ne']

/-- The `F₀.cellLen` positions of a chunk from `F₀.runLen i q` on carry a cell. -/
private lemma chunk_of_lt_runLen_add (i : Fin n) (q r : ℤ) (h : F₀.runLen i q ≤ r)
    (h' : r < F₀.runLen i q + F₀.cellLen) :
    F₀.chunk i q r = F₀.stream (r - F₀.runLen i q) := by simp [chunk, not_lt.mpr h, h']

/-- The letters of a chunk from the position `F₀.runLen i q + F₀.cellLen` to `12 * F₀.cellLen - 1`
are `main`. -/
private lemma chunk_of_lt_twelve_mul (i : Fin n) (q r : ℤ) (h : F₀.runLen i q + F₀.cellLen ≤ r)
    (h' : r < 12 * F₀.cellLen) : F₀.chunk i q r = F₀.main := by
  have := F₀.ten_lt_cellLen i
  simp [chunk, show ¬r < F₀.runLen i q by omega, not_lt.mpr h, h']

/-- From the position `12 * F₀.cellLen` on, the letter of a chunk at `r` is that of the stream of
the filler at `r % F₀.cellLen`. -/
private lemma chunk_of_twelve_mul_le (i : Fin n) (q r : ℤ) (h : 12 * F₀.cellLen ≤ r) :
    F₀.chunk i q r = F₀.stream (r % F₀.cellLen) := by
  have := F₀.runLen_bounds i q
  have := F₀.ten_lt_cellLen i
  simp [chunk, show ¬r < F₀.runLen i q by omega, show ¬ r < F₀.runLen i q + F₀.cellLen by omega,
    not_lt.mpr h]

/-- If `n > 0`, then `m * F₀.cellLen - 1` has the remainder `F₀.cellLen - 1` on division by
`F₀.cellLen`. -/
private lemma mul_cellLen_sub_one_emod (i : Fin n) (m : ℤ) :
    (m * F₀.cellLen - 1) % F₀.cellLen = F₀.cellLen - 1 := by
  have := F₀.ten_lt_cellLen i
  rw [show m * F₀.cellLen - 1 = (m - 1) * F₀.cellLen + (F₀.cellLen - 1) by ring]
  exact (ediv_emod_eq (by omega : 0 < F₀.cellLen) _ _ (by omega) (by omega)).2

/-- The last letter of a chunk is `edge`. -/
private lemma chunk_chunkLen_sub_one (i : Fin n) (q : ℤ) :
    F₀.chunk i q (F₀.chunkLen - 1) = F₀.edge := by
  have := F₀.ten_lt_cellLen i
  have := F₀.mul_cellLen_le_chunkLen i
  rw [F₀.chunk_of_twelve_mul_le _ _ _ (by omega), chunkLen, F₀.mul_cellLen_sub_one_emod i]
  exact F₀.stop

/-- The letter of a chunk at the position `F₀.runLen i q` is `edge`. -/
private lemma chunk_runLen (i : Fin n) (q : ℤ) : F₀.chunk i q (F₀.runLen i q) = F₀.edge := by
  have := F₀.ten_lt_cellLen i
  rw [F₀.chunk_of_lt_runLen_add _ _ _ le_rfl (by omega), sub_self, F₀.start]

/-- The inverse of a generator is not a generator. -/
private lemma invLetter_ne_of_sign {a b : Letter n} (ha : a.2 = true) (hb : b.2 = true) :
    invLetter a ≠ b := by
  intro h
  have := congrArg Prod.snd h
  simp [invLetter, ha, hb] at this

/-- All letters of a chunk below the position `F₀.runLen i q` are generators. -/
private lemma chunk_sign (i : Fin n) (q r : ℤ) (h : r < F₀.runLen i q) :
    (F₀.chunk i q r).2 = true := by
  unfold chunk
  rw [ite_eq_left h]
  split
  · rfl
  · exact F₀.main_sign

/-- No letter of a chunk is the inverse of the letter before it. -/
private lemma chunk_legal (i : Fin n) (q j : ℤ) :
    invLetter (F₀.chunk i q (j - 1)) ≠ F₀.chunk i q j := by
  have hb := F₀.ten_lt_cellLen i
  have ha := F₀.runLen_bounds i q
  by_cases h : j < F₀.runLen i q
  · exact invLetter_ne_of_sign (F₀.chunk_sign _ _ _ (by omega)) (F₀.chunk_sign _ _ _ h)
  by_cases h₀ : j = F₀.runLen i q
  · rw [h₀, F₀.chunk_runLen]
    exact invLetter_ne_of_sign (F₀.chunk_sign _ _ _ (by omega)) F₀.edge_sign
  by_cases h₁ : j < F₀.runLen i q + F₀.cellLen
  · rw [F₀.chunk_of_lt_runLen_add _ _ _ (by omega) (by omega),
      F₀.chunk_of_lt_runLen_add _ _ _ (by omega) h₁,
      show j - 1 - F₀.runLen i q = j - F₀.runLen i q - 1 by omega]
    exact F₀.ok _ (by omega) (show _ < F₀.cellLen by omega)
  by_cases h₂ : j = F₀.runLen i q + F₀.cellLen
  · rw [F₀.chunk_of_lt_runLen_add _ _ _ (by omega) (by omega),
      F₀.chunk_of_lt_twelve_mul _ _ _ (by omega) (by omega),
      show j - 1 - F₀.runLen i q = F₀.cellLen - 1 by omega,
      show F₀.stream (F₀.cellLen - 1) = F₀.edge from F₀.stop]
    exact invLetter_ne_of_sign F₀.edge_sign F₀.main_sign
  by_cases h₃ : j < 12 * F₀.cellLen
  · rw [F₀.chunk_of_lt_twelve_mul _ _ _ (by omega) (by omega),
      F₀.chunk_of_lt_twelve_mul _ _ _ (by omega) h₃]
    exact invLetter_ne _
  by_cases h₄ : j = 12 * F₀.cellLen
  · rw [F₀.chunk_of_lt_twelve_mul _ _ _ (by omega) (by omega),
      F₀.chunk_of_twelve_mul_le _ _ _ (by omega), h₄, Int.mul_emod_left, F₀.start]
    exact invLetter_ne_of_sign F₀.main_sign F₀.edge_sign
  rw [F₀.chunk_of_twelve_mul_le _ _ _ (by omega), F₀.chunk_of_twelve_mul_le _ _ _ (by omega)]
  have hv := legal_of_blocks F₀.cellLen (by omega) F₀.edge (fun _ => F₀.stream)
    (fun _ => ⟨F₀.start, F₀.stop, F₀.ok⟩)
  exact hv j

/-- Every tape is legal. -/
private lemma tape_legal (i : Fin n) : Legal (F₀.tape i) := by
  have := F₀.ten_lt_cellLen i
  have := F₀.mul_cellLen_le_chunkLen i
  intro j
  let q := j / F₀.chunkLen
  let r := j % F₀.chunkLen
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega : F₀.chunkLen ≠ 0)
  have hr' : r < F₀.chunkLen := Int.emod_lt_of_pos _ (by omega)
  have he : j = q * F₀.chunkLen + r := by rw [add_comm]; exact (Int.emod_add_ediv_mul ..).symm
  change invLetter (F₀.tape i (j - 1)) ≠ F₀.chunk i q r
  by_cases h : r = 0
  · rw [show j - 1 = (q - 1) * F₀.chunkLen + (F₀.chunkLen - 1) by rw [sub_mul, one_mul]; omega,
      F₀.tape_mul_add _ _ _ (by omega) (by omega), F₀.chunk_chunkLen_sub_one]
    exact invLetter_ne_of_sign F₀.edge_sign
      (F₀.chunk_sign _ _ _ (by have := F₀.runLen_bounds i q; omega))
  · rw [show j - 1 = q * F₀.chunkLen + (r - 1) by omega,
      F₀.tape_mul_add _ _ _ (by omega) (by omega)]
    exact F₀.chunk_legal i q r

/-- The tapes have the period `F₀.periodLen`. -/
private lemma tape_add_periodLen (i : Fin n) (z : ℤ) :
    F₀.tape i (z + F₀.periodLen) = F₀.tape i z := by
  have := F₀.ten_lt_cellLen i
  have := F₀.mul_cellLen_le_chunkLen i
  rw [tape, periodLen, Int.add_mul_ediv_right _ _ (by omega : F₀.chunkLen ≠ 0),
    Int.add_mul_emod_self_right, tape]
  have ha (q : ℤ) : F₀.runLen i (q + 10000) = F₀.runLen i q := by unfold runLen; omega
  unfold chunk
  rw [ha, show (z / F₀.chunkLen + 10000) % 10000 = (z / F₀.chunkLen) % 10000 by omega]

/-! ### The coding of a filler -/

/-- The subgroup generated by the letter `main` and the element read on one cell. -/
private def subgroup : Subgroup (FreeRank n) :=
  Subgroup.closure {FreeGroup.mk [F₀.main], walk F₀.stream F₀.size}

/-- The element read on the tape of `i` from the index `s` to the index `t`, which is the inverse of
the place of its path at `s` times its place at `t`, lies in `F₀.subgroup`. -/
private def ReadsIntoSubgroup (i : Fin n) (s t : ℤ) : Prop :=
  (walk (F₀.tape i) s)⁻¹ * walk (F₀.tape i) t ∈ F₀.subgroup

/-- If the elements read from `s` to `t` and from `t` to `u` lie in `F₀.subgroup`, then so does the
one read from `s` to `u`. -/
private lemma readsIntoSubgroup_trans {i : Fin n} {s t u : ℤ} (h : F₀.ReadsIntoSubgroup i s t)
    (g : F₀.ReadsIntoSubgroup i t u) : F₀.ReadsIntoSubgroup i s u := by
  unfold ReadsIntoSubgroup at *
  simpa [mul_assoc] using F₀.subgroup.mul_mem h g

/-- If `s ≤ t` and all letters of the tape from `s` to `t - 1` are `main`, then the element read
from `s` to `t` lies in `F₀.subgroup`. -/
private lemma readsIntoSubgroup_of_main (i : Fin n) (s t : ℤ) (hst : s ≤ t)
    (h : ∀ j, s ≤ j → j < t → F₀.tape i j = F₀.main) : F₀.ReadsIntoSubgroup i s t := by
  by_cases he : s = t
  · subst t; simp [ReadsIntoSubgroup]
  have ih := readsIntoSubgroup_of_main i s (t - 1) (by omega) (fun j hj ht => h j hj (by omega))
  have h₁ : F₀.ReadsIntoSubgroup i (t - 1) t := by
    have ht := walk_step (F₀.tape i) (t - 1)
    rw [sub_add_cancel, h _ (by omega) (by omega)] at ht
    rw [ReadsIntoSubgroup, ht, inv_mul_cancel_left]
    exact Subgroup.subset_closure (Set.mem_insert _ _)
  exact F₀.readsIntoSubgroup_trans ih h₁
termination_by (t - s).toNat
decreasing_by omega

/-- If the letters of the tape at `s`, …, `s + F₀.cellLen - 1` are those of a cell, then the element
read from `s` to `s + F₀.cellLen` lies in `F₀.subgroup`. -/
private lemma readsIntoSubgroup_cell (i : Fin n) (s : ℤ)
    (h : ∀ j, 0 ≤ j → j < F₀.cellLen → F₀.tape i (s + j) = F₀.stream j) :
    F₀.ReadsIntoSubgroup i s (s + F₀.cellLen) := by
  unfold ReadsIntoSubgroup cellLen
  rw [walk_add s F₀.size h, inv_mul_cancel_left]
  exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

/-- If `12 ≤ m < cellCount n`, then the `F₀.cellLen` letters of a tape from
`q * F₀.chunkLen + m * F₀.cellLen` on are those of a cell. -/
private lemma tape_cell (i : Fin n) (q m : ℤ) (h : 12 ≤ m) (h' : m < cellCount n) (j : ℤ)
    (hj : 0 ≤ j) (hj' : j < F₀.cellLen) :
    F₀.tape i (q * F₀.chunkLen + m * F₀.cellLen + j) = F₀.stream j := by
  have hb : 0 < F₀.cellLen := by have := F₀.ten_lt_cellLen i; omega
  have h₀ := mul_le_mul_of_nonneg_right h hb.le
  have h₁ := mul_le_mul_of_nonneg_right (show m + 1 ≤ cellCount n by omega) hb.le
  rw [add_mul, one_mul] at h₁
  rw [add_assoc, F₀.tape_mul_add _ _ _ (by omega) (by unfold chunkLen; omega),
    F₀.chunk_of_twelve_mul_le _ _ _ (by omega), (ediv_emod_eq hb _ _ hj hj').2]

/-- If `12 ≤ m ≤ cellCount n`, then the element read on a tape from
`q * F₀.chunkLen + m * F₀.cellLen` to the end of the chunk `q` lies in `F₀.subgroup`. -/
private lemma readsIntoSubgroup_cells (i : Fin n) (q m : ℤ) (h : 12 ≤ m) (h' : m ≤ cellCount n) :
    F₀.ReadsIntoSubgroup i (q * F₀.chunkLen + m * F₀.cellLen) ((q + 1) * F₀.chunkLen) := by
  by_cases he : m = cellCount n
  · rw [add_mul, one_mul, he, ← show F₀.chunkLen = cellCount n * F₀.cellLen from rfl]
    simp [ReadsIntoSubgroup]
  have ht := F₀.readsIntoSubgroup_cell i _ (F₀.tape_cell i q m h (by omega))
  have ih := readsIntoSubgroup_cells i q (m + 1) (by omega) (by omega)
  rw [add_mul m, one_mul, ← add_assoc] at ih
  exact F₀.readsIntoSubgroup_trans ht ih
termination_by (cellCount n - m).toNat
decreasing_by omega

/-- The element read on the tape from `q * F₀.chunkLen + 1` to `(q + 1) * F₀.chunkLen` lies in
`F₀.subgroup`. -/
private lemma readsIntoSubgroup_chunk (i : Fin n) (q : ℤ) :
    F₀.ReadsIntoSubgroup i (q * F₀.chunkLen + 1) ((q + 1) * F₀.chunkLen) := by
  have hb := F₀.ten_lt_cellLen i
  have hc := F₀.mul_cellLen_le_chunkLen i
  have ha := F₀.runLen_bounds i q
  have ht := F₀.readsIntoSubgroup_cells i q 12 le_rfl (by unfold cellCount; omega)
  have hm : F₀.ReadsIntoSubgroup i (q * F₀.chunkLen + F₀.runLen i q)
    (q * F₀.chunkLen + F₀.runLen i q + F₀.cellLen) := by
    apply F₀.readsIntoSubgroup_cell
    intro j hj hj'
    rw [add_assoc, F₀.tape_mul_add _ _ _ (by omega) (by omega),
      F₀.chunk_of_lt_runLen_add _ _ _ (by omega) (by omega), add_sub_cancel_left]
  have h₁ : F₀.ReadsIntoSubgroup i (q * F₀.chunkLen + 1) (q * F₀.chunkLen + F₀.runLen i q) := by
    apply F₀.readsIntoSubgroup_of_main _ _ _ (by omega)
    intro j hj hj'
    rw [show j = q * F₀.chunkLen + (j - q * F₀.chunkLen) by omega,
      F₀.tape_mul_add _ _ _ (by omega) (by omega)]
    exact F₀.chunk_of_lt_runLen _ _ _ (by omega) (by omega)
  have h₂ : F₀.ReadsIntoSubgroup i (q * F₀.chunkLen + F₀.runLen i q + F₀.cellLen)
    (q * F₀.chunkLen + 12 * F₀.cellLen) := by
    apply F₀.readsIntoSubgroup_of_main _ _ _ (by omega)
    intro j hj hj'
    rw [show j = q * F₀.chunkLen + (j - q * F₀.chunkLen) by omega,
      F₀.tape_mul_add _ _ _ (by omega) (by omega)]
    exact F₀.chunk_of_lt_twelve_mul _ _ _ (by omega) (by omega)
  exact F₀.readsIntoSubgroup_trans (F₀.readsIntoSubgroup_trans h₁ hm)
    (F₀.readsIntoSubgroup_trans h₂ ht)

/-- If `1 ≤ q ≤ 10000`, then the element read on a tape from `1` to `q * F₀.chunkLen` lies in
`F₀.subgroup`. -/
private lemma readsIntoSubgroup_chunks (i : Fin n) (q : ℤ) (hq : 1 ≤ q) (hq' : q ≤ 10000) :
    F₀.ReadsIntoSubgroup i 1 (q * F₀.chunkLen) := by
  by_cases he : q = 1
  · subst q; simpa using F₀.readsIntoSubgroup_chunk i 0
  let u := q - 1
  have ih := readsIntoSubgroup_chunks i u (by unfold u; omega) (by unfold u; omega)
  have hs := F₀.readsIntoSubgroup_chunk i u
  rw [show u + 1 = q by unfold u; omega] at hs
  refine F₀.readsIntoSubgroup_trans ih (F₀.readsIntoSubgroup_trans ?_ hs)
  apply F₀.readsIntoSubgroup_of_main _ _ _ (by omega)
  intro j hj hj'
  have := F₀.mul_cellLen_le_chunkLen i
  have := F₀.ten_lt_cellLen i
  rw [show j = u * F₀.chunkLen + 0 by omega, F₀.tape_mul_add _ _ _ le_rfl (by omega), F₀.chunk_zero,
    ite_eq_right (show u % 10000 ≠ 0 by unfold u; omega)]
termination_by q.toNat
decreasing_by omega

/-- The inverse of the element read on the tape of `i` from `1` to `F₀.periodLen`. -/
private def codeWord (i : Fin n) : FreeRank n :=
  ((walk (F₀.tape i) 1)⁻¹ * walk (F₀.tape i) F₀.periodLen)⁻¹

/-- The coding with the letter `main` and the element read on one cell as its two elements, and with
the elements `F₀.codeWord i`. -/
private def coding : Coding n where
  first := FreeGroup.mk [F₀.main]
  second := walk F₀.stream F₀.size
  code := F₀.codeWord
  code_mem i := F₀.subgroup.inv_mem (F₀.readsIntoSubgroup_chunks i 10000 (by decide) le_rfl)

/-- The relator of the generator `i` in the coding of a filler is the element read on the tape of
`i` from `0` to `F₀.periodLen`. -/
private lemma relator_coding (i : Fin n) : F₀.coding.relator i = walk (F₀.tape i) F₀.periodLen := by
  have h₀ := F₀.tape_mul_add i 0 0 le_rfl
    (by have := F₀.mul_cellLen_le_chunkLen i; have := F₀.ten_lt_cellLen i; omega)
  rw [zero_mul, zero_add, F₀.chunk_zero] at h₀
  have h₁ : walk (F₀.tape i) 1 = FreeGroup.of i := by
    rw [show (1 : ℤ) = 0 + 1 by rfl, walk_step, h₀, show walk (F₀.tape i) 0 = 1 by rfl, one_mul]
    rfl
  change FreeGroup.of i * (F₀.codeWord i)⁻¹ = _
  rw [codeWord, inv_inv, h₁, mul_inv_cancel_left]

/-! ### The tapes are regular -/

/-- If the remainder of `m` modulo `cellCount n` is at least 12, then the `F₀.cellLen` letters of a
tape from `m * F₀.cellLen` on are those of a cell. -/
private lemma tape_global_cell (i : Fin n) (m : ℤ) (hm : 12 ≤ m % cellCount n) (z : ℤ) (h : 0 ≤ z)
    (hz : z < F₀.cellLen) : F₀.tape i (m * F₀.cellLen + z) = F₀.stream z := by
  have hp : 0 < cellCount n := by unfold cellCount; omega
  have he : m * F₀.cellLen = m / cellCount n * F₀.chunkLen + m % cellCount n * F₀.cellLen := by
    unfold chunkLen
    rw [← mul_assoc, ← add_mul, add_comm (m / cellCount n * cellCount n), Int.emod_add_ediv_mul]
  rw [he]
  exact F₀.tape_cell i _ _ hm (Int.emod_lt_of_pos _ hp) z h hz

/-- For every `s` there is an injective `f` such that `s + j ≤ f j ≤ s + j + 12` and
`f j % cellCount n ≥ 12` for `0 ≤ j ≤ 400 * turnCount n`. -/
private lemma exists_cells (n : ℕ) (s : ℤ) :
    ∃ f : ℤ → ℤ, Function.Injective f ∧ ∀ j, 0 ≤ j → j ≤ 400 * (turnCount n : ℤ) →
      s + j ≤ f j ∧ f j ≤ s + j + 12 ∧ 12 ≤ f j % cellCount n := by
  let r := s % cellCount n
  let q := s / cellCount n
  have hH : cellCount n = 1000 * ((turnCount n : ℤ) + 1) := rfl
  have hp : 0 < cellCount n := by omega
  have hr : 0 ≤ r := Int.emod_nonneg s hp.ne'
  have hr' : r < cellCount n := Int.emod_lt_of_pos _ hp
  have he : s = q * cellCount n + r := by rw [add_comm]; exact (Int.emod_add_ediv_mul ..).symm
  let f := fun j : ℤ => if r < 12 ∨ cellCount n ≤ r + j then s + j + 12 else s + j
  refine ⟨f, ?_, ?_⟩
  · intro j k h; unfold f at h; split_ifs at h <;> omega
  intro j hj hj'
  unfold f
  split
  · refine ⟨by omega, le_rfl, ?_⟩
    by_cases h : r < 12
    · rw [show s + j + 12 = q * cellCount n + (r + j + 12) by omega,
        (ediv_emod_eq hp _ (r + j + 12) (by omega) (by omega)).2]; omega
    · rw [show s + j + 12 = (q + 1) * cellCount n + (r + j + 12 - cellCount n) by
        rw [add_mul, one_mul]; omega,
        (ediv_emod_eq hp _ (r + j + 12 - cellCount n) (by omega) (by omega)).2]; omega
  · refine ⟨le_rfl, by omega, ?_⟩
    rw [show s + j = q * cellCount n + (r + j) by omega,
      (ediv_emod_eq hp _ (r + j) (by omega) (by omega)).2]
    omega

/-- If `n ≥ 3` and `m ≤ 3 * F₀.error + 1`, then the quotient `q` of `m` by `mult - 6` satisfies
`q ≤ 400 * turnCount n` and `q * F₀.cellLen ≤ turnCount n * m + F₀.cellLen`. -/
private lemma capacity (hn : 3 ≤ n) (m : ℤ) (hm' : m ≤ 3 * (F₀.error : ℤ) + 1) :
    let q := m / ((F₀.mult : ℤ) - 6)
    q ≤ 400 * (turnCount n : ℤ) ∧ q * F₀.cellLen ≤ (turnCount n : ℤ) * m + F₀.cellLen := by
  let t : ℤ := F₀.mult
  let d : ℤ := turnCount n
  have hd' : 1 ≤ turnCount n := Nat.mul_pos (by omega) (by omega)
  have hd : 1 ≤ d := by unfold d; omega
  have ht : 100000 * (d + 1) ≤ t := by have := F₀.large; unfold t d; omega
  have hb : F₀.cellLen = d * t := by unfold cellLen size d t; rw [Nat.cast_mul]
  have herr : (F₀.error : ℤ) = 100 * F₀.cellLen := by unfold error cellLen; push_cast; rfl
  let q := m / (t - 6)
  have hq := Int.emod_add_ediv_mul m (t - 6)
  have h₀ := Int.emod_nonneg m (by omega : t - 6 ≠ 0)
  have h₁ : q * (t - 6) ≤ m := by unfold q; omega
  have h₂ : q ≤ 400 * d := by
    by_contra! h
    have h₃ := mul_le_mul_of_nonneg_right h.le (by omega : 0 ≤ t - 6)
    have h₄ := mul_le_mul_of_nonneg_left (by omega : 10000 ≤ t) (show 0 ≤ d by omega)
    nlinarith
  refine ⟨h₂, ?_⟩
  change q * F₀.cellLen ≤ d * m + F₀.cellLen
  rw [hb, ← mul_add]
  rw [show q * (d * t) = d * (q * t) by ring]
  apply mul_le_mul_of_nonneg_left _ (by omega)
  rw [mul_sub] at h₁
  omega

/-- If `n ≥ 3`, then every tape is regular with the error `F₀.error`. -/
private lemma tape_regular (hn : 3 ≤ n) (i : Fin n) : IsRegular (F₀.tape i) F₀.error := by
  intro l r k hk hlen a c hac
  have hB := F₀.ten_lt_cellLen i
  have hb : 0 < F₀.cellLen := by omega
  let t : ℤ := (F₀.mult : ℤ) - 6
  have ht : 0 < t := by have := F₀.large; unfold t; omega
  let s := l / F₀.cellLen + 1
  have hs : l < s * F₀.cellLen ∧ s * F₀.cellLen ≤ l + F₀.cellLen := by
    have := Int.emod_add_ediv_mul l F₀.cellLen
    have := Int.emod_lt_of_pos l hb
    have := Int.emod_nonneg l hb.ne'
    unfold s; rw [add_mul, one_mul]; omega
  obtain ⟨g, hg, hg'⟩ := exists_cells n s
  obtain ⟨w, hw⟩ := F₀.rich a c hac
  let q := fun j : Fin (k + 1) => (j.val : ℤ) / t
  let u := fun j : Fin (k + 1) => (j.val : ℤ) % t
  have hu (j : Fin (k + 1)) : 0 ≤ u j ∧ u j < t :=
    ⟨Int.emod_nonneg _ ht.ne', Int.emod_lt_of_pos _ ht⟩
  have hpos (j : Fin (k + 1)) : 0 < w (u j) ∧ w (u j) < F₀.cellLen :=
    ⟨(hw _ (hu j).1 (hu j).2).1, (hw _ (hu j).1 (hu j).2).2.1⟩
  let f := fun j : Fin (k + 1) => g (q j) * F₀.cellLen + w (u j)
  refine ⟨f, ?_, ?_⟩
  · intro j j' he
    obtain ⟨h₁, h₂⟩ := ediv_emod_eq hb (g (q j)) _ (hpos j).1.le (hpos j).2
    obtain ⟨h₃, h₄⟩ := ediv_emod_eq hb (g (q j')) _ (hpos j').1.le (hpos j').2
    have heq := hg (h₁.symm.trans ((congrArg (· / F₀.cellLen) he).trans h₃))
    have hrem := (hw _ (hu j).1 (hu j).2).2.2.2.2 _ (hu j').1 (hu j').2
      (h₂.symm.trans ((congrArg (· % F₀.cellLen) he).trans h₄))
    have hj : u j + q j * t = (j.val : ℤ) := Int.emod_add_ediv_mul _ _
    have hj' : u j' + q j' * t = (j'.val : ℤ) := Int.emod_add_ediv_mul _ _
    rw [heq, hrem] at hj
    exact Fin.ext (by omega)
  intro j
  have hq : 0 ≤ q j := Int.ediv_nonneg (by omega) ht.le
  have hc := F₀.capacity hn (j.val : ℤ) (by omega)
  obtain ⟨hg₁, hg₂, hg₃⟩ := hg' (q j) hq hc.1
  obtain ⟨ha, hc', he, he', _⟩ := hw _ (hu j).1 (hu j).2
  change w (u j) < F₀.cellLen at hc'
  have hl := mul_le_mul_of_nonneg_right (show s ≤ g (q j) by omega) hb.le
  have hr := mul_le_mul_of_nonneg_right hg₂ hb.le
  rw [add_mul, add_mul] at hr
  have hk' := mul_le_mul_of_nonneg_left (show (j.val : ℤ) ≤ k by omega)
    (Int.natCast_nonneg (turnCount n))
  have hbnd : q j * F₀.cellLen ≤ (turnCount n : ℤ) * j.val + F₀.cellLen := hc.2
  rw [Nat.cast_add, Nat.cast_mul,
    show (F₀.error : ℤ) = 100 * F₀.cellLen by unfold error cellLen; push_cast; rfl] at hlen
  change l < g (q j) * F₀.cellLen + w (u j) ∧ g (q j) * F₀.cellLen + w (u j) < r ∧ _
  refine ⟨by omega, by omega, ?_⟩
  unfold f
  rw [add_sub_assoc, F₀.tape_global_cell _ _ hg₃ _ (by omega) (by omega),
    F₀.tape_global_cell _ _ hg₃ _ ha.le hc']
  exact ⟨he, he'⟩

/-! ### The runs of a tape determine it -/

/-- The stream `d` has a run of length `len` at `s`: some letter is carried by all the indices from
`s` to `s + len - 1`, but neither by `s - 1` nor by `s + len`. -/
private def IsRun (d : Stream n) (s len : ℤ) : Prop :=
  ∃ a, d (s - 1) ≠ a ∧ d (s + len) ≠ a ∧ ∀ x, s ≤ x → x < s + len → d x = a

/-- The letter of a tape just before a chunk is `edge`. -/
private lemma tape_before_chunk (i : Fin n) (q : ℤ) :
    F₀.tape i (q * F₀.chunkLen - 1) = F₀.edge := by
  have := F₀.mul_cellLen_le_chunkLen i
  have := F₀.ten_lt_cellLen i
  rw [show q * F₀.chunkLen - 1 = (q - 1) * F₀.chunkLen + (F₀.chunkLen - 1) by ring,
    F₀.tape_mul_add _ _ _ (by omega) (by omega), F₀.chunk_chunkLen_sub_one]

/-- The letter of a tape at the position `F₀.runLen i q` of the chunk `q` is `edge`. -/
private lemma tape_after_run (i : Fin n) (q : ℤ) :
    F₀.tape i (q * F₀.chunkLen + F₀.runLen i q) = F₀.edge := by
  have := F₀.mul_cellLen_le_chunkLen i
  have := F₀.ten_lt_cellLen i
  have := F₀.runLen_bounds i q
  rw [F₀.tape_mul_add _ _ _ (by omega) (by omega), F₀.chunk_runLen]

/-- The letters of a tape at the positions from `1` to `F₀.runLen i q - 1` of the chunk `q` are
`main`. -/
private lemma tape_in_run (i : Fin n) (q x : ℤ) (hx : q * F₀.chunkLen < x)
    (hx' : x < q * F₀.chunkLen + F₀.runLen i q) : F₀.tape i x = F₀.main := by
  have := F₀.mul_cellLen_le_chunkLen i
  have := F₀.ten_lt_cellLen i
  have := F₀.runLen_bounds i q
  rw [show x = q * F₀.chunkLen + (x - q * F₀.chunkLen) by omega,
    F₀.tape_mul_add _ _ _ (by omega) (by omega)]
  exact F₀.chunk_of_lt_runLen _ _ _ (by omega) (by omega)

/-- If `q` is not a multiple of 10000, then the tape of `i` has a run of length `F₀.runLen i q` at
the start of the chunk `q`. -/
private lemma isRun_tape (i : Fin n) (q : ℤ) (hq : q % 10000 ≠ 0) :
    IsRun (F₀.tape i) (q * F₀.chunkLen) (F₀.runLen i q) := by
  have := F₀.mul_cellLen_le_chunkLen i
  have := F₀.ten_lt_cellLen i
  refine ⟨F₀.main, by rw [F₀.tape_before_chunk]; exact F₀.diff.symm, by
    rw [F₀.tape_after_run]; exact F₀.diff.symm, ?_⟩
  intro x hx hx'
  rcases hx.eq_or_lt with he | he
  · rw [← he, ← add_zero (q * F₀.chunkLen), F₀.tape_mul_add _ _ _ le_rfl (by omega), F₀.chunk_zero,
      ite_eq_right hq]
  · exact F₀.tape_in_run i q _ he hx'

/-- If `n > 0`, then for every letter `a` a cell has a letter other than `a`. -/
private lemma exists_stream_ne (i : Fin n) (a : Letter n) :
    ∃ z, 0 ≤ z ∧ z < F₀.cellLen ∧ F₀.stream z ≠ a := by
  by_cases h : a = F₀.edge
  · obtain ⟨f, hf⟩ := F₀.rich F₀.edge F₀.main F₀.diff.symm
    obtain ⟨h₀, h₁, _, h₂, _⟩ := hf 0 le_rfl (by have := F₀.large; omega)
    exact ⟨_, h₀.le, h₁, by rw [h₂, h]; exact F₀.diff⟩
  · exact ⟨0, le_rfl, by have := F₀.ten_lt_cellLen i; omega, by rw [F₀.start]; exact Ne.symm h⟩

/-- If a tape carries the same letter at all indices from `s` to `s + len - 1`, where
`len ≥ 9 * F₀.cellLen`, then `s + 4 * F₀.cellLen` is one of the first `F₀.runLen i q` positions of
some chunk `q`. -/
private lemma exists_run_of_constant (i : Fin n) (s len : ℤ) (a : Letter n)
    (hlen : 9 * F₀.cellLen ≤ len) (h : ∀ x, s ≤ x → x < s + len → F₀.tape i x = a) :
    ∃ q : ℤ, q * F₀.chunkLen ≤ s + 4 * F₀.cellLen ∧
      s + 4 * F₀.cellLen < q * F₀.chunkLen + F₀.runLen i q := by
  have hb := F₀.ten_lt_cellLen i
  have hc := F₀.mul_cellLen_le_chunkLen i
  let q := (s + 4 * F₀.cellLen) / F₀.chunkLen
  let r := (s + 4 * F₀.cellLen) % F₀.chunkLen
  have he : r + q * F₀.chunkLen = s + 4 * F₀.cellLen := Int.emod_add_ediv_mul ..
  have h₁ : 0 ≤ r := Int.emod_nonneg _ (by omega : F₀.chunkLen ≠ 0)
  have h₂ : r < F₀.chunkLen := Int.emod_lt_of_pos _ (by omega)
  refine ⟨q, by omega, ?_⟩
  by_contra! hh
  have ha := F₀.runLen_bounds i q
  obtain ⟨z, hz, hz', hne⟩ := F₀.exists_stream_ne i a
  apply hne
  by_cases h₃ : r < 12 * F₀.cellLen
  · have hk := h (q * F₀.chunkLen + (F₀.runLen i q + z)) (by omega) (by omega)
    rwa [F₀.tape_mul_add _ _ _ (by omega) (by omega),
      F₀.chunk_of_lt_runLen_add _ _ _ (by omega) (by omega), add_sub_cancel_left] at hk
  · let m := r / F₀.cellLen
    have hdiv : r % F₀.cellLen + m * F₀.cellLen = r := Int.emod_add_ediv_mul ..
    have hlow := Int.emod_nonneg r (by omega : F₀.cellLen ≠ 0)
    have hup := Int.emod_lt_of_pos r (by omega : 0 < F₀.cellLen)
    have hm : 12 ≤ m := by
      by_contra! he'
      have ht := mul_le_mul_of_nonneg_right (show m ≤ 11 by omega) (by omega : 0 ≤ F₀.cellLen)
      omega
    have hm' : m < cellCount n := by
      by_contra! he'
      have ht := mul_le_mul_of_nonneg_right he' (by omega : 0 ≤ F₀.cellLen)
      change F₀.chunkLen ≤ _ at ht
      omega
    rw [← F₀.tape_cell i q m hm hm' z hz hz']
    exact h _ (by omega) (by omega)

/-- If the tape of `j` has a run of length `F₀.runLen i q` at `s`, then `j = i`, and `s` is the
start of a chunk whose number is congruent to `q` modulo 10000. -/
private lemma eq_of_isRun (i j : Fin n) (s q : ℤ) (h : IsRun (F₀.tape j) s (F₀.runLen i q)) :
    ∃ p : ℤ, s = p * F₀.chunkLen ∧ j = i ∧ p % 10000 = q % 10000 := by
  obtain ⟨a, hl, hr, h⟩ := h
  have hb := F₀.ten_lt_cellLen i
  have hlen := F₀.runLen_bounds i q
  obtain ⟨p, hp, hp'⟩ := F₀.exists_run_of_constant j s _ a hlen.1 h
  have hx := F₀.runLen_bounds j p
  have ha : a = F₀.main := by
    by_cases he : p * F₀.chunkLen = s + 4 * F₀.cellLen
    · exact (h (p * F₀.chunkLen + 1) (by omega) (by omega)).symm.trans
        (F₀.tape_in_run j p _ (by omega) (by omega))
    · exact (h (s + 4 * F₀.cellLen) (by omega) (by omega)).symm.trans
        (F₀.tape_in_run j p _ (by omega) hp')
  subst a
  have hleft : p * F₀.chunkLen ≤ s := by
    by_contra! h₁
    have he := h (p * F₀.chunkLen - 1) (by omega) (by omega)
    rw [F₀.tape_before_chunk] at he
    exact F₀.diff he.symm
  have hright : s + F₀.runLen i q ≤ p * F₀.chunkLen + F₀.runLen j p := by
    by_contra! h₁
    have he := h (p * F₀.chunkLen + F₀.runLen j p) (by omega) (by omega)
    rw [F₀.tape_after_run] at he
    exact F₀.diff he.symm
  have hstart : s ≤ p * F₀.chunkLen + 1 := by
    by_contra! he
    exact hl (F₀.tape_in_run j p _ (by omega) (by omega))
  have hend : s + F₀.runLen i q = p * F₀.chunkLen + F₀.runLen j p := by
    by_contra he
    exact hr (F₀.tape_in_run j p _ (by omega) (by omega))
  unfold runLen at hend
  exact ⟨p, by omega, Fin.ext (by omega), by omega⟩

/-- Let `d` have a run of length `len ≥ 0` at `s`, and let `l < s - 1` and `s + len < u`. If
`f (x + r) = σ (d x)` for a permutation `σ` of the letters and all `x` with `l < x < u`, then `f`
has a run of length `len` at `s + r`. -/
private lemma IsRun.map {d f : Stream n} {l u s len r : ℤ} {σ : Equiv.Perm (Letter n)}
    (h : IsRun d s len) (hpos : 0 ≤ len) (hl : l < s - 1) (hu : s + len < u)
    (hm : ∀ x, l < x → x < u → f (x + r) = σ (d x)) : IsRun f (s + r) len := by
  obtain ⟨a, ha, hb, hg⟩ := h
  refine ⟨σ a, ?_, ?_, ?_⟩
  · rw [show s + r - 1 = s - 1 + r by omega, hm _ hl (by omega)]; exact σ.injective.ne ha
  · rw [show s + r + len = s + len + r by omega, hm _ (by omega) hu]; exact σ.injective.ne hb
  · intro x hx hx'
    rw [show x = x - r + r by omega, hm _ (by omega) (by omega), hg _ (by omega) (by omega)]

/-- If `mirror d` has a run of length `len` at `s`, then `d` has one at `-s - len`. -/
private lemma IsRun.of_mirror {d : Stream n} {s len : ℤ} (h : IsRun (mirror d) s len) :
    IsRun d (-s - len) len := by
  obtain ⟨a, ha, hb, hg⟩ := h
  unfold mirror at *
  refine ⟨invLetter a, ?_, ?_, ?_⟩
  · intro he
    rw [show -(s + len) - 1 = -s - len - 1 by omega, he, invLetter_invLetter] at hb
    exact hb rfl
  · intro he
    rw [show -(s - 1) - 1 = -s - len + len by omega, he, invLetter_invLetter] at ha
    exact ha rfl
  · intro x hx hx'
    have hh := congrArg invLetter (hg (-x - 1) (by omega) (by omega))
    rwa [show -(-x - 1) - 1 = x by omega, invLetter_invLetter] at hh

/-- For every `l` there is a chunk number `q`, with a remainder from 1 to 9998 modulo 10000, such
that `l < q * F₀.chunkLen - 1` and `(q + 1) * F₀.chunkLen + 12 * F₀.cellLen < l + F₀.width`. -/
private lemma exists_window (i : Fin n) (l : ℤ) :
    ∃ q : ℤ, 1 ≤ q % 10000 ∧ q % 10000 ≤ 9998 ∧ l < q * F₀.chunkLen - 1 ∧
      (q + 1) * F₀.chunkLen + 12 * F₀.cellLen < l + F₀.width := by
  have hb := F₀.ten_lt_cellLen i
  have hc := F₀.mul_cellLen_le_chunkLen i
  let p := l / F₀.chunkLen
  have he : l % F₀.chunkLen + p * F₀.chunkLen = l := Int.emod_add_ediv_mul ..
  have hn := Int.emod_nonneg l (by omega : F₀.chunkLen ≠ 0)
  have ht := Int.emod_lt_of_pos l (by omega : 0 < F₀.chunkLen)
  unfold width
  by_cases h : 1 ≤ (p + 2) % 10000 ∧ (p + 2) % 10000 ≤ 9998
  · refine ⟨p + 2, h.1, h.2, ?_, ?_⟩ <;> simp only [add_mul, one_mul] <;> omega
  · refine ⟨p + 4, by omega, by omega, ?_, ?_⟩ <;> simp only [add_mul, one_mul] <;> omega

/-- Every letter is carried by some index of a tape that lies after the start of the chunk `q` and
before its position `12 * F₀.cellLen`. -/
private lemma exists_tape_eq (i : Fin n) (q : ℤ) (a : Letter n) :
    ∃ z, q * F₀.chunkLen < z ∧ z < q * F₀.chunkLen + 12 * F₀.cellLen ∧ F₀.tape i z = a := by
  have hb := F₀.ten_lt_cellLen i
  have hc := F₀.mul_cellLen_le_chunkLen i
  have ha := F₀.runLen_bounds i q
  obtain ⟨f, hf⟩ := F₀.rich (invLetter a) a (invLetter_ne a)
  obtain ⟨h₀, h₁, _, h₂, _⟩ := hf 0 le_rfl (by have := F₀.large; omega)
  change f 0 < F₀.cellLen at h₁
  refine ⟨q * F₀.chunkLen + (F₀.runLen i q + f 0), by omega, by omega, ?_⟩
  rw [F₀.tape_mul_add _ _ _ (by omega) (by omega),
    F₀.chunk_of_lt_runLen_add _ _ _ (by omega) (by omega), add_sub_cancel_left, h₂]

/-- All multiples of `F₀.periodLen` are periods of the tapes. -/
private lemma tape_add_mul_periodLen (i : Fin n) (z k : ℤ) :
    F₀.tape i (z + k * F₀.periodLen) = F₀.tape i z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, ← add_assoc, F₀.tape_add_periodLen, ih]
  | pred k ih =>
    rw [sub_mul, one_mul, ← add_sub_assoc,
      ← F₀.tape_add_periodLen i (z + -(k : ℤ) * F₀.periodLen - F₀.periodLen), sub_add_cancel, ih]

/-- Suppose that the permutation `σ` of the letters carries the letters of the tape of `i` at the
indices strictly between `l` and `l + F₀.width` to those of the tape of `j`, for `s = true`, or of
its mirror, for `s = false`, at the indices shifted by `r`. Then `j = i`, `s = true`, `σ` is the
identity, and `r` is a multiple of `F₀.periodLen`. -/
private lemma eq_of_labels (i j : Fin n) (s : Bool) (σ : Equiv.Perm (Letter n)) (l r : ℤ)
    (h : ∀ m, l < m → m < l + F₀.width →
      (if s then F₀.tape j else mirror (F₀.tape j)) (m + r) = σ (F₀.tape i m)) :
    j = i ∧ s = true ∧ σ = Equiv.refl _ ∧ ∃ k : ℤ, r = k * F₀.periodLen := by
  obtain ⟨q, hq, hq', hl, hr⟩ := F₀.exists_window i l
  have ha := F₀.runLen_bounds i q
  have ha' := F₀.runLen_bounds i (q + 1)
  have hb := F₀.ten_lt_cellLen i
  have hc := F₀.mul_cellLen_le_chunkLen i
  rw [add_mul, one_mul] at hr
  have h₁ := IsRun.map (F₀.isRun_tape i q (by omega)) (by omega) hl (by omega : _ < l + F₀.width) h
  have h₂ := IsRun.map (F₀.isRun_tape i (q + 1) (by omega)) (by omega)
    (by rw [add_mul, one_mul]; omega : l < _)
    (by rw [add_mul, one_mul]; omega : _ < l + F₀.width) h
  cases s
  · obtain ⟨p, hp, _⟩ := F₀.eq_of_isRun i j _ _ (IsRun.of_mirror h₁)
    obtain ⟨p', hp', _⟩ := F₀.eq_of_isRun i j _ _ (IsRun.of_mirror h₂)
    have he : F₀.runLen i (q + 1) = F₀.runLen i q + 2 := by unfold runLen; omega
    rw [he, add_mul, one_mul] at hp'
    have hlt : p' < p - 1 := by
      by_contra! hne
      have := mul_le_mul_of_nonneg_right hne (by omega : 0 ≤ F₀.chunkLen)
      rw [sub_mul, one_mul] at this; omega
    have ht := mul_le_mul_of_nonneg_right (show p' ≤ p - 2 by omega) (by omega : 0 ≤ F₀.chunkLen)
    rw [sub_mul] at ht
    omega
  · obtain ⟨p, hp, rfl, hpq⟩ := F₀.eq_of_isRun i j _ _ h₁
    let k := p / 10000 - q / 10000
    have hpk : p = q + k * 10000 := by unfold k; omega
    have hk : r = k * F₀.periodLen := by
      rw [hpk, add_mul, mul_assoc] at hp
      exact add_left_cancel hp
    refine ⟨rfl, rfl, ?_, k, hk⟩
    ext a : 1
    obtain ⟨z, hz, hz', hz''⟩ := F₀.exists_tape_eq j q a
    have ht := h z (by omega) (by omega)
    rw [ite_eq_left rfl, hk, F₀.tape_add_mul_periodLen, hz''] at ht
    exact ht.symm

/-- If `n ≥ 3`, then `F₀.width ≥ Line.overlapBound n F₀.error + 2` and
`F₀.periodLen > 200 * (F₀.width + F₀.error + 4)`. -/
private lemma width_bounds (hn : 3 ≤ n) :
    (Line.overlapBound n F₀.error : ℤ) + 2 ≤ F₀.width ∧
      200 * (F₀.width + F₀.error + 4) < F₀.periodLen := by
  let i : Fin n := ⟨0, by omega⟩
  have hb := F₀.le_cellLen i
  have hc := F₀.mul_cellLen_le_chunkLen i
  have he : (F₀.error : ℤ) = 100 * F₀.cellLen := by unfold cellLen error; push_cast; rfl
  unfold width periodLen
  rw [he]
  refine ⟨?_, by omega⟩
  unfold Line.overlapBound
  push_cast
  rw [he, chunkLen, cellCount]
  have hpos : 0 ≤ (turnCount n : ℤ) * F₀.cellLen := mul_nonneg (by omega) (by omega)
  nlinarith

end Filler

/-! ### Seeds from fillers -/

/-- If `n ≥ 3` and there is a filler of rank `n`, then there is a seed for some coding of rank
`n`. -/
private lemma exists_seed_of_filler (hn : 3 ≤ n) (F₀ : Filler n) :
    ∃ p : Coding n, Nonempty (Seed p) := by
  refine ⟨F₀.coding, ⟨⟨F₀.error, F₀.width, (F₀.width_bounds hn).1, fun _ => F₀.periodLen,
    fun _ => (F₀.width_bounds hn).2,
    fun i s => if s then streamLine (F₀.tape i) (F₀.tape_legal i)
      else streamLine (mirror (F₀.tape i)) (mirror_legal (F₀.tape_legal i)), ?_, ?_, ?_, ?_⟩⟩⟩
  · intro i s
    cases s
    · exact mirror_regular (F₀.tape_regular hn i)
    · exact F₀.tape_regular hn i
  · intro i
    rw [F₀.relator_coding]
    exact isTranslatedBy_walk _ _ _ (F₀.tape_add_periodLen i)
  · exact fun i m => walk_mirror _ m
  · intro i j s σ l r h
    apply F₀.eq_of_labels i j s σ l r
    cases s <;> exact h

/-- If `n ≥ 3`, then there is a seed for some coding of rank `n`. -/
public lemma exists_seed (hn : 3 ≤ n) : ∃ p : Coding n, Nonempty (Seed p) := by
  obtain ⟨F₀⟩ := nonempty_filler hn
  exact exists_seed_of_filler hn F₀

end MathlibExt.GroupTheory.FreeGroupCharacteristicQuotientRankKourovka17Problem62Wanted
