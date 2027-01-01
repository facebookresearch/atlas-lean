/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallelDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn

/-!
# Hierarchic parallel scheduling belongs to NP

A certificate for an instance `i` is a triple `(s, G, M)`: a list `s` of start times, one for each
task, and two tables of blocks, where a block is a list of tasks. An entry of `G` stands for a
hierarchic parallel graph (HPG) and an entry of `M` for the middle parts of a diamond, each with
its tasks in the order in which `HPG.before` and `Branches.before` number the nodes.
`check i (s, G, M)` asks that

* the instance is well formed as an instance of PRECEDENCE CONSTRAINED SCHEDULING and `s` is a
  schedule on its processors that meets the deadline and the precedence constraints (`schedule`);
* every block arises from a single task or from other blocks by a rule of the graph grammar
  (`tables`);
* some block of `G` has as many entries as there are tasks and contains every task.

The results are:

* `check_sound`: an instance with a passing certificate is well formed and feasible.
* `check_complete`: a well-formed feasible instance has a passing certificate of polynomially
  bounded encoded length, built from the start times of a schedule and the contiguous parts of one
  list of all tasks.
* `precedenceConstrainedSchedulingHierarchicParallel_mem_NP`: the problem belongs to NP, by
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel

open PrecedenceConstrainedScheduling (Task Prec taskLength running
  PrecedenceConstrainedSchedulingInstance PrecedenceConstrainedSchedulingFeasible)

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := PrecedenceConstrainedSchedulingInstance
private abbrev Cert := List ℕ × List (List ℕ) × List (List ℕ)

variable {E : List (ℕ × ℕ)} {S : List ℕ}

/-! ### Blocks of tasks -/

/-- For all `a` in `A` and `b` in `B`, the pair `(a, b)` is in `E` exactly when `k` is true, and
`(b, a)` is not in `E`. -/
private def cross (E : List (ℕ × ℕ)) (k : Bool) (A B : List ℕ) : Bool :=
  A.all fun a => B.all fun b => decide (decide ((a, b) ∈ E) = k) && !decide ((b, a) ∈ E)

private theorem cross_iff {k : Bool} {A B : List ℕ} : cross E k A B = true ↔
    ∀ a ∈ A, ∀ b ∈ B, ((a, b) ∈ E ↔ k = true) ∧ (b, a) ∉ E := by
  simp [cross, Bool.eq_iff_iff (b := k)]

/-- The list `S` has `n` entries and, for all positions `x` and `y` in it, the pair of the entries
at `x` and `y` is in `E` exactly when `P x y` is true. -/
private def Fits (E : List (ℕ × ℕ)) (n : ℕ) (P : ℕ → ℕ → Bool) (S : List ℕ) : Prop :=
  S.length = n ∧ ∀ x y a b, S[x]? = some a → S[y]? = some b → ((a, b) ∈ E ↔ P x y = true)

/-- For some HPG, `E` relates the entries of `S` as the partial order of the HPG relates its nodes
`0, 1, …`. -/
private def IsGraph (E : List (ℕ × ℕ)) (S : List ℕ) : Prop :=
  ∃ t : HPG, Fits E t.size t.before S

/-- For the middle parts of some diamond, `E` relates the entries of `S` as the partial order of
these parts relates their nodes `0, 1, …`. -/
private def IsMiddle (E : List (ℕ × ℕ)) (S : List ℕ) : Prop :=
  ∃ t : Branches, Fits E t.size t.before S

/-- The relation that is `P` on the numbers below `m`, is `Q` shifted by `m` on the others, has the
value `k` from the numbers below `m` to the others, and is false from the others back. -/
private def join (m : ℕ) (k : Bool) (P Q : ℕ → ℕ → Bool) (x y : ℕ) : Bool :=
  if x < m then if y < m then P x y else k else if y < m then false else Q (x - m) (y - m)

/-- Let `R` agree with `join m k P Q` below `m + n`. The lists that fit `R` and have `m + n` entries
are the concatenations `A ++ B` of a list `A` of `m` entries that fits `P` and a list `B` of `n`
entries that fits `Q` with `cross E k A B`. -/
private theorem fits_append {m n : ℕ} {k : Bool} {P Q R : ℕ → ℕ → Bool}
    (h : ∀ x y, x < m + n → y < m + n → R x y = join m k P Q x y) :
    Fits E (m + n) R S ↔
      ∃ A B, A ++ B = S ∧ Fits E m P A ∧ Fits E n Q B ∧ cross E k A B = true := by
  have lt {A : List ℕ} {x a : ℕ} (hx : A[x]? = some a) : x < A.length := by grind
  constructor
  · rintro ⟨hl, hf⟩
    obtain ⟨A, B, rfl, rfl⟩ : ∃ A B, A ++ B = S ∧ A.length = m :=
      ⟨S.take m, S.drop m, List.take_append_drop .., by simp [hl]⟩
    obtain rfl : B.length = n := by simpa using hl
    replace hf x y a b hx hy := (hf x y a b hx hy).trans (by rw [h x y (by grind) (by grind)])
    have left {x a : ℕ} (hx : A[x]? = some a) : (A ++ B)[x]? = some a := by grind
    have right {x a : ℕ} (hx : B[x]? = some a) : (A ++ B)[A.length + x]? = some a := by
      rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, hx]
    refine ⟨A, B, rfl, ⟨rfl, fun x y a b hx hy => ?_⟩, ⟨rfl, fun x y a b hx hy => ?_⟩,
      cross_iff.2 fun a ha b hb => ?_⟩
    · simpa [join, lt hx, lt hy] using hf _ _ _ _ (left hx) (left hy)
    · simpa [join] using hf _ _ _ _ (right hx) (right hy)
    · obtain ⟨x, hx⟩ := List.mem_iff_getElem?.1 ha
      obtain ⟨y, hy⟩ := List.mem_iff_getElem?.1 hb
      exact ⟨by simpa [join, lt hx] using hf _ _ _ _ (left hx) (right hy),
        by simpa [join, lt hx] using hf _ _ _ _ (right hy) (left hx)⟩
  · rintro ⟨A, B, rfl, ⟨rfl, hA⟩, ⟨rfl, hB⟩, hc⟩
    refine ⟨List.length_append, fun x y a b hx hy => ?_⟩
    have := cross_iff.1 hc
    rw [h x y (by grind) (by grind), join]
    grind

private theorem HPG.size_pos : ∀ t : HPG, 0 < t.size
  | .node => Nat.one_pos
  | .series a _ => Nat.add_pos_left a.size_pos _
  | .diamond a _ _ => Nat.add_pos_left (Nat.add_pos_left a.size_pos _) _

private theorem Branches.size_pos : ∀ t : Branches, 0 < t.size
  | .one a => a.size_pos
  | .cons a _ => Nat.add_pos_left a.size_pos _

mutual
private theorem HPG.before_lt (t : HPG) (x y : ℕ) (h : t.before x y = true) : x < t.size := by
  cases t with
  | node => simp [HPG.before] at h
  | series a b =>
    have := HPG.before_lt b (x - a.size) (y - a.size)
    simp only [HPG.size, HPG.before] at *
    grind
  | diamond a b c =>
    have := Branches.before_lt b (x - a.size) (y - a.size)
    have := HPG.before_lt c (x - (a.size + b.size)) (y - (a.size + b.size))
    simp only [HPG.size, HPG.before] at *
    grind

private theorem Branches.before_lt (t : Branches) (x y : ℕ) (h : t.before x y = true) :
    x < t.size := by
  cases t with
  | one a => exact HPG.before_lt a x y (by simpa only [Branches.before] using h)
  | cons a b =>
    have := Branches.before_lt b (x - a.size) (y - a.size)
    simp only [Branches.size, Branches.before] at *
    grind
end

private theorem isGraph_iff : IsGraph E S ↔ (S.length = 1 ∧ cross E false S S = true) ∨
    ∃ A, IsGraph E A ∧ ∃ C, IsGraph E C ∧ ((A ++ C = S ∧ cross E true A C = true) ∨
      ∃ B, IsMiddle E B ∧ A ++ (B ++ C) = S ∧ cross E true A (B ++ C) = true ∧
        cross E true B C = true) := by
  have series (a c : HPG) := fits_append (E := E) (S := S) (k := true) (P := a.before)
    (Q := c.before) (R := (HPG.series a c).before) (m := a.size) (n := c.size) fun x y hx hy => by
      grind [HPG.before, join]
  have diamond (a : HPG) (b : Branches) (c : HPG) := fits_append (E := E) (S := S) (k := true)
    (P := a.before) (Q := join b.size true b.before c.before) (R := (HPG.diamond a b c).before)
    (m := a.size) (n := b.size + c.size) fun x y hx hy => by
      have := b.before_lt (x - a.size) (y - a.size)
      grind [HPG.before, join]
  simp only [← Nat.add_assoc] at diamond
  constructor
  · rintro ⟨_ | ⟨a, c⟩ | ⟨a, b, c⟩, h⟩
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 h.1
      exact .inl ⟨rfl, by simpa [cross_iff, HPG.before] using h.2 0 0 v v⟩
    · obtain ⟨A, C, rfl, hA, hC, h⟩ := (series a c).1 h
      exact .inr ⟨A, ⟨a, hA⟩, C, ⟨c, hC⟩, .inl ⟨rfl, h⟩⟩
    · obtain ⟨A, T, rfl, hA, hT, h⟩ := (diamond a b c).1 h
      obtain ⟨B, C, rfl, hB, hC, h'⟩ := (fits_append fun _ _ _ _ => rfl).1 hT
      exact .inr ⟨A, ⟨a, hA⟩, C, ⟨c, hC⟩, .inr ⟨B, ⟨b, hB⟩, rfl, h, h'⟩⟩
  · rintro (⟨hl, h⟩ | ⟨A, ⟨a, hA⟩, C, ⟨c, hC⟩, ⟨rfl, h⟩ | ⟨B, ⟨b, hB⟩, rfl, h, h'⟩⟩)
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 hl
      refine ⟨.node, rfl, fun x y a b hx hy => ?_⟩
      have := cross_iff.1 h
      grind [HPG.before]
    · exact ⟨.series a c, (series a c).2 ⟨A, C, rfl, hA, hC, h⟩⟩
    · exact ⟨.diamond a b c, (diamond a b c).2
        ⟨A, _, rfl, hA, (fits_append fun _ _ _ _ => rfl).2 ⟨B, C, rfl, hB, hC, h'⟩, h⟩⟩

private theorem isMiddle_iff : IsMiddle E S ↔ IsGraph E S ∨
    ∃ A, IsGraph E A ∧ ∃ B, IsMiddle E B ∧ A ++ B = S ∧ cross E false A B = true := by
  have cons (a : HPG) (b : Branches) := fits_append (E := E) (S := S) (k := false) (P := a.before)
    (Q := b.before) (R := (Branches.cons a b).before) (m := a.size) (n := b.size)
    fun x y hx hy => by grind [Branches.before, join]
  constructor
  · rintro ⟨a | ⟨a, b⟩, h⟩
    · exact .inl ⟨a, h⟩
    · obtain ⟨A, B, rfl, hA, hB, h⟩ := (cons a b).1 h
      exact .inr ⟨A, ⟨a, hA⟩, B, ⟨b, hB⟩, rfl, h⟩
  · rintro (⟨a, h⟩ | ⟨A, ⟨a, hA⟩, B, ⟨b, hB⟩, rfl, h⟩)
    · exact ⟨.one a, h⟩
    · exact ⟨.cons a b, (cons a b).2 ⟨A, B, rfl, hA, hB, h⟩⟩

/-! ### The block tables -/

/-- The check of two tables `G` and `M` of blocks against `E`. No block is empty. A block of `G` is
a single task not related to itself, or `A ++ C` for blocks `A` and `C` of `G` with `A` before `C`,
or `A ++ (B ++ C)` for blocks `A` and `C` of `G` and `B` of `M` with `A` before `B ++ C` and `B`
before `C`. A block of `M` is a block of `G`, or `A ++ B` for a block `A` of `G` and a block `B` of
`M` with no pair of `E` between `A` and `B`. Here `A` before `C` means `cross E true A C`. -/
private def tables (E : List (ℕ × ℕ)) (G M : List (List ℕ)) : Bool :=
  (G ++ M).all (fun S => !decide (S = [])) &&
    (G.all fun S => decide (S.length = 1) && cross E false S S ||
      G.any fun A => G.any fun C => decide (A ++ C = S) && cross E true A C ||
        M.any fun B => decide (A ++ (B ++ C) = S) && (cross E true A (B ++ C) &&
          cross E true B C)) &&
    M.all fun S => decide (S ∈ G) ||
      G.any fun A => M.any fun B => decide (A ++ B = S) && cross E false A B

/-- The blocks of at most `n` tasks in tables that pass the check stand for HPGs (table `G`) and
middle parts of diamonds (table `M`). -/
private theorem tables_sound {G M : List (List ℕ)} (h : tables E G M = true) (n : ℕ) :
    ∀ S : List ℕ, S.length ≤ n → (S ∈ G → IsGraph E S) ∧ (S ∈ M → IsMiddle E S) := by
  simp only [tables, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_append] at h
  obtain ⟨⟨h0, hG⟩, hM⟩ := h
  have pos {S : List ℕ} (h : S ∈ G ∨ S ∈ M) : 0 < S.length := List.length_pos_iff.2 (h0 S h)
  induction n with
  | zero => exact fun S hS => ⟨fun h => absurd (pos (.inl h)) (by omega),
      fun h => absurd (pos (.inr h)) (by omega)⟩
  | succ n ih =>
    intro S hS
    have g (h : S ∈ G) : IsGraph E S := by
      refine isGraph_iff.2 ((hG S h).imp_right ?_)
      rintro ⟨A, hA, C, hC, h⟩
      have := pos (.inl hA)
      have := pos (.inl hC)
      rcases h with ⟨rfl, hc⟩ | ⟨B, hB, rfl, hc⟩ <;> simp only [List.length_append] at hS
      · exact ⟨A, (ih A (by omega)).1 hA, C, (ih C (by omega)).1 hC, .inl ⟨rfl, hc⟩⟩
      · exact ⟨A, (ih A (by omega)).1 hA, C, (ih C (by omega)).1 hC,
          .inr ⟨B, (ih B (by omega)).2 hB, rfl, hc⟩⟩
    refine ⟨g, fun h => isMiddle_iff.2 ((hM S h).imp g ?_)⟩
    rintro ⟨A, hA, B, hB, rfl, hc⟩
    have := pos (.inl hA)
    have := pos (.inr hB)
    rw [List.length_append] at hS
    exact ⟨A, (ih A (by omega)).1 hA, B, (ih B (by omega)).2 hB, rfl, hc⟩

open Classical in
/-- The contiguous parts of `L` with the property `P`. -/
private noncomputable def parts (L : List ℕ) (P : List ℕ → Prop) : List (List ℕ) :=
  (L.tails.flatMap List.inits).filter fun S => decide (P S)

private theorem mem_parts {L : List ℕ} {P : List ℕ → Prop} :
    S ∈ parts L P ↔ S <:+: L ∧ P S := by
  simp [parts, List.infix_iff_prefix_suffix, and_comm]

/-- The tables of all contiguous parts of `L` that stand for HPGs, or for middle parts of diamonds,
pass the check. -/
private theorem tables_parts (L : List ℕ) :
    tables E (parts L (IsGraph E)) (parts L (IsMiddle E)) = true := by
  simp only [tables, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, List.mem_append, mem_parts]
  refine ⟨⟨?_, fun S ⟨hS, h⟩ => (isGraph_iff.1 h).imp_right ?_⟩,
    fun S ⟨hS, h⟩ => (isMiddle_iff.1 h).imp (⟨hS, ·⟩) ?_⟩
  · rintro _ (⟨-, t, h, -⟩ | ⟨-, t, h, -⟩) rfl <;> exact t.size_pos.ne h
  · rintro ⟨A, hA, C, hC, ⟨rfl, hc⟩ | ⟨B, hB, rfl, hc⟩⟩
    · exact ⟨A, ⟨.trans ⟨[], C, rfl⟩ hS, hA⟩, C, ⟨.trans ⟨A, [], by simp⟩ hS, hC⟩, .inl ⟨rfl, hc⟩⟩
    · exact ⟨A, ⟨.trans ⟨[], _, rfl⟩ hS, hA⟩, C, ⟨.trans ⟨A ++ B, [], by simp⟩ hS, hC⟩,
        .inr ⟨B, ⟨.trans ⟨A, C, by simp⟩ hS, hB⟩, rfl, hc⟩⟩
  · rintro ⟨A, hA, B, hB, rfl, hc⟩
    exact ⟨A, ⟨.trans ⟨[], B, rfl⟩ hS, hA⟩, B, ⟨.trans ⟨A, [], by simp⟩ hS, hB⟩, rfl, hc⟩

/-! ### The order and the schedule -/

/-- The precedence order of `i` is that of an HPG exactly when some list of as many entries as there
are tasks contains every task and stands for an HPG (`IsGraph`). -/
private theorem isHierarchicParallel_iff {i : Inst} : IsHierarchicParallel i ↔
    ∃ L, IsGraph i.2.2.1 L ∧ L.length = i.1.length ∧ ∀ k < i.1.length, k ∈ L := by
  constructor
  · rintro ⟨t, e, h⟩
    have hn : t.size = i.1.length := by simpa using (Fintype.card_congr e).symm
    refine ⟨List.ofFn fun x => (e.symm x).val, ⟨t, List.length_ofFn, fun x y a b hx hy => ?_⟩,
      by simp [hn], fun k hk => List.mem_ofFn.2 ⟨e ⟨k, hk⟩, by simp⟩⟩
    simp only [List.getElem?_ofFn, Option.dite_none_right_eq_some, Option.some.injEq] at hx hy
    obtain ⟨hx, rfl⟩ := hx
    obtain ⟨hy, rfl⟩ := hy
    simpa [Prec] using h (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩)
  · rintro ⟨L, ⟨t, ht, h⟩, hn, hL⟩
    have hm (a : Task i) : a.val ∈ L := hL a a.isLt
    let e (a : Task i) : Fin t.size := ⟨L.idxOf a.val, ht ▸ List.idxOf_lt_length_iff.2 (hm a)⟩
    have he : Function.Injective e := fun a b hab =>
      Fin.ext ((List.idxOf_inj (hm a)).1 (congrArg Fin.val hab))
    exact ⟨t, .ofBijective e ((Fintype.bijective_iff_injective_and_card e).2
      ⟨he, by simp [← ht, hn]⟩), fun a b =>
        h _ _ _ _ (List.getElem?_idxOf (hm a)) (List.getElem?_idxOf (hm b))⟩

/-- The check of a list `s` of start times against an instance `i`: every length is `1`; the number
of processors and the deadline are positive; every listed pair `(t, t')` names two tasks, `t`
starts before `t'`, and `(t, t'')` is listed for every listed pair `(t', t'')`; and every start time
is below the deadline and occurs at most as often as there are processors. -/
private def schedule (i : Inst) (s : List ℕ) : Bool :=
  (i.1.all fun l => decide (l = 1)) && decide (0 < i.2.1) && decide (0 < i.2.2.2) &&
    (i.2.2.1.all fun p => decide (p.1 < i.1.length) && decide (p.2 < i.1.length) &&
      decide (s.getD p.1 0 < s.getD p.2 0) &&
      i.2.2.1.all fun q => !decide (p.2 = q.1) || decide ((p.1, q.2) ∈ i.2.2.1)) &&
    s.all fun u => decide (u < i.2.2.2) &&
      !decide (i.2.1 < (s.filter fun v => decide (v = u)).length)

/-- The start times `σ` pass exactly when `i` is well formed as an instance of PRECEDENCE
CONSTRAINED SCHEDULING and `σ` is a schedule on its processors that meets the deadline and the
precedence constraints. -/
private theorem schedule_iff {i : Inst} {σ : Task i → ℕ} : schedule i (List.ofFn σ) = true ↔
    PrecedenceConstrainedScheduling.WellFormed i ∧ (∀ u, (running i σ u).card ≤ i.2.1) ∧
      (∀ t, σ t + taskLength i t ≤ i.2.2.2) ∧
      ∀ t t', Prec i t t' → σ t + taskLength i t ≤ σ t' := by
  simp only [schedule, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.forall_mem_ofFn_iff]
  by_cases hu : ∀ l ∈ i.1, l = 1
  swap
  · exact iff_of_false (hu ·.1.1.1.1) (hu ·.1.1)
  have one (a : Task i) : taskLength i a = 1 := hu _ (List.get_mem _ _)
  have card (u : ℕ) :
      (running i σ u).card = ((List.ofFn σ).filter fun v => decide (v = u)).length := by
    rw [← List.countP_eq_length_filter, List.countP_ofFn, running]
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, one, decide_eq_true_eq]
    omega
  simp only [one, card, Nat.succ_le_iff]
  constructor
  · rintro ⟨⟨⟨⟨-, hm⟩, hD⟩, hE⟩, hs⟩
    have inc (a b : Task i) (p : Prec i a b) : σ a < σ b := by simpa using (hE _ p).1.2
    refine ⟨⟨hu, hm, fun p hp => (hE p hp).1.1, { irrefl a p := (inc a a p).false, trans := ?_ },
      hD⟩, fun u => ?_, fun a => (hs a).1, inc⟩
    · exact fun a b c p q => ((hE _ p).2 _ q).resolve_left (by simp)
    by_cases h : u ∈ List.ofFn σ
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 h
      exact (hs a).2
    · rw [List.filter_eq_nil_iff.2 fun v hv => by grind]
      exact Nat.zero_le _
  · rintro ⟨⟨-, hm, hE, hP, hD⟩, hc, hd, inc⟩
    refine ⟨⟨⟨⟨hu, hm⟩, hD⟩, fun p hp => ⟨⟨hE p hp, ?_⟩, fun q hq => ?_⟩⟩, fun a => ⟨hd a, hc _⟩⟩
    · simpa [hE p hp] using inc ⟨p.1, (hE p hp).1⟩ ⟨p.2, (hE p hp).2⟩ hp
    · refine or_iff_not_imp_left.2 fun h => ?_
      exact hP.trans ⟨p.1, (hE p hp).1⟩ ⟨p.2, (hE p hp).2⟩ ⟨q.2, (hE q hq).2⟩ hp
        (by simpa [Prec, not_not.1 h] using hq)

/-! ### The certificate check -/

/-- The check of a certificate `(s, G, M)` against an instance `i`. The list `s` passes `schedule`
and has one start time for each task, the tables `G` and `M` pass `tables`, and some block of `G`
has as many entries as there are tasks and contains every task. -/
private def check (i : Inst) (w : Cert) : Bool :=
  schedule i w.1 && tables i.2.2.1 w.2.1 w.2.2 && decide (w.1.length = i.1.length) &&
    w.2.1.any fun L => decide (L.length = i.1.length) &&
      (List.range i.1.length).all fun k => decide (k ∈ L)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw fun z : Inst × Cert => check z.1 z.2 := by
  unfold check schedule tables cross
  fun_prop

/-- **Soundness.** An instance with a passing certificate is well formed and feasible. -/
private theorem check_sound {i : Inst} {w : Cert} (h : check i w = true) :
    WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i := by
  obtain ⟨s, G, M⟩ := w
  simp only [check, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range] at h
  obtain ⟨⟨⟨hs, hT⟩, hl⟩, L, hL, hn⟩ := h
  obtain ⟨σ, rfl⟩ : ∃ σ : Task i → ℕ, List.ofFn σ = s :=
    ⟨fun a => s[a], List.ext_getElem (by simp [hl]) (by simp)⟩
  obtain ⟨hw, h⟩ := schedule_iff.1 hs
  exact ⟨⟨hw, isHierarchicParallel_iff.2 ⟨L, (tables_sound hT _ L le_rfl).1 hL, hn⟩⟩, σ, h⟩

/-- If `L` has at most `N` entries, each at most `N`, then the encoding of the list of its
contiguous parts with the property `P` has at most `(N + 1)² (2 N (2 N + 1) + 1)` bits. -/
private theorem length_parts {L : List ℕ} {P : List ℕ → Prop} {N : ℕ} (hL : L.length ≤ N)
    (h : ∀ k ∈ L, k ≤ N) : (bitEncode (parts L P)).length ≤
      (N + 1) * (N + 1) * (2 * (N * (2 * N + 1)) + 1) := by
  refine (PolyRaw.length_encode_list_le _ _ fun S hS => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · have hS := (mem_parts.1 hS).1
    refine (PolyRaw.length_encode_list_le S N fun k hk => ?_).trans
      (Nat.mul_le_mul_right _ (hS.length_le.trans hL))
    rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le.2 ((h k (hS.subset hk)).trans_lt Nat.lt_two_pow_self)
  · refine (List.length_filter_le ..).trans ?_
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ (N + 1) fun n hn => ?_).trans ?_
    · obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hn
      have := ((List.mem_tails ..).1 hT).length_le
      rw [List.length_inits]
      omega
    · simpa using hL

/-- **Completeness.** Let `i` be a well-formed feasible instance whose encoding has at most `N`
bits. Then `i` has a passing certificate whose encoding has at most
`2 N (2 N + 1) + 1 + 3 (N + 1)² (2 N (2 N + 1) + 1) + 1` bits: the start times of a schedule and
two tables of contiguous parts of one list of all tasks. -/
private theorem check_complete {i : Inst} {N : ℕ} (hw : WellFormed i)
    (hf : PrecedenceConstrainedSchedulingFeasible i) (hN : (bitEncode i).length ≤ N) :
    ∃ w : Cert, check i w = true ∧ (bitEncode w).length ≤ 2 * (N * (2 * N + 1)) + 1 +
      (3 * ((N + 1) * (N + 1) * (2 * (N * (2 * N + 1)) + 1)) + 1) := by
  obtain ⟨σ, hσ⟩ := hf
  obtain ⟨L, hG, hl, hL⟩ := isHierarchicParallel_iff.1 hw.2
  have hn : i.1.length ≤ N :=
    (PolyRaw.length_le_encode_list _).trans ((PolyRaw.length_encode_fst_le i).trans hN)
  have hD : (bitEncode i.2.2.2).length ≤ N := (PolyRaw.length_encode_snd_le i.2.2).trans
    ((PolyRaw.length_encode_snd_le i.2).trans ((PolyRaw.length_encode_snd_le i).trans hN))
  have hs : (bitEncode (List.ofFn σ)).length ≤ N * (2 * N + 1) := by
    refine (PolyRaw.length_encode_list_le _ N fun u hu => ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hn))
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hu
    exact (PolyRaw.length_encode_nat_mono (le_of_add_le_left (hσ.2.1 a))).trans hD
  have hp : (List.range i.1.length).Perm L := (List.subperm_of_subset List.nodup_range
    fun k hk => hL k (List.mem_range.1 hk)).perm_of_length_le (by simp [hl])
  have ht (P) := length_parts (P := P) (hl.trans_le hn) fun k hk =>
    (List.mem_range.1 (hp.mem_iff.2 hk)).le.trans hn
  refine ⟨(List.ofFn σ, parts L (IsGraph i.2.2.1), parts L (IsMiddle i.2.2.1)), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq,
      List.mem_range]
    exact ⟨⟨⟨schedule_iff.2 ⟨hw.1, hσ⟩, tables_parts L⟩, List.length_ofFn⟩, L,
      mem_parts.2 ⟨List.infix_rfl, hG⟩, hl, hL⟩
  · have h₁ := ht (IsGraph i.2.2.1)
    have h₂ := ht (IsMiddle i.2.2.1)
    rw [PolyRaw.length_encode_prod (_, _), PolyRaw.length_encode_prod (_, _)]
    dsimp only
    omega

/-- **PRECEDENCE CONSTRAINED SCHEDULING for hierarchic parallel graphs belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem precedenceConstrainedSchedulingHierarchicParallel_mem_NP :
    precedenceConstrainedSchedulingHierarchicParallelDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (α := Inst) (β := Cert)
    (polyCanonical_prod cl (polyCanonical_prod cn
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn)))
    (polyDecodable_prod dl (polyDecodable_prod dn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn)))
    (polyCanonical_prod cl (polyCanonical_prod (polyCanonical_list cl) (polyCanonical_list cl)))
    (polyDecodable_prod dl (polyDecodable_prod (polyDecodable_list dl) (polyDecodable_list dl)))
    (P := fun i => WellFormed i ∧ PrecedenceConstrainedSchedulingFeasible i) (fun x => ?_)
    polyRaw_check (fun _ _ h => check_sound h)
    (2 * (.X * (2 * .X + 1)) + 1 + (3 * ((.X + 1) * (.X + 1) * (2 * (.X * (2 * .X + 1)) + 1)) + 1))
    fun i hi => ?_
  · cases hx : bitDecode (α := Inst) x <;>
      simp [precedenceConstrainedSchedulingHierarchicParallelDec, hx]
  · simpa using check_complete hi.1 hi.2 le_rfl

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingHierarchicParallel
