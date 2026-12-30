/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderRecurrence

/-!
# Systems of states with one counter

The states of these systems are finitely many up to a natural number, the counter. The Boolean
check `checkGrow` certifies that the numbers of paths from a state whose counter can grow have given
first values and a given linear recurrence (`sat_of_checkGrow`). For three families of sets of
patterns of length three, such a system counts the avoiding weak ascent sequences:

* `paths_start_012`: the set contains `012`, `102` and `120`, but not `000` and `001`;
* `paths_start_001`: the set contains `001`, but not `010`, `011`, `012`, `021` and `120`;
* `paths_start_021`: the set contains `011`, `021` and at least one of `010`, `100` and `102`, but
  not `000`, `001` and `012`.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Entry Flags Sat Sym anyUsed comb killAbove killBelow sweep)

variable {σ : Type}

@[expose] public section

/-! ### Systems with one counter -/

-- From the state `s` with counter `i`, the next letter leads to the states of `stay` with the same
-- counter, to those of `low` with counter zero, and, for every `k < i`, to those of `each` with
-- counter `k`, to those of `eachLow` with counter zero, and to those of `tri` with counter `k`, the
-- last ones in `i - k` ways. The number for no further letter is `base`.
structure Rule (σ : Type) where
  (base : ℕ)
  (stay low each eachLow tri : List σ)

def cnt (R : σ → Rule σ) : ℕ → σ → ℕ → ℕ
  | 0, s, _ => (R s).base
  | n + 1, s, i => ((R s).stay.map fun t => cnt R n t i).sum +
      ((R s).low.map fun t => cnt R n t 0).sum +
      ((R s).each.map fun t => ∑ k ∈ Finset.range i, cnt R n t k).sum +
      ((R s).eachLow.map fun t => i * cnt R n t 0).sum +
      ((R s).tri.map fun t => ∑ k ∈ Finset.range i, (i - k) * cnt R n t k).sum

-- The number of paths from a state whose counter can also grow by one without other changes.
def grow (R : σ → Rule σ) (z : σ) : ℕ → ℕ → ℕ
  | 0, _ => (R z).base
  | n + 1, j => grow R z n (j + 1) + cnt R (n + 1) z j

-- The coordinates of a linear system for the numbers `grow R z n 0`; see `coord_eq`.
inductive Coord (σ : Type) where
  | one : Coord σ
  | zero (s : σ) : Coord σ
  | zeros (s : σ) : Coord σ
  | weighted (s : σ) : Coord σ
  | below (s : σ) : Coord σ
  | under (s : σ) : Coord σ
  | diag (s : σ) : Coord σ
deriving DecidableEq

def Coord.row (R : σ → Rule σ) : Coord σ → List (Coord σ)
  | one => [one]
  | zero s => ((R s).stay ++ (R s).low).map zero
  | zeros s => zeros s :: ((R s).stay ++ (R s).low).map zero
  | weighted s => [weighted s, zeros s]
  | below s => [below s, diag s]
  | under s => [under s, below s, diag s]
  | diag s => replicate (R s).base one ++ (R s).stay.map diag ++ (R s).low.map zeros ++
      (R s).each.map below ++ (R s).eachLow.map weighted ++ (R s).tri.map under

def Coord.val (R : σ → Rule σ) : ℕ → Coord σ → ℕ :=
  walks (Coord.row R) fun
    | one => 1
    | zero s | zeros s | diag s => (R s).base
    | _ => 0

end

private theorem sum_map_sum {α β : Type} (l : List α) (s : Finset β) (f : α → β → ℕ) :
    (l.map fun t => ∑ b ∈ s, f t b).sum = ∑ b ∈ s, (l.map fun t => f t b).sum :=
  Multiset.sum_map_sum_map (l : Multiset α) s.val

private theorem val_succ (R : σ → Rule σ) (n : ℕ) (x : Coord σ) :
    x.val R (n + 1) = ((x.row R).map (Coord.val R n)).sum := rfl

private theorem val_eq (R : σ → Rule σ) (n : ℕ) :
    Coord.one.val R n = 1 ∧ ∀ s, (Coord.zero s).val R n = cnt R n s 0 ∧
      (Coord.zeros s).val R n = ∑ m ∈ Finset.range (n + 1), cnt R (n - m) s 0 ∧
      (Coord.weighted s).val R n = ∑ m ∈ Finset.range (n + 1), m * cnt R (n - m) s 0 ∧
      (Coord.below s).val R n =
        ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range m, cnt R (n - m) s k ∧
      (Coord.under s).val R n =
        ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range m, (m - k) * cnt R (n - m) s k ∧
      (Coord.diag s).val R n = ∑ m ∈ Finset.range (n + 1), cnt R (n - m) s m := by
  induction n with
  | zero => simp [Coord.val, walks, cnt]
  | succ n ih =>
    obtain ⟨h1, h⟩ := ih
    refine ⟨by simpa [val_succ, Coord.row] using h1, fun s => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [val_succ, Coord.row, Function.comp_def, cnt, h]
    · rw [Finset.sum_range_succ']
      simp [val_succ, Coord.row, Function.comp_def, cnt, h]
    · rw [Finset.sum_range_succ']
      simp [val_succ, Coord.row, h, add_mul, Finset.sum_add_distrib]
    · rw [Finset.sum_range_succ']
      simp [val_succ, Coord.row, h, Finset.sum_range_succ, Finset.sum_add_distrib]
    · rw [Finset.sum_range_succ']
      have h2 (m : ℕ) : ∑ k ∈ Finset.range (m + 1), (m + 1 - k) * cnt R (n + 1 - (m + 1)) s k =
          ∑ k ∈ Finset.range m, (m - k) * cnt R (n - m) s k +
            (∑ k ∈ Finset.range m, cnt R (n - m) s k + cnt R (n - m) s m) := by
        rw [Finset.sum_range_succ, ← Nat.add_assoc, ← Finset.sum_add_distrib,
          Nat.add_sub_add_right, Nat.add_sub_cancel_left, Nat.one_mul]
        refine congrArg (· + _) (Finset.sum_congr rfl fun k hk => ?_)
        rw [Nat.sub_add_comm (Finset.mem_range.mp hk).le, Nat.add_mul, Nat.one_mul]
      simp only [h2, Finset.sum_add_distrib]
      simp [val_succ, Coord.row, h]
    · rw [Finset.sum_range_succ]
      have h2 : ∑ m ∈ Finset.range (n + 1), cnt R (n + 1 - m) s m =
          ∑ m ∈ Finset.range (n + 1), cnt R (n - m + 1) s m :=
        Finset.sum_congr rfl fun m hm => by
          rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      simp only [h2, cnt, Finset.sum_add_distrib, ← sum_map_sum, val_succ, Coord.row,
        map_replicate, map_append, map_map, sum_append, sum_replicate_nat, Function.comp_def, h1, h,
        Nat.sub_self, Nat.mul_one]
      omega

private theorem grow_eq (R : σ → Rule σ) (z : σ) : ∀ n j : ℕ,
    grow R z n j = ∑ m ∈ Finset.range (n + 1), cnt R (n - m) z (j + m)
  | 0, j => by simp [grow, cnt]
  | n + 1, j => by
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [grow, grow_eq R z n, Nat.add_sub_add_right, Nat.sub_zero, Nat.add_zero,
      Nat.add_assoc, Nat.add_comm 1]

@[expose] public section

/-! ### The pattern `012` -/

-- The states of the sequences that avoid `012` and may repeat their first letter. The first state
-- has a letter `0` and `i + 1` larger values. In a state `some (z, y, b)`, the letters `0` and `y`
-- have `i` unused values between them; `z` and `y` say whether these letters are usable, and `b`
-- whether a larger letter occurs.
def rule012 (F : Flags) : Option (Bool × Bool × Bool) → Rule (Option (Bool × Bool × Bool))
  | none =>
    let t := some (!F.p010, !F.p011, false)
    ⟨1, if F.p021 then [] else [t], if F.p021 then [t] else [], if F.p021 then [] else [t],
      if F.p021 then [t] else [], []⟩
  | some (z, y, b) =>
    let t₁ := some (!F.p100, y && !(F.p101 || F.p201 && b), b)
    let t₂ := some (z && !(F.p210 || F.p010), !(F.p011 || F.p100), true)
    let k := F.p110 || F.p210 && b
    let t₃ := some (z && !(k || F.p010), !(F.p011 || F.p100 && b), b)
    ⟨1, (if z && !F.p201 then [t₁] else []) ++ if y && !(k || F.p021) then [t₃] else [],
      (if z && F.p201 then [t₁] else []) ++ if y && (k || F.p021) then [t₃] else [],
      if F.p210 || F.p021 then [] else [t₂], if F.p210 || F.p021 then [t₂] else [], []⟩

end

private theorem cnt012_succ (F : Flags) (n : ℕ) (z y b : Bool) (i : ℕ) :
    cnt (rule012 F) (n + 1) (some (z, y, b)) i =
      (if z then cnt (rule012 F) n (some (!F.p100, y && !(F.p101 || F.p201 && b), b))
        (if F.p201 then 0 else i) else 0) +
      (∑ k ∈ Finset.range i, cnt (rule012 F) n
        (some (z && !(F.p210 || F.p010), !(F.p011 || F.p100), true))
          (if F.p210 || F.p021 then 0 else k) +
      if y then cnt (rule012 F) n (some (z && !(F.p110 || F.p210 && b || F.p010),
        !(F.p011 || F.p100 && b), b)) (if F.p110 || F.p210 && b || F.p021 then 0 else i)
          else 0) := by
  rw [cnt]
  generalize cnt (rule012 F) n = c
  simp only [rule012]
  cases z <;> cases y <;> cases F.p201 <;> cases F.p210 || F.p021 <;>
    cases F.p110 || F.p210 && b || F.p021 <;> simp <;> omega

private theorem paths012 {F : Flags} (h0 : F.p000 = false) (h1 : F.p001 = false)
    (h2 : F.p012 = true) (h3 : F.p102 = true) (h4 : F.p120 = true) : ∀ (n : ℕ) (z y : Bool)
      (i r : ℕ) (a₁ a₂ a₃ : Bool), paths F n (false, letter z a₁ ::
        (replicate i (.site false a₂) ++ letter y a₃ :: replicate r .dead)) =
          cnt (rule012 F) n (some (z, y, decide (0 < r))) i
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, z, y, i, r, a₁, a₂, a₃ => by
    have ih := paths012 h0 h1 h2 h3 h4 n
    have e1 : upd F false [] true a₁ (replicate i (.site false a₂) ++ letter y a₃ ::
        replicate r .dead) = (false, letter (!F.p100) true ::
          (replicate (if F.p201 then 0 else i) (.site false true) ++
            letter (y && !(F.p101 || F.p201 && decide (0 < r))) true :: replicate r .dead)) := by
      simp [upd, anyUsed_run, anyUsed_letter, anyUsed_deads, sweep_run, sweep_letter,
        sweep_deads, killAbove, h0, h1, h3, anyUsed, sweep]
    have e2 (k : ℕ) : upd F false ([letter z a₁] ++ replicate k (.site false a₂)) false a₂
        (replicate (i - 1 - k) (.site false a₂) ++ letter y a₃ :: replicate r .dead) =
        (false, letter (z && !(F.p210 || F.p010)) false ::
          (replicate (if F.p210 || F.p021 then 0 else k) (.site false false) ++
            letter (!(F.p011 || F.p100)) true :: replicate (r + 1) .dead)) := by
      simp [upd, anyUsed_run, anyUsed_run_nil, anyUsed_letter, sweep_run, sweep_run_nil,
        sweep_letter, sweep_deads, killAbove, killBelow, h2, replicate_succ]
      rfl
    have e3 : upd F false ([letter z a₁] ++ replicate i (.site false a₂)) true a₃
        (replicate r .dead) = (false, letter (z && !(F.p110 || F.p210 && decide (0 < r) || F.p010))
          false :: (replicate (if F.p110 || F.p210 && decide (0 < r) || F.p021 then 0 else i)
            (.site false false) ++ letter (!(F.p011 || F.p100 && decide (0 < r))) true ::
              replicate r .dead)) := by
      simp [upd, anyUsed_run_nil, anyUsed_letter, anyUsed_deads, sweep_run_nil,
        sweep_letter, sweep_deads, killBelow, h0]
    rw [paths_succ, sum_kids_letter, nil_append, sum_kids_run, sum_kids_letter, kids_deads,
      cnt012_succ, e1, e3, ih, ih]
    simp only [e2, ih, map_nil, sum_nil, Nat.add_zero, Nat.succ_pos, decide_true]

public theorem paths_start_012 {F : Flags} (h0 : F.p000 = false) (h1 : F.p001 = false)
    (h2 : F.p012 = true) (h3 : F.p102 = true) (h4 : F.p120 = true) (n : ℕ) :
    paths F n start = grow (rule012 F) none n 0 := by
  have key : ∀ n j : ℕ, paths F n (true, letter true true :: replicate (j + 1) (.site false true)) =
      grow (rule012 F) none n j := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih =>
      intro j
      have e1 : upd F true [] true true (replicate (j + 1) (.site false true)) =
          (true, letter true true :: replicate (j + 1 + 1) (.site false true)) := by
        simp [upd, anyUsed_run_nil, sweep_run_nil, killAbove, h0, h1, h3, anyUsed, sweep,
          replicate_succ' (n := j + 1)]
      have e2 (k : ℕ) : upd F true ([letter true true] ++ replicate k (.site false true)) false true
          (replicate (j + 1 - 1 - k) (.site false true) ++ []) =
          (false, letter (!F.p010) false :: (replicate (if F.p021 then 0 else k)
            (.site false false) ++ letter (!F.p011) true :: replicate 0 .dead)) := by
        simp [upd, anyUsed_run_nil, anyUsed_letter, sweep_run_nil, sweep_letter, killAbove,
          killBelow, h2]
      have h := sum_kids_run F true false true [] (paths F n) (j + 1) [letter true true]
      rw [append_nil] at h
      rw [paths_succ, sum_kids_letter, nil_append, h, grow, ← ih, cnt]
      simp only [e1, e2, paths012 h0 h1 h2 h3 h4, ite_true, kids_nil, map_nil, sum_nil,
        Nat.add_zero, lt_irrefl, decide_false, Finset.sum_range_succ, rule012]
      cases F.p021 <;> simp <;> omega
  exact key n 0

/-! ### The pattern `001` -/

@[expose] public section

-- The states of the sequences that avoid `001`. The first state has `i` usable letters below the
-- last one and one larger value. The state `some (y, b)` has `i` usable letters below a letter that
-- is usable if `y` holds; `b` says whether a larger letter occurs.
def rule001 (F : Flags) : Option (Bool × Bool) → Rule (Option (Bool × Bool))
  | none =>
    let t₁ := some (!F.p000, false)
    let t₂ := some (!(F.p000 || F.p100), true)
    ⟨1, if F.p110 then [] else [t₁], if F.p110 then [t₁] else [],
      if F.p110 || F.p210 then [] else [t₂], if F.p110 || F.p210 then [t₂] else [], []⟩
  | some (y, b) =>
    let t₁ := some (!(F.p000 || F.p100 && b), b)
    let t₂ := some (!(F.p000 || F.p100), true)
    ⟨1, if y && !(F.p110 || F.p210 && b) then [t₁] else [],
      if y && (F.p110 || F.p210 && b) then [t₁] else [],
      if F.p110 || F.p210 then [] else [t₂], if F.p110 || F.p210 then [t₂] else [], []⟩

end

-- The pattern `001` is forbidden, and `010`, `011`, `012`, `021` and `120` are not.
private def Rises (F : Flags) : Prop := F.p001 = true ∧ F.p010 = false ∧ F.p011 = false ∧
  F.p012 = false ∧ F.p021 = false ∧ F.p120 = false

private theorem paths001 {F : Flags} (hF : Rises F) : ∀ (n : ℕ) (y : Bool) (d i r : ℕ)
    (a₁ a₂ : Bool), paths F n (false, replicate d .dead ++ (replicate i (.site true a₁) ++
      letter y a₂ :: replicate r .dead)) = cnt (rule001 F) n (some (y, decide (0 < r))) i
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, y, d, i, r, a₁, a₂ => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF
    have ih := paths001 ⟨h1, h2, h3, h4, h5, h6⟩ n
    have hb (ab : Bool) (b c : Bool) : killBelow F true ab true b c = (F.p110 || F.p210 && ab) := by
      simp [killBelow, h2, h5, h6]
    have ha (bl : Bool) (b c : Bool) : killAbove F true bl true b c = true := by
      simp [killAbove, h1]
    have e1 (k : ℕ) : upd F false (replicate d .dead ++ replicate k (.site true a₁)) true a₁
        (replicate (i - 1 - k) (.site true a₁) ++ letter y a₂ :: replicate r .dead) =
        (false, replicate d .dead ++ (replicate k (letter (!(F.p110 || F.p210)) false) ++
          letter (!(F.p000 || F.p100)) true :: replicate (i - 1 - k + (r + 1)) .dead)) := by
      have h := sweep_uses (hb true) false a₁ [] k (decide (0 < d))
      simp only [append_nil, sweep, Bool.and_true] at h
      simp [upd, anyUsed_uses, anyUsed_letter, sweep_uses (ha _), sweep_deads_append, h,
        letter_false, sweep_letter, sweep_deads, ha, h1, h3, replicate_add, replicate_succ]
    have e2 : upd F false (replicate d .dead ++ replicate i (.site true a₁)) true a₂
        (replicate r .dead) = (false, replicate d .dead ++ (replicate i
          (letter (!(F.p110 || F.p210 && decide (0 < r))) false) ++
            letter (!(F.p000 || F.p100 && decide (0 < r))) true :: replicate r .dead)) := by
      have h := sweep_uses (hb (decide (0 < r))) false a₁ [] i (decide (0 < d))
      simp only [append_nil, sweep] at h
      simp [upd, anyUsed_deads, sweep_deads_append, h, sweep_deads, h3]
    have hrun (v : Bool) (k r' : ℕ) (y' : Bool) : paths F n (false, replicate d .dead ++
        (replicate k (letter (!v) false) ++ letter y' true :: replicate r' .dead)) =
          cnt (rule001 F) n (some (y', decide (0 < r'))) (if v then 0 else k) := by
      cases v
      · exact ih ..
      · have h := ih y' (d + k) 0 r' false true
        rw [replicate_add, append_assoc, replicate_zero, nil_append] at h
        exact h
    rw [paths_succ, kids_deads_append, nil_append, sum_kids_run, sum_kids_letter, kids_deads, e2,
      hrun]
    simp only [e1, hrun, map_nil, sum_nil, Nat.add_zero, cnt, rule001]
    cases y <;> cases F.p110 || F.p210 && decide (0 < r) <;> cases F.p110 || F.p210 <;>
      simp <;> omega

public theorem paths_start_001 {F : Flags} (h1 : F.p001 = true) (h2 : F.p010 = false)
    (h3 : F.p011 = false) (h4 : F.p012 = false) (h5 : F.p021 = false) (h6 : F.p120 = false)
    (n : ℕ) : paths F n start = grow (rule001 F) none n 0 := by
  have hF : Rises F := ⟨h1, h2, h3, h4, h5, h6⟩
  have key : ∀ n j : ℕ, paths F n (true, replicate j (.site true false) ++
      [.site true true, .site false true]) = grow (rule001 F) none n j := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih =>
      intro j
      have hb (xu ab : Bool) (b c : Bool) :
          killBelow F xu ab true b c = (F.p110 && xu || F.p210 && ab) := by
        simp [killBelow, h2, h5, h6]
      have ha (bl : Bool) (u b c : Bool) : killAbove F true bl u b c = true := by
        simp [killAbove, h1]
      have hs (xu ab : Bool) (k : ℕ) : sweep (killBelow F xu ab) false false
          (replicate k (.site true false)) =
            replicate k (letter (!(F.p110 && xu || F.p210 && ab)) false) := by
        simpa [sweep] using sweep_uses (hb xu ab) false false [] k false
      have hu (k : ℕ) (x : Sym) : anyUsed (replicate k (.site true false) ++ [x]) =
          (decide (0 < k) || anyUsed [x]) := anyUsed_uses false k [x]
      have e1 (k : ℕ) : upd F true ([] ++ replicate k (.site true false)) true false
          (replicate (j - 1 - k) (.site true false) ++ [.site true true, .site false true]) =
          (false, replicate k (letter (!(F.p110 || F.p210)) false) ++
            letter (!(F.p000 || F.p100)) true :: replicate (j - 1 - k + 1) .dead) := by
        simp [upd, anyUsed_uses, anyUsed, hs, sweep_uses (ha _ true), sweep, ha, h1, h3,
          letter_false, replicate_add]
      have e2 : upd F true (replicate j (.site true false)) true true [.site false true] =
          (false, replicate j (letter (!F.p110) false) ++ letter (!F.p000) true ::
            replicate 0 .dead) := by
        simp [upd, anyUsed, hs, sweep, ha, h1, h3]
      have e3 : upd F true (replicate j (.site true false) ++ [.site true true]) false true [] =
          (true, replicate (j + 1) (.site true false) ++ [.site true true, .site false true]) := by
        have h := sweep_uses (hb false false) false false [.site true true] j false
        simp only [Bool.and_false, Bool.or_false] at h
        simp [upd, anyUsed, h, sweep, hb, h3, h4, letter, replicate_succ']
      have hrun (v : Bool) (k r' : ℕ) (y' : Bool) : paths F n (false,
          replicate k (letter (!v) false) ++ letter y' true :: replicate r' .dead) =
            cnt (rule001 F) n (some (y', decide (0 < r'))) (if v then 0 else k) := by
        cases v
        · exact paths001 hF n y' 0 k r' false true
        · exact paths001 hF n y' k 0 r' false true
      rw [paths_succ, sum_kids_run, nil_append]
      simp only [kids_site, kids_nil, map_cons, map_nil, sum_cons, sum_nil, Nat.add_zero, e1, e2,
        e3, hrun, ih, grow, cnt, rule001]
      cases F.p110 <;> cases F.p210 <;> simp <;> omega
  exact key n 0

/-! ### The patterns `011` and `021` -/

@[expose] public section

-- The states of the sequences that avoid `011` and `021`. The first state has a letter `0` and
-- `i + 1` larger values. In the state `some (z, b)`, the letter `0` is usable if `z` holds, and
-- `i + 1` values larger than all letters are usable if `b` holds.
def rule021 (F : Flags) : Option (Bool × Bool) → Rule (Option (Bool × Bool))
  | none => ⟨1, [some (!F.p010, true)], [], [some (!F.p010, true)], [], []⟩
  | some (z, true) =>
    let t := some (z && !(F.p010 || F.p120), true)
    ⟨1, t :: if z && !F.p102 then [some (false, true)] else [],
      if z && F.p102 then [some (!F.p100, false)] else [], [t], [], []⟩
  | some (z, false) => ⟨1, if z then [some (!F.p100, false)] else [], [], [], [], []⟩

end

public theorem sum_range_flip (f : ℕ → ℕ) (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), f (i - k) = f i + ∑ k ∈ Finset.range i, f k := by
  rw [Finset.sum_flip, Finset.sum_range_succ, Nat.add_comm]

private theorem paths021 {F : Flags} (h0 : F.p000 = false) (h1 : F.p001 = false)
    (h2 : F.p011 = true) (h3 : F.p012 = false) (h4 : F.p021 = true) : ∀ (n : ℕ) (z a : Bool)
      (d i : ℕ), (z = true → a = false ∧ (F.p100 || F.p102) = true) →
        paths F n (true, letter z a :: (replicate (d + 1) .dead ++
          replicate (i + 1) (.site false true))) = cnt (rule021 F) n (some (z, true)) i ∧
        ∀ a', paths F n (false, letter z a' :: replicate (d + 1) .dead) =
          cnt (rule021 F) n (some (z, false)) i
  | 0, _, _, _, _, _ => ⟨rfl, fun _ => rfl⟩
  | n + 1, z, a, d, i, hz => by
    have ih := paths021 h0 h1 h2 h3 h4 n
    have e1 (hz : z = true) (h : F.p102 = true) : upd F true [] true a (replicate (d + 1) .dead ++
        replicate (i + 1) (.site false true)) =
        (false, letter (!F.p100) true :: replicate (d + 1) .dead) := by
      simp [upd, anyUsed_deads_append, sweep_deads_append, sweep_run_nil, killAbove, h0, h,
        anyUsed, sweep]
    have e2 (hz' : z = true) (h : F.p102 = false) (h' : F.p100 = true) :
        upd F true [] true a (replicate (d + 1) .dead ++ replicate (i + 1) (.site false true)) =
        (true, letter false false :: (replicate (d + 1) .dead ++
          replicate (i + 1) (.site false true))) := by
      simp [upd, anyUsed_deads_append, sweep_deads_append, sweep_run_nil, killAbove, h0, h1, h,
        h', anyUsed, sweep, letter, (hz hz').1, anyUsed_run_nil]
    have e3 (k : ℕ) (hk : k ∈ Finset.range (i + 1)) : upd F true ([letter z a] ++
        replicate (d + 1) .dead ++ replicate k (.site false true)) false true
          (replicate (i + 1 - 1 - k) (.site false true) ++ []) =
        (true, letter (z && !(F.p010 || F.p120)) false :: (replicate (d + 1 + 1) .dead ++
          replicate (i - k + 1) (.site false true))) := by
      have hk := Finset.mem_range.mp hk
      simp [upd, anyUsed_run_nil, anyUsed_letter, sweep_letter, anyUsed_deads_append,
        sweep_deads_append, sweep_run_nil, killAbove, killBelow, h2, h3, h4, letter_false,
        replicate_succ' (n := i - k), replicate_succ' (n := d + 1)]
    have e4 (a' : Bool) : upd F false [] true a' (replicate (d + 1) .dead) =
        (false, letter (!F.p100) true :: replicate (d + 1) .dead) := by
      simp [upd, anyUsed_deads, sweep_deads, h0, anyUsed, sweep]
    have ih3 (k : ℕ) := (ih (z && !(F.p010 || F.p120)) false (d + 1) k
      fun h => ⟨rfl, (hz (Bool.and_eq_true_iff.mp h).1).2⟩).1
    constructor
    · have h := sum_kids_run F true false true [] (paths F n) (i + 1)
        ([letter z a] ++ replicate (d + 1) .dead)
      rw [append_nil] at h
      rw [paths_succ, sum_kids_letter, nil_append, kids_deads_append, h,
        Finset.sum_congr rfl fun k hk => by rw [e3 k hk, ih3],
        sum_range_flip fun k => cnt (rule021 F) n _ k, cnt]
      cases z
      · simp [rule021]
      · obtain ⟨-, h5⟩ := hz rfl
        have h6 (z' : Bool) := (ih z' false d 0)
        cases h7 : F.p102
        · have h8 : F.p100 = true := by simpa [h7] using h5
          simp [rule021, e2 rfl h7 h8, h7, (ih false false d i (by simp)).1]
          omega
        · have h8 : cnt (rule021 F) n (some (!F.p100, false)) 0 =
              paths F n (false, letter (!F.p100) true :: replicate (d + 1) .dead) :=
            ((ih (!F.p100) false d 0 (by simp [h7])).2 true).symm
          simp [rule021, e1 rfl h7, h7, h8]
          omega
    · intro a'
      rw [paths_succ, sum_kids_letter, nil_append, kids_deads, e4, cnt]
      cases z
      · simp [rule021]
      · have h5 := (hz rfl).2
        have h8 := (ih (!F.p100) false d i (by simpa using fun h => by simpa [h] using h5)).2 true
        simp [rule021, h8]

public theorem paths_start_021 {F : Flags} (h0 : F.p000 = false) (h1 : F.p001 = false)
    (h2 : F.p011 = true) (h3 : F.p012 = false) (h4 : F.p021 = true)
    (h5 : (F.p010 || F.p100 || F.p102) = true) (n : ℕ) :
    paths F n start = grow (rule021 F) none n 0 := by
  have key : ∀ n j : ℕ, paths F n (true, letter true true :: replicate (j + 1) (.site false true)) =
      grow (rule021 F) none n j := by
    intro n
    induction n with
    | zero => intro j; rfl
    | succ n ih =>
      intro j
      have e1 : upd F true [] true true (replicate (j + 1) (.site false true)) =
          (true, letter true true :: replicate (j + 1 + 1) (.site false true)) := by
        simp [upd, anyUsed_run_nil, sweep_run_nil, killAbove, h0, h1, anyUsed, sweep,
          replicate_succ' (n := j + 1)]
      have e2 (k : ℕ) (hk : k ∈ Finset.range (j + 1)) : upd F true ([letter true true] ++
          replicate k (.site false true)) false true
            (replicate (j + 1 - 1 - k) (.site false true) ++ []) =
          (true, letter (!F.p010) false :: (replicate (0 + 1) .dead ++
            replicate (j - k + 1) (.site false true))) := by
        simp [upd, anyUsed_run_nil, anyUsed_letter, sweep_run_nil, sweep_letter, killAbove,
          killBelow, h2, h3, h4, letter_false, replicate_succ' (n := j - k)]
      have h6 (k : ℕ) := (paths021 h0 h1 h2 h3 h4 n (!F.p010) false 0 k
        fun h => ⟨rfl, by simp_all⟩).1
      have h := sum_kids_run F true false true [] (paths F n) (j + 1) [letter true true]
      rw [append_nil] at h
      rw [paths_succ, sum_kids_letter, nil_append, h, Finset.sum_congr rfl fun k hk => by
        rw [e2 k hk, h6], sum_range_flip fun k => cnt (rule021 F) n _ k, grow, ← ih, cnt]
      simp [e1, rule021]
  exact key n 0

/-! ### Recurrences -/

@[expose] public section

-- The coordinates that the given ones depend on, up to the given number of steps.
def Coord.reach [DecidableEq σ] (R : σ → Rule σ) : ℕ → List (Coord σ) → List (Coord σ)
  | 0, L => L
  | k + 1, L => reach R k (L ++ L.flatMap (row R)).dedup

-- Whether the numbers `grow R z n 0` have the values and the recurrence of an entry.
def checkGrow [DecidableEq σ] (R : σ → Rule σ) (z : σ) (e : Entry) : Bool :=
  let L := Coord.reach R 8 [Coord.diag z]
  L.elem (Coord.diag z) && L.all (fun x => (x.row R).all L.elem) &&
    (range 9).reverse.map (fun n => (Coord.diag z).val R n) == e.key && L.all fun x =>
      comb (e.p ++ [1]) (fun j => x.val R j) == comb e.q fun j => x.val R j

end

public theorem sat_of_checkGrow [DecidableEq σ] {R : σ → Rule σ} {z : σ} {e : Entry}
    (h : checkGrow R z e = true) : Sat e fun n => grow R z n 0 := by
  simp only [checkGrow, Bool.and_eq_true, all_eq_true, elem_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hz : (fun n => grow R z n 0) = fun n => (Coord.diag z).val R n := by
    funext n
    rw [grow_eq, ((val_eq R n).2 z).2.2.2.2.2]
    simp
  rw [hz]
  exact ⟨h3, fun n => comb_eq_of_system (f := Coord.val R) (row := Coord.row R) (fun _ _ => rfl)
    h2 h4 n _ h1⟩

end MetaMathlibExt.WeakAscentProfile
