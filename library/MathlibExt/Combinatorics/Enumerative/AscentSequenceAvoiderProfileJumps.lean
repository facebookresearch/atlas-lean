/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AscentSequenceAvoiderProfile
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Tactic.Ring

/-!
# Ascent sequences that avoid `120`, `201`, `210` and one more pattern

For the profile system of the ascent sequences that avoid `120`, `201`, `210` and one of the
patterns `021`, `100` and `110`, whose states have two counters, this module proves that the
numbers of paths for `100` and for `110` agree (`paths_jump_eq`), and that those for `021` satisfy
a linear recurrence of order two (`paths_jump_rec`).
-/

namespace MetaMathlibExt.AscentProfile

open List

/-! ### Runs of unused values -/

private theorem anyUsed_run (a : Bool) (k : ℕ) (R : List Sym) :
    anyUsed (replicate k (.site false a) ++ R) = anyUsed R := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [replicate_succ, anyUsed] using ih

private theorem anyUsed_run_nil (a : Bool) (k : ℕ) :
    anyUsed (replicate k (.site false a)) = false := by
  simpa [anyUsed] using anyUsed_run a k []

private theorem sweep_run {kill : Bool → Bool → Bool → Bool} {a a' b : Bool}
    (h : kill false b false = false) (k : ℕ) :
    sweep kill a b (replicate k (.site false a')) = replicate k (.site false a) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [replicate_succ, sweep, anyUsed_run_nil, h, ih]

private theorem sweep_run_append {kill : Bool → Bool → Bool → Bool} {a a' b : Bool} {R : List Sym}
    (h : kill false b (anyUsed R) = true) (k : ℕ) :
    sweep kill a b (replicate k (.site false a') ++ R) = sweep kill a b R := by
  induction k with
  | zero => rfl
  | succ k ih => simp [replicate_succ, sweep, anyUsed_run, h, ih]

private theorem sweep_run_nil {kill : Bool → Bool → Bool → Bool} {a a' b : Bool}
    (h : kill false b false = true) (k : ℕ) :
    sweep kill a b (replicate k (.site false a')) = [] := by
  simpa [sweep] using sweep_run_append (kill := kill) (a := a) (a' := a') (R := []) h k

-- The sum over the states reached from a run of equal symbols.
private theorem sum_kids_run (F : Flags) (op u a : Bool) (g : Bool × List Sym → ℕ) (R : List Sym) :
    ∀ (j : ℕ) (L : List Sym), ((kids F op L (replicate j (.site u a) ++ R)).map g).sum =
      (∑ i ∈ Finset.range j, g (upd F op (L ++ replicate i (.site u a)) u a
        (replicate (j - 1 - i) (.site u a) ++ R))) +
        ((kids F op (L ++ replicate j (.site u a)) R).map g).sum := by
  intro j
  induction j with
  | zero => intro L; simp
  | succ j ih =>
    intro L
    have hx (i : ℕ) : L ++ [.site u a] ++ replicate i (.site u a) =
        L ++ replicate (i + 1) (.site u a) := by rw [append_assoc]; rfl
    rw [replicate_succ, cons_append, kids, map_cons, sum_cons, ih, Finset.sum_range_succ',
      replicate_zero, append_nil, Nat.add_sub_cancel, Nat.sub_zero]
    simp only [hx, Nat.sub_sub, Nat.add_comm 1]
    rw [replicate_succ]
    omega

-- A dead symbol below all others matters only to the patterns `011`, `012` and `021`.
private theorem paths_dead_cons {F : Flags} (h1 : F.p011 = false) (h2 : F.p012 = false)
    (h3 : F.p021 = false) (n : ℕ) : ∀ (op : Bool) (l : List Sym),
      paths F n (op, .dead :: l) = paths F n (op, l) := by
  have hbelow (xu ab : Bool) : ∀ (l : List Sym) (b b' : Bool),
      sweep (killBelow F xu ab) false b l = sweep (killBelow F xu ab) false b' l := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons x l ih =>
      intro b b'
      cases x with
      | dead => rfl
      | site u a =>
        simp only [sweep, killBelow, h3, Bool.false_and, Bool.or_false]
        rw [ih b b', ih (b || u) (b' || u)]
  have hupd (op u a : Bool) (l r : List Sym) : upd F op (.dead :: l) u a r =
      ((upd F op l u a r).1, .dead :: (upd F op l u a r).2) := by
    have habove : killAbove F u (anyUsed (.dead :: l)) = killAbove F u (anyUsed l) := by
      funext; simp [killAbove, h2]
    unfold upd
    rw [habove]
    simp only [h1, h2, Bool.false_and, Bool.or_false, sweep, cons_append]
    rw [hbelow u (anyUsed r) l true false]
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    have hk (op : Bool) : ∀ r l : List Sym, ((kids F op (.dead :: l) r).map (paths F n)).sum =
        ((kids F op l r).map (paths F n)).sum := by
      intro r
      induction r with
      | nil => intros; rfl
      | cons x r ihr =>
        intro l
        cases x with
        | dead => simpa only [kids, cons_append] using ihr (l ++ [.dead])
        | site u a =>
          have h := ihr (l ++ [.site u a])
          simp only [kids, map_cons, sum_cons, cons_append] at h ⊢
          rw [h, hupd, ih]
    exact fun op l => hk op l []

/-! ### States with two counters -/

-- `120`, `201` and `210` are forbidden, and `021`, `100` and `110` may be.
private structure Jumps (F : Flags) : Prop where
  h000 : F.p000 = false
  h001 : F.p001 = false
  h010 : F.p010 = false
  h011 : F.p011 = false
  h012 : F.p012 = false
  h101 : F.p101 = false
  h102 : F.p102 = false
  h120 : F.p120 = true
  h201 : F.p201 = true
  h210 : F.p210 = true

-- The usable values below the largest letter: the previous largest letter and unused values.
private def under : ℕ → List Sym
  | 0 => [.dead]
  | p + 1 => .site true false :: replicate p (.site false false)

-- The number of paths if the last letter is the largest one, with `p` usable values below it and
-- `j` above it.
private def topPaths (F : Flags) (n p j : ℕ) : ℕ :=
  paths F n (true, under p ++ .site true false :: replicate j (.site false true))

-- The letter reached by a descent, which can be repeated unless `100` is forbidden.
private def base (F : Flags) : Sym := if F.p100 then .dead else .site true false

-- The number of paths after a descent from the largest letter, with `j` usable values above it.
private def dipPaths (F : Flags) (n j : ℕ) : ℕ :=
  paths F n (true, base F :: .site true true :: replicate j (.site false true))

-- The number of paths whose next letter is a new largest one.
private def newTopPaths (F : Flags) (n j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, topPaths F n (if F.p021 then 0 else i + 1) (j - i)

variable {F : Flags}

private theorem Jumps.above (hF : Jumps F) (xu bl : Bool) (b : Bool) (j : ℕ) :
    sweep (killAbove F xu bl) true b (replicate j (.site false true)) =
      replicate j (.site false true) :=
  sweep_run (by simp [killAbove, hF.h001, hF.h012, hF.h101, hF.h102]) j

-- The letter `site true a` with only unused values above it.
private theorem Jumps.upd_used (hF : Jumps F) (L : List Sym) (a : Bool) (j : ℕ) :
    upd F true L true a (replicate j (.site false true)) =
      (true, sweep (killBelow F true false) false false L ++
        .site true false :: replicate (j + a.toNat) (.site false true)) := by
  unfold upd
  rw [anyUsed_run_nil, hF.above]
  cases a <;> simp [hF.h000, hF.h001, hF.h011, hF.h012, hF.h102, replicate_succ']

private theorem paths_dead_dead (F : Flags) (n : ℕ) (op : Bool) (l : List Sym) :
    paths F n (op, .dead :: .dead :: l) = paths F n (op, .dead :: l) := by
  rw [← paths_squash F n op (.dead :: .dead :: l), ← paths_squash F n op (.dead :: l)]
  rfl

-- A dead symbol can be added below the usable values.
private theorem Jumps.paths_dead (hF : Jumps F) (n p j : ℕ) (hp : F.p021 = true → p = 0) :
    paths F n (true, .dead :: (under p ++ .site true false :: replicate j (.site false true))) =
      topPaths F n p j := by
  cases p with
  | zero => exact paths_dead_dead F n true _
  | succ p =>
    cases h : F.p021 with
    | false => exact paths_dead_cons hF.h011 hF.h012 h n true _
    | true => exact absurd (hp h) (by simp)

private theorem Jumps.sum_kids_top (hF : Jumps F) (n j : ℕ) (A : List Sym) (a : Bool)
    (hA : A = [.dead] ∨ ∃ q, A = .site true false :: replicate q (.site false false)) :
    ((kids F true (A ++ [.site true a]) (replicate j (.site false true))).map (paths F n)).sum =
      newTopPaths F n j := by
  have h := sum_kids_run F true false true (paths F n) [] j (A ++ [.site true a])
  simp only [append_nil, kids, map_nil, sum_nil, Nat.add_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : j - 1 - i + 1 = j - i := by have := Finset.mem_range.mp hi; omega
  -- the largest letter and the unused values above it
  have hR : sweep (killBelow F false false) false true
      (.site true a :: replicate i (.site false true)) = under (if F.p021 then 0 else i + 1) := by
    cases h : F.p021
    · rw [sweep, anyUsed_run_nil, Bool.true_or, sweep_run (by simp [killBelow, h])]
      simp [killBelow, h, hF.h010, under]
    · rw [sweep, anyUsed_run_nil, Bool.true_or, sweep_run_nil (by simp [killBelow, h])]
      simp [killBelow, h, under]
  have hA' : sweep (killBelow F false false) false false
      (A ++ [.site true a] ++ replicate i (.site false true)) =
        .dead :: under (if F.p021 then 0 else i + 1) := by
    rw [append_assoc, singleton_append, ← hR]
    rcases hA with rfl | ⟨q, rfl⟩
    · rfl
    · rw [cons_append, sweep, anyUsed_run,
        sweep_run_append (by simp [anyUsed, killBelow, hF.h120])]
      simp [anyUsed, killBelow, hF.h120]
  have hu : upd F true (A ++ [.site true a] ++ replicate i (.site false true)) false true
      (replicate (j - 1 - i) (.site false true)) = (true, .dead ::
        (under (if F.p021 then 0 else i + 1) ++
          .site true false :: replicate (j - i) (.site false true))) := by
    unfold upd
    rw [anyUsed_run_nil, hF.above, hA', ← hij]
    simp [hF.h000, hF.h001, hF.h011, hF.h012, hF.h102, replicate_succ']
  rw [hu, hF.paths_dead _ _ _ (by intro h; simp [h])]

-- The values above a letter that is used again below the largest one.
private theorem Jumps.above_under (hF : Jumps F) (xu bl : Bool) (q j : ℕ) :
    sweep (killAbove F xu bl) true false (replicate q (.site false false) ++
      .site true false :: replicate j (.site false true)) =
      .site true true :: replicate j (.site false true) := by
  rw [sweep_run_append (by simp [killAbove, hF.h201, anyUsed]), sweep, anyUsed_run_nil]
  simp only [Bool.or_true]
  rw [hF.above]
  simp [killAbove, hF.h001, hF.h012, hF.h101, hF.h102]

private theorem Jumps.topPaths_succ (hF : Jumps F) (n p j : ℕ) (hp : F.p021 = true → p ≤ 1) :
    topPaths F (n + 1) p j = p * dipPaths F n j +
      topPaths F n (if F.p110 then 0 else p) j + newTopPaths F n j := by
  -- the letters from the largest one on
  have hlast (A : List Sym) (hA : A = [.dead] ∨
      ∃ q, A = .site true false :: replicate q (.site false false)) :
      ((kids F true A (.site true false :: replicate j (.site false true))).map (paths F n)).sum =
        paths F n (true, sweep (killBelow F true false) false false A ++
          .site true false :: replicate j (.site false true)) + newTopPaths F n j := by
    rw [kids, map_cons, sum_cons, hF.upd_used, hF.sum_kids_top n j A false hA]
    rfl
  cases p with
  | zero =>
    have h : topPaths F (n + 1) 0 j = ((kids F true [.dead] (.site true false ::
        replicate j (.site false true))).map (paths F n)).sum := rfl
    rw [h, hlast _ (Or.inl rfl)]
    simp [sweep, topPaths, under]
  | succ q =>
    have hfirst : upd F true [] true false (replicate q (.site false false) ++
        .site true false :: replicate j (.site false true)) =
        (true, base F :: .site true true :: replicate j (.site false true)) := by
      unfold upd
      rw [hF.above_under, anyUsed_run]
      cases h : F.p100 <;>
        simp [base, h, hF.h000, hF.h001, hF.h011, hF.h012, hF.h102, sweep, anyUsed]
    have hrun (i k : ℕ) : upd F true ([.site true false] ++ replicate i (.site false false)) false
        false (replicate k (.site false false) ++
          .site true false :: replicate j (.site false true)) =
        (true, .dead :: base F :: .site true true :: replicate j (.site false true)) := by
      have hk (u b c : Bool) : killBelow F false true u b c = true := by
        simp [killBelow, hF.h210]
      have hl : sweep (killBelow F false true) false false ([.site true false] ++
          replicate i (.site false false)) = [.dead] := by
        simp [sweep, hk, sweep_run_nil (hk _ _ _)]
      unfold upd
      rw [hF.above_under, anyUsed_run, anyUsed, Bool.true_or, hl]
      cases h : F.p100 <;>
        simp [base, h, hF.h000, hF.h001, hF.h011, hF.h012, hF.h102]
    have hunfold : topPaths F (n + 1) (q + 1) j = ((kids F true [] (.site true false ::
        (replicate q (.site false false) ++ .site true false ::
          replicate j (.site false true)))).map (paths F n)).sum := rfl
    have hdead : q * paths F n (true, .dead :: base F :: .site true true ::
        replicate j (.site false true)) = q * dipPaths F n j := by
      cases h : F.p021
      · rw [paths_dead_cons hF.h011 hF.h012 h]; rfl
      · obtain rfl : q = 0 := by have := hp h; omega
        simp
    rw [hunfold, kids, map_cons, sum_cons, nil_append, hfirst, sum_kids_run]
    simp only [hrun, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hdead, hlast ([Sym.site true false] ++ replicate q (Sym.site false false))
      (Or.inr ⟨q, rfl⟩)]
    have hrest : paths F n (true, sweep (killBelow F true false) false false
        ([.site true false] ++ replicate q (.site false false)) ++
          .site true false :: replicate j (.site false true)) =
        topPaths F n (if F.p110 then 0 else q + 1) j := by
      cases h : F.p110
      · have h1 : F.p021 = true → q = 0 := fun h => by have := hp h; omega
        have h2 : sweep (killBelow F true false) false true (replicate q (.site false false)) =
            replicate q (.site false false) := by
          cases h3 : F.p021
          · exact sweep_run (by simp [killBelow, h, h3]) q
          · simp [h1 h3, sweep]
        rw [singleton_append, sweep, anyUsed_run_nil, Bool.or_true, h2]
        simp [killBelow, h, hF.h010, topPaths, under]
      · have hk (u b c : Bool) : killBelow F true false u b c = true := by simp [killBelow, h]
        simp [sweep, hk, sweep_run_nil (hk _ _ _), topPaths, under]
    rw [hrest, dipPaths]
    ring

private theorem Jumps.dipPaths_succ (hF : Jumps F) (n j : ℕ) :
    dipPaths F (n + 1) j = (if F.p100 then 0 else dipPaths F n j) +
      topPaths F n (if F.p100 || F.p110 then 0 else 1) (j + 1) + newTopPaths F n j := by
  have htop : ((kids F true ([base F] ++ [.site true true])
      (replicate j (.site false true))).map (paths F n)).sum = newTopPaths F n j :=
    hF.sum_kids_top n j [base F] true (by
      unfold base; split_ifs
      · exact Or.inl rfl
      · exact Or.inr ⟨0, rfl⟩)
  have hmax : upd F true [base F] true true (replicate j (.site false true)) =
      (true, under (if F.p100 || F.p110 then 0 else 1) ++
        .site true false :: replicate (j + 1) (.site false true)) := by
    rw [hF.upd_used]
    cases h1 : F.p100 <;> cases h2 : F.p110 <;>
      simp [base, h1, h2, sweep, killBelow, hF.h010, under, anyUsed]
  have hsplit : dipPaths F (n + 1) j = (if F.p100 then 0 else dipPaths F n j) +
      ((kids F true [base F] (.site true true :: replicate j (.site false true))).map
        (paths F n)).sum := by
    cases h1 : F.p100
    · have hlow : upd F true [] true false (.site true true :: replicate j (.site false true)) =
          (true, .site true false :: .site true true :: replicate j (.site false true)) := by
        unfold upd
        rw [sweep, sweep, anyUsed_run_nil, Bool.or_true, hF.above]
        simp [killAbove, hF.h000, hF.h001, hF.h011, hF.h012, hF.h101, hF.h102, h1, anyUsed]
      simp only [dipPaths, paths, base, h1, kids, map_cons, sum_cons, hlow, Bool.false_eq_true,
        ite_false, nil_append]
    · simp [dipPaths, paths, base, h1, kids]
  rw [hsplit, kids, map_cons, sum_cons, hmax, htop, Nat.add_assoc]
  rfl

-- The flags of the quadruples `021, 120, 201, 210`; `100, 120, 201, 210`; `110, 120, 201, 210`.
@[expose] public def jump (p021 p100 p110 : Bool) : Flags :=
  ⟨false, false, false, false, false, p021, p100, false, false, p110, true, true, true⟩

private theorem jumps (p021 p100 p110 : Bool) : Jumps (jump p021 p100 p110) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Equally many ascent sequences avoid `100, 120, 201, 210` and `110, 120, 201, 210`.
public theorem paths_jump_eq (n : ℕ) :
    paths (jump false true false) n start = paths (jump false false true) n start := by
  set B := jump false true false
  set C := jump false false true
  have hB (n p j : ℕ) : topPaths B (n + 1) p j =
      p * dipPaths B n j + topPaths B n p j + newTopPaths B n j :=
    (jumps _ _ _).topPaths_succ n p j (by simp [jump])
  have hC (n p j : ℕ) : topPaths C (n + 1) p j =
      p * dipPaths C n j + topPaths C n 0 j + newTopPaths C n j :=
    (jumps _ _ _).topPaths_succ n p j (by simp [jump])
  have hB' (n j : ℕ) : dipPaths B (n + 1) j = topPaths B n 0 (j + 1) + newTopPaths B n j := by
    simpa [B, jump] using (jumps false true false).dipPaths_succ n j
  have hC' (n j : ℕ) : dipPaths C (n + 1) j =
      dipPaths C n j + topPaths C n 0 (j + 1) + newTopPaths C n j :=
    (jumps _ _ _).dipPaths_succ n j
  have key (n : ℕ) : (∀ p j, topPaths B n p j = topPaths C n p j) ∧
      ∀ p j, topPaths B (n + 1) p j = topPaths B (n + 1) 0 j + p * dipPaths C n j := by
    induction n with
    | zero =>
      refine ⟨fun _ _ => rfl, fun p j => ?_⟩
      have h1 : dipPaths B 0 j = dipPaths C 0 j := rfl
      have h2 : topPaths B 0 p j = topPaths B 0 0 j := rfl
      rw [hB, hB 0 0, h1, h2]; ring
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have htop (j : ℕ) : newTopPaths B n j = newTopPaths C n j :=
        Finset.sum_congr rfl fun i _ => h1 _ _
      refine ⟨fun p j => by rw [h2, hB, hC, h1 0 j, htop]; ring, fun p j => ?_⟩
      rw [hB (n + 1), hB (n + 1) 0, h2 p, hB', hC', h1, htop]
      ring
  have hstart {F : Flags} (hF : Jumps F) (h : F.p021 = false) (n : ℕ) :
      paths F n start = topPaths F n 0 1 := (paths_dead_cons hF.h011 hF.h012 h n true _).symm
  rw [hstart (jumps _ _ _) rfl, hstart (jumps _ _ _) rfl, (key n).1]

-- The recurrence for the quadruple `021, 120, 201, 210`.
public theorem paths_jump_rec (n : ℕ) : paths (jump true false false) (n + 2) start +
    paths (jump true false false) n start = 3 * paths (jump true false false) (n + 1) start := by
  set A := jump true false false
  have hA : Jumps A := jumps _ _ _
  let e (n j : ℕ) := topPaths A n 0 j
  let z (n j : ℕ) := topPaths A n 1 j
  let y (n j : ℕ) := dipPaths A n j
  have he0 : ∀ j, e 0 j = 1 := fun _ => rfl
  have hy0 : ∀ j, y 0 j = 1 := fun _ => rfl
  have hz0 : ∀ j, z 0 j = 1 := fun _ => rfl
  have hesum (n j : ℕ) : e (n + 1) j = e n j + ∑ i ∈ Finset.range j, e n (j - i) := by
    have h : e (n + 1) j = 0 * y n j + e n j + ∑ i ∈ Finset.range j, e n (j - i) :=
      hA.topPaths_succ n 0 j (by simp)
    rw [h]; omega
  have hys (n j : ℕ) : y (n + 1) j + e n j = y n j + z n (j + 1) + e (n + 1) j := by
    have h : y (n + 1) j = y n j + z n (j + 1) + ∑ i ∈ Finset.range j, e n (j - i) :=
      hA.dipPaths_succ n j
    rw [h, hesum]; omega
  have hzs (n j : ℕ) : z (n + 1) j + e n j = y n j + z n j + e (n + 1) j := by
    have h : z (n + 1) j = 1 * y n j + z n j + ∑ i ∈ Finset.range j, e n (j - i) :=
      hA.topPaths_succ n 1 j (by simp)
    rw [h, hesum]; omega
  have her (n j : ℕ) : e (n + 1) (j + 1) + e n j = 2 * e n (j + 1) + e (n + 1) j := by
    rw [hesum, Finset.sum_range_succ', hesum n j]
    simp only [Nat.add_sub_add_right, Nat.sub_zero]
    omega
  have hr (n : ℕ) : ∀ j, z (n + 1) (j + 1) + z n j = 2 * z n (j + 1) + z (n + 1) j ∧
      y (n + 1) (j + 1) + y n j = 2 * y n (j + 1) + y (n + 1) j := by
    induction n with
    | zero =>
      intro j
      have h1 := hzs 0 j; have h2 := hzs 0 (j + 1); have h3 := hys 0 j
      have h4 := hys 0 (j + 1); have h5 := her 0 j
      simp only [he0, hy0, hz0] at *
      omega
    | succ n ih =>
      intro j
      have h1 := hzs n j; have h2 := hzs n (j + 1); have h3 := hys n j
      have h4 := hys n (j + 1); have h5 := her n j; have h6 := her (n + 1) j
      have h1' := hzs (n + 1) j; have h2' := hzs (n + 1) (j + 1); have h3' := hys (n + 1) j
      have h4' := hys (n + 1) (j + 1); have h7 := ih j; have h8 := ih (j + 1)
      omega
  have hE (n : ℕ) : e (n + 1) 1 = 2 * e n 1 := by rw [hesum]; simp; omega
  have hD (n : ℕ) : y n 1 + z n 1 = z n (1 + 1) + e n 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 := hzs n 1; have h2 := hys n 1; have h3 := (hr n 1).1; have h4 := hE n
      omega
  have hstep (n : ℕ) : paths A (n + 1) start = paths A n start + z n 1 := by
    simp only [start, paths, kids, nil_append, map_cons, sum_cons, map_nil, sum_nil]
    rfl
  have hP (n : ℕ) : paths A n start + z n 1 = y n 1 + e n 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h1 := hzs n 1; have h2 := hys n 1; have h3 := hE n; have h4 := hD n
      have h5 := hstep n
      omega
  have h1 := hstep (n + 1); have h2 := hstep n
  have h3 := hzs n 1; have h4 := hP n; have h5 := hE n
  change paths A (n + 1 + 1) start + _ = _
  omega

end MetaMathlibExt.AscentProfile
