/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderProfile
import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderRun

/-!
# Weak ascent sequences that avoid `000`, `010`, `120` and one of `101` and `110`

* `paths_000_101_eq_110`: there are as many such sequences of every length for `101` as for `110`.
-/

namespace MetaMathlibExt.WeakAscentProfile

open List
open AscentProfile (Flags Sym anyUsed killAbove killBelow sweep)

local notation "F₁" => forbid [0, 10, 101, 120]
local notation "F₂" => forbid [0, 10, 110, 120]

-- The value that becomes usable after a letter that is at least the last one.
private def top (a : Bool) : List Sym := if a then [.site false true] else []

-- The state after a letter if `000`, `010`, `110` and `120` are forbidden.
private theorem upd_110 (l r : List Sym) (u a : Bool) :
    upd F₂ true l u a r = (true, sweep (killBelow F₂ u false) false false l ++
      letter (!u) true :: (r.map (mark true) ++ top a)) := by
  have h : killBelow F₂ u (anyUsed r) =
      killBelow F₂ u false := by funext u b c; simp [killBelow]
  rw [upd, topUsable_eq, h, sweep_mark (kill := killAbove _ u (anyUsed l)) (by simp [killAbove])]
  simp [top]

private theorem sweep_110 (xu a : Bool) (A : List Sym) (u : Bool) (B : List Sym) :
    sweep (killBelow F₂ xu false) false false (A ++ letter u a :: B) =
      replicate (uses A) .dead ++ .dead ::
        sweep (killBelow F₂ xu false) false true B := by
  rw [← wipe_true false, sweep_wipe (v := true) false _ A false fun _ _ _ _ _ hc => by
    simp [killBelow, hc (anyUsed_letter u a B)], sweep_letter]
  simp [killBelow, letter_false]

private theorem splits_deads (d : ℕ) : splits (replicate d .dead) = [] := by
  induction d <;> simp_all [replicate_succ, splits]

private theorem paths_110 (n : ℕ) (A B : List Sym) (v : Bool) (hB : B.map (mark true) = B) :
    paths F₂ (n + 1) (true, A ++ letter v true :: B) =
      ((splits A).map fun s => paths F₂ n
        (true, (sweep (killBelow F₂ s.2.1.1 false) false false s.1 ++
          letter (!s.2.1.1) true :: s.2.2.map (mark true)) ++
            letter v true :: (B ++ top s.2.1.2))).sum +
      (if v then paths F₂ n
        (true, replicate (uses A) .dead ++ .dead :: (B ++ [.site false true])) else 0) +
      ((splits B).map fun s => paths F₂ n
        (true, (replicate (uses A) .dead ++ .dead ::
          sweep (killBelow F₂ s.2.1.1 false) false true s.1) ++
            letter (!s.2.1.1) true :: (s.2.2.map (mark true) ++ top s.2.1.2))).sum := by
  have hv : mark true (letter v true) = letter v true := by cases v <;> rfl
  have hA : sweep (killBelow F₂ true false) false false A =
      replicate (uses A) .dead := by
    have h := sweep_wipe (kill := killBelow F₂ true false) (v := true) false
      [] A false fun _ _ _ _ _ _ => by simp [killBelow]
    rwa [append_nil, sweep, append_nil, wipe_true] at h
  rw [paths_succ, sum_kids_append, sum_kids_letter, sum_kids_splits]
  simp only [nil_append, upd_110, append_assoc, sweep_110, hA, map_append,
    map_cons, hB, hv, cons_append, Bool.not_true, letter_false, top, ite_true, Nat.add_assoc]

-- A usable letter above the last letter, compared with one that cannot be used again.
private theorem paths_usable : ∀ (n : ℕ) (A B : List Sym), B.map (mark true) = B →
    paths F₂ (n + 1) (true, A ++ letter true true :: B) =
      paths F₂ (n + 1) (true, A ++ letter false true :: B) +
        paths F₂ n (true, A ++ letter false true :: (B ++ top true))
  | 0, A, B, hB => by
    rw [paths_110 0 A B true hB, paths_110 0 A B false hB]
    simp [paths_zero]
    omega
  | n + 1, A, B, hB => by
    have hT (a : Bool) : (top a).map (mark true) = top a := by cases a <;> rfl
    have hB' (a : Bool) : (B ++ top a).map (mark true) = B ++ top a := by rw [map_append, hB, hT]
    have hc (a : Bool) : B ++ top a ++ top true = B ++ top true ++ top a := by
      cases a <;> simp [top]
    rw [paths_110 (n + 1) A B true hB, paths_110 (n + 1) A B false hB,
      paths_110 n A _ false (hB' true)]
    have h := paths_110 n (replicate (uses A) .dead) _ false (hB' true)
    rw [splits_deads, uses_deads] at h
    simp only [paths_usable n _ _ (hB' _), hc, List.sum_map_add]
    simp only [letter_false, top, ite_true] at h ⊢
    simp [h]
    omega

private theorem killBelow_101 (xu ab : Bool) : killBelow F₁ xu ab =
    killBelow F₂ false false := by
  funext u b c; simp [killBelow]

private theorem tidy_sweep : ∀ (l : List Sym) (b : Bool), Tidy F₂
    (sweep (killBelow F₂ false false) false b l) ∧
      anyUsed (sweep (killBelow F₂ false false) false b l) = anyUsed l
  | [], _ => ⟨trivial, rfl⟩
  | .dead :: l, _ => ⟨(tidy_sweep l true).1, rfl⟩
  | .site u a :: l, b => by
    have h1 := tidy_sweep l true
    have h2 := tidy_sweep l b
    cases u <;> cases h : anyUsed l <;> simp_all [sweep, killBelow, Tidy, anyUsed]

private theorem sweep_tidy : ∀ {l : List Sym} (b : Bool), Tidy F₂ l →
    sweep (killBelow F₂ false false) false b l = l
  | [], _, _ => rfl
  | .dead :: l, _, h => congrArg _ (sweep_tidy (l := l) true h)
  | .site u a :: l, b, ⟨h1, h2, h3, h4⟩ => by
    obtain rfl := h2 (by simp)
    simp [sweep, killBelow, h1, h3, sweep_tidy b h4]

private theorem Unused.map {l : List Sym} (h : Unused true l) : l.map (mark true) = l := by
  refine (map_congr_left fun x hx => ?_).trans l.map_id
  rcases x with _ | ⟨u, a⟩
  · rfl
  · rw [(h u a hx).2]; rfl

private theorem sweep_101 (xu bl : Bool) : ∀ (l : List Sym) (b : Bool) (R : List Sym),
    (∀ a, .site true a ∉ l) → sweep (killAbove F₁ xu bl) true b (l ++ R) =
      l.map (mark true) ++ sweep (killAbove F₁ xu bl) true
        (b || anyUsed l) R
  | [], _, _, _ => by simp [anyUsed]
  | .dead :: l, b, R, h => by
    have ih := sweep_101 xu bl l true R fun a hu => h a (by simp [hu])
    simp [sweep, ih, mark, anyUsed]
  | .site u a :: l, b, R, h => by
    have ih := sweep_101 xu bl l b R fun a hu => h a (by simp [hu])
    cases u
    · simp [sweep, killAbove, ih, mark, anyUsed]
    · exact absurd (by simp) (h a)

private theorem Unused.not_mem {l : List Sym} (h : Unused true l) (a : Bool) : .site true a ∉ l :=
  fun hu => by simpa using (h true a hu).1

private theorem unused_top (a : Bool) : Unused true (top a) := by
  cases a <;> simp [top, Unused]

private theorem unused_mark {l : List Sym} (h : ∀ a, .site true a ∉ l) :
    Unused true (l.map (mark true)) := by
  intro u a hu
  obtain ⟨x, hx, hm⟩ := mem_map.mp hu
  rcases x with _ | ⟨w, b⟩ <;> simp only [mark, Sym.site.injEq, reduceCtorEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  cases w
  · exact ⟨rfl, rfl⟩
  · exact absurd hx (h b)

-- The same numbers for the patterns `101` and `110`.
private theorem paths_101 : ∀ (n : ℕ) (A B : List Sym) (v : Bool),
    Tidy F₂ A → Unused true B →
      paths F₁ n (true, A ++ letter v true :: B) =
        paths F₂ n (true, A ++ letter v true :: B)
  | 0, _, _, _, _, _ => rfl
  | n + 1, A, B, v, hA, hB => by
    have ih := paths_101 n
    have e1 : ∀ s ∈ splits A, s.2.1 = (false, false) ∧ paths F₁ n
        (upd F₁ true ([] ++ s.1) s.2.1.1 s.2.1.2
          (s.2.2 ++ letter v true :: B)) = paths F₂ n (true, (s.1 ++
            letter true true :: s.2.2.map (mark true)) ++ letter false true :: B) := by
      rintro ⟨l, ⟨u, a⟩, r⟩ hs
      have hs := eq_of_mem_splits hs
      subst hs
      obtain ⟨h1, -, rfl, h2, h3⟩ := hA.split
      obtain rfl := h2 (by simp)
      have h4 (a : Bool) : .site true a ∉ r := fun h => by
        obtain ⟨l₁, l₂, rfl⟩ := append_of_mem h
        simp [anyUsed_append, anyUsed] at h3
      have h5 := ih l (r.map (mark true) ++ letter false true :: B) true h1
        ((unused_mark h4).append fun u a h => hB u a (by simpa [letter] using h))
      refine ⟨rfl, .trans (congrArg _ ?_) (h5.trans (by simp))⟩
      rw [upd, topUsable_eq, killBelow_101, nil_append, sweep_tidy _ h1, sweep_101 _ _ _ _ _ h4,
        sweep_letter, ← append_nil B, sweep_101 _ _ B _ _ hB.not_mem, hB.map]
      simp [killAbove, sweep]
    have e2 : paths F₁ n (upd F₁ true A true true B) =
        paths F₂ n (true, A ++ letter false true :: (B ++ top true)) := by
      rw [← ih A _ false hA (hB.append (unused_top true)), upd, topUsable_eq, killBelow_101,
        sweep_tidy _ hA, ← append_nil B, sweep_101 _ _ B _ _ hB.not_mem, hB.map]
      simp [sweep, top]
    have e3 : ∀ s ∈ splits B, paths F₁ n
        (upd F₁ true (A ++ [letter v true] ++ s.1) s.2.1.1 s.2.1.2 s.2.2) =
        paths F₂ n (true, (replicate (uses A) .dead ++ .dead ::
          sweep (killBelow F₂ s.2.1.1 false) false true s.1) ++
            letter (!s.2.1.1) true :: (s.2.2.map (mark true) ++ top s.2.1.2)) := by
      rintro ⟨l, ⟨u, a⟩, r⟩ hs
      have hs := eq_of_mem_splits hs
      subst hs
      obtain ⟨rfl, rfl⟩ := hB u a (by simp)
      have hr : Unused true r := fun u a h => hB u a (by simp [h])
      have h1 := (tidy_sweep (A ++ letter v true :: l) false).1
      rw [sweep_110] at h1
      dsimp only
      rw [Bool.not_false, hr.map, ← ih _ _ true h1 (hr.append (unused_top true)), upd, topUsable_eq,
        killBelow_101, append_assoc A, singleton_append, sweep_110, ← append_nil r,
        sweep_101 _ _ r _ _ hr.not_mem, hr.map]
      simp [sweep, top]
    have hS (m : ℕ) (w : Bool) (C : List Sym) :
        ((splits A).map fun s => paths F₂ m
          (true, (sweep (killBelow F₂ s.2.1.1 false) false false s.1 ++
            letter (!s.2.1.1) true :: s.2.2.map (mark true)) ++
              letter w true :: (C ++ top s.2.1.2))).sum =
        ((splits A).map fun s => paths F₂ m (true, (s.1 ++
          letter true true :: s.2.2.map (mark true)) ++ letter w true :: C)).sum := by
      refine congrArg sum (map_congr_left fun s hs => ?_)
      have h := eq_of_mem_splits hs
      rw [h] at hA
      rw [(e1 s hs).1, sweep_tidy _ hA.split.1]
      simp [top]
    rw [paths_succ, sum_kids_append, sum_kids_letter, sum_kids_splits, nil_append, e2,
      paths_110 n A B v hB.map, map_congr_left fun s hs => (e1 s hs).2, map_congr_left e3, hS,
      ← Nat.add_assoc]
    congr 1
    cases v
    · rfl
    · simp only [ite_true]
      cases n with
      | zero => simp [paths_zero]
      | succ m =>
        have hB' := hB.append (unused_top true)
        have h1 := paths_110 m A _ false hB'.map
        have h2 := paths_110 m (replicate (uses A) .dead) _ false hB'.map
        rw [hS] at h1
        rw [splits_deads, uses_deads] at h2
        simp only [paths_usable m _ B hB.map, List.sum_map_add]
        rw [h1, show replicate (uses A) Sym.dead ++ Sym.dead :: (B ++ [Sym.site false true]) =
          replicate (uses A) .dead ++ letter false true :: (B ++ top true) from rfl, h2]
        simp
        omega

public theorem paths_000_101_eq_110 (n : ℕ) : paths (forbid [0, 10, 101, 120]) n start =
    paths (forbid [0, 10, 110, 120]) n start :=
  paths_101 n [] [.site false true] true trivial (by simp [Unused])

end MetaMathlibExt.WeakAscentProfile
