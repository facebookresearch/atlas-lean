/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RightSpecialFactors
public import MathlibExt.Combinatorics.InfiniteWord.IrvineConjecture
import Mathlib.Data.List.Infix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Right-special factors of Kimberling's word

The change in the right-special count comes from the two-sided extension contexts of a word.
Desubstitution preserves those contexts (complementing both letters), except at short words.
The two exceptional families descend from `11` and `111`.
-/

namespace MetaMathlibExt

private abbrev W := List Bool
private abbrev K := kimberlingBlock
private abbrev H := morphExtend kimberlingMorphism
private abbrev pair : W := [true, true]
private def liftWord (u : W) : W := H u ++ pair
private def occurs (w : W) : Prop := ∃ m, w <:+: K m

private theorem hin (x : Bool) (w : W) : H (x :: w) = kimberlingMorphism x ++ H w := rfl

private theorem h_append (u v : W) : H (u ++ v) = H u ++ H v :=
  morphExtend_append _ _ _

private theorem in_context {w : W} (p s : W) (hw : occurs (p ++ w ++ s)) : occurs w := by
  obtain ⟨m, l, r, e⟩ := hw
  exact ⟨m, l ++ p, s ++ r, by simpa only [List.append_assoc] using e⟩

private theorem factor_block (m i n : ℕ) (h : i + n ≤ (K m).length) :
    InfiniteWord.factorList kimberlingWord n i = ((K m).drop i).take n := by
  apply List.ext_getElem
  · simp; omega
  · intro j h₁ h₂
    simp only [InfiniteWord.factorList, List.getElem_ofFn, InfiniteWord.factor_apply,
      List.getElem_take, List.getElem_drop]
    have hj : j < n := by simpa using h₁
    have hidx : i + j < (K m).length := by omega
    rw [kimberlingWord_eq_getD hidx]
    simp [List.getD_eq_getElem?_getD, hidx]

private theorem occurs_iff (w : W) : occurs w ↔ InfiniteWord.IsFactor w kimberlingWord := by
  constructor
  · rintro ⟨m, l, r, e⟩
    refine ⟨l.length, ?_⟩
    rw [factor_block m l.length w.length (by rw [← e]; simp), ← e]
    simp [List.append_assoc]
  · rintro ⟨i, hi⟩
    let m := i + w.length
    have h : i + w.length ≤ (K m).length :=
      (show m < 2 ^ m from Nat.lt_pow_self (by decide : 1 < 2)).le.trans
        (two_pow_le_length_kimberlingBlock m)
    rw [factor_block m i w.length h] at hi
    refine ⟨m, (K m).take i, ((K m).drop i).drop w.length, ?_⟩
    conv_lhs => arg 1; arg 2; rw [← hi]
    simp [List.append_assoc]

-- Recurrence puts another copy of the entire block strictly inside a larger block.
private theorem padded {w : W} (hw : occurs w) :
    ∃ m l a b r, K m = l ++ a :: (w ++ b :: r) := by
  obtain ⟨n, p, s, e⟩ := hw
  have hpos : 0 < (K n).length := lt_of_lt_of_le (Nat.two_pow_pos n)
    (two_pow_le_length_kimberlingBlock n)
  have h₁ : K (n + 1) ≠ [] := by
    intro he
    have hh : 0 < (K (n + 1)).length :=
      (Nat.two_pow_pos _).trans_le (two_pow_le_length_kimberlingBlock _)
    simp [he] at hh
  have h₂ : K n ≠ [] := fun he => by simp [he] at hpos
  let l := K (n + 1) ++ K (n + 1) ++ p
  let r := s ++ K n
  have hl : l.reverse ≠ [] := by simp [l, h₁]
  have hr : r ≠ [] := by simp [r, h₂]
  cases el : l.reverse with
  | nil => contradiction
  | cons a q =>
    have eql : l = q.reverse ++ [a] := by simpa using congrArg List.reverse el
    cases er : r with
    | nil => contradiction
    | cons b t =>
      refine ⟨n + 2, q.reverse, a, b, t, ?_⟩
      have ee : K (n + 2) = l ++ w ++ r := by
        have block : K (n + 2) = K (n + 1) ++ K (n + 1) ++ K n ++ K n :=
          kimberlingBlock_eq_append (by omega)
        calc
          _ = _ := block
          _ = l ++ w ++ r := by
            conv_lhs => arg 1; arg 2; rw [← e]
            simp only [l, r, List.append_assoc]
      simpa [eql, er, List.append_assoc] using ee

private theorem image_witness {w : W} (hw : occurs w) : ∃ z l r, occurs z ∧ H z = l ++ w ++ r := by
  obtain ⟨m, hm⟩ := hw
  obtain ⟨s, hs⟩ := kimberlingBlock_prefix_succ m
  change K m ++ s = K (m + 1) at hs
  obtain ⟨l, r, e⟩ := hm
  exact ⟨K m, l, r ++ s, ⟨m, [], [], by simp⟩, by
    change K (m + 1) = _
    rw [← hs, ← e]; simp only [List.append_assoc]⟩

-- Every zero is the last letter of exactly one image of `true`.
private theorem split_zero (z p s : W) (e : H z = p ++ false :: s) :
    ∃ l r, z = l ++ true :: r ∧ p = H l ++ pair ∧ s = H r := by
  induction z generalizing p with
  | nil => simp [morphExtend] at e
  | cons b z ih =>
    have extend (q : W) (hp : p = kimberlingMorphism b ++ q) (hq : H z = q ++ false :: s) :
        ∃ l r, b :: z = l ++ true :: r ∧ p = H l ++ pair ∧ s = H r := by
      obtain ⟨l, r, hz, hq', hs⟩ := ih q hq
      exact ⟨b :: l, r, by rw [hz]; rfl, by simp [hin, hp, hq', List.append_assoc], hs⟩
    cases b <;> rw [hin] at e
    · cases p with
      | nil => simp [kimberlingMorphism] at e
      | cons a p => cases p with
        | nil => simp [kimberlingMorphism] at e
        | cons c p =>
          simp only [kimberlingMorphism, List.cons_append, List.nil_append,
            List.cons.injEq] at e
          obtain ⟨rfl, rfl, he⟩ := e
          exact extend p rfl he
    · cases p with
      | nil => simp [kimberlingMorphism] at e
      | cons a p => cases p with
        | nil => simp [kimberlingMorphism] at e
        | cons c p => cases p with
          | nil =>
            simp only [kimberlingMorphism, List.cons_append, List.nil_append,
            List.cons.injEq] at e
            obtain ⟨rfl, rfl, he⟩ := e
            exact ⟨[], z, rfl, rfl, he.2.symm⟩
          | cons d p =>
            simp only [kimberlingMorphism, List.cons_append, List.nil_append,
            List.cons.injEq] at e
            obtain ⟨rfl, rfl, rfl, he⟩ := e
            exact extend p rfl he

-- Moving the common `11` prefix to the far side makes a prefix code.
private def code (b : Bool) : W := if b then [false, true, true] else [true, true]
private theorem conjugate (u : W) : H u ++ pair = pair ++ u.flatMap code := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    rw [hin, List.append_assoc, ih]
    cases b <;> rfl

private theorem read_prefix (u y : W) (b : Bool) (s : W)
    (e : y.flatMap code = u.flatMap code ++ b :: s) : ∃ r, y = u ++ (!b) :: r := by
  induction u generalizing y with
  | nil =>
    cases y with
    | nil => simp at e
    | cons c y => cases c <;> cases b <;> simp_all [code]
  | cons c u ih =>
    cases y with
    | nil => cases c <;> simp [code] at e
    | cons d y =>
      cases c <;> cases d
      · obtain ⟨r, hr⟩ := ih y (by simpa [code] using e)
        exact ⟨r, by simp [hr]⟩
      · simp [code] at e
      · simp [code] at e
      · obtain ⟨r, hr⟩ := ih y (by simpa [code] using e)
        exact ⟨r, by simp [hr]⟩

private theorem read_image (u y : W) (b : Bool) (s : W)
    (e : H y = H u ++ pair ++ b :: s) : ∃ r, y = u ++ (!b) :: r := by
  apply read_prefix u y b (s ++ pair)
  have ee := congrArg (· ++ pair) e
  rw [conjugate y, conjugate u] at ee
  simpa [List.append_assoc] using ee

private theorem read_last (l p : W) (a : Bool) (e : H l = p ++ [a]) :
    ∃ q, l = q ++ [!a] := by
  cases er : l.reverse with
  | nil => have hl : l = [] := by simpa using congrArg List.reverse er
           simp [hl, morphExtend] at e
  | cons c q =>
    have hl : l = q.reverse ++ [c] := by simpa using congrArg List.reverse er
    rw [hl, h_append] at e
    have he : H [c] = kimberlingMorphism c := morphExtend_singleton _ _
    rw [he] at e
    have hv := congrArg List.reverse e
    have hc : c = !a := by
      cases c <;> cases a <;> try rfl
      all_goals simp only [kimberlingMorphism, List.reverse_append, List.reverse_cons,
        List.reverse_nil, List.nil_append, List.cons_append, List.cons.injEq,
        Bool.false_eq_true, Bool.true_eq_false, false_and] at hv
    exact ⟨_, hc ▸ hl⟩

private def ctx (w : W) (a b : Bool) := occurs (a :: (w ++ [b]))

-- In a context `a T(u) b`, the initial `110` fixes the start of the image of `u`.
-- At the left boundary `a` is the last letter of the preceding tile; at the right
-- boundary the prefix code identifies the following tile from `b`.
private theorem ctx_lift (v : W) (a b : Bool) :
    ctx (liftWord (true :: v)) a b ↔ ctx (true :: v) (!a) (!b) := by
  constructor
  · intro hw
    obtain ⟨z, p, s, hz, he⟩ := image_witness hw
    have e : H z = (p ++ [a]) ++ pair ++ false :: (H v ++ pair ++ b :: s) := by
      simpa [liftWord, hin, kimberlingMorphism, List.append_assoc] using he
    obtain ⟨l, r, ez, ep, es⟩ := split_zero z _ _ e
    have el : H l = p ++ [a] := (List.append_cancel_right ep).symm
    obtain ⟨q, eq⟩ := read_last l p a el
    obtain ⟨t, et⟩ := read_image v r b s es.symm
    apply in_context q t
    simpa [ctx, ez, eq, et, List.append_assoc] using hz
  · intro hw
    obtain ⟨m, p, c, d, s, e⟩ := padded hw
    have him : occurs (H (K m)) := ⟨m + 1, [], [], by simp; rfl⟩
    rw [e] at him
    have step (a : Bool) : ∃ l : W, kimberlingMorphism (!a) = l ++ [a] := by
      cases a <;> first | exact ⟨[true, true], rfl⟩ | exact ⟨[true], rfl⟩
    have next (b d : Bool) : ∃ r : W, kimberlingMorphism (!b) ++ kimberlingMorphism d =
        pair ++ b :: r := by cases b <;> cases d <;> exact ⟨_, rfl⟩
    obtain ⟨l, hl⟩ := step a
    obtain ⟨r, hr⟩ := next b d
    apply in_context (H p ++ kimberlingMorphism c ++ l) (r ++ H s)
    simp only [morphExtend_append, hin, hl, List.append_assoc,
      List.cons_append, List.nil_append, liftWord] at him ⊢
    simpa only [← List.append_assoc (kimberlingMorphism (!b)) (kimberlingMorphism d), hr,
      List.append_assoc, List.cons_append, List.nil_append] using him

-- All length-five windows are covered by two adjacent third-level tiles. The finite
-- comparison below is independent of which letters produced the two tiles.
private def tile (b : Bool) := morphIterate kimberlingMorphism 3 [b]
private def cut (w : W) (i k : ℕ) := (w.drop i).take k

private theorem cut_prefix (p s : W) {i k : ℕ} (h : i + k ≤ p.length) :
    cut (p ++ s) i k = cut p i k := by
  unfold cut
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

private theorem short_tiled (z : W) (i k : ℕ) (hk : k ≤ 5)
    (hi : i + k ≤ (z.flatMap tile).length) : cut (z.flatMap tile) i k <:+: K 4 := by
  have check : ∀ (a b : Bool) (j : Fin 23) (q : Fin 6),
      cut (tile a ++ tile b) j.val q.val <:+: K 4 := by decide
  induction z generalizing i with
  | nil => simp at hi; simp [cut, hi.2]
  | cons a z ih =>
    simp only [List.flatMap_cons, List.length_append] at hi ⊢
    by_cases h : i < (tile a).length
    · have hlen : (tile a).length ≤ 22 := by cases a <;> decide
      cases z with
      | nil =>
        simp only [List.flatMap_nil, List.length_nil, Nat.add_zero] at hi
        simpa [cut_prefix (tile a) (tile true) hi] using check a true ⟨i, by omega⟩ ⟨k, by omega⟩
      | cons b t =>
        have hb : 5 ≤ (tile b).length := by cases b <;> decide
        rw [List.flatMap_cons, ← List.append_assoc, cut_prefix _ _ (by simp; omega)]
        exact check a b ⟨i, by omega⟩ ⟨k, by omega⟩
    · have hle : (tile a).length ≤ i := by omega
      unfold cut
      rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]
      exact ih (i - (tile a).length) (by omega)

private theorem short_occurs {w : W} (hw : occurs w) (hk : w.length ≤ 5) : w <:+: K 4 := by
  obtain ⟨m, hm⟩ := hw
  obtain ⟨s, hs⟩ := kimberlingBlock_prefix (show m ≤ m + 3 by omega)
  change K m ++ s = K (m + 3) at hs
  obtain ⟨p, r, e⟩ := hm
  have tile_eq (z : W) : morphIterate kimberlingMorphism 3 z = z.flatMap tile := by
    induction z with
    | nil => rfl
    | cons b z ih =>
      change H (H (kimberlingMorphism b ++ H z)) = tile b ++ z.flatMap tile
      rw [h_append, h_append, ← ih]
      cases b <;> rfl
  have he : (K m).flatMap tile = p ++ w ++ (r ++ s) := by
    rw [← tile_eq]
    change K (m + 3) = _
    rw [← hs, ← e]; simp only [List.append_assoc]
  have hh := short_tiled (K m) p.length w.length hk (by rw [he]; simp)
  simpa [he, cut, List.append_assoc] using hh

private noncomputable def context (w : W) (a b : Bool) : Bool :=
  @decide (ctx w a b) (Classical.propDecidable _)

private theorem context_iff (w : W) (a b : Bool) : context w a b = true ↔ ctx w a b := by
  classical
  exact ⟨of_decide_eq_true, decide_eq_true⟩

private def bit (b : Bool) : ℤ := if b then 1 else 0
-- The first two indicators count the right-special left extensions, and the last
-- indicates whether the parent is right-special.
private def degree (c : Bool → Bool → Bool) : ℤ :=
  bit (c false false && c false true) + bit (c true false && c true true) -
    bit ((c false false || c true false) && (c false true || c true true))
private noncomputable def changeAt (w : W) := degree (context w)

private theorem change_lift (v : W) : changeAt (liftWord (true :: v)) = changeAt (true :: v) := by
  have h (a b : Bool) : context (liftWord (true :: v)) a b = context (true :: v) (!a) (!b) := by
    exact Bool.eq_iff_iff.mpr ((context_iff _ _ _).trans
      ((ctx_lift v a b).trans (context_iff _ _ _).symm))
  have symm : ∀ c : Bool → Bool → Bool, degree (fun a b => c (!a) (!b)) = degree c := by decide
  exact (congrArg degree (funext fun a => funext fun b => h a b)).trans (symm _)

private theorem short_context {w : W} (h : w.length ≤ 3) (a b : Bool) :
    context w a b = decide ((a :: (w ++ [b])) <:+: K 4) := by
  apply Bool.eq_iff_iff.mpr
  rw [context_iff, decide_eq_true_eq]
  unfold ctx
  exact ⟨fun hw => short_occurs hw (by simp; omega), fun hw => ⟨4, hw⟩⟩

private theorem short_change (w : W) (h : w.length ≤ 3) :
    changeAt w = (if w = pair then 1 else if w = [true, true, true] then -1 else 0) := by
  rw [changeAt, show context w = _ from funext fun a => funext fun b => short_context h a b]
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  · decide
  · revert a; decide
  · revert a b; decide
  · revert a b c; decide
  · simp only [List.length_cons] at h
    omega

-- A nonzero contribution requires both left and both right extensions. Looking at the
-- outermost four letters in the finite window forces the first `110` and the last `011`.
private theorem ends_forced {w : W} (hc : changeAt w ≠ 0) (hl : 4 ≤ w.length) :
    (∃ t, w = pair ++ false :: t) ∧ ∃ q, w = q ++ false :: pair := by
  have truth : ∀ c : Bool → Bool → Bool, degree c ≠ 0 →
      (∀ a, ∃ b, c a b = true) ∧ (∀ b, ∃ a, c a b = true) := by decide
  obtain ⟨left, right⟩ := truth _ hc
  have pre : ∀ (a b c d : Bool), (∀ x : Bool, [x, a, b, c, d] <:+: K 4) →
      a = true ∧ b = true ∧ c = false := by decide
  have post : ∀ (a b c d : Bool), (∀ x : Bool, [d, c, b, a, x] <:+: K 4) →
      a = true ∧ b = true ∧ c = false := by decide
  constructor
  · rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hl
    obtain ⟨rfl, rfl, rfl⟩ := pre a b c d fun x => by
      obtain ⟨y, hy⟩ := left x
      have hh : ctx (a :: b :: c :: d :: t) x y := by simpa [context] using hy
      exact short_occurs (in_context [] (t ++ [y]) hh) (by simp)
    exact ⟨_, rfl⟩
  · generalize he : w.reverse = v
    have hw : w = v.reverse := by simpa using congrArg List.reverse he
    have hv : 4 ≤ v.length := by simpa [hw] using hl
    rcases v with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩ <;> simp at hv
    obtain ⟨rfl, rfl, rfl⟩ := post a b c d fun y => by
      obtain ⟨x, hx⟩ := right y
      have hh : ctx w x y := by simpa [context] using hx
      apply short_occurs _ (by simp)
      apply in_context (x :: t.reverse) []
      simpa [ctx, hw, List.append_assoc] using hh
    exact ⟨t.reverse ++ [d], by simp [hw, List.append_assoc]⟩

private theorem desubstitute {w : W} (hc : changeAt w ≠ 0) (hl : 4 ≤ w.length) :
    ∃ v, w = liftWord (true :: v) := by
  obtain ⟨⟨t, h₁⟩, ⟨q, h₂⟩⟩ := ends_forced hc hl
  have hw : occurs w := by
    by_contra hn
    have hh : context w = fun _ _ => false := by
      funext a b
      have hf : ¬ctx w a b := fun h => hn (in_context [a] [b] h)
      simp [context, hf]
    exact hc (by rw [changeAt, hh]; decide)
  obtain ⟨z, p, s, _, e⟩ := image_witness hw
  have hs : H z = (p ++ pair) ++ false :: (t ++ s) := by simpa [h₁, List.append_assoc] using e
  obtain ⟨_, r, _, _, er⟩ := split_zero z _ _ hs
  have he := h₁.symm.trans h₂
  rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, q⟩⟩⟩
  · simp at he
  · simp at he
  · have ht : t = pair := by simpa using (congrArg (List.drop 3) he)
    exact ⟨[], by simp [h₁, ht, liftWord, hin, kimberlingMorphism, morphExtend]⟩
  · have ht : t = q ++ false :: pair := by simpa using congrArg (List.drop 3) he
    have es : H r = q ++ false :: (pair ++ s) := by simpa [ht, List.append_assoc] using er.symm
    obtain ⟨l, _, _, eq, _⟩ := split_zero r q _ es
    exact ⟨l ++ [true], by simp [h₁, ht, eq, liftWord, hin, morphExtend_append,
      morphExtend_singleton, kimberlingMorphism, List.append_assoc]⟩

private def orbit (u : W) : ℕ → W
  | 0 => u
  | n + 1 => liftWord (orbit u n)

private abbrev strong := orbit pair
private abbrev weak := orbit [true, true, true]
private abbrev A (m : ℕ) := (strong m).length
private abbrev B (m : ℕ) := (weak m).length
private abbrev L (m : ℕ) := (K m).length

private theorem orbit_change (u : W) (m : ℕ) :
    (∃ v, orbit (true :: u) m = true :: v) ∧
      changeAt (orbit (true :: u) m) = changeAt (true :: u) := by
  induction m with
  | zero => exact ⟨⟨u, rfl⟩, rfl⟩
  | succ m ih =>
    obtain ⟨⟨v, hv⟩, hc⟩ := ih
    change (∃ _, liftWord _ = _) ∧ changeAt (liftWord _) = _
    rw [hv, change_lift]
    exact ⟨⟨_, rfl⟩, hv ▸ hc⟩

private theorem strong_change (m : ℕ) : changeAt (strong m) = 1 :=
  (orbit_change [true] m).2.trans (by rw [short_change _ (by decide)]; decide)

private theorem weak_change (m : ℕ) : changeAt (weak m) = -1 :=
  (orbit_change [true, true] m).2.trans (by rw [short_change _ (by decide)]; decide)

private theorem le_image (u : W) : u.length ≤ (H u).length := by
  induction u with
  | nil => decide
  | cons b u ih => cases b <;> simp [hin, kimberlingMorphism] <;> omega

-- Apart from the seeds, every word with nonzero contribution has a shorter ancestor.
private theorem classified (w : W) (hc : changeAt w ≠ 0) :
    (∃ m, w = strong m) ∨ ∃ m, w = weak m := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hs : w.length ≤ 3
    · rw [short_change w hs] at hc
      by_cases h : w = pair
      · exact Or.inl ⟨0, h⟩
      · exact Or.inr ⟨0, by simpa [h, weak, orbit] using hc⟩
    · obtain ⟨v, rfl⟩ := desubstitute hc (by omega)
      have hlt : (true :: v).length < n := by
        have hh := le_image (true :: v)
        simp only [liftWord, List.length_append] at hn
        change (H (true :: v)).length + 2 = n at hn
        omega
      have hu : changeAt (true :: v) ≠ 0 := by rwa [← change_lift]
      rcases ih _ hlt _ hu rfl with ⟨m, he⟩ | ⟨m, he⟩
      · exact Or.inl ⟨m + 1, congrArg liftWord he⟩
      · exact Or.inr ⟨m + 1, congrArg liftWord he⟩

private theorem orbit_right (w : W) (m : ℕ) : orbit w (m + 1) = orbit (liftWord w) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg liftWord ih

private theorem orbit_append (v w : W) (m : ℕ) :
    orbit (v ++ w) m = morphIterate kimberlingMorphism m v ++ orbit w m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [orbit, liftWord, ih, morphExtend_append, morphIterate_succ,
      List.append_assoc]

private theorem weak_len (m : ℕ) : B m = L m + A m := by
  change (orbit ([true] ++ pair) m).length = _
  rw [orbit_append, List.length_append]; rfl

private theorem strong_succ (m : ℕ) : A (m + 1) = A m + 2 * L (m + 1) := by
  change (orbit pair (m + 1)).length = _
  rw [orbit_right]
  change (orbit (kimberlingMorphism true ++ (kimberlingMorphism true ++ pair)) m).length = _
  rw [orbit_append, orbit_append, List.length_append, List.length_append]
  have he : morphIterate kimberlingMorphism m (kimberlingMorphism true) = K (m + 1) :=
    (morphIterate_succ_right kimberlingMorphism m [true]).symm
  rw [he]; dsimp only [A, L, strong]; omega

private theorem cuts_order (m : ℕ) : A m < B m ∧ B m < A (m + 1) := by
  have hp := two_pow_le_length_kimberlingBlock m
  have hpow : 0 < (2 : ℕ) ^ m := Nat.two_pow_pos m
  have hm : L m ≤ L (m + 1) := (kimberlingBlock_prefix_succ m).length_le
  rw [weak_len, strong_succ]
  change 2 ^ m ≤ L m at hp
  omega

private theorem cuts_separated {i j : ℕ} (h : i < j) : B i < A j := by
  have hm : StrictMono A :=
    strictMono_nat_of_lt_succ fun m => (cuts_order m).1.trans (cuts_order m).2
  exact (cuts_order i).2.trans_le (hm.monotone h)

private def allWords : ℕ → Finset W
  | 0 => {[]}
  | n + 1 => ((allWords n).image (false :: ·)) ∪ ((allWords n).image (true :: ·))

private theorem mem_words (n : ℕ) (w : W) : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allWords]
  | succ n ih => cases w with
    | nil => simp [allWords]
    | cons a w => cases a <;> simp [allWords, ih]

private theorem sum_words (f : W → ℤ) (n : ℕ) :
    ∑ w ∈ allWords (n + 1), f w = ∑ w ∈ allWords n, (f (false :: w) + f (true :: w)) := by
  have hd : Disjoint ((allWords n).image (false :: ·)) ((allWords n).image (true :: ·)) := by
    rw [Finset.disjoint_left]; simp
  rw [allWords, Finset.sum_union hd, Finset.sum_image, Finset.sum_image, Finset.sum_add_distrib]
  all_goals simp_all

private noncomputable def rs (w : W) : Bool :=
  @decide (∀ b : Bool, occurs (w ++ [b])) (Classical.propDecidable _)

private theorem left_ext (w : W) : occurs w ↔ ∃ a, occurs (a :: w) := by
  constructor
  · intro h
    obtain ⟨m, l, a, b, r, he⟩ := padded h
    exact ⟨a, m, l, b :: r, by simpa [List.append_assoc] using he.symm⟩
  · rintro ⟨a, ha⟩; exact in_context [a] [] (by simpa using ha)

-- A right-special word of length `n + 1` is a left extension of one of length `n`.
-- Its parent contributes two children, one child, or none.
private theorem delta_rs (w : W) :
    bit (rs (false :: w)) + bit (rs (true :: w)) - bit (rs w) = changeAt w := by
  have e (a : Bool) : rs (a :: w) = (context w a false && context w a true) := by
    apply Bool.eq_iff_iff.mpr
    simp only [rs, decide_eq_true_eq, Bool.and_eq_true, context_iff, ctx, Bool.forall_bool]
    rfl
  have he : rs w = ((context w false false || context w true false) &&
      (context w false true || context w true true)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [rs, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, context_iff, ctx,
      Bool.forall_bool]
    rw [left_ext (w ++ [false]), left_ext (w ++ [true])]
    simp [Bool.exists_bool]
  rw [e, e, he]; rfl

private noncomputable def count (n : ℕ) := ∑ w ∈ allWords n, bit (rs w)

private theorem rs_tuple (n : ℕ) (u : Fin n → Bool) :
    rs (List.ofFn u) = true ↔ u ∈ rightSpecialFactors kimberlingWord n := by
  simp only [rs, decide_eq_true_eq, rightSpecialFactors, Set.mem_ofPred_eq]
  apply forall_congr'; intro b
  rw [occurs_iff, ← InfiniteWord.isFactor_ofFn_iff_mem_factorSet]
  have he : List.ofFn (Fin.snoc (α := fun _ => Bool) u b) = List.ofFn u ++ [b] := by
    rw [List.ofFn_succ']; simp
  rw [he]

private theorem count_eq (n : ℕ) :
    count n = ((rightSpecialFactors kimberlingWord n).ncard : ℤ) := by
  classical
  let f := (allWords n).filter fun w => rs w = true
  have he : List.ofFn '' rightSpecialFactors kimberlingWord n = (f : Set W) := by
    ext w
    simp only [f, Set.mem_image, Finset.mem_coe, Finset.mem_filter, mem_words, ← rs_tuple]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨List.length_ofFn, hu⟩
    · rintro ⟨hw, hr⟩
      subst n
      exact ⟨w.get, by simpa using hr, by simp⟩
  rw [← Set.ncard_image_of_injective _ (List.ofFn_injective (n := n)), he, Set.ncard_coe_finset]
  change (∑ w ∈ allWords n, if rs w = true then (1 : ℤ) else 0) = _
  rw [← Finset.sum_filter]
  simp [f]

private noncomputable def event (f : ℕ → W) (n : ℕ) : ℤ := by
  classical exact if ∃ m, (f m).length = n then 1 else 0

open Classical in
private theorem count_event (f : ℕ → W) (hm : StrictMono fun m => (f m).length) (n : ℕ) :
    (∑ w ∈ allWords n, (if ∃ m, w = f m then (1 : ℤ) else 0)) = event f n := by
  classical
  by_cases he : ∃ m, (f m).length = n
  · obtain ⟨j, hj⟩ := he
    have eq (w : W) (hw : w ∈ allWords n) : (∃ m, w = f m) ↔ w = f j := by
      constructor
      · rintro ⟨m, rfl⟩; exact congrArg f (hm.injective (((mem_words _ _).mp hw).trans hj.symm))
      · exact fun h => ⟨_, h⟩
    calc
      _ = ∑ w ∈ allWords n, (if w = f j then (1 : ℤ) else 0) :=
        Finset.sum_congr rfl fun w hw => by
          by_cases h : w = f j <;> simp [eq w hw, h]
      _ = _ := by simp [event, (mem_words n _).mpr hj, show ∃ m, (f m).length = n from ⟨_, hj⟩]
  · have eq (w : W) (hw : w ∈ allWords n) : ¬∃ m, w = f m := by
      rintro ⟨m, rfl⟩; exact he ⟨_,(mem_words _ _).mp hw⟩
    rw [Finset.sum_eq_zero (fun w hw => ite_eq_right (eq w hw))]; simp [event, he]

-- At each length, sum the signed contributions over all words. The two exceptional
-- orbits have strictly increasing, interlacing lengths, so each event contributes one.
private theorem count_step (n : ℕ) : count (n + 1) - count n = event strong n - event weak n := by
  classical
  have classify (w : W) : changeAt w = (if ∃ m, w = strong m then 1 else 0) -
      (if ∃ m, w = weak m then 1 else 0) := by
    split_ifs with hs hw hw
    · obtain ⟨s, rfl⟩ := hs; obtain ⟨t, ht⟩ := hw
      have hh := strong_change s; rw [ht, weak_change] at hh; omega
    · obtain ⟨s, rfl⟩ := hs; simpa using strong_change s
    · obtain ⟨t, rfl⟩ := hw; simpa using weak_change t
    · by_contra h
      rcases classified w (by simpa using h) with h' | h' <;> contradiction
  have ha : StrictMono A :=
    strictMono_nat_of_lt_succ fun m => (cuts_order m).1.trans (cuts_order m).2
  have hb : StrictMono B :=
    strictMono_nat_of_lt_succ fun m => (cuts_order m).2.trans (cuts_order _).1
  simp only [count, sum_words, ← Finset.sum_sub_distrib, delta_rs, classify]
  rw [Finset.sum_sub_distrib, count_event strong ha, count_event weak hb]

private def covered (n : ℕ) : Prop := ∃ m, A m < n ∧ n ≤ B m

open Classical in
private theorem count_formula (n : ℕ) : count n = 1 + (if covered n then 1 else 0) := by
  classical
  induction n with
  | zero =>
    have h : ¬covered 0 := by rintro ⟨m, hm, _⟩; omega
    have e : rs [] = true := by
      simp only [rs, decide_eq_true_eq]
      intro b; cases b <;> exact ⟨2, by decide⟩
    simp [count, allWords, bit, e, h]
  | succ n ih =>
    have step := count_step n
    by_cases hs : ∃ i, A i = n
    · obtain ⟨i, rfl⟩ := hs
      have notB : ¬∃ m, B m = A i := by
        rintro ⟨m, he⟩
        rcases lt_trichotomy m i with h | rfl | h
        · have := cuts_separated h; omega
        · have := (cuts_order m).1; omega
        · have := cuts_separated h; have := (cuts_order i).1; have := (cuts_order m).1; omega
      have now : ¬covered (A i) := by
        rintro ⟨m, h₁, h₂⟩
        rcases lt_trichotomy m i with h | rfl | h
        · have := cuts_separated h; omega
        · omega
        · have := cuts_separated h; have := (cuts_order i).1; omega
      have next : covered (A i + 1) := ⟨i, by have := (cuts_order i).1; omega⟩
      simp only [event, show ∃ m, A m = A i from ⟨_, rfl⟩, notB, ite_false, ite_true] at step
      rw [ite_eq_right now] at ih; rw [ite_eq_left next]; omega
    · by_cases hw : ∃ i, B i = n
      · obtain ⟨i, rfl⟩ := hw
        have now : covered (B i) := ⟨i, (cuts_order i).1, le_rfl⟩
        have next : ¬covered (B i + 1) := by
          rintro ⟨m, h₁, h₂⟩
          rcases lt_trichotomy m i with h | rfl | h
          · have := cuts_separated h; have := (cuts_order i).1; omega
          · omega
          · have := cuts_separated h; omega
        simp only [event, hs, show ∃ m, B m = B i from ⟨_, rfl⟩, ite_false, ite_true] at step
        rw [ite_eq_left now] at ih; rw [ite_eq_right next]; omega
      · have eq : covered (n + 1) ↔ covered n := by
          constructor <;> rintro ⟨m, h₁, h₂⟩ <;> refine ⟨m, ?_⟩
          · have hh : A m ≠ n := fun h => hs ⟨_, h⟩; omega
          · have hh : B m ≠ n := fun h => hw ⟨_, h⟩; omega
        simp only [event, hs, hw, ite_false] at step
        by_cases h : covered n <;> simp_all <;> omega

private theorem len_rec (m : ℕ) : L (m + 2) = 2 * L (m + 1) + 2 * L m := by
  have he := congrArg List.length (kimberlingBlock_eq_append (n := m + 2) (by omega))
  simp only [List.length_append, Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at he
  change L (m + 2) = L (m + 1) + L (m + 1) + L m + L m at he
  omega

-- Two successive increments combine into one block length by the four-block recurrence.
private theorem cut_step_two (m : ℕ) : A (m + 2) + 1 = A m + 1 + L (m + 3) := by
  change A ((m + 1) + 1) + 1 = A m + 1 + L ((m + 1) + 2)
  rw [strong_succ (m + 1), strong_succ m, len_rec (m + 1)]
  omega

private theorem cut_sum (i : ℕ) :
    A (2 * i) + 1 = ∑ j ∈ Finset.range (i + 1), L (2 * j + 1) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Finset.sum_range_succ, ← ih, show 2 * (i + 1) = 2 * i + 2 by omega, cut_step_two]

private theorem cut_sum_odd (i : ℕ) :
    A (2 * i + 1) + 1 = ∑ j ∈ Finset.range (i + 2), L (2 * j) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Finset.sum_range_succ, ← ih, show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, cut_step_two,
      show 2 * (i + 2) = (2 * i + 1) + 3 by omega]

@[expose] public section

/-- **Lengths with two right-special factors in Kimberling's word.** Let $k$ be Kimberling's word
and write $K_m$ for the length of the $m$-th Kimberling block. A word $u$ is a right-special factor
of $k$ if both $u0$ and $u1$ are factors of $k$. For every $n \ge 0$, $k$ has exactly two
right-special factors of length $n$ if and only if there is an $i \ge 0$ such that
$x_i \le n < x_i + K_{2i}$, where $x_i = K_1 + K_3 + \cdots + K_{2i+1}$, or
$y_i \le n < y_i + K_{2i+1}$, where $y_i = K_0 + K_2 + \cdots + K_{2i+2}$.

Source: Jeffrey Shallit, *Proof of Irvine's Conjecture via Mechanized Guessing*, INTEGERS 24
(2024), Article A51, Theorem 6 (`integers-2024-A51-thm-6`). -/
public theorem rightSpecialFactors_kimberlingWord_ncard_eq_two_iff (n : ℕ) :
    (rightSpecialFactors kimberlingWord n).ncard = 2 ↔ ∃ i : ℕ,
      (∑ j ∈ Finset.range (i + 1), (kimberlingBlock (2 * j + 1)).length ≤ n ∧
        n < ∑ j ∈ Finset.range (i + 1), (kimberlingBlock (2 * j + 1)).length +
          (kimberlingBlock (2 * i)).length) ∨
      (∑ j ∈ Finset.range (i + 2), (kimberlingBlock (2 * j)).length ≤ n ∧
        n < ∑ j ∈ Finset.range (i + 2), (kimberlingBlock (2 * j)).length +
          (kimberlingBlock (2 * i + 1)).length) := by
  have hc := count_formula n
  rw [count_eq] at hc
  have he : (rightSpecialFactors kimberlingWord n).ncard = 2 ↔ covered n := by
    by_cases h : covered n
    · simp only [h, ite_true] at hc
      exact ⟨fun _ => h, fun _ => by exact_mod_cast hc⟩
    · simp only [h, ite_false, add_zero] at hc
      exact ⟨fun hh => by rw [hh] at hc; contradiction, False.elim ∘ h⟩
  rw [he]
  change covered n ↔ ∃ i, (_ ≤ n ∧ n < _ + L (2 * i)) ∨ (_ ≤ n ∧ n < _ + L (2 * i + 1))
  simp only [← cut_sum, ← cut_sum_odd]
  constructor
  · rintro ⟨m, h₁, h₂⟩
    rw [weak_len] at h₂
    refine ⟨m / 2, ?_⟩
    rcases (show m = 2 * (m / 2) ∨ m = 2 * (m / 2) + 1 by omega) with hm | hm
    · left; rw [hm] at h₁ h₂; omega
    · right; rw [hm] at h₁ h₂; omega
  · rintro ⟨i, h | h⟩
    · refine ⟨2 * i, ?_⟩; rw [weak_len]; omega
    · refine ⟨2 * i + 1, ?_⟩; rw [weak_len]; omega

/-- **Lengths of Kimberling's blocks.** Write $K_m$ for the length of the $m$-th Kimberling block.
For every $m \ge 0$, $K_{m+2} = 2 K_{m+1} + 2 K_m$.

This is `kimberlingBlock_eq_append` specialized to $n = m + 2$, with the lengths of both sides
taken.

Source: Jeffrey Shallit, *Proof of Irvine's Conjecture via Mechanized Guessing*, INTEGERS 24
(2024), Article A51, Proposition 1 (not read; unverified). -/
public theorem length_kimberlingBlock_add_two (m : ℕ) :
    (kimberlingBlock (m + 2)).length =
      2 * (kimberlingBlock (m + 1)).length + 2 * (kimberlingBlock m).length :=
  len_rec m

open Classical in
/-- **Number of right-special factors of Kimberling's word.** Let $k$ be Kimberling's word, write
$K_j$ for the length of the $j$-th Kimberling block and put $S_m = K_0 + K_1 + \cdots + K_m$. A
word $u$ is a right-special factor of $k$ if both $u0$ and $u1$ are factors of $k$. For every
$n \ge 0$, the number of right-special factors of $k$ of length $n$ is $2$ if
$2 S_m < n \le 2 S_m + K_m$ for some $m \ge 0$, and $1$ otherwise.

This refines `rightSpecialFactors_kimberlingWord_ncard_eq_two_iff`, which describes the lengths
with two right-special factors, to the number of right-special factors at every length.

Source: Jeffrey Shallit, *Proof of Irvine's Conjecture via Mechanized Guessing*, INTEGERS 24
(2024), Article A51, Theorem 6 (not read; unverified). -/
public theorem rightSpecialFactors_kimberlingWord_ncard (n : ℕ) :
    (rightSpecialFactors kimberlingWord n).ncard =
      if ∃ m, 2 * ∑ j ∈ Finset.range (m + 1), (kimberlingBlock j).length < n ∧
          n ≤ 2 * ∑ j ∈ Finset.range (m + 1), (kimberlingBlock j).length +
            (kimberlingBlock m).length then 2 else 1 := by
  classical
  have hc := count_formula n
  rw [count_eq] at hc
  have hA (m : ℕ) : A m = 2 * ∑ j ∈ Finset.range (m + 1), (kimberlingBlock j).length := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [strong_succ, ih, Finset.sum_range_succ (n := m + 1)]
      simp only [L, K]
      omega
  have hcov : covered n ↔ ∃ m, 2 * ∑ j ∈ Finset.range (m + 1), (kimberlingBlock j).length < n ∧
      n ≤ 2 * ∑ j ∈ Finset.range (m + 1), (kimberlingBlock j).length +
        (kimberlingBlock m).length := by
    refine exists_congr fun m => ?_
    rw [weak_len, hA]
    simp only [L, K]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by omega⟩
  split_ifs with h'
  · have h : covered n := hcov.mpr h'
    simp only [h, ite_true] at hc
    exact_mod_cast hc
  · have h : ¬covered n := fun h => h' (hcov.mp h)
    simp only [h, ite_false, add_zero] at hc
    exact_mod_cast hc

end

end MetaMathlibExt
