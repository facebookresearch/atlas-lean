/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.LTLTranslation
public import CSLibExt.Logics.FirstOrder.Kamp.MarkedWords
import CSLibExt.Logics.FirstOrder.Kamp.PrefixSearch

/-!
# Temporal and first-order logic on infinite words

Future formulas can test a suffix profile by searching for each possible marked letter.
Going backwards to position zero in the opposite monoid tests the strict prefix profile.
At the origin that profile is constant, so the second search is unnecessary.
-/

namespace Cslib.LTL.Word.Kamp

open Cslib.Logic.FOL MulOpposite Relation

variable {A : Type}

/-- Temporal formulas over letters of `A` with next, previous, until and since, in addition
to truth, negation and conjunction. -/
public inductive Both (A : Type) where
  | atom (a : A)
  | top
  | neg (p : Both A)
  | conj (p q : Both A)
  | next (p : Both A)
  | prev (p : Both A)
  | until (p q : Both A)
  | since (p q : Both A)

/-- Truth on an infinite word at a natural-number position. Atoms test letter equality.
Next and previous move one step, with previous false at zero. Until and since allow the
witness at the current position and require the first operand up to but excluding it. -/
@[expose] public def holds (w : ωSequence A) : Both A → ℕ → Prop
  | .atom a, i => w i = a
  | .top, _ => True
  | .neg p, i => ¬ holds w p i
  | .conj p q, i => holds w p i ∧ holds w q i
  | .next p, i => holds w p (i + 1)
  | .prev p, i => 0 < i ∧ holds w p (i - 1)
  | .until p q, i => ∃ d, holds w q (i + d) ∧ ∀ j < d, holds w p (i + j)
  | .since p q, i => ∃ d ≤ i, holds w q (i - d) ∧ ∀ j < d, holds w p (i - j)

private abbrev Point (A : Type) := ωSequence A × ℕ

private def forward (x y : Point A) := y = (x.1, x.2 + 1)

private def backward (x y : Point A) := 0 < x.2 ∧ y = (x.1, x.2 - 1)

private def future (A : Type) : Tests (Point A) where
  test P := ∃ p : Formula A, ∀ w i, P (w, i) ↔ SatisfiesAt (fun x a => x = a) w i p
  top := ⟨.top, fun _ _ => Iff.rfl⟩
  neg := fun ⟨p, hp⟩ => ⟨.not p, fun w i => not_congr (hp w i)⟩
  conj := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨.and p q, fun w i => and_congr (hp w i) (hq w i)⟩

private def twoWay (A : Type) : Tests (Point A) where
  test P := ∃ p : Both A, ∀ w i, P (w, i) ↔ holds w p i
  top := ⟨.top, fun _ _ => Iff.rfl⟩
  neg := fun ⟨p, hp⟩ => ⟨.neg p, fun w i => not_congr (hp w i)⟩
  conj := fun ⟨p, hp⟩ ⟨q, hq⟩ => ⟨.conj p q, fun w i => and_congr (hp w i) (hq w i)⟩

private lemma forward_until (P Q : Point A → Prop) (w : ωSequence A) (i : ℕ) :
    Until forward P Q (w, i) ↔ ∃ d, Q (w, i + d) ∧ ∀ j < d, P (w, i + j) := by
  constructor
  · rintro ⟨y, path, hy⟩
    suffices ∃ d, y = (w, i + d) ∧ ∀ j < d, P (w, i + j) by
      obtain ⟨d, rfl, hd⟩ := this
      exact ⟨d, hy, hd⟩
    clear hy
    induction path with
    | refl => exact ⟨0, rfl, by simp⟩
    | tail _ e ih =>
      obtain ⟨d, rfl, hd⟩ := ih
      refine ⟨d + 1, e.2, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact hd j h
      · exact e.1
  · rintro ⟨d, hq, hp⟩
    refine ⟨_, ?_, hq⟩
    clear hq
    induction d with
    | zero => exact .refl
    | succ d ih => exact (ih fun j hj => hp j (by omega)).tail ⟨hp d (by omega), rfl⟩

private lemma backward_until (P Q : Point A → Prop) (w : ωSequence A) (i : ℕ) :
    Until backward P Q (w, i) ↔ ∃ d ≤ i, Q (w, i - d) ∧ ∀ j < d, P (w, i - j) := by
  constructor
  · rintro ⟨y, path, hy⟩
    suffices ∃ d ≤ i, y = (w, i - d) ∧ ∀ j < d, P (w, i - j) by
      obtain ⟨d, hi, rfl, hd⟩ := this
      exact ⟨d, hi, hy, hd⟩
    clear hy
    induction path with
    | refl => exact ⟨0, Nat.zero_le _, rfl, by simp⟩
    | tail _ e ih =>
      obtain ⟨d, _, rfl, hd⟩ := ih
      have h : 0 < i - d := e.2.1
      refine ⟨d + 1, by omega, by rw [← Nat.sub_sub]; exact e.2.2, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · exact hd j h
      · exact e.1
  · rintro ⟨d, hi, hq, hp⟩
    refine ⟨_, ?_, hq⟩
    clear hq
    induction d with
    | zero => exact .refl
    | succ d ih =>
      refine (ih (by omega) fun j hj => hp j (by omega)).tail ⟨hp d (by omega), ?_, ?_⟩
      · exact show 0 < i - d by omega
      · rw [← Nat.sub_sub]

private lemma future_modal : Modal (future A) forward := by
  constructor
  · rintro P ⟨p, hp⟩
    refine ⟨.next p, fun w i => ?_⟩
    simpa only [Next, forward, exists_eq_left, satisfiesAt_next] using hp w (i + 1)
  · rintro P Q ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨.until p q, fun w i => ?_⟩
    rw [forward_until, SatisfiesAt, Satisfies.until_iff]
    simp only [hp, hq, satisfiesAt_drop]

private lemma twoWay_forward : Modal (twoWay A) forward := by
  constructor
  · rintro P ⟨p, hp⟩
    refine ⟨.next p, fun w i => ?_⟩
    simp only [Next, forward, exists_eq_left, holds, hp]
  · rintro P Q ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨.until p q, fun w i => ?_⟩
    simp only [forward_until, holds, hp, hq]

private lemma twoWay_backward : Modal (twoWay A) backward := by
  constructor
  · rintro P ⟨p, hp⟩
    refine ⟨.prev p, fun w i => ?_⟩
    simp only [Next, backward, and_assoc, exists_and_left, exists_eq_left, holds, hp]
  · rintro P Q ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨.since p q, fun w i => ?_⟩
    simp only [backward_until, holds, hp, hq]

private lemma forward_walk (r : ℕ) (w : ωSequence A) (i : ℕ) (m : Image A r) (y : Point A) :
    Walk forward (fun x => code r [x.1 x.2]) (w, i) m y ↔
      ∃ j ≥ i, y = (w, j) ∧ code r (w.extract i j) = m := by
  let f (x : Point A) := code r [x.1 x.2]
  constructor
  · suffices ∀ (x y : Point A) m, Walk forward f x m y →
        ∃ j ≥ x.2, y = (x.1, j) ∧ code r (x.1.extract x.2 j) = m from this (w, i) y m
    intro x y a p
    induction p with
    | stop x => exact ⟨_, le_rfl, rfl, by rw [ωSequence.extract_eq_nil]; rfl⟩
    | @step x y z b e _ ih =>
      obtain rfl : y = (x.1, x.2 + 1) := e
      obtain ⟨j, hj, rfl, rfl⟩ := ih
      change x.2 + 1 ≤ j at hj
      refine ⟨j, by omega, rfl, ?_⟩
      rw [← ωSequence.append_extract_extract (Nat.le_succ x.2) hj,
        ωSequence.extract_succ_right le_rfl, ωSequence.extract_eq_nil, List.nil_append,
        code_append]
  · rintro ⟨j, hj, rfl, rfl⟩
    change Walk forward f (w, i) _ (w, j)
    induction j, hj using Nat.le_induction with
    | base => rw [ωSequence.extract_eq_nil]; exact .stop _
    | succ j hj ih =>
      rw [ωSequence.extract_succ_right hj, code_append]
      have e : forward (w, j) (w, j + 1) := rfl
      simpa only [mul_one] using ih.join (.step e (.stop _))

private lemma backward_walk (r : ℕ) (w : ωSequence A) (i : ℕ) (m : Image A r) :
    Search backward (fun x => op (code r [x.1 (x.2 - 1)])) (op m) (fun x => x.2 = 0) (w, i) ↔
      code r (w.take i) = m := by
  let f (x : Point A) := op (code r [x.1 (x.2 - 1)])
  constructor
  · rintro ⟨y, p, hy⟩
    have aux {x y : Point A} {a} (p : Walk backward f x a y) (hy : y.2 = 0) :
        op (code r (x.1.take x.2)) = a := by
      induction p with
      | stop x => rw [hy, ωSequence.take_zero]; rfl
      | @step x y z b e _ ih =>
        rcases x with ⟨v, _ | k⟩
        · exact (Nat.lt_irrefl _ e.1).elim
        obtain rfl := e.2
        change op (code r (v.take (k + 1))) = _
        rw [ωSequence.take_succ', code_append, op_mul, ← ih hy]
        rfl
    exact op_injective (aux p hy)
  · rintro rfl
    refine ⟨(w, 0), ?_, rfl⟩
    change Walk backward f _ _ _
    induction i with
    | zero => exact .stop _
    | succ i ih =>
      rw [ωSequence.take_succ', code_append, op_mul]
      exact .step ⟨Nat.succ_pos _, rfl⟩ ih

variable [Finite A]

private lemma detect {S I : Type} [Finite I] (D : Tests S) (f : S → I)
    (hf : ∀ i, D.test (fun x => f x = i)) (p : I → Prop) : D.test (fun x => p (f x)) :=
  D.of_iff (D.any fun i => D.conj (hf i) (D.const (p i))) fun _ => by simp

private lemma suffix_test {D : Tests (Point A)} (u : Modal D forward)
    (atom : ∀ a, D.test (fun x => x.1 x.2 = a)) (r : ℕ) (t : Shape A r) :
    D.test (fun x => suffix x.1 r x.2 = t) := by
  induction r with
  | zero =>
    change Unit at t
    cases t
    exact D.of_iff D.top fun x => iff_of_true trivial rfl
  | succ r ih =>
    change Shape A r × Set (Shape A r × A × Shape A r) at t
    obtain ⟨prev, cuts⟩ := t
    have hf (m : Image A r) : D.test (fun x => code r [x.1 x.2] = m) :=
      detect D (fun x => x.1 x.2) atom (fun a => code r [a] = m)
    have det : Relator.RightUnique (forward (A := A)) := fun _ _ _ h k => Eq.trans h (Eq.symm k)
    have member (t : Shape A r × A × Shape A r) :
        D.test (fun x => t ∈ (suffix x.1 (r + 1) x.2).2) := by
      obtain ⟨p, a, q⟩ := t
      have goal := D.conj (atom a) (u.next (ih q))
      apply D.of_iff (D.any fun m : Image A r => D.conj (D.const (m.val = p))
        (search_test (image_aperiodic A r) det u hf m goal))
      rintro ⟨w, i⟩
      constructor
      · rintro ⟨m, hm, y, path, ha, z, hz, hq⟩
        obtain ⟨j, hj, rfl, rfl⟩ := (forward_walk r w i m y).mp path
        obtain rfl : z = (w, j + 1) := hz
        exact ⟨j, hj, hm, ha, hq⟩
      · rintro ⟨j, hj, hp, ha, hq⟩
        exact ⟨code r (w.extract i j), hp, (w, j), (forward_walk r w i _ _).mpr ⟨j, hj, rfl, rfl⟩,
          ha, (w, j + 1), rfl, hq⟩
    have same (t : Shape A r × A × Shape A r) :
        D.test (fun x => t ∈ (suffix x.1 (r + 1) x.2).2 ↔ t ∈ cuts) := by
      by_cases ht : t ∈ cuts
      · simpa only [ht, iff_true] using member t
      · simpa only [ht, iff_false] using D.neg (member t)
    apply D.of_iff (D.conj (ih prev) (D.every same))
    intro x
    rw [← Set.ext_iff]
    exact ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

private lemma prefix_test (r : ℕ) (t : Shape A r) :
    (twoWay A).test (fun x => profile r (x.1.take x.2) = t) := by
  have : Finite (Image A r)ᵐᵒᵖ := Finite.of_equiv (Image A r) opEquiv
  have ap : Language.IsAperiodic (Image A r)ᵐᵒᵖ := by
    intro a
    obtain ⟨n, hn⟩ := image_aperiodic A r a.unop
    exact ⟨n, by simpa only [op_pow, op_unop] using congrArg op hn⟩
  have det : Relator.RightUnique (backward (A := A)) := fun _ _ _ h k => h.2.trans k.2.symm
  have hz : (twoWay A).test (fun x => x.2 = 0) := by
    refine ⟨.neg (.prev .top), fun w i => ?_⟩
    simp [holds]
  have prev (a : A) : (twoWay A).test (fun x => x.1 (x.2 - 1) = a) := by
    have ha : (twoWay A).test (fun x => x.1 x.2 = a) := ⟨.atom a, fun _ _ => Iff.rfl⟩
    apply (twoWay A).of_iff ((twoWay A).disj ((twoWay A).conj hz ha) (twoWay_backward.next ha))
    rintro ⟨w, _ | i⟩ <;> simp [Next, backward]
  have hf (m : (Image A r)ᵐᵒᵖ) : (twoWay A).test (fun x => op (code r [x.1 (x.2 - 1)]) = m) :=
    detect (twoWay A) _ prev (fun a => op (code r [a]) = m)
  have full (m : Image A r) : (twoWay A).test (fun x => code r (x.1.take x.2) = m) :=
    (twoWay A).of_iff (search_test ap det twoWay_backward hf (op m) hz)
      fun x => backward_walk r x.1 x.2 m
  exact detect (twoWay A) _ full (fun m => m.val = t)

private lemma assemble (φ : (orderWordLanguage A).Formula (Fin 1)) :
    ∃ r, ∀ (D : Tests (Point A)), Modal D forward → (∀ a, D.test (fun x => x.1 x.2 = a)) →
      ∀ L : Point A → Shape A r, (∀ t, D.test (fun x => L x = t)) →
        ∃ P, D.test P ∧ ∀ w i, L (w, i) = profile r (w.take i) → (At φ w i ↔ P (w, i)) := by
  obtain ⟨r, inv⟩ := pointed φ
  refine ⟨r, fun D u atom L hl => ?_⟩
  let key (x : Point A) := (L x, x.1 x.2, suffix x.1 r (x.2 + 1))
  have test (t : Shape A r × A × Shape A r) : D.test (fun x => key x = t) := by
    obtain ⟨p, a, q⟩ := t
    apply D.of_iff (D.conj (hl p) (D.conj (atom a) (u.next (suffix_test u atom r q))))
    intro x
    simp [key, Next, forward]
  let wins (t : Shape A r × A × Shape A r) := ∃ (v : ωSequence A) (j : ℕ),
    profile r (v.take j) = t.1 ∧ v j = t.2.1 ∧ suffix v r (j + 1) = t.2.2 ∧ At φ v j
  refine ⟨_, detect D key test wins, fun w i e => ?_⟩
  constructor
  · exact fun h => ⟨w, i, e.symm, rfl, rfl, h⟩
  · rintro ⟨v, j, hp, ha, hq, h⟩
    exact (inv v w j i (hp.trans e) ha hq).mp h

/-- Over a finite alphabet, the compositional translation `toFO` of any future LTL formula
with any atom valuation agrees with it at every position of every infinite word. Conversely,
each order formula with one free position variable has a single equivalent temporal formula
with past and future at all positions, and a single future-only LTL formula at position zero.
The converse formulas use equality with a letter as their atomic tests. -/
public theorem ltl_fo_order_equivalence (A : Type) [Finite A] :
    (∀ (B : Type) (valuation : A → B → Prop) (φ : Formula B) (w : ωSequence A) (k : ℕ),
      SatisfiesAt valuation w k φ ↔
        @FirstOrder.Language.Formula.Realize _ ℕ (omegaWordStructure w) _ (toFO valuation φ)
          (fun _ => k)) ∧
    ∀ φ : (orderWordLanguage A).Formula (Fin 1),
      (∃ p : Both A, ∀ w k, At φ w k ↔ holds w p k) ∧
      ∃ p : Formula A, ∀ w, At φ w 0 ↔ Satisfies (fun x a => x = a) w p := by
  refine ⟨fun _ => satisfiesAt_iff_realize_toFO, fun φ => ?_⟩
  obtain ⟨r, make⟩ := assemble φ
  constructor
  · obtain ⟨_, ⟨p, hp⟩, h⟩ := make (twoWay A) twoWay_forward
      (fun a => ⟨.atom a, fun _ _ => Iff.rfl⟩) _ (prefix_test r)
    exact ⟨p, fun w k => (h w k rfl).trans (hp w k)⟩
  · obtain ⟨_, ⟨p, hp⟩, h⟩ := make (future A) future_modal
      (fun a => ⟨.atom a, fun _ _ => satisfiesAt_atom.symm⟩)
      (fun _ => profile r []) (fun _ => (future A).const _)
    exact ⟨p, fun w => (h w 0 rfl).trans (hp w 0)⟩

end Cslib.LTL.Word.Kamp
