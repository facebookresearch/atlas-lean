/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Orderability
public import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Data.Finsupp.Lex
import Mathlib.Algebra.Group.End
import Mathlib.Data.List.Shortlex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Ordering a free group by coefficients

Prefix and suffix operators kill adjacent repetitions. This makes each operator
square to zero, so an integral power of one plus the operator is linear in the
exponent. A reduced sequence of syllables has a nonzero coefficient in its top
degree. Lexicographic comparison, shortest indices first, is preserved on both
sides and by increasing permutations of the alphabet.
-/

noncomputable section

namespace MathlibExt.GroupTheory.OrderableWordProblem

variable {I : Type}

private abbrev Series (I : Type) := List I → ℤ

private lemma build (p : FreeGroup I → Prop) (h : p 1)
    (step : ∀ i : I, ∀ n : ℤ, n ≠ 0 → ∀ w, p w → p (FreeGroup.of i ^ n * w))
    (w : FreeGroup I) : p w := by
  classical
  rw [← FreeGroup.mk_toWord (x := w)]
  induction w.toWord with
  | nil => exact h
  | cons a l ih =>
    change p (FreeGroup.mk ([a] ++ l))
    rw [← FreeGroup.mul_mk]
    rcases a with ⟨i, _ | _⟩
    · simpa [FreeGroup.mk_eq_inv_of] using step i (-1) (by decide) _ ih
    · simpa [FreeGroup.mk_eq_of] using step i 1 (by decide) _ ih

private inductive Syllables : FreeGroup I → List I → Prop
  | nil : Syllables 1 []
  | cons {w l} (i : I) (m : ℤ) (hm : m ≠ 0) (hi : l.head? ≠ some i)
      (h : Syllables w l) : Syllables (FreeGroup.of i ^ m * w) (i :: l)

private lemma decompose (w : FreeGroup I) : ∃ l, Syllables w l := by
  refine build (fun g => ∃ l, Syllables g l) ⟨_, .nil⟩ ?_ w
  rintro i n hn g ⟨l, hl⟩
  cases hl with
  | nil => exact ⟨_, .cons i n hn (by simp) .nil⟩
  | cons j m hm hj h =>
    by_cases e : j = i
    · subst j
      rw [← mul_assoc, ← zpow_add]
      by_cases hz : n + m = 0
      · rw [hz, zpow_zero, one_mul]
        exact ⟨_, h⟩
      · exact ⟨_, .cons i _ hz hj h⟩
    · exact ⟨_, .cons i n hn (by simp [e]) (.cons j m hm hj h)⟩

section Operators

variable [DecidableEq I]

private def pre (i : I) (f : Series I) : Series I
  | [] => 0
  | j :: w => if i = j ∧ w.head? ≠ some i then f w else 0

private def post (i : I) (f : Series I) (l : List I) := pre i (fun w => f w.reverse) l.reverse

private lemma square (i : I) (f : Series I) : pre i (pre i f) = 0 := by
  funext w
  cases w with
  | nil => rfl
  | cons a w => cases w <;> simp [pre]; grind

private lemma suffix_eq (i : I) (f : Series I) (l : List I) (j : I) :
    post i f (l ++ [j]) = if i = j ∧ l.reverse.head? ≠ some i then f l else 0 := by
  simp [post, pre]

private lemma ends (i j : I) (f : Series I) : pre i (post j f) = post j (pre i f) := by
  funext w
  cases w with
  | nil => rfl
  | cons a w =>
    induction w using List.reverseRecOn with
    | nil => simp [post, pre]
    | append_singleton l b =>
      rw [pre, ← List.cons_append, suffix_eq, suffix_eq, pre]
      cases l using List.reverseRecOn with
      | nil => simp; split_ifs <;> grind
      | append_singleton l c => cases l <;> simp <;> split_ifs <;> grind

private lemma pre_add (i : I) (f g : Series I) (m : ℤ) :
    pre i (f + m • g) = pre i f + m • pre i g := by
  ext w
  cases w <;> simp [pre]; split_ifs <;> simp

private lemma post_add (i : I) (f g : Series I) (m : ℤ) :
    post i (f + m • g) = post i f + m • post i g := by
  funext w
  exact congrFun (pre_add i (fun t => f t.reverse) (fun t => g t.reverse) m) w.reverse

private lemma compose (i : I) (m n : ℤ) (f : Series I) :
    f + n • pre i f + m • pre i (f + n • pre i f) = f + (m + n) • pre i f := by
  rw [pre_add, square, smul_zero, add_zero, add_smul]
  abel

private def turn (i : I) (m : ℤ) : Equiv.Perm (Series I) where
  toFun f := f + m • pre i f
  invFun f := f + (-m) • pre i f
  left_inv f := by simp only [compose, neg_add_cancel, zero_smul, add_zero]
  right_inv f := by simp only [compose, add_neg_cancel, zero_smul, add_zero]

private lemma power (i : I) (m : ℤ) : turn i 1 ^ m = turn i m := by
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    ext f w
    simp [turn]
  | succ n ih =>
    rw [zpow_add, ih, zpow_one]
    exact Equiv.ext (compose i _ 1)
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, ih, zpow_neg, zpow_one]
    exact Equiv.ext (compose i _ (-1))

private def action : FreeGroup I →* Equiv.Perm (Series I) :=
  FreeGroup.lift (fun i => turn i 1)

private lemma act (i : I) (m : ℤ) (w : FreeGroup I) (f : Series I) :
    action (FreeGroup.of i ^ m * w) f = action w f + m • pre i (action w f) := by
  rw [map_mul, map_zpow, action, FreeGroup.lift_apply_of, power]
  rfl

private def delta : Series I
  | [] => 1
  | _ :: _ => 0

private def coeff (w : FreeGroup I) := action w delta

private lemma left (i : I) (m : ℤ) (w : FreeGroup I) :
    coeff (FreeGroup.of i ^ m * w) = coeff w + m • pre i (coeff w) := act _ _ _ _

private lemma right (i : I) (m : ℤ) (w : FreeGroup I) :
    coeff (w * FreeGroup.of i ^ m) = coeff w + m • post i (coeff w) := by
  induction w using build with
  | h =>
    rw [one_mul, ← mul_one (FreeGroup.of i ^ m), left]
    have he : pre i (coeff 1) = post i (coeff 1) := by
      funext l
      cases l with
      | nil => rfl
      | cons j l =>
        cases l using List.reverseRecOn with
        | nil => simp [post, pre, coeff, delta]
        | append_singleton w a => cases w <;> simp [post, pre, coeff, delta]
    rw [he]
  | step j n hn w ih =>
    rw [mul_assoc, left, ih, left, pre_add, post_add, ends, smul_add, smul_add, smul_comm n m]
    abel

private lemma top {w : FreeGroup I} {l : List I} (h : Syllables w l) :
    coeff w l ≠ 0 ∧ ∀ u : List I, l.length < u.length → coeff w u = 0 := by
  induction h with
  | nil =>
    simp only [coeff, map_one, Equiv.Perm.one_apply]
    exact ⟨one_ne_zero, by rintro (_ | ⟨a, l⟩) hl; · simp at hl
                           rfl⟩
  | @cons w l i m hm hi _ ih =>
    rw [left]
    constructor
    · simp [pre, hi, ih.2 (i :: l) (by simp), hm, ih.1]
    · rintro (_ | ⟨a, t⟩) ht
      · simp at ht
      · simp only [List.length_cons] at ht
        simp [pre, ih.2 (a :: t) (by simp; omega), ih.2 t (by omega)]

private lemma faithful : Function.Injective (coeff (I := I)) := by
  intro a b h
  have e : coeff (b⁻¹ * a) = delta := by
    unfold coeff at *
    rw [map_mul, Equiv.Perm.mul_apply, h, map_inv]
    simp
  obtain ⟨l, hl⟩ := decompose (b⁻¹ * a)
  have ht := (top hl).1
  rw [e] at ht
  have hw (w : FreeGroup I) (v : List I) (hv : Syllables w v) (hc : delta v ≠ 0) : w = 1 := by
    cases hv with
    | nil => rfl
    | cons => exact (hc rfl).elim
  exact inv_mul_eq_one.mp (hw _ _ hl ht) |>.symm

private lemma support (w : FreeGroup I) : (Function.support (coeff w)).Finite := by
  induction w using build with
  | h =>
    apply (Set.finite_singleton []).subset
    rintro (_ | ⟨a, l⟩) h
    · rfl
    · simp [coeff, delta] at h
  | step i n hn w ih =>
    rw [left]
    apply (ih.union (ih.image (List.cons i))).subset
    rintro l hl
    by_cases h : coeff w l = 0
    · right
      cases l with
      | nil => simp [h, pre] at hl
      | cons j l =>
        simp [h, pre] at hl
        grind
    · exact Or.inl h

private lemma relabel (e : Equiv.Perm I) (w : FreeGroup I) (l : List I) :
    coeff (FreeGroup.map e w) (l.map e) = coeff w l := by
  induction w using build generalizing l with
  | h => cases l <;> simp [coeff, delta]
  | step i m hm w ih =>
    rw [map_mul, map_zpow, FreeGroup.map.of, left, left]
    have he : pre (e i) (coeff (FreeGroup.map e w)) (l.map e) = pre i (coeff w) l := by
      cases l with
      | nil => rfl
      | cons j l =>
        rw [List.map_cons, pre, pre, ih]
        cases l <;> simp
    simp only [Pi.add_apply, Pi.smul_apply, ih, he]

end Operators

variable [LinearOrder I]

private def key (l : List I) := toLex (l.length, l)

private def before (f g : Series I) :=
  ∃ l, (∀ t, key t < key l → f t = g t) ∧ f l < g l

private lemma triangular (T : Series I → Series I)
    (hT : ∀ f g l, (∀ t : List I, t.length < l.length → f t = g t) → T f l = T g l)
    (m : ℤ) {f g : Series I} (h : before f g) :
    before (f + m • T f) (g + m • T g) := by
  obtain ⟨l, hl, hfg⟩ := h
  have e (t) (ht : key t ≤ key l) : T f t = T g t :=
    hT f g t fun u hu => hl u (lt_of_lt_of_le (Prod.Lex.toLex_lt_toLex.mpr (.inl hu)) ht)
  refine ⟨l, fun t ht => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, hl t ht, e t ht.le]
  · simp only [Pi.add_apply, Pi.smul_apply, e l le_rfl, add_lt_add_iff_right, hfg]

private lemma both (c : FreeGroup I) {a b : FreeGroup I} (h : before (coeff a) (coeff b)) :
    before (coeff (c * a)) (coeff (c * b)) ∧ before (coeff (a * c)) (coeff (b * c)) := by
  induction c using build generalizing a b with
  | h => simpa using h
  | step i n hn w ih =>
    rw [mul_assoc, mul_assoc, ← mul_assoc a, ← mul_assoc b, left, left]
    constructor
    · refine triangular (pre i) ?_ n (ih h).1
      intro f g l ht
      cases l with
      | nil => rfl
      | cons j t => simp [pre, ht t (by simp)]
    · apply (ih _).2
      rw [right, right]
      refine triangular (post i) ?_ n h
      intro f g l ht
      cases l using List.reverseRecOn with
      | nil => rfl
      | append_singleton t j => rw [suffix_eq, suffix_eq, ht t (by simp)]

private lemma invariant (e : Equiv.Perm I) (he : StrictMono e)
    {a b : FreeGroup I} (h : before (coeff a) (coeff b)) :
    before (coeff (FreeGroup.map e a)) (coeff (FreeGroup.map e b)) := by
  obtain ⟨l, hl, hlt⟩ := h
  refine ⟨l.map e, fun t ht => ?_, by rw [relabel, relabel]; exact hlt⟩
  obtain ⟨u, rfl⟩ : ∃ u, List.map e u = t := ⟨t.map e.symm, by simp⟩
  rw [relabel, relabel]
  apply hl
  simpa only [key, Prod.Lex.toLex_lt_toLex, List.length_map,
    List.map_lt_map_iff e (fun _ _ h => he h)] using ht

/-- For a linearly ordered alphabet, the free group has a bi-invariant linear order
for which every strictly increasing permutation of the alphabet induces a strictly
increasing endomorphism. -/
public theorem ordered_free (I : Type) [LinearOrder I] :
    ∃ o : LinearOrder (FreeGroup I), IsBiInvariantOrder o ∧
      ∀ e : Equiv.Perm I, StrictMono e → ∀ a b,
        o.lt a b → o.lt (FreeGroup.map e a) (FreeGroup.map e b) := by
  let index := LinearOrder.lift' (key (I := I)) (by
    intro u v h
    exact congrArg (fun x => (ofLex x).2) h)
  let _ : LinearOrder (List I) := index
  let f (w : FreeGroup I) := toLex (Finsupp.ofSupportFinite (coeff w) (support w))
  have hf : Function.Injective f := by
    intro a b h
    apply faithful
    exact congrArg (fun z : Lex (List I →₀ ℤ) => ⇑(ofLex z)) h
  let o := LinearOrder.lift' f hf
  have cmp (a b) : o.lt a b ↔ before (coeff a) (coeff b) := Iff.rfl
  refine ⟨o, ?_, fun e he a b h => (cmp _ _).mpr (invariant e he ((cmp _ _).mp h))⟩
  let _ := o
  intro a b h c
  rcases lt_or_eq_of_le h with h | rfl
  · obtain ⟨hl, hr⟩ := both c ((cmp _ _).mp h)
    exact ⟨le_of_lt ((cmp _ _).mpr hl), le_of_lt ((cmp _ _).mpr hr)⟩
  · exact ⟨le_rfl, le_rfl⟩

end MathlibExt.GroupTheory.OrderableWordProblem
