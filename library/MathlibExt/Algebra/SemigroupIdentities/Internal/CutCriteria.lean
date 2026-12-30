/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Criteria
public import MathlibExt.Algebra.SemigroupIdentities.Internal.CutsBasis
public import MathlibExt.Algebra.SemigroupIdentities.Internal.LocalBasis

/-!
# The criterion for semigroups whose identities respect cuts

The Boolean version, for multiplication tables, of the hypotheses of the theorem on identities that
respect cuts, with its proof of soundness. Subsets of the semigroup are given by the bits of a
number.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S : Type} [Semigroup S]

-- The digit of `w` at the place `i` in base `64`.
def fld (w i : ℕ) : ℕ := Nat.land (Nat.shiftRight w (Nat.mul 6 i)) 63

-- Whether the set given by the bits of `P` contains `f a p` and `f a q` for each of its elements
-- `a` with `1 ≤ a ≤ n`.
def closedB (f : ℕ → ℕ → ℕ) (n P p q : ℕ) : Bool :=
  allN (fun a => !P.testBit a || P.testBit (f a p) && P.testBit (f a q)) n

-- Whether no number `a` with `1 ≤ a ≤ n` lies in both of the sets given by the bits of `P` and of
-- `Q`.
def disjB (n P Q : ℕ) : Bool := allN (fun a => !(P.testBit a && Q.testBit a)) n

-- Whether `p`, `q` and the sets given by the bits of `P` and `Q` meet the conditions of
-- `DetectsFirst` for the table `f` on the numbers `1, …, n`.
def firstB (f : ℕ → ℕ → ℕ) (n p q P Q : ℕ) : Bool :=
  inRange n p && inRange n q && P.testBit p && Q.testBit q && disjB n P Q &&
    closedB f n P p q && closedB f n Q p q

-- Whether `e`, `p`, `q` and the sets given by the bits of `P` and `Q` meet the conditions of
-- `DetectsFirstAfter` for the table `f` on the numbers `1, …, n`.
def firstAfterB (f : ℕ → ℕ → ℕ) (n e p q P Q : ℕ) : Bool :=
  inRange n e && inRange n p && inRange n q && Nat.beq (f e e) e && P.testBit (f e p) &&
    Q.testBit (f e q) && disjB n P Q && closedB f n P p q && closedB f n Q p q

-- Whether `e`, `g` and the set given by the bits of `I` meet the conditions of `DetectsCuts` for
-- the table `f` on the numbers `1, …, n`.
def cutsB (f : ℕ → ℕ → ℕ) (n e g I : ℕ) : Bool :=
  inRange n e && inRange n g && Nat.beq (f e e) e && Nat.beq (f g g) g && I.testBit (f g e) &&
    !I.testBit (f e g) && allN (fun i => !I.testBit i || I.testBit (f e i) &&
      I.testBit (f i e) && I.testBit (f g i) && I.testBit (f i g)) n

-- Whether `e`, `g`, `a` and the set given by the bits of `I` meet the conditions of
-- `DetectsLetters` for the table `f` on the numbers `1, …, n`.
def lettersB (f : ℕ → ℕ → ℕ) (n e g a I : ℕ) : Bool :=
  inRange n e && inRange n g && inRange n a && Nat.beq (f e e) e && Nat.beq (f g g) g &&
    Nat.beq (f e a) a && Nat.beq (f a g) a && !I.testBit a && I.testBit (f e g) &&
    I.testBit (f g e) && I.testBit (f g a) && I.testBit (f a e) && I.testBit (f a a) &&
    allN (fun i => !I.testBit i || I.testBit (f e i) && I.testBit (f i e) &&
      I.testBit (f g i) && I.testBit (f i g) && I.testBit (f a i) && I.testBit (f i a)) n

-- Whether the table `f` of order `n` satisfies the laws in `LinkLaws (β = true) 6`, the last of
-- which is tested only if `β` is true.
def linkB (f : ℕ → ℕ → ℕ) (n : ℕ) (β : Bool) : Bool :=
  allN (fun x => Nat.beq (mm f (pw f x 6) (pw f x 6)) (pw f x 6)) n &&
    allN (fun x => all0 (fun y => all0 (fun z => Nat.beq (mm f (mm f (mm f x y) z) x)
      (mm f (mm f (mm f (mm f x y) (pw f x 6)) z) x)) n) n) n &&
    allN (fun g => all0 (fun c => allN (fun x => all0 (fun d =>
      Nat.beq (mm f (mm f (mm f (mm f g c) (pw f x 6)) d) g)
        (mm f (mm f (mm f (mm f (mm f g c) (pw f x 6)) d) g) (pw f x 6))) n) n) n) n &&
    (!β || allN (fun x => allN (fun y => all0 (fun d =>
      Nat.beq (mm f (mm f (mm f (pw f x 6) y) d) y)
        (mm f (mm f (mm f (mm f (pw f x 6) y) d) y) (pw f x 6))) n) n) n)

-- Whether `e` is a unit for `a` in the table `f`, that is, `e a = a` and `a e = a`.
def unitB (f : ℕ → ℕ → ℕ) (e a : ℕ) : Bool := Nat.beq (f e a) a && Nat.beq (f a e) a

-- Whether `y c s d y = y c s s ^ 6 d y` holds in the table `f` for `y, s = 1, …, n` and
-- `c, d = 0, …, n`, or `j ≥ 1` and for each `k` with `2 ≤ k ≤ K` some `a` with an idempotent unit
-- `e` has `a ^ k ≠ a`.
def singleB (f : ℕ → ℕ → ℕ) (n K j : ℕ) : Bool :=
  allN (fun y => all0 (fun c => allN (fun s => all0 (fun d =>
      Nat.beq (mm f (mm f (mm f (mm f y c) s) d) y)
        (mm f (mm f (mm f (mm f (mm f y c) s) (pw f s 6)) d) y)) n) n) n) n ||
    Nat.ble 1 j && allN (fun k => Nat.beq k 1 || !allN (fun e => !Nat.beq (f e e) e ||
      allN (fun a => !unitB f e a || Nat.beq (pw f a k) a) n) n) K

-- In the table `f` of order `n`: whether all local monoids are commutative if `t = 0`; and if
-- `t ≠ 0`, whether all local monoids satisfy `a b a = a a b` and one of them contains `s`, `b` with
-- `s ^ k b ≠ b` for `1 ≤ k ≤ K`.
def localB (f : ℕ → ℕ → ℕ) (n K t : ℕ) : Bool :=
  bif Nat.beq t 0 then
    allN (fun e => !Nat.beq (f e e) e || allN (fun a => !unitB f e a ||
      allN (fun b => !unitB f e b || Nat.beq (f a b) (f b a)) n) n) n
  else
    allN (fun e => !Nat.beq (f e e) e || allN (fun a => !unitB f e a ||
      allN (fun b => !unitB f e b || Nat.beq (f (f a b) a) (f (f a a) b)) n) n) n &&
    anyN (fun e => Nat.beq (f e e) e && anyN (fun s => unitB f e s && anyN (fun b =>
      unitB f e b && allN (fun k => !Nat.beq (mm f (pw f s k) b) b) K) n) n) n

-- Whether `j < K`, the table `f` of order `n` satisfies `x ^ (K + 1) = x ^ (j + 1)` for all `x`,
-- and it passes the tests `linkB`, `singleB` and `localB` and the tests for the other conditions of
-- `CutLaws (β = true) 6`. The digits of `u`, `v` and `w` in base `64` give the witnesses and select
-- which alternative of a condition is tested.
def cutB (f : ℕ → ℕ → ℕ) (n : ℕ) (β : Bool) (K j u v w : ℕ) : Bool :=
  Nat.blt j K && powB f n K j && linkB f n β && singleB f n K j &&
    (bif Nat.beq u 0 then
      allN (fun p => allN (fun x => allN (fun y => all0 (fun c => all0 (fun d =>
        Nat.beq (mm f (mm f (mm f (mm f (mm f p y) c) (pw f x 6)) d) y)
          (mm f (mm f (mm f (mm f (mm f (mm f p (pw f x 6)) y) c) (pw f x 6)) d) y)) n) n) n) n) n
    else firstAfterB f n (fld u 0) (fld u 1) (fld u 2) (fld u 3) (fld u 4)) &&
    (bif Nat.beq v 0 then
      allN (fun x => allN (fun y => all0 (fun c => all0 (fun d =>
        Nat.beq (mm f (mm f (mm f (mm f y c) (pw f x 6)) d) y)
          (mm f (mm f (mm f (mm f (mm f (pw f x 6) y) c) (pw f x 6)) d) y)) n) n) n) n
    else firstB f n (fld v 0) (fld v 1) (fld v 2) (fld v 3)) &&
    (bif Nat.beq (fld w 0) 0 then cutsB f n (fld w 1) (fld w 2) (fld w 3)
    else β && lettersB f n (fld w 1) (fld w 2) (fld w 3) (fld w 4)) &&
    localB f n K (fld w 5)

section

variable {f : ℕ → ℕ → ℕ} {n : ℕ} {e : ℕ → S}

private theorem exists_numbering (h : Tab f n e) :
    ∃ N : S → ℕ, (∀ s, 1 ≤ N s ∧ N s ≤ n ∧ e (N s) = s) ∧
      (∀ i, 1 ≤ i → i ≤ n → N (e i) = i) ∧ ∀ s t, N (s * t) = f (N s) (N t) := by
  choose N hN using h.surj
  have h1 : ∀ i, 1 ≤ i → i ≤ n → N (e i) = i := fun i hi hi' =>
    h.inj _ _ (hN _).1 (hN _).2.1 hi hi' (hN _).2.2
  refine ⟨N, hN, h1, fun s t => ?_⟩
  obtain ⟨s1, s2, s3⟩ := hN s
  obtain ⟨t1, t2, t3⟩ := hN t
  have h2 : s * t = e (f (N s) (N t)) := by rw [← h.mul _ _ s1 s2 t1 t2, s3, t3]
  rw [h2, h1 _ (h.pos _ _ s1 s2 t1 t2) (h.le _ _ s1 s2 t1 t2)]

private theorem detectsFirst_of_firstB (h : Tab f n e) {p q P Q : ℕ}
    (hB : firstB f n p q P Q = true) : DetectsFirst S := by
  obtain ⟨N, hN, hNe, hNm⟩ := exists_numbering h
  simp only [firstB, disjB, closedB, Bool.and_eq_true_iff, and_assoc, inRange_iff, allN_iff,
    Bool.or_eq_true_iff, Bool.not_iff_not, ← imp_iff_not_or] at hB
  obtain ⟨hp, hp', hq, hq', h1, h2, h3, h4, h5⟩ := hB
  refine ⟨e p, e q, {s | P.testBit (N s) = true}, {s | Q.testBit (N s) = true}, ?_, ?_,
    fun a ha hb => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · change P.testBit (N (e p)) = true
    rwa [hNe p hp hp']
  · change Q.testBit (N (e q)) = true
    rwa [hNe q hq hq']
  · exact h3 (N a) (hN a).1 (hN a).2.1 ⟨ha, hb⟩
  · change P.testBit (N (a * e p)) = true ∧ P.testBit (N (a * e q)) = true
    rw [hNm, hNm, hNe p hp hp', hNe q hq hq']
    exact h4 (N a) (hN a).1 (hN a).2.1 ha
  · change Q.testBit (N (a * e p)) = true ∧ Q.testBit (N (a * e q)) = true
    rw [hNm, hNm, hNe p hp hp', hNe q hq hq']
    exact h5 (N a) (hN a).1 (hN a).2.1 ha

private theorem detectsFirstAfter_of_firstAfterB (h : Tab f n e) {o p q P Q : ℕ}
    (hB : firstAfterB f n o p q P Q = true) : DetectsFirstAfter S := by
  obtain ⟨N, hN, hNe, hNm⟩ := exists_numbering h
  simp only [firstAfterB, disjB, closedB, Bool.and_eq_true_iff, and_assoc, inRange_iff, allN_iff,
    Bool.or_eq_true_iff, Bool.not_iff_not, ← imp_iff_not_or, Nat.beq_eq] at hB
  obtain ⟨ho, ho', hp, hp', hq, hq', h0, h1, h2, h3, h4, h5⟩ := hB
  refine ⟨e o, e p, e q, {s | P.testBit (N s) = true}, {s | Q.testBit (N s) = true},
    (h.idem_iff ho ho').1 h0, ?_, ?_, fun a ha hb => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · change P.testBit (N (e o * e p)) = true
    rwa [hNm, hNe o ho ho', hNe p hp hp']
  · change Q.testBit (N (e o * e q)) = true
    rwa [hNm, hNe o ho ho', hNe q hq hq']
  · exact h3 (N a) (hN a).1 (hN a).2.1 ⟨ha, hb⟩
  · change P.testBit (N (a * e p)) = true ∧ P.testBit (N (a * e q)) = true
    rw [hNm, hNm, hNe p hp hp', hNe q hq hq']
    exact h4 (N a) (hN a).1 (hN a).2.1 ha
  · change Q.testBit (N (a * e p)) = true ∧ Q.testBit (N (a * e q)) = true
    rw [hNm, hNm, hNe p hp hp', hNe q hq hq']
    exact h5 (N a) (hN a).1 (hN a).2.1 ha

private theorem detectsCuts_of_cutsB (h : Tab f n e) {o g I : ℕ} (hB : cutsB f n o g I = true) :
    DetectsCuts S := by
  obtain ⟨N, hN, hNe, hNm⟩ := exists_numbering h
  simp only [cutsB, Bool.and_eq_true_iff, and_assoc, inRange_iff, Nat.beq_eq, allN_iff,
    Bool.or_eq_true_iff, Bool.not_iff_not, ← imp_iff_not_or] at hB
  obtain ⟨ho, ho', hg, hg', h1, h2, h3, h5, h4⟩ := hB
  refine ⟨e o, e g, {s | I.testBit (N s) = true}, (h.idem_iff ho ho').1 h1,
    (h.idem_iff hg hg').1 h2, ?_, ?_, fun a ha => ?_⟩
  · change I.testBit (N (e g * e o)) = true
    rwa [hNm, hNe o ho ho', hNe g hg hg']
  · change ¬ I.testBit (N (e o * e g)) = true
    rwa [hNm, hNe o ho ho', hNe g hg hg']
  · change I.testBit (N (e o * a)) = true ∧ I.testBit (N (a * e o)) = true ∧
      I.testBit (N (e g * a)) = true ∧ I.testBit (N (a * e g)) = true
    rw [hNm, hNm, hNm, hNm, hNe o ho ho', hNe g hg hg']
    exact h4 (N a) (hN a).1 (hN a).2.1 ha

private theorem detectsLetters_of_lettersB (h : Tab f n e) {o g a I : ℕ}
    (hB : lettersB f n o g a I = true) : DetectsLetters S := by
  obtain ⟨N, hN, hNe, hNm⟩ := exists_numbering h
  simp only [lettersB, Bool.and_eq_true_iff, and_assoc, inRange_iff, Nat.beq_eq, allN_iff,
    Bool.or_eq_true_iff, Bool.not_iff_not, ← imp_iff_not_or] at hB
  obtain ⟨ho, ho', hg, hg', ha, ha', h1, h2, h3, h4, h6, k1, k2, k3, k4, k5, k6⟩ := hB
  refine ⟨e o, e g, e a, {s | I.testBit (N s) = true}, (h.idem_iff ho ho').1 h1,
    (h.idem_iff hg hg').1 h2, by rw [h.mul _ _ ho ho' ha ha', h3],
    by rw [h.mul _ _ ha ha' hg hg', h4], ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_⟩
  · change ¬ I.testBit (N (e a)) = true
    rwa [hNe a ha ha']
  · change I.testBit (N (e o * e g)) = true
    rwa [hNm, hNe o ho ho', hNe g hg hg']
  · change I.testBit (N (e g * e o)) = true
    rwa [hNm, hNe o ho ho', hNe g hg hg']
  · change I.testBit (N (e g * e a)) = true
    rwa [hNm, hNe a ha ha', hNe g hg hg']
  · change I.testBit (N (e a * e o)) = true
    rwa [hNm, hNe a ha ha', hNe o ho ho']
  · change I.testBit (N (e a * e a)) = true
    rwa [hNm, hNe a ha ha']
  · change I.testBit (N (e o * i)) = true ∧ I.testBit (N (i * e o)) = true ∧
      I.testBit (N (e g * i)) = true ∧ I.testBit (N (i * e g)) = true ∧
      I.testBit (N (e a * i)) = true ∧ I.testBit (N (i * e a)) = true
    rw [hNm, hNm, hNm, hNm, hNm, hNm, hNe o ho ho', hNe g hg hg', hNe a ha ha']
    exact k6 (N i) (hN i).1 (hN i).2.1 hi

private theorem linkLaws_of_linkB (h : Tab f n e) {β : Bool} (hB : linkB f n β = true) :
    LinkLaws (β = true) 6 S := by
  simp only [linkB, Bool.and_eq_true_iff, and_assoc, allN_iff, all0_iff, Nat.beq_eq] at hB
  obtain ⟨h1, h2, h3, h4⟩ := hB
  refine ⟨by omega, fun x => ?_, fun x y z => ?_, fun g x c d => ?_, fun hβ x y d => ?_⟩
  · obtain ⟨i, hi, hi', rfl⟩ := h.surj x
    have h5 := congrArg (num e) (h1 i hi hi')
    simp only [h.num_mm, h.num_pw, h.pw_le, hi', num_of_pos e hi] at h5
    exact h5
  · obtain ⟨i, hi, hi', rfl⟩ := h.surj x
    obtain ⟨j, hj, rfl⟩ := h.exists_num' y
    obtain ⟨k, hk, rfl⟩ := h.exists_num' z
    have h5 := congrArg (num e) (h2 i hi hi' j hj k hk)
    simp (maxDischargeDepth := 9) only [h.num_mm, h.num_pw, h.pw_le, h.mm_le, hi', hj, hk,
      num_of_pos e hi] at h5
    exact h5
  · obtain ⟨i, hi, hi', rfl⟩ := h.surj x
    obtain ⟨m, hm, hm', rfl⟩ := h.surj g
    obtain ⟨j, hj, rfl⟩ := h.exists_num' c
    obtain ⟨k, hk, rfl⟩ := h.exists_num' d
    have h5 := congrArg (num e) (h3 m hm hm' j hj i hi hi' k hk)
    simp (maxDischargeDepth := 9) only [h.num_mm, h.num_pw, h.pw_le, h.mm_le, hi', hm', hj, hk,
      num_of_pos e hi, num_of_pos e hm] at h5
    exact h5
  · obtain ⟨i, hi, hi', rfl⟩ := h.surj x
    obtain ⟨m, hm, hm', rfl⟩ := h.surj y
    obtain ⟨k, hk, rfl⟩ := h.exists_num' d
    rw [hβ, Bool.not_true, Bool.false_or] at h4
    simp only [allN_iff, all0_iff, Nat.beq_eq] at h4
    have h5 := congrArg (num e) (h4 i hi hi' m hm hm' k hk)
    simp (maxDischargeDepth := 9) only [h.num_mm, h.num_pw, h.pw_le, h.mm_le, hi', hm', hk,
      num_of_pos e hi, num_of_pos e hm] at h5
    exact h5

private theorem unitB_iff (h : Tab f n e) {i a : ℕ} (hi : 1 ≤ i) (hi' : i ≤ n) (ha : 1 ≤ a)
    (ha' : a ≤ n) : unitB f i a = true ↔ e i * e a = e a ∧ e a * e i = e a := by
  rw [unitB, Bool.and_eq_true_iff, Nat.beq_eq, Nat.beq_eq, h.mul _ _ hi hi' ha ha',
    h.mul _ _ ha ha' hi hi']
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h.inj _ _ (h.pos _ _ hi hi' ha ha') (h.le _ _ hi hi' ha ha') ha ha' h1,
      h.inj _ _ (h.pos _ _ ha ha' hi hi') (h.le _ _ ha ha' hi hi') ha ha' h2⟩

private theorem fewLetterBased_of_localB [Finite S] (h : Tab f n e) {K t : ℕ}
    (hred : ∀ k, ∃ l, l < K ∧ ∀ s : S, (s : WithOne S) ^ (k + 1) = (s : WithOne S) ^ (l + 1))
    (hB : localB f n K t = true) : FewLetterBased (LocalProd S) := by
  rw [localB] at hB
  cases ht : Nat.beq t 0 with
  | true =>
    rw [ht, Bool.cond_true] at hB
    simp only [allN_iff, Bool.or_eq_true_iff, Bool.not_iff_not, ← imp_iff_not_or,
      Nat.beq_eq] at hB
    refine fewLetterBased_localProd_of_comm fun x a b hx h1 h2 h3 h4 => ?_
    obtain ⟨i, hi, hi', rfl⟩ := h.surj x
    obtain ⟨j, hj, hj', rfl⟩ := h.surj a
    obtain ⟨k, hk, hk', rfl⟩ := h.surj b
    rw [h.mul _ _ hj hj' hk hk', h.mul _ _ hk hk' hj hj', hB i hi hi' ((h.idem_iff hi hi').2 hx) j
      hj hj' ((unitB_iff h hi hi' hj hj').2 ⟨h1, h2⟩) k hk hk'
      ((unitB_iff h hi hi' hk hk').2 ⟨h3, h4⟩)]
  | false =>
    rw [ht, Bool.cond_false, Bool.and_eq_true_iff, anyN_iff] at hB
    obtain ⟨h1, i, hi, hi', h2⟩ := hB
    simp only [allN_iff, Bool.or_eq_true_iff, Bool.not_iff_not, ← imp_iff_not_or,
      Nat.beq_eq] at h1
    simp only [Bool.and_eq_true_iff, anyN_iff, Nat.beq_eq, allN_iff, Bool.not_iff_not] at h2
    refine fewLetterBased_localProd_of_gather (fun x a b hx h3 h4 h5 h6 => ?_) ?_
    · obtain ⟨i, hi, hi', rfl⟩ := h.surj x
      obtain ⟨j, hj, hj', rfl⟩ := h.surj a
      obtain ⟨k, hk, hk', rfl⟩ := h.surj b
      rw [h.mul _ _ hj hj' hk hk', h.mul _ _ hj hj' hj hj',
        h.mul _ _ (h.pos _ _ hj hj' hk hk') (h.le _ _ hj hj' hk hk') hj hj',
        h.mul _ _ (h.pos _ _ hj hj' hj hj') (h.le _ _ hj hj' hj hj') hk hk',
        h1 i hi hi' ((h.idem_iff hi hi').2 hx) j hj hj' ((unitB_iff h hi hi' hj hj').2 ⟨h3, h4⟩) k
          hk hk' ((unitB_iff h hi hi' hk hk').2 ⟨h5, h6⟩)]
    · obtain ⟨h3, s, hs, hs', h4, b, hb, hb', h5, h6⟩ := h2
      obtain ⟨u1, u2⟩ := (unitB_iff h hi hi' hs hs').1 h4
      obtain ⟨u3, u4⟩ := (unitB_iff h hi hi' hb hb').1 h5
      refine ⟨e i, e s, e b, (h.idem_iff hi hi').1 h3, u1, u2, u3, u4, fun k hk => ?_⟩
      obtain ⟨l, hl, hl'⟩ := hred k
      refine h6 (l + 1) (by omega) hl (h.num_inj (h.mm_le (h.pw_le hs' _) hb') hb' ?_)
      rw [h.num_mm (h.pw_le hs' _) hb', h.num_pw hs', num_of_pos e hs, num_of_pos e hb, ← hl']
      exact hk

-- If a multiplication table of a finite semigroup `S` passes the test `cutB`, then `S` has a basis
-- of identities in few letters.
theorem fewLetterBased_of_cutB [Finite S] (h : Tab f n e) {β : Bool} {K j u v w : ℕ}
    (hB : cutB f n β K j u v w = true) : FewLetterBased S := by
  have : Nonempty S := ⟨e 0⟩
  simp only [cutB, Bool.and_eq_true_iff, and_assoc] at hB
  obtain ⟨hj, hp, h1, h2, h3, h4, h5, h6⟩ := hB
  have hred := exists_exponent (Nat.le_of_ble_eq_true hj) (pow_of_powB h hp)
  have hlink := linkLaws_of_linkB h h1
  refine CutLaws.fewLetterBased (β := β = true) (w := 6) ⟨hlink, fun k hk y s c d => ?_, ?_, ?_, ?_⟩
    (fewLetterBased_of_localB h (fun k => by
      obtain ⟨l, hl, -, hl'⟩ := hred k
      exact ⟨l, hl, hl'⟩) h6)
  · rw [singleB, Bool.or_eq_true_iff, Bool.and_eq_true_iff, Nat.ble_eq] at h2
    rcases h2 with h2 | ⟨h2, h7⟩
    · simp only [allN_iff, all0_iff, Nat.beq_eq] at h2
      obtain ⟨i, hi, hi', rfl⟩ := h.surj y
      obtain ⟨m, hm, hm', rfl⟩ := h.surj s
      obtain ⟨j, hj, rfl⟩ := h.exists_num' c
      obtain ⟨k, hk, rfl⟩ := h.exists_num' d
      have h5 := congrArg (num e) (h2 i hi hi' j hj m hm hm' k hk)
      simp (maxDischargeDepth := 9) only [h.num_mm, h.num_pw, h.pw_le, h.mm_le, hi', hm', hj, hk,
        num_of_pos e hi, num_of_pos e hm] at h5
      exact h5
    · exfalso
      obtain ⟨l, hl, hl1, hl'⟩ := hred (k + 1)
      have hl0 : l ≠ 0 := by omega
      have h8 := allN_iff.1 h7 (l + 1) (by omega) hl
      rw [Bool.or_eq_true_iff, Nat.beq_eq, Bool.not_iff_not, allN_iff] at h8
      refine h8.elim (fun h => hl0 (by omega)) fun h8 => h8 fun i hi hi' => ?_
      simp only [Bool.or_eq_true_iff, Bool.not_iff_not, ← imp_iff_not_or, allN_iff, Nat.beq_eq]
      intro hii a ha ha' hu
      obtain ⟨u1, u2⟩ := (unitB_iff h hi hi' ha ha').1 hu
      have h9 := hk (e i) (e a) ((h.idem_iff hi hi').1 hii) u1 u2
      rw [show k + 2 = k + 1 + 1 from rfl, hl'] at h9
      refine h.num_inj (h.pw_le ha' _) ha' ?_
      rw [h.num_pw ha', num_of_pos e ha]
      exact h9
  · rw [Bool.cond_eq_ite] at h3
    split at h3
    · left
      simp only [allN_iff, all0_iff, Nat.beq_eq] at h3
      intro p x y c d
      obtain ⟨l, hl, hl', rfl⟩ := h.surj p
      obtain ⟨i, hi, hi', rfl⟩ := h.surj x
      obtain ⟨m, hm, hm', rfl⟩ := h.surj y
      obtain ⟨j, hj, rfl⟩ := h.exists_num' c
      obtain ⟨k, hk, rfl⟩ := h.exists_num' d
      have h5 := congrArg (num e) (h3 l hl hl' i hi hi' m hm hm' j hj k hk)
      simp (maxDischargeDepth := 9) only [h.num_mm, h.num_pw, h.pw_le, h.mm_le, hi', hm', hl', hj,
        hk, num_of_pos e hi, num_of_pos e hm, num_of_pos e hl] at h5
      exact h5
    · exact Or.inr (detectsFirstAfter_of_firstAfterB h h3)
  · rw [Bool.cond_eq_ite] at h4
    split at h4
    · left
      simp only [allN_iff, all0_iff, Nat.beq_eq] at h4
      intro x y c d
      obtain ⟨i, hi, hi', rfl⟩ := h.surj x
      obtain ⟨m, hm, hm', rfl⟩ := h.surj y
      obtain ⟨j, hj, rfl⟩ := h.exists_num' c
      obtain ⟨k, hk, rfl⟩ := h.exists_num' d
      have h5 := congrArg (num e) (h4 i hi hi' m hm hm' j hj k hk)
      simp (maxDischargeDepth := 9) only [h.num_mm, h.num_pw, h.pw_le, h.mm_le, hi', hm', hj, hk,
        num_of_pos e hi, num_of_pos e hm] at h5
      exact h5
    · exact Or.inr (detectsFirst_of_firstB h h4)
  · rw [Bool.cond_eq_ite] at h5
    split at h5
    · exact Or.inl (detectsCuts_of_cutsB h h5)
    · rw [Bool.and_eq_true_iff] at h5
      exact Or.inr ⟨h5.1, detectsLetters_of_lettersB h h5.2⟩

end

end MathlibExt.Algebra.SemigroupIdentities.Internal
