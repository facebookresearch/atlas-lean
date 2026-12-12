/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.Data.List.OfFn

/-!
# Three Wilf-equivalences for signed inversion sequences

This module proves three equivalences exchanging `0̄0̄` and `0̄0`.
The bijection replaces an unbarred repeat of the first barred magnitude by a barred
repeat of the current barred magnitude; the inverse reverses these replacements.
The second equivalence uses the reversed order on magnitudes.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 5.
-/

namespace MetaMathlibExt

namespace SignedInvSeqWilfExchange

private def Compatible {α : Type*} [LinearOrder α] (strict record : Bool)
    (x y : α × Bool) : Prop :=
  (x.2 = true → y.2 = true → x.1 ≤ y.1 ∧ (strict = true → x.1 ≠ y.1)) ∧
  (x.2 = true → y.2 = false → y.1 ≤ x.1 ∧ (strict = false → y.1 ≠ x.1)) ∧
  (x.2 = false → y.2 = true → if record then x.1 ≤ y.1 else x.1 ≠ y.1)

private def Allowed {α : Type*} [LinearOrder α] (strict : Bool) (good : α → Prop)
    (a c : α) (x : α × Bool) : Prop :=
  if x.2 then good x.1 ∧ c ≤ x.1 ∧ (strict = true → c ≠ x.1)
  else x.1 ≤ a ∧ (strict = false → x.1 ≠ a)

private def next {α : Type*} (c : α) (x : α × Bool) : α :=
  if x.2 then x.1 else c

private def Tail {α : Type*} [LinearOrder α] (strict : Bool) (good : α → Prop)
    (a c : α) : List (α × Bool) → Prop
  | [] => True
  | x :: xs => Allowed strict good a c x ∧ Tail strict good a (next c x) xs

private def extra {α : Type*} [LinearOrder α] (record : Bool) (u v : α) : Prop :=
  if record then u ≤ v else u ≠ v

private def Whole {α : Type*} [LinearOrder α] (strict record : Bool) (good : α → Prop) :
    List (α × Bool) → Prop
  | [] => True
  | x :: xs => if x.2 then good x.1 ∧ Tail strict good x.1 x.1 xs
    else Whole strict record (fun v => good v ∧ extra record x.1 v) xs

private def Bounds {α : Type*} (b : ℕ → α → Prop) (i : ℕ) : List (α × Bool) → Prop
  | [] => True
  | x :: xs => b i x.1 ∧ Bounds b (i + 1) xs

private def tag {α : Type*} [LinearOrder α] (strict : Bool) (a c : α) (x : α × Bool) :
    α × Bool :=
  if strict then if x.2 = false ∧ x.1 = a then (c, true) else x
  else if x.2 = true ∧ x.1 = c then (a, false) else x

private def tailMap {α : Type*} [LinearOrder α] (strict : Bool) (a c : α) :
    List (α × Bool) → List (α × Bool)
  | [] => []
  | x :: xs => tag strict a c x :: tailMap strict a (next c x) xs

private def wholeMap {α : Type*} [LinearOrder α] (strict : Bool) :
    List (α × Bool) → List (α × Bool)
  | [] => []
  | x :: xs => x :: (if x.2 then tailMap strict x.1 x.1 xs else wholeMap strict xs)

private theorem next_tag {α : Type*} [LinearOrder α] (strict : Bool) (a c : α)
    (x : α × Bool) : next c (tag strict a c x) = next c x := by
  cases strict <;> cases hx : x.2 <;> simp [tag, next, hx] <;> split <;> simp_all

private theorem tag_allowed {α : Type*} [LinearOrder α] (strict : Bool) (good : α → Prop)
    (a c : α) (x : α × Bool) (hc : good c)
    (h : Allowed strict good a c x) : Allowed (!strict) good a c (tag strict a c x) := by
  cases strict <;> cases hx : x.2 <;> by_cases ha : x.1 = a <;>
    by_cases he : x.1 = c <;> simp_all [Allowed, tag] <;> grind

private theorem tag_inverse {α : Type*} [LinearOrder α] (strict : Bool) (good : α → Prop)
    (a c : α) (x : α × Bool) (h : Allowed strict good a c x) :
    tag (!strict) a c (tag strict a c x) = x := by
  cases strict <;> cases hx : x.2 <;> by_cases ha : x.1 = a <;>
    by_cases he : x.1 = c <;> simp_all [Allowed, tag] <;> grind

private theorem allowed_next {α : Type*} [LinearOrder α] (strict : Bool) (good : α → Prop)
    (a c : α) (x : α × Bool) (hac : a ≤ c) (hc : good c)
    (h : Allowed strict good a c x) : a ≤ next c x ∧ good (next c x) := by
  cases hx : x.2 <;> simp_all [Allowed, next]; grind

private theorem tail_map_valid {α : Type*} [LinearOrder α] (strict : Bool) (good : α → Prop)
    (a c : α) (xs : List (α × Bool)) (hac : a ≤ c) (hc : good c)
    (h : Tail strict good a c xs) : Tail (!strict) good a c (tailMap strict a c xs) := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := h
    obtain ⟨han, hn⟩ := allowed_next strict good a c x hac hc hx
    exact ⟨tag_allowed strict good a c x hc hx,
      next_tag strict a c x ▸ ih (next c x) han hn hxs⟩

private theorem tail_map_inverse {α : Type*} [LinearOrder α] (strict : Bool) (good : α → Prop)
    (a c : α) (xs : List (α × Bool)) (h : Tail strict good a c xs) :
    tailMap (!strict) a c (tailMap strict a c xs) = xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := h
    simp only [tailMap, next_tag, tag_inverse strict good a c x hx, ih _ hxs]

private theorem whole_map_valid {α : Type*} [LinearOrder α] (strict record : Bool)
    (good : α → Prop) (xs : List (α × Bool)) (h : Whole strict record good xs) :
    Whole (!strict) record good (wholeMap strict xs) := by
  induction xs generalizing good with
  | nil => trivial
  | cons x xs ih =>
    cases hx : x.2 <;> simp only [Whole, wholeMap, hx, Bool.false_eq_true,
      ↓reduceIte] at h ⊢
    · exact ih _ h
    · exact ⟨h.1, tail_map_valid strict good x.1 x.1 xs le_rfl h.1 h.2⟩

private theorem whole_map_inverse {α : Type*} [LinearOrder α] (strict record : Bool)
    (good : α → Prop) (xs : List (α × Bool)) (h : Whole strict record good xs) :
    wholeMap (!strict) (wholeMap strict xs) = xs := by
  induction xs generalizing good with
  | nil => rfl
  | cons x xs ih =>
    cases hx : x.2 <;> simp only [Whole, wholeMap, hx, Bool.false_eq_true,
      ↓reduceIte] at h ⊢
    · exact congrArg (List.cons x) (ih _ h)
    · exact congrArg (List.cons x) (tail_map_inverse strict good x.1 x.1 xs h.2)

private theorem tail_map_length {α : Type*} [LinearOrder α] (strict : Bool) (a c : α)
    (xs : List (α × Bool)) : (tailMap strict a c xs).length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp only [tailMap, List.length_cons, ih]

private theorem whole_map_length {α : Type*} [LinearOrder α] (strict : Bool)
    (xs : List (α × Bool)) : (wholeMap strict xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [wholeMap, List.length_cons]
    split <;> simp_all only [tail_map_length]

private theorem tag_bound {α : Type*} [LinearOrder α] (strict : Bool) (a c : α)
    (x : α × Bool) (b : α → Prop) (ha : b a) (hc : b c) (hx : b x.1) :
    b (tag strict a c x).1 := by
  unfold tag
  split <;> split <;> simp_all

private theorem tail_map_bounds {α : Type*} [LinearOrder α] (strict : Bool) (a c : α)
    (xs : List (α × Bool)) (b : ℕ → α → Prop)
    (mono : ∀ i j v, i ≤ j → b i v → b j v) (i : ℕ)
    (ha : b i a) (hc : b i c) (h : Bounds b i xs) :
    Bounds b i (tailMap strict a c xs) := by
  induction xs generalizing i c with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := h
    refine ⟨tag_bound strict a c x (b i) ha hc hx, ih _ _ ?_ ?_ hxs⟩
    · exact mono i (i + 1) a (Nat.le_succ i) ha
    · cases hb : x.2 <;> simp only [next, hb, Bool.false_eq_true, ↓reduceIte]
      · exact mono i (i + 1) c (Nat.le_succ i) hc
      · exact mono i (i + 1) x.1 (Nat.le_succ i) hx

private theorem whole_map_bounds {α : Type*} [LinearOrder α] (strict : Bool)
    (xs : List (α × Bool)) (b : ℕ → α → Prop)
    (mono : ∀ i j v, i ≤ j → b i v → b j v) (i : ℕ) (h : Bounds b i xs) :
    Bounds b i (wholeMap strict xs) := by
  induction xs generalizing i with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := h
    refine ⟨hx, ?_⟩
    split
    · have hn := mono i (i + 1) x.1 (Nat.le_succ i) hx
      exact tail_map_bounds strict x.1 x.1 xs b mono (i + 1) hn hn hxs
    · exact ih _ hxs

private theorem tail_all {α : Type*} [LinearOrder α] (strict : Bool) (good : α → Prop)
    (a c : α) (xs : List (α × Bool)) (hac : a ≤ c) (h : Tail strict good a c xs) :
    ∀ x ∈ xs, Allowed strict good a c x := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := h
    have hn : a ≤ next c x := by
      cases hb : x.2 <;> simp_all [next, Allowed]; grind
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · have hh := ih (next c x) hn ht y hy
      cases hb : x.2 <;> cases hd : y.2 <;> simp_all [Allowed, next]; grind

private theorem tail_pairwise {α : Type*} [LinearOrder α] (strict record : Bool)
    (good : α → Prop) (a c : α) (xs : List (α × Bool)) (hac : a ≤ c)
    (h : Tail strict good a c xs) : xs.Pairwise (Compatible strict record) := by
  induction xs generalizing c with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := h
    have hn : a ≤ next c x := by
      cases hb : x.2 <;> simp_all [next, Allowed]; grind
    refine List.pairwise_cons.mpr ⟨?_, ih _ hn ht⟩
    intro y hy
    have hh := tail_all strict good a (next c x) xs hn ht y hy
    cases strict <;> cases record <;> cases hb : x.2 <;> cases hd : y.2 <;>
      simp_all [Allowed, next, Compatible] <;> grind

private theorem tail_of_pairwise {α : Type*} [LinearOrder α] (strict record : Bool)
    (good : α → Prop) (a c : α) (xs : List (α × Bool))
    (ha : ∀ x ∈ xs, Allowed strict good a c x)
    (hp : xs.Pairwise (Compatible strict record)) : Tail strict good a c xs := by
  induction xs generalizing c with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hxy, hp⟩ := List.pairwise_cons.mp hp
    refine ⟨ha x (List.mem_cons_self), ih (next c x) ?_ hp⟩
    intro y hy
    have hh := ha y (List.mem_cons_of_mem x hy)
    have hxy := hxy y hy
    cases hb : x.2 <;> cases hd : y.2 <;> simp_all [Allowed, next, Compatible]

private theorem tail_iff {α : Type*} [LinearOrder α] (strict record : Bool)
    (good : α → Prop) (a c : α) (xs : List (α × Bool)) (hac : a ≤ c) :
    Tail strict good a c xs ↔
      (∀ x ∈ xs, Allowed strict good a c x) ∧ xs.Pairwise (Compatible strict record) :=
  ⟨fun h => ⟨tail_all strict good a c xs hac h,
    tail_pairwise strict record good a c xs hac h⟩,
    fun h => tail_of_pairwise strict record good a c xs h.1 h.2⟩

private theorem whole_iff {α : Type*} [LinearOrder α] (strict record : Bool)
    (good : α → Prop) (xs : List (α × Bool)) :
    Whole strict record good xs ↔
      (∀ x ∈ xs, x.2 = true → good x.1) ∧ xs.Pairwise (Compatible strict record) := by
  induction xs generalizing good with
  | nil => simp [Whole]
  | cons x xs ih =>
    cases hb : x.2
    · simp only [Whole, hb, Bool.false_eq_true, ↓reduceIte, ih, List.pairwise_cons]
      constructor
      · rintro ⟨hg, hp⟩
        refine ⟨?_, ?_, hp⟩
        · intro y hy hyb
          rcases List.mem_cons.mp hy with rfl | hy
          · simp_all
          · exact (hg y hy hyb).1
        · intro y hy
          have hh := hg y hy
          cases hd : y.2 <;> simp_all [Compatible, extra]
      · rintro ⟨hg, hxy, hp⟩
        refine ⟨?_, hp⟩
        intro y hy hyb
        exact ⟨hg y (List.mem_cons_of_mem x hy) hyb, by
          have hh := hxy y hy
          simpa [Compatible, extra, hb, hyb] using hh⟩
    · simp only [Whole, hb, ↓reduceIte, List.pairwise_cons]
      rw [tail_iff strict record good x.1 x.1 xs le_rfl]
      constructor
      · rintro ⟨hx, ha, hp⟩
        refine ⟨?_, ?_, hp⟩
        · intro y hy hyb
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hx
          · have hh := ha y hy
            simp only [Allowed, hyb, ↓reduceIte] at hh
            exact hh.1
        · intro y hy
          have hh := ha y hy
          cases hd : y.2 <;> simp_all [Compatible, Allowed]
      · rintro ⟨hg, hxy, hp⟩
        refine ⟨hg x List.mem_cons_self hb, ?_, hp⟩
        intro y hy
        have hh := hxy y hy
        have hygood := hg y (List.mem_cons_of_mem x hy)
        cases hd : y.2 <;> simp_all [Compatible, Allowed]

private theorem bounds_ofFn {α : Type*} (b : ℕ → α → Prop) (i n : ℕ)
    (e : Fin n → α × Bool) : Bounds b i (List.ofFn e) ↔ ∀ j, b (i + j.val) (e j).1 := by
  induction n generalizing i with
  | zero => simp [Bounds]
  | succ n ih =>
    simp [List.ofFn_succ, Bounds, ih, Fin.forall_fin_succ, Nat.add_left_comm, Nat.add_comm]

private def listEquiv {α : Type*} [LinearOrder α] (record : Bool) (n : ℕ)
    (b : ℕ → α → Prop) (mono : ∀ i j v, i ≤ j → b i v → b j v) :
    {xs : List (α × Bool) // xs.length = n ∧ Bounds b 0 xs ∧
      Whole true record (fun _ => True) xs} ≃
      {xs : List (α × Bool) // xs.length = n ∧ Bounds b 0 xs ∧
        Whole false record (fun _ => True) xs} where
  toFun xs := ⟨wholeMap true xs.val, (whole_map_length true xs.val).trans xs.property.1,
    whole_map_bounds true xs.val b mono 0 xs.property.2.1,
    whole_map_valid true record (fun _ => True) xs.val xs.property.2.2⟩
  invFun xs := ⟨wholeMap false xs.val, (whole_map_length false xs.val).trans xs.property.1,
    whole_map_bounds false xs.val b mono 0 xs.property.2.1,
    whole_map_valid false record (fun _ => True) xs.val xs.property.2.2⟩
  left_inv xs := Subtype.ext (whole_map_inverse true record (fun _ => True) xs.val xs.property.2.2)
  right_inv xs :=
    Subtype.ext (whole_map_inverse false record (fun _ => True) xs.val xs.property.2.2)

private def wordEquiv {α : Type*} [LinearOrder α] (strict record : Bool) (n : ℕ)
    (b : ℕ → α → Prop) :
    {e : Fin n → α × Bool // (∀ i, b i.val (e i).1) ∧
      ∀ i j, i < j → Compatible strict record (e i) (e j)} ≃
      {xs : List (α × Bool) // xs.length = n ∧ Bounds b 0 xs ∧
        Whole strict record (fun _ => True) xs} where
  toFun e := ⟨List.ofFn e.val, List.length_ofFn,
    (bounds_ofFn b 0 n e.val).mpr (by simpa using e.property.1),
    (whole_iff strict record (fun _ => True) _).mpr ⟨by simp,
      List.pairwise_ofFn.mpr (fun _ _ h => e.property.2 _ _ h)⟩⟩
  invFun xs := by
    let e := fun i : Fin n => xs.val.get (Fin.cast xs.property.1.symm i)
    have he : List.ofFn e = xs.val := by
      rcases xs with ⟨xs, hlen, hb, hw⟩
      subst n
      exact List.ofFn_get xs
    refine ⟨e, ?_, ?_⟩
    · have h := (bounds_ofFn b 0 n e).mp (he.symm ▸ xs.property.2.1)
      simpa only [Nat.zero_add] using h
    · have hp := ((whole_iff strict record (fun _ => True) xs.val).mp xs.property.2.2).2
      have h := List.pairwise_ofFn.mp (he.symm ▸ hp)
      exact fun i j hij => h hij
  left_inv e := by
    apply Subtype.ext
    funext i
    change (List.ofFn e.val).get (Fin.cast List.length_ofFn.symm i) = e.val i
    simp
  right_inv xs := by
    apply Subtype.ext
    change List.ofFn (fun i : Fin n => xs.val.get (Fin.cast xs.property.1.symm i)) = xs.val
    rcases xs with ⟨xs, hlen, hb, hw⟩
    subst n
    exact List.ofFn_get xs

private inductive Family
  | first
  | second
  | third

private abbrev patterns (family : Family) (strict : Bool) : Finset SignedPattern2 :=
  match family with
  | .first => {⟨.gt, true, true⟩, ⟨.eq, true, strict⟩, ⟨.lt, true, false⟩, ⟨.eq, false, true⟩}
  | .second => {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, strict⟩, ⟨.eq, false, true⟩}
  | .third => {⟨.gt, true, true⟩, ⟨.eq, true, strict⟩, ⟨.lt, true, false⟩, ⟨.gt, false, true⟩}

private abbrev magnitudeOrder : Family → LinearOrder ℕ
  | .second => OrderDual.instLinearOrder ℕ
  | _ => inferInstance

private def record : Family → Bool
  | .third => true
  | _ => false

private theorem compatible_decreasing (strict : Bool) (x y : ℕ × Bool) :
    @Compatible ℕ (OrderDual.instLinearOrder ℕ) strict false x y ↔
      (x.2 = true → y.2 = true → y.1 ≤ x.1 ∧ (strict = true → x.1 ≠ y.1)) ∧
      (x.2 = true → y.2 = false → x.1 ≤ y.1 ∧ (strict = false → y.1 ≠ x.1)) ∧
      (x.2 = false → y.2 = true → x.1 ≠ y.1) := Iff.rfl

private theorem avoids_iff (family : Family) (strict : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) :
    (∀ p ∈ patterns family strict, ¬ SignedInvSeqContains e p) ↔
      ∀ i j, i < j → @Compatible ℕ (magnitudeOrder family) strict (record family) (e i) (e j) := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ patterns family strict ↔
        @Compatible ℕ (magnitudeOrder family) strict (record family) (e i) (e j) := by
    cases family <;> cases strict <;> cases hi : (e i).2 <;> cases hj : (e j).2 <;>
      simp only [record] <;> (try rw [compatible_decreasing]) <;>
      simp [patterns, Compatible, hi, hj, SignedPattern2.mk.injEq,
        compare_lt_iff_lt, compare_gt_iff_gt] <;> omega
  constructor
  · intro h i j hij
    exact (pair i j).mp fun hm => h _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h p hm ⟨i, j, hij, ho, hs, ht⟩
    apply (pair i j).mpr (h i j hij)
    simpa only [ho, hs, ht] using hm

private theorem count_eq (family : Family) :
    signedInvAvoidCount (patterns family true) = signedInvAvoidCount (patterns family false) := by
  funext n
  let b := fun i v : ℕ => Nat.le v i
  have mono : ∀ i j v, i ≤ j → b i v → b j v := fun _ _ _ hij hv => Nat.le_trans hv hij
  let coding (strict : Bool) :=
    (Equiv.subtypeEquiv (Equiv.refl (Fin n → ℕ × Bool))
      (fun e => and_congr Iff.rfl (avoids_iff family strict e))).trans
      (@wordEquiv ℕ (magnitudeOrder family) strict (record family) n b)
  exact Nat.card_congr ((coding true).trans
    ((@listEquiv ℕ (magnitudeOrder family) (record family) n b mono).trans (coding false).symm))

end SignedInvSeqWilfExchange

@[expose] public section

open SignedInvSeqWilfExchange in
/-- **Mansour–Safadi Theorem 5.** Write $\bar{I}_n(B)$ for the set of signed inversion
sequences of length $n$ that avoid every length-2 signed pattern in $B$, where a pattern is
one of $00$, $01$, $10$ with a bar over each barred letter. Then for every $n \ge 0$,
$|\bar{I}_n(\{\bar{1}\bar{0}, \bar{0}\bar{0}, \bar{0}1, 0\bar{0}\})| =
|\bar{I}_n(\{\bar{1}\bar{0}, \bar{0}0, \bar{0}1, 0\bar{0}\})|$,
$|\bar{I}_n(\{\bar{1}0, \bar{0}\bar{1}, \bar{0}\bar{0}, 0\bar{0}\})| =
|\bar{I}_n(\{\bar{1}0, \bar{0}\bar{1}, \bar{0}0, 0\bar{0}\})|$, and
$|\bar{I}_n(\{\bar{1}\bar{0}, \bar{0}\bar{0}, \bar{0}1, 1\bar{0}\})| =
|\bar{I}_n(\{\bar{1}\bar{0}, \bar{0}0, \bar{0}1, 1\bar{0}\})|$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 5 (`integers-2026-A74-thm-5`). -/
public theorem signedInvSeq_wilf_b1b0_b0b0_b01_0b0 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩,
          ⟨.eq, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
          ⟨.eq, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, true, false⟩,
          ⟨.gt, false, true⟩} := by
  exact ⟨count_eq .first, count_eq .second, count_eq .third⟩

end

end MetaMathlibExt
