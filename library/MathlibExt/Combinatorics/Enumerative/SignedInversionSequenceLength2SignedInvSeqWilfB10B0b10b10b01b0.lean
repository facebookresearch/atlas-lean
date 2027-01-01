/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2BarredPrefix
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2BarredSuffix
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC3
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC38
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC45
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FactorialSuccessor
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FirstBarCount
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2FirstBars
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2Harmonic
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2LastBars
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2MarkingWilf
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SuffixBars
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2TwoFactorial
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndCountB0b0B000b1
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B010b1
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB0b1B0b0B010b0
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B000b101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b1B0b0B00
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b00b101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b0B0001
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B01
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0000
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b10b100
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0001
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B0101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b100
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b1B0b000
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B00B010b01b0
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfB1b0B0b0B010b0
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b1B0b0B000b1
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB1b0B0b00b101
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2SignedInvSeqWilfAndGfB0b0B00B0101

/-!
# Seven Wilf-equivalent sets of five signed patterns

This module proves `signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0`, Theorem 14 of Toufik Mansour and
Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2 Signed Patterns*, INTEGERS 26
(2026), Article A74: the seven sets `B₁, …, B₇` of five length-2 signed patterns are
Wilf-equivalent.

All seven counts equal `∑_{k ≤ n} n! / (n - k)!`.

* For `B₁`, `B₂`, `B₄`, `B₅` and `B₆`, an avoider of length `n + 1` either ends in an arbitrary
  unbarred letter appended to an avoider of length `n`, or is one forced word. This gives the
  recurrence `a(n + 1) = (n + 1) a(n) + 1`.
* For `B₃` and `B₇`, the avoiders whose barred magnitudes form a set `V ⊆ {0, …, n - 1}` number
  `(n - |V|)!`. For `B₇` the barred letters form an increasing suffix. For `B₃` one counts the
  avoiders that also miss a set `E` of magnitudes, by removing the last letter. The count is a
  product over the unbarred magnitudes `x < n`, and each factor is the number of magnitudes
  `y ≤ x` lying in neither `V` nor `E`.
-/

namespace MetaMathlibExt

open Nat PowerSeries

@[expose] public section

namespace signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0

private abbrev Entry := ℕ × Bool

private def Bounded {n : ℕ} (e : Fin n → Entry) : Prop :=
  ∀ i, (e i).1 ≤ i.val

private def AllPairs {n : ℕ} (R : Entry → Entry → Prop) (e : Fin n → Entry) : Prop :=
  ∀ i j, i < j → R (e i) (e j)

private abbrev Avoiders (R : Entry → Entry → Prop) (n : ℕ) :=
  {e : Fin n → Entry // Bounded e ∧ AllPairs R e}

private theorem count_eq_card (B : Finset SignedPattern2) (R : Entry → Entry → Prop)
    (pair : ∀ x y : Entry, ⟨compare x.1 y.1, x.2, y.2⟩ ∉ B ↔ R x y) (n : ℕ) :
    signedInvAvoidCount B n = Nat.card (Avoiders R n) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_right'
    ((signedInvSeqAvoids_iff_pairs e B).trans (forall₃_congr fun _ _ _ => pair _ _)))

/-! ### Appending a last entry -/

private def push {n : ℕ} (f : Fin n → Entry) (x : Entry) : Fin (n + 1) → Entry :=
  Fin.snoc f x

@[simp] private theorem push_castSucc {n : ℕ} (f : Fin n → Entry) (x : Entry) (i : Fin n) :
    push f x i.castSucc = f i :=
  Fin.snoc_castSucc (α := fun _ => Entry) ..

@[simp] private theorem push_last {n : ℕ} (f : Fin n → Entry) (x : Entry) :
    push f x (Fin.last n) = x :=
  Fin.snoc_last (α := fun _ => Entry) ..

private theorem bounded_push {n : ℕ} (f : Fin n → Entry) (x : Entry) :
    Bounded (push f x) ↔ Bounded f ∧ x.1 ≤ n := by
  simp only [Bounded, Fin.forall_fin_succ', push_castSucc, push_last, Fin.val_castSucc,
    Fin.val_last]

private theorem allPairs_push {n : ℕ} (R : Entry → Entry → Prop) (f : Fin n → Entry)
    (x : Entry) : AllPairs R (push f x) ↔ AllPairs R f ∧ ∀ i, R (f i) x := by
  simp [AllPairs, Fin.forall_fin_succ', forall_and, Fin.castSucc_lt_last, Fin.le_last, not_lt.2]

private theorem avoid_push {n : ℕ} (E : Finset ℕ) (f : Fin n → Entry) (x : Entry) :
    (∀ i, (push f x i).1 ∉ E) ↔ (∀ i, (f i).1 ∉ E) ∧ x.1 ∉ E := by
  simp only [Fin.forall_fin_succ', push_castSucc, push_last]

/-! ### Counting through the last entry -/

private theorem finite_bounded {n : ℕ} (P : (Fin n → Entry) → Prop)
    (h : ∀ e, P e → Bounded e) : Finite {e // P e} :=
  (Set.Finite.pi' fun i : Fin n => (Set.finite_Iic i.val).prod Set.finite_univ).subset
    fun e he i => ⟨h e he i, trivial⟩

private theorem card_zero (P : (Fin 0 → Entry) → Prop) (h : ∀ e, P e) :
    Nat.card {e // P e} = 1 :=
  Nat.card_eq_one_iff_unique.2
    ⟨⟨fun _ _ => Subtype.ext (funext fun i => i.elim0)⟩, ⟨⟨fun i => i.elim0, h _⟩⟩⟩

-- Split the words by their last entry: either it lies in `S`, or it is the single entry `c`.
private theorem card_push {n : ℕ} (P : (Fin (n + 1) → Entry) → Prop)
    (A B : (Fin n → Entry) → Prop) (S : Entry → Prop) (c : Entry) (hc : ¬ S c)
    (hA : ∀ f, A f → Bounded f) (hB : ∀ f, B f → Bounded f) (hS : ∀ x, S x → x.1 ≤ n)
    (h : ∀ f x, P (push f x) ↔ (A f ∧ S x) ∨ (B f ∧ x = c)) :
    Nat.card {e // P e} = Nat.card {f // A f} * Nat.card {x // S x} + Nat.card {f // B f} := by
  classical
  have := finite_bounded A hA
  have := finite_bounded B hB
  have : Finite {x // S x} :=
    ((Set.finite_Iic n).prod Set.finite_univ).subset fun x hx => ⟨hS x hx, trivial⟩
  have e : {e // P e} ≃ {p : Entry × (Fin n → Entry) // S p.1 ∧ A p.2 ∨ p.1 = c ∧ B p.2} :=
    ((Fin.snocEquiv fun _ => Entry).subtypeEquiv fun p => by
      rw [and_comm, and_comm (a := p.1 = c)]; exact (h p.2 p.1).symm).symm
  rw [Nat.card_congr (e.trans ((subtypeOrEquiv _ _ (Pi.disjoint_iff.2 fun p =>
      Prop.disjoint_iff.2 (by grind))).trans
      (Equiv.subtypeProdEquivProd.sumCongr (Equiv.subtypeProdEquivProd (p := (· = c)))))),
    Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_unique (α := {x // x = c}), one_mul,
    mul_comm]

private theorem card_unbarred (T : Finset ℕ) :
    Nat.card {x : Entry // x.2 = false ∧ x.1 ∈ T} = T.card := by
  let e : {x : Entry // x.2 = false ∧ x.1 ∈ T} ≃ T :=
    { toFun x := ⟨x.1.1, x.2.2⟩
      invFun y := ⟨(y.1, false), rfl, y.2⟩
      left_inv x := Subtype.ext (Prod.ext rfl x.2.1.symm) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-! ### The common count -/

/-- The common count `∑_{k ≤ n} n! / (n - k)!`. -/
private def wilfCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.descFactorial k

private theorem wilfCount_succ (n : ℕ) : wilfCount (n + 1) = (n + 1) * wilfCount n + 1 := by
  rw [wilfCount, Finset.sum_range_succ', Nat.descFactorial_zero, wilfCount, Finset.mul_sum]
  simp only [Nat.succ_descFactorial_succ]

private theorem sum_factorial_eq (n : ℕ) :
    ∑ V ∈ (Finset.range n).powerset, (n - V.card)! = wilfCount n := by
  rw [Finset.sum_powerset_apply_card (fun k => (n - k)!), Finset.card_range, wilfCount]
  refine (Finset.sum_congr rfl fun k hk => ?_).trans
    (Finset.sum_range_reflect (fun j => n.descFactorial j) (n + 1))
  have hk : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
  rw [smul_eq_mul, Nat.add_sub_cancel, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_symm hk, mul_comm]

-- Words whose last entry is either an arbitrary unbarred letter or one forced barred word.
private theorem card_rec (R : Entry → Entry → Prop) (s : ∀ n, Fin n → Entry) (c : ℕ → Entry)
    (hc : ∀ n, (c n).2 = true) (hs : ∀ n, Bounded (s n))
    (h : ∀ n (f : Fin n → Entry) (x : Entry),
      (Bounded f ∧ x.1 ≤ n) ∧ (AllPairs R f ∧ ∀ i, R (f i) x) ↔
        ((Bounded f ∧ AllPairs R f) ∧ (x.2 = false ∧ x.1 ∈ Finset.range (n + 1))) ∨
          (f = s n ∧ x = c n)) (n : ℕ) :
    Nat.card (Avoiders R n) = wilfCount n := by
  induction n with
  | zero => exact card_zero _ fun e => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    refine (card_push (fun e => Bounded e ∧ AllPairs R e) (fun f => Bounded f ∧ AllPairs R f)
      (· = s n) (fun x => x.2 = false ∧ x.1 ∈ Finset.range (n + 1)) (c n) (by simp [hc n])
      (fun _ h => h.1) (fun _ h => h ▸ hs n)
      (fun _ h => Nat.le_of_lt_succ (Finset.mem_range.1 h.2))
      (fun f x => by simpa only [bounded_push, allPairs_push] using h n f x)).trans ?_
    rw [ih, card_unbarred, Finset.card_range, Nat.card_unique, wilfCount_succ, mul_comm]

/-! ### Words sorted by their set of barred magnitudes -/

private def barVals {n : ℕ} (e : Fin n → Entry) : Finset ℕ :=
  (Finset.univ.filter fun i => (e i).2 = true).image fun i => (e i).1

private theorem mem_barVals {n : ℕ} {e : Fin n → Entry} {v : ℕ} :
    v ∈ barVals e ↔ ∃ i, (e i).2 = true ∧ (e i).1 = v := by
  simp [barVals]

private theorem barVals_push_false {n : ℕ} (f : Fin n → Entry) (v : ℕ) :
    barVals (push f (v, false)) = barVals f := by
  ext u
  simp [mem_barVals, Fin.exists_fin_succ']

private theorem barVals_push_true {n : ℕ} (f : Fin n → Entry) (v : ℕ) :
    barVals (push f (v, true)) = insert v (barVals f) := by
  ext u
  simp only [mem_barVals, Fin.exists_fin_succ', push_castSucc, push_last, Finset.mem_insert]
  grind

/-- Words avoiding `R` whose barred magnitudes form `V` and which use no magnitude in `E`. -/
private abbrev QSet (R : Entry → Entry → Prop) (n : ℕ) (V E : Finset ℕ) :=
  {e : Fin n → Entry // Bounded e ∧ AllPairs R e ∧ barVals e = V ∧ ∀ i, (e i).1 ∉ E}

private theorem card_eq_sum (R : Entry → Entry → Prop) (n : ℕ) :
    Nat.card (Avoiders R n) = ∑ V ∈ (Finset.range n).powerset, Nat.card (QSet R n V ∅) := by
  classical
  let φ : Avoiders R n → (Finset.range n).powerset := fun e =>
    ⟨barVals e.1, Finset.mem_powerset.2 fun _ hv => by
      obtain ⟨i, -, rfl⟩ := mem_barVals.1 hv
      exact Finset.mem_range.2 ((e.2.1 i).trans_lt i.isLt)⟩
  let ψ : ∀ V : (Finset.range n).powerset, {e // φ e = V} ≃ QSet R n V.1 ∅ := fun V =>
    { toFun := fun e => ⟨e.1.1, e.1.2.1, e.1.2.2, congrArg Subtype.val e.2,
        fun _ => Finset.notMem_empty _⟩
      invFun := fun q => ⟨⟨q.1, q.2.1, q.2.2.1⟩, Subtype.ext q.2.2.2.1⟩ }
  have : ∀ V : Finset ℕ, Finite (QSet R n V ∅) := fun V => finite_bounded _ fun _ h => h.1
  have : ∀ V, Finite {e // φ e = V} := fun V => Finite.of_equiv _ (ψ V).symm
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv φ), Nat.card_sigma,
    ← Finset.sum_coe_sort (Finset.range n).powerset]
  exact Fintype.sum_congr _ _ fun V => Nat.card_congr (ψ V)

private theorem card_qset_zero (R : Entry → Entry → Prop) (E : Finset ℕ) :
    Nat.card (QSet R 0 ∅ E) = 1 :=
  card_zero _ fun e => ⟨fun i => i.elim0, fun i => i.elim0, by simp [barVals], fun i => i.elim0⟩

-- The number of magnitudes at most `x` outside `W`.
private def gcount (W : Finset ℕ) (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (· ∉ W)).card

-- With no bars, every unbarred letter may be appended.
private theorem card_qset_empty (R : Entry → Entry → Prop)
    (hR : ∀ x y : Entry, x.2 = false → y.2 = false → R x y) (n : ℕ) (E : Finset ℕ) :
    Nat.card (QSet R (n + 1) ∅ E) = Nat.card (QSet R n ∅ E) * gcount E n := by
  rw [gcount, ← card_unbarred]
  refine .trans (a := Nat.card (QSet R (n + 1) ∅ E)) (card_push _
    (fun f => Bounded f ∧ AllPairs R f ∧ barVals f = ∅ ∧ ∀ i, (f i).1 ∉ E) (fun _ => False)
    (fun x => x.2 = false ∧ x.1 ∈ (Finset.range (n + 1)).filter (· ∉ E)) (0, true) (by simp)
    (fun _ h => h.1) (fun _ h => h.elim) (by grind) (fun f ⟨v, b⟩ => ?_)) (by simp)
  simp only [bounded_push, allPairs_push, avoid_push]
  cases b
  · have : barVals f = ∅ → ∀ i, R (f i) (v, false) := fun h i =>
      hR _ _ (by grind [@mem_barVals _ f (f i).1]) rfl
    simp only [barVals_push_false, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    tauto
  · simp [barVals_push_true]

-- For nonempty `V`: adding to `T` a number `v` above all of `T` gives `V` exactly when `v` is the
-- largest element of `V` and `T` holds the others.
private theorem insert_eq_iff {T V : Finset ℕ} {v : ℕ} (hne : V.Nonempty) :
    (∀ u ∈ T, u < v) ∧ insert v T = V ↔ v = V.max' hne ∧ T = V.erase (V.max' hne) := by
  constructor
  · rintro ⟨h, rfl⟩
    have hv : (insert v T).max' hne = v := (Finset.max'_eq_iff _ _ _).2
      ⟨Finset.mem_insert_self _ _, by simpa using fun u hu => (h u hu).le⟩
    rw [hv, Finset.erase_insert fun hv => lt_irrefl v (h v hv)]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun u hu => Finset.lt_max'_of_mem_erase_max' _ _ hu,
      Finset.insert_erase (Finset.max'_mem _ _)⟩

private theorem erase_max_subset {n : ℕ} {V : Finset ℕ} (hne : V.Nonempty)
    (hV : V ⊆ Finset.range (n + 1)) : V.erase (V.max' hne) ⊆ Finset.range n := fun y hy => by
  have h1 := Finset.lt_max'_of_mem_erase_max' _ _ hy
  have h2 := Finset.mem_range.1 (hV (V.max'_mem hne))
  exact Finset.mem_range.2 (by omega)

/-! ### The class `{1̄0̄, 1̄0, 0̄0̄, 0̄0, 00̄}` -/

private def R3 (x y : Entry) : Prop :=
  (x.2 = true → x.1 < y.1) ∧ (x.2 = false → y.2 = true → x.1 ≠ y.1)

private theorem q3_max {n : ℕ} {V E : Finset ℕ} (hne : V.Nonempty)
    (hV : V ⊆ Finset.range (n + 1)) (hVE : Disjoint V E) :
    Nat.card (QSet R3 (n + 1) V E) =
      Nat.card (QSet R3 n V E) *
          ((Finset.range (n + 1)).filter fun y => V.max' hne < y ∧ y ∉ E).card +
        Nat.card (QSet R3 n (V.erase (V.max' hne)) (insert (V.max' hne) E)) := by
  have hwV := V.max'_mem hne
  have hwn := Nat.le_of_lt_succ (Finset.mem_range.1 (hV hwV))
  have hwE := Finset.disjoint_left.1 hVE hwV
  rw [← card_unbarred]
  refine card_push _ _ _ _ (V.max' hne, true) (by simp) (fun _ h => h.1) (fun _ h => h.1)
    (fun _ h => Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_filter.1 h.2).1))
    (fun f ⟨v, b⟩ => ?_)
  simp only [bounded_push, allPairs_push, avoid_push]
  cases b
  · have : barVals f = V → ((∀ i, R3 (f i) (v, false)) ↔ ∀ u ∈ V, u < v) := by
      rintro rfl
      simp [R3, mem_barVals]
    simp only [barVals_push_false, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      Finset.max'_lt_iff]
    grind
  · have h := insert_eq_iff (T := barVals f) (v := v) hne
    have hR : (∀ i, R3 (f i) (v, true)) ↔ (∀ u ∈ barVals f, u < v) ∧ ∀ i, (f i).1 ≠ v := by
      simp only [R3, mem_barVals]
      grind
    simp only [barVals_push_true, hR]
    grind

private theorem gcount_split {n w : ℕ} {V : Finset ℕ} (E : Finset ℕ) (hmax : ∀ v ∈ V, v ≤ w)
    (hwn : w ≤ n) :
    ((Finset.range (n + 1)).filter fun y => w < y ∧ y ∉ E).card + gcount (V ∪ E) w =
      gcount (V ∪ E) n := by
  rw [gcount, gcount, ← Finset.card_union_of_disjoint (Finset.disjoint_left.2 (by grind))]
  congr 1
  grind

private theorem q3_card : ∀ (n : ℕ) (V E : Finset ℕ), V ⊆ Finset.range n → Disjoint V E →
    Nat.card (QSet R3 n V E) = ∏ x ∈ Finset.range n \ V, gcount (V ∪ E) x
  | 0, V, E, hV, _ => by
    obtain rfl : V = ∅ := by simpa using hV
    simpa using card_qset_zero R3 E
  | n + 1, V, E, hV, hVE => by
    rcases V.eq_empty_or_nonempty with rfl | hne
    · rw [card_qset_empty R3 (by simp +contextual [R3]), q3_card n ∅ E (by simp) hVE]
      simp [Finset.prod_range_succ]
    · have hwV := V.max'_mem hne
      have hmax := V.le_max'
      have hsub := erase_max_subset hne hV
      rw [q3_max hne hV hVE, q3_card n _ _ hsub (by grind [Finset.disjoint_left]),
        show V.erase (V.max' hne) ∪ insert (V.max' hne) E = V ∪ E by grind]
      set w := V.max' hne
      obtain hwn | hwn := (Nat.le_of_lt_succ (Finset.mem_range.1 (hV hwV))).eq_or_lt
      · rw [Finset.filter_eq_empty_iff.2 (by grind), Finset.card_empty, mul_zero, zero_add,
          show Finset.range (n + 1) \ V = Finset.range n \ V.erase w by grind]
      · rw [q3_card n V E (by grind) hVE,
          show Finset.range n \ V.erase w = insert w (Finset.range n \ V) by grind,
          show Finset.range (n + 1) \ V = insert n (Finset.range n \ V) by grind,
          Finset.prod_insert (by grind), Finset.prod_insert (by grind),
          ← gcount_split E hmax hwn.le]
        ring

-- Each factor is the rank of `x` in `S`, so the product runs over `1, …, #S`.
private theorem prod_rank (S : Finset ℕ) : ∏ x ∈ S, (S.filter (· ≤ x)).card = S.card ! := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S h ih =>
    have ha : a ∉ S := fun ha => lt_irrefl a (h a ha)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.factorial_succ, ← ih,
      Finset.filter_true_of_mem (by grind), Finset.card_insert_of_notMem ha]
    congr 1
    exact Finset.prod_congr rfl fun x hx => by congr 1; grind

/-! ### The class `{1̄0̄, 1̄0, 0̄0̄, 0̄0, 0̄1}` -/

private def R7 (x y : Entry) : Prop :=
  x.2 = true → y.2 = true ∧ x.1 < y.1

private theorem q7_max {n : ℕ} {V : Finset ℕ} (hne : V.Nonempty)
    (hV : V ⊆ Finset.range (n + 1)) :
    Nat.card (QSet R7 (n + 1) V ∅) = Nat.card (QSet R7 n (V.erase (V.max' hne)) ∅) := by
  have hwn := Nat.le_of_lt_succ (Finset.mem_range.1 (hV (V.max'_mem hne)))
  refine .trans (a := Nat.card (QSet R7 (n + 1) V ∅)) (card_push _ (fun _ => False)
    (fun f => Bounded f ∧ AllPairs R7 f ∧ barVals f = V.erase (V.max' hne) ∧ ∀ i, (f i).1 ∉ _)
    (fun _ => False) (V.max' hne, true) id (fun _ h => h.elim) (fun _ h => h.1)
    (fun _ h => h.elim) (fun f ⟨v, b⟩ => ?_)) (by simp; rfl)
  simp only [bounded_push, allPairs_push, avoid_push]
  cases b
  · obtain ⟨w, hw⟩ := hne
    simp only [barVals_push_false, R7]
    grind [mem_barVals]
  · have h := insert_eq_iff (T := barVals f) (v := v) hne
    have hR : (∀ i, R7 (f i) (v, true)) ↔ ∀ u ∈ barVals f, u < v := by simp [R7, mem_barVals]
    simp only [barVals_push_true, hR]
    grind

private theorem q7_card : ∀ (n : ℕ) (V : Finset ℕ), V ⊆ Finset.range n →
    Nat.card (QSet R7 n V ∅) = (n - V.card)!
  | 0, V, hV => by
    obtain rfl : V = ∅ := by simpa using hV
    exact card_qset_zero R7 ∅
  | n + 1, V, hV => by
    rcases V.eq_empty_or_nonempty with rfl | hne
    · rw [card_qset_empty R7 (by simp +contextual [R7]), q7_card n ∅ (by simp)]
      simp [gcount, Nat.factorial_succ, mul_comm]
    · have hpos := Finset.card_pos.2 hne
      rw [q7_max hne hV, q7_card n _ (erase_max_subset hne hV),
        Finset.card_erase_of_mem (V.max'_mem hne)]
      congr 1
      omega

/-! ### The classes counted by appending a last letter -/

-- The hypotheses make every barred letter of an avoider a zero. The last letter is then an
-- arbitrary unbarred one, or it is a barred zero and every earlier letter is `(0, c)`.
private theorem zero_count {B : Finset SignedPattern2} (c : Bool)
    (hlt : ∀ s, ⟨.lt, s, true⟩ ∈ B) (hgt : ⟨.gt, false, true⟩ ∈ B)
    (heq : ∀ s, ⟨.eq, s, true⟩ ∉ B ↔ s = c)
    (hu : ∀ o s, ⟨o, s, false⟩ ∈ B → o = .gt ∧ s = true) :
    signedInvAvoidCount B = wilfCount := by
  funext n
  let R (x y : Entry) : Prop := ⟨compare x.1 y.1, x.2, y.2⟩ ∉ B
  have hz (x : Entry) (v : ℕ) (hx : x.1 = 0) (h : R x (v, true)) : v = 0 := by
    by_contra hv
    exact h (by simpa only [hx, compare_lt_iff_lt.2 (Nat.pos_of_ne_zero hv)] using hlt x.2)
  have hv (x : Entry) (v : ℕ) (hx : x.2 = true → x.1 = 0) : R x (v, false) := fun h => by
    have := compare_gt_iff_gt.1 (hu _ _ h).1
    have := hx (hu _ _ h).2
    omega
  have hb (x : Entry) (hx : x.2 = true → x.1 = 0) : R x (0, true) ↔ x = (0, c) := by
    obtain ⟨_ | u, s⟩ := x
    · simpa [R] using heq s
    · obtain rfl : s = false := by simpa using hx
      simpa [R, compare_gt_iff_gt.2 u.succ_pos] using hgt
  refine (count_eq_card B R (fun _ _ => Iff.rfl) n).trans (card_rec R (fun _ _ => (0, c))
    (fun _ => (0, true)) (fun _ => rfl) (fun _ _ => Nat.zero_le _) (fun n f ⟨v, b⟩ => ?_) n)
  have h0 (hf : Bounded f) (hp : AllPairs R f) (i : Fin n) (hi : (f i).2 = true) :
      (f i).1 = 0 := by
    rcases Nat.eq_zero_or_pos i.val with h | h
    · exact Nat.le_zero.1 (h ▸ hf i)
    · exact hz _ _ (Nat.le_zero.1 (hf ⟨0, i.pos⟩)) (by simpa [← hi] using hp _ _ h)
  constructor
  · rintro ⟨⟨hf, hvn⟩, hp, hR⟩
    cases b
    · exact Or.inl ⟨⟨hf, hp⟩, rfl, Finset.mem_range.2 (Nat.lt_succ_of_le hvn)⟩
    · obtain rfl : v = 0 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact Nat.le_zero.1 hvn
        · exact hz _ _ (Nat.le_zero.1 (hf ⟨0, hn⟩)) (hR ⟨0, hn⟩)
      exact Or.inr ⟨funext fun i => (hb _ (h0 hf hp i)).1 (hR i), rfl⟩
  · rintro (⟨⟨hf, hp⟩, rfl, hvn⟩ | ⟨rfl, hx⟩)
    · exact ⟨⟨hf, Nat.le_of_lt_succ (Finset.mem_range.1 hvn)⟩, hp, fun i => hv _ _ (h0 hf hp i)⟩
    · cases hx
      have h : R (0, c) (0, true) := (hb _ fun _ => rfl).2 rfl
      refine ⟨⟨fun _ => Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ => ?_, fun _ => h⟩
      cases c
      exacts [hv _ _ fun _ => rfl, h]

private def R4 (x y : Entry) : Prop :=
  y.2 = true → x.2 = true ∧ x.1 < y.1

private theorem step4 (n : ℕ) (f : Fin n → Entry) (x : Entry) :
    (Bounded f ∧ x.1 ≤ n) ∧ (AllPairs R4 f ∧ ∀ i, R4 (f i) x) ↔
      ((Bounded f ∧ AllPairs R4 f) ∧ (x.2 = false ∧ x.1 ∈ Finset.range (n + 1))) ∨
        (f = (fun i => (i.val, true)) ∧ x = (n, true)) := by
  obtain ⟨v, _ | _⟩ := x
  · simp [R4, and_right_comm]
  constructor
  · rintro ⟨⟨hf, hv⟩, hp, hR⟩
    -- Barred magnitudes increase strictly from the start.
    have hge : ∀ k (hk : k < n), k ≤ (f ⟨k, hk⟩).1 := by
      intro k
      induction k with
      | zero => exact fun _ => Nat.zero_le _
      | succ k ih =>
        exact fun hk =>
          (ih (by omega)).trans_lt (hp ⟨k, _⟩ ⟨k + 1, hk⟩ k.lt_succ_self (hR _ rfl).1).2
    refine Or.inr ⟨funext fun i => Prod.ext ((hf i).antisymm (hge i i.isLt)) (hR i rfl).1,
      Prod.ext (hv.antisymm ?_) rfl⟩
    rcases n with _ | n
    · exact Nat.zero_le _
    · exact (hge n n.lt_succ_self).trans_lt (hR _ rfl).2
  · rintro (⟨-, h, -⟩ | ⟨rfl, h⟩)
    · exact absurd h (by simp)
    · cases h
      exact ⟨⟨fun _ => le_rfl, le_rfl⟩, fun i j hij _ => ⟨rfl, hij⟩, fun i _ => ⟨rfl, i.isLt⟩⟩

/-! ### The counts for `B₃`, `B₄` and `B₇` -/

private theorem count3 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
      ⟨.eq, true, false⟩, ⟨.eq, false, true⟩} = wilfCount := by
  funext n
  rw [count_eq_card _ R3 (by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ <;>
      simp [R3, SignedPattern2.mk.injEq, compare_gt_iff_gt] <;> omega),
    card_eq_sum, ← sum_factorial_eq]
  refine Finset.sum_congr rfl fun V hV => ?_
  have hV := Finset.mem_powerset.1 hV
  rw [q3_card n V ∅ hV (Finset.disjoint_empty_right V), ← Finset.card_range n,
    ← Finset.card_sdiff_of_subset (by simpa using hV), ← prod_rank]
  exact Finset.prod_congr (by simp) fun x hx => congrArg Finset.card (by grind)

private theorem count4 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
      ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} = wilfCount :=
  funext fun n => (count_eq_card _ R4 (by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ <;>
      simp [R4, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt] <;> omega) n).trans
    (card_rec R4 (fun _ i => (i.val, true)) (fun n => (n, true)) (fun _ => rfl)
      (fun _ _ => le_rfl) step4 n)

private theorem count7 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
      ⟨.eq, true, false⟩, ⟨.lt, true, false⟩} = wilfCount := by
  funext n
  rw [count_eq_card _ R7 (by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ <;>
      simp [R7, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt] <;> omega),
    card_eq_sum, ← sum_factorial_eq]
  exact Finset.sum_congr rfl fun V hV => q7_card n V (Finset.mem_powerset.1 hV)

end signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0

/-- **Mansour–Safadi Theorem 14.** Write $\bar{I}_n(B)$ for the set of signed inversion
sequences of length $n$ that avoid every length-2 signed pattern in $B$, where a pattern is
one of $00$, $01$, $10$ with a bar over each barred letter. Let
$B_1 = \{\bar{1}0, \bar{0}\bar{1}, 0\bar{1}, 0\bar{0}, 1\bar{0}\}$,
$B_2 = \{\bar{1}\bar{0}, \bar{0}\bar{1}, 0\bar{1}, 0\bar{0}, 1\bar{0}\}$,
$B_3 = \{\bar{1}\bar{0}, \bar{1}0, \bar{0}\bar{0}, \bar{0}0, 0\bar{0}\}$,
$B_4 = \{\bar{1}\bar{0}, \bar{0}\bar{0}, 0\bar{1}, 0\bar{0}, 1\bar{0}\}$,
$B_5 = \{\bar{1}\bar{0}, \bar{0}\bar{1}, \bar{0}\bar{0}, 0\bar{1}, 1\bar{0}\}$,
$B_6 = \{\bar{1}0, \bar{0}\bar{1}, \bar{0}\bar{0}, 0\bar{1}, 1\bar{0}\}$, and
$B_7 = \{\bar{1}\bar{0}, \bar{1}0, \bar{0}\bar{0}, \bar{0}0, \bar{0}1\}$.
Then for every $n \ge 0$,
$|\bar{I}_n(B_1)| = |\bar{I}_n(B_2)| = |\bar{I}_n(B_3)| = |\bar{I}_n(B_4)| = |\bar{I}_n(B_5)| =
|\bar{I}_n(B_6)| = |\bar{I}_n(B_7)|$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 14 (`integers-2026-A74-thm-14`). -/
public theorem signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0 :
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
          ⟨.eq, true, false⟩, ⟨.eq, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
        ⟨.eq, true, false⟩, ⟨.eq, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, true⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
          ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
          ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} ∧
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.lt, false, true⟩, ⟨.gt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.gt, true, false⟩, ⟨.eq, true, true⟩,
          ⟨.eq, true, false⟩, ⟨.lt, true, false⟩}
    := by
  open signedInvSeq_wilf_b10_b0b1_0b1_0b0_1b0 in
  have h {B : Finset SignedPattern2} := zero_count (B := B)
  refine ⟨.trans (b := wilfCount) ?h₁ (.symm ?h₂), .trans ?h₂ count3.symm, count3.trans count4.symm,
    count4.trans (.symm ?h₅), .trans ?h₅ (.symm ?h₆), .trans ?h₆ count7.symm⟩
  case h₁ | h₂ => exact h true (by decide) (by decide) (by decide) (by decide)
  case h₅ | h₆ => exact h false (by decide) (by decide) (by decide) (by decide)

end

end MetaMathlibExt
