/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleTreeLocalRamsey.SparseHost
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Zify

/-!
# Small families of rings

First grow a maximal block by edge contacts, starting at any chosen ring. In the second
stage, grow a component by vertex contacts between entire blocks. Choosing the starting
ring at the contact vertex makes the two orders compatible. At both stages the score of
the union rules out excess contacts. A ring contained in an edge block requires a separate
argument, since adding it would not change that score.
-/

open Finset

namespace MathlibExt.Combinatorics.TriangleTreeLocalRamsey

variable {V : Type} [DecidableEq V]

/-- A family built from the empty family by inserting one edge set at a time. At insertion
its vertices meet the preceding vertices in at most one point or only at endpoints of an
edge common to the inserted set and the preceding union. -/
public inductive Forest : Finset (Finset (Sym2 V)) → Prop where
  | empty : Forest ∅
  | add {S A} : Forest S → A ∉ S →
      ((ends A ∩ ends (S.biUnion id)).card ≤ 1 ∨
        ∃ e ∈ A, e ∈ S.biUnion id ∧ ends A ∩ ends (S.biUnion id) ⊆ e.toFinset) →
      Forest (insert A S)

private abbrev pack (S : Finset (Finset (Sym2 V))) := S.biUnion id

variable {L a b m : ℕ} {S T P : Finset (Finset (Sym2 V))} {A B R : Finset (Sym2 V)}

private def value (a b : ℕ) (A : Finset (Sym2 V)) := score a b (ends A).card A.card

private structure Limits (L a b m : ℕ) : Prop where
  length : 3 ≤ L
  large : b ≤ a
  edge : (m : ℤ) * (L - 1 : ℤ) < b
  vertex : (m : ℤ) * (b + (L - 1 : ℤ)) < (a : ℤ) + b
  balance : (L : ℤ) * b = (a : ℤ) + b + (L - 1 : ℤ)

private structure Valid (L a b m : ℕ) (S : Finset (Finset (Sym2 V))) : Prop where
  small : S.card ≤ m
  rings : ∀ A ∈ S, IsRing L A
  lower : ∀ T ⊆ S, T.Nonempty → (a : ℤ) + b ≤ value a b (pack T)

private theorem Valid.restrict (h : Valid L a b m S) (ht : T ⊆ S) : Valid L a b m T := by
  exact ⟨(card_le_card ht).trans h.small, fun A ha => h.rings A (ht ha),
    fun U hu => h.lower U (hu.trans ht)⟩

private theorem value_union (a b : ℕ) (A B : Finset (Sym2 V)) :
    value a b (A ∪ B) + score a b (ends A ∩ ends B).card (A ∩ B).card =
      value a b A + value a b B := by
  have hv := card_union_add_card_inter (ends A) (ends B)
  have he := card_union_add_card_inter A B
  zify at hv he
  unfold value score
  rw [show ends (A ∪ B) = ends A ∪ ends B by simp only [ends, union_biUnion]]
  linarith only [congrArg ((a : ℤ) * ·) hv, congrArg (((b : ℤ) - a) * ·) he]

private theorem strip (hr : IsRing L R) (ha : IsRing L A) (sub : R ⊆ A ∪ B)
    {e : Sym2 V} (he : e ∈ A) (heb : e ∈ B) (hc : ends A ∩ ends B ⊆ e.toFinset) :
    R = A ∨ R ⊆ B := by
  by_cases h : R ⊆ B
  · exact .inr h
  left
  let D := R \ B
  let C := R ∩ B
  have hd : D ⊆ A := by
    intro x hx
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    exact (mem_union.mp (sub hx)).resolve_right hn
  have hh : D ∪ C = R := sdiff_union_inter _ _
  have hdc : D.card + C.card = R.card := card_sdiff_add_card_inter _ _
  by_cases hn : C.Nonempty
  case neg =>
    have h0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    have : D = R := eq_of_subset_of_card_le sdiff_subset (by omega)
    rw [← this]
    exact eq_of_subset_of_card_le hd (by have := ha.card; have := hr.card; omega)
  have hdn : D.Nonempty := by
    obtain ⟨x, hx, hx'⟩ := not_subset.mp h
    exact ⟨x, mem_sdiff.mpr ⟨hx, hx'⟩⟩
  have hv := hr.expands hdn (Finset.ssubset_iff_of_subset sdiff_subset |>.mpr (by
    obtain ⟨x, hx⟩ := hn
    exact ⟨x, (mem_inter.mp hx).1, fun hx' => (mem_sdiff.mp hx').2 (mem_inter.mp hx).2⟩))
  have hw := hr.expands hn ⟨inter_subset_left, fun hc => h (hc.trans inter_subset_right)⟩
  have hu : ends D ∪ ends C = ends R := by
    simp only [ends, ← union_biUnion, hh]
  have hi := card_union_add_card_inter (ends D) (ends C)
  rw [hu, hr.vertices] at hi
  rw [hr.card] at hdc
  have hi' : ends D ∩ ends C ⊆ e.toFinset := by
    exact (inter_subset_inter (biUnion_subset_biUnion_of_subset_left _ hd)
      (biUnion_subset_biUnion_of_subset_left _ (show C ⊆ B from inter_subset_right))).trans hc
  have hc' := card_le_card hi'
  have hpair := ha.pair he
  have eq := eq_of_subset_of_card_le hi' (by omega)
  have heD : e ∉ D := fun h => (mem_sdiff.mp h).2 heb
  have heq : insert e D = A := by
    by_contra hne
    have hi'' := ha.expands (insert_nonempty e D)
      (Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset he hd, hne⟩)
    have ee : ends (insert e D) = ends D := by
      rw [ends, biUnion_insert, ← eq]
      exact union_eq_right.mpr inter_subset_left
    rw [ee, card_insert_of_notMem heD] at hi''
    omega
  have ht := congrArg card heq
  rw [card_insert_of_notMem heD, ha.card] at ht
  obtain ⟨f, hf⟩ := card_eq_one.mp (show C.card = 1 by omega)
  have hf' : f ∈ R := inter_subset_left (s₂ := B) (by change f ∈ C; simp [hf])
  have hsub : e.toFinset ⊆ f.toFinset := by
    rw [← eq, hf, ends, ends, singleton_biUnion]
    exact inter_subset_right
  have ef : e = f := by
    have eq' := eq_of_subset_of_card_le hsub (by rw [hr.pair hf', hpair])
    exact Sym2.ext fun x => by rw [← Sym2.mem_toFinset, ← Sym2.mem_toFinset, eq']
  rw [← hh, hf, ← ef, union_singleton, heq]

private inductive Block (L : ℕ) (R : Finset (Sym2 V)) : Finset (Finset (Sym2 V)) → Prop where
  | start : IsRing L R → Block L R {R}
  | add {T : Finset (Finset (Sym2 V))} {A : Finset (Sym2 V)} {e : Sym2 V} :
      Block L R T → A ∉ T → IsRing L A →
      e ∈ A → e ∈ pack T → ends A ∩ ends (pack T) = e.toFinset → (A ∩ pack T).card = 1 →
      Block L R (insert A T)

private theorem Block.root (h : Block L R T) : R ∈ T := by
  induction h with
  | start => simp
  | add _ _ _ _ _ _ _ ih => exact mem_insert_of_mem ih

private theorem Block.only (h : Block L R T) (hr : IsRing L A) (hs : A ⊆ pack T) : A ∈ T := by
  induction h with
  | start hx =>
    simp only [pack, singleton_biUnion, id_eq] at hs
    exact mem_singleton.mpr (eq_of_subset_of_card_le hs (by rw [hx.card, hr.card]))
  | @add T B e _ _ hb he het hc _ ih =>
    rw [pack, biUnion_insert, id_eq] at hs
    exact mem_insert.mpr ((strip hr hb hs he het hc.subset).imp_right ih)

private theorem Block.cost (h : Block L R T) (lim : Limits L a b m) :
    value a b (pack T) = (a : ℤ) + b + T.card * (L - 1 : ℤ) := by
  have cost (X : Finset (Sym2 V)) (hx : IsRing L X) : value a b X = (L : ℤ) * b := by
    rw [value, hx.card, hx.vertices, score]
    ring
  induction h with
  | start hx => simpa [pack, cost R hx] using lim.balance
  | @add T A e _ hne ha he _ hc hu ih =>
    have hv := value_union a b A (pack T)
    rw [hc, ha.pair he, hu, cost A ha, ih, score] at hv
    rw [card_insert_of_notMem hne, pack, biUnion_insert, id_eq]
    change value a b (A ∪ pack T) = _
    push_cast at hv ⊢
    linarith only [lim.balance, hv]

private theorem Block.attach (h : Block L R T) (hp : Forest P) (hd : Disjoint T P)
    (hc : (ends (pack T) ∩ ends (pack P)).card ≤ 1)
    (hx : ends (pack T) ∩ ends (pack P) ⊆ ends R) : Forest (T ∪ P) := by
  induction h with
  | start _ =>
    rw [singleton_union]
    simp only [pack, singleton_biUnion, id_eq] at hc
    exact .add hp (disjoint_left.mp hd (mem_singleton_self _)) (.inl hc)
  | @add T A e h hn _ he het eq _ ih =>
    obtain ⟨hap, htp⟩ := disjoint_insert_left.mp hd
    have sub : ends (pack T) ⊆ ends (pack (insert A T)) :=
      biUnion_subset_biUnion_of_subset_left _ (biUnion_subset_biUnion_of_subset_left _
        (subset_insert _ _))
    have hsmall := inter_subset_inter sub (subset_rfl : ends (pack P) ⊆ ends (pack P))
    rw [insert_union]
    refine .add (ih htp ((card_le_card hsmall).trans hc) (hsmall.trans hx))
      (by simp [hn, hap]) (.inr ⟨e, he, ?_, ?_⟩)
    · rw [union_biUnion]
      exact mem_union_left _ het
    · rw [union_biUnion, ends, ends, union_biUnion, ← eq]
      intro x hy
      obtain ⟨ha, hb⟩ := mem_inter.mp hy
      refine mem_inter.mpr ⟨ha, ?_⟩
      rcases mem_union.mp hb with ht | hp'
      · exact ht
      have ha' : x ∈ ends (pack (insert A T)) := by
        simp only [pack, biUnion_insert, id_eq, ends, union_biUnion]
        exact mem_union_left _ ha
      have hr := hx (mem_inter.mpr ⟨ha', hp'⟩)
      exact biUnion_subset_biUnion_of_subset_left _
        (show R ⊆ pack T from fun _ hz => mem_biUnion.mpr ⟨R, h.root, hz⟩) hr

private def Closed (S T : Finset (Finset (Sym2 V))) :=
  ∀ A ∈ S, A ∉ T → Disjoint A (pack T)

private theorem extend_block (lim : Limits L a b m) (v : Valid L a b m S)
    (h : Block L R T) (ht : T ⊆ S) (ha : A ∈ S) (hn : A ∉ T)
    {e : Sym2 V} (he : e ∈ A) (het : e ∈ pack T) : Block L R (insert A T) := by
  have ring := v.rings A ha
  have hproper : A ∩ pack T ⊂ A :=
    ⟨inter_subset_left, fun hs => hn (h.only ring (hs.trans inter_subset_right))⟩
  have ne : (A ∩ pack T).Nonempty := ⟨e, mem_inter.mpr ⟨he, het⟩⟩
  have sub : ends (A ∩ pack T) ⊆ ends A ∩ ends (pack T) :=
    subset_inter (biUnion_subset_biUnion_of_subset_left _ inter_subset_left)
      (biUnion_subset_biUnion_of_subset_left _ inter_subset_right)
  have exp := (ring.expands ne hproper).trans_le (card_le_card sub)
  have ep : e.toFinset ⊆ ends A ∩ ends (pack T) :=
    fun _ hx => sub (mem_biUnion.mpr ⟨e, mem_inter.mpr ⟨he, het⟩, hx⟩)
  have onlyTwo : (ends A ∩ ends (pack T)).card ≤ 2 := by
    by_contra! bad
    have pen : (a : ℤ) + 2 * b ≤ score a b (ends A ∩ ends (pack T)).card (A ∩ pack T).card := by
      unfold score
      have h₁ := mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - b by have := lim.large; omega)
        (show (0 : ℤ) ≤ ((ends A ∩ ends (pack T)).card : ℤ) - (A ∩ pack T).card - 1 by omega)
      have h₂ := mul_nonneg (Int.natCast_nonneg b)
        (show (0 : ℤ) ≤ ((ends A ∩ ends (pack T)).card : ℤ) - 3 by omega)
      linarith only [h₁, h₂]
    have lo := v.lower _ (insert_subset ha ht) (insert_nonempty _ _)
    rw [pack, biUnion_insert, id_eq] at lo
    have size := (card_le_card (insert_subset ha ht)).trans v.small
    rw [card_insert_of_notMem hn] at size
    have sl := mul_le_mul_of_nonneg_right (show (T.card : ℤ) + 1 ≤ m by omega)
      (show (0 : ℤ) ≤ (L : ℤ) - 1 by have := lim.length; omega)
    have ca : value a b A = (L : ℤ) * b := by rw [value, ring.vertices, ring.card, score]; ring
    have eq := value_union a b A (pack T)
    rw [ca, h.cost lim] at eq
    change (a : ℤ) + b ≤ value a b (A ∪ pack T) at lo
    linarith only [lim.balance, lim.edge, sl, eq, lo, pen]
  have pos := card_pos.mpr ne
  exact .add h hn ring he het
    (eq_of_subset_of_card_le ep (by rw [ring.pair he]; exact onlyTwo)).symm (by omega)

private theorem maximal_block (lim : Limits L a b m) (v : Valid L a b m S) (hr : R ∈ S) :
    ∃ T ⊆ S, Block L R T ∧ Closed S T := by
  classical
  let C := S.powerset.filter (Block L R)
  have hc : C.Nonempty := ⟨{R}, mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hr), .start (v.rings R hr)⟩⟩
  obtain ⟨T, hT, hm⟩ := exists_max_image C card hc
  obtain ⟨ht, block⟩ := mem_filter.mp hT
  have hs := mem_powerset.mp ht
  refine ⟨T, hs, block, ?_⟩
  intro A ha hn
  apply disjoint_left.mpr
  intro e he het
  have more := extend_block lim v block hs ha hn he het
  have := hm _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hs), more⟩)
  rw [card_insert_of_notMem hn] at this
  omega

private structure Component (L a b : ℕ) (S P : Finset (Finset (Sym2 V))) : Prop where
  sub : P ⊆ S
  forest : Forest P
  closed : Closed S P
  cost : value a b (pack P) ≤ (a : ℤ) + P.card * (b + (L - 1 : ℤ))

private theorem extend_component (lim : Limits L a b m) (v : Valid L a b m S)
    (p : Component L a b S P) (hr : R ∈ S \ P) (hx : (ends R ∩ ends (pack P)).Nonempty) :
    ∃ Q, Component L a b S Q ∧ P.card < Q.card := by
  obtain ⟨T, ht, block, closed⟩ := maximal_block lim (v.restrict sdiff_subset) hr
  have hs : T ⊆ S := ht.trans sdiff_subset
  have hd : Disjoint T P := disjoint_left.mpr fun _ hf => (mem_sdiff.mp (ht hf)).2
  have plus : T.card + P.card = (T ∪ P).card := (card_union_of_disjoint hd).symm
  have pos : 0 < T.card := card_pos.mpr ⟨R, block.root⟩
  have sub : T ∪ P ⊆ S := union_subset hs p.sub
  have de : Disjoint (pack T) (pack P) := by
    apply disjoint_left.mpr
    intro e he
    obtain ⟨A, ha, hx⟩ := mem_biUnion.mp he
    exact disjoint_left.mp (p.closed A (hs ha) (disjoint_left.mp hd ha)) hx
  have eq := value_union a b (pack T) (pack P)
  rw [disjoint_iff_inter_eq_empty.mp de, card_empty, score, block.cost lim] at eq
  have near : pack (T ∪ P) = pack T ∪ pack P := union_biUnion
  have extra := mul_nonneg (show (0 : ℤ) ≤ (T.card : ℤ) - 1 by omega) (Int.natCast_nonneg b)
  have overlap : ends R ∩ ends (pack P) ⊆ ends (pack T) ∩ ends (pack P) := by
    have hsub : R ⊆ pack T := fun _ h => mem_biUnion.mpr ⟨R, block.root, h⟩
    exact inter_subset_inter (biUnion_subset_biUnion_of_subset_left _ hsub) subset_rfl
  have one : (ends (pack T) ∩ ends (pack P)).card = 1 := by
    have non := (card_pos.mpr hx).trans_le (card_le_card overlap)
    by_contra hn
    have pen := mul_le_mul_of_nonneg_left
      (show (2 : ℤ) ≤ (ends (pack T) ∩ ends (pack P)).card by omega) (Int.natCast_nonneg a)
    have lo := v.lower _ sub ⟨R, mem_union_left _ block.root⟩
    rw [near] at lo
    have sm := (card_le_card sub).trans v.small
    have size := mul_le_mul_of_nonneg_right (show (T.card : ℤ) + P.card ≤ m by omega)
      (show (0 : ℤ) ≤ (b : ℤ) + (L - 1 : ℤ) by have := lim.length; omega)
    push_cast at eq
    linarith only [size, lim.vertex, extra, eq, lo, pen, p.cost]
  refine ⟨T ∪ P, ⟨sub, block.attach p.forest hd one.le ?_, ?_, ?_⟩, by omega⟩
  · have := eq_of_subset_of_card_le overlap (by rw [one]; exact card_pos.mpr hx)
    rw [← this]
    exact inter_subset_left
  · intro A ha hn
    have ht' : A ∉ T := fun h => hn (mem_union_left _ h)
    have hp' : A ∉ P := fun h => hn (mem_union_right _ h)
    rw [near]
    exact disjoint_union_right.mpr ⟨closed A (mem_sdiff.mpr ⟨ha, hp'⟩) ht', p.closed A ha hp'⟩
  · rw [one] at eq
    rw [near, ← plus]
    push_cast at eq ⊢
    linarith only [extra, p.cost, eq]

private theorem component (lim : Limits L a b m) (v : Valid L a b m S) (hs : S.Nonempty) :
    ∃ P ⊆ S, P.Nonempty ∧ Forest P ∧ Disjoint (ends (pack (S \ P))) (ends (pack P)) := by
  classical
  obtain ⟨R, hr⟩ := hs
  obtain ⟨T, ht, block, closed⟩ := maximal_block lim v hr
  have pos : 0 < T.card := card_pos.mpr ⟨R, block.root⟩
  have init : Component L a b S T := by
    refine ⟨ht, ?_, closed, ?_⟩
    · simpa using block.attach .empty (by simp) (by simp [pack, ends]) (by simp [pack, ends])
    · rw [block.cost lim]
      linarith only [mul_nonneg (show (0 : ℤ) ≤ (T.card : ℤ) - 1 by omega) (Int.natCast_nonneg b)]
  let C := S.powerset.filter (Component L a b S)
  have hc : T ∈ C := mem_filter.mpr ⟨mem_powerset.mpr ht, init⟩
  obtain ⟨P, hp, hm⟩ := exists_max_image C card ⟨T, hc⟩
  have p := (mem_filter.mp hp).2
  refine ⟨P, p.sub, card_pos.mp (pos.trans_le (hm T hc)), p.forest, disjoint_left.mpr ?_⟩
  intro x hx hx'
  obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
  obtain ⟨A, ha, hea⟩ := mem_biUnion.mp he
  have hA : x ∈ ends A := mem_biUnion.mpr ⟨e, hea, hxe⟩
  obtain ⟨Q, hq, hlt⟩ := extend_component lim v p ha ⟨x, mem_inter.mpr ⟨hA, hx'⟩⟩
  exact hlt.not_ge (hm Q (mem_filter.mpr ⟨mem_powerset.mpr hq.sub, hq⟩))

private theorem Forest.append (h : Forest T) (hp : Forest P) (hd : Disjoint T P)
    (hv : Disjoint (ends (pack T)) (ends (pack P))) : Forest (T ∪ P) := by
  induction h with
  | empty => simpa using hp
  | @add T A _ hn join ih =>
    obtain ⟨hap, htp⟩ := disjoint_insert_left.mp hd
    simp only [pack, biUnion_insert, id_eq, ends, union_biUnion] at hv
    obtain ⟨hvA, hvT⟩ := disjoint_union_left.mp hv
    rw [insert_union]
    apply Forest.add (ih htp hvT) (by simp [hn, hap])
    have eq : ends A ∩ ends ((T ∪ P).biUnion id) = ends A ∩ ends (T.biUnion id) := by
      have hnone : ends A ∩ ends (pack P) = ∅ := disjoint_iff_inter_eq_empty.mp hvA
      rw [union_biUnion, show ends (pack T ∪ pack P) = ends (pack T) ∪ ends (pack P) from
        union_biUnion, inter_union_distrib_left, hnone, union_empty]
    rw [eq]
    rcases join with hm | ⟨e, he, he', hc⟩
    · exact .inl hm
    · exact .inr ⟨e, he, biUnion_subset_biUnion_of_subset_left _ subset_union_left he', hc⟩

/-- Let `m ≥ 1`, `L ≥ 4m+6`, `h = 2mL`, `a = (L-1)h` and `b = h+1`. A family of at most
`m` rings of length `L` is a forest if the union of every nonempty subfamily has score at
least `a+b` at its actual vertex and edge counts. -/
public theorem forest_of_score {h : ℕ} (hm : 1 ≤ m) (hL : 4 * m + 6 ≤ L) (hh : h = 2 * m * L)
    (ha : a = (L - 1) * h) (hb : b = h + 1) (hs : S.card ≤ m) (hr : ∀ A ∈ S, IsRing L A)
    (hl : ∀ T ⊆ S, T.Nonempty → (a : ℤ) + b ≤
      score a b (ends (T.biUnion id)).card (T.biUnion id).card) : Forest S := by
  have lim : Limits L a b m := by
    have hpos : 1 ≤ h := by
      rw [hh]
      exact Nat.mul_pos (Nat.mul_pos (by decide) hm) (by omega)
    have hlarge : b ≤ a := by
      rw [ha, hb]
      have := Nat.mul_le_mul_right h (show 2 ≤ L - 1 by omega)
      omega
    refine ⟨by omega, hlarge, ?_, ?_, ?_⟩
    · rw [hb, hh]
      push_cast
      nlinarith
    · rw [ha, hb]
      zify [show 1 ≤ L by omega] at hh hL hm hpos ⊢
      have h₁ := mul_le_mul_of_nonneg_right hL (Int.natCast_nonneg h)
      have h₂ := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg h)
      linarith only [h₁, h₂, hh, hpos]
    · rw [ha, hb]
      push_cast [Nat.cast_sub (by omega : 1 ≤ L)]
      ring
  have valid : Valid L a b m S := ⟨hs, hr, hl⟩
  clear hs hr hl
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨P, hp, hne, hf, hd⟩ := component lim valid hn
      have h' := ih (S \ P) (sdiff_ssubset hp hne) (valid.restrict sdiff_subset)
      simpa only [sdiff_union_of_subset hp] using h'.append hf disjoint_sdiff_self_left hd
    · rw [not_nonempty_iff_eq_empty.mp hn]
      exact .empty

end MathlibExt.Combinatorics.TriangleTreeLocalRamsey
