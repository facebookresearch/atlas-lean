/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Checker
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Nat.Bitwise

/-!
For a finite triangle-free graph with a labeled non-neighbor core, `extendModel` selects a
representative from a checked table when the row-size, edge-budget and independence bounds hold.
-/

namespace MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate

open Finset _root_.SimpleGraph

/-- Recover the set of labels whose bits are set in a mask. -/
public abbrev dec (m : Nat) : Finset Nat := Finset.equivBitIndices m

private lemma mem_dec {i m : Nat} : i ∈ dec m ↔ m.testBit i = true := by
  simp [dec, equivBitIndices, Nat.mem_bitIndices]

private lemma dec_insert (m i : Nat) : dec (m ||| 2 ^ i) = insert i (dec m) := by
  ext j
  simp only [mem_dec, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    Finset.mem_insert, decide_eq_true_eq]
  aesop

/-- Two decoded masks are disjoint exactly when their bitwise intersection is zero. -/
public lemma dec_disjoint (a b : Nat) : Disjoint (dec a) (dec b) ↔ a &&& b = 0 := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_imp]
    exact fun ha => Bool.eq_false_iff.mpr (fun hb => h (mem_dec.mpr ha) (mem_dec.mpr hb))
  · intro h i ha hb
    have hi := congrArg (fun n : Nat => n.testBit i) h
    simp [Nat.testBit_and, mem_dec.mp ha, mem_dec.mp hb] at hi

private structure Good (rows : Array Nat) (n ban k : Nat) (s : Finset Nat) : Prop where
  card : s.card = k
  pos : ∀ i ∈ s, i < n
  unbanned : ∀ i ∈ s, ban.testBit i = false
  indep : ∀ i ∈ s, ∀ j ∈ s, j < i → (rows[i]?.getD 0).testBit j = false

private lemma indeps_sound (r : Array Nat) (n b k a : Nat) (h : a ∈ indeps r n b k) :
    Good r n b k (dec a) := by
  induction n generalizing b k a with
  | zero =>
    cases k with
    | zero => simp [indeps] at h; subst a; constructor <;> simp [dec, equivBitIndices]
    | succ k => simp [indeps] at h
  | succ n ih =>
    cases k with
    | zero => simp [indeps] at h; subst a; constructor <;> simp [dec, equivBitIndices]
    | succ k =>
      rw [indeps, List.mem_append] at h
      rcases h with h | h
      · have p := ih _ _ _ h
        exact ⟨p.card, fun i hi => Nat.lt_succ_of_lt (p.pos i hi), p.unbanned, p.indep⟩
      split at h
      · simp at h
      rename_i hb
      obtain ⟨a', ha', rfl⟩ := List.mem_map.mp h
      have p := ih _ _ _ ha'
      have notn : n ∉ dec a' := fun hh => (Nat.lt_irrefl _) (p.pos n hh)
      have both (i) (hi : i ∈ dec a') := p.unbanned i hi
      simp only [Nat.testBit_or, Bool.or_eq_false_iff] at both
      rw [dec_insert]
      refine ⟨by rw [card_insert_of_notMem notn, p.card], ?_, ?_, ?_⟩
      · intro i hi; rcases mem_insert.mp hi with rfl | hi
        · omega
        · exact Nat.lt_succ_of_lt (p.pos i hi)
      · intro i hi; rcases mem_insert.mp hi with rfl | hi
        · exact Bool.eq_false_iff.mpr hb
        · exact (both _ hi).1
      · intro i hi j hj hji
        rcases mem_insert.mp hi with ein | hin
        · subst i
          have hjn := mem_insert.mp hj
          rcases hjn with he | hj'
          · omega
          · exact (both _ hj').2
        · rcases mem_insert.mp hj with ejn | hj'
          · have := p.pos i hin; omega
          · exact p.indep _ hin _ hj' hji

private lemma indeps_complete (r : Array Nat) (n b k : Nat) (s : Finset Nat)
    (p : Good r n b k s) : enc s ∈ indeps r n b k := by
  induction n generalizing b k s with
  | zero =>
    have he : s = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => Nat.not_lt_zero _ (p.pos i hi)
    subst s
    have hk := p.card.symm
    simp only [card_empty] at hk
    subst k
    simp [indeps, enc, equivBitIndices]
  | succ n ih =>
    cases k with
    | zero =>
      have he := card_eq_zero.mp p.card
      simp [he, indeps, enc, equivBitIndices]
    | succ k =>
      rw [indeps, List.mem_append]
      by_cases hn : n ∈ s
      · right
        rw [p.unbanned n hn]
        let t := s.erase n
        have ht (i) (hi : i ∈ t) : i < n := by
          obtain ⟨hne, hh⟩ := mem_erase.mp hi
          have := p.pos i hh
          omega
        have pt : Good r n (b ||| r[n]?.getD 0) k t := by
          refine ⟨by simp [t, card_erase_of_mem hn, p.card], ht, ?_, ?_⟩
          · intro i hi
            have hs := (mem_erase.mp hi).2
            simp [Nat.testBit_or, p.unbanned i hs, p.indep n hn i hs (ht i hi)]
          · intro i hi j hj hlt
            exact p.indep i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hlt
        apply List.mem_map.mpr
        refine ⟨_, ih _ _ _ pt, Finset.equivBitIndices.injective ?_⟩
        change dec (enc t ||| 2 ^ n) = dec (enc s)
        rw [dec_insert, show dec (enc t) = t from Finset.equivBitIndices.apply_symm_apply t,
          show dec (enc s) = s from Finset.equivBitIndices.apply_symm_apply s, insert_erase hn]
      · left
        refine ih _ _ s ⟨p.card, ?_, p.unbanned, p.indep⟩
        intro i hi
        have := p.pos i hi
        have hne : i ≠ n := fun h => hn (h ▸ hi)
        omega

/-- A vertex numbering that identifies a finite induced subgraph with a row matrix. -/
public structure Labels {V : Type} (G : SimpleGraph V) (M : Finset V) (r : Array Nat) where
  f : V ↪ Nat
  codes : M.map f = range r.size
  adj : ∀ x ∈ M, ∀ y ∈ M, f y < f x →
    (G.Adj x y ↔ (r[f x]?.getD 0).testBit (f y) = true)

/-- For a labeled finite vertex set `M`, a mask is enumerated at size `k` exactly when some
independent `k`-element subset of `M` maps under the labeling to the decoded mask. -/
public lemma sets_exact {V : Type} {G : SimpleGraph V} {M : Finset V}
    {r : Array Nat} (L : Labels G M r) (k m : Nat) :
    m ∈ indeps r r.size 0 k ↔ ∃ s ⊆ M, G.IsIndepSet s ∧ s.card = k ∧ s.map L.f = dec m := by
  classical
  constructor
  · intro hm
    have p := indeps_sound _ _ _ _ _ hm
    let s := M.filter (fun x => L.f x ∈ dec m)
    have sub : s ⊆ M := filter_subset ..
    have hs : s.map L.f = dec m := by
      ext i
      constructor
      · intro hi; obtain ⟨a, ha, rfl⟩ := mem_map.mp hi; exact (mem_filter.mp ha).2
      · intro hi
        have hl : i ∈ M.map L.f := L.codes ▸ mem_range.mpr (p.pos _ hi)
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hl
        exact mem_map.mpr ⟨a, mem_filter.mpr ⟨ha, hi⟩, rfl⟩
    refine ⟨s, sub, ?_, by rw [← card_map L.f, hs, p.card], hs⟩
    have hn {a b} (ha : a ∈ s) (hb : b ∈ s) (hlt : L.f b < L.f a) : ¬ G.Adj a b := by
      intro hab
      have h0 := p.indep _ (mem_filter.mp ha).2 _ (mem_filter.mp hb).2 hlt
      have h1 := (L.adj a (sub ha) b (sub hb) hlt).mp hab
      simp [h0] at h1
    intro a ha b hb hne
    rcases lt_or_gt_of_ne (L.f.injective.ne hne) with h | h
    · exact fun he => hn hb ha h he.symm
    · exact hn ha hb h
  · rintro ⟨s, sub, hi, hc, he⟩
    rw [show m = enc (s.map L.f) from he ▸ (Finset.equivBitIndices.symm_apply_apply m).symm]
    apply indeps_complete
    refine ⟨by rw [card_map, hc], ?_, by simp, ?_⟩
    · intro i h
      apply mem_range.mp
      rw [← L.codes]
      exact (map_subset_map.mpr sub) h
    · intro i h j h' hlt
      obtain ⟨a, ha, rfl⟩ := mem_map.mp h
      obtain ⟨b, hb, rfl⟩ := mem_map.mp h'
      exact Bool.eq_false_iff.mpr fun hyes => hi ha hb (fun e => Nat.lt_irrefl _ (e ▸ hlt))
        ((L.adj a (sub ha) b (sub hb) hlt).mpr hyes)

private lemma bits_separate {α : Type*} (xs : List α) (p q : α → Bool)
    (h : ∀ x ∈ xs, ¬(p x = true ∧ q x = true)) : bits p xs &&& bits q xs = 0 := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    have hx := h x List.mem_cons_self
    have eqBit (b : Bool) (k : Nat) : 2 * k + b.toNat = Nat.bit b k := by cases b <;> simp
    simp only [bits, eqBit, Nat.land_bit, ht]
    cases hp : p x <;> cases hq : q x <;> simp_all

private theorem no_pack {ι : Type} (f : ι → Nat)
    (k : Nat) (xs : List Nat) (ok : cliqueFree k xs = true) (s : Finset ι) (hc : s.card = k)
    (hm : ∀ i ∈ s, f i ∈ xs) (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i &&& f j = 0) : False := by
  classical
  induction k generalizing xs s with
  | zero => simp [cliqueFree] at ok
  | succ k ih =>
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image f (card_pos.mp (hc ▸ Nat.succ_pos k))
    have h := List.all_eq_true.mp ok (f i) (hm _ hi)
    refine ih _ h (s.erase i) (by rw [card_erase_of_mem hi, hc]; rfl) ?_ ?_
    · intro j hj
      obtain ⟨hne, hjs⟩ := mem_erase.mp hj
      exact List.mem_filter.mpr ⟨hm j hjs, by simp [hmin j hjs, hp i hi j hjs hne.symm]⟩
    · intro a ha b hb; exact hp _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb)

private lemma checkCore_sound {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {M : Finset V} {r : Array Nat} (L : Labels G M r) (ok : checkCore r = true)
    (N : Finset V) (hN : N.card = 6) (row : V → Finset V)
    (hsub : ∀ x ∈ N, row x ⊆ M) (hsize : ∀ x ∈ N, (row x).card = 5)
    (hi : ∀ x ∈ N, G.IsIndepSet (row x))
    (hp : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → ∀ s ⊆ M, s.card = 5 → G.IsIndepSet s →
      ¬ Disjoint s (row x ∪ row y)) : False := by
  classical
  let sets := indeps r r.size 0 5
  let key x := enc ((row x).map L.f)
  let mask a := bits (fun b => a &&& b == 0) sets
  have hkey (x : V) (hx : x ∈ N) : key x ∈ sets :=
    (sets_exact L 5 _).mpr ⟨row x, hsub x hx, hi x hx, hsize x hx,
      (Finset.equivBitIndices.apply_symm_apply _).symm⟩
  refine no_pack (fun x => mask (key x)) 6 (sets.map mask) ok N hN
    (fun i h => List.mem_map.mpr ⟨key i, hkey i h, rfl⟩) ?_
  intro x hx y hy hxy
  apply bits_separate
  intro b hb both
  obtain ⟨s, hs, his, hsc, hse⟩ := (sets_exact L 5 b).mp hb
  apply hp x hx y hy hxy s hs hsc his
  have sep (a) (h : key a &&& b == 0) : Disjoint s (row a) := by
    have hd := (dec_disjoint (key a) b).mpr (beq_iff_eq.mp h)
    rw [show dec (key a) = (row a).map L.f from Finset.equivBitIndices.apply_symm_apply _,
      ← hse] at hd
    exact Finset.disjoint_left.mpr fun z hz hz' => Finset.disjoint_left.mp hd
      (mem_map_of_mem L.f hz') (mem_map_of_mem L.f hz)
  exact Finset.disjoint_union_right.mpr ⟨sep _ both.1, sep _ both.2⟩

private lemma push_label {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {r : Array Nat} (L : Labels G S r) (a : V) (ha : a ∉ S) (m : Nat)
    (hm : ∀ x ∈ S, G.Adj a x ↔ m.testBit (L.f x) = true) :
    ∃ T : Labels G (insert a S) (r.push m), T.f a = r.size ∧ ∀ x ∈ S, T.f x = L.f x := by
  classical
  let f := L.f.trans (Equiv.swap (L.f a) r.size).toEmbedding
  have ltS (x) (hx : x ∈ S) : L.f x < r.size := by
    apply mem_range.mp; rw [← L.codes]; exact mem_map_of_mem L.f hx
  have fixed (x) (hx : x ∈ S) : f x = L.f x := by
    change Equiv.swap _ _ _ = _
    exact Equiv.swap_apply_of_ne_of_ne (L.f.injective.ne (fun e => ha (e ▸ hx))) (ltS x hx).ne
  have fa : f a = r.size := Equiv.swap_apply_left ..
  refine ⟨⟨f, ?_, ?_⟩, fa, fixed⟩
  · have hmap : S.map f = S.map L.f := by
      ext j
      simp only [mem_map]
      exact exists_congr fun x => and_congr_right fun hx => by rw [fixed x hx]
    rw [map_insert, fa, hmap, L.codes, Array.size_push, range_add_one]
  · intro x hx y hy hlt
    change f y < f x at hlt
    rcases mem_insert.mp hx with rfl | hx
    · rcases mem_insert.mp hy with rfl | hy
      · omega
      · rw [fa, fixed _ hy]
        simpa using hm y hy
    · rcases mem_insert.mp hy with rfl | hy
      · rw [fa, fixed _ (show x ∈ S from by assumption)] at hlt
        have := ltS x (by assumption); omega
      · rw [fixed _ hx, fixed _ hy]
        rw [fixed _ hx, fixed _ hy] at hlt
        simpa [Array.getElem?_push, ltS x hx, (ltS x hx).ne] using L.adj x hx y hy hlt

private def rowKey {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (f : V ↪ Nat) (a : V) := enc ((S.filter (G.Adj a)).map f)

private lemma key_iff {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset V} {r : Array Nat} (L : Labels G M r) (a : V) {x : V} (hx : x ∈ M) :
    (rowKey G M L.f a).testBit (L.f x) = true ↔ G.Adj a x := by
  rw [← mem_dec, show dec (rowKey G M L.f a) = _ from Finset.equivBitIndices.apply_symm_apply _]
  simp [hx]

private lemma key_small {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset V} {r : Array Nat} (L : Labels G M r) (a : V) {j : ℕ}
    (h : (rowKey G M L.f a).testBit j = true) : j < r.size := by
  rw [← mem_dec, show dec (rowKey G M L.f a) =
    _ from Finset.equivBitIndices.apply_symm_apply _] at h
  apply mem_range.mp
  rw [← L.codes]
  exact (Finset.map_subset_map.mpr (filter_subset ..)) h

private lemma stack_size (r : Array ℕ) (xs : List ℕ) : (stack r xs).size = r.size + xs.length := by
  induction xs with
  | nil => simp [stack]
  | cons x xs ih => simp [stack, ih, Nat.add_assoc]

private def Extends {V : Type} (G : SimpleGraph V) (S : Finset V) (r : Array Nat)
    (M : Finset V) (f : V ↪ Nat) : Prop := ∃ T : Labels G S r, ∀ x ∈ M, T.f x = f x

private lemma isolated_rows {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset V} {r : Array Nat} (L : Labels G M r) (xs : List V) (hn : xs.Nodup)
    (ha : ∀ x ∈ xs, x ∉ M) (hi : G.IsIndepSet xs.toFinset) :
    Extends G (M ∪ xs.toFinset) (stack r (xs.map (rowKey G M L.f))) M L.f := by
  induction xs with
  | nil =>
    simp only [List.toFinset_nil, union_empty, List.map_nil, stack]
    exact ⟨L, fun _ _ => rfl⟩
  | cons x xs ih =>
    have ⟨hnx, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨T, hT⟩ := ih hn' (fun y hy => ha y (List.mem_cons_of_mem x hy))
      (hi.mono (by simp))
    have hx : x ∉ M ∪ xs.toFinset := by simp [ha x List.mem_cons_self, hnx]
    have hm (z) (hz : z ∈ M ∪ xs.toFinset) : G.Adj x z ↔ (rowKey G M L.f x).testBit (T.f z) := by
      rcases mem_union.mp hz with hz | hz
      · rw [hT z hz, key_iff L x hz]
      · have hz' := List.mem_toFinset.mp hz
        have hnot := ha z (List.mem_cons_of_mem x hz')
        have sep : ¬G.Adj x z := hi (by simp) (by simp [hz']) (fun h => hnx (h ▸ hz'))
        refine ⟨fun h => (sep h).elim, fun hb => ?_⟩
        have hlt := key_small L x hb
        have hmem : T.f z ∈ M.map L.f := L.codes ▸ mem_range.mpr hlt
        obtain ⟨y, hy, eq⟩ := mem_map.mp hmem
        exact (hnot (T.f.injective (((hT y hy).trans eq)) ▸ hy)).elim
    obtain ⟨U, -, hU⟩ := push_label T x hx _ hm
    simp only [List.map_cons, stack, List.toFinset_cons, union_insert]
    exact ⟨U, fun z hz => (hU z (mem_union_left _ hz)).trans (hT z hz)⟩

private lemma label_star {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : V) {r : Array Nat}
    (L : Labels G (Gᶜ.neighborFinset v) r) (xs : List V) (hxs : xs.toFinset = G.neighborFinset v)
    (hn : xs.Nodup) : Nonempty (Labels G univ (glue r (xs.map (rowKey G (Gᶜ.neighborFinset v)
      L.f)))) := by
  let M := Gᶜ.neighborFinset v
  let N := G.neighborFinset v
  let keys := xs.map (rowKey G M L.f)
  let R := stack r keys
  have ha (x) (hx : x ∈ xs) : x ∉ M := fun hm =>
    ((compl_adj ..).mp ((Gᶜ.mem_neighborFinset ..).mp hm)).2
      ((G.mem_neighborFinset ..).mp (hxs ▸ List.mem_toFinset.mpr hx))
  have hi : G.IsIndepSet xs.toFinset := by
    rw [hxs, G.coe_neighborFinset]; exact G.isIndepSet_neighborSet_of_triangleFree ht v
  have hh := isolated_rows L xs hn ha hi
  rw [hxs] at hh
  obtain ⟨T, hT⟩ := hh
  have notv : v ∉ M ∪ N := by simp [M, N]
  have htSize : R.size = r.size + keys.length := stack_size r keys
  have hm (x) (hx : x ∈ M ∪ N) : G.Adj v x ↔
      (enc (range (r.size + keys.length) \ range r.size)).testBit (T.f x) = true := by
    rw [← mem_dec, show dec (enc (range (r.size + keys.length) \ range r.size)) = _
      from Finset.equivBitIndices.apply_symm_apply _]
    have hbound : T.f x < R.size := by
      apply mem_range.mp; rw [← T.codes]; exact mem_map_of_mem T.f hx
    simp only [mem_sdiff, mem_range, ← htSize, hbound, true_and]
    constructor
    · intro hvx hsmall
      have hx' : T.f x ∈ M.map L.f := L.codes ▸ mem_range.mpr hsmall
      obtain ⟨w, hw, he⟩ := mem_map.mp hx'
      have he' : w = x := T.f.injective ((hT w hw).trans he)
      exact ((compl_adj ..).mp ((Gᶜ.mem_neighborFinset ..).mp (he' ▸ hw))).2 hvx
    · intro hbig
      rcases mem_union.mp hx with hm | hn
      · apply False.elim ∘ hbig
        rw [hT x hm]
        apply mem_range.mp; rw [← L.codes]; exact mem_map_of_mem L.f hm
      · exact (G.mem_neighborFinset ..).mp hn
  have hU : insert v (M ∪ N) = univ := by
    ext x
    simp only [M, N, mem_insert, mem_union, mem_neighborFinset, compl_adj, mem_univ, iff_true]
    by_cases h : x = v <;> by_cases hvx : G.Adj v x <;> grind
  obtain ⟨U, -, -⟩ := push_label T v notv _ hm
  change Nonempty (Labels G univ (R.push _))
  rw [← hU]
  exact ⟨U⟩

/-- Bitwise union and intersection of two predicate masks on the same list act pointwise. -/
public lemma bits_map₂ {α : Type*} (xs : List α) (p q : α → Bool) :
    (bits p xs ||| bits q xs = bits (fun x => p x || q x) xs) ∧
    (bits p xs &&& bits q xs = bits (fun x => p x && q x) xs) := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    have eqBit (b : Bool) (k : Nat) : 2 * k + b.toNat = Nat.bit b k := by cases b <;> simp
    simp only [bits, eqBit, Nat.lor_bit, Nat.land_bit, ih.1, ih.2, and_self]

/-- Every test size plus the number of rows missing that test is at most `k`. -/
@[expose] public def Admissible (ts : List Test) (k : Nat) (rs : List Nat) :=
  ∀ t ∈ ts, t.1 + rs.countP (missed t.2) ≤ k

/-- Adding a row updates the capacity masks by `extendSlack`. -/
public lemma slack_cons (ts : List Test) (k : Nat) (a : Nat) (taken : List Nat) :
    slackMask ts k (a::taken) = extendSlack (slackMask ts k taken) (misses ts a) := by
  funext j
  unfold extendSlack slackMask misses
  rw [(bits_map₂ ..).2, (bits_map₂ ..).1]
  congr 1
  funext t
  apply Bool.eq_iff_iff.mpr
  by_cases h : missed t.2 a <;>
    simp only [List.countP_cons, h, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero,
      Bool.and_true, Bool.and_false, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  omega

/-- In an admissible list, the head row misses no test already at capacity in the tail. -/
public lemma slack_ok {ts : List Test} {k a : Nat} {taken : List Nat}
    (h : Admissible ts k (a::taken)) : slackMask ts k taken 0 &&& misses ts a = 0 := by
  apply bits_separate
  intro t ht both
  have hbound := h t ht
  have hfull := of_decide_eq_true both.1
  simp only [List.countP_cons, both.2, ite_true] at hbound
  omega

/-- If each test has size at least `lo`, the total size is at least the length times `lo`. -/
public lemma length_budget (lo : ℕ) (l : List Test) (h : ∀ a ∈ l, lo ≤ a.1) :
    l.length * lo ≤ (l.map Prod.fst).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have head := h a List.mem_cons_self
    have tail := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add head tail

/-- Any member of a list of tests with sizes at least `lo` leaves room in the size sum
for the remaining entries at that lower bound. -/
public lemma member_budget {lo : ℕ} {l : List Test} {a : Test} (ha : a ∈ l)
    (hlo : ∀ b ∈ l, lo ≤ b.1) : a.1 + (l.length - 1) * lo ≤ (l.map Prod.fst).sum := by
  obtain ⟨u, v, rfl⟩ := List.append_of_mem ha
  have hu := length_budget lo u (fun b hb => hlo b (List.mem_append.mpr (Or.inl hb)))
  have hv := length_budget lo v (fun b hb => hlo b (by simp [hb]))
  simp only [List.length_append, List.length_cons, List.map_append, List.map_cons,
    List.sum_append, List.sum_cons]
  rw [show u.length + (v.length + 1) - 1 = u.length + v.length by omega, Nat.add_mul]
  omega

private lemma visit_sound (ts : List Test) (k lo : Nat) (post : List Nat → Bool)
    (todo : List Test) (lb room : Nat) (taken : List Nat) (opts : List OptionRow)
    (hh : visit post lo todo.length opts lb room taken (slackMask ts k taken) = true)
    (rows : ∀ a ∈ todo, OptionRow.mk a.2 a.1 (misses ts a.2) ∈ opts)
    (mem : ∀ t ∈ todo, t ∈ ts ∧ lo ≤ t.1 ∧ lb ≤ t.2)
    (sort : todo.Pairwise fun a b => a.2 ≤ b.2) (budget : (todo.map Prod.fst).sum ≤ room)
    (adm : Admissible ts k ((todo.map Prod.snd).reverse ++ taken)) :
    post ((todo.map Prod.snd).reverse ++ taken) = true := by
  induction todo generalizing lb room taken opts with
  | nil => exact hh
  | cons t todo ih =>
    let keep := live opts lo todo.length lb room (slackMask ts k taken)
    have allLive (u : Test) (hu : u ∈ t :: todo) : OptionRow.mk u.2 u.1 (misses ts u.2) ∈ keep := by
      apply List.mem_filter.mpr
      refine ⟨rows u hu, decide_eq_true ⟨(mem u hu).2.2, ?_, ?_⟩⟩
      · simpa only [List.length_cons, Nat.add_sub_cancel] using
          (member_budget hu (fun a ha => (mem a ha).2.1)).trans budget
      · apply slack_ok
        intro z hz
        have h := adm z hz
        simp only [List.countP_append, List.countP_reverse] at h
        simp only [List.countP_cons]
        split
        · rename_i hmiss
          have hcount := List.countP_pos_iff.mpr ⟨u.2, List.mem_map.mpr ⟨u, hu, rfl⟩, hmiss⟩
          omega
        · omega
    have hnext := List.all_eq_true.mp hh _ (allLive t List.mem_cons_self)
    change visit post lo todo.length keep t.2 (room - t.1) (t.2 :: taken)
      (extendSlack (slackMask ts k taken) (misses ts t.2)) = true at hnext
    rw [← slack_cons] at hnext
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] at adm ⊢
    obtain ⟨hmin, hsort⟩ := List.pairwise_cons.mp sort
    refine ih _ _ _ _ hnext (fun u hu => allLive u (List.mem_cons_of_mem t hu))
      (fun u hu => ⟨(mem u (List.mem_cons_of_mem t hu)).1,
        (mem u (List.mem_cons_of_mem t hu)).2.1, hmin u hu⟩) hsort ?_ adm
    simp only [List.map_cons, List.sum_cons] at budget
    omega

/-- In a finite triangle-free graph, suppose the core at `v` is labeled by `r`, the neighbor
rows have sizes in `[lo, k)` totaling at most `room`, and each independent core set plus the
neighbors of `v` missing it has size at most `k`. Assume `post` holds on the masks in reverse order
for every admissible list of `degree v` tests from `tests r k` ordered by `rank` with these row
bounds and masks fitting in `r.size` bits. Then there exists a list of row masks satisfying
`post` that yields a labeling of the whole graph when glued to `r`. -/
public lemma ordered_graph {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Array Nat} (ht : G.CliqueFree 3) (v : V)
    (L : Labels G (Gᶜ.neighborFinset v) r) (k lo room : Nat) (post : List Nat → Bool)
    (rank : Test → ℕ)
    (ok : ∀ todo : List Test, todo.length = G.degree v →
      (∀ t ∈ todo, t ∈ tests r k ∧ lo ≤ t.1 ∧ t.2 % 2 ^ r.size = t.2) →
      (todo.Pairwise fun a b => rank a ≤ rank b) → (todo.map Prod.fst).sum ≤ room →
      Admissible (tests r k) k (todo.map Prod.snd).reverse →
      post (todo.map Prod.snd).reverse = true)
    (sizes : ∀ x ∈ G.neighborFinset v, let s := (Gᶜ.neighborFinset v).filter (G.Adj x)
      lo ≤ s.card ∧ s.card < k)
    (hbudget : ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card ≤ room)
    (cut : ∀ s ⊆ Gᶜ.neighborFinset v, G.IsIndepSet s →
      s.card + ((G.neighborFinset v).filter (fun x => ∀ y ∈ s, ¬ G.Adj x y)).card ≤ k) :
    ∃ keys, post keys = true ∧ Nonempty (Labels G univ (glue r keys)) := by
  let M := Gᶜ.neighborFinset v
  let N := G.neighborFinset v
  let row x := M.filter (G.Adj x)
  let key := rowKey G M L.f
  let tag (x : V) : Test := ((row x).card, key x)
  let cmp (x y : V) := decide (rank (tag x) ≤ rank (tag y))
  let xs := N.toList.mergeSort cmp
  let todo := xs.map tag
  let ts := tests r k
  have nd : xs.Nodup := (List.mergeSort_perm ..).nodup_iff.mpr N.nodup_toList
  have xs_eq : xs.toFinset = N := by ext x; simp [xs]
  have hxn {x} : x ∈ xs ↔ x ∈ N := by simp [xs]
  have length : todo.length = G.degree v := by
    rw [List.length_map, ← List.toFinset_card_of_nodup nd, xs_eq]; rfl
  have hsort : todo.Pairwise fun a b => rank a ≤ rank b := by
    apply List.pairwise_map.mpr
    have h := List.pairwise_mergeSort (le := cmp) (by
      intro a b c h₁ h₂
      exact decide_eq_true (le_trans (of_decide_eq_true h₁) (of_decide_eq_true h₂)))
      (by
        intro a b
        simpa only [cmp, Bool.or_eq_true, decide_eq_true_eq] using
          le_total (rank (tag a)) (rank (tag b)))
          N.toList
    simpa only [cmp, decide_eq_true_eq] using h
  have hmem (t) (ht' : t ∈ todo) : t ∈ ts ∧ lo ≤ t.1 ∧ t.2 % 2 ^ r.size = t.2 := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht'
    obtain ⟨hlo, hhi⟩ := sizes x (hxn.mp hx)
    refine ⟨List.mem_flatMap.mpr ⟨(row x).card, List.mem_range.mpr hhi, ?_⟩, hlo, ?_⟩
    rotate_left
    · change key x % 2 ^ r.size = key x
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow]
      cases hbit : (key x).testBit j with
      | false => simp
      | true => simp [key_small L x hbit]
    refine List.mem_map.mpr ⟨key x, (sets_exact L _ _).mpr ?_, rfl⟩
    refine ⟨row x, filter_subset .., (G.isIndepSet_neighborSet_of_triangleFree ht x).mono
      (fun _ h => (mem_filter.mp h).2), rfl, (Finset.equivBitIndices.apply_symm_apply _).symm⟩
  have hsum : (todo.map Prod.fst).sum ≤ room := by
    change ((xs.map tag).map Prod.fst).sum ≤ room
    rw [List.map_map, ← List.sum_toFinset _ nd, xs_eq]
    exact hbudget
  have hadm : Admissible ts k ((todo.map Prod.snd).reverse ++ []) := by
    intro t hmem'
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hmem'
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hj
    obtain ⟨s, hs, hI, hj, he⟩ := (sets_exact L j m).mp hm
    have hcount := cut s hs hI
    rw [hj] at hcount
    simp only [List.append_nil, List.countP_reverse, todo, List.countP_map]
    let p (x : V) := missed m (key x)
    change j + xs.countP p ≤ k
    apply (Nat.add_le_add_left _ j).trans hcount
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _)]
    apply card_le_card
    intro x hx
    obtain ⟨hx', hzero⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    refine mem_filter.mpr ⟨hxn.mp hx', fun y hy hxy => ?_⟩
    have hdis := (dec_disjoint (key x) m).mpr (beq_iff_eq.mp hzero)
    rw [show dec (key x) = (row x).map L.f from Finset.equivBitIndices.apply_symm_apply _,
      ← he] at hdis
    exact Finset.disjoint_left.mp hdis (mem_map_of_mem L.f (mem_filter.mpr ⟨hs hy, hxy⟩))
      (mem_map_of_mem L.f hy)
  have h := ok todo length hmem hsort hsum (by simpa only [List.append_nil] using hadm)
  have hys : xs.reverse.toFinset = G.neighborFinset v := by simpa using xs_eq
  refine ⟨(xs.map key).reverse, ?_, ?_⟩
  · simpa [todo, tag, Function.comp_def] using h
  · simpa only [List.map_reverse] using label_star ht v L xs.reverse hys (by simpa using nd)

private lemma check_graph {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Array Nat} (ht : G.CliqueFree 3) (v : V)
    (L : Labels G (Gᶜ.neighborFinset v) r) (k lo room : Nat) (post : List Nat → Bool)
    (ok : check r k (G.degree v) lo room post = true)
    (sizes : ∀ x ∈ G.neighborFinset v, let s := (Gᶜ.neighborFinset v).filter (G.Adj x)
      lo ≤ s.card ∧ s.card < k)
    (hbudget : ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card ≤ room)
    (cut : ∀ s ⊆ Gᶜ.neighborFinset v, G.IsIndepSet s →
      s.card + ((G.neighborFinset v).filter (fun x => ∀ y ∈ s, ¬ G.Adj x y)).card ≤ k) :
    ∃ keys, post keys = true ∧ Nonempty (Labels G univ (glue r keys)) := by
  apply ordered_graph ht v L k lo room post Prod.snd _ sizes hbudget cut
  intro todo length hm hsort hsum hadm
  let ts := tests r k
  have hmem (t : Test) (ht' : t ∈ todo) : t ∈ ts ∧ lo ≤ t.1 ∧ 0 ≤ t.2 :=
    ⟨(hm t ht').1, (hm t ht').2.1, Nat.zero_le _⟩
  have hrows (a : Test) (ha : a ∈ todo) : OptionRow.mk a.2 a.1 (misses ts a.2) ∈ options ts lo :=
    List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨(hmem a ha).1, decide_eq_true (hmem a ha).2.1⟩, rfl⟩
  simpa only [List.append_nil] using visit_sound ts k lo post todo 0 room [] _
    (length.symm ▸ ok) hrows hmem hsort hsum (by simpa only [List.append_nil] using hadm)

private lemma code_exists {V : Type} [Finite V] (G : SimpleGraph V)
    (s : Finset V) : ∃ r ∈ codes s.card, Nonempty (Labels G s r) := by
  classical
  let finV := Fintype.ofFinite V
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨#[], by simp [codes], ⟨⟨(Fintype.equivFin V).toEmbedding.trans Fin.valEmbedding,
      by simp, by simp⟩⟩⟩
  | @insert a s ha ih =>
    obtain ⟨r, hr, ⟨L⟩⟩ := ih
    let key := rowKey G s L.f a
    have hc : r.size = s.card := by simpa using (congrArg Finset.card L.codes).symm
    have hk : key < 2 ^ s.card := by
      rw [← hc]; apply Nat.lt_pow_two_of_testBit
      exact fun i h => Bool.eq_false_iff.mpr fun hi => (not_lt_of_ge h) (key_small L a hi)
    obtain ⟨U, -, -⟩ := push_label L a ha key (fun _ hx => (key_iff L a hx).symm)
    refine ⟨r.push key, ?_, ⟨U⟩⟩
    rw [card_insert_of_notMem ha, codes]
    exact List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨key, List.mem_range.mpr hk, rfl⟩⟩

private def complements {V : Type} {G : SimpleGraph V} {M : Finset V} {r : Array Nat}
    (L : Labels G M r) : Labels Gᶜ M (compRows r) := by
  refine ⟨L.f, by simpa [compRows] using L.codes, ?_⟩
  intro x hx y hy hlt
  have ltM (z) (hz : z ∈ M) : L.f z < r.size := by
    apply mem_range.mp; rw [← L.codes]; exact mem_map_of_mem L.f hz
  have ne : x ≠ y := fun h => Nat.lt_irrefl _ (h ▸ hlt)
  rw [compl_adj, L.adj x hx y hy hlt]
  simp [compRows, ltM x hx, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, ltM y hy, ne]

private lemma no_indep {V : Type} {G : SimpleGraph V} {M : Finset V}
    {r : Array Nat} (L : Labels G M r) {k : Nat} (h : Gᶜ.CliqueFree k) : indeps r r.size 0 k =
      [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m hm
  obtain ⟨s, -, hi, hc, -⟩ := (sets_exact L k m).mp hm
  exact h s ⟨G.isClique_compl.mpr hi, hc⟩

private lemma is_possible {V : Type} {G : SimpleGraph V} {M : Finset V}
    {r : Array Nat} (L : Labels G M r) {k : Nat} (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k +
      1)) :
    possible r k = true := by
  have h := no_indep (complements L) (by simpa only [compl_compl] using ht)
  have he : (compRows r).size = r.size := by simp [compRows]
  rw [he] at h
  simp [possible, no_indep L hi, h]

/-- For distinct vertices in a labeled finite set, adjacency agrees with the link between their
labels. -/
public lemma link_eq {V : Type} {G : SimpleGraph V} {S : Finset V} {r : Array Nat}
    (L : Labels G S r) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    G.Adj x y ↔ link r (L.f x) (L.f y) = true := by
  rcases lt_or_gt_of_ne (L.f.injective.ne hne) with h | h
  · simpa [link, h.le, G.adj_comm x y] using L.adj y hy x hx h
  · simpa [link, h.le] using L.adj x hx y hy h

private def relabel {V : Type} {G : SimpleGraph V} {S : Finset V} {r t p : Array Nat}
    (L : Labels G S r) (h : IsoOK r t p = true) : Labels G S t := by
  classical
  simp only [IsoOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨hn, hsz⟩, hp⟩ := h
  have hbd (i : Fin r.size) : rename p i < r.size := (hp i i.isLt).1
  have hi (i j : Fin r.size) (he : rename p i = rename p j) : i = j := by
    rcases lt_trichotomy i.val j.val with hl | heq | hl
    · exact ((hp j j.isLt).2 i hl).1 he.symm |>.elim
    · exact Fin.ext heq
    · exact ((hp i i.isLt).2 j hl).1 he |>.elim
  have hl (i j : Fin r.size) (hne : i ≠ j) : link r i j = link t (rename p i) (rename p j) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · simpa only [link, max_comm j.val i.val, min_comm j.val i.val,
        max_comm (rename p j) (rename p i), min_comm (rename p j) (rename p i)] using
        ((hp j j.isLt).2 i hlt).2
    · exact ((hp i i.isLt).2 j hlt).2
  have outside {i : Nat} (h : r.size ≤ i) : rename p i = i := by simp [rename, hsz, not_lt.mpr h]
  have inj : Function.Injective (rename p) := by
    intro i j hij
    by_cases hi' : i < r.size <;> by_cases hj' : j < r.size
    · exact congrArg Fin.val (hi ⟨i, hi'⟩ ⟨j, hj'⟩ hij)
    · rw [outside (Nat.le_of_not_gt hj')] at hij
      have := hbd ⟨i, hi'⟩; change rename p i < r.size at this; omega
    · rw [outside (Nat.le_of_not_gt hi')] at hij
      have := hbd ⟨j, hj'⟩; change rename p j < r.size at this; omega
    · simpa [outside (Nat.le_of_not_gt hj'), outside (Nat.le_of_not_gt hi')] using hij
  let f := L.f.trans (⟨rename p, inj⟩ : Nat ↪ Nat)
  have bounds x (hx : x ∈ S) : L.f x < r.size := by
    apply mem_range.mp; rw [← L.codes]; exact mem_map_of_mem L.f hx
  refine ⟨f, eq_of_subset_of_card_le ?_ ?_, ?_⟩
  · intro j hj; obtain ⟨x, hx, rfl⟩ := mem_map.mp hj
    exact mem_range.mpr (hn ▸ hbd ⟨L.f x, bounds x hx⟩)
  · have hh := congrArg Finset.card L.codes
    simpa using (show t.size ≤ S.card by simpa [hn] using (by simpa using hh : S.card =
      r.size).symm.le)
  · intro x hx y hy hxy
    have hne : x ≠ y := fun he => Nat.lt_irrefl _ (he ▸ hxy)
    have he := hl ⟨L.f x, bounds x hx⟩ ⟨L.f y, bounds y hy⟩ (fun eq => hne (L.f.injective
      (congrArg Fin.val eq)))
    rw [link_eq L hx hy hne, he]
    change link t (f x) (f y) = true ↔ _
    simp [link, hxy.le]

private lemma boundedCensus_sound {V : Type} [Finite V] {G : SimpleGraph V}
    (S : Finset V) {k : Nat} (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 1))
    {cs : List (Array Nat)} (ok : boundedCensus S.card k cs = true) : ∃ r ∈ cs,
      Nonempty (Labels G S r) := by
  obtain ⟨r, hr, ⟨L⟩⟩ := code_exists G S
  have hv := List.all_eq_true.mp ok _ hr
  simp only [is_possible L ht hi, Bool.not_true, Bool.false_or, List.any_eq_true] at hv
  obtain ⟨s, hs, hp⟩ := hv
  obtain ⟨p, _, hvalid⟩ := List.any_eq_true.mp hp
  exact ⟨s, hs, ⟨relabel L hvalid⟩⟩

/-- If a list of entries certifies coverage of the rows `ks` and `glue r ks` labels a finite
vertex set, some matrix in the target catalogue also labels that set. -/
public lemma covered_sound {V : Type} {G : SimpleGraph V} {S : Finset V} {r : Array Nat}
    {cs : List (Array Nat)} {es : List Entry} {ks : List Nat} (h : covered r cs es ks = true)
    (L : Labels G S (glue r ks)) : ∃ t ∈ cs, Nonempty (Labels G S t) := by
  obtain ⟨e, _, he⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true] at he
  obtain ⟨_, hgood⟩ := he
  cases hh : cs[e.tgt]? with
  | none => simp [hh] at hgood
  | some t =>
    rw [hh] at hgood
    exact ⟨t, List.mem_of_getElem? hh, ⟨relabel L hgood⟩⟩

private noncomputable def liftLabels {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S
    : Finset V)
    {r : Array Nat} (L : Labels (G.induce (S : Set V)) univ r) : Labels G S r := by
  classical
  let f (x : V) := if hx : x ∈ S then L.f ⟨x, hx⟩ else r.size + (Fintype.equivFin V x).val
  have bound (x : S) : L.f x < r.size := by apply mem_range.mp; rw [← L.codes]; simp
  have inj : Function.Injective f := by
    intro x y he
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [f, hx, hy, dite_true,
      dite_false] at he
    · exact congrArg Subtype.val (L.f.injective he)
    · have := bound ⟨x, hx⟩; omega
    · have := bound ⟨y, hy⟩; omega
    · exact (Fintype.equivFin V).injective (Fin.ext (by omega))
  refine ⟨⟨f, inj⟩, ?_, ?_⟩
  · ext i
    constructor
    · intro hi; obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
      change f x ∈ range r.size
      simpa [f, hx] using bound ⟨x, hx⟩
    · intro hi; rw [← L.codes] at hi
      obtain ⟨x, _, rfl⟩ := mem_map.mp hi
      exact mem_map.mpr ⟨x.val, x.prop, by change f x.val = _; simp [f]⟩
  · intro x hx y hy
    simpa [f, hx, hy] using L.adj ⟨x, hx⟩ (mem_univ _) ⟨y, hy⟩ (mem_univ _)

private lemma label_edges {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {r : Array Nat} (L : Labels G univ r) : 2 * G.edgeFinset.card = arcs r := by
  classical
  rw [G.two_mul_card_edgeFinset]
  let f := L.f.prodMap L.f
  have hs (x : V) : L.f x < r.size := mem_range.mp (L.codes ▸ mem_map_of_mem L.f (mem_univ x))
  have hpre (n) (hn : n < r.size) : ∃ x, L.f x = n := by
    have hz : n ∈ univ.map L.f := L.codes ▸ mem_range.mpr hn
    obtain ⟨x, _, hx⟩ := mem_map.mp hz
    exact ⟨x, hx⟩
  have he : (univ.filter fun z : V × V => G.Adj z.1 z.2).map f =
      ((range r.size) ×ˢ (range r.size)).filter (fun z => decide (z.1 ≠ z.2) && link r z.1 z.2) :=
        by
    ext ⟨i, j⟩
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_product, mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨⟨x, y⟩, h, he⟩
      cases he
      exact ⟨⟨hs x, hs y⟩, L.f.injective.ne h.ne, (link_eq L (mem_univ x) (mem_univ y) h.ne).mp h⟩
    · rintro ⟨⟨hi, hj⟩, hne, hh⟩
      obtain ⟨x, rfl⟩ := hpre _ hi
      obtain ⟨y, rfl⟩ := hpre _ hj
      exact ⟨(x, y), (link_eq L (mem_univ _) (mem_univ _) (fun h => hne (congrArg _ h))).mpr hh,
        rfl⟩
  exact (card_map f).symm.trans (congrArg Finset.card he)


/-- A labeled full graph and its checked edge count in the matrix representation. -/
public structure Whole {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : Array Nat) extends Labels G univ r where
  twiceEdges : 2 * G.edgeFinset.card = arcs r

/-- A labeled induced core with the packing obstruction computed by `checkCore`. -/
public structure CoreLabel {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (s : Finset V) (r : Array Nat) extends Labels G s r where
  excludes : checkCore r = true → ∀ (n : Finset V), n.card = 6 → ∀ row : V → Finset V,
    (∀ x ∈ n, row x ⊆ s) → (∀ x ∈ n, (row x).card = 5) → (∀ x ∈ n, G.IsIndepSet (row x)) →
    (∀ x ∈ n, ∀ y ∈ n, x ≠ y → ∀ t ⊆ s, t.card = 5 → G.IsIndepSet t →
      ¬ Disjoint t (row x ∪ row y)) → False

/-- Transport the labeling of an induced graph into the ambient vertex type. -/
public noncomputable def inAmbient {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : Finset V) {r : Array Nat} (w : Whole (G.induce (s : Set V)) r) :
    CoreLabel G s r :=
  let lab := liftLabels G s w.toLabels
  ⟨lab, checkCore_sound lab⟩

/-- A representative in a finite catalogue, with a labeling witnessing its relation to the graph. -/
public structure Representative {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (cs : List (Array Nat)) where
  matrix : Array Nat
  member : matrix ∈ cs
  model : Whole G matrix

/-- Choose a representative of a finite graph given a catalogue member labeling the entire
graph. -/
public noncomputable def representative {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {cs : List (Array Nat)} (h : ∃ r ∈ cs, Nonempty (Labels G univ r)) :
    Representative G cs :=
  let w := Classical.choice h.choose_spec.2
  ⟨h.choose, h.choose_spec.1, w, label_edges w⟩

/-- Extract a labeled representative from the exhaustive small-order census. -/
public noncomputable def smallModel {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : Nat} (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree (k + 1))
    {cs : List (Array Nat)} (ok : boundedCensus (univ : Finset V).card k cs = true) :
    Representative G cs := representative (boundedCensus_sound univ ht hi ok)

/-- Extend a core labeling by the rows incident with the neighbors of `v`, and use the
certificate's relabeling to select a representative of the full graph. -/
public noncomputable def extendModel {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : Array Nat} (ht : G.CliqueFree 3) (v : V)
    (w : CoreLabel G (Gᶜ.neighborFinset v) r) (k lo room : Nat)
    {cs : List (Array Nat)} {entries : List Entry}
    (ok : check r k (G.degree v) lo room (covered r cs entries) = true)
    (sizes : ∀ x ∈ G.neighborFinset v, let s := (Gᶜ.neighborFinset v).filter (G.Adj x)
      lo ≤ s.card ∧ s.card < k)
    (budget : ∑ x ∈ G.neighborFinset v, ((Gᶜ.neighborFinset v).filter (G.Adj x)).card ≤ room)
    (cut : ∀ s ⊆ Gᶜ.neighborFinset v, G.IsIndepSet s →
      s.card + ((G.neighborFinset v).filter (fun x => ∀ y ∈ s, ¬ G.Adj x y)).card ≤ k) :
    Representative G cs := by
  apply representative
  obtain ⟨ks, h, ⟨L⟩⟩ := check_graph ht v w.toLabels k lo room _ ok sizes budget cut
  exact covered_sound h L

end MathlibExt.Combinatorics.SimpleGraph.RamseyThreeSeven.Certificate
