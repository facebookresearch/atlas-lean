/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Alternating
public import Mathlib.Logic.Relation

/-!
# Components of a chord diagram and their spans

A perfect matching `G` of the positions `0..N-1` is a set of chords. Two chords overlap when they
interleave; a component is a set of chords connected by overlaps. The span of a component, the
interval from its leftmost to its rightmost position, is closed under `G` (`hull_closed`): a chord
with one end strictly inside the span would overlap a chord of the component, as the intervals of
the chords of a connected set of overlapping chords cover the span.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

variable {N : ℕ} {G : ℕ → ℕ}

/-- The left end of the chord at the position `p`. -/
def clo (G : ℕ → ℕ) (p : ℕ) : ℕ := min p (G p)

/-- The right end of the chord at the position `p`. -/
def chi (G : ℕ → ℕ) (p : ℕ) : ℕ := max p (G p)

/-- The chords at the positions `p` and `q` overlap: they interleave. -/
def COvl (G : ℕ → ℕ) (p q : ℕ) : Prop :=
  (clo G p < clo G q ∧ clo G q < chi G p ∧ chi G p < chi G q) ∨
    (clo G q < clo G p ∧ clo G p < chi G q ∧ chi G q < chi G p)

/-- One step in a component: to the other end of the chord, or to an overlapping chord. -/
def Adj (N : ℕ) (G : ℕ → ℕ) (p q : ℕ) : Prop := p < N ∧ q < N ∧ (q = G p ∨ COvl G p q)

/-- The positions of the chords connected to the chord at `p` by overlaps. -/
def Conn (N : ℕ) (G : ℕ → ℕ) : ℕ → ℕ → Prop := Relation.ReflTransGen (Adj N G)

theorem COvl.symm {p q : ℕ} (h : COvl G p q) : COvl G q p := by
  unfold COvl at *; tauto

theorem Adj.symm (hG : Matching N G) {p q : ℕ} (h : Adj N G p q) : Adj N G q p := by
  obtain ⟨hp, hq, h⟩ := h
  refine ⟨hq, hp, ?_⟩
  rcases h with rfl | h
  · left; exact (hG.inv p hp).symm
  · right; exact h.symm

theorem Conn.adj {p q : ℕ} (h : Adj N G p q) : Conn N G p q := Relation.ReflTransGen.single h

theorem Conn.trans {p q r : ℕ} (h1 : Conn N G p q) (h2 : Conn N G q r) : Conn N G p r :=
  Relation.ReflTransGen.trans h1 h2

theorem Conn.symm (hG : Matching N G) {p q : ℕ} (h : Conn N G p q) : Conn N G q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact (Conn.adj (hs.symm hG)).trans ih

theorem Conn.lt {p q : ℕ} (hp : p < N) (h : Conn N G p q) : q < N := by
  induction h with
  | refl => exact hp
  | tail _ hs _ => exact hs.2.1

theorem Conn.partner (hG : Matching N G) {p : ℕ} (hp : p < N) : Conn N G p (G p) :=
  Conn.adj ⟨hp, hG.lt p hp, Or.inl rfl⟩

theorem Conn.partner' (hG : Matching N G) {p q : ℕ} (hq : q < N) (h : Conn N G p q) :
    Conn N G p (G q) := h.trans (Conn.partner hG hq)

theorem clo_le_chi (G : ℕ → ℕ) (p : ℕ) : clo G p ≤ chi G p := by
  unfold clo chi; omega

theorem clo_mem (hG : Matching N G) {p q : ℕ} (hq : q < N) (h : Conn N G p q) :
    Conn N G p (clo G q) := by
  unfold clo
  rcases min_choice q (G q) with e | e <;> rw [e]
  · exact h
  · exact h.partner' hG hq

theorem chi_mem (hG : Matching N G) {p q : ℕ} (hq : q < N) (h : Conn N G p q) :
    Conn N G p (chi G q) := by
  unfold chi
  rcases max_choice q (G q) with e | e <;> rw [e]
  · exact h
  · exact h.partner' hG hq

/-- **The hull of a component is closed under the matching.** A position `x` of the hull has its
partner in the hull: if `x` is not in the component, a chord of the component passes over it, and
`x` would overlap it if its partner were outside. -/
theorem hull_closed (hG : Matching N G) {p : ℕ} (hp : p < N) {x : ℕ} (hxN : x < N) {a b : ℕ}
    (ha : Conn N G p a) (hb : Conn N G p b) (hax : a ≤ x) (hxb : x ≤ b) :
    ∃ a' b', Conn N G p a' ∧ Conn N G p b' ∧ a' ≤ G x ∧ G x ≤ b' := by
  by_cases hx : Conn N G p x
  · exact ⟨G x, G x, hx.partner' hG hxN, hx.partner' hG hxN, le_rfl, le_rfl⟩
  have haN := ha.lt hp
  have hbN := hb.lt hp
  have hxa : a < x := by
    rcases Nat.eq_or_lt_of_le hax with e | e
    · exact absurd (e ▸ ha) hx
    · exact e
  have hxb' : x < b := by
    rcases Nat.eq_or_lt_of_le hxb with e | e
    · exact absurd (e ▸ hb) hx
    · exact e
  -- some chord of the component passes over `x`
  have hstr : ∃ q, Conn N G p q ∧ clo G q < x ∧ x < chi G q := by
    by_contra hno
    have hno' : ∀ q, Conn N G p q → clo G q < x → ¬ x < chi G q :=
      fun q hq h1 h2 => hno ⟨q, hq, h1, h2⟩
    have hdich : ∀ q, Conn N G p q → (chi G q < x ∨ x < clo G q) := by
      intro q hq
      have hqN := hq.lt hp
      by_contra hcon
      apply hx
      have h1 := hno' q hq
      have h2 : clo G q ≤ x ∧ x ≤ chi G q := by omega
      rcases Nat.eq_or_lt_of_le h2.1 with e | e
      · have := clo_mem hG hqN hq
        rwa [e] at this
      · have h3 := h1 e
        have e2 : x = chi G q := by omega
        have := chi_mem hG hqN hq
        rwa [← e2] at this
    have hconst : ∀ q, Conn N G p q → (chi G q < x ↔ chi G p < x) := by
      intro q hq
      induction hq with
      | refl => exact Iff.rfl
      | tail hpq hs ih =>
        rename_i r s
        have hrd := hdich r hpq
        have hsd := hdich s (hpq.tail hs)
        obtain ⟨hrN, hsN, hs'⟩ := hs
        rw [← ih]
        rcases hs' with rfl | hov
        · unfold chi
          rw [hG.inv r hrN]
          rw [max_comm]
        · simp only [COvl, clo, chi] at hov hrd hsd ⊢
          omega
    have hA := hdich a ha
    have hB := hdich b hb
    have e1 : clo G a ≤ a := min_le_left _ _
    have e2 : b ≤ chi G b := le_max_left _ _
    have hA' : chi G a < x := by
      rcases hA with h | h
      · exact h
      · omega
    have hB' : ¬ chi G b < x := by omega
    exact hB' ((hconst b hb).mpr ((hconst a ha).mp hA'))
  obtain ⟨q, hq, hlo, hhi⟩ := hstr
  have hqN := hq.lt hp
  have hgx : clo G q ≤ G x ∧ G x ≤ chi G q := by
    by_contra hcon
    apply hx
    have hov : COvl G q x := by
      unfold COvl clo chi at *
      omega
    exact hq.tail ⟨hqN, hxN, Or.inr hov⟩
  exact ⟨clo G q, chi G q, clo_mem hG hqN hq, chi_mem hG hqN hq, hgx.1, hgx.2⟩

/-- The partner of a position inside its element, for positive even `N`: positions `2k - 1` and `2k`
are exchanged and the two end positions `0` and `N - 1` are fixed. -/
def elt (N x : ℕ) : ℕ :=
  if x % 2 = 1 ∧ x + 1 < N then x + 1 else if x % 2 = 0 ∧ 0 < x then x - 1 else x

/-- A chord diagram of a signed permutation: a perfect matching of the `N` positions (`N` even)
such that the matching together with the element pairs `{2k - 1, 2k}` connects all positions (for
`N > 0` they form one path). -/
structure ChordDiagram (N : ℕ) (G : ℕ → ℕ) : Prop where
  /-- There is an even number of positions. -/
  even : N % 2 = 0
  /-- The chords form a perfect matching. -/
  matching : Matching N G
  /-- A set of positions closed under the matching and the element pairs is empty or everything. -/
  conn : ∀ S : ℕ → Prop, (∀ x, x < N → S x → S (G x)) → (∀ x, x < N → S x → S (elt N x)) →
    (∃ x, x < N ∧ S x) → ∀ x, x < N → S x

/-- A component has a leftmost and a rightmost position. -/
theorem exists_extremes {p : ℕ} (hp : p < N) :
    ∃ L R, Conn N G p L ∧ Conn N G p R ∧ ∀ x, Conn N G p x → L ≤ x ∧ x ≤ R := by
  classical
  let T : Finset ℕ := (Finset.range N).filter fun x => Conn N G p x
  have hT : T.Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp, Relation.ReflTransGen.refl⟩⟩
  have hmem : ∀ x, x ∈ T ↔ Conn N G p x := by
    intro x
    simp only [T, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.lt hp, h⟩
  refine ⟨T.min' hT, T.max' hT, (hmem _).mp (Finset.min'_mem _ _),
    (hmem _).mp (Finset.max'_mem _ _),
    fun x hx => ⟨Finset.min'_le _ _ ((hmem _).mpr hx), Finset.le_max' _ _ ((hmem _).mpr hx)⟩⟩

/-- **The extreme positions of a component** are the left end of a black edge `{2s, 2s+1}` and the
right end of one: the leftmost position is even and the rightmost is odd. -/
theorem extremes_parity (hD : ChordDiagram N G) {p L R : ℕ} (hp : p < N) (hL : Conn N G p L)
    (hR : Conn N G p R) (hmin : ∀ x, Conn N G p x → L ≤ x) (hmax : ∀ x, Conn N G p x → x ≤ R) :
    L % 2 = 0 ∧ R % 2 = 1 := by
  classical
  have hG := hD.matching
  have hLN := hL.lt hp
  have hRN := hR.lt hp
  have hLR : L ≤ R := hmin R hR
  -- the hull `[L, R]` is closed under the matching
  have hclosed : ∀ x, x < N → L ≤ x → x ≤ R → L ≤ G x ∧ G x ≤ R := by
    intro x hx h1 h2
    obtain ⟨a', b', ha', hb', h3, h4⟩ := hull_closed hG hp hx hL hR h1 h2
    exact ⟨le_trans (hmin _ ha') h3, le_trans h4 (hmax _ hb')⟩
  -- so it has an even number of positions
  have heven : Even (Finset.Icc L R).card := by
    refine even_card_of_involution _ G ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      exact hclosed x (by omega) hx.1 hx.2
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      exact hG.inv x (by omega)
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      exact hG.ne x (by omega)
  rw [Nat.card_Icc] at heven
  obtain ⟨k, hk⟩ := heven
  by_contra hcon
  -- otherwise `L` is odd and `R` is even, and the hull is closed under the element pairs
  have hLodd : L % 2 = 1 := by omega
  have hRev : R % 2 = 0 := by omega
  have hall := hD.conn (fun x => L ≤ x ∧ x ≤ R) (fun x hx ⟨h1, h2⟩ => hclosed x hx h1 h2)
    (fun x hx ⟨h1, h2⟩ => by
      simp only [elt]
      split_ifs <;> omega) ⟨L, hLN, le_rfl, hLR⟩
  have h0 := hall 0 (by omega)
  omega

/-- A component is on one side of the hull of another: its positions are all in the hull, or all
outside. -/
theorem inside_or_outside (hG : Matching N G) {q L R : ℕ}
    (hclosed : ∀ x, x < N → L ≤ x → x ≤ R → L ≤ G x ∧ G x ≤ R) {x : ℕ} (hx : Conn N G q x) :
    (L ≤ x ∧ x ≤ R) ↔ (L ≤ q ∧ q ≤ R) := by
  induction hx with
  | refl => exact Iff.rfl
  | @tail r t _ hs ih =>
    obtain ⟨hrN, htN, hs'⟩ := hs
    rw [← ih]
    have hcl : ∀ x, x < N → (L ≤ G x ∧ G x ≤ R) → (L ≤ x ∧ x ≤ R) := by
      intro x hx h
      have := hclosed _ (hG.lt x hx) h.1 h.2
      rwa [hG.inv x hx] at this
    have h1 := hclosed r hrN
    have h2 := hcl r hrN
    have h3 := hclosed t htN
    have h4 := hcl t htN
    rcases hs' with rfl | hov
    · exact ⟨h2, fun h => h1 h.1 h.2⟩
    · simp only [COvl, clo, chi] at hov
      omega

theorem hull_closed_ext (hG : Matching N G) {p L R : ℕ} (hp : p < N) (hL : Conn N G p L)
    (hR : Conn N G p R) (hmin : ∀ x, Conn N G p x → L ≤ x) (hmax : ∀ x, Conn N G p x → x ≤ R) :
    ∀ x, x < N → L ≤ x → x ≤ R → L ≤ G x ∧ G x ≤ R := by
  intro x hx h1 h2
  obtain ⟨a', b', ha', hb', h3, h4⟩ := hull_closed hG hp hx hL hR h1 h2
  exact ⟨le_trans (hmin _ ha') h3, le_trans h4 (hmax _ hb')⟩

/-- **The two ends of a black edge are in one component.** The chords at the positions `2s` and
`2s + 1` are connected by overlaps.

Source: derived here. -/
theorem black_edge_conn (hD : ChordDiagram N G) {s : ℕ} (hs : 2 * s + 1 < N) :
    Conn N G (2 * s) (2 * s + 1) := by
  by_contra hne
  have hG := hD.matching
  have hp1 : 2 * s < N := by omega
  have hp2 : 2 * s + 1 < N := hs
  obtain ⟨L1, R1, hL1, hR1, hm1⟩ := exists_extremes (G := G) hp1
  obtain ⟨L2, R2, hL2, hR2, hm2⟩ := exists_extremes (G := G) hp2
  obtain ⟨hL1e, hR1o⟩ := extremes_parity hD hp1 hL1 hR1 (fun x hx => (hm1 x hx).1)
    (fun x hx => (hm1 x hx).2)
  obtain ⟨hL2e, hR2o⟩ := extremes_parity hD hp2 hL2 hR2 (fun x hx => (hm2 x hx).1)
    (fun x hx => (hm2 x hx).2)
  have hc1 := hull_closed_ext hG hp1 hL1 hR1 (fun x hx => (hm1 x hx).1) (fun x hx => (hm1 x hx).2)
  have hc2 := hull_closed_ext hG hp2 hL2 hR2 (fun x hx => (hm2 x hx).1) (fun x hx => (hm2 x hx).2)
  have e1 := hm1 (2 * s) Relation.ReflTransGen.refl
  have e2 := hm2 (2 * s + 1) Relation.ReflTransGen.refl
  -- the component of `2s + 1` lies in the hull of the component of `2s` and conversely
  have in2 : ∀ x, Conn N G (2 * s + 1) x → L1 ≤ x ∧ x ≤ R1 := by
    intro x hx
    have := (inside_or_outside hG hc1 hx).mpr ⟨by omega, by omega⟩
    exact this
  have in1 : ∀ x, Conn N G (2 * s) x → L2 ≤ x ∧ x ≤ R2 := by
    intro x hx
    have := (inside_or_outside hG hc2 hx).mpr ⟨by omega, by omega⟩
    exact this
  have h1 := in2 L2 hL2
  have h2 := in1 L1 hL1
  have hLL : L1 = L2 := by omega
  apply hne
  exact hL1.trans (hLL ▸ hL2.symm hG)

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner
