/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Binary words on alternating exact-one and at-least-one constraints -/

@[expose] public section

namespace AlternatingSelections

/-- `pairs b n` is the concatenation of `n` copies of the pair `(b,!b)`, in that order.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, arXiv:1811.05849v4, equation (1),
https://arxiv.org/abs/1811.05849v4. -/
def pairs (b : Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => b :: (!b) :: pairs b n

/-- An even word is read in pairs. Within each pair exactly one bit is set; at every join
at least one bit is set. The extra bits `l` and `r` supply the outside bits at its two ends.
For an empty word the end bits form its only join. Odd lengths are rejected.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.3, https://doi.org/10.1137/19M1297403
(boundary-bit formulation of the local constraints). -/
def Fits (l r : Bool) : List Bool → Prop
  | [] => l = true ∨ r = true
  | [_] => False
  | a :: b :: w => (l = true ∨ a = true) ∧ a ≠ b ∧ Fits b r w

private theorem length_pairs (b : Bool) (n : ℕ) : (pairs b n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairs, List.length_cons, ih]; omega

private theorem true_run (l r : Bool) (q : ℕ) : Fits l r (pairs true q) ↔
    (q = 0 ∨ r = true) ∧ (l = true ∨ r = true) := by
  induction q generalizing l with
  | zero => simp [pairs, Fits]
  | succ q ih => cases l <;> cases r <;> simp [pairs.eq_2, Fits.eq_3, ih]

private theorem fit_runs (l r : Bool) (p q : ℕ) :
    Fits l r (pairs false p ++ pairs true q) ↔
    (p = 0 ∨ l = true) ∧ (q = 0 ∨ r = true) ∧ (l = true ∨ r = true) := by
  induction p generalizing l with
  | zero => simp [pairs.eq_1, true_run]
  | succ p ih => cases l <;> cases r <;> simp [pairs.eq_2, Fits.eq_3, ih]

private theorem runs_of_fit (l r : Bool) (w : List Bool) (h : Fits l r w) :
    ∃ p q, w = pairs false p ++ pairs true q := by
  match w with
  | [] => exact ⟨0, 0, rfl⟩
  | [_] => exact False.elim h
  | a :: b :: w =>
    obtain ⟨_, hab, ht⟩ := h
    obtain ⟨p, q, he⟩ := runs_of_fit b r w ht
    cases a <;> cases b <;> try exact False.elim (hab rfl)
    · exact ⟨p + 1, q, by rw [he]; rfl⟩
    · have hz := ((fit_runs false r p q).mp (he ▸ ht)).1
      have hp : p = 0 := hz.resolve_right (by decide)
      subst p
      exact ⟨0, q + 1, by change true :: false :: w = true :: false :: pairs true q; rw [he]; rfl⟩

/-- A binary word with two extra endpoint bits `l,r` satisfies the alternating constraints iff
it is `(01)^p(10)^q`, with a set left endpoint when `p>0`, a set right endpoint when `q>0`,
and at least one set endpoint. This includes the empty word.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, proof of Theorem 4.8, https://doi.org/10.1137/19M1297403
(unified boundary condition derived here). -/
theorem fits_iff (l r : Bool) (w : List Bool) : Fits l r w ↔
    ∃ p q, w = pairs false p ++ pairs true q ∧
      (p = 0 ∨ l = true) ∧ (q = 0 ∨ r = true) ∧ (l = true ∨ r = true) := by
  constructor
  · intro h
    obtain ⟨p, q, rfl⟩ := runs_of_fit l r w h
    exact ⟨p, q, rfl, (fit_runs l r p q).mp h⟩
  · rintro ⟨p, q, rfl, h⟩
    exact (fit_runs l r p q).mpr h

private theorem runs_inj {p q p' q' : ℕ}
    (h : pairs false p ++ pairs true q = pairs false p' ++ pairs true q') : p = p' ∧ q = q' := by
  induction p generalizing p' q q' with
  | zero =>
    cases p' with
    | zero =>
      have := congrArg List.length h
      simp only [List.length_append, length_pairs] at this
      omega
    | succ n => cases q <;> simp [pairs] at h
  | succ n ih =>
    cases p' with
    | zero => cases q' <;> simp [pairs] at h
    | succ m =>
      change false :: true :: (pairs false n ++ pairs true q) =
        false :: true :: (pairs false m ++ pairs true q') at h
      have h := (List.cons.inj (List.cons.inj h).2).2
      obtain ⟨rfl, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩

/-- The four alternating trail shapes, parameterized so that a crown has `2(k+2)` arcs,
an N-fence `2k+1`, an M-fence `2(k+1)`, and a W-fence `2(k+1)`. The constructor parameter
never represents a degenerate crown or an empty fence.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, §4.1 and Figure 2, https://doi.org/10.1137/19M1297403. -/
inductive Shape where
  | crown (k : ℕ)
  | nFence (k : ℕ)
  | mFence (k : ℕ)
  | wFence (k : ℕ)

/-- Local admissibility of an arc word in the indicated shape and order. A paired head
requires one of its two bits, a paired tail at least one, and each unpaired end its bit.
For a crown the last and first bits share a tail, giving the disjunction at the cut.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Definition 2.4 and §4.3,
https://doi.org/10.1137/19M1297403. -/
def Shape.Accepts : Shape → List Bool → Prop
  | .crown k, w => w.length = 2 * (k + 2) ∧ (Fits false true w ∨ Fits true false w)
  | .nFence k, w => ∃ u, w = u ++ [true] ∧ u.length = 2 * k ∧ Fits false true u
  | .mFence k, w => ∃ u, w = true :: (u ++ [true]) ∧ u.length = 2 * k ∧ Fits true true u
  | .wFence k, w => w.length = 2 * (k + 1) ∧ Fits false false w

/-- The parameter sets for admissible words: two phases on a crown, a singleton for an N-fence,
`k+1` possible transitions for an M-fence with `2(k+1)` arcs, and no parameter on a W-fence.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, arXiv:1811.05849v4, equations (1) and (3),
https://arxiv.org/abs/1811.05849v4. -/
def Shape.Index : Shape → Type
  | .crown _ => Bool
  | .nFence _ => Unit
  | .mFence k => Fin (k + 1)
  | .wFence _ => Empty

/-- The word at a shape parameter: `(10)^(k+2)` or `(01)^(k+2)` for a crown; `(10)^k1`
for an N-fence; `1(01)^p(10)^(k-p)1` for an M-fence. There is no W-fence word.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, arXiv:1811.05849v4, equation (1),
https://arxiv.org/abs/1811.05849v4. -/
def Shape.word : (s : Shape) → s.Index → List Bool
  | .crown k, b => pairs b (k + 2)
  | .nFence k, _ => pairs true k ++ [true]
  | .mFence k, p => true :: (pairs false p.val ++ pairs true (k - p.val) ++ [true])
  | .wFence _, i => nomatch i

private theorem fit_left (k : ℕ) (u : List Bool) (hl : u.length = 2 * k) :
    Fits false true u ↔ u = pairs true k := by
  rw [fits_iff]
  constructor
  · rintro ⟨p, q, rfl, hp, _, _⟩
    have : p = 0 := hp.resolve_right (by decide)
    subst p
    change (pairs true q).length = 2 * k at hl
    rw [length_pairs] at hl
    have : q = k := by omega
    subst q
    rfl
  · rintro rfl
    exact ⟨0, k, rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩

private theorem fit_right (k : ℕ) (u : List Bool) (hl : u.length = 2 * k) :
    Fits true false u ↔ u = pairs false k := by
  rw [fits_iff]
  constructor
  · rintro ⟨p, q, rfl, _, hq, _⟩
    have : q = 0 := hq.resolve_right (by decide)
    subst q
    simp only [pairs.eq_1, List.append_nil, length_pairs] at hl
    have : p = k := by omega
    subst p
    exact List.append_nil _
  · rintro rfl
    exact ⟨k, 0, by simp [pairs], Or.inr rfl, Or.inl rfl, Or.inl rfl⟩

/-- A word satisfies the local constraints for its shape if and only if it is the word of a
parameter for that shape. The length and endpoint conventions are built into the four shapes.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, arXiv:1811.05849v4, equation (1),
Theorem 4.8 and Corollary 4.6,
https://arxiv.org/abs/1811.05849v4. -/
theorem Shape.accepts_iff (s : Shape) (w : List Bool) : s.Accepts w ↔ ∃ i, w = s.word i := by
  cases s with
  | crown k =>
    constructor
    · rintro ⟨hl, h | h⟩
      · exact ⟨true, (fit_left _ _ hl).mp h⟩
      · exact ⟨false, (fit_right _ _ hl).mp h⟩
    · rintro ⟨i, rfl⟩
      change Bool at i
      cases i
      · exact ⟨length_pairs false (k + 2),
          Or.inr ((fit_right _ _ (length_pairs false (k + 2))).mpr rfl)⟩
      · exact ⟨length_pairs true (k + 2),
          Or.inl ((fit_left _ _ (length_pairs true (k + 2))).mpr rfl)⟩
  | nFence k =>
    constructor
    · rintro ⟨u, rfl, hl, h⟩
      exact ⟨(), by rw [(fit_left k u hl).mp h]; rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl, length_pairs _ _, (fit_left _ _ (length_pairs _ _)).mpr rfl⟩
  | mFence k =>
    constructor
    · rintro ⟨u, rfl, hl, h⟩
      obtain ⟨p, q, rfl, _, _, _⟩ := (fits_iff _ _ _).mp h
      simp only [List.length_append, length_pairs] at hl
      refine ⟨⟨p, by omega⟩, ?_⟩
      have hq : q = k - p := by omega
      simp [Shape.word, hq]
    · rintro ⟨i, rfl⟩
      refine ⟨_, rfl, ?_, (fit_runs true true _ _).mpr (by simp)⟩
      simp only [List.length_append, length_pairs]
      have := i.isLt
      omega
  | wFence k =>
    constructor
    · rintro ⟨_, h⟩
      obtain ⟨_, _, _, _, _, he⟩ := (fits_iff _ _ _).mp h
      simp at he
    · rintro ⟨i, _⟩
      exact nomatch i

/-- For every shape, its word parameterization is injective: the crown phase, or the position
of the transition on an M-fence, is recoverable from the bit word.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, Corollary 5.7, https://doi.org/10.1137/19M1297403. -/
theorem Shape.word_injective (s : Shape) : Function.Injective s.word := by
  cases s with
  | crown k =>
    intro a b h
    change Bool at a b
    change pairs a (k + 2) = pairs b (k + 2) at h
    exact (List.cons.inj h).1
  | nFence k => intro a b _; exact Subsingleton.elim (α := Unit) a b
  | wFence k => intro a; exact nomatch a
  | mFence k =>
    intro a b h
    change true :: (_ ++ [true]) = true :: (_ ++ [true]) at h
    have he := List.append_cancel_right (List.cons.inj h).2
    exact Fin.ext (runs_inj he).1

/-- The number of accepted words is two on a crown, one on an N-fence, half the number of arcs
on an M-fence, and zero on a W-fence, for every admissible shape length.

Sources: M. Hayamizu, *A structure theorem for rooted binary phylogenetic networks and its
implications for tree-based networks*, arXiv:1811.05849v4, Corollary 5.7, equation (3),
https://arxiv.org/abs/1811.05849v4. -/
theorem Shape.card_words (s : Shape) : Nat.card {w // s.Accepts w} =
    match s with | .crown _ => 2 | .nFence _ => 1 | .mFence k => k + 1 | .wFence _ => 0 := by
  let f : s.Index → {w // s.Accepts w} := fun i => ⟨_, (s.accepts_iff _).mpr ⟨i, rfl⟩⟩
  have hf : Function.Bijective f := ⟨fun _ _ h => s.word_injective (congrArg Subtype.val h),
    fun ⟨w, hw⟩ => by obtain ⟨i, rfl⟩ := (s.accepts_iff w).mp hw; exact ⟨i, rfl⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  cases s <;> simp [Shape.Index, Nat.card_eq_fintype_card]

end AlternatingSelections
