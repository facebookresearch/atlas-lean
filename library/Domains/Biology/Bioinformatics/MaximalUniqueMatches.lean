/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.MaximalMatches
public import Mathlib.Data.PNat.Basic

/-!
# Maximal unique matches

MUMmer distinguishes three modes at a minimum length $L \ge 1$: report all maximal exact
matches, only those unique in the reference, or only those unique in both texts. Matches unique
in both texts remain so when the texts are exchanged, and their count is at most the shorter
text length. Without uniqueness, a shared word of length at least $L$ with different flanks in
the two texts on both sides gives a maximal exact match for every pair of copies.

Sources: A. L. Delcher et al., *Alignment of whole genomes* (1999); G. Marçais et al.,
*MUMmer4: A fast and versatile genome alignment system* (2018), Design and implementation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.MaximalUniqueMatches

open Cslib.Bioinformatics.Alignment.MaximalMatches

variable {α : Type*}

/-- Let $i$ and $j$ be zero-based starts in the reference $R$ and query $Q$, respectively.
An exact match of length $k$ requires $k \ge 1$, $i+k \le |R|$, and $j+k \le |Q|$.
The two windows agree letter for letter: $R[i+u]=Q[j+u]$ for every offset $0 \le u < k$
(Marçais et al., 2018). -/
def IsExactMatch (R Q : List α) (i j k : ℕ) : Prop :=
  0 < k ∧ i + k ≤ R.length ∧ j + k ≤ Q.length ∧ (R.drop i).take k = (Q.drop j).take k

/-- Consider equal, in-bounds windows starting at zero-based positions $i$ in the reference $R$
and $j$ in the query $Q$. The match cannot extend one letter to the left if and only if $i=0$,
$j=0$, or the preceding letters differ: $R[i-1] \ne Q[j-1]$. This tests only the left end
(Marçais et al., 2018). -/
def LeftMaximal (R Q : List α) (i j : ℕ) : Prop :=
  i = 0 ∨ j = 0 ∨ R[i - 1]? ≠ Q[j - 1]?

/-- Consider equal, in-bounds windows of length $k$ starting at zero-based positions $i$ in the
reference $R$ and $j$ in the query $Q$. The match cannot extend one letter to the right if and
only if $i+k=|R|$, $j+k=|Q|$, or the following letters differ: $R[i+k] \ne Q[j+k]$.
This tests only the right end (Marçais et al., 2018). -/
def RightMaximal (R Q : List α) (i j k : ℕ) : Prop :=
  i + k = R.length ∨ j + k = Q.length ∨ R[i + k]? ≠ Q[j + k]?

section MatchModes

variable [DecidableEq α]

/-- Fix a minimum length $L \ge 1$. A maximal exact match (MEM) at zero-based positions $i$ in
the reference $R$ and $j$ in the query $Q$ consists of equal, in-bounds windows of length
$k \ge L$ that cannot extend together by even one letter to the left or right. The word may
occur elsewhere in either text (Marçais et al., 2018). -/
abbrev IsMEM (R Q : List α) (L : ℕ+) (i j k : ℕ) : Prop :=
  IsMaximalMatch [] R Q L i j k

/-- Fix a minimum length $L \ge 1$. A reference-unique maximal match at zero-based positions $i$
in the reference $R$ and $j$ in the query $Q$ consists of equal, in-bounds windows of length
$k \ge L$ that cannot extend together to either side. The matched word starts only at $i$ in
$R$, but may start elsewhere in $Q$; overlapping occurrences count. This is the default of
MUMmer's `mummer` program (Marçais et al., 2018, Design and implementation). -/
abbrev IsMUM (R Q : List α) (L : ℕ+) (i j k : ℕ) : Prop :=
  IsMaximalMatch [R] R Q L i j k

/-- Fix a minimum length $L \ge 1$. A strict maximal unique match at zero-based positions $i$ in
the reference $R$ and $j$ in the query $Q$ consists of equal, in-bounds windows of length
$k \ge L$ that cannot extend together to either side. The matched word starts only at $i$ in
$R$ and only at $j$ in $Q$, counting overlapping occurrences (Delcher et al., 1999;
Marçais et al., 2018). -/
abbrev IsStrictMUM (R Q : List α) (L : ℕ+) (i j k : ℕ) : Prop :=
  IsMaximalMatch [R, Q] R Q L i j k

/-- For a reference $R$, a query $Q$, and a minimum length $L \ge 1$, the zero-based starts
$i$ in $R$ and $j$ in $Q$ give a maximal exact match of length $k$ if and only if $k \ge L$,
the two length-$k$ windows are in bounds and equal, and each end meets a text boundary or has
unequal flanking letters. There is no uniqueness requirement (Marçais et al., 2018). -/
theorem isMEM_iff (R Q : List α) (L : ℕ+) (i j k : ℕ) :
    IsMEM R Q L i j k ↔ IsExactMatch R Q i j k ∧ LeftMaximal R Q i j ∧
      RightMaximal R Q i j k ∧ (L : ℕ) ≤ k := by
  simp [IsMEM, IsMaximalMatch, IsExactMatch, LeftMaximal, RightMaximal, and_assoc]

/-- Derived here, this symmetry exchanges the reference $R$ and query $Q$ in a strict maximal
unique match. Fix a minimum length $L \ge 1$. Suppose a word of length $k \ge L$ occurs only at
zero-based position $i$ in $R$ and only at zero-based position $j$ in $Q$, and the two copies
cannot extend together on either side. Then $(j,i,k)$ is a strict maximal unique match with
$Q$ as reference and $R$ as query, at the same threshold $L$. -/
theorem IsStrictMUM.swap {R Q : List α} {L : ℕ+} {i j k : ℕ}
    (h : IsStrictMUM R Q L i j k) : IsStrictMUM Q R L j i k := by
  obtain ⟨hk, hi, hj, hw, hl, hr, hL, hu⟩ := h
  refine ⟨hk, hj, hi, hw.symm, ?_, ?_, hL, ?_⟩
  · rcases hl with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · rcases hr with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h.symm)
  · intro T hT
    rw [← hw]
    exact hu T (by simpa [or_comm] using hT)

/-- Derived here, the number of strict maximal unique matches between a reference $R$ and a
query $Q$ at a fixed minimum length $L \ge 1$ is at most $\min(|R|,|Q|)$. Each match is a triple
$(i,j,k)$: a word of length $k \ge L$ occurs only at zero-based start $i$ in $R$ and only at
zero-based start $j$ in $Q$, and the two copies cannot extend together on either side. -/
theorem encard_strictMums_le_min (R Q : List α) (L : ℕ+) :
    {t : ℕ × ℕ × ℕ | IsStrictMUM R Q L t.1 t.2.1 t.2.2}.encard ≤ ↑(min R.length Q.length) := by
  let S (r q : List α) := {t : ℕ × ℕ × ℕ | IsStrictMUM r q L t.1 t.2.1 t.2.2}
  have bound (r q : List α) : (S r q).encard ≤ q.length :=
    encard_isMaximalMatch_le (U := [r, q]) (by simp) q L
  rcases le_total R.length Q.length with h | h
  · rw [min_eq_left h]
    let f (t : ℕ × ℕ × ℕ) := (t.2.1, t.1, t.2.2)
    have hf : Function.Injective f := fun x y he => congrArg f he
    have hs : f '' S R Q ⊆ S Q R := by
      rintro _ ⟨⟨i, j, k⟩, ht, rfl⟩
      exact IsStrictMUM.swap ht
    calc (S R Q).encard = (f '' S R Q).encard := hf.injOn.encard_image.symm
      _ ≤ (S Q R).encard := Set.encard_le_encard hs
      _ ≤ R.length := bound Q R
  · rw [min_eq_right h]
    exact bound R Q

end MatchModes

/-- Derived here, this construction concatenates $p$ copies of the block $dwd$, where $p$ is a
nonnegative integer, $w$ is a word, and $d$ is a single delimiter letter. Each copy of $w$ has
its own leading and trailing $d$; adjacent blocks do not share a delimiter. -/
def framedRepeats (d : α) (w : List α) (p : ℕ) : List α :=
  (List.replicate p (d :: (w ++ [d]))).flatten

/-- Derived here, the concatenation of $p$ copies of a block $dwd$ has length $p(|w|+2)$.
Here $p$ is a nonnegative integer, $w$ is a word of length $|w|$, and $d$ is one letter.
Each block contributes both its leading and its trailing delimiter. -/
theorem length_framedRepeats (d : α) (w : List α) (p : ℕ) :
    (framedRepeats d w p).length = p * (w.length + 2) := by
  induction p with
  | zero => simp [framedRepeats]
  | succ p ih =>
    unfold framedRepeats at ih ⊢
    rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.succ_mul]
    simp only [List.length_cons, List.length_append, List.length_nil]
    omega

private theorem framedRepeats_split (d : α) (w : List α) {p s : ℕ} (hs : s < p) :
    framedRepeats d w p = framedRepeats d w s ++
      d :: (w ++ d :: framedRepeats d w (p - (s + 1))) := by
  conv_lhs => rw [show p = s + ((p - (s + 1)) + 1) by omega]
  simp [framedRepeats, List.replicate_add, List.replicate_succ, List.append_assoc]

private theorem framed_window (u w v : List α) (d : α) :
    let X := u ++ d :: (w ++ d :: v)
    (X.drop (u.length + 1)).take w.length = w ∧ X[u.length]? = some d ∧
      X[u.length + 1 + w.length]? = some d := by
  dsimp only
  let X := u ++ d :: (w ++ d :: v)
  have h₀ : X.drop u.length = d :: (w ++ d :: v) := by simp [X]
  have h₁ : X.drop (u.length + 1) = w ++ d :: v := by rw [← List.drop_drop, h₀]; rfl
  refine ⟨?_, ?_, ?_⟩
  · change ((X.drop (u.length + 1)).take w.length) = w
    simp [h₁]
  · simp
  · change X[u.length + 1 + w.length]? = some d
    rw [← List.getElem?_drop, h₁]
    simp

variable [DecidableEq α]

private theorem framed_mem (a b : α) (hab : a ≠ b) (r q w r' q' : List α) (L : ℕ+)
    (hw : (L : ℕ) ≤ w.length) :
    IsMEM (r ++ a :: (w ++ a :: r')) (q ++ b :: (w ++ b :: q')) L
      (r.length + 1) (q.length + 1) w.length := by
  obtain ⟨hrw, hrl, hrr⟩ := framed_window r w r' a
  obtain ⟨hqw, hql, hqr⟩ := framed_window q w q' b
  refine (isMEM_iff ..).2 ⟨⟨lt_of_lt_of_le L.property hw, ?_, ?_, hrw.trans hqw.symm⟩,
    Or.inr (Or.inr ?_), Or.inr (Or.inr ?_), hw⟩
  · simp; omega
  · simp; omega
  · simpa only [Nat.add_sub_cancel, hrl, hql, ne_eq, Option.some_inj] using hab
  · simpa only [hrr, hqr, ne_eq, Option.some_inj] using hab

/-- Derived here, a pair of framed copies gives a maximal exact match. Let $w$ be a word
of length $k=|w|$ meeting a minimum length $L \ge 1$, so $k \ge L$. For distinct letters
$a \ne b$, form a reference $R$ from $p$ copies of $awa$ and a query $Q$ from $q$ copies of
$bwb$. For any zero-based block indices $0 \le s < p$ and $0 \le t < q$, the words at zero-based
starts $i=s(k+2)+1$ in $R$ and $j=t(k+2)+1$ in $Q$ match for $k$ letters. They cannot extend
together in either direction because the flanking letters differ on both sides. -/
theorem isMEM_framedRepeats {a b : α} (hab : a ≠ b) (w : List α) (L : ℕ+)
    (hw : (L : ℕ) ≤ w.length) {s t p q : ℕ} (hs : s < p) (ht : t < q) :
    IsMEM (framedRepeats a w p) (framedRepeats b w q) L
      (s * (w.length + 2) + 1) (t * (w.length + 2) + 1) w.length := by
  rw [framedRepeats_split a w hs, framedRepeats_split b w ht]
  simpa only [length_framedRepeats] using
    framed_mem a b hab (framedRepeats a w s) (framedRepeats b w t) w
      (framedRepeats a w (p - (s + 1))) (framedRepeats b w (q - (t + 1))) L hw

/-- Derived here, unrestricted maximal exact matches can be quadratic in number. Let $w$ be a
word of length $k=|w| \ge L$ for a minimum length $L \ge 1$, and let $a \ne b$ be distinct
letters. Form a reference $R$ from $p$ copies of $awa$ and a query $Q$ from $q$ copies of $bwb$.
Each pair of zero-based block indices $0 \le s < p$ and $0 \le t < q$ gives a different match
triple $(i,j,k)$, with zero-based starts $i=s(k+2)+1$ in $R$ and $j=t(k+2)+1$ in $Q$. The
flanking letters differ on both sides, so there are at least $pq$ maximal exact matches of
length at least $L$, without any uniqueness requirement. -/
theorem mul_le_encard_mems_framedRepeats {a b : α} (hab : a ≠ b) (w : List α) (L : ℕ+)
    (hw : (L : ℕ) ≤ w.length) (p q : ℕ) :
    ↑(p * q) ≤ {t : ℕ × ℕ × ℕ | IsMEM (framedRepeats a w p) (framedRepeats b w q) L
      t.1 t.2.1 t.2.2}.encard := by
  let start (s : ℕ) := s * (w.length + 2) + 1
  let f (st : ℕ × ℕ) := (start st.1, start st.2, w.length)
  have inc : StrictMono start := fun _ _ h =>
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h (by omega)) 1
  have inj : Function.Injective f := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    exact Prod.ext (inc.injective (congrArg Prod.fst h))
      (inc.injective (congrArg (fun x : ℕ × ℕ × ℕ => x.2.1) h))
  let pairs := Finset.range p ×ˢ Finset.range q
  calc ↑(p * q) = (pairs : Set (ℕ × ℕ)).encard := by
         simp only [Set.encard_coe_eq_coe_finsetCard, pairs, Finset.card_product, Finset.card_range]
    _ = (f '' (pairs : Set (ℕ × ℕ))).encard := inj.injOn.encard_image.symm
    _ ≤ _ := by
      apply Set.encard_le_encard
      rintro _ ⟨⟨s, t⟩, hst, rfl⟩
      obtain ⟨hs, ht⟩ := Finset.mem_product.mp hst
      exact isMEM_framedRepeats hab w L hw (Finset.mem_range.mp hs) (Finset.mem_range.mp ht)

end Domains.Biology.Bioinformatics.MaximalUniqueMatches
