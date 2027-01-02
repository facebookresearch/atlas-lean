/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.PortPlan

/-!
# Routing ordered ports in grid rows

A column contains either one vertical wire or a gap. In one row a wire may move to
an adjacent gap, two neighboring wires may join, or a marked site may connect the
incoming port with up to three outgoing ports. Every other wire continues vertically.
-/

@[expose] public section

namespace StatMech.Lattice

variable {α : Type*}

/-- A routing by at most `h` rows from a given list of columns to an empty top.
The width is unchanged by each rule. In the `site` rule the three columns carry
left, straight and right outputs respectively, meeting at the central column. -/
inductive PortRows (I : Site 2 → List α → Prop) : Finset (Site 2) → List (Option α) → ℕ → Prop
  | empty (w h : ℕ) : PortRows I ∅ (List.replicate w none) h
  | slack {S l h k} (le : h ≤ k) (next : PortRows I S l h) : PortRows I S l k
  | swap {S h} (l r : List (Option α)) (a b : Option α) (gap : a = none ∨ b = none)
      (next : PortRows I S (l ++ b :: a :: r) h) : PortRows I S (l ++ a :: b :: r) (h + 1)
  | cap {S h} (l r : List (Option α)) (a : α) (next : PortRows I S (l ++ none :: none :: r) h) :
      PortRows I S (l ++ some a :: some a :: r) (h + 1)
  | cup {S h} (a : α) {r} (next : PortRows I S (some a :: some a :: r) h) :
      PortRows I S (none :: none :: r) (h + 1)
  | site {S x h} (l r : List (Option α)) (a b c d : Option α) (fresh : x ∉ S)
      (inc : I x ([a, b, c, d].filterMap id)) (next : PortRows I S (l ++ b :: c :: d :: r) h) :
      PortRows I (insert x S) (l ++ none :: a :: none :: r) (h + 1)

namespace PortRows

variable {I : Site 2 → List α → Prop} {S : Finset (Site 2)} {h : ℕ}

/-- Move a gap to the right, one column per row. -/
theorem gap_right (l r b : List (Option α)) (p : PortRows I S (l ++ (r ++ none :: b)) h) :
    PortRows I S (l ++ none :: (r ++ b)) (h + r.length) := by
  induction r generalizing l with
  | nil => simpa using p
  | cons a r ih =>
    rw [List.length_cons, ← Nat.add_assoc, List.cons_append]
    apply PortRows.swap l _ _ _ (.inl rfl)
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using
      ih (l ++ [a]) (by simpa [List.append_assoc] using p)

/-- Move a gap to the left, one column per row. -/
theorem gap_left (l r b : List (Option α)) (p : PortRows I S (l ++ none :: (r ++ b)) h) :
    PortRows I S (l ++ (r ++ none :: b)) (h + r.length) := by
  induction r generalizing l h with
  | nil => simpa using p
  | cons a r ih =>
    have q := PortRows.swap l (r ++ b) a none (.inr rfl) p
    have q' := ih (l ++ [a]) (by simpa [List.append_assoc] using q :
      PortRows I S (l ++ [a] ++ none :: (r ++ b)) (h + 1))
    simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using q'

private lemma gaps_right (l r b : List (Option α)) (k : ℕ)
    (p : PortRows I S (l ++ (r ++ (List.replicate k none ++ b))) h) :
    PortRows I S (l ++ (List.replicate k none ++ (r ++ b))) (h + k * r.length) := by
  induction k generalizing l h with
  | zero => simpa using p
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append] at p ⊢
    have q := gap_right l r (List.replicate k none ++ b) p
    have u := ih (l ++ [none]) (h := h + r.length) (by simpa [List.append_assoc] using q)
    simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using u

private lemma slots (t : List α) (ht : t.length ≤ 3) :
    ∃ b c d : Option α, t.map some ++ List.replicate (3 - t.length) none = [b, c, d] ∧
      [b, c, d].filterMap id = t := by
  rcases t with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩
  · exact ⟨none, none, none, rfl, rfl⟩
  · exact ⟨some b, none, none, rfl, rfl⟩
  · exact ⟨some b, some c, none, rfl, rfl⟩
  · exact ⟨some b, some c, some d, rfl, rfl⟩
  · simp only [List.length_cons] at ht; omega

private lemma output {x : Site 2} (l r b : List (Option α)) (a : Option α)
    (t : List α) (ht : t.length ≤ 3) (hx : x ∉ S) (hi : I x (a.toList ++ t))
    (p : PortRows I S (l ++ (t.map some ++ (r ++ (List.replicate (3 - t.length) none ++ b)))) h) :
    PortRows I (insert x S) (l ++ none :: a :: none :: (r ++ b)) (h + 3 * r.length + 1) := by
  obtain ⟨u, v, w, he, hu⟩ := slots t ht
  have q := gaps_right (l ++ t.map some) r b (3 - t.length) (h := h) (I := I) (S := S)
    (by simpa [List.append_assoc] using p)
  rw [List.append_assoc, ← List.append_assoc (t.map some), he] at q
  apply PortRows.site l _ a u v w hx
  · rw [← hu] at hi
    cases a <;> exact hi
  · exact .slack (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le 3 _)) _) q

private lemma visit {x : Site 2} (l r b : List (Option α)) (a : α) (t : List α)
    (ht : t.length ≤ 3) (hx : x ∉ S) (hi : I x (a :: t))
    (p : PortRows I S (l ++ (t.map some ++ (r ++ (List.replicate (3 - t.length) none ++ b)))) h) :
    PortRows I (insert x S) (l ++ some a :: (r ++ none :: none :: b)) (h + 5 * r.length + 3) := by
  have q := output l r b (some a) t ht hx hi p
  have q₁ := gap_left l (some a :: none :: r) b q
  have q₂ := gap_left (l ++ [some a]) r (none :: b) (h := h + 3 * r.length + 1 +
    (some a :: none :: r).length) (I := I) (S := insert x S) (by simpa using q₁)
  simp only [List.length_cons, List.append_assoc, List.cons_append, List.nil_append] at q₂
  exact .slack (by omega) q₂

private lemma start {x : Site 2} (t : List α) (b : List (Option α))
    (ht : t.length ≤ 4) (hx : x ∉ S) (hi : I x t)
    (p : PortRows I S (t.map some ++ (List.replicate (4 - t.length) none ++ b)) h) :
    PortRows I (insert x S) (none :: none :: none :: none :: b) (h + 4) := by
  cases t with
  | nil =>
    exact .slack (show h + 1 ≤ h + 4 by omega)
      (.site [] (none :: b) none none none none hx hi p)
  | cons a t =>
    have ht' : t.length ≤ 3 := Nat.le_of_succ_le_succ ht
    rw [List.length_cons, Nat.succ_sub_succ_eq_sub] at p
    exact .cup a (visit [some a] [] b a t ht' hx hi p)

private lemma close (l r b : List (Option α)) (a : α)
    (p : PortRows I S (l ++ (r ++ none :: none :: b)) h) :
    PortRows I S (l ++ some a :: some a :: (r ++ b)) (h + 2 * r.length + 1) :=
  .cap l _ a (gaps_right l r b 2 p)

end PortRows

/-- A plan with `m` remaining sites and `p` initial ports can be routed in `w` columns
and at most `(5w + 4)(6m + p)` rows, provided `w ≥ 6m + p + 4`. -/
theorem PortPlan.rows {I : Site 2 → List α → Prop} {S : Finset (Site 2)} {u : List α}
    (p : PortPlan I S u) (w : ℕ) (hw : 6 * S.card + u.length + 4 ≤ w) :
    PortRows I S (u.map some ++ List.replicate (w - u.length) none)
      ((5 * w + 4) * (6 * S.card + u.length)) := by
  induction p with
  | done => simpa using PortRows.empty (I := I) w 0
  | @start S x t hx ht hi _ ih =>
    rw [Finset.card_insert_of_notMem hx, List.length_nil] at hw
    have q := ih (by omega)
    rw [show w - t.length = 4 - t.length + (w - 4) by omega, List.replicate_add] at q
    have v := PortRows.start t (List.replicate (w - 4) none) ht hx hi q
    simp only [List.map_nil, List.nil_append, List.length_nil, Nat.sub_zero,
      Finset.card_insert_of_notMem hx]
    have he : List.replicate w (none : Option α) =
        none :: none :: none :: none :: List.replicate (w - 4) none := by
      exact (congrArg (fun k => List.replicate k (none : Option α))
        (show w = 4 + (w - 4) by omega)).trans (List.replicate_add ..)
    rw [he]
    refine .slack ?_ v
    have hmul := Nat.mul_le_mul_left (5 * w + 4)
      (show 6 * S.card + t.length + 1 ≤ 6 * (S.card + 1) + 0 by omega)
    rw [Nat.mul_succ] at hmul
    omega
  | @visit S x t l r a hx ht hi _ ih =>
    rw [Finset.card_insert_of_notMem hx, List.length_append, List.length_cons] at hw
    have q := ih (by simp only [List.length_append]; omega)
    let n := w - (l.length + r.length + 3)
    have he : w - (l ++ t ++ r).length = 3 - t.length + n := by
      simp only [List.length_append, n]; omega
    rw [he, List.replicate_add] at q
    simp only [List.map_append, List.append_assoc] at q
    have v := PortRows.visit (l.map some) (r.map some) (List.replicate n none) a t ht hx hi q
    rw [show w - (l ++ a :: r).length = n + 2 by
      simp only [List.length_append, List.length_cons, n]; omega]
    simp only [List.map_append, List.map_cons, List.replicate_succ, List.append_assoc,
      List.cons_append, Finset.card_insert_of_notMem hx]
    refine .slack ?_ v
    have hmul := Nat.mul_le_mul_left (5 * w + 4) (show 6 * S.card + (l ++ t ++ r).length + 1 ≤
        6 * (S.card + 1) + (l ++ a :: r).length by
      simp only [List.length_append, List.length_cons]; omega)
    rw [Nat.mul_succ, List.append_assoc] at hmul
    rw [List.length_map]
    omega
  | @close S l r a _ ih =>
    simp only [List.length_append, List.length_cons] at hw
    have q := ih (by rw [List.length_append]; omega)
    let n := w - (l ++ a :: a :: r).length
    rw [show w - (l ++ r).length = n + 2 by
      simp only [n, List.length_append, List.length_cons]; omega] at q
    simp only [List.map_append, List.append_assoc, List.replicate_succ] at q
    have v := PortRows.close (l.map some) (r.map some) (List.replicate n none) a q
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    refine .slack ?_ v
    have hmul := Nat.mul_le_mul_left (5 * w + 4) (show 6 * S.card + (l ++ r).length + 1 ≤
        6 * S.card + (l ++ a :: a :: r).length by
      simp only [List.length_append, List.length_cons]; omega)
    rw [Nat.mul_succ] at hmul
    rw [List.length_map]
    omega

end StatMech.Lattice
