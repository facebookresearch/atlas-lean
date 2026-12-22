/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
public import CSLibExt.Computability.Complexity.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold

/-!
# Polynomial time for non-branching orientation constraints

The NOOS decision problem is in `P` and rejects malformed bitstrings. It accepts exactly when the
assembly points are pairwise distinct, each constraint has positive natural weight and both
endpoints in the assembly, each scaffold has at most two distinct constraint neighbors, and some
non-conflicting realization reaches `K`.

## References

* [S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, *Orienting Ordered Scaffolds:
  Complexity and Algorithms* (§3.5, Theorem 14)][aganezov2019orienting]
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted

open MetaMathlibExt.ComplexityTheory.PolyTime (len_pair len_cons)

/-! ### Maximization on a graph of binary score tables -/

section Elim

-- A row stores the endpoint labels and its four scores, with `false` before `true`.
private abbrev Table := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev Row := ℕ × ℕ × Table
private abbrev Rows := List Row
private abbrev Bits := ℕ → Bool

private def entry (r : Row) (x y : Bool) : ℕ :=
  let p := if x then r.2.2.2 else r.2.2.1
  if y then p.2 else p.1

private def score (F : Rows) (s : Bits) : ℕ :=
  (F.map fun r => entry r (s r.1) (s r.2.1)).sum

private def touches (v : ℕ) (r : Row) : Bool := v == r.1 || v == r.2.1

private def others (F : Rows) (v : ℕ) : List ℕ :=
  F.flatMap fun r => if r.1 = v ∧ r.2.1 ≠ v then [r.2.1]
    else if r.2.1 = v ∧ r.1 ≠ v then [r.1] else []

private theorem mem_others (F : Rows) (v u : ℕ) :
    u ∈ others F v ↔ u ≠ v ∧ ∃ r ∈ F, (r.1 = v ∧ r.2.1 = u) ∨ (r.1 = u ∧ r.2.1 = v) := by
  simp only [others, List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, hu⟩
    split_ifs at hu with h g <;> simp_all <;> grind
  · rintro ⟨hu, r, hr, h | h⟩ <;> exact ⟨r, hr, by simp_all⟩

private def first (F : Rows) (v : ℕ) := (others F v).headD v
private def second (F : Rows) (v : ℕ) :=
  ((others F v).filter fun j => j != first F v).headD (first F v)

-- Eliminate one scaffold by maximizing its bucket over both bits. The remaining table has
-- at most two distinct endpoints, even when elimination shortens a cycle to a parallel edge.
private def elim (F : Rows) (v : ℕ) : Rows :=
  let a := first F v
  let b := second F v
  let bucket := F.filter (touches v)
  let val (x y : Bool) :=
    let side (z : Bool) := score bucket (fun j => if j = v then z else if j = a then x else y)
    max (side false) (side true)
  (a, b, (val false false, val false true), (val true false, val true true)) ::
    F.filter (fun r => !(touches v r))

private def Thin (F : Rows) : Prop := ∀ v, (others F v).toFinset.card ≤ 2

private theorem score_split (F : Rows) (v : ℕ) (s : Bits) :
    score F s = score (F.filter (touches v)) s + score (F.filter (fun r => !(touches v r))) s := by
  induction F with
  | nil => rfl
  | cons r F ih => cases h : touches v r <;> simp_all [score, Nat.add_assoc, Nat.add_left_comm]

private theorem cover (F : Rows) (v : ℕ) (thin : Thin F) {u : ℕ} (hu : u ∈ others F v) :
    u = first F v ∨ u = second F v := by
  let l := others F v
  let a := first F v
  let b := second F v
  change u = a ∨ u = b
  by_contra! hn
  have head_mem {l : List ℕ} {u : ℕ} (hu : u ∈ l) (d : ℕ) : l.headD d ∈ l := by
    cases l <;> simp_all
  have ha : a ∈ l := head_mem hu v
  let m := l.filter (fun j => j != a)
  have hu' : u ∈ m := List.mem_filter.mpr ⟨hu, by simpa using hn.1⟩
  have hb : b ∈ m := head_mem hu' a
  have ⟨hbl, hba⟩ := List.mem_filter.mp hb
  have hba' : b ≠ a := by simpa using hba
  have hs : ({a, b, u} : Finset ℕ) ⊆ l.toFinset := by
    simpa [Finset.insert_subset_iff] using ⟨ha, hbl, hu⟩
  have hc := (Finset.card_le_card hs).trans (thin v)
  simp [Ne.symm hba', Ne.symm hn.1, Ne.symm hn.2] at hc

private theorem score_congr {F : Rows} {s t : Bits}
    (h : ∀ r ∈ F, s r.1 = t r.1 ∧ s r.2.1 = t r.2.1) : score F s = score F t := by
  unfold score
  congr 1
  exact List.map_congr_left fun r hr => by rw [(h r hr).1, (h r hr).2]

private def commitBit (s : Bits) (v : ℕ) (z : Bool) : Bits := fun j => if j = v then z else s j

private theorem elim_step (F : Rows) (v : ℕ) (thin : Thin F) (s : Bits) :
    score (elim F v) s = max (score F (commitBit s v false)) (score F (commitBit s v true)) := by
  let a := first F v
  let b := second F v
  let B := F.filter (touches v)
  let R := F.filter fun r => !(touches v r)
  let tab (x y : Bool) := max (score B (fun j => if j = v then false else if j = a then x else y))
    (score B (fun j => if j = v then true else if j = a then x else y))
  change score ((a, b, (tab false false, tab false true), (tab true false, tab true true))
      :: R) s = _
  have ent : entry (a, b, (tab false false, tab false true), (tab true false, tab true true))
      (s a) (s b) =
      tab (s a) (s b) := by cases s a <;> cases s b <;> rfl
  have p (r : Row) (hr : r ∈ B) {j : ℕ} (hj : j = r.1 ∨ j = r.2.1) : j = v ∨ j = a ∨ j = b := by
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hr
    by_cases he : j = v
    · exact Or.inl he
    · apply Or.inr
      apply cover F v thin
      apply (mem_others F v j).mpr
      refine ⟨he, r, hm, ?_⟩
      simp [touches] at ht
      grind
  have eqB (z : Bool) : score B (fun j => if j = v then z else if j = a then s a else s b) =
      score B (commitBit s v z) := by
    apply score_congr
    intro r hr
    have atEnd (j : ℕ) (hj : j = r.1 ∨ j = r.2.1) :
        (if j = v then z else if j = a then s a else s b) = commitBit s v z j := by
      rcases p r hr hj with h | h | h <;> rw [h] <;> simp [commitBit]; grind
    exact ⟨atEnd _ (Or.inl rfl), atEnd _ (Or.inr rfl)⟩
  have eqR (z : Bool) : score R (commitBit s v z) = score R s := by
    apply score_congr
    intro r hr
    have h := (List.mem_filter.mp hr).2
    simp [touches] at h
    simp [commitBit, Ne.symm h.1, Ne.symm h.2]
  change entry _ (s a) (s b) + score R s = _
  rw [ent, score_split F v (commitBit s v false), score_split F v (commitBit s v true)]
  change tab (s a) (s b) + score R s = max (_ + score R _) (_ + score R _)
  simp only [tab, eqB, eqR, max_add_add_right, B]

private theorem others_symm {F : Rows} {u w : ℕ} (h : w ∈ others F u) : u ∈ others F w := by
  rw [mem_others] at h ⊢
  obtain ⟨hne, r, hr, he⟩ := h
  exact ⟨hne.symm, r, hr, he.symm⟩

private theorem ends_of_distinct {F : Rows} {v : ℕ} (h : first F v ≠ second F v) :
    first F v ∈ others F v ∧ second F v ∈ others F v := by
  let l := others F v
  have hne {l : List ℕ} {d : ℕ} (hh : d ≠ l.headD d) : l.headD d ∈ l := by
    cases l <;> simp_all
  have h2 := List.mem_filter.mp (hne h)
  suffices h1 : ∀ (l : List ℕ) (x : ℕ), x ∈ l → l.headD v ∈ l from ⟨h1 _ _ h2.1, h2.1⟩
  intro l x hx
  cases l <;> simp_all

private theorem new_neighbor {F : Rows} {v u j : ℕ} (h : j ∈ others (elim F v) u) :
    (j ∈ others F u ∧ j ≠ v) ∨
      (first F v ≠ second F v ∧ ((u = first F v ∧ j = second F v) ∨
        (u = second F v ∧ j = first F v))) := by
  obtain ⟨hne, r, hr, he⟩ := (mem_others _ _ _).mp h
  rcases (List.mem_cons.mp hr) with rfl | hr
  · right
    dsimp at he
    grind
  · obtain ⟨hm, ht⟩ := List.mem_filter.mp hr
    simp [touches] at ht
    exact Or.inl ⟨(mem_others _ _ _).mpr ⟨hne, r, hm, he⟩, by grind⟩

private theorem elim_thin (F : Rows) (v : ℕ) (thin : Thin F) : Thin (elim F v) := by
  intro u
  let S := (others F u).toFinset
  let T := (others (elim F v) u).toFinset
  have hi {j : ℕ} (hj : j ∈ T) := new_neighbor (List.mem_toFinset.mp hj)
  by_cases sub : T ⊆ S
  · exact (Finset.card_le_card sub).trans (thin u)
  · obtain ⟨j, hj, hn⟩ := Finset.not_subset.mp sub
    have hx := hi hj
    have hn' : j ∉ others F u := by simpa [S] using hn
    rcases hx with h | ⟨hd, he⟩
    · exact (hn' h.1).elim
    · have ⟨ha, hb⟩ := ends_of_distinct hd
      have hu : u ∈ others F v := by rcases he with h | h <;> simp [h.1, ha, hb]
      have hvs : v ∈ S := List.mem_toFinset.mpr (others_symm hu)
      have hsub : T ⊆ insert j (S.erase v) := by
        intro t ht
        rcases hi ht with ⟨ho, hnv⟩ | ⟨_, ht'⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnv, List.mem_toFinset.mpr ho⟩)
        · apply Finset.mem_insert.mpr
          exact Or.inl (by grind)
      exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans
        ((Finset.card_erase_add_one hvs).le.trans (thin u))

private theorem fold_threshold (vs : List ℕ) (F : Rows) (s : Bits) (K : ℕ) (thin : Thin F) :
    K ≤ score (vs.foldl elim F) s ↔
      ∃ t : Bits, (∀ i ∉ vs, t i = s i) ∧ K ≤ score F t := by
  induction vs generalizing F with
  | nil =>
    simp only [List.foldl_nil, List.not_mem_nil, not_false_eq_true, forall_true_left]
    constructor
    · exact fun h => ⟨s, fun _ => rfl, h⟩
    · rintro ⟨t, ht, h⟩
      rwa [funext ht] at h
  | cons v vs ih =>
    rw [List.foldl_cons, ih (elim F v) (elim_thin F v thin)]
    constructor
    · rintro ⟨t, ht, hk⟩
      rw [elim_step F v thin, le_max_iff] at hk
      obtain ⟨z, hz⟩ : ∃ z, K ≤ score F (commitBit t v z) :=
        hk.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
      refine ⟨commitBit t v z, fun i hi => ?_, hz⟩
      simp only [List.mem_cons, not_or] at hi
      simp [commitBit, hi.1, ht i hi.2]
    · rintro ⟨t, ht, hk⟩
      let u := commitBit t v (s v)
      have hu : commitBit u v (t v) = t := by
        funext i; by_cases h : i = v <;> simp [u, commitBit, h]
      refine ⟨u, fun i hi => ?_, ?_⟩
      · by_cases h : i = v
        · simp [u, commitBit, h]
        · exact (ite_eq_right h).trans (ht i (by simp [hi, h]))
      · rw [elim_step F v thin, le_max_iff]
        have hw : K ≤ score F (commitBit u v (t v)) := hu.symm ▸ hk
        cases h : t v with
        | false => exact Or.inl (h ▸ hw)
        | true => exact Or.inr (h ▸ hw)

private def vertices (F : Rows) := F.flatMap fun r => [r.1, r.2.1]

private def best (F : Rows) := score ((vertices F).foldl elim F) fun _ => false

private theorem best_spec (F : Rows) (thin : Thin F) (K : ℕ) :
    K ≤ best F ↔ ∃ t : Bits, K ≤ score F t := by
  rw [best, fold_threshold _ _ _ _ thin]
  constructor
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  · rintro ⟨t, ht⟩
    let s : Bits := fun i => if i ∈ vertices F then t i else false
    refine ⟨s, fun i hi => ite_eq_right hi, ?_⟩
    suffices score F s = score F t by rwa [this]
    apply score_congr
    intro r hr
    have he : r.1 ∈ vertices F ∧ r.2.1 ∈ vertices F := by
      constructor <;> exact List.mem_flatMap.mpr ⟨r, hr, by simp⟩
    exact ⟨ite_eq_left he.1, ite_eq_left he.2⟩

end Elim

/-! ### Encoded size of the elimination state -/

section Cost

open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt BitstringEncoding

private def fits (w : ℕ) (r : Row) :=
  r.1.size ≤ w ∧ r.2.1.size ≤ w ∧ ∀ x y, (entry r x y).size ≤ w

private theorem fits_mono {b c : ℕ} {r : Row} (h : fits b r) (hw : b ≤ c) : fits c r :=
  ⟨h.1.trans hw, h.2.1.trans hw, fun x y => (h.2.2 x y).trans hw⟩

private theorem size_add_bound {m n w : ℕ} (hm : m.size ≤ w) (hn : n.size ≤ w) :
    (m + n).size ≤ w + 1 := by
  apply Nat.size_le.mpr
  rw [pow_succ]
  have := Nat.size_le.mp hm
  have := Nat.size_le.mp hn
  omega

private theorem score_size (F : Rows) (w : ℕ) (s : Bits) (h : ∀ r ∈ F, fits w r) :
    (score F s).size ≤ w + F.length := by
  induction F with
  | nil => simp [score]
  | cons r l ih =>
    have hr := (h r List.mem_cons_self).2.2 (s r.1) (s r.2.1)
    have hl := ih fun r' hr' => h r' (List.mem_cons_of_mem _ hr')
    change (entry r (s r.1) (s r.2.1) + score l s).size ≤ w + (l.length + 1)
    exact size_add_bound (w := w + l.length) (by omega) hl

private theorem elim_size (F : Rows) (w v : ℕ) (hv : v.size ≤ w) (h : ∀ r ∈ F, fits w r) :
    ∀ r ∈ elim F v, fits (w + F.length) r := by
  have ho (u : ℕ) (hu : u ∈ others F v) : u.size ≤ w := by
    obtain ⟨_, r, hr, h₁|h₂⟩ := (mem_others _ _ _).mp hu
    · exact h₁.2 ▸ (h r hr).2.1
    · exact h₂.1 ▸ (h r hr).1
  have head_size (l : List ℕ) (d : ℕ) (hd : d.size ≤ w) (hl : ∀ j ∈ l, j.size ≤ w) :
      (l.headD d).size ≤ w := by cases l <;> simp_all
  have h1 : (first F v).size ≤ w := head_size _ v hv ho
  have h2 : (second F v).size ≤ w := head_size _ _ h1 fun u hu => ho u (List.mem_filter.mp hu).1
  let B := F.filter (touches v)
  have hs (s : Bits) : (score B s).size ≤ w + F.length := by
    have hlen : B.length ≤ F.length := List.length_filter_le _ _
    exact (score_size B w s fun r hr => h r (List.mem_filter.mp hr).1).trans (by omega)
  have hm (s t : Bits) : (max (score B s) (score B t)).size ≤ w + F.length := by
    rcases le_total (score B s) (score B t) with ha | ha
    · simpa only [max_eq_right ha] using hs t
    · simpa only [max_eq_left ha] using hs s
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · refine ⟨by exact h1.trans (by omega), by exact h2.trans (by omega), ?_⟩
    intro x y
    cases x <;> cases y <;> apply hm
  · exact fits_mono (h _ (List.mem_filter.mp hr).1) (by omega)

private abbrev width {α : Type} [BitstringEncoding α] (a : α) := (bitEncode a).length

private theorem width_mem {α : Type} [BitstringEncoding α] {a : α} {l : List α} (h : a ∈ l) :
    width a ≤ width l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [width, len_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h <;> grind

private theorem row_bounds (r : Row) : fits (width r) r ∧
    ∀ b, fits b r → width r ≤ 20*(b + 1) := by
  rcases r with ⟨i, j, ⟨a, b⟩, c, d⟩
  simp only [len_pair, width, MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
  constructor
  · refine ⟨by dsimp; omega, by dsimp; omega, ?_⟩
    intro x y
    cases x <;> cases y <;> simp [entry] <;> omega
  · intro w ⟨hi, hj, h⟩
    have h1 := h false false
    have h2 := h false true
    have h3 := h true false
    have h4 := h true true
    change i.size ≤ w at hi
    change j.size ≤ w at hj
    change a.size ≤ w at h1
    change b.size ≤ w at h2
    change c.size ≤ w at h3
    change d.size ≤ w at h4
    omega

private theorem rows_width (F : Rows) (b : ℕ) (h : ∀ r ∈ F, fits b r) :
    width F ≤ F.length * (41 * (b + 1)) := by
  induction F with
  | nil => simp [width, PolyRaw.encode_nil]
  | cons r F ih =>
    have h1 := (row_bounds r).2 b (h r List.mem_cons_self)
    have h2 := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    simp only [width, len_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at h1 h2 ⊢
    omega

private theorem fold_bounds (F : Rows) (l : List ℕ) (n w cap : ℕ) (hn : F.length + l.length ≤ cap)
    (hi : ∀ r ∈ F, fits w r) (hv : ∀ v ∈ l, v.size ≤ n) (hw : n ≤ w) :
    (l.foldl elim F).length ≤ cap ∧ ∀ r ∈ l.foldl elim F, fits (w + cap * l.length) r := by
  induction l generalizing F w with
  | nil => simpa using And.intro hn hi
  | cons v l ih =>
    have ht : (elim F v).length ≤ F.length + 1 := by
      dsimp [elim]
      exact Nat.succ_le_succ (List.length_filter_le _ _)
    have hstep := elim_size F w v ((hv _ List.mem_cons_self).trans hw) hi
    have h := ih (elim F v) (w + cap) (by simp at hn; omega)
      (fun r hr => fits_mono (hstep r hr) (by simp at hn; omega))
      (fun j hj => hv j (List.mem_cons_of_mem _ hj)) (by omega)
    simpa only [List.foldl_cons, List.length_cons, Nat.mul_succ, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using h

private theorem fold_encoded_bound (F : Rows) (l : List ℕ) : width (l.foldl elim F) ≤
    (Polynomial.C 200 * (Polynomial.X + 1)^3 : Polynomial ℕ).eval (width (F, l)) := by
  let n := width (F, l)
  have hlen : F.length + l.length ≤ 2 * n := by
    have h1 := PolyRaw.length_le_encode_list F
    have h2 := PolyRaw.length_le_encode_list l
    change F.length ≤ width F at h1
    change l.length ≤ width l at h2
    simp only [n, width, len_pair] at h1 h2 ⊢
    omega
  have hF : width F ≤ n := by simp only [n, width, len_pair]; omega
  have hl : width l ≤ n := by simp only [n, width, len_pair]; omega
  have hs := fold_bounds F l n n (2 * n) hlen (fun r hr =>
    fits_mono (row_bounds r).1 ((width_mem hr).trans hF))
    (fun v hv => by simpa [width] using (width_mem hv).trans hl) le_rfl
  have hsize := rows_width _ _ hs.2
  have hl' : l.length ≤ n := (PolyRaw.length_le_encode_list l).trans hl
  have hmax : (l.foldl elim F).length * (41 * (n + 2 * n * l.length + 1)) ≤
      2 * n * (41 * (n + 2 * n * n + 1)) := by gcongr; exact hs.1
  refine hsize.trans (hmax.trans ?_)
  change _ ≤ (Polynomial.C 200 * (Polynomial.X + 1)^3 : Polynomial ℕ).eval n
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  nlinarith only [Nat.zero_le n, Nat.zero_le (n * n), Nat.zero_le (n * n * n)]

end Cost

/-! ### Representing all feasible realizations by independent scaffold flips -/

section Endpoint

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation

variable {S : Type} [LinearOrder S] {k : ℕ}

private def turn (f : S → Bool) (e : Extremity S) : Extremity S :=
  (e.1, e.2 ^^ f e.1)

private def twist (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool) (f : S → Bool)
    (i : Fin k) : Bool × Bool := ((q i).1 ^^ f (A i).fst, (q i).2 ^^ f (A i).snd)

omit [LinearOrder S] in
private theorem turn_injective (f : S → Bool) : Function.Injective (turn f) := by
  have h (x : Extremity S) : turn f (turn f x) = x := by
    rcases x with ⟨s, b⟩
    cases b <;> cases hf : f s <;> simp [turn, hf]
  exact (show Function.LeftInverse (turn f) (turn f) from h).injective

private theorem twist_left (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool)
    (f : S → Bool) (i : Fin k) :
    leftEnd (A i) (twist A q f i) = turn f (leftEnd (A i) (q i)) := rfl

private theorem twist_right (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool)
    (f : S → Bool) (i : Fin k) :
    rightEnd (A i) (twist A q f i) = turn f (rightEnd (A i) (q i)) := by
  simp only [rightEnd, turn, twist, Prod.mk.injEq, true_and]
  cases (q i).2 <;> cases f (A i).snd <;> rfl

private theorem twist_partner (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool)
    (f : S → Bool) (e : Extremity S) :
    partner A (twist A q f) (turn f e) = (partner A q e).map (turn f) := by
  simp only [partner, List.map_findSome?, twist_left, twist_right, (turn_injective f).eq_iff]
  congr 1
  funext i
  simp only [Function.comp_apply]
  split_ifs <;> rfl

private theorem twist_departure (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool)
    (f : S → Bool) (e : Extremity S) (t : ℕ) :
    departure A (twist A q f) (turn f e) t = (departure A q e t).map (turn f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [departure, ih]
    cases h : departure A q e t with
    | none => rfl
    | some d =>
      simp only [Option.map_some, Option.bind_some, twist_partner]
      cases p : partner A q d with
      | none => rfl
      | some a =>
        rcases a with ⟨s, b⟩
        cases b <;> cases hf : f s <;> simp [turn, hf]

private theorem twist_arrival (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool)
    (f : S → Bool) (e : Extremity S) (t : ℕ) :
    arrival A (twist A q f) (turn f e) t = (arrival A q e t).map (turn f) := by
  simp only [arrival, twist_departure]
  cases h : departure A q e t with
  | none => rfl
  | some d => exact twist_partner A q f d

private theorem twist_oriented_iff (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool)
    (f : S → Bool) (o : AssemblyPoint S) (b : Bool × Bool) :
    IsConsistentOriented A (twist A q f) o b ↔
      IsConsistentOriented A q o (b.1 ^^ f o.fst, b.2 ^^ f o.snd) := by
  let c := (b.1 ^^ f o.fst, b.2 ^^ f o.snd)
  have hl : leftEnd o b = turn f (leftEnd o c) := by
    dsimp [leftEnd, turn, c]
    cases b.1 <;> cases f o.fst <;> rfl
  have hr : rightEnd o b = turn f (rightEnd o c) := by
    dsimp [rightEnd, turn, c]
    cases b.2 <;> cases f o.snd <;> rfl
  change (∃ t, arrival A (twist A q f) (leftEnd o b) t = some (rightEnd o b)) ↔
    ∃ t, arrival A q (leftEnd o c) t = some (rightEnd o c)
  rw [hl, hr]
  apply exists_congr
  intro t
  rw [twist_arrival]
  cases h : arrival A q (leftEnd o c) t <;> simp [(turn_injective f).eq_iff]

private def usedAt (p : AssemblyPoint S) (z : Bool × Bool) (s : S) : Bool :=
  if p.fst = s then z.1 else !z.2

private theorem distinct_ends {A : Fin k → AssemblyPoint S} {q : Fin k → Bool × Bool}
    (hq : IsNonConflictingRealization A q) {s : S} {i j : Fin k} (hij : i ≠ j)
    (hi : Involves s (A i)) (hj : Involves s (A j)) :
    usedAt (A i) (q i) s ≠ usedAt (A j) (q j) s := by
  have hn := hq.2 i j hij
  unfold OrientedConflict leftEnd rightEnd at hn
  unfold usedAt
  obtain hl := (A i).fst_lt_snd.ne
  obtain hr := (A j).fst_lt_snd.ne
  rcases hi with hi | hi <;> rcases hj with hj | hj <;> grind

private def earlier (A : Fin k → AssemblyPoint S) (i : Fin k) (s : S) : Bool :=
  decide (∃ j : Fin k, j < i ∧ Involves s (A j))

-- The first incidence at a scaffold uses one extremity; in a non-conflicting realization its
-- only possible other incidence uses the opposite one. A single flip exchanges the two.
private def base (A : Fin k → AssemblyPoint S) (i : Fin k) : Bool × Bool :=
  (earlier A i (A i).fst, !earlier A i (A i).snd)

private theorem exists_twist {A : Fin k → AssemblyPoint S} {q : Fin k → Bool × Bool}
    (hq : IsNonConflictingRealization A q) : ∃ σ, q = twist A (base A) σ := by
  classical
  let inc (s : S) := Finset.univ.filter fun i => Involves s (A i)
  let σ (s : S) := if h : (inc s).Nonempty then
    usedAt (A ((inc s).min' h)) (q ((inc s).min' h)) s else false
  have hbit (s : S) (i : Fin k) (hi : Involves s (A i)) :
      usedAt (A i) (q i) s = (earlier A i s ^^ σ s) := by
    have hmem : i ∈ inc s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hne : (inc s).Nonempty := ⟨i, hmem⟩
    let j := (inc s).min' hne
    have him : j ∈ inc s := Finset.min'_mem _ hne
    have hj : Involves s (A j) := (Finset.mem_filter.mp him).2
    have hjle : j ≤ i := Finset.min'_le _ _ hmem
    have hσ : σ s = usedAt (A j) (q j) s := dite_eq_left hne
    by_cases he : i = j
    · have hearly : earlier A i s = false := by
        apply decide_eq_false
        rintro ⟨l, hl, hs⟩
        have hlm : l ∈ inc s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
        have hmin : j ≤ l := Finset.min'_le (inc s) l hlm
        exact (not_lt_of_ge (he.symm ▸ hmin)) hl
      rw [hearly, hσ, he]
      simp
    · have hearly : earlier A i s = true := decide_eq_true ⟨j, lt_of_le_of_ne hjle (Ne.symm he), hj⟩
      have hn := distinct_ends hq he hi hj
      rw [hearly, hσ]
      revert hn
      cases usedAt (A i) (q i) s <;> cases usedAt (A j) (q j) s <;> decide
  refine ⟨σ, ?_⟩
  funext i
  have hl := hbit (A i).fst i (Or.inl rfl)
  have hr := hbit (A i).snd i (Or.inr rfl)
  simp only [usedAt] at hl
  simp only [usedAt, ite_eq_right (A i).fst_lt_snd.ne] at hr
  apply Prod.ext hl
  change (q i).2 = (!earlier A i (A i).snd ^^ σ (A i).snd)
  revert hr
  cases (q i).2 <;> cases earlier A i (A i).snd <;> cases σ (A i).snd <;> decide

private def allowed (A : Fin k → AssemblyPoint S) (s : S) (z : Bool) : Bool :=
  decide (∀ i, ((A i).fst = s → ((A i).fstOrient = none ∨
    (A i).fstOrient = some ((base A i).1 ^^ z))) ∧ ((A i).snd = s → ((A i).sndOrient = none ∨
    (A i).sndOrient = some ((base A i).2 ^^ z))))

private theorem allowed_iff (A : Fin k → AssemblyPoint S) (f : S → Bool) :
    (∀ s, allowed A s (f s) = true) ↔ IsRealization A (twist A (base A) f) := by
  simp only [allowed, decide_eq_true_eq, IsRealization, realizations, Finset.mem_filter,
    Finset.mem_univ, true_and, twist]
  constructor
  · intro h i
    exact ⟨(h _ i).1 rfl, (h _ i).2 rfl⟩
  · intro h s i
    exact ⟨fun he => he ▸ (h i).1, fun he => he ▸ (h i).2⟩

private def project (A : Fin k → AssemblyPoint S) (s : S) (z : Bool) :=
  if allowed A s z then z else !z

private theorem projected_valid (A : Fin k → AssemblyPoint S) (f g : S → Bool)
    (hg : IsNonConflictingRealization A (twist A (base A) g)) :
    IsNonConflictingRealization A (twist A (base A) fun s => project A s (f s)) := by
  have h := (allowed_iff A g).mpr hg.1
  constructor
  · apply (allowed_iff A _).mp
    intro s
    have hh := h s
    unfold project
    split
    · assumption
    · rename_i hz
      have hne : f s ≠ g s := fun he => hz (he.symm ▸ hh)
      have he : (!f s) = g s := by
        revert hne
        cases f s <;> cases g s <;> decide
      simpa only [he] using hh
  · intro i j hne
    have hnc := hg.2 i j hne
    simp only [OrientedConflict, twist_left, twist_right, (turn_injective _).eq_iff] at hnc ⊢
    exact hnc

private theorem projected_fixed (A : Fin k → AssemblyPoint S) (f : S → Bool)
    (h : IsRealization A (twist A (base A) f)) : (fun s => project A s (f s)) = f := by
  funext s
  simp [project, (allowed_iff A f).mpr h s]

end Endpoint

/-! ### A finite horizon for the alternating walk -/

section Bounded

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
open Finset

private theorem hit_bounded {α : Type} (seq : ℕ → α) (f : α → α)
    (step : ∀ n, seq (n + 1) = f (seq n)) (U : Finset α) (hU : ∀ n, seq n ∈ U)
    (target : α) (hit : ∃ n, seq n = target) : ∃ n < U.card, seq n = target := by
  classical
  let m := Nat.find hit
  have he : seq m = target := Nat.find_spec hit
  have shift (i j : ℕ) (h : seq i = seq j) (t : ℕ) : seq (i + t) = seq (j + t) := by
    induction t with
    | zero => exact h
    | succ t ih => rw [← Nat.add_assoc, ← Nat.add_assoc, step, step, ih]
  have hlt (i j : ℕ) (hij : i < j) (hj : j ≤ m) : seq i ≠ seq j := by
    intro e
    have e' := shift i j e (m - j)
    rw [Nat.add_sub_of_le hj, he] at e'
    have hmin := Nat.find_min' hit e'
    change m ≤ _ at hmin
    omega
  have bound := Finset.card_le_card_of_injOn (s := range (m + 1)) (t := U) seq
    (fun i _ => hU i) (by
      intro i hi j hj e
      change i ∈ range (m + 1) at hi
      change j ∈ range (m + 1) at hj
      simp only [mem_range] at hi hj
      rcases lt_trichotomy i j with h | h | h
      · exact (hlt i j h (by omega) e).elim
      · exact h
      · exact (hlt j i h (by omega) e.symm).elim)
  exact ⟨m, by simpa using bound, he⟩

variable {S : Type} [LinearOrder S] {k : ℕ}

private theorem arrival_bounded (A : Fin k → AssemblyPoint S) (q : Fin k → Bool × Bool)
    (e v : Extremity S) : (∃ t, arrival A q e t = some v) ↔
      ∃ t < 2 * k + 1, arrival A q e t = some v := by
  classical
  refine ⟨fun h => ?_, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩
  let L := (univ : Finset (Fin k)).image (fun i => some (leftEnd (A i) (q i)))
  let R := (univ : Finset (Fin k)).image (fun i => some (rightEnd (A i) (q i)))
  let U := insert (none : Option (Extremity S)) (L ∪ R)
  have hU (n : ℕ) : arrival A q e n ∈ U := by
    unfold arrival
    cases hd : departure A q e n with
    | none => exact mem_insert_self _ _
    | some d =>
      change partner A q d ∈ U
      cases hp : partner A q d with
      | none => exact mem_insert_self _ _
      | some z =>
        obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some hp
        apply mem_insert_of_mem
        split_ifs at hi with hl hr
        · exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, hi⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, hi⟩)
  have hcard : U.card ≤ 2 * k + 1 := calc
    _ ≤ (L ∪ R).card + 1 := card_insert_le _ _
    _ ≤ (L.card + R.card) + 1 := by gcongr; exact card_union_le _ _
    _ ≤ k + k + 1 := by
      have hL : L.card ≤ k := by
        simpa [L] using
          (Finset.card_image_le (s := univ) (f := fun i => some (leftEnd (A i) (q i))))
      have hR : R.card ≤ k := by
        simpa [R] using
          (Finset.card_image_le (s := univ) (f := fun i => some (rightEnd (A i) (q i))))
      omega
    _ = _ := by omega
  let f (z : Option (Extremity S)) := (z.map (fun a => (a.1, !a.2))).bind (partner A q)
  obtain ⟨t, ht, he⟩ := hit_bounded (arrival A q e) f (fun _ => rfl) U hU (some v) h
  exact ⟨t, ht.trans_le hcard, he⟩

end Bounded

/-! ### From weighted points to score tables -/

section Model

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation

variable {k : ℕ}
private def agrees (A : Fin k → AssemblyPoint ℕ) (o : AssemblyPoint ℕ) (x y : Bool) : Bool :=
  decide (∃ b ∈ realizations o, ∃ t : Fin (2 * k + 1),
    let c := (b.1 ^^ project A o.fst x, b.2 ^^ project A o.snd y)
    arrival A (base A) (leftEnd o c) t = some (rightEnd o c))

private def realize (A : Fin k → AssemblyPoint ℕ) (s : Bits) :=
  twist A (base A) fun j => project A j (s j)

private theorem agrees_spec (A : Fin k → AssemblyPoint ℕ) (s : Bits) (o : AssemblyPoint ℕ) :
    agrees A o (s o.fst) (s o.snd) = true ↔ IsConsistent A (realize A s) o := by
  simp only [agrees, decide_eq_true_eq, IsConsistent, realize, twist_oriented_iff]
  unfold IsConsistentOriented
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  rw [arrival_bounded A (base A)]
  exact ⟨fun ⟨t, h⟩ => ⟨t, t.isLt, h⟩, fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩⟩

private def makeRow (A : Fin k → AssemblyPoint ℕ) (p : AssemblyPoint ℕ × ℕ) : Row :=
  let val (x y : Bool) := if agrees A p.1 x y then p.2 else 0
  (p.1.fst, p.1.snd, (val false false, val false true), (val true false, val true true))

private theorem row_spec (A : Fin k → AssemblyPoint ℕ) (s : Bits) (p : AssemblyPoint ℕ × ℕ) :
    entry (makeRow A p) (s p.1.fst) (s p.1.snd) =
      (if agrees A p.1 (s p.1.fst) (s p.1.snd) then p.2 else 0) := by
  cases s p.1.fst <;> cases s p.1.snd <;> rfl

private theorem score_value (A : Fin k → AssemblyPoint ℕ) (Os : List (AssemblyPoint ℕ × ℕ))
    (s : Bits) : (score (Os.map (makeRow A)) s : ℝ) =
      oosValue A (fun l : Fin Os.length => (Os.get l).1) (fun l => ((Os.get l).2 : ℝ))
        (realize A s) := by
  classical
  unfold score oosValue
  rw [List.map_map]
  let f (p : AssemblyPoint ℕ × ℕ) := entry (makeRow A p) (s p.1.fst) (s p.1.snd)
  change ((Os.map f).sum : ℝ) = _
  have hmap : Os.map f = List.ofFn (fun l : Fin Os.length => f (Os.get l)) := by simp
  rw [hmap, Fin.sum_ofFn, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro l _
  dsimp only [f]
  rw [row_spec]
  split_ifs with ha hc hc <;> simp_all [agrees_spec]

private theorem graph_neighbors (A : Fin k → AssemblyPoint ℕ) (Os : List (AssemblyPoint ℕ × ℕ))
    (v : ℕ) :
    (contractedOrderGraph (fun l : Fin Os.length => (Os.get l).1)).neighborSet v =
      ((others (Os.map (makeRow A)) v).toFinset : Set ℕ) := by
  ext u
  simp only [SimpleGraph.mem_neighborSet, contractedOrderGraph, SimpleGraph.fromRel_adj,
    Finset.mem_coe, List.mem_toFinset, mem_others, List.mem_map]
  constructor
  · rintro ⟨hne, ⟨l, hl⟩ | ⟨l, hl⟩⟩
    · exact ⟨hne.symm, _, ⟨_, List.get_mem _ _, rfl⟩, Or.inl hl⟩
    · exact ⟨hne.symm, _, ⟨_, List.get_mem _ _, rfl⟩, Or.inr hl⟩
  · rintro ⟨hne, _, ⟨p, hp, rfl⟩, he⟩
    obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨hne.symm, he.elim (fun h => Or.inl ⟨l, h⟩) (fun h => Or.inr ⟨l, h⟩)⟩

private def thinCheck (F : Rows) :=
  (vertices F).all fun v => decide ((others F v).toFinset.card ≤ 2)

private theorem thinCheck_spec (F : Rows) : thinCheck F = true ↔ Thin F := by
  simp only [thinCheck, List.all_eq_true, decide_eq_true_eq, Thin]
  constructor
  · intro h v
    by_cases hv : v ∈ vertices F
    · exact h v hv
    · have he : others F v = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro j hj
        obtain ⟨_, r, hr, hs⟩ := (mem_others _ _ _).mp hj
        apply hv
        exact List.mem_flatMap.mpr ⟨r, hr, by grind⟩
      simp [he]
  · exact fun h v _ => h v

private theorem thin_iff (A : Fin k → AssemblyPoint ℕ) (Os : List (AssemblyPoint ℕ × ℕ)) :
    IsNonBranchingCOG Os ↔ Thin (Os.map (makeRow A)) := by
  simp only [IsNonBranchingCOG, Thin, graph_neighbors A Os, Set.ncard_coe_finset]

private def feasible (A : Fin k → AssemblyPoint ℕ) :=
  decide (IsNonConflictingRealization A (realize A (fun _ => false)))

private theorem optimal_spec (A : Fin k → AssemblyPoint ℕ) (Os : List (AssemblyPoint ℕ × ℕ))
    (K : ℕ) (thin : Thin (Os.map (makeRow A))) :
    (feasible A = true ∧ K ≤ best (Os.map (makeRow A))) ↔
      ∃ q, IsNonConflictingRealization A q ∧ (K : ℝ) ≤
        oosValue A (fun l : Fin Os.length => (Os.get l).1) (fun l => ((Os.get l).2 : ℝ)) q := by
  rw [best_spec _ thin, feasible, decide_eq_true_eq]
  constructor
  · rintro ⟨hvalid, s, hs⟩
    refine ⟨realize A s, projected_valid A _ _ hvalid, ?_⟩
    rw [← score_value]
    exact_mod_cast hs
  · rintro ⟨q, hq, hK⟩
    obtain ⟨s, rfl⟩ := exists_twist hq
    refine ⟨projected_valid A _ _ hq, s, ?_⟩
    have he := score_value A Os s
    rw [realize, projected_fixed A s hq.1] at he
    rw [← he] at hK
    exact_mod_cast hK

private def checkData (As : List (AssemblyPoint ℕ)) (Os : List (AssemblyPoint ℕ × ℕ)) (K : ℕ) :=
  let A := As.get
  let F := Os.map (makeRow A)
  thinCheck F && decide As.Nodup && (Os.all fun o =>
    decide (o.1.fst ∈ scaffolds A ∧ o.1.snd ∈ scaffolds A ∧ 0 < o.2)) &&
    feasible A && decide (K ≤ best F)

private theorem checkData_spec (As : List (AssemblyPoint ℕ))
    (Os : List (AssemblyPoint ℕ × ℕ)) (K : ℕ) :
    checkData As Os K = true ↔ IsNonBranchingCOG Os ∧ OOSAccepts As Os K := by
  simp only [checkData, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, thinCheck_spec,
    OOSAccepts, and_assoc]
  rw [← thin_iff]
  apply and_congr_right
  intro h
  exact and_congr_right fun _ => and_congr_right fun _ => optimal_spec _ _ _ ((thin_iff _ _).mp h)

private def noosCheck (i : OOSInstance) :=
  (decodeInstance i).elim false fun (As, Os, K) => checkData As Os K

private theorem noosCheck_spec (i : OOSInstance) : noosCheck i = true ↔
    ∃ As Os K, decodeInstance i = some (As, Os, K) ∧ IsNonBranchingCOG Os ∧ OOSAccepts As Os K := by
  cases h : decodeInstance i with
  | none => simp [noosCheck, h]
  | some y => obtain ⟨As, Os, K⟩ := y; simp [noosCheck, h, checkData_spec]

end Model

/-! ### Polynomial-time operations on tables -/

section Raw

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt BitstringEncoding

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

private theorem rawFst {f : α → β × γ} (hf : PolyRaw f) : PolyRaw fun a => (f a).1 :=
  hf.comp PolyRaw.fst
private theorem rawSnd {f : α → β × γ} (hf : PolyRaw f) : PolyRaw fun a => (f a).2 :=
  hf.comp PolyRaw.snd
private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a == g a := (hf.pair hg).comp PolyRaw.natEq
private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp PolyRaw.natLt
private theorem rawLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a ≤ g a) := (hf.pair hg).comp BinaryNatArith.natLe_raw
private theorem rawAdd {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a + g a := (hf.pair hg).comp BinaryNatArith.natAdd_raw
private theorem rawMax {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => max (f a) (g a) :=
  ((rawLe hf hg).ite hg hf).congr fun a => by simp [max_def]
private theorem rawNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw fun a => !f a :=
  PolyRaw.boolOp (fun b _ => !b) hf (PolyRaw.const false)
private theorem rawHead {l : α → List β} {d : α → β} (hl : PolyRaw l) (hd : PolyRaw d) :
    PolyRaw fun a => (l a).headD (d a) := by
  obtain ⟨H, hH, eH⟩ := hl
  obtain ⟨D, hD, eD⟩ := hd
  refine ⟨_, polyIte (hH.comp polyIsEmpty) hD (hH.comp polyFirstFrame), ?_⟩
  intro a
  simp only [Function.comp_apply, eH, eD]
  cases he : l a with
  | nil => rfl
  | cons b t =>
    rw [PolyRaw.encode_cons]
    have hne : (delimit (bitEncode b) ++ bitEncode t).isEmpty = false := by
      cases bitEncode b <;> rfl
    simp [hne]

private theorem rawFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun a : α × β => p a.1 a.2)) : PolyRaw (fun a => (l a).filter (p a)) := by
  apply (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (hp.ite (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr
  intro a
  induction l a with
  | nil => rfl
  | cons b l ih => cases h : p a b <;> simp [h, ih]

private theorem rawSum {l : α → List ℕ} (hl : PolyRaw l) : PolyRaw (fun a => (l a).sum) := by
  have hlen (c : ℕ) (l : List ℕ) : (l.foldl (· + ·) c).size ≤ c.size + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp [PolyRaw.encode_nil]
    | cons b l ih =>
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit,
        MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
      have he : (c + b).size ≤ max c.size b.size + 1 :=
        size_add_bound (le_max_left _ _) (le_max_right _ _)
      have := ih (c + b)
      omega
  have hfold := PolyRaw.foldl (f := fun p : ℕ × ℕ => p.1 + p.2) BinaryNatArith.natAdd_raw
    Polynomial.X (by
      intro c l
      rw [Polynomial.eval_X, len_pair]
      simpa using (hlen c l).trans (by simp; omega))
  exact (((PolyRaw.const 0).pair hl).comp hfold).congr fun a => List.sum_eq_foldl_nat.symm

private theorem rawNatIte {p : α → Prop} [DecidablePred p] {g h : α → β}
    (hp : PolyRaw (fun a => decide (p a))) (hg : PolyRaw g) (hh : PolyRaw h) :
    PolyRaw fun a => if p a then g a else h a :=
  (hp.ite hg hh).congr fun a => by simp

local macro "raw_step" : tactic => `(tactic| first
  | assumption | exact PolyRaw.id | apply PolyRaw.const | apply rawFst | apply rawSnd
  | apply PolyRaw.pair | apply PolyRaw.cons | apply rawEq | apply rawLt | apply rawLe
  | apply rawMax | apply rawAdd | apply rawNot | apply PolyRaw.ite
  | apply PolyRaw.boolOp Bool.and | apply PolyRaw.boolOp Bool.or | apply PolyRaw.boolOp Bool.xor)

private theorem rawTouches : PolyRaw (fun p : ℕ × Row => touches p.1 p.2) := by
  unfold touches
  repeat' raw_step

private theorem rawOthers : PolyRaw (fun p : Rows × ℕ => others p.1 p.2) := by
  unfold others
  apply PolyRaw.listFlatMap (hh := PolyRaw.fst)
  simp only [ite_and]
  repeat' first | apply rawNatIte | raw_step

private theorem rawScore {l : α → Rows} {s : α → ℕ → Bool} (hl : PolyRaw l)
    (hs : PolyRaw (fun p : α × ℕ => s p.1 p.2)) : PolyRaw fun a => score (l a) (s a) := by
  unfold score
  apply rawSum
  apply PolyRaw.listMap hl
  have hx : PolyRaw (fun p : α × Row => s p.1 p.2.1) :=
    (PolyRaw.fst.pair (rawFst PolyRaw.snd)).comp hs
  have hy : PolyRaw (fun p : α × Row => s p.1 p.2.2.1) :=
    (PolyRaw.fst.pair (rawFst (rawSnd PolyRaw.snd))).comp hs
  have table : PolyRaw (fun p : α × Row => p.2.2.2) := rawSnd (rawSnd PolyRaw.snd)
  have pair := hx.ite (rawSnd table) (rawFst table)
  exact hy.ite (rawSnd pair) (rawFst pair)

private theorem rawFirst : PolyRaw (fun p : Rows × ℕ => first p.1 p.2) :=
  rawHead rawOthers PolyRaw.snd

private theorem rawSecond : PolyRaw (fun p : Rows × ℕ => second p.1 p.2) := by
  unfold second
  apply rawHead _ rawFirst
  apply rawFilter rawOthers
  have ha := (PolyRaw.fst (α := Rows × ℕ) (β := ℕ)).comp rawFirst
  exact rawNot (rawEq PolyRaw.snd ha)

private theorem rawElim : PolyRaw (fun p : Rows × ℕ => elim p.1 p.2) := by
  let B (p : Rows × ℕ) := p.1.filter (touches p.2)
  have ht : PolyRaw (fun p : (Rows × ℕ) × Row => touches p.1.2 p.2) :=
    ((rawSnd PolyRaw.fst).pair PolyRaw.snd).comp rawTouches
  have hb : PolyRaw B := rawFilter PolyRaw.fst ht
  have hr := rawFilter (l := fun p : Rows × ℕ => p.1) (p := fun p r => !(touches p.2 r))
    PolyRaw.fst (rawNot ht)
  let side (p : Rows × ℕ) (x y z : Bool) :=
    score (B p) fun j => if j = p.2 then z else if j = first p.1 p.2 then x else y
  have hs (x y z : Bool) : PolyRaw (fun p => side p x y z) := by
    apply rawScore hb
    have ha := (PolyRaw.fst (α := Rows × ℕ) (β := ℕ)).comp rawFirst
    apply rawNatIte (rawEq PolyRaw.snd (rawSnd PolyRaw.fst)) (PolyRaw.const z)
    exact rawNatIte (rawEq PolyRaw.snd ha) (PolyRaw.const x) (PolyRaw.const y)
  have he (x y : Bool) := rawMax (hs x y false) (hs x y true)
  exact PolyRaw.cons (rawFirst.pair (rawSecond.pair
    (((he false false).pair (he false true)).pair ((he true false).pair (he true true))))) hr

private theorem rawBest : PolyRaw best := by
  have hv : PolyRaw vertices := by
    unfold vertices
    apply PolyRaw.listFlatMap (h := id) PolyRaw.id
    repeat' raw_step
  have hf := PolyRaw.foldl rawElim _ fold_encoded_bound
  exact rawScore ((PolyRaw.id.pair hv).comp hf) (PolyRaw.const false)

private theorem rawAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun a : α × β => p a.1 a.2)) : PolyRaw (fun a => (l a).all (p a)) := by
  let bad (a : α) := (l a).filter fun b => !p a b
  have hbad : PolyRaw bad := rawFilter (p := fun a b => !p a b) hl (rawNot hp)
  exact (rawEq (hbad.comp PolyRaw.length) (PolyRaw.const 0)).congr fun a => by
    apply Bool.eq_iff_iff.mpr
    simp [bad, List.all_eq_true, List.filter_eq_nil_iff]

private theorem rawAny {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun a : α × β => p a.1 a.2)) : PolyRaw (fun a => (l a).any (p a)) := by
  exact (rawNot (rawAll (p := fun a b => !p a b) hl (rawNot hp))).congr fun _ =>
    List.any_eq_not_all_not.symm

private theorem rawThinCheck : PolyRaw thinCheck := by
  let test (F : Rows) := (vertices F).all fun v => (others F v).all fun u =>
    u == first F v || u == second F v
  have hv : PolyRaw vertices := by
    unfold vertices
    apply PolyRaw.listFlatMap (h := id) PolyRaw.id
    repeat' raw_step
  have ht : PolyRaw test := by
    apply rawAll hv
    apply rawAll rawOthers
    apply PolyRaw.boolOp Bool.or
    · exact rawEq PolyRaw.snd (PolyRaw.fst.comp rawFirst)
    · exact rawEq PolyRaw.snd (PolyRaw.fst.comp rawSecond)
  apply ht.congr
  intro F
  apply Bool.eq_iff_iff.mpr
  simp only [test, thinCheck_spec, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h v
    have hl : (others F v).toFinset ⊆ ({first F v, second F v} : Finset ℕ) := by
      intro u hu
      have hm := List.mem_toFinset.mp hu
      obtain ⟨_, r, hr, he⟩ := (mem_others _ _ _).mp hm
      have hv' : v ∈ vertices F := List.mem_flatMap.mpr ⟨r, hr, by grind⟩
      simpa using h v hv' u hm
    exact (Finset.card_le_card hl).trans Finset.card_le_two
  · exact fun thin v _ _ hu => cover F v thin hu

end Raw

/-! ### Validation and encoding of assembly points -/

section Preparation

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding

private abbrev Q := AssemblyPoint ℕ
private abbrev Quad := ℕ × ℕ × ℕ × ℕ
private def tag : Option Bool → ℕ | none => 0 | some true => 1 | some false => 2
private def code (p : Q) : Quad := (p.fst, p.snd, tag p.fstOrient, tag p.sndOrient)
private theorem tag_round (b : Option Bool) : decodeOrientation (tag b) = some b := by
  cases b with | none => rfl | some b => cases b <;> rfl
private theorem code_round (p : Q) : decodePoint (code p) = some p := by
  obtain ⟨i, j, a, b, h⟩ := p
  simp [code, decodePoint, h, tag_round]
private instance pointEncoding : BitstringEncoding Q where
  encode p := bitEncode (code p)
  decode x := (bitDecode (α := Quad) x).bind decodePoint
  decode_encode p := by simp [code_round]
private theorem rawCode : PolyRaw code := ⟨id, polyId, fun _ => rfl⟩

private def syntaxOK (p : Quad) : Bool :=
  decide (p.1 < p.2.1) && decide (p.2.2.1 < 3) && decide (p.2.2.2 < 3)
private def fallback : Q := ⟨0, 1, none, none, by decide⟩
private def readQ (p : Quad) := (decodePoint p).getD fallback
private theorem syntax_spec (p : Quad) :
    (syntaxOK p = true ↔ (decodePoint p).isSome) ∧
      code (readQ p) = if syntaxOK p then p else code fallback := by
  obtain ⟨i, j, a, b⟩ := p
  by_cases h : i < j
  · rcases a with _|_|_|a <;> rcases b with _|_|_|b <;>
      simp [syntaxOK, decodePoint, readQ, code, decodeOrientation, tag, h, fallback]
  · simp [syntaxOK, decodePoint, h, readQ]
private theorem rawSyntax : PolyRaw syntaxOK := by
  exact PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (rawLt PolyRaw.fst (rawFst PolyRaw.snd))
      (rawLt (rawFst (rawSnd PolyRaw.snd)) (PolyRaw.const 3)))
    (rawLt (rawSnd (rawSnd PolyRaw.snd)) (PolyRaw.const 3))
private theorem rawReadQ : PolyRaw readQ := by
  obtain ⟨M, hM, he⟩ := rawSyntax.ite (PolyRaw.id (α := Quad)) (PolyRaw.const (code fallback))
  exact ⟨M, hM, fun p => by
    change _ = bitEncode (code (readQ p)); rw [(syntax_spec p).2]; exact he p⟩

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
private theorem rawQfst {p : α → Q} (hp : PolyRaw p) : PolyRaw fun a => (p a).fst :=
  rawFst (hp.comp rawCode)
private theorem rawQsnd {p : α → Q} (hp : PolyRaw p) : PolyRaw fun a => (p a).snd :=
  rawFst (rawSnd (hp.comp rawCode))
private theorem rawContains {p : α → Q} {v : α → ℕ} (hp : PolyRaw p) (hv : PolyRaw v) :
    PolyRaw fun a => decide (Involves (v a) (p a)) :=
  (PolyRaw.boolOp Bool.or (rawEq (rawQfst hp) hv) (rawEq (rawQsnd hp) hv)).congr fun _ => by
    apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

private def early (As : List Q) (i s : ℕ) := As.zipIdx.any fun e =>
  decide (e.2 < i) && decide (Involves s e.1)
private theorem early_correct (As : List Q) (i : Fin As.length) (s : ℕ) :
    early As i s = earlier As.get i s := by
  apply Bool.eq_iff_iff.mpr
  simp only [early, earlier, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p, j⟩, h, hj, hp⟩
    obtain ⟨hlt, he⟩ := List.mem_zipIdx' h
    refine ⟨⟨j, hlt⟩, hj, ?_⟩
    change Involves s p at hp
    rw [he] at hp
    exact hp
  · rintro ⟨j, hj, hp⟩
    exact ⟨(As.get j, j.val), List.mk_mem_zipIdx_iff_getElem?.mpr (by simp), hj, hp⟩
private theorem rawEarly {As : α → List Q} {i s : α → ℕ} (hA : PolyRaw As) (hi : PolyRaw i)
    (hs : PolyRaw s) : PolyRaw (fun a => early (As a) (i a) (s a)) := by
  apply rawAny (hA.comp PolyRaw.zipIdx)
  apply PolyRaw.boolOp Bool.and
  · exact rawLt (rawSnd PolyRaw.snd) (PolyRaw.fst.comp hi)
  · exact rawContains (rawFst PolyRaw.snd) (PolyRaw.fst.comp hs)

private abbrev Tagged := Q × Bool × Bool
private def annotate (a : List Q) : List Tagged :=
  a.zipIdx.map fun e => (e.1, early a e.2 e.1.fst, !early a e.2 e.1.snd)
private theorem annotate_eq (a : List Q) : annotate a =
    List.ofFn fun i => (a.get i, base a.get i) := by
  apply List.ext_getElem
  · simp [annotate]
  · intro i hi hj
    have he : i < a.length := by simpa [annotate] using hi
    simp [annotate, base, early_correct a ⟨i, he⟩]

private theorem rawAnnotate : PolyRaw annotate := by
  apply PolyRaw.listMapIdx (h := id) PolyRaw.id
  let hq : PolyRaw (fun p : List Q × (Q × ℕ) => p.2.1) := rawFst PolyRaw.snd
  have hleft := rawEarly PolyRaw.fst (rawSnd PolyRaw.snd) (rawQfst hq)
  have hright := rawEarly PolyRaw.fst (rawSnd PolyRaw.snd) (rawQsnd hq)
  exact hq.pair (hleft.pair (rawNot hright))

private def tagAllows (n : ℕ) (b : Bool) := n == 0 || n == (if b then 1 else 2)
private theorem tagAllows_iff (b : Bool) (o : Option Bool) :
    tagAllows (tag o) b = true ↔ o = none ∨ o = some b := by
  cases o with | none => cases b <;> decide | some x => cases x <;> cases b <;> decide
private theorem rawTagAllows {n : α → ℕ} {b : α → Bool} (hn : PolyRaw n) (hb : PolyRaw b) :
    PolyRaw fun a => tagAllows (n a) (b a) :=
  PolyRaw.boolOp Bool.or (rawEq hn (PolyRaw.const 0))
    (rawEq hn (hb.ite (PolyRaw.const 1) (PolyRaw.const 2)))
private theorem rawTag1 {p : α → Q} (hp : PolyRaw p) : PolyRaw fun a => tag (p a).fstOrient :=
  rawFst (rawSnd (rawSnd (hp.comp rawCode)))
private theorem rawTag2 {p : α → Q} (hp : PolyRaw p) : PolyRaw fun a => tag (p a).sndOrient :=
  rawSnd (rawSnd (rawSnd (hp.comp rawCode)))

private def permitted (l : List Tagged) (s : ℕ) (b : Bool) := l.all fun r =>
  (!(r.1.fst == s) || tagAllows (tag r.1.fstOrient) (r.2.1 ^^ b)) &&
  (!(r.1.snd == s) || tagAllows (tag r.1.sndOrient) (r.2.2 ^^ b))
private theorem permitted_eq (a : List Q) (s : ℕ) (b : Bool) :
    permitted (annotate a) s b = allowed a.get s b := by
  apply Bool.eq_iff_iff.mpr
  simp only [permitted, annotate_eq, List.all_eq_true, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne,
    tagAllows_iff, allowed, decide_eq_true_eq]
  grind
private theorem rawPermitted {l : α → List Tagged} {s : α → ℕ} {b : α → Bool}
    (hl : PolyRaw l) (hs : PolyRaw s) (hb : PolyRaw b) :
    PolyRaw fun a => permitted (l a) (s a) (b a) := by
  apply rawAll hl
  have hp : PolyRaw (fun p : α × Tagged => p.2.1) := rawFst PolyRaw.snd
  have hs' := (PolyRaw.fst (α := α) (β := Tagged)).comp hs
  have hb' := (PolyRaw.fst (α := α) (β := Tagged)).comp hb
  apply PolyRaw.boolOp Bool.and
  · exact PolyRaw.boolOp Bool.or (rawNot (rawEq (rawQfst hp) hs'))
      (rawTagAllows (rawTag1 hp) (PolyRaw.boolOp Bool.xor (rawFst (rawSnd PolyRaw.snd)) hb'))
  · exact PolyRaw.boolOp Bool.or (rawNot (rawEq (rawQsnd hp) hs'))
      (rawTagAllows (rawTag2 hp) (PolyRaw.boolOp Bool.xor (rawSnd (rawSnd PolyRaw.snd)) hb'))
private theorem rawProject {a : α → List Q} {s : α → ℕ} {b : α → Bool}
    (ha : PolyRaw a) (hs : PolyRaw s) (hb : PolyRaw b) :
    PolyRaw fun x => project (a x).get (s x) (b x) :=
  ((rawPermitted (ha.comp rawAnnotate) hs hb).ite hb (rawNot hb)).congr fun x => by
    rw [permitted_eq]; rfl

end Preparation

/-! ### Encoded traversal of a realized assembly -/

section Walk

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
open Cslib.Complexity.PolynomialEncoding MetaMathlibExt BitstringEncoding

private abbrev EndPt := ℕ × Bool
private abbrev Edge := EndPt × EndPt
private abbrev Cur := Bool × EndPt
private abbrev ScanSt := Cur × Bool
private def dead : Cur := (false, 0, false)
private def pack : Option EndPt → Cur | none => dead | some e => (true, e)
private def candidates (E : List Edge) (x : EndPt) : List EndPt := E.flatMap fun e =>
  if e.1 = x then [e.2] else if e.2 = x then [e.1] else []
private def hop (E : List Edge) (d : Cur) : Cur :=
  if d.1 then ((candidates E d.2).map fun x => (true, x)).headD dead else dead
private def nextCur (a : Cur) : Cur := if a.1 then (true, a.2.1, !a.2.2) else dead
private def scanStep (c : ScanSt) (l : List Edge × EndPt) : ScanSt :=
  let a := hop l.1 c.1
  (nextCur a, c.2 || (a.1 && decide (a.2 = l.2)))
private def labels {k : ℕ} (A : Fin k → Q) (q : Fin k → Bool × Bool) : List Edge :=
  List.ofFn fun i => (leftEnd (A i) (q i), rightEnd (A i) (q i))
private theorem hop_spec {k : ℕ} (A : Fin k → Q) (q : Fin k → Bool × Bool) (x : Option EndPt) :
    hop (labels A q) (pack x) = pack (x.bind (partner A q)) := by
  cases x with
  | none => rfl
  | some e =>
    simp only [pack, hop, ↓reduceIte, Option.bind_some, labels, List.ofFn_eq_map,
      partner, candidates, List.flatMap_map]
    generalize List.finRange k = l
    induction l with
    | nil => rfl
    | cons i l ih =>
      by_cases h1 : leftEnd (A i) (q i) = e <;> by_cases h2 : rightEnd (A i) (q i) = e <;>
        simp_all

private def scan (E : List Edge) (x y : EndPt) : Bool :=
  (((E ++ E).map (fun _ => (E, y)) ++ [(E, y)]).foldl scanStep ((true, x), false)).2

private theorem scan_spec {k : ℕ} (A : Fin k → Q) (q : Fin k → Bool × Bool) (x y : EndPt) :
    scan (labels A q) x y = true ↔ ∃ n, arrival A q x n = some y := by
  let E := labels A q
  let run (n : ℕ) := (List.replicate n (E, y)).foldl scanStep ((true, x), false)
  have hrun (n : ℕ) : (run n).1 = pack (departure A q x n) ∧
      ((run n).2 = true ↔ ∃ t < n, arrival A q x t = some y) := by
    induction n with
    | zero => simp [run, pack, departure]
    | succ n ih =>
      have hnext : run (n + 1) = scanStep (run n) (E, y) := by
        simp only [run, List.replicate_add, List.replicate_one, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      have ha : hop E (run n).1 = pack (arrival A q x n) := by rw [ih.1]; exact hop_spec _ _ _
      rw [hnext]
      change nextCur (hop E (run n).1) = _ ∧ _
      constructor
      · rw [ha]; change _ = pack ((arrival A q x n).map _)
        cases arrival A q x n <;> rfl
      · change ((run n).2 || ((hop E (run n).1).1 && decide ((hop E (run n).1).2 = y))) = true ↔ _
        rw [ha, Bool.or_eq_true, ih.2]
        have he : ((pack (arrival A q x n)).1 && decide ((pack (arrival A q x n)).2 = y)) = true ↔
            arrival A q x n = some y := by
          cases arrival A q x n with
          | none => simp [pack, dead]
          | some z =>
            change (true && decide (z = y)) = true ↔ some z = some y
            rw [Bool.true_and, Option.some.injEq]
            exact ⟨of_decide_eq_true, decide_eq_true⟩
        rw [he]
        constructor
        · rintro (⟨t, ht, he⟩ | he)
          · exact ⟨t, by omega, he⟩
          · exact ⟨n, by omega, he⟩
        · rintro ⟨t, ht, harrival⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
          · exact Or.inl ⟨t, ht, harrival⟩
          · exact Or.inr (ht ▸ harrival)
  have el : E.length = k := List.length_ofFn
  have he : ((E ++ E).map (fun _ => (E, y)) ++ [(E, y)]) = List.replicate (2 * k + 1) (E, y) := by
    rw [List.map_const', List.length_append, el, two_mul, List.replicate_add (m := k + k) (n := 1)]
    rfl
  rw [scan, show labels A q = E from rfl, he]
  exact (hrun _).2.trans (arrival_bounded A q x y).symm

variable {α : Type} [BitstringEncoding α]
private theorem rawEqEnd {x y : α → EndPt} (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => decide (x a = y a)) := by
  have h := PolyRaw.boolOp Bool.and (rawEq (rawFst hx) (rawFst hy))
    (PolyRaw.boolOp (· == ·) (rawSnd hx) (rawSnd hy))
  exact h.congr fun a => by apply Bool.eq_iff_iff.mpr; simp [Prod.ext_iff]

private theorem rawHop {E : α → List Edge} {c : α → Cur} (hE : PolyRaw E) (hc : PolyRaw c) :
    PolyRaw fun a => hop (E a) (c a) := by
  have hf := (PolyRaw.fst (α := α) (β := Edge)).comp (rawSnd hc)
  have h1 : PolyRaw (fun p : α × Edge => p.2.1) := rawFst PolyRaw.snd
  have h2 : PolyRaw (fun p : α × Edge => p.2.2) := rawSnd PolyRaw.snd
  have hcs : PolyRaw (fun a => candidates (E a) (c a).2) := by
    apply PolyRaw.listFlatMap hE
    exact rawNatIte (rawEqEnd h1 hf) (PolyRaw.singleton h2)
      (rawNatIte (rawEqEnd h2 hf) (PolyRaw.singleton h1) PolyRaw.nil)
  exact (rawFst hc).ite (rawHead (PolyRaw.listMap hcs ((PolyRaw.const true).pair PolyRaw.snd))
    (PolyRaw.const dead)) (PolyRaw.const dead)

private theorem rawStepScan :
    PolyRaw (fun p : ScanSt × (List Edge × EndPt) => scanStep p.1 p.2) := by
  let α' := ScanSt × (List Edge × EndPt)
  have ha : PolyRaw (fun p : α' => hop p.2.1 p.1.1) :=
    rawHop (rawFst PolyRaw.snd) (rawFst PolyRaw.fst)
  have hn := (rawFst ha).ite ((PolyRaw.const true).pair
    ((rawFst (rawSnd ha)).pair (rawNot (rawSnd (rawSnd ha))))) (PolyRaw.const dead)
  have hfound := PolyRaw.boolOp Bool.and (rawFst ha) (rawEqEnd (rawSnd ha) (rawSnd PolyRaw.snd))
  exact hn.pair (PolyRaw.boolOp Bool.or (rawSnd PolyRaw.fst) hfound)

private theorem hop_size (E : List Edge) (d : Cur) : (hop E d).2.1.size ≤ width E := by
  have he (p : Edge) (hp : p ∈ E) : p.1.1.size ≤ width E ∧ p.2.1.size ≤ width E := by
    have hh := width_mem hp
    rcases p with ⟨⟨u, b⟩, v, c⟩
    simp only [len_pair] at hh
    simp only [width, PolyRaw.encode_bool, List.length_singleton,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at hh
    change u.size ≤ _ ∧ v.size ≤ _
    change u.size ≤ (bitEncode E).length ∧ v.size ≤ (bitEncode E).length
    omega
  have hcs (x : EndPt) (hx : x ∈ candidates E d.2) : x.1.size ≤ width E := by
    obtain ⟨p, hp, h⟩ := List.mem_flatMap.mp hx
    have ⟨h₁, h₂⟩ := he p hp
    split_ifs at h with ha hb
    · simpa only [List.mem_singleton.mp h] using h₂
    · simpa only [List.mem_singleton.mp h] using h₁
    · simp at h
  unfold hop
  split
  · cases hc : candidates E d.2 with
    | nil => simp [dead]
    | cons u l => exact hcs u (hc ▸ List.mem_cons_self)
  · simp [dead]

private theorem scan_bound (c : ScanSt) (l : List (List Edge × EndPt)) :
    width (l.foldl scanStep c) ≤
      (Polynomial.C 25 * (Polynomial.X + 1) : Polynomial ℕ).eval (width (c, l)) := by
  let n := width (c, l)
  have init : c.1.2.1.size ≤ n := by
    rcases c with ⟨⟨b, ⟨j, s⟩⟩, t⟩
    change j.size ≤ width (((b, j, s), t), l)
    simp only [len_pair, width, PolyRaw.encode_bool, List.length_singleton,
      MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    omega
  have elem (p : List Edge × EndPt) (hp : p ∈ l) : width p.1 ≤ n := by
    obtain ⟨E, y⟩ := p
    have hh := width_mem hp
    simp only [n, width, len_pair] at hh ⊢
    omega
  have acc (m : List (List Edge × EndPt)) (z : ScanSt) (hz : z.1.2.1.size ≤ n)
      (hm : ∀ p ∈ m, width p.1 ≤ n) : (m.foldl scanStep z).1.2.1.size ≤ n := by
    induction m generalizing z with
    | nil => exact hz
    | cons p m ih =>
      apply ih _ _ (fun p' hp' => hm _ (List.mem_cons_of_mem _ hp'))
      have hh := (hop_size p.1 z.1).trans (hm _ List.mem_cons_self)
      change (nextCur (hop p.1 z.1)).2.1.size ≤ n
      unfold nextCur
      split
      · exact hh
      · simp [dead]
  have hsize := acc l c init elem
  generalize l.foldl scanStep c = out at hsize ⊢
  rcases out with ⟨⟨b, j, t⟩, f⟩
  change j.size ≤ n at hsize
  change width ((b, j, t), f) ≤ (Polynomial.C 25 * (Polynomial.X + 1) : Polynomial ℕ).eval n
  simp only [len_pair, width, PolyRaw.encode_bool, List.length_singleton,
    MetaMathlibExt.BinaryNatEncoding.length_bitEncode,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  omega

private theorem rawScan {E : α → List Edge} {x y : α → EndPt}
    (hE : PolyRaw E) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun a => scan (E a) (x a) (y a)) := by
  have hpair := hE.pair hy
  have hl := (PolyRaw.listMap (f := fun a _ => (E a, y a)) (hE.append hE)
    ((PolyRaw.fst (α := α) (β := Edge)).comp hpair)).append
    (PolyRaw.singleton hpair)
  have hinit := ((PolyRaw.const true).pair hx).pair (PolyRaw.const false)
  exact rawSnd ((hinit.pair hl).comp (PolyRaw.foldl rawStepScan _ scan_bound))

end Walk

/-! ### Compiling the decoded decision procedure -/

section Finish

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
open Cslib.Complexity.PolynomialEncoding MetaMathlibExt BitstringEncoding

private def edgeOf (t : Tagged) : Edge := (leftEnd t.1 t.2, rightEnd t.1 t.2)
private def acceptsBits (p : Q) (b : Bool × Bool) : Bool :=
  tagAllows (tag p.fstOrient) b.1 && tagAllows (tag p.sndOrient) b.2
private theorem acceptsBits_iff (p : Q) (b : Bool × Bool) :
    acceptsBits p b = true ↔ b ∈ realizations p := by
  simp [acceptsBits, realizations, tagAllows_iff]
private def choices := [(false, false), (false, true), (true, false), (true, true)]
private theorem all_choices (b : Bool × Bool) : b ∈ choices := by
  rcases b with ⟨x, y⟩; cases x <;> cases y <;> decide

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
private theorem rawEdge {t : α → Tagged} (ht : PolyRaw t) : PolyRaw fun a => edgeOf (t a) :=
  ((rawQfst (rawFst ht)).pair (rawFst (rawSnd ht))).pair
    ((rawQsnd (rawFst ht)).pair (rawNot (rawSnd (rawSnd ht))))
private theorem rawBits {p : α → Q} {b : α → Bool × Bool} (hp : PolyRaw p) (hb : PolyRaw b) :
    PolyRaw fun a => acceptsBits (p a) (b a) :=
  PolyRaw.boolOp Bool.and (rawTagAllows (rawTag1 hp) (rawFst hb))
    (rawTagAllows (rawTag2 hp) (rawSnd hb))
private theorem rawLabels {a : α → List Q} (ha : PolyRaw a) :
    PolyRaw fun x => labels (a x).get (base (a x).get) := by
  exact (PolyRaw.listMap (h := fun x => annotate (a x)) (f := fun _ t => edgeOf t)
    (ha.comp rawAnnotate) (rawEdge (PolyRaw.snd (α := α) (β := Tagged)))).congr fun x => by
    simp [annotate_eq, labels, edgeOf, List.map_ofFn, Function.comp_def]

private def see (As : List Q) (p : Q) (u v : Bool) (b : Bool × Bool) : Bool :=
  let A := As.get
  let c := (b.1 ^^ project A p.fst u, b.2 ^^ project A p.snd v)
  acceptsBits p b && scan (labels A (base A)) (leftEnd p c) (rightEnd p c)
private theorem see_correct (As : List Q) (p : Q) (u v : Bool) :
    (choices.any (see As p u v)) = agrees As.get p u v := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, see, all_choices, true_and, Bool.and_eq_true,
    acceptsBits_iff, scan_spec,
    agrees, decide_eq_true_eq]
  apply exists_congr; intro b; apply and_congr_right; intro _
  rw [arrival_bounded As.get (base As.get)]
  exact ⟨fun ⟨t, ht, h⟩ => ⟨⟨t, ht⟩, h⟩, fun ⟨t, h⟩ => ⟨t, t.isLt, h⟩⟩
private theorem rawSee {a : α → List Q} {p : α → Q} {u v : α → Bool} {b : α → Bool × Bool}
    (ha : PolyRaw a) (hp : PolyRaw p) (hu : PolyRaw u) (hv : PolyRaw v) (hb : PolyRaw b) :
    PolyRaw fun x => see (a x) (p x) (u x) (v x) (b x) := by
  have hl := PolyRaw.boolOp Bool.xor (rawFst hb) (rawProject ha (rawQfst hp) hu)
  have hr := PolyRaw.boolOp Bool.xor (rawSnd hb) (rawProject ha (rawQsnd hp) hv)
  exact PolyRaw.boolOp Bool.and (rawBits hp hb)
    (rawScan (rawLabels ha) ((rawQfst hp).pair hl) ((rawQsnd hp).pair (rawNot hr)))
private theorem rawAgrees {a : α → List Q} {p : α → Q} {u v : α → Bool}
    (ha : PolyRaw a) (hp : PolyRaw p) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw fun x => agrees (a x).get (p x) (u x) (v x) := by
  let π := PolyRaw.fst (α := α) (β := Bool × Bool)
  exact (rawAny (l := fun _ : α => choices) (p := fun x b => see (a x) (p x) (u x) (v x) b)
    (PolyRaw.const choices) (rawSee (π.comp ha) (π.comp hp) (π.comp hu) (π.comp hv)
    PolyRaw.snd)).congr fun x => see_correct _ _ _ _
private theorem rawMakeRow {a : α → List Q} {p : α → Q × ℕ} (ha : PolyRaw a) (hp : PolyRaw p) :
    PolyRaw fun x => makeRow (a x).get (p x) := by
  have h (u v : Bool) := (rawAgrees ha (rawFst hp) (PolyRaw.const u) (PolyRaw.const v)).ite
    (rawSnd hp) (PolyRaw.const 0)
  exact (rawQfst (rawFst hp)).pair ((rawQsnd (rawFst hp)).pair
    (((h false false).pair (h false true)).pair ((h true false).pair (h true true))))

private def allPairs (l : List β) (test : β → β → Bool) :=
  l.zipIdx.all fun p => l.zipIdx.all fun q =>
  p.2 == q.2 || test p.1 q.1
omit [BitstringEncoding β] in
private theorem zipped_ofFn {n : ℕ} (f : Fin n → β) :
    (List.ofFn f).zipIdx = List.ofFn fun i => (f i, i.val) := by
  apply List.ext_getElem <;> simp
omit [BitstringEncoding β] in
private theorem allPairs_ofFn {n : ℕ} (f : Fin n → β) (p : β → β → Bool) :
    allPairs (List.ofFn f) p = true ↔ ∀ i j, i ≠ j → p (f i) (f j) = true := by
  simp only [allPairs, zipped_ofFn, List.all_eq_true, List.mem_ofFn, forall_exists_index,
    forall_apply_eq_imp_iff, Bool.or_eq_true, beq_iff_eq, Fin.val_inj]
  grind
private theorem rawAllPairs {l : α → List β} (hl : PolyRaw l) {test : β → β → Bool}
    (ht : PolyRaw (fun p : β × β => test p.1 p.2)) : PolyRaw fun a => allPairs (l a) test := by
  apply rawAll (hl.comp PolyRaw.zipIdx)
  apply rawAll (PolyRaw.fst.comp (hl.comp PolyRaw.zipIdx))
  have h1 : PolyRaw (fun p : (α × (β × ℕ)) × (β × ℕ) => p.1.2) := rawSnd PolyRaw.fst
  have h2 : PolyRaw (fun p : (α × (β × ℕ)) × (β × ℕ) => p.2) := PolyRaw.snd
  exact PolyRaw.boolOp Bool.or (rawEq (rawSnd h1) (rawSnd h2))
    (((rawFst h1).pair (rawFst h2)).comp ht)

private def disjointPts (r t : Tagged) : Bool :=
  let p := edgeOf r
  let q := edgeOf t
  !(decide (p.1 = q.1) || decide (p.1 = q.2) || decide (p.2 = q.1) || decide (p.2 = q.2))
private theorem disjointPts_iff (r t : Tagged) :
    disjointPts r t = true ↔ ¬ OrientedConflict r.1 r.2 t.1 t.2 := by
  have h {P : Prop} [Decidable P] : decide P = false ↔ ¬ P := ⟨of_decide_eq_false, decide_eq_false⟩
  simp only [disjointPts, edgeOf, OrientedConflict, Bool.not_eq_true',
    Bool.or_eq_false_iff, not_or, and_assoc]
  exact and_congr h (and_congr h (and_congr h h))
private theorem rawDisjoint : PolyRaw (fun p : Tagged × Tagged => disjointPts p.1 p.2) := by
  let x := @rawEdge (Tagged × Tagged) _ _ PolyRaw.fst
  let y := @rawEdge (Tagged × Tagged) _ _ PolyRaw.snd
  exact rawNot (PolyRaw.boolOp Bool.or (PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp Bool.or (rawEqEnd (rawFst x) (rawFst y)) (rawEqEnd (rawFst x) (rawSnd y)))
    (rawEqEnd (rawSnd x) (rawFst y))) (rawEqEnd (rawSnd x) (rawSnd y)))

private def fixedRecords (As : List Q) : List Tagged := (annotate As).map fun t =>
  (t.1, t.2.1 ^^ project As.get t.1.fst false, t.2.2 ^^ project As.get t.1.snd false)
private theorem fixedRecords_eq (a : List Q) : fixedRecords a = List.ofFn fun i =>
    (a.get i, realize a.get (fun _ => false) i) := by
  simp [fixedRecords, annotate_eq, List.map_ofFn, Function.comp_def, realize, twist]
private theorem rawFixed {a : α → List Q} (ha : PolyRaw a) :
    PolyRaw fun x => fixedRecords (a x) := by
  apply PolyRaw.listMap (ha.comp rawAnnotate)
  have hp : PolyRaw (fun p : α × Tagged => p.2.1) := rawFst PolyRaw.snd
  have hA := (PolyRaw.fst (α := α) (β := Tagged)).comp ha
  exact hp.pair ((PolyRaw.boolOp Bool.xor (rawFst (rawSnd PolyRaw.snd))
    (rawProject hA (rawQfst hp) (PolyRaw.const false))).pair
    (PolyRaw.boolOp Bool.xor (rawSnd (rawSnd PolyRaw.snd))
      (rawProject hA (rawQsnd hp) (PolyRaw.const false))))
private theorem rawFeasible {a : α → List Q} (ha : PolyRaw a) :
    PolyRaw fun x => feasible (a x).get := by
  have hF := rawFixed ha
  have hv := rawAll (p := fun _ (r : Tagged) => acceptsBits r.1 r.2) hF
    (rawBits (rawFst PolyRaw.snd) (rawSnd PolyRaw.snd))
  apply (PolyRaw.boolOp Bool.and hv (rawAllPairs hF rawDisjoint)).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [feasible, fixedRecords_eq, Bool.and_eq_true, allPairs_ofFn,
    List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    acceptsBits_iff, disjointPts_iff, IsNonConflictingRealization, IsRealization]
  exact ⟨fun h => decide_eq_true h, fun h => of_decide_eq_true h⟩

private def sameQuad (r t : Quad) :=
  r.1 == t.1 && r.2.1 == t.2.1 && r.2.2.1 == t.2.2.1 && r.2.2.2 == t.2.2.2
private theorem rawSameQuad {r t : α → Quad} (hr : PolyRaw r) (ht : PolyRaw t) :
    PolyRaw fun a => sameQuad (r a) (t a) :=
  PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (rawEq (rawFst hr) (rawFst ht)) (rawEq (rawFst (rawSnd hr)) (rawFst (rawSnd ht))))
    (rawEq (rawFst (rawSnd (rawSnd hr))) (rawFst (rawSnd (rawSnd ht)))))
    (rawEq (rawSnd (rawSnd (rawSnd hr))) (rawSnd (rawSnd (rawSnd ht))))
private theorem rawNodup {a : α → List Q} (ha : PolyRaw a) :
    PolyRaw fun x => decide (a x).Nodup := by
  have hne : PolyRaw (fun p : Q × Q => !(sameQuad (code p.1) (code p.2))) :=
    rawNot (rawSameQuad (PolyRaw.fst.comp rawCode) (PolyRaw.snd.comp rawCode))
  apply (rawAllPairs (test := fun p q => !(sameQuad (code p) (code q))) ha hne).congr
  intro x
  have hcode : Function.Injective code := fun a b e =>
    Option.some.inj ((code_round a).symm.trans ((congrArg decodePoint e).trans (code_round b)))
  have hs (p q : Q) : sameQuad (code p) (code q) = false ↔ p ≠ q := by
    have he : sameQuad (code p) (code q) = true ↔ code p = code q := by
      simp [sameQuad, Prod.ext_iff, and_assoc]
    cases h : sameQuad (code p) (code q) <;> simp_all [hcode.eq_iff]
  apply Bool.eq_iff_iff.mpr
  conv_lhs => rw [← List.ofFn_get (a x), allPairs_ofFn]
  simp only [Bool.not_eq_true', hs, decide_eq_true_eq,
    List.nodup_iff_injective_get, Function.Injective]
  grind
private theorem rawHas {a : α → List Q} {s : α → ℕ} (ha : PolyRaw a) (hs : PolyRaw s) :
    PolyRaw fun x => decide (s x ∈ scaffolds (a x).get) := by
  apply (rawAny (p := fun x p => decide (Involves (s x) p)) ha
    (rawContains PolyRaw.snd (PolyRaw.fst.comp hs))).congr
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, scaffolds, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, Involves, List.mem_iff_get]
  grind

private theorem rawData {As : α → List Q} {Os : α → List (Q × ℕ)} {K : α → ℕ}
    (ha : PolyRaw As) (ho : PolyRaw Os) (hk : PolyRaw K) :
    PolyRaw fun x => checkData (As x) (Os x) (K x) := by
  let F x := (Os x).map (makeRow (As x).get)
  have hF : PolyRaw F := PolyRaw.listMap (f := fun x o => makeRow (As x).get o) ho
    (rawMakeRow (PolyRaw.fst.comp ha) PolyRaw.snd)
  let good (x : α) (o : Q × ℕ) := decide (o.1.fst ∈ scaffolds (As x).get ∧
      o.1.snd ∈ scaffolds (As x).get ∧ 0 < o.2)
  have hv : PolyRaw (fun p : α × (Q × ℕ) => good p.1 p.2) := by
    let hp : PolyRaw (fun p : α × (Q × ℕ) => p.2.1) := rawFst PolyRaw.snd
    have hh := (PolyRaw.fst (α := α) (β := Q × ℕ)).comp ha
    apply (PolyRaw.boolOp Bool.and (rawHas hh (rawQfst hp)) (PolyRaw.boolOp Bool.and
      (rawHas hh (rawQsnd hp)) (rawLt (PolyRaw.const 0) (rawSnd PolyRaw.snd)))).congr
    intro p
    apply Bool.eq_iff_iff.mpr
    simp only [good, Bool.and_eq_true, decide_eq_true_eq]
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (hF.comp rawThinCheck) (rawNodup ha))
    (rawAll (p := good) ho hv)) (rawFeasible ha)) (rawLe hk (hF.comp rawBest))

private theorem mapM_test {X Y : Type} (f : X → Option Y) (b : X → Bool) (g : X → Y)
    (h : ∀ x, f x = if b x then some (g x) else none) (l : List X) :
    l.mapM f = if l.all b then some (l.map g) else none := by
  induction l with
  | nil => rfl
  | cons x l ih => cases hx : b x <;> cases hl : l.all b <;> simp [h x, hx, hl, ih, List.mapM_cons]
private theorem point_test (x : Quad) :
    decodePoint x = if syntaxOK x then some (readQ x) else none := by
  have h := (syntax_spec x).1
  cases hd : decodePoint x <;> cases hs : syntaxOK x <;> simp_all [readQ]
private theorem rawNoosCheck : PolyRaw noosCheck := by
  let A (i : OOSInstance) := i.1.map readQ
  let O (i : OOSInstance) := i.2.1.map fun p => (readQ p.1, p.2)
  let valid (i : OOSInstance) := i.1.all syntaxOK && i.2.1.all fun p => syntaxOK p.1
  have ha : PolyRaw A :=
    PolyRaw.listMap (f := fun _ p => readQ p) PolyRaw.fst (PolyRaw.snd.comp rawReadQ)
  have ho : PolyRaw O := PolyRaw.listMap (f := fun _ (p : Quad × ℕ) => (readQ p.1, p.2))
    (rawFst PolyRaw.snd) (((rawFst PolyRaw.snd).comp rawReadQ).pair (rawSnd PolyRaw.snd))
  have hv : PolyRaw valid := PolyRaw.boolOp Bool.and
    (rawAll (p := fun _ p => syntaxOK p) PolyRaw.fst (PolyRaw.snd.comp rawSyntax))
    (rawAll (p := fun (_ : OOSInstance) (p : Quad × ℕ) => syntaxOK p.1) (rawFst PolyRaw.snd)
      ((rawFst PolyRaw.snd).comp rawSyntax))
  apply (hv.ite (rawData ha ho (rawSnd PolyRaw.snd)) (PolyRaw.const false)).congr
  intro i
  have hw (p : Quad × ℕ) : (decodePoint p.1).map (fun q => (q, p.2)) =
      if syntaxOK p.1 then some (readQ p.1, p.2) else none := by rw [point_test]; split <;> rfl
  simp only [noosCheck, decodeInstance, mapM_test _ _ _ point_test, mapM_test _ _ _ hw]
  cases h1 : i.1.all syntaxOK <;> cases h2 : i.2.1.all (fun p => syntaxOK p.1) <;>
    simp [valid, h1, h2, A, O]

end Finish

/-! ### Deciding the language on arbitrary bit strings -/

section Decode

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem decoded_bridge (f : OOSInstance → Bool) (hf : PolyRaw f)
    (h : ∀ i, f i = true ↔ ∃ As Os K, decodeInstance i = some (As, Os, K) ∧
      IsNonBranchingCOG Os ∧ OOSAccepts As Os K) : noosDec ∈ Cslib.Complexity.P := by
  classical
  have hc : PolyCanonical OOSInstance := by
    unfold OOSInstance
    repeat' first | apply polyCanonical_prod | apply polyCanonical_list | exact polyCanonical_nat
  have hd : PolyDecodable OOSInstance := by
    unfold OOSInstance
    repeat' first | apply polyDecodable_prod | apply polyDecodable_list | exact polyDecodable_nat
  have hp := PolyRaw.decodeElim hc hd hf false
  have he : noosDec = (fun x => (bitDecode (α := OOSInstance) x).elim false f) := by
    funext x
    cases hx : bitDecode (α := OOSInstance) x with
    | none => simp [noosDec, oosDecWith, hx]
    | some i =>
      have hi := h i
      cases hy : decodeInstance i with
      | none =>
        have hfalse : f i = false := by
          cases hfi : f i with
          | false => rfl
          | true => obtain ⟨_, _, _, hdec, _⟩ := hi.mp hfi; simp [hy] at hdec
        simp [noosDec, oosDecWith, hx, hy, hfalse]
      | some y =>
        obtain ⟨As, Os, K⟩ := y
        simp only [hy, Option.some.injEq, Prod.mk.injEq] at hi
        apply Bool.eq_iff_iff.mpr
        simpa [noosDec, oosDecWith, hx, hy] using hi.symm
  rw [he]
  exact hp

end Decode

open Domains.Biology.ComputationalBiology.OrderedScaffoldOrientation

/-- **Polynomial time for non-branching orientation-imposing points.** The decision problem
`noosDec`, which accepts the encoded OOS instances `(A, O, K)` whose orientation-imposing points
`O` are non-branching (every scaffold is joined by points of `O` to at most two other scaffolds)
and with `OOSAccepts A O K` (pairwise distinct points of `A`, positively weighted points of `O`
on scaffolds of `A`, and a non-conflicting realization of `A` reaching the objective `K`), belongs
to `P`.

Source: S. Aganezov, P. Avdeyev, N. Alexeev, Y. Rong and M. A. Alekseyev, "Orienting Ordered
Scaffolds: Complexity and Algorithms", arXiv:1911.11190 (2019), Section 3.5, Theorem 14. -/
theorem noosDec_mem_P : noosDec ∈ Cslib.Complexity.P :=
  decoded_bridge noosCheck rawNoosCheck noosCheck_spec

end WantedExt.Biology.ComputationalBiology.OrderedScaffoldOrientationWanted
