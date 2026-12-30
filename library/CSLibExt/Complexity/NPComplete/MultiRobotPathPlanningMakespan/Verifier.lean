/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan.Slides
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Checking ranked schedules

Each certificate row records an index into the explicit list of sites and a dependency rank
for each robot. Check successive rows by scanning the certificate, not the binary deadline.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan

open MetaMathlibExt BitstringEncoding ComplexityTheory Polynomial
open Cslib.Complexity.PolynomialEncoding

/-- A row of site indices and ranks for every time, including time zero. -/
abbrev Certificate := List (List (ℕ × ℕ))

private def pos (i : MultiRobotPathPlanningMakespanInstance) (c : Certificate) (k r : ℕ) : ℕ :=
  (sites i).getD (((c.getD k []).getD r (0, 0)).1) 0

private def rankAt (c : Certificate) (k r : ℕ) : ℕ := ((c.getD k []).getD r (0, 0)).2

private def move (i : MultiRobotPathPlanningMakespanInstance) (c : Certificate) (k r : ℕ) : Prop :=
  let x := pos i c k r
  let y := pos i c (k + 1) r
  x = y ∨ (((x, y) ∈ i.2.1 ∨ (y, x) ∈ i.2.1) ∧
    ∀ j < numRobots i, pos i c k j = y →
      pos i c k j ≠ pos i c (k + 1) j ∧ rankAt c k j < rankAt c k r)

/-- The instance is well formed and the certificate has between one and `T + 1` rows,
where `T` is the deadline. Each row has one entry per robot, with valid indices into `sites i`
giving distinct positions below the vertex count. The first and last rows give the prescribed
starts and goals. Between consecutive rows each robot stays or follows an edge in either
direction. For each move, any current occupant of the destination must also move and have
strictly smaller rank than the incoming robot in the current row. -/
def Accept (i : MultiRobotPathPlanningMakespanInstance) (c : Certificate) : Prop :=
  WellFormed i ∧ 0 < c.length ∧ c.length ≤ i.2.2.2 + 1 ∧
    ∀ k < c.length, (c.getD k []).length = numRobots i ∧ ∀ r < numRobots i,
      ((c.getD k []).getD r (0, 0)).1 < (sites i).length ∧ pos i c k r < i.1 ∧
      (k = 0 → pos i c k r = (i.2.2.1.getD r (0, 0)).1) ∧
      (k + 1 = c.length → pos i c k r = (i.2.2.1.getD r (0, 0)).2) ∧
      (∀ j < numRobots i, pos i c k j = pos i c k r → j = r) ∧
      (k + 1 < c.length → move i c k r)

/-- A passing sequence of rows extends to a schedule by repeating the last row. -/
theorem sound {i c} (h : Accept i c) : WellFormed i ∧ MultiRobotPathPlanningMakespanFeasible i := by
  obtain ⟨wf, ne, budget, rows⟩ := h
  let z := c.length - 1
  have len : z + 1 = c.length := by omega
  let S (k : ℕ) (r : Fin (numRobots i)) : Fin i.1 :=
    ⟨pos i c (min k z) r, ((rows _ (by omega)).2 _ r.isLt).2.1⟩
  have atPos (k) (hk : k ≤ z) (r) : (S k r : ℕ) = pos i c k r := by
    simp [S, min_eq_left hk]
  have run (k) (hk : k < z) (r : Fin (numRobots i)) (m : S k r ≠ S (k + 1) r) :
      ((pos i c k r, pos i c (k + 1) r) ∈ i.2.1 ∨
        (pos i c (k + 1) r, pos i c k r) ∈ i.2.1) ∧
      ∀ j < numRobots i, pos i c k j = pos i c (k + 1) r →
        pos i c k j ≠ pos i c (k + 1) j ∧ rankAt c k j < rankAt c k r := by
    have step := ((rows k (by omega)).2 _ r.isLt).2.2.2.2.2 (by omega)
    exact step.resolve_left fun e => m (Fin.ext (by rw [atPos _ hk.le, atPos _ hk, e]))
  refine ⟨wf, z, by omega, S, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [atPos _ (Nat.zero_le _), ((rows 0 ne).2 _ r.isLt).2.2.1 rfl,
      List.getD_eq_getElem _ _ r.isLt]
    rfl
  · intro r
    rw [atPos _ le_rfl, ((rows z (by omega)).2 _ r.isLt).2.2.2.1 len,
      List.getD_eq_getElem _ _ r.isLt]
    rfl
  · intro k hk j r eq
    apply Fin.ext
    exact ((rows k (by omega)).2 _ r.isLt).2.2.2.2.1 _ j.isLt
      (by rw [← atPos k hk j, ← atPos k hk r, eq])
  · intro k hk r
    by_cases m : S k r = S (k + 1) r
    · exact ⟨Or.inl m.symm, fun n => (n m).elim⟩
    have rank : Ranked (S k) (S (k + 1)) (fun j => rankAt c k j) := by
      intro a ma j eq
      have e : pos i c k j = pos i c (k + 1) a := by
        rw [← atPos _ hk.le j, ← atPos _ hk a, eq]
      obtain ⟨diff, lt⟩ := (run k hk a ma).2 _ j.isLt e
      exact ⟨fun s => diff (by rw [← atPos _ hk.le j, ← atPos _ hk j, s]), lt⟩
    refine ⟨Or.inr ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨m, ?_⟩), fun _ => rank.allowed r m⟩
    simpa only [atPos _ hk.le, atPos _ hk] using (run k hk r m).1

private abbrev Instance := MultiRobotPathPlanningMakespanInstance

private noncomputable def bound : Polynomial ℕ :=
  let m := 4 * X + 1
  (10 ^ 9 * m ^ 10 + 1) * (2 * (X * (2 * (3 * m + 1) + 1)) + 1)

private theorem input_size {x : List Bool} {i : Instance} (h : bitDecode x = some i) :
    numRobots i ≤ x.length ∧ (sites i).length ≤ 4 * x.length := by
  have edges : i.2.1.length ≤ x.length := decoded_middle_list_length_le h
  have robots : i.2.2.1.length ≤ x.length := by
    obtain ⟨p, q, e, _, hq⟩ := decoded_pair_parts (a := i.1) (b := i.2) h
    have : i.2.2.1.length ≤ q.length := decoded_middle_list_length_le hq
    rw [e, List.length_append]; omega
  have count (l : List (ℕ × ℕ)) : (l.flatMap fun e => [e.1, e.2]).length = 2 * l.length := by
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  exact ⟨robots, by rw [sites, count, List.length_append]; omega⟩

private theorem cert_size {c : Certificate} {b : ℕ}
    (rows : c.length ≤ 10 ^ 9 * (4 * b + 1) ^ 10 + 1)
    (size : ∀ row ∈ c, row.length ≤ b ∧ ∀ e ∈ row, e.1 ≤ 4 * b ∧ e.2 ≤ 4 * b) :
    (bitEncode c).length ≤ bound.eval b := by
  let m := 4 * b + 1
  have entry (a : ℕ) (ha : a ≤ 4 * b) : a.size ≤ m :=
    Nat.size_le.mpr (lt_trans (show a < m by omega) m.lt_two_pow_self)
  have each (row : List (ℕ × ℕ)) (hr : row ∈ c) :
      (bitEncode row).length ≤ b * (2 * (3 * m + 1) + 1) := by
    obtain ⟨len, bounds⟩ := size row hr
    refine (MinimumEquivalentDigraph.length_encode_list_le row (3 * m + 1) ?_).trans
      (Nat.mul_le_mul_right _ len)
    intro e he
    have le₁ := entry _ (bounds e he).1
    have le₂ := entry _ (bounds e he).2
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]; omega
  simp only [bound, eval_mul, eval_pow, eval_add, eval_X, eval_one, eval_ofNat]
  exact (MinimumEquivalentDigraph.length_encode_list_le c _ each).trans
    (Nat.mul_le_mul_right _ rows)

/-- There is a single polynomial `P` such that for every bit string `x` decoding to a
well-formed instance `i` with a short plan (`ShortPlan i`), there exists a certificate `c`
with `Accept i c` whose encoding has length at most `P.eval x.length`. -/
theorem complete : ∃ P : Polynomial ℕ,
    ∀ {x : List Bool} {i : MultiRobotPathPlanningMakespanInstance},
    bitDecode x = some i → WellFormed i → ShortPlan i →
    ∃ c : Certificate, (bitEncode c).length ≤ P.eval x.length ∧ Accept i c := by
  refine ⟨bound, ?_⟩
  rintro x i dec wf ⟨z, budget, limit, S, hs, ht, inj, onSite, step⟩
  obtain ⟨rob, sup⟩ := input_size dec
  have rank (k : ℕ) : ∃ a : Fin (numRobots i) → ℕ, (∀ j, a j < numRobots i) ∧
      (k < z → Ranked (S k) (S (k + 1)) a) := by
    by_cases hk : k < z
    · obtain ⟨a, le, good⟩ := ranks_exist (inj _ hk.le) (fun j => (step k hk j).2)
      exact ⟨a, le, fun _ => good⟩
    exact ⟨fun _ => 0, fun j => Nat.zero_lt_of_lt j.isLt, fun h => (hk h).elim⟩
  choose a ha rank using rank
  let item (k : ℕ) (r : Fin (numRobots i)) := ((sites i).idxOf (S k r).val, a k r)
  let row (k : ℕ) := List.ofFn (item k)
  let c := List.ofFn fun k : Fin (z + 1) => row k
  have len : c.length = z + 1 := List.length_ofFn
  have read (k) (hk : k ≤ z) : c.getD k [] = row k := by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_ofFn]
  have cell (k) (hk : k ≤ z) (r : Fin (numRobots i)) :
      (c.getD k []).getD r (0, 0) = item k r := by
    rw [read k hk, List.getD_eq_getElem _ _ (by simp [row]), List.getElem_ofFn]
  have atPos (k) (hk : k ≤ z) (r : Fin (numRobots i)) : pos i c k r = (S k r : ℕ) := by
    rw [pos, cell k hk r, List.getD_eq_getElem?_getD]
    exact congrArg (fun o : Option ℕ => o.getD 0) (List.getElem?_idxOf (onSite k hk r))
  refine ⟨c, cert_size ?_ ?_, wf, by omega, by omega, ?_⟩
  · rw [len]
    exact Nat.add_le_add_right (limit.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right sup 1) 10))) 1
  · intro l hl
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hl
    refine ⟨by simpa [row] using rob, ?_⟩
    intro e he
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp he
    exact ⟨(List.idxOf_lt_length_iff.mpr (onSite _ (Nat.le_of_lt_succ k.isLt) r)).le.trans sup,
      (ha k r).le.trans (by omega)⟩
  intro k hk
  have kz : k ≤ z := by omega
  refine ⟨by rw [read _ kz]; exact List.length_ofFn, fun r hr => ?_⟩
  let j : Fin (numRobots i) := ⟨r, hr⟩
  rw [cell k kz j, atPos k kz j]
  refine ⟨List.idxOf_lt_length_iff.mpr (onSite _ kz j), (S k j).isLt, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    rw [hs, List.getD_eq_getElem _ _ hr]; rfl
  · intro e
    rw [show k = z by omega, ht, List.getD_eq_getElem _ _ hr]; rfl
  · intro l hl e
    rw [atPos k kz ⟨l, hl⟩] at e
    exact congrArg Fin.val (inj k kz (Fin.ext e))
  · intro lt
    have kz' : k < z := by omega
    unfold move
    dsimp only
    rw [atPos k kz j, atPos _ kz' j]
    rcases (step _ kz' j).1 with e | adj
    · exact Or.inl (congrArg Fin.val e.symm)
    refine Or.inr ⟨((SimpleGraph.fromRel_adj _ _ _).mp adj).2, ?_⟩
    intro l hl e
    let q : Fin (numRobots i) := ⟨l, hl⟩
    rw [atPos k kz q] at e
    obtain ⟨m, hlt⟩ := rank k kz' j adj.ne q (Fin.ext e)
    rw [atPos k kz q, atPos _ kz' q, rankAt, rankAt, cell k kz q, cell k kz j]
    exact ⟨fun h => m (Fin.ext h), hlt⟩

open FrameLoop StreamScan

section

variable {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
  {f g : A → ℕ} {l : A → List B} {P Q : A → Prop}

open Classical in
private def Scan (P : A → Prop) : Prop := PolyRaw (fun a => decide (P a))

/-- `PolyRaw.congr` for the decisions of pointwise equivalent predicates. -/
private theorem Scan.congr (h : Scan P) (e : ∀ a, P a ↔ Q a) : Scan Q :=
  PolyRaw.congr h fun a => Bool.eq_iff_iff.mpr (by simpa using e a)

private theorem Scan.and (h : Scan P) (k : Scan Q) : Scan (fun a => P a ∧ Q a) :=
  (PolyRaw.and_comp h k).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private theorem Scan.or (h : Scan P) (k : Scan Q) : Scan (fun a => P a ∨ Q a) :=
  (PolyRaw.or_comp h k).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private theorem Scan.neg (h : Scan P) : Scan (fun a => ¬P a) :=
  (PolyRaw.not_comp h).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private theorem Scan.imp (h : Scan P) (k : Scan Q) : Scan (fun a => P a → Q a) :=
  (h.neg.or k).congr fun _ => by tauto

private theorem Scan.eq {s t : A → B} (hs : PolyRaw s) (ht : PolyRaw t) :
    Scan (fun a => s a = t a) := by
  classical
  exact (PolyRaw.decide_eq hs ht).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private theorem Scan.lt (hf : PolyRaw f) (hg : PolyRaw g) : Scan (fun a => f a < g a) :=
  (PolyRaw.decide_lt hf hg).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private theorem Scan.all (hl : PolyRaw l) {p : A → B → Prop}
    (h : Scan (fun z : A × B => p z.1 z.2)) : Scan (fun a => ∀ b ∈ l a, p a b) := by
  classical
  exact (PolyRaw.all_comp (p := fun a b => decide (p a b)) hl h).congr fun _ =>
    Bool.eq_iff_iff.mpr (by simp)

private theorem Scan.indices (hl : PolyRaw l) {p : A → ℕ → Prop}
    (h : Scan (fun z : A × ℕ => p z.1 z.2)) : Scan (fun a => ∀ j < (l a).length, p a j) :=
  (Scan.all (p := p) (hl.comp PolyRaw.rangeLength) h).congr fun _ => by simp

private theorem Scan.mem {s : A → ℕ × ℕ} {t : A → List (ℕ × ℕ)} (hs : PolyRaw s)
    (ht : PolyRaw t) : Scan (fun a => s a ∈ t a) :=
  (PolyRaw.decide_mem hs ht).congr fun _ => Bool.eq_iff_iff.mpr (by simp)

private theorem Scan.nodup (hl : PolyRaw l) (d : B) : Scan (fun a => (l a).Nodup) := by
  have h : Scan (fun a => ∀ i < (l a).length, ∀ j < (l a).length,
      (l a).getD i d = (l a).getD j d → i = j) := by
    apply Scan.indices hl
    apply Scan.indices (PolyRaw.fst.comp hl)
    have ll : PolyRaw (fun z : (A × ℕ) × ℕ => l z.1.1) :=
      PolyRaw.fst.comp (PolyRaw.fst.comp hl)
    have i : PolyRaw (fun z : (A × ℕ) × ℕ => z.1.2) := PolyRaw.fst.comp PolyRaw.snd
    exact (Scan.eq (ll.getD_comp i d) (ll.getD_comp PolyRaw.snd d)).imp (Scan.eq i PolyRaw.snd)
  refine h.congr fun a => ?_
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro test i j e
    apply Fin.ext
    apply test _ i.isLt _ j.isLt
    rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
    exact e
  · intro inj i hi j hj e
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at e
    exact congrArg Fin.val (inj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) e)

end

section

variable {A : Type} [BitstringEncoding A] {i : A → MultiRobotPathPlanningMakespanInstance}
  {c : A → Certificate} {k r : A → ℕ}

private theorem raw_sites : PolyRaw sites := by
  have es : PolyRaw (fun i : Instance => i.2.1 ++ i.2.2.1) :=
    (PolyRaw.snd.comp PolyRaw.fst).append (PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst))
  exact PolyRaw.listFlatMap (f := fun _ e => [e.1, e.2]) es
    ((PolyRaw.snd.comp PolyRaw.fst).cons (PolyRaw.snd.comp PolyRaw.snd).singleton)

private theorem scan_wf (hi : PolyRaw i) : Scan (fun a => WellFormed (i a)) := by
  have n := hi.comp PolyRaw.fst
  have es := (hi.comp PolyRaw.snd).comp PolyRaw.fst
  have rs := ((hi.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have x : PolyRaw (fun z : A × (ℕ × ℕ) => z.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have y : PolyRaw (fun z : A × (ℕ × ℕ) => z.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have v : PolyRaw (fun z : A × (ℕ × ℕ) => (i z.1).1) := PolyRaw.fst.comp n
  have endpoints := (Scan.lt x v).and (Scan.lt y v)
  have first := rs.listMap (f := fun _ e => e.1) x
  have second := rs.listMap (f := fun _ e => e.2) y
  unfold WellFormed
  refine Scan.and (Scan.and (Scan.nodup es (0, 0)) ?_)
    (Scan.and (Scan.all rs endpoints) (Scan.and (Scan.nodup first 0)
      (Scan.and (Scan.nodup second 0)
        (Scan.lt (rs.comp PolyRaw.length) n))))
  apply Scan.all es
  exact (Scan.lt x v).and ((Scan.lt y v).and ((Scan.eq x y).neg.and
    (Scan.mem (y.pair x) (PolyRaw.fst.comp es)).neg))

private theorem raw_item (hc : PolyRaw c) (hk : PolyRaw k) (hr : PolyRaw r) :
    PolyRaw (fun a => ((c a).getD (k a) []).getD (r a) (0, 0)) :=
  (hc.getD_comp hk []).getD_comp hr (0, 0)

private theorem raw_pos (hi : PolyRaw i) (hc : PolyRaw c) (hk : PolyRaw k) (hr : PolyRaw r) :
    PolyRaw (fun a => pos (i a) (c a) (k a) (r a)) :=
  (hi.comp raw_sites).getD_comp ((raw_item hc hk hr).comp PolyRaw.fst) 0

private theorem scan_move (hi : PolyRaw i) (hc : PolyRaw c) (hk : PolyRaw k) (hr : PolyRaw r) :
    Scan (fun a => move (i a) (c a) (k a) (r a)) := by
  have es := (hi.comp PolyRaw.snd).comp PolyRaw.fst
  have rs := ((hi.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have x := raw_pos hi hc hk hr
  have y := raw_pos hi hc (hk.comp PolyRaw.succ) hr
  unfold move
  refine Scan.or (Scan.eq x y) (Scan.and ((Scan.mem (x.pair y) es).or (Scan.mem (y.pair x) es)) ?_)
  apply Scan.indices rs
  have j : PolyRaw (fun z : A × ℕ => z.2) := PolyRaw.snd
  have u := raw_pos (PolyRaw.fst.comp hi) (PolyRaw.fst.comp hc) (PolyRaw.fst.comp hk) j
  have v := raw_pos (PolyRaw.fst.comp hi) (PolyRaw.fst.comp hc)
    (PolyRaw.fst.comp (hk.comp PolyRaw.succ)) j
  have rank := (raw_item (PolyRaw.fst.comp hc) (PolyRaw.fst.comp hk) j).comp PolyRaw.snd
  exact (Scan.eq u (PolyRaw.fst.comp y)).imp ((Scan.eq u v).neg.and
    (Scan.lt rank (PolyRaw.fst.comp ((raw_item hc hk hr).comp PolyRaw.snd))))

private theorem scan_entry (hi : PolyRaw i) (hc : PolyRaw c) (hk : PolyRaw k) (hr : PolyRaw r) :
    Scan (fun a =>
      (((c a).getD (k a) []).getD (r a) (0, 0)).1 < (sites (i a)).length ∧
      pos (i a) (c a) (k a) (r a) < (i a).1 ∧
      (k a = 0 → pos (i a) (c a) (k a) (r a) = ((i a).2.2.1.getD (r a) (0, 0)).1) ∧
      (k a + 1 = (c a).length → pos (i a) (c a) (k a) (r a) =
        ((i a).2.2.1.getD (r a) (0, 0)).2) ∧
      (∀ j < numRobots (i a), pos (i a) (c a) (k a) j = pos (i a) (c a) (k a) (r a) → j = r a) ∧
      (k a + 1 < (c a).length → move (i a) (c a) (k a) (r a))) := by
  have rs := ((hi.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have pair := rs.getD_comp hr (0, 0)
  have x := raw_pos hi hc hk hr
  have len := hc.comp PolyRaw.length
  have next := hk.comp PolyRaw.succ
  refine Scan.and (Scan.lt ((raw_item hc hk hr).comp PolyRaw.fst)
    ((hi.comp raw_sites).comp PolyRaw.length)) ?_
  refine Scan.and (Scan.lt x (hi.comp PolyRaw.fst)) ?_
  refine Scan.and ((Scan.eq hk (PolyRaw.const 0)).imp (Scan.eq x (pair.comp PolyRaw.fst))) ?_
  refine Scan.and ((Scan.eq next len).imp (Scan.eq x (pair.comp PolyRaw.snd))) ?_
  refine Scan.and ?_ ((Scan.lt next len).imp (scan_move hi hc hk hr))
  apply Scan.indices rs
  have j : PolyRaw (fun z : A × ℕ => z.2) := PolyRaw.snd
  have u := raw_pos (PolyRaw.fst.comp hi) (PolyRaw.fst.comp hc) (PolyRaw.fst.comp hk) j
  exact (Scan.eq u (PolyRaw.fst.comp x)).imp (Scan.eq j (PolyRaw.fst.comp hr))

end

open Classical in
private theorem raw_check : PolyRaw (fun p : MultiRobotPathPlanningMakespanInstance × Certificate =>
    decide (Accept p.1 p.2)) := by
  change Scan (fun z : Instance × Certificate => Accept z.1 z.2)
  have i : PolyRaw (fun z : Instance × Certificate => z.1) := PolyRaw.fst
  have c : PolyRaw (fun z : Instance × Certificate => z.2) := PolyRaw.snd
  have rs := ((i.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have b := ((i.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd
  have len := c.comp PolyRaw.length
  unfold Accept
  refine Scan.and (scan_wf i) (Scan.and (Scan.lt (PolyRaw.const 0) len) ?_)
  refine Scan.and ((Scan.lt (b.comp PolyRaw.succ) len).neg.congr (fun _ => not_lt)) ?_
  apply Scan.indices c
  have k : PolyRaw (fun z : (Instance × Certificate) × ℕ => z.2) := PolyRaw.snd
  have row := (PolyRaw.fst.comp c).getD_comp k []
  refine Scan.and (Scan.eq (row.comp PolyRaw.length) (PolyRaw.fst.comp (rs.comp PolyRaw.length))) ?_
  apply Scan.indices (PolyRaw.fst.comp rs)
  exact scan_entry (PolyRaw.fst.comp (PolyRaw.fst.comp i))
    (PolyRaw.fst.comp (PolyRaw.fst.comp c)) (PolyRaw.fst.comp k) PolyRaw.snd

/-- There exists a polynomial-time Boolean verifier that, for every pair of bit strings `x, w`,
returns true exactly when there are an instance `i` decoded from `x` and a certificate `c`
decoded from `w` such that `Accept i c` holds. -/
theorem verifier : ∃ V : List Bool × List Bool → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  classical
  let test := fun p : Instance × Certificate => decide (Accept p.1 p.2)
  let V := fun z : List Bool × List Bool =>
    (bitDecode (α := Instance × Certificate) (delimit z.1 ++ z.2)).elim false test
  refine ⟨V, ?_, fun x w => ?_⟩
  · have cp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
    have dp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
    have ci : PolyCanonical Instance := polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod cp (polyCanonical_prod cp polyCanonical_nat))
    have di : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod dp (polyDecodable_prod dp polyDecodable_nat))
    have read : IsPolyTime (fun z : List Bool × List Bool => delimit z.1 ++ z.2) := by
      have u : IsPolyTime unframeBits := polyBlocks _ _ _
      refine polyEncoded ((polyPack (polyFirstFrame.comp u) (polyAfterFrame.comp u)).comp
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode) ?_
      rintro ⟨s, t⟩
      simp [PolyRaw.encode_pair, unframeBits_encode]
    exact read.comp (PolyRaw.decodeElim (polyCanonical_prod ci (polyCanonical_list cp))
      (polyDecodable_prod di (polyDecodable_list dp)) raw_check false)
  · unfold V
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    cases hx : bitDecode (α := Instance) x <;> cases hw : bitDecode (α := Certificate) w <;>
      simp [test, hx, hw]

end MetaMathlibExt.Complexity.NPComplete.MultiRobotPathPlanningMakespan
