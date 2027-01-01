/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTimeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to two-processor chain scheduling with a total completion time bound

The instances use unit weights and list all comparable pairs of each chain.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime

open TwoProcessorTreePrecedenceCompletionTime hiding WellFormed
open SchedulingToMinimizeWeightedCompletionTime (taskLength running weightedCompletionTime weight)
open Cslib.Complexity.Karp
open GraphColoring.Hardness GraphColoring.Transducer
open Cslib.Complexity.PolynomialEncoding FrameLoop
open BitstringEncoding ComplexityTheory

private abbrev Inst := TwoProcessorTreePrecedenceCompletionTimeInstance
private abbrev Edges := List (ℕ × ℕ)
private abbrev Tag := ℕ × ℕ
private abbrev Rows := List (List Tag)
private abbrev Jobs := List (Tag × ℕ)

/-! ### Colors and ordered triples -/

-- The same guard triple brackets all edge rows involving a vertex. Its three passes
-- are distinct and each can only increase along the chain, so none can change.
private def guardRow (v : ℕ) : List Tag := [(0, v), (1, v), (2, v)]

private def guards (es : Edges) : Rows :=
  guardRow 0 :: es.flatMap fun e => [guardRow e.1, guardRow e.2]

private def edgeRow (a : (ℕ × ℕ) × ℕ) : List Tag := [(0, a.1.1), (0, a.1.2), (3, a.2)]

private def rows (es : Edges) : Rows := guards es ++ es.zipIdx.map edgeRow ++ guards es

private def Regular (rs : Rows) : Prop :=
  rs ≠ [] ∧ ∀ r ∈ rs, r.length = 3 ∧ r.Nodup ∧ ∀ t ∈ r, t.1 < 4

-- A row has one entry in each pass. Entries of a chain may not move to an earlier pass.
private def Paintable (rs : Rows) : Prop :=
  ∃ f : ℕ → Tag → Fin 3,
    (∀ a ∈ rs.zipIdx, (a.1.map (f a.2)).Nodup) ∧
    ∀ a ∈ rs.zipIdx, ∀ b ∈ rs.zipIdx, a.2 < b.2 →
      ∀ t ∈ a.1, t ∈ b.1 → f a.2 t ≤ f b.2 t

private theorem regular_rows {es : Edges} (h : ∀ e ∈ es, e.1 ≠ e.2) : Regular (rows es) := by
  have hg (r : List Tag) (hr : r ∈ guards es) : ∃ v, r = guardRow v := by
    simp only [guards, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | ⟨e, _, rfl | rfl⟩ <;> exact ⟨_, rfl⟩
  refine ⟨by simp [rows, guards], fun r hr => ?_⟩
  simp only [rows, List.mem_append, List.mem_map] at hr
  rcases hr with (hr | ⟨⟨e, i⟩, he, rfl⟩) | hr
  · obtain ⟨v, rfl⟩ := hg r hr
    simp [guardRow]
  · have hmem : e ∈ es := by
      simpa using List.mem_map_of_mem (f := Prod.fst) he
    simp [edgeRow, h e hmem]
  · obtain ⟨v, rfl⟩ := hg r hr
    simp [guardRow]

private theorem guard_sum (f : Tag → Fin 3) (v : ℕ) (h : ((guardRow v).map f).Nodup) :
    (f (0, v)).val + (f (1, v)).val + (f (2, v)).val = 3 := by
  simp [guardRow, Fin.ext_iff] at h
  omega

private theorem guard_mem (es : Edges) (e : ℕ × ℕ) (he : e ∈ es) :
    guardRow e.1 ∈ guards es ∧ guardRow e.2 ∈ guards es := by
  constructor <;> apply List.mem_cons_of_mem <;> exact List.mem_flatMap.mpr ⟨e, he, by simp⟩

private theorem paint_rows (es : Edges) : Paintable (rows es) ↔ ∃ c, ColProper c es := by
  constructor
  · rintro ⟨f, hi, hm⟩
    let g := guards es
    let d := es.zipIdx.map edgeRow
    have front (v : ℕ) (hv : guardRow v ∈ g) :
        ∃ i < g.length, (guardRow v, i) ∈ (rows es).zipIdx ∧
          (guardRow v, g.length + d.length + i) ∈ (rows es).zipIdx := by
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hv
      have eq : rows es = g ++ d ++ g := rfl
      refine ⟨i, hi, ?_, ?_⟩ <;> rw [List.mem_zipIdx_iff_getElem?, eq] <;> dsimp only
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left hi,
          List.getElem?_eq_getElem hi, he]
      · rw [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hi, he]
    let c := fun v => if h : guardRow v ∈ g then f (front v h).choose (0, v) else 0
    have frozen (v : ℕ) (hv : guardRow v ∈ g) (a : List Tag × ℕ)
        (ha : a ∈ (rows es).zipIdx) (lo : g.length ≤ a.2) (up : a.2 < g.length + d.length)
        (ht : (0, v) ∈ a.1) : f a.2 (0, v) = c v := by
      let i := (front v hv).choose
      have hspec : i < g.length ∧ (guardRow v, i) ∈ (rows es).zipIdx ∧
          (guardRow v, g.length + d.length + i) ∈ (rows es).zipIdx := (front v hv).choose_spec
      obtain ⟨hil, hl, hr⟩ := hspec
      have hs := guard_sum _ v (hi _ hl)
      have hs' := guard_sum _ v (hi _ hr)
      have le₁ := hm _ hl _ hr (by dsimp; omega) (1, v) (by simp [guardRow]) (by simp [guardRow])
      have le₂ := hm _ hl _ hr (by dsimp; omega) (2, v) (by simp [guardRow]) (by simp [guardRow])
      have l := hm _ hl _ ha (by dsimp; omega) (0, v) (by simp [guardRow]) ht
      have r := hm _ ha _ hr (by dsimp; omega) (0, v) ht (by simp [guardRow])
      dsimp only at le₁ le₂ hs hs' l r
      rw [show c v = f i (0, v) by simp [c, hv, i]]
      omega
    refine ⟨c, fun e he => ?_⟩
    obtain ⟨i, hei, heq⟩ := List.mem_iff_getElem.mp he
    have hi' : i < d.length := by simpa [d] using hei
    let a := (edgeRow (e, i), g.length + i)
    have ha : a ∈ (rows es).zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?, show rows es = g ++ d ++ g from rfl]
      dsimp only [a]
      rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem hi']
      simp [d, heq]
    have hf := frozen e.1 (guard_mem es e he).1 a ha (by simp [a]) (by simpa [a] using hi')
      (by simp [a, edgeRow])
    have hg := frozen e.2 (guard_mem es e he).2 a ha (by simp [a]) (by simpa [a] using hi')
      (by simp [a, edgeRow])
    rw [← hf, ← hg]
    have h := hi a ha
    exact fun he => (List.nodup_cons.mp h).1 (List.mem_cons.mpr (Or.inl he))
  · rintro ⟨c, hc⟩
    let spare := fun i => if h : i < es.length then
      3 - (c es[i].1).val - (c es[i].2).val else 0
    let col : Tag → Fin 3 := fun t => if t.1 = 0 then c t.2 else if t.1 = 1 then
      other₁ (c t.2) else if t.1 = 2 then other₂ (c t.2) else ⟨spare t.2 % 3, by omega⟩
    refine ⟨fun _ => col, ?_, fun _ _ _ _ _ _ _ _ => le_rfl⟩
    have hg (r : List Tag) (hr : r ∈ guards es) : (r.map col).Nodup := by
      have h (v : ℕ) : ((guardRow v).map col).Nodup := by
        simp only [guardRow, List.map_cons, List.map_nil, col, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
        generalize c v = k
        fin_cases k <;> decide
      simp only [guards, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | ⟨e, _, rfl | rfl⟩ <;> exact h _
    rintro ⟨r, i⟩ hi
    have hr : r ∈ rows es := by simpa using List.mem_map_of_mem (f := Prod.fst) hi
    simp only [rows, List.mem_append, List.mem_map] at hr
    rcases hr with (hr | ⟨⟨e, j⟩, he, rfl⟩) | hr
    · exact hg r hr
    · have he' := List.mem_zipIdx_iff_getElem?.mp he
      obtain ⟨hj, heq⟩ := List.getElem?_eq_some_iff.mp he'
      have hne := hc e (List.mem_iff_getElem.mpr ⟨j, hj, heq⟩)
      simp only [edgeRow, col, spare, hj, ↓reduceDIte, heq, List.map_cons, List.map_nil,
        ↓reduceIte, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide]
      simp [Fin.ext_iff] at hne ⊢
      omega
    · exact hg r hr

/-! ### A clock and three passes through the rows -/

private def modulus (rs : Rows) := 6 * rs.length + 1

-- The clock alternates two kinds of jobs. In units of half a processing interval,
-- their sizes are +1 and −1 modulo M. The extra negative job closes the clock.
-- Each data job has size (row index + 3)M; a padding job has size 2M.
private def clock (rs : Rows) : Jobs :=
  let M := modulus rs
  let pass := rs.zipIdx.flatMap fun a => [((4, 0), (a.2 + 2) * M + 1), ((4, 0), M - 1)]
  pass ++ pass ++ pass ++ [((4, 0), 6 * rs.length)]

private def pieces (rs : Rows) : Jobs :=
  let M := modulus rs
  let data := rs.zipIdx.flatMap fun a => a.1.map fun t => (t, (a.2 + 3) * M)
  clock rs ++ data ++ (List.range (3 * rs.length)).map fun i => ((5, i), 2 * M)

private def Packed (bs : Jobs) : Prop :=
  ∃ s : Fin bs.length → ℕ,
    (∀ i j, i < j → (bs.get i).1 = (bs.get j).1 → s i + 2 * (bs.get i).2 ≤ s j) ∧
    ∀ t : ℕ, (∑ i, if s i ≤ t ∧ t < s i + 2 * (bs.get i).2 then 1 else 0) =
      if t < (bs.map Prod.snd).sum then 2 else 0

private theorem pieces_pos {rs : Rows} (h : Regular rs) : ∀ b ∈ pieces rs, 0 < b.2 := by
  have hn := List.length_pos_iff.mpr h.1
  have hm : 1 < modulus rs := by unfold modulus; omega
  intro b hb
  simp only [pieces, clock, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with ((((⟨a, _, rfl | rfl⟩ | ⟨a, _, rfl | rfl⟩) | ⟨a, _, rfl | rfl⟩) | rfl) |
    ⟨a, _, t, _, rfl⟩) | ⟨i, _, rfl⟩ <;> dsimp only <;>
    first | omega | exact Nat.mul_pos (by omega) (by omega)

/-! ### Residues of paths through the clock -/

private def period (m : ℕ) := 4 * m + 2
private def ups (m i : ℕ) := min m ((i + 1) / 2)
private def downs (m i : ℕ) := i - ups m i

-- Positions 0,...,2m are the ordered clock, positions 2m+1,...,4m are the fillers.
private structure Board (m H : ℕ) (s p : ℕ → ℕ) : Prop where
  pos : ∀ i, i ≤ 4 * m → 0 < p i
  horizon : H ≡ 2 * m [MOD period m]
  sign : ∀ i, i ≤ 2 * m →
    p i + 2 * (downs m (i + 1) - downs m i) ≡
      2 * (ups m (i + 1) - ups m i) [MOD period m]
  filler : ∀ i, 2 * m < i → i ≤ 4 * m → p i ≡ 0 [MOD period m]
  order : ∀ i j, i < j → j ≤ 2 * m → s i + p i ≤ s j
  dense : ∀ t, (∑ i ∈ Finset.range (4 * m + 1),
    if s i ≤ t ∧ t < s i + p i then 1 else (0 : ℕ)) = if t < H then 2 else 0

section Board

variable {m H : ℕ} {s p : ℕ → ℕ} (b : Board m H s p)

include b

private theorem Board.end_le (i : ℕ) (hi : i ≤ 4 * m) : s i + p i ≤ H := by
  by_contra! h
  have hp := b.pos _ hi
  let t := s i + p i - 1
  have h' := Finset.single_le_sum (f := fun j =>
    if s j ≤ t ∧ t < s j + p j then 1 else (0 : ℕ)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show i < 4 * m + 1 by omega))
  rw [b.dense, ite_eq_right (show ¬t < H by unfold t; omega),
    ite_eq_left (by unfold t; omega)] at h'
  omega

-- At a cut strictly inside the horizon, the number of jobs starting equals the
-- number finishing. In particular every interior endpoint can be continued.
private theorem Board.cut (t : ℕ) (ht : 0 < t) (hh : t < H) :
    (∃ i ≤ 4 * m, s i = t) ↔ (∃ i ≤ 4 * m, s i + p i = t) := by
  let run := fun i u => if s i ≤ u ∧ u < s i + p i then 1 else (0 : ℕ)
  have hsum : (∑ i ∈ Finset.range (4 * m + 1), run i (t - 1)) =
      ∑ i ∈ Finset.range (4 * m + 1), run i t := by
    unfold run; rw [b.dense, b.dense, ite_eq_left (by omega), ite_eq_left hh]
  constructor
  · rintro ⟨j, hj, he⟩
    by_contra! hn
    have hle (i : ℕ) (hi : i ∈ Finset.range (4 * m + 1)) : run i (t - 1) ≤ run i t := by
      rw [Finset.mem_range] at hi
      specialize hn i (by omega)
      unfold run; split_ifs <;> omega
    have h := (Finset.sum_eq_sum_iff_of_le hle).mp hsum j (Finset.mem_range.mpr (by omega))
    have := b.pos _ hj
    unfold run at h; split_ifs at h <;> omega
  · rintro ⟨j, hj, he⟩
    by_contra! hn
    have hle (i : ℕ) (hi : i ∈ Finset.range (4 * m + 1)) : run i t ≤ run i (t - 1) := by
      rw [Finset.mem_range] at hi
      specialize hn i (by omega)
      unfold run; split_ifs <;> omega
    have h := (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm j (Finset.mem_range.mpr (by omega))
    have := b.pos _ hj
    unfold run at h; split_ifs at h <;> omega

private theorem Board.left_path (t : ℕ) (start : ∃ i ≤ 4 * m, s i = t) (k : ℕ)
    (hk : k ≤ 2 * m) (hs : t ≤ s k) :
    ∃ x ≤ ups m k, ∃ y ≤ downs m k, t + 2 * y ≡ 2 * x [MOD period m] := by
  induction t using Nat.strong_induction_on generalizing k with
  | ind t ih =>
    by_cases ht : t = 0
    · exact ⟨0, by omega, 0, by omega, by simp [ht, Nat.ModEq]⟩
    have := b.pos k (by omega)
    have := b.end_le k (by omega)
    obtain ⟨i, hi, he⟩ := (b.cut t (by omega) (by omega)).mp start
    have hp := b.pos _ hi
    have recu := ih (s i) (by omega) ⟨i, hi, rfl⟩
    by_cases h : i ≤ 2 * m
    · have hik : i < k := by
        by_contra! hki
        rcases hki.eq_or_lt with rfl | hki
        · omega
        · have := b.order k i hki h; omega
      obtain ⟨x, hx, y, hy, e⟩ := recu i h le_rfl
      refine ⟨x + (ups m (i + 1) - ups m i), ?_, y + (downs m (i + 1) - downs m i), ?_, ?_⟩
      · unfold ups at *; omega
      · unfold downs ups at *; omega
      · convert e.add (b.sign i h) using 1 <;> omega
    · obtain ⟨x, hx, y, hy, e⟩ := recu k hk (by omega)
      refine ⟨x, hx, y, hy, ?_⟩
      convert e.add (b.filler i (by omega) hi) using 1; omega

private theorem Board.right_path (t : ℕ) (stop : ∃ i ≤ 4 * m, s i + p i = t) (k : ℕ)
    (hk : k ≤ 2 * m) (hs : s k + p k ≤ t) :
    ∃ x, x + ups m (k + 1) ≤ m ∧ ∃ y, y + downs m (k + 1) ≤ m + 1 ∧
      t + 2 * x ≡ H + 2 * y [MOD period m] := by
  induction ht : H - t using Nat.strong_induction_on generalizing k t with
  | ind n ih =>
    obtain ⟨j, hj, he⟩ := stop
    have := b.end_le _ hj
    have := b.pos _ hj
    by_cases h : t = H
    · refine ⟨0, ?_, 0, ?_, by simp [h, Nat.ModEq]⟩ <;> simp only [downs, ups] <;> omega
    obtain ⟨i, hi, he'⟩ := (b.cut t (by omega) (by omega)).mpr ⟨j, hj, he⟩
    have hp := b.pos _ hi
    have recu := ih (H - (s i + p i)) (by omega) (s i + p i) ⟨i, hi, rfl⟩
    by_cases h' : i ≤ 2 * m
    · have hki : k < i := by
        by_contra! hik
        rcases hik.eq_or_lt with rfl | hik
        · omega
        · have := b.order i k hik hk; omega
      obtain ⟨x, hx, y, hy, e⟩ := recu i h' le_rfl rfl
      refine ⟨x + (ups m (i + 1) - ups m i), ?_, y + (downs m (i + 1) - downs m i), ?_, ?_⟩
      · unfold ups at *; omega
      · unfold downs ups at *; omega
      · rw [Nat.mul_add 2 y, ← Nat.add_assoc H]
        refine Nat.ModEq.trans ?_ (e.add_right (2 * (downs m (i + 1) - downs m i)))
        convert (b.sign i h').symm.add_left (t + 2 * x) using 1 <;> omega
    · obtain ⟨x, hx, y, hy, e⟩ := recu k hk (by omega) rfl
      refine ⟨x, hx, y, hy, Nat.ModEq.trans ?_ e⟩
      convert (b.filler i (by omega) hi).symm.add_left (t + 2 * x) using 1; omega

-- Join a path to the start of job i and a path from its end. Even jobs except
-- the last contribute +2 and odd jobs and the last contribute −2, modulo 4m+2.
-- Only the two extremes of the interval [−2(m+1), 2m] match the horizon.
-- Thus the path uses all jobs of one sign and none of the other sign.
private theorem Board.residue {i : ℕ} (hi : i ≤ 2 * m) :
    (i < 2 * m ∧ i % 2 = 0 → s i ≡ 2 * ups m i [MOD period m]) ∧
    (i = 2 * m ∨ i % 2 = 1 → s i + 2 * downs m i ≡ 0 [MOD period m]) := by
  obtain ⟨x, hx, y, hy, hl⟩ := b.left_path (s i) ⟨i, by omega, rfl⟩ i hi le_rfl
  obtain ⟨u, hu, v, hv, hr⟩ := b.right_path (s i + p i) ⟨i, by omega, rfl⟩ i hi le_rfl
  let a := ups m (i + 1) - ups m i
  let d := downs m (i + 1) - downs m i
  have he : 2 * (x + a + u) ≡ 2 * m + 2 * (y + d + v) [MOD period m] := by
    have l := (hl.add (b.sign i hi)).add_right (2 * u)
    have r := (hr.trans (b.horizon.add_right (2 * v))).add_right (2 * (y + d))
    have h : (s i + 2 * y + (p i + 2 * d) + 2 * u) ≡ 2 * m + 2 * (y + d + v) [MOD period m] := by
      convert r using 1 <;> omega
    convert l.symm.trans h using 1; unfold a; omega
  have ha : x + a + u ≤ m := by unfold a ups at *; omega
  have hd : y + d + v ≤ m + 1 := by unfold d downs ups at *; omega
  have ext : (x + a + u = m ∧ y + d + v = 0) ∨ (x + a + u = 0 ∧ y + d + v = m + 1) := by
    by_cases h : 2 * m + 2 * (y + d + v) < period m
    · have := he.eq_of_lt_of_lt (by unfold period; omega) h
      omega
    · have hz : 2 * m + 2 * (y + d + v) = period m := by unfold period at *; omega
      rw [hz] at he
      have h0 : 2 * (x + a + u) ≡ 0 [MOD period m] := he.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
      have := h0.eq_of_lt_of_lt (by unfold period; omega) (by unfold period; omega)
      unfold period at hz; omega
  constructor
  · intro hp
    have hxy : x = ups m i ∧ y = 0 := by unfold a d downs ups at *; omega
    simpa [hxy.1, hxy.2] using hl
  · intro hn
    have hxy : x = 0 ∧ y = downs m i := by unfold a d downs ups at *; omega
    simpa [hxy.1, hxy.2] using hl

end Board

/-! ### Canonical times of the clock -/

private def base (m : ℕ) (w : ℕ → ℕ) (i : ℕ) :=
  (∑ j ∈ Finset.range i, (w j + 1)) * period m

private def lo (m : ℕ) (w : ℕ → ℕ) (i : ℕ) := base m w i - 2 * i
private def hi (m : ℕ) (w : ℕ → ℕ) (i : ℕ) := base m w i + 2 * i
private def left (m : ℕ) (w : ℕ → ℕ) (i : ℕ) := lo m w i + w i * period m
private def long (m : ℕ) (w : ℕ → ℕ) (i : ℕ) := (w i - 1) * period m + 2
private def right (m : ℕ) (w : ℕ → ℕ) (i : ℕ) := hi m w i + long m w i

private structure Hands (m : ℕ) (w p : ℕ → ℕ) : Prop where
  width : ∀ i < m, 3 ≤ w i
  pos : ∀ i < m, p (2 * i) = long m w i
  neg : ∀ i < m, p (2 * i + 1) = period m - 2
  last : p (2 * m) = period m - 2

section Hands

variable {m i : ℕ} {w p s : ℕ → ℕ}

private theorem base_succ (m : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    base m w (i + 1) = base m w i + w i * period m + period m := by
  simp only [base, Finset.sum_range_succ]; ring

private theorem base_ge (m : ℕ) (w : ℕ → ℕ) (i : ℕ) : 2 * i ≤ base m w i := by
  induction i with
  | zero => omega
  | succ i ih => rw [base_succ]; unfold period; omega

private theorem lo_eq (m : ℕ) (w : ℕ → ℕ) (i : ℕ) : lo m w i + 2 * i = base m w i :=
  Nat.sub_add_cancel (base_ge m w i)

private theorem step_lo (m : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    left m w i + (period m - 2) = lo m w (i + 1) := by
  have h := base_ge m w i
  unfold left lo; rw [base_succ]; unfold period; omega

private theorem finish_lo (m : ℕ) (w : ℕ → ℕ) :
    lo m w m + (period m - 2) = hi m w m := by
  have h := lo_eq m w m
  unfold period hi; omega

private theorem step_hi (h : 3 ≤ w i) : right m w i + 2 * period m = hi m w (i + 1) := by
  have hw : w i * period m = (w i - 1) * period m + period m := by
    exact (congrArg (· * period m) (Nat.sub_add_cancel (show 1 ≤ w i by omega)).symm).trans
      (Nat.succ_mul _ _)
  unfold right hi long; rw [base_succ]; omega

private theorem mod_base (m : ℕ) (w : ℕ → ℕ) (i : ℕ) : base m w i ≡ 0 [MOD period m] :=
  Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)

private theorem mod_hi (m : ℕ) (w : ℕ → ℕ) (i : ℕ) : hi m w i ≡ 2 * i [MOD period m] := by
  simpa only [zero_add, hi] using (mod_base m w i).add_right (2 * i)

private theorem mod_lo (m : ℕ) (w : ℕ → ℕ) (i : ℕ) : lo m w i + 2 * i ≡ 0 [MOD period m] := by
  rw [lo_eq]; exact mod_base _ _ _

private theorem mod_left (m : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    left m w i + 2 * i ≡ 0 [MOD period m] := by
  have h : w i * period m ≡ 0 [MOD period m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  convert (mod_lo m w i).add h using 1; unfold left; omega

private theorem mod_right (m : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    right m w i ≡ 2 * (i + 1) [MOD period m] := by
  have h : (w i - 1) * period m ≡ 0 [MOD period m] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  convert (mod_hi m w i).add (h.add_right 2) using 1; simp only [right, long]

private theorem gap_pos (h : 3 ≤ w i) (hi' : i < m) :
    right m w i < left m w i ∧ left m w i < right m w i + period m := by
  have h₁ := @step_hi m i w h
  have h₂ := lo_eq m w i
  unfold hi at h₁
  rw [base_succ] at h₁
  unfold left
  unfold period at *; omega

private theorem gap_neg (i : ℕ) (h : i + 1 < m) :
    lo m w (i + 1) < hi m w (i + 1) ∧ hi m w (i + 1) < lo m w (i + 1) + period m := by
  have := lo_eq m w (i + 1)
  unfold hi period; omega

private def dial (m : ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  if j = 2 * m then lo m w m else if j % 2 = 0 then hi m w (j / 2) else left m w (j / 2)

private theorem dial_even (w : ℕ → ℕ) (h : i < m) : dial m w (2 * i) = hi m w i := by
  simp [dial, show 2 * i ≠ 2 * m by omega]

private theorem dial_odd (m : ℕ) (w : ℕ → ℕ) (i : ℕ) : dial m w (2 * i + 1) = left m w i := by
  simp [dial, show 2 * i + 1 ≠ 2 * m by omega, show (2 * i + 1) / 2 = i by omega]

private theorem dial_last (m : ℕ) (w : ℕ → ℕ) : dial m w (2 * m) = lo m w m := by simp [dial]

private theorem Hands.gap (a : Hands m w p) {j : ℕ} (hj : j < 2 * m) :
    dial m w j + p j ≤ dial m w (j + 1) ∧ dial m w (j + 1) < dial m w j + p j + period m ∧
      (j + 1 < 2 * m → dial m w j + p j < dial m w (j + 1)) := by
  obtain ⟨i, hi', rfl | rfl⟩ : ∃ i < m, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega, by omega⟩
  · rw [dial_even _ hi', dial_odd, a.pos _ hi']
    have h := gap_pos (a.width i hi') hi'
    exact ⟨h.1.le, h.2, fun _ => h.1⟩
  · rw [dial_odd, a.neg _ hi', step_lo, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
    by_cases h : i + 1 = m
    · rw [h, dial_last]; unfold period; omega
    · rw [dial_even _ (by omega)]
      have hg := gap_neg (w := w) i (by omega : i + 1 < m)
      exact ⟨hg.1.le, hg.2, fun _ => hg.1⟩

-- Each start is congruent to its proposed time. Since the proposed gaps are
-- shorter than one period, induction from zero bounds the starts below, and
-- backwards induction from the horizon bounds them above.
private theorem Board.rigid (b : Board m (hi m w m) s p) (a : Hands m w p) :
    ∀ j ≤ 2 * m, s j = dial m w j := by
  have congru (j : ℕ) (hj : j ≤ 2 * m) : s j ≡ dial m w j [MOD period m] := by
    obtain ⟨hp, hn⟩ := b.residue hj
    by_cases h : j = 2 * m
    · subst j
      specialize hn (Or.inl rfl)
      rw [show downs m (2 * m) = m by unfold downs ups; omega] at hn
      rw [dial_last]
      exact Nat.ModEq.add_right_cancel' _ (hn.trans (mod_lo m w m).symm)
    obtain ⟨i, hi', rfl | rfl⟩ : ∃ i < m, j = 2 * i ∨ j = 2 * i + 1 := ⟨j / 2, by omega, by omega⟩
    · specialize hp (by omega)
      rw [show ups m (2 * i) = i by unfold ups; omega] at hp
      rw [dial_even _ hi']
      exact hp.trans (mod_hi m w i).symm
    · specialize hn (by omega)
      rw [show downs m (2 * i + 1) = i by unfold downs ups; omega] at hn
      rw [dial_odd]
      exact Nat.ModEq.add_right_cancel' _ (hn.trans (mod_left m w i).symm)
  have le (j : ℕ) (hj : j ≤ 2 * m) : dial m w j ≤ s j := by
    induction j with
    | zero => by_cases h : m = 0 <;> simp [dial, lo, base, hi, h]
    | succ j ih =>
      have := ih (by omega)
      have := (a.gap (show j < 2 * m by omega)).2.1
      have := b.order j (j + 1) (by omega) hj
      exact (congru _ hj).symm.le_of_lt_add (by omega)
  have top : s (2 * m) ≤ dial m w (2 * m) := by
    have h := b.end_le (2 * m) (by omega)
    rw [a.last, ← finish_lo] at h
    rw [dial_last]; omega
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => exact le_antisymm top (le _ le_rfl)
  | of_succ j hj ih =>
    have h := (a.gap hj).2.1
    have h' := b.order j (j + 1) (by omega) hj
    exact le_antisymm ((congru j hj.le).le_of_lt_add (by omega)) (le _ hj.le)

end Hands

private def width (L i : ℕ) := i % L + 3

private def symbol (rs : Rows) (j : ℕ) := (rs.getD (j / 3) []).getD (j % 3) (0, 0)

private def Passes (rs : Rows) : Prop :=
  let m := 3 * rs.length
  ∃ f : ℕ → ℕ,
    (∀ i < m, f i < m ∧ f i % rs.length = i / 3) ∧
    (∀ i < m, ∀ j < m, f i = f j → i = j) ∧
    ∀ i j, i < j → j < m → symbol rs i = symbol rs j → f i < f j

private theorem row_get {rs : Rows} (h : Regular rs) {i : ℕ} (hi : i < 3 * rs.length) :
    ∃ r, (r, i / 3) ∈ rs.zipIdx ∧ r[i % 3]? = some (symbol rs i) ∧ symbol rs i ∈ r := by
  have hj : i / 3 < rs.length := by omega
  let r := rs[i / 3]
  have hr : r ∈ rs := List.getElem_mem hj
  have hk : i % 3 < r.length := by rw [(h.2 r hr).1]; omega
  have hs : symbol rs i = r[i % 3] := by
    simp only [symbol, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    change r[i % 3]?.getD _ = _
    rw [List.getElem?_eq_getElem hk]; rfl
  refine ⟨r, List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj), ?_, ?_⟩
  · rw [hs]; exact List.getElem?_eq_getElem _
  · rw [hs]; exact List.getElem_mem _

private theorem same_symbol {rs : Rows} (h : Regular rs) {i j : ℕ}
    (hi : i < 3 * rs.length) (hj : j < 3 * rs.length) (hij : i / 3 = j / 3)
    (e : symbol rs i = symbol rs j) : i = j := by
  obtain ⟨r, hr, hr', _⟩ := row_get h hi
  obtain ⟨u, hu, hu', _⟩ := row_get h hj
  rw [List.mem_zipIdx_iff_getElem?] at hr hu
  dsimp only at hr hu
  rw [hij, hu] at hr
  obtain rfl := Option.some.inj hr
  obtain ⟨a, ha⟩ := List.getElem?_eq_some_iff.mp hr'
  obtain ⟨b, hb⟩ := List.getElem?_eq_some_iff.mp hu'
  have hm : u ∈ rs := List.mem_iff_getElem.mpr ⟨_, List.getElem?_eq_some_iff.mp hu |>.choose,
    List.getElem?_eq_some_iff.mp hu |>.choose_spec⟩
  have eq : i % 3 = j % 3 := (List.Nodup.getElem_inj_iff (h.2 _ hm).2.1).mp
    (ha.trans (e.trans hb.symm))
  omega

private theorem passes_of_paint {rs : Rows} (h : Regular rs) (paint : Paintable rs) :
    Passes rs := by
  obtain ⟨c, hn, ho⟩ := paint
  let L := rs.length
  let col := fun i => c (i / 3) (symbol rs i)
  let f := fun i => (col i).val * L + i / 3
  have hl : 0 < L := List.length_pos_iff.mpr h.1
  have modf (i : ℕ) (hi : i < 3 * L) : f i % L = i / 3 := by
    rw [show f i = i / 3 + (col i).val * L by unfold f; omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨f, fun i hi => ⟨?_, modf i hi⟩, ?_, ?_⟩
  · have hm := Nat.mul_le_mul_right L (show (col i).val + 1 ≤ 3 from (col i).isLt)
    rw [Nat.succ_mul] at hm
    change i < 3 * L at hi
    change (col i).val * L + i / 3 < 3 * L
    omega
  · intro i hi j hj he
    have he' := (modf i hi).symm.trans ((congrArg (· % L) he).trans (modf j hj))
    have eq : col i = col j := Fin.ext (Nat.mul_right_cancel hl (by unfold f at he; omega))
    obtain ⟨r, hr, _, hm⟩ := row_get h hi
    obtain ⟨v, hv, _, hm'⟩ := row_get h hj
    rw [← he'] at hv
    have hv' : v = r := Option.some.inj ((List.mem_zipIdx_iff_getElem?.mp hv).symm.trans
      (List.mem_zipIdx_iff_getElem?.mp hr))
    subst v
    have hmem : r ∈ rs := by simpa using List.mem_map_of_mem (f := Prod.fst) hr
    apply same_symbol h hi hj he'
    apply (List.nodup_map_iff_inj_on (h.2 r hmem).2.1).mp (hn _ hr) _ hm _ hm'
    dsimp only [col] at eq ⊢
    rwa [← he'] at eq
  · intro i j hij hj e
    have hi := hij.trans hj
    have lt : i / 3 < j / 3 := by
      by_contra! he
      exact hij.ne (same_symbol h hi hj (by omega) e)
    obtain ⟨r, hr, _, hm⟩ := row_get h hi
    obtain ⟨v, hv, _, hm'⟩ := row_get h hj
    have hc : col i ≤ col j := by
      unfold col; rw [← e] at hm' ⊢
      exact ho _ hr _ hv lt _ hm hm'
    exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ hc) lt

private theorem paint_of_passes {rs : Rows} (h : Regular rs) (passes : Passes rs) :
    Paintable rs := by
  obtain ⟨f, hf, hinj, ho⟩ := passes
  let L := rs.length
  have hL : 0 < L := List.length_pos_iff.mpr h.1
  let loc := fun j t => 3 * j + (rs.getD j []).idxOf t
  let c := fun j t => (⟨f (loc j t) / L % 3, by omega⟩ : Fin 3)
  have pos (a : List Tag × ℕ) (ha : a ∈ rs.zipIdx) (t : Tag) (ht : t ∈ a.1) :
      loc a.2 t < 3 * L ∧ loc a.2 t / 3 = a.2 ∧ symbol rs (loc a.2 t) = t ∧
      f (loc a.2 t) = (c a.2 t).val * L + a.2 := by
    have hr : a.1 ∈ rs := by simpa using List.mem_map_of_mem (f := Prod.fst) ha
    have hlen := (h.2 _ hr).1
    have hj := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ha)).choose
    have he : rs.getD a.2 [] = a.1 := by
      rw [List.getD_eq_getElem?_getD, List.mem_zipIdx_iff_getElem?.mp ha]; rfl
    have hix := List.idxOf_lt_length_iff.mpr ht
    have hloc : loc a.2 t = 3 * a.2 + a.1.idxOf t := by simp only [loc, he]
    have bl : loc a.2 t < 3 * L := by unfold L; omega
    have eq : loc a.2 t / 3 = a.2 := by omega
    refine ⟨bl, eq, ?_, ?_⟩
    · rw [symbol, eq, he, show loc a.2 t % 3 = a.1.idxOf t by omega,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix, List.getElem_idxOf hix]; rfl
    · obtain ⟨hb, hm⟩ := hf _ bl
      rw [eq] at hm
      have hd : f (loc a.2 t) / L < 3 := (Nat.div_lt_iff_lt_mul hL).mpr hb
      have hv := Nat.mod_add_div (f (loc a.2 t)) L
      dsimp only [c]; rw [Nat.mod_eq_of_lt hd, Nat.mul_comm _ L]
      change f (loc a.2 t) % L = _ at hm
      omega
  refine ⟨c, fun a ha => ?_, fun a ha b hb hlt t hta htb => ?_⟩
  · have hr : a.1 ∈ rs := by simpa using List.mem_map_of_mem (f := Prod.fst) ha
    apply (List.nodup_map_iff_inj_on (h.2 _ hr).2.1).mpr
    intro x hx y hy e
    obtain ⟨bx, _, ex, fx⟩ := pos a ha x hx
    obtain ⟨by', _, ey, fy⟩ := pos a ha y hy
    have eq := hinj _ bx _ by' (by rw [fx, fy, e])
    rw [← ex, ← ey, eq]
  · obtain ⟨_, ea, sa, fa⟩ := pos a ha t hta
    obtain ⟨bb, eb, sb, fb⟩ := pos b hb t htb
    have lt := ho _ _ (by omega) bb (sa.trans sb.symm)
    by_contra! hn
    have hm := Nat.mul_le_mul_right L (show (c b.2 t).val + 1 ≤ (c a.2 t).val from hn)
    rw [Nat.succ_mul] at hm
    have : b.2 < L := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hb)).choose
    omega

/-! ### Blocks of equal average processing time -/

-- A block of size p consists of p jobs of total length 2p. Its chain tag is
-- unchanged, so the short jobs cannot precede the long one or each other out of turn.
private def expand (b : Tag × ℕ) : Jobs :=
  (b.1, b.2 + 1) :: List.replicate (b.2 - 1) (b.1, 1)

private def arcs (js : Jobs) : Edges :=
  js.zipIdx.flatMap fun a => js.zipIdx.flatMap fun b =>
    if a.1.1 == b.1.1 && decide (a.2 < b.2) then [(a.2, b.2)] else []

private def bound (bs : Jobs) : ℕ :=
  let T := (bs.map Prod.snd).sum
  (T * T + (bs.map fun b => b.2 * (b.2 + 1)).sum) / 2

private def raw (js : Jobs) (K : ℕ) : Inst :=
  (2, js.map (fun j => (j.2, 1)), K, arcs js)

private def instanceOf (bs : Jobs) := raw (bs.flatMap expand) (bound bs)

private theorem arc_iff (js : Jobs) (i j : ℕ) : (i, j) ∈ arcs js ↔
    ∃ a b, js[i]? = some a ∧ js[j]? = some b ∧ a.1 = b.1 ∧ i < j := by
  simp only [arcs, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨a, x⟩, ha, ⟨b, y⟩, hb, h⟩
    dsimp only at ha hb h
    split at h
    · rename_i ht
      simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
      exact ⟨a, b, ha, hb, ht⟩
    · contradiction
  · rintro ⟨a, b, ha, hb, hab, hij⟩
    exact ⟨(a, i), ha, (b, j), hb, by simp [hab, hij]⟩

private def name (js : Jobs) (i : ℕ) : Tag := (js[i]?.getD ((0, 0), 0)).1

private theorem prec_iff {js : Jobs} {K : ℕ} (i j : Task (raw js K)) :
    Prec (raw js K) i j ↔ i < j ∧ name js i = name js j := by
  have hi : i.val < js.length := by simpa [raw] using i.isLt
  have hj : j.val < js.length := by simpa [raw] using j.isLt
  change (i.val, j.val) ∈ arcs js ↔ _
  rw [arc_iff]
  simp [name, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, and_comm]

private theorem formed_raw {js : Jobs} {K : ℕ} (hk : 0 < K) (hj : ∀ j ∈ js, 0 < j.2) :
    WellFormed (raw js K) := by
  have hin : IsInTree (raw js K) := by
    rintro i a b ⟨ha, na⟩ ⟨hb, nb⟩
    obtain ⟨_, ea⟩ := (prec_iff _ _).mp ha
    obtain ⟨_, eb⟩ := (prec_iff _ _).mp hb
    rcases lt_trichotomy a b with h | h | h
    · exact (nb a ⟨ha, (prec_iff _ _).mpr ⟨h, ea.symm.trans eb⟩⟩).elim
    · exact h
    · exact (na b ⟨hb, (prec_iff _ _).mpr ⟨h, eb.symm.trans ea⟩⟩).elim
  have hout : IsOutTree (raw js K) := by
    rintro i a b ⟨ha, na⟩ ⟨hb, nb⟩
    obtain ⟨_, ea⟩ := (prec_iff _ _).mp ha
    obtain ⟨_, eb⟩ := (prec_iff _ _).mp hb
    rcases lt_trichotomy a b with h | h | h
    · exact (na b ⟨(prec_iff _ _).mpr ⟨h, ea.trans eb.symm⟩, hb⟩).elim
    · exact h
    · exact (nb a ⟨(prec_iff _ _).mpr ⟨h, eb.trans ea.symm⟩, ha⟩).elim
  have one : ∀ p ∈ (raw js K).2.1, p.2 = 1 := by
    intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    rfl
  refine ⟨⟨⟨Nat.succ_pos 1, ?_, hk⟩, rfl, fun p hp q hq => (one p hp).trans (one q hq).symm,
    ?_, ?_, Or.inl hin⟩, hin, hout, one⟩
  · intro p hp
    obtain ⟨j, h, rfl⟩ := List.mem_map.mp hp
    exact ⟨hj j h, Nat.succ_pos 0⟩
  · rintro ⟨i, j⟩ hij
    obtain ⟨_, _, hi, hj, _⟩ := (arc_iff js i j).mp hij
    simpa only [raw, List.length_map] using
      And.intro (List.getElem?_eq_some_iff.mp hi).choose (List.getElem?_eq_some_iff.mp hj).choose
  · refine { irrefl := fun i h => (lt_irrefl i) ((prec_iff i i).mp h).1,
             trans := fun a b c h k => ?_ }
    rw [prec_iff] at h k ⊢
    exact ⟨h.1.trans k.1, h.2.trans k.2⟩

private theorem formed {bs : Jobs} (hne : bs ≠ []) (hp : ∀ b ∈ bs, 0 < b.2) :
    WellFormed (instanceOf bs) := by
  apply formed_raw
  · obtain _ | ⟨b, bs⟩ := bs
    · contradiction
    have h := hp b (by simp)
    have : 2 ≤ b.2 * (b.2 + 1) := (Nat.le_mul_of_pos_left _ h).trans' (by omega)
    simp only [bound, List.map_cons, List.sum_cons]
    omega
  · intro j hj
    obtain ⟨b, _, h⟩ := List.mem_flatMap.mp hj
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.succ_pos _
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp h
      exact Nat.succ_pos 0

private abbrev Ready := Tag → ℕ

private def use (s p t : ℕ) : ℕ := if s ≤ t ∧ t < s + p then 1 else 0

private def moment (s p : ℕ) := 2 * s * p + p * p

-- The second counter is the sum of the odd numbers 2t+1 over occupied slots.
private inductive Run (q : ℕ) : Jobs → Ready → (ℕ → ℕ) → ℕ → ℕ → Prop
  | nil (r) : Run q [] r (fun _ => 0) 0 0
  | cons {js r f c a} (u : Tag) (p s : ℕ) (h : r u ≤ s)
      (rest : Run q js (Function.update r u (s + q * p)) f c a) :
      Run q ((u, p) :: js) r (fun t => use s (q * p) t + f t)
        (s + q * p + c) (moment s (q * p) + a)

private theorem run_iff (q : ℕ) (js : Jobs) (r : Ready) (f : ℕ → ℕ) (c : ℕ) :
    (∃ a, Run q js r f c a) ↔ ∃ s : Fin js.length → ℕ,
      (∀ i, r (js.get i).1 ≤ s i) ∧
      (∀ i j, i < j → (js.get i).1 = (js.get j).1 → s i + q * (js.get i).2 ≤ s j) ∧
      f = (fun t => ∑ i, use (s i) (q * (js.get i).2) t) ∧
      c = ∑ i, (s i + q * (js.get i).2) := by
  induction js generalizing r f c with
  | nil =>
    constructor
    · rintro ⟨_, h⟩; cases h; exact ⟨fun _ => 0, by simp⟩
    · rintro ⟨_, _, _, rfl, rfl⟩; exact ⟨0, by simpa using Run.nil (q := q) r⟩
  | cons j js ih =>
    obtain ⟨u, p⟩ := j
    constructor
    · rintro ⟨_, h⟩
      cases h with
      | cons _ _ s hs rest =>
        obtain ⟨v, hv, ho, rfl, rfl⟩ := (ih _ _ _).mp ⟨_, rest⟩
        refine ⟨Fin.cons s v, ?_, ?_, ?_, ?_⟩
        · intro i
          cases i using Fin.cases with
          | zero => exact hs
          | succ i =>
            have h := hv i
            change r (js.get i).1 ≤ v i
            by_cases e : (js.get i).1 = u
            · rw [e, Function.update_self] at h
              rw [e]; exact hs.trans ((Nat.le_add_right _ _).trans h)
            · rw [Function.update_of_ne e] at h
              exact h
        · intro i j
          cases j using Fin.cases with
          | zero => simp
          | succ j =>
            cases i using Fin.cases with
            | zero =>
              intro _ e
              change u = (js.get j).1 at e
              have h := hv j
              rw [← e, Function.update_self] at h
              exact h
            | succ i => exact fun h => ho i j (Fin.succ_lt_succ_iff.mp h)
        · simp [Fin.sum_univ_succ]
        · simp [Fin.sum_univ_succ]
    · rintro ⟨s, hs, ho, rfl, rfl⟩
      obtain ⟨a, ha⟩ := (ih (Function.update r u (s 0 + q * p)) _ _).mpr
        ⟨fun i => s i.succ, fun i => by
          by_cases e : (js.get i).1 = u
          · rw [e, Function.update_self]
            exact ho 0 i.succ (Fin.succ_pos _) e.symm
          · rw [Function.update_of_ne e]
            exact hs i.succ,
          fun i j h => ho i.succ j.succ (Fin.succ_lt_succ_iff.mpr h), rfl, rfl⟩
      refine ⟨moment (s 0) (q * p) + a, ?_⟩
      simpa [Fin.sum_univ_succ] using Run.cons u p (s 0) (hs 0) ha

private theorem raw_iff (js : Jobs) (K : ℕ) :
    TwoProcessorTreePrecedenceCompletionTimeFeasible (raw js K) ↔
      ∃ f c a, Run 1 js (fun _ => 0) f c a ∧ (∀ t, f t ≤ 2) ∧ c ≤ K := by
  have core : (∃ f c a, Run 1 js (fun _ => 0) f c a ∧ (∀ t, f t ≤ 2) ∧ c ≤ K) ↔
      ∃ s : Fin js.length → ℕ, (∀ t, ∑ i, use (s i) (js.get i).2 t ≤ 2) ∧
      (∀ i j, i < j → (js.get i).1 = (js.get j).1 → s i + (js.get i).2 ≤ s j) ∧
      ∑ i, (s i + (js.get i).2) ≤ K := by
    constructor
    · rintro ⟨f, c, a, h, hf, hc⟩
      have ht := (run_iff 1 js (fun _ => 0) f c).mp ⟨a, h⟩
      simp only [one_mul] at ht
      obtain ⟨s, _, ho, rfl, rfl⟩ := ht
      exact ⟨s, hf, ho, hc⟩
    · rintro ⟨s, hf, ho, hc⟩
      obtain ⟨a, ha⟩ := (run_iff 1 js (fun _ => 0)
        (fun t => ∑ i, use (s i) (js.get i).2 t) (∑ i, (s i + (js.get i).2))).mpr
        ⟨s, fun _ => Nat.zero_le _, by simpa only [one_mul] using ho, by simp, by simp⟩
      exact ⟨_, _, a, ha, hf, hc⟩
  rw [core]
  let e : Task (raw js K) ≃ Fin js.length := finCongr (by simp [raw])
  have hp (i : Task (raw js K)) : taskLength (toParent (raw js K)) i = (js.get (e i)).2 := by
    unfold taskLength
    rw [List.get_eq_getElem]; simp only [toParent, raw, List.getElem_map]; rfl
  have hw (i : Task (raw js K)) : weight (toParent (raw js K)) i = 1 := by
    unfold weight
    rw [List.get_eq_getElem]; simp only [toParent, raw, List.getElem_map]
  have he (i : Task (raw js K)) : name js i = (js.get (e i)).1 := by
    change name js (e i).val = _
    simp [name]
  have step (s : Fin js.length → ℕ) :
      ((∀ t, (running (toParent (raw js K)) (s ∘ e) t).card ≤ 2) ∧
        (∀ i j, Prec (raw js K) i j → s (e i) + taskLength (toParent (raw js K)) i ≤ s (e j)) ∧
        weightedCompletionTime (toParent (raw js K)) (s ∘ e) ≤ K) ↔
      ((∀ t, ∑ i, use (s i) (js.get i).2 t ≤ 2) ∧
        (∀ i j, i < j → (js.get i).1 = (js.get j).1 → s i + (js.get i).2 ≤ s j) ∧
        ∑ i, (s i + (js.get i).2) ≤ K) := by
    simp only [running, Finset.card_filter, Function.comp_apply, hp, weightedCompletionTime,
      hw, mul_one, prec_iff, he, use]
    refine and_congr (forall_congr' fun t => ?_) (and_congr ?_ ?_)
    · rw [← Equiv.sum_comp e (fun i => if s i ≤ t ∧ t < s i + (js.get i).2 then 1 else (0 : ℕ))]
    · simp only [and_imp]
      constructor
      · intro h i j
        obtain ⟨i, rfl⟩ := e.surjective i
        obtain ⟨j, rfl⟩ := e.surjective j
        exact h i j
      · exact fun h i j => h (e i) (e j)
    · rw [← Equiv.sum_comp e (fun i => s i + (js.get i).2)]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s ∘ e.symm, (step _).mp ?_⟩
    simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id,
      Function.comp_apply, Equiv.symm_apply_apply]
    exact hs
  · rintro ⟨s, hs⟩; exact ⟨s ∘ e, (step _).mpr hs⟩

private theorem packed_iff (bs : Jobs) (f : ℕ → ℕ)
    (hf : ∀ t, f t = if t < (bs.map Prod.snd).sum then 2 else 0) :
    Packed bs ↔ ∃ c a, Run 2 bs (fun _ => 0) f c a := by
  simp only [run_iff, Nat.zero_le, implies_true, true_and]
  constructor
  · rintro ⟨s, ho, hs⟩
    exact ⟨_, s, ho, funext fun t => (hf t).trans (hs t).symm, rfl⟩
  · rintro ⟨_, s, ho, h, _⟩
    exact ⟨s, ho, fun t => (congrFun h t).symm.trans (hf t)⟩

private theorem Run.weaken {q js r f c a} (h : Run q js r f c a) {r' : Ready}
    (hr : ∀ t, r' t ≤ r t) : Run q js r' f c a := by
  induction h generalizing r' with
  | nil => exact .nil _
  | cons u p s hs rest ih =>
    refine .cons u p s ((hr u).trans hs) (ih fun v => ?_)
    by_cases hv : v = u
    · simp [hv]
    · simpa only [Function.update_of_ne hv] using hr v

private theorem use_join (s p k t : ℕ) :
    use s p t + use (s + p) k t = use s (p + k) t := by
  unfold use; split_ifs <;> omega

private theorem count_change {n : ℕ} (x y : ℕ → ℕ) (t : ℕ) :
    (∑ i ∈ Finset.range n, use (x i) (y i) t) +
      (∑ i ∈ Finset.range n, if x i + y i = t then 1 else (0 : ℕ)) =
    (if t = 0 then 0 else ∑ i ∈ Finset.range n, use (x i) (y i) (t - 1)) +
      ∑ i ∈ Finset.range n, if x i = t then 1 else (0 : ℕ) := by
  have he : (if t = 0 then 0 else ∑ i ∈ Finset.range n, use (x i) (y i) (t - 1)) =
      ∑ i ∈ Finset.range n, if t = 0 then 0 else use (x i) (y i) (t - 1) := by
    by_cases ht : t = 0 <;> simp [ht]
  rw [he, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold use; split_ifs <;> omega

private theorem swap_cover {n : ℕ} (x y : ℕ → ℕ)
    (h : ∀ i < n, ∃ j < n, y j = x i)
    (hi : ∀ i < n, ∀ j < n, x i = x j → i = j) :
    ∀ j < n, ∃ i < n, x i = y j := by
  have e (i : Fin n) : ∃ j : Fin n, y j = x i := by
    obtain ⟨j, hj, e⟩ := h i i.isLt
    exact ⟨⟨j, hj⟩, e⟩
  choose f hf using e
  have inj : Function.Injective f := by
    intro i j h
    exact Fin.ext (hi _ i.isLt _ j.isLt (by rw [← hf, ← hf, h]))
  intro j hj
  obtain ⟨i, he⟩ := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩ |>.2 ⟨j, hj⟩
  exact ⟨i, i.isLt, by rw [← hf, he]⟩

-- The gap starts have distinct residues modulo D; every gap ends in the same
-- residue in which it started. Compare occupancy changes: each start forces a
-- start of a filler and each end forces an end. There are just enough fillers,
-- so a residue identifies both endpoints of the same filler.
private theorem match_gaps {n D : ℕ} (x y u v : ℕ → ℕ)
    (hx : ∀ i < n, 0 < y i ∧ y i ≡ 0 [MOD D])
    (hu : ∀ i < n, v i ≡ 0 [MOD D])
    (hd : ∀ i < n, ∀ j < n, x i ≡ x j [MOD D] → i = j)
    (h : ∀ t, (∑ i ∈ Finset.range n, use (x i) (y i) t) =
      ∑ i ∈ Finset.range n, use (u i) (v i) t) :
    (∀ j < n, ∃ i < n, x i = u j ∧ y i = v j) ∧
      ∀ i < n, ∀ j < n, u i = u j → i = j := by
  let cnt := fun (z : ℕ → ℕ) t => ∑ i ∈ Finset.range n, if z i = t then 1 else (0 : ℕ)
  have hit (z : ℕ → ℕ) (t : ℕ) : 0 < cnt z t ↔ ∃ i < n, z i = t := by
    simp [cnt, Finset.sum_boole, Finset.card_pos, Finset.Nonempty]
  have jump (t : ℕ) : cnt x t + cnt (fun i => u i + v i) t =
      cnt u t + cnt (fun i => x i + y i) t := by
    have h1 := count_change (n := n) x y t
    have h2 := count_change (n := n) u v t
    rw [h t, h (t - 1)] at h1
    simp only [cnt]; omega
  have sep (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) : x i + y i ≠ x j := by
    intro he
    have e : x i = x j ∨ i = j := Or.inr (hd i hi j hj (by
      simpa only [add_zero, he] using ((hx i hi).2.add_left (x i)).symm))
    have := (hx i hi).1
    rcases e with e | rfl <;> omega
  have first (i : ℕ) (hi : i < n) : ∃ j < n, u j = x i := by
    have hz : ¬0 < cnt (fun j => x j + y j) (x i) := by
      rw [hit]; exact fun ⟨j, hj, e⟩ => sep j hj i hi e
    have := (hit x (x i)).mpr ⟨i, hi, rfl⟩
    have := jump (x i)
    apply (hit _ _).mp; omega
  have last (i : ℕ) (hi : i < n) : ∃ j < n, u j + v j = x i + y i := by
    have hz : ¬0 < cnt x (x i + y i) := by
      rw [hit]; exact fun ⟨j, hj, e⟩ => sep i hi j hj e.symm
    have := (hit (fun j => x j + y j) (x i + y i)).mpr ⟨i, hi, rfl⟩
    have := jump (x i + y i)
    apply (hit (fun j => u j + v j) _).mp; omega
  have e (i : Fin n) : ∃ j : Fin n, u j = x i := by
    obtain ⟨j, hj, e⟩ := first i i.isLt
    exact ⟨⟨j, hj⟩, e⟩
  choose f hf using e
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, rfl⟩
    intro i j hij
    exact Fin.ext (hd _ i.isLt _ j.isLt (by rw [← hf, ← hf, hij]))
  have unique (i : ℕ) (hi : i < n) (j : ℕ) (hj : j < n) (e : u i ≡ u j [MOD D]) : i = j := by
    obtain ⟨a, ha⟩ := bij.2 ⟨i, hi⟩
    obtain ⟨b, hb⟩ := bij.2 ⟨j, hj⟩
    have hab : a = b := Fin.ext (hd _ a.isLt _ b.isLt (by rw [← hf, ← hf, ha, hb]; exact e))
    subst b; exact congrArg Fin.val (ha.symm.trans hb)
  refine ⟨fun j hj => ?_, fun i hi j hj e => unique i hi j hj (by rw [e])⟩
  obtain ⟨i, hi, he⟩ := swap_cover x u first (fun i hi j hj h => hd i hi j hj (by rw [h])) j hj
  obtain ⟨k, hk, he'⟩ := last i hi
  have e : u k ≡ u j [MOD D] := by
    have h1 := (hu k hk).add_left (u k)
    have h2 := (hx i hi).2.add_left (x i)
    rw [he', add_zero] at h1
    rw [add_zero] at h2
    rw [← he]; exact h1.symm.trans h2
  obtain rfl := unique k hk j hj e
  exact ⟨i, hi, he, by omega⟩

private def gapStart (m : ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  if j < m then lo m w j else right m w (j - m)

private def gapLen (m : ℕ) (w : ℕ → ℕ) (j : ℕ) :=
  if j < m then w j * period m else 2 * period m

private theorem gap_distinct {m : ℕ} (w : ℕ → ℕ) (i : ℕ) (hi' : i < 2 * m) (j : ℕ)
    (hj : j < 2 * m) (e : gapStart m w i ≡ gapStart m w j [MOD period m]) : i = j := by
  have sep (i j : ℕ) (hi : i < m) (hj : j < m)
      (h : lo m w i ≡ right m w j [MOD period m]) : False := by
    have h' := (mod_lo m w i).symm.trans ((h.trans (mod_right m w j)).add_right (2 * i))
    have := h'.eq_of_lt_of_lt (by unfold period; omega) (by unfold period; omega)
    omega
  unfold gapStart at e
  split_ifs at e with a b b
  · have h := (mod_lo m w i).symm.trans (e.add_right (2 * i))
    have h' := (mod_lo m w j).trans h
    have eq := Nat.ModEq.add_left_cancel' _ h'
    have := eq.eq_of_lt_of_lt (by unfold period; omega) (by unfold period; omega)
    omega
  · exact (sep i (j - m) a (by omega) e).elim
  · exact (sep j (i - m) b (by omega) e.symm).elim
  · have h := (mod_right m w (i - m)).symm.trans (e.trans (mod_right m w (j - m)))
    have := h.eq_of_lt_of_lt (by unfold period; omega) (by unfold period; omega)
    omega

-- The clock intervals and the proposed gaps cover the horizon exactly twice.
-- In each step join a data gap and a negative job on one processor, and a
-- positive job and a padding gap on the other.
private theorem Hands.cover {m : ℕ} {w p : ℕ → ℕ} (a : Hands m w p) (t : ℕ) :
    (∑ i ∈ Finset.range (2 * m + 1), use (dial m w i) (p i) t) +
      (∑ j ∈ Finset.range (2 * m), use (gapStart m w j) (gapLen m w j) t) =
      if t < hi m w m then 2 else 0 := by
  have aux (n : ℕ) (hn : n ≤ m) :
      (∑ i ∈ Finset.range (2 * n), use (dial m w i) (p i) t) +
        (∑ j ∈ Finset.range n, (use (lo m w j) (w j * period m) t +
          use (right m w j) (2 * period m) t)) =
      use 0 (lo m w n) t + use 0 (hi m w n) t := by
    induction n with
    | zero => simp [lo, hi, base, use]
    | succ n ih =>
      have hn' : n < m := hn
      specialize ih (by omega)
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, dial_even _ hn', dial_odd,
        a.pos _ hn', a.neg _ hn']
      have j₁ := use_join 0 (lo m w n) (w n * period m) t
      have j₂ := use_join 0 (left m w n) (period m - 2) t
      have j₃ := use_join 0 (hi m w n) (long m w n) t
      have j₄ := use_join 0 (right m w n) (2 * period m) t
      rw [zero_add] at j₁ j₂ j₃ j₄
      rw [step_lo] at j₂
      rw [step_hi (a.width _ hn')] at j₄
      change use 0 (lo m w n) t + use (lo m w n) (w n * period m) t = use 0 (left m w n) t at j₁
      change use 0 (hi m w n) t + use (hi m w n) (long m w n) t = use 0 (right m w n) t at j₃
      omega
  have eq : (∑ j ∈ Finset.range (2 * m), use (gapStart m w j) (gapLen m w j) t) =
      ∑ j ∈ Finset.range m, (use (lo m w j) (w j * period m) t +
        use (right m w j) (2 * period m) t) := by
    rw [two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by simp [gapStart, gapLen, Finset.mem_range.mp hj]
  rw [eq, Finset.sum_range_succ, dial_last, a.last]
  have h := aux m le_rfl
  have j := use_join 0 (lo m w m) (period m - 2) t
  rw [zero_add, finish_lo] at j
  have h' : use 0 (hi m w m) t + use 0 (hi m w m) t = if t < hi m w m then 2 else 0 := by
    simp only [use, Nat.zero_le, true_and, zero_add]; split <;> rfl
  omega

private def dur (js : Jobs) (i : ℕ) := 2 * (js[i]?.getD ((0, 0), 0)).2

private def offset (m j : ℕ) := 2 * m + 1 + j

private structure Layout (rs : Rows) (js : Jobs) : Prop where
  len : js.length = 4 * (3 * rs.length) + 1
  hands : Hands (3 * rs.length) (width rs.length) (dur js)
  tags : ∀ i ≤ 2 * (3 * rs.length), name js i = (4, 0)
  data : ∀ j < 3 * rs.length,
    name js (offset (3 * rs.length) j) = symbol rs j ∧
    dur js (offset (3 * rs.length) j) = (j / 3 + 3) * period (3 * rs.length)
  pads : ∀ j < 3 * rs.length,
    name js (offset (3 * rs.length) (3 * rs.length + j)) = (5, j) ∧
    dur js (offset (3 * rs.length) (3 * rs.length + j)) = 2 * period (3 * rs.length)

private theorem stride {α β : Type} (xs : List α) (f : α → List β) (k : ℕ)
    (hk : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = k * xs.length ∧
      ∀ i x, xs[i]? = some x → ∀ j < k, (xs.flatMap f)[k * i + j]? = (f x)[j]? := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hk _ (List.mem_cons_self ..)
    obtain ⟨hl, hg⟩ := ih fun y hy => hk _ (List.mem_cons_of_mem _ hy)
    rw [List.flatMap_cons]
    refine ⟨by rw [List.length_append, hx, hl, List.length_cons, Nat.mul_succ, Nat.add_comm], ?_⟩
    rintro (_ | i) y hy j hj
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
      subst y
      rw [Nat.mul_zero, zero_add, List.getElem?_append_left (by omega)]
    · rw [List.getElem?_cons_succ] at hy
      rw [Nat.mul_succ, List.getElem?_append_right (by omega), hx,
        show k * i + k + j - k = k * i + j by omega]
      exact hg _ _ hy _ hj

private def triple (rs : Rows) := rs.zipIdx ++ rs.zipIdx ++ rs.zipIdx

private theorem triple_entry {rs : Rows} {i : ℕ} (hi : i < 3 * rs.length) :
    ∃ r, (triple rs)[i]? = some (r, i % rs.length) := by
  have get (k : ℕ) (hk : k < rs.length) : rs.zipIdx[k]? = some (rs[k], k) := by
    simp [List.getElem?_zipIdx, List.getElem?_eq_getElem hk]
  unfold triple
  by_cases h : i < rs.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simpa),
      get i h, Nat.mod_eq_of_lt h]
    exact ⟨_, rfl⟩
  by_cases h' : i < rs.length + rs.length
  · rw [List.getElem?_append_left (by simpa), List.getElem?_append_right (by simp; omega),
      List.length_zipIdx, get _ (by omega)]
    have e : i % rs.length = i - rs.length := by
      conv_lhs => rw [show i = rs.length + (i - rs.length) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [e]; exact ⟨_, rfl⟩
  · rw [List.getElem?_append_right (by simp; omega), List.length_append, List.length_zipIdx,
      get _ (by omega)]
    have e : i % rs.length = i - (rs.length + rs.length) := by
      conv_lhs => rw [show i = rs.length + (rs.length + (i - (rs.length + rs.length))) by omega,
        Nat.add_mod_left, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [e]; exact ⟨_, rfl⟩

private theorem layout {rs : Rows} (h : Regular rs) : Layout rs (pieces rs) := by
  let m := 3 * rs.length
  let M := modulus rs
  let hand : List Tag × ℕ → Jobs := fun a =>
    [((4, 0), (a.2 + 2) * M + 1), ((4, 0), M - 1)]
  let ticks := (triple rs).flatMap hand
  let emit := fun a : List Tag × ℕ => a.1.map fun t => (t, (a.2 + 3) * M)
  let items := rs.zipIdx.flatMap emit
  let pads : Jobs := (List.range m).map fun i => ((5, i), 2 * M)
  have hm : 0 < M := Nat.succ_pos _
  have hp : period m = 2 * M := by unfold m M period modulus; omega
  have he : pieces rs = (ticks ++ [((4, 0), 6 * rs.length)]) ++ items ++ pads := by
    simp only [pieces, clock, ticks, triple, List.flatMap_append, hand, items, pads, emit, M, m]
  obtain ⟨ht, ht'⟩ := stride (triple rs) hand 2 (fun _ _ => rfl)
  have htlen : ticks.length = 2 * m := by
    change ticks.length = 2 * (triple rs).length at ht
    rw [ht]
    simp only [triple, List.length_append, List.length_zipIdx, m]; omega
  obtain ⟨hd, hd'⟩ := stride rs.zipIdx emit 3 (by
    intro a ha
    have hr : a.1 ∈ rs := by simpa using List.mem_map_of_mem (f := Prod.fst) ha
    simpa [emit] using (h.2 a.1 hr).1)
  have hdlen : items.length = m := by simpa [items, m] using hd
  have hplen : pads.length = m := by simp [pads]
  have before (i : ℕ) (hi : i < 2 * m) : (pieces rs)[i]? = ticks[i]? := by
    rw [he, List.getElem?_append_left, List.getElem?_append_left,
      List.getElem?_append_left (by omega)]
    all_goals simp only [List.length_append, List.length_singleton, htlen]; omega
  have co (i : ℕ) (hi : i < m) :
      (pieces rs)[2 * i]? = some ((4, 0), (i % rs.length + 2) * M + 1) ∧
      (pieces rs)[2 * i + 1]? = some ((4, 0), M - 1) := by
    obtain ⟨r, hr⟩ := triple_entry (rs := rs) hi
    rw [before _ (by omega), before _ (by omega)]
    exact ⟨ht' i _ hr 0 (by decide), ht' i _ hr 1 (by decide)⟩
  have last : (pieces rs)[2 * m]? = some ((4, 0), 6 * rs.length) := by
    rw [he, List.getElem?_append_left, List.getElem?_append_left, List.getElem?_append_right,
      htlen, Nat.sub_self]
    all_goals first | rfl | (simp only [List.length_append, List.length_singleton, htlen]; omega)
  refine ⟨?_, ⟨fun i _ => Nat.le_add_left _ _, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [he]; simp only [List.length_append, List.length_singleton, htlen, hdlen, hplen]
    unfold m; omega
  · intro i hi
    change dur _ (2 * i) = long m _ _
    rw [dur, (co i hi).1, long, width, hp]
    rw [show i % rs.length + 3 - 1 = i % rs.length + 2 by omega]
    simp only [Option.getD_some]; ring
  · intro i hi
    change dur _ (2 * i + 1) = period m - 2
    rw [dur, (co i hi).2, hp]; simp only [Option.getD_some]; omega
  · change dur _ (2 * m) = period m - 2
    rw [dur, last]; simp only [Option.getD_some, period, m]; omega
  · intro i hi
    change i ≤ 2 * m at hi
    rcases hi.eq_or_lt with rfl | hi
    · rw [name, last]; rfl
    obtain ⟨j, hj, rfl | rfl⟩ : ∃ j < m, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega, by omega⟩
    · rw [name, (co _ hj).1]; rfl
    · rw [name, (co _ hj).2]; rfl
  · intro j hj
    obtain ⟨r, hr, hr', _⟩ := row_get h hj
    have hz : rs.zipIdx[j / 3]? = some (r, j / 3) := by
      simp [List.getElem?_zipIdx, List.mem_zipIdx_iff_getElem?.mp hr]
    have hv : (pieces rs)[offset m j]? = some (symbol rs j, (j / 3 + 3) * M) := by
      change j < m at hj
      rw [he, List.getElem?_append_left, List.getElem?_append_right, List.length_append,
        htlen, List.length_singleton, offset, Nat.add_sub_cancel_left]
      · have e := hd' _ _ hz (j % 3) (by omega)
        rw [show 3 * (j / 3) + j % 3 = j by omega] at e
        simp only [emit, List.getElem?_map, hr'] at e
        exact e
      all_goals simp only [List.length_append, htlen, hdlen, List.length_singleton, offset]; omega
    change name _ (offset m j) = _ ∧ dur _ (offset m j) = _ * period m
    rw [name, dur, hv, hp]; exact ⟨rfl, by dsimp; ring⟩
  · intro j hj
    change j < m at hj
    have hv : (pieces rs)[offset m (m + j)]? = some ((5, j), 2 * M) := by
      rw [he, List.getElem?_append_right, List.length_append, List.length_append,
        htlen, List.length_singleton, hdlen, show offset m (m + j) - (2 * m + 1 + m) = j by
          unfold offset; omega]
      · simp only [pads, List.getElem?_map, List.getElem?_range hj, Option.map_some]
      · simp only [List.length_append, htlen, hdlen, List.length_singleton, offset]; omega
    change name _ (offset m (m + j)) = _ ∧ dur _ (offset m (m + j)) = 2 * period m
    rw [name, dur, hv, hp]; exact ⟨rfl, rfl⟩

private theorem sum_swap {m : ℕ} (f : ℕ → ℕ) (hp : ∀ i < m, f i < m)
    (hi : ∀ i < m, ∀ j < m, f i = f j → i = j) (g : ℕ → ℕ) :
    (∑ i ∈ Finset.range m, g (f i)) = ∑ i ∈ Finset.range m, g i := by
  let e : Fin m → Fin m := fun i => ⟨f i, hp _ i.isLt⟩
  have he : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).mpr
    ⟨fun i j h => Fin.ext (hi _ i.isLt _ j.isLt (congrArg Fin.val h)), rfl⟩
  rw [Finset.sum_range, Finset.sum_range]
  exact Equiv.sum_comp (Equiv.ofBijective e he) (fun j => g j.val)

private theorem width_sum (L : ℕ) :
    (∑ i ∈ Finset.range (3 * L), (i / 3 + 3)) =
      ∑ i ∈ Finset.range (3 * L), width L i := by
  let f := fun i => i / 3 + (i % 3) * L
  have eq (i : ℕ) (hi : i < 3 * L) : f i % L = i / 3 := by
    rw [show f i = i / 3 + (i % 3) * L from rfl, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  have hs (i : ℕ) (hi : i < 3 * L) : f i < 3 * L := by
    have hh := Nat.mul_le_mul_right L (show i % 3 ≤ 2 by omega)
    unfold f; omega
  have hin (i : ℕ) (hi : i < 3 * L) (j : ℕ) (hj : j < 3 * L) (he : f i = f j) : i = j := by
    have hh := (eq i hi).symm.trans ((congrArg (· % L) he).trans (eq j hj))
    have hl : 0 < L := by omega
    have h := Nat.mul_right_cancel hl (show i % 3 * L = j % 3 * L by unfold f at he; omega)
    omega
  rw [← sum_swap f hs hin (width L)]
  exact Finset.sum_congr rfl fun i hi => by rw [width, eq i (Finset.mem_range.mp hi)]

private theorem sum_dur (js : Jobs) :
    (∑ i ∈ Finset.range js.length, dur js i) = 2 * (js.map Prod.snd).sum := by
  have h : (js.map Prod.snd).sum = ∑ i : Fin js.length, (js.get i).2 := by
    change _ = ∑ i : Fin js.length, (Prod.snd ∘ js.get) i
    rw [← List.sum_ofFn, ← List.map_ofFn, List.ofFn_get]
  rw [h, Finset.mul_sum, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp [dur]

private theorem Hands.weight {m : ℕ} {w p : ℕ → ℕ} (a : Hands m w p) :
    (∑ i ∈ Finset.range (2 * m + 1), p i) =
      (∑ i ∈ Finset.range m, w i) * period m + (period m - 2) := by
  have h (n : ℕ) (hn : n ≤ m) : (∑ i ∈ Finset.range (2 * n), p i) =
      (∑ i ∈ Finset.range n, w i) * period m := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hw := a.width n hn
      have he : w n * period m = (w n - 1) * period m + period m := by
        rw [← Nat.succ_mul, show (w n - 1).succ = w n by omega]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, a.pos n hn, a.neg n hn,
        ih (by omega), long, Nat.add_mul, he]
      unfold period; omega
  rw [Finset.sum_range_succ, a.last, h m le_rfl]

private theorem Layout.total {rs : Rows} {js : Jobs} (l : Layout rs js) :
    (js.map Prod.snd).sum = hi (3 * rs.length) (width rs.length) (3 * rs.length) := by
  let m := 3 * rs.length
  have ht := sum_dur js
  rw [l.len, show 4 * (3 * rs.length) + 1 = 2 * m + 1 + (m + m) by unfold m; omega,
    Finset.sum_range_add, Finset.sum_range_add (fun i => dur js (2 * m + 1 + i)) m m,
    l.hands.weight] at ht
  have h1 : (∑ i ∈ Finset.range m, dur js (2 * m + 1 + i)) =
      (∑ i ∈ Finset.range m, width rs.length i) * period m := by
    rw [← width_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => (l.data _ (Finset.mem_range.mp hi)).2
  have h2 : (∑ i ∈ Finset.range m, dur js (2 * m + 1 + (m + i))) = m * (2 * period m) := by
    calc
      _ = ∑ _i ∈ Finset.range m, 2 * period m :=
        Finset.sum_congr rfl fun i hi => (l.pads _ (Finset.mem_range.mp hi)).2
      _ = _ := by simp
  rw [h1, h2] at ht
  change (js.map Prod.snd).sum = hi m (width rs.length) m
  simp only [hi, base, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    mul_one, Nat.add_mul]
  have hc : period m - 2 = 4 * m := by unfold period; omega
  change (∑ i ∈ Finset.range m, width rs.length i) * period m + (period m - 2) +
    ((∑ i ∈ Finset.range m, width rs.length i) * period m + m * (2 * period m)) = _ at ht
  rw [show m * (2 * period m) = 2 * (m * period m) by ring, hc] at ht
  omega

private theorem pack_nat (js : Jobs) : Packed js ↔
    ∃ s : ℕ → ℕ,
      (∀ i j, i < j → j < js.length → name js i = name js j → s i + dur js i ≤ s j) ∧
      ∀ t, (∑ i ∈ Finset.range js.length, use (s i) (dur js i) t) =
        if t < (js.map Prod.snd).sum then 2 else 0 := by
  constructor
  · rintro ⟨s, ho, ht⟩
    let u := fun i => if h : i < js.length then s ⟨i, h⟩ else 0
    refine ⟨u, fun i j hij hj e => ?_, fun t => ?_⟩
    · have hi := hij.trans hj
      simp only [u, name, dur, hi, hj, ↓reduceDIte, List.getElem?_eq_getElem,
        Option.getD_some] at e ⊢
      exact ho ⟨i, hi⟩ ⟨j, hj⟩ hij e
    · rw [Finset.sum_range]
      simpa [u, use, dur] using ht t
  · rintro ⟨s, ho, ht⟩
    refine ⟨fun i => s i, fun i j hij e => ?_, fun t => ?_⟩
    · have he : name js i = name js j := by simpa [name] using e
      simpa [dur] using ho _ _ hij j.isLt he
    · simpa [Finset.sum_range, use, dur] using ht t

private theorem Hands.sign {m : ℕ} {w p : ℕ → ℕ} (a : Hands m w p) (i : ℕ) (hi : i ≤ 2 * m) :
    p i + 2 * (downs m (i + 1) - downs m i) ≡
      2 * (ups m (i + 1) - ups m i) [MOD period m] := by
  have neg : period m - 2 + 2 ≡ 0 [MOD period m] := by
    rw [Nat.sub_add_cancel (by unfold period; omega)]
    exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
  by_cases h : i = 2 * m
  · subst i; rw [a.last]; convert neg using 1 <;> simp only [downs, ups] <;> omega
  obtain ⟨j, hj, rfl | rfl⟩ : ∃ j < m, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega, by omega⟩
  · have he : (w j - 1) * period m ≡ 0 [MOD period m] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
    rw [a.pos j hj, long]; convert he.add_right 2 using 1 <;> simp only [downs, ups] <;> omega
  · rw [a.neg j hj]; convert neg using 1 <;> simp only [downs, ups] <;> omega

private theorem Layout.divisible {rs : Rows} {js : Jobs} (l : Layout rs js)
    (i : ℕ) (hl : 2 * (3 * rs.length) < i) (hh : i ≤ 4 * (3 * rs.length)) :
    dur js i ≡ 0 [MOD period (3 * rs.length)] := by
  let m := 3 * rs.length
  obtain ⟨j, hj, e | e⟩ : ∃ j < m, i = offset m j ∨ i = offset m (m + j) := by
    by_cases hc : i < offset m m
    · exact ⟨i - (2 * m + 1), by unfold offset at *; unfold m at *; omega,
        Or.inl (by unfold offset m; omega)⟩
    · exact ⟨i - offset m m, by unfold offset m at *; omega,
        Or.inr (by unfold offset m at *; omega)⟩
  · subst i; rw [(l.data _ hj).2]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  · subst i; rw [(l.pads _ hj).2]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)

private theorem lo_order {m : ℕ} {w : ℕ → ℕ}
    {i j : ℕ} (h : i < j) : left m w i ≤ lo m w j := by
  induction j, h using Nat.le_induction with
  | base => exact (Nat.le_add_right _ _).trans_eq (step_lo m w i)
  | succ j h ih =>
    exact ih.trans ((Nat.le_add_right _ _).trans
      ((Nat.le_add_right _ _).trans_eq (step_lo m w j)))

private theorem board_passes {rs : Rows} {js : Jobs} (l : Layout rs js)
    (h : Packed js) (hp : ∀ b ∈ js, 0 < b.2) : Passes rs := by
  let m := 3 * rs.length
  let w := width rs.length
  obtain ⟨s, ho, ht⟩ := (pack_nat js).mp h
  have b : Board m (hi m w m) s (dur js) := by
    refine ⟨?_, mod_hi m w m, l.hands.sign, l.divisible, ?_, ?_⟩
    · intro i hi
      have hlt : i < js.length := by rw [l.len]; unfold m at hi; omega
      have h0 := hp _ (List.getElem_mem hlt)
      rw [dur, List.getElem?_eq_getElem hlt]; simp only [Option.getD_some]; omega
    · intro i j hij hj
      exact ho i j hij (by rw [l.len]; unfold m at hj; omega)
        ((l.tags _ (hij.le.trans hj)).trans (l.tags _ hj).symm)
    · intro t
      specialize ht t
      rw [l.len, l.total] at ht
      exact ht
  have hf (j : ℕ) (hj : j < 2 * m) : 0 < gapLen m w j ∧ gapLen m w j ≡ 0 [MOD period m] := by
    have hD : 0 < period m := by unfold period; omega
    unfold gapLen; split
    · exact ⟨Nat.mul_pos (by unfold w width; omega) hD,
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)⟩
    · exact ⟨by omega, Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)⟩
  have hm := match_gaps (gapStart m w) (gapLen m w) (fun j => s (offset m j))
    (fun j => dur js (offset m j)) hf (fun j hj => b.filler _ (by unfold offset; omega)
      (by unfold offset; omega)) (gap_distinct w) (by
        intro t
        have hd := b.dense t
        change (∑ i ∈ Finset.range (4 * m + 1), use (s i) (dur js i) t) = _ at hd
        rw [show 4 * m + 1 = 2 * m + 1 + 2 * m by omega, Finset.sum_range_add] at hd
        have he := l.hands.cover t
        have hs : (∑ i ∈ Finset.range (2 * m + 1), use (s i) (dur js i) t) =
            ∑ i ∈ Finset.range (2 * m + 1), use (dial m w i) (dur js i) t := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [b.rigid l.hands i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
        rw [hs] at hd
        exact Nat.add_left_cancel (he.trans hd.symm))
  have hh (j : ℕ) (hj : j < m) : ∃ i, i < m ∧ i % rs.length = j / 3 ∧
      lo m w i = s (offset m j) := by
    obtain ⟨i, hi, e, eq⟩ := hm.1 j (by omega)
    rw [(l.data j hj).2] at eq
    have hD : 0 < period m := by unfold period; omega
    unfold gapLen at eq
    split at eq
    · rename_i h'
      have hw := Nat.mul_right_cancel hD eq
      unfold w width at hw
      exact ⟨i, h', by omega, by simpa [gapStart, h'] using e⟩
    · have := Nat.mul_right_cancel hD eq; omega
  choose! f hf' using hh
  refine ⟨f, fun j hj => ⟨(hf' _ hj).1, (hf' _ hj).2.1⟩, ?_, ?_⟩
  · intro i hi j hj he
    exact hm.2 _ (by omega : i < 2 * m) _ (by omega : j < 2 * m) (by
      rw [← (hf' _ hi).2.2, ← (hf' _ hj).2.2, he])
  · intro i j hij hj e
    have hi := hij.trans hj
    have hlt := ho (offset m i) (offset m j) (by unfold offset; omega)
      (by rw [l.len]; unfold offset m; omega) (by rw [(l.data _ hi).1, (l.data _ hj).1, e])
    have hpi := b.pos (offset m i) (by unfold offset m; omega)
    rw [← (hf' _ hi).2.2, ← (hf' _ hj).2.2] at hlt
    by_contra! hle
    rcases hle.eq_or_lt with h | h
    · rw [h] at hlt; omega
    · have hl : lo m w (f j) ≤ lo m w (f i) :=
        (Nat.le_add_right _ _).trans (lo_order (m := m) (w := w) h)
      exact (Nat.not_le_of_gt (Nat.lt_add_of_pos_right hpi)) (hlt.trans hl)

private theorem Hands.order {m : ℕ} {w p : ℕ → ℕ} (a : Hands m w p)
    (i j : ℕ) (h : i < j) (hj : j ≤ 2 * m) : dial m w i + p i ≤ dial m w j := by
  induction j, h using Nat.le_induction with
  | base => exact (a.gap hj).1
  | succ j h ih => exact (ih (by omega)).trans ((Nat.le_add_right _ _).trans (a.gap hj).1)

private theorem symbol_lt {rs : Rows} (h : Regular rs) (i : ℕ) (hi : i < 3 * rs.length) :
    (symbol rs i).1 < 4 := by
  obtain ⟨r, hr, _, hm⟩ := row_get h hi
  have hr' : r ∈ rs := by simpa using List.mem_map_of_mem (f := Prod.fst) hr
  exact (h.2 _ hr').2.2 _ hm

private theorem layout_order {rs : Rows} {js : Jobs} (l : Layout rs js) (h : Regular rs)
    (s : ℕ → ℕ) (hc : ∀ i ≤ 2 * (3 * rs.length), s i = dial (3 * rs.length) (width rs.length) i)
    (hd : ∀ i j, i < j → j < 3 * rs.length → symbol rs i = symbol rs j →
      s (offset (3 * rs.length) i) + dur js (offset (3 * rs.length) i) ≤
        s (offset (3 * rs.length) j)) :
    ∀ i j, i < j → j < js.length → name js i = name js j → s i + dur js i ≤ s j := by
  let m := 3 * rs.length
  have splitAt (i : ℕ) (hi : 2 * m < i) (hi' : i < js.length) :
      ∃ j < m, i = offset m j ∨ i = offset m (m + j) := by
    rw [l.len] at hi'
    by_cases h' : i < offset m m
    · unfold offset at *
      exact ⟨i - (2 * m + 1), by omega, Or.inl (by omega)⟩
    · unfold offset m at *
      exact ⟨i - (2 * (3 * rs.length) + 1 + 3 * rs.length), by omega, Or.inr (by omega)⟩
  intro i j hij hj e
  by_cases hj' : j ≤ 2 * m
  · rw [hc i (hij.le.trans hj'), hc j hj']; exact l.hands.order _ _ hij hj'
  obtain ⟨b, hb, rfl | rfl⟩ := splitAt j (by omega) hj
  · rw [(l.data b hb).1] at e
    have hbl := symbol_lt h b hb
    by_cases hi : i ≤ 2 * m
    · rw [l.tags i hi] at e
      have := congrArg Prod.fst e; dsimp only at this; omega
    obtain ⟨a, ha, rfl | rfl⟩ := splitAt i (by omega) (hij.trans hj)
    · rw [(l.data a ha).1] at e
      exact hd a b (by unfold offset at hij; omega) hb e
    · unfold offset at hij; omega
  · rw [(l.pads b hb).1] at e
    by_cases hi : i ≤ 2 * m
    · rw [l.tags i hi] at e; simp at e
    obtain ⟨a, ha, rfl | rfl⟩ := splitAt i (by omega) (hij.trans hj)
    · rw [(l.data a ha).1] at e
      have h' := symbol_lt h a ha; rw [e] at h'; contradiction
    · rw [(l.pads a ha).1] at e
      obtain rfl : a = b := congrArg Prod.snd e
      omega

private theorem passes_board {rs : Rows} {js : Jobs} (l : Layout rs js) (h : Regular rs)
    (hp : Passes rs) : Packed js := by
  let m := 3 * rs.length
  let w := width rs.length
  obtain ⟨f, hf, hin, ho⟩ := hp
  let u := fun i => if i < m then f i else i
  let s := fun i => if i ≤ 2 * m then dial m w i else gapStart m w (u (i - (2 * m + 1)))
  have hc (i : ℕ) (hi : i ≤ 2 * m) : s i = dial m w i := by simp only [s, hi, ↓reduceIte]
  have hstart (i : ℕ) : s (offset m i) = gapStart m w (u i) := by
    simp [s, offset, show ¬2 * m + 1 + i ≤ 2 * m by omega]
  have hlen (i : ℕ) (hi : i < m) : dur js (offset m i) = w (f i) * period m := by
    rw [(l.data i hi).2]; unfold w width; rw [(hf _ hi).2]
  have hdata (i : ℕ) (hi : i < m) : s (offset m i) = lo m w (f i) := by
    rw [hstart]; simp only [gapStart, u, hi, show f i < m from (hf i hi).1, ↓reduceIte]
  have hg (i : ℕ) (hi : i < 2 * m) : dur js (offset m i) = gapLen m w (u i) := by
    by_cases h' : i < m
    · rw [hlen i h']; simp only [gapLen, u, h', show f i < m from (hf i h').1, ↓reduceIte]
    · obtain ⟨j, hj, rfl⟩ : ∃ j < m, i = m + j := ⟨i - m, by omega, by omega⟩
      rw [(l.pads _ hj).2]; simp only [gapLen, u, h', ↓reduceIte]; rfl
  have hlt (i : ℕ) (hi : i < 2 * m) : u i < 2 * m := by
    unfold u; split
    · rename_i hfit; have h0 : f i < m := (hf i hfit).1; omega
    · exact hi
  have hinj (i : ℕ) (_hi : i < 2 * m) (j : ℕ) (_hj : j < 2 * m) (e : u i = u j) : i = j := by
    unfold u at e; split_ifs at e with a b b
    · exact hin _ a _ b e
    · have h0 : f i < m := (hf _ a).1; omega
    · have h0 : f j < m := (hf _ b).1; omega
    · exact e
  refine (pack_nat js).mpr ⟨s, layout_order l h s hc ?_, fun t => ?_⟩
  · intro i j hij hj e
    have hi := hij.trans hj
    rw [hdata i hi, hdata j hj, hlen i hi]
    exact lo_order (m := m) (w := w) (ho i j hij hj e)
  · rw [l.len, l.total, show 4 * (3 * rs.length) + 1 = 2 * m + 1 + 2 * m by unfold m; omega,
      Finset.sum_range_add, ← l.hands.cover t]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [hc i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    · rw [← sum_swap u hlt hinj (fun i => use (gapStart m w i) (gapLen m w i) t)]
      refine Finset.sum_congr rfl fun i hi => ?_
      change use (s (offset m i)) (dur js (offset m i)) _ = _
      rw [hstart i, hg i (Finset.mem_range.mp hi)]

private theorem clock_iff {rs : Rows} (h : Regular rs) : Packed (pieces rs) ↔ Paintable rs :=
  ⟨fun hp => paint_of_passes h (board_passes (layout h) hp (pieces_pos h)),
   fun hc => passes_board (layout h) h (passes_of_paint h hc)⟩

private theorem change_ready {u : Tag} {r : Ready} {s s' : ℕ} (h : s ≤ s') :
    ∀ v, Function.update r u s v ≤ Function.update r u s' v := by
  intro v
  by_cases hv : v = u
  · simpa [hv] using h
  · simp [Function.update_of_ne hv]

private theorem units_lower (u : Tag) (r : Ready) (k s : ℕ) {js f c a}
    (h : Run 1 (List.replicate k (u, 1) ++ js) (Function.update r u s) f c a) :
    ∃ g d b, Run 1 js (Function.update r u (s + k)) g d b ∧
      a + 4 * d + k * (2 * s + k + 2) ≤ 4 * c + b ∧
      (a + 4 * d + k * (2 * s + k + 2) = 4 * c + b →
        f = fun t => use s k t + g t) := by
  induction k generalizing s f c a with
  | zero =>
    refine ⟨f, c, a, by simpa using h, by simp [add_comm], fun _ => ?_⟩
    funext t; simp [use]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append] at h
    cases h with
    | @cons _ _ f c a _ _ z hz rest =>
      rw [Function.update_self] at hz
      simp only [one_mul, Function.update_idem] at rest
      obtain ⟨g, d, b, hr, hl, he⟩ := ih (z + 1) rest
      have ex : (k + 1) * (2 * s + (k + 1) + 2) =
          k * (2 * (s + 1) + k + 2) + 2 * s + 3 := by ring
      have hle := Nat.mul_le_mul_left k (show 2 * (s + 1) + k + 2 ≤ 2 * (z + 1) + k + 2 by omega)
      refine ⟨g, d, b, hr.weaken (change_ready (by omega)), ?_, ?_⟩
      · simp only [moment, mul_one]; omega
      · intro h
        simp only [moment, mul_one] at h
        obtain rfl : s = z := by omega
        rw [he (by omega)]
        funext t
        simp only [one_mul, ← add_assoc, use_join, add_comm 1 k]

private theorem units_upper (u : Tag) (r : Ready) (k s : ℕ) {js g d b}
    (h : Run 1 js (Function.update r u (s + k)) g d b) :
    ∃ c a, Run 1 (List.replicate k (u, 1) ++ js) (Function.update r u s)
      (fun t => use s k t + g t) c a ∧ a + 4 * d + k * (2 * s + k + 2) = 4 * c + b := by
  induction k generalizing s with
  | zero =>
    refine ⟨d, b, ?_, by simp [add_comm]⟩
    have he : (fun t => use s 0 t + g t) = g := by funext t; simp [use]
    rw [he]; simpa using h
  | succ k ih =>
    rw [show s + k.succ = s + 1 + k by omega] at h
    obtain ⟨c, a, hr, he⟩ := ih (s + 1) h
    have hh := Run.cons (q := 1) (r := Function.update r u s) u 1 s
      (by simp) (by simpa only [one_mul, Function.update_idem] using hr :
        Run 1 (List.replicate k (u, 1) ++ js)
          (Function.update (Function.update r u s) u (s + 1 * 1))
          (fun t => use (s + 1) k t + g t) c a)
    simp only [one_mul, ← add_assoc, use_join, add_comm 1 k] at hh
    rw [List.replicate_succ, List.cons_append]
    refine ⟨_, _, hh, ?_⟩
    unfold moment
    nlinarith

private def bias (bs : Jobs) := (bs.map fun b => b.2 * (b.2 + 1)).sum

-- For each block, four times its completion cost exceeds the odd-slot moment
-- by at least twice p(p+1). Equality lets us contract it to a single interval.
-- The readiness map keeps the required starts of the remaining chains.
private theorem block_lower {bs : Jobs} (hp : ∀ b ∈ bs, 0 < b.2) {r f c a}
    (h : Run 1 (bs.flatMap expand) r f c a) :
    a + 2 * bias bs ≤ 4 * c ∧ (a + 2 * bias bs = 4 * c → ∃ d b, Run 2 bs r f d b) := by
  induction bs generalizing r f c a with
  | nil => cases h; exact ⟨by simp [bias], fun _ => ⟨_, _, .nil _⟩⟩
  | cons j bs ih =>
    obtain ⟨u, _ | k⟩ := j
    · exact (Nat.lt_irrefl 0 (hp _ (List.mem_cons_self ..))).elim
    simp only [List.flatMap_cons, expand, Nat.add_sub_cancel, List.cons_append] at h
    cases h with
    | @cons _ _ f c a _ _ s hs rest =>
      simp only [one_mul] at rest ⊢
      obtain ⟨g, d, b, hr, hl, he⟩ := units_lower u r k (s + (k + 1 + 1)) rest
      have hr' : Run 1 (bs.flatMap expand) (Function.update r u (s + 2 * (k + 1))) g d b := by
        rwa [show s + 2 * (k + 1) = s + (k + 1 + 1) + k by omega]
      obtain ⟨hl', he'⟩ := ih (fun j h => hp j (List.mem_cons_of_mem _ h)) hr'
      have id : moment s (k + 1 + 1) + 2 * ((k + 1) * (k + 1 + 1)) =
          4 * (s + (k + 1 + 1)) + k * (2 * (s + (k + 1 + 1)) + k + 2) := by
        unfold moment; ring
      rw [show bias ((u, k + 1) :: bs) = (k + 1) * (k + 1 + 1) + bias bs by rfl]
      refine ⟨by omega, fun hh => ?_⟩
      obtain ⟨d', b', h'⟩ := he' (by omega)
      rw [he (by omega)]
      simp only [← add_assoc (use _ _ _) (use _ _ _) _, use_join,
        show k + 1 + 1 + k = 2 * (k + 1) by omega]
      exact ⟨_, _, .cons u _ s hs h'⟩

private theorem block_upper {bs : Jobs} (hp : ∀ b ∈ bs, 0 < b.2) {r f d b}
    (h : Run 2 bs r f d b) :
    ∃ c a, Run 1 (bs.flatMap expand) r f c a ∧ a + 2 * bias bs = 4 * c := by
  induction h with
  | nil => exact ⟨_, _, .nil _, by simp [bias]⟩
  | @cons js r f d b u p s hs rest ih =>
    obtain _ | k := p
    · exact (Nat.lt_irrefl 0 (hp _ (List.mem_cons_self ..))).elim
    obtain ⟨c, a, hr, he⟩ := ih (fun j h => hp j (List.mem_cons_of_mem _ h))
    rw [show s + 2 * (k + 1) = s + (k + 1 + 1) + k by omega] at hr
    obtain ⟨c', a', hu, he'⟩ := units_upper u r k (s + (k + 1 + 1)) hr
    have hf := Run.cons u (k + 1 + 1) s hs (q := 1) (r := r) (js :=
        List.replicate k (u, 1) ++ js.flatMap expand) (f := fun t =>
          use (s + (k + 1 + 1)) k t + f t) (c := c') (a := a') (by simpa using hu)
    simp only [one_mul, ← add_assoc (use _ _ _) (use _ _ _) _, use_join,
      show k + 1 + 1 + k = 2 * (k + 1) by omega] at hf
    simp only [List.flatMap_cons, expand, Nat.add_sub_cancel, List.cons_append]
    refine ⟨_, _, hf, ?_⟩
    rw [show bias ((u, k + 1) :: js) = (k + 1) * (k + 1 + 1) + bias js by rfl]
    unfold moment
    nlinarith

private theorem moment_use (s p n : ℕ) (hn : s + p ≤ n) :
    (∑ t ∈ Finset.range n, use s p t) = p ∧
    (∑ t ∈ Finset.range n, (2 * t + 1) * use s p t) = moment s p := by
  induction p with
  | zero =>
    have h (t : ℕ) : use s 0 t = 0 := by simp [use]
    simp [h, moment]
  | succ p ih =>
    have h (t : ℕ) : use s (p + 1) t = use s p t + if s + p = t then 1 else 0 := by
      unfold use; split_ifs <;> omega
    obtain ⟨hw, hm⟩ := ih (by omega)
    have ht : s + p ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    simp only [h, Nat.mul_add, Finset.sum_add_distrib, hw, hm, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, ht, ↓reduceIte, true_and]
    unfold moment; ring

private theorem Run.stats {q js r f c a} (h : Run q js r f c a) {n : ℕ} (hn : c ≤ n) :
    (∑ t ∈ Finset.range n, f t) = q * (js.map Prod.snd).sum ∧
    (∑ t ∈ Finset.range n, (2 * t + 1) * f t) = a := by
  induction h with
  | nil => simp
  | cons u p s hs rest ih =>
    obtain ⟨hw, hm⟩ := moment_use s (q * p) n (by omega)
    obtain ⟨hw', hm'⟩ := ih (by omega)
    simp only [Nat.mul_add, Finset.sum_add_distrib, hw, hm, hw', hm', List.map_cons, List.sum_cons,
      and_self]

private theorem expand_len {bs : Jobs} (hp : ∀ b ∈ bs, 0 < b.2) :
    ((bs.flatMap expand).map Prod.snd).sum = 2 * (bs.map Prod.snd).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := hp b (List.mem_cons_self ..)
    simp only [List.flatMap_cons, List.map_append, List.sum_append,
      ih (fun j h => hp j (List.mem_cons_of_mem _ h)), expand, List.map_cons, List.sum_cons,
      List.map_replicate, List.sum_replicate, smul_eq_mul, mul_one]
    omega

private def full (T t : ℕ) : ℕ := if t < T then 2 else 0

private theorem full_stats {T n : ℕ} (hn : T ≤ n) :
    (∑ t ∈ Finset.range n, full T t) = 2 * T ∧
    (∑ t ∈ Finset.range n, (2 * t + 1) * full T t) = 2 * (T * T) := by
  obtain ⟨hw, hm⟩ := moment_use 0 T n (by omega)
  have h : full T = fun t => use 0 T t + use 0 T t := by
    funext t; simp [use, full]; split <;> rfl
  simp only [h, Nat.mul_add, Finset.sum_add_distrib, hw, hm, moment]
  constructor <;> ring

-- Compare each slot with full occupancy up to T, pricing each unit of work at
-- 2T. An unused slot before T or any work at or after T gives a strict inequality.
private theorem moment_tight {f : ℕ → ℕ} {T n : ℕ} (hn : T ≤ n)
    (hw : (∑ t ∈ Finset.range n, f t) = 2 * T) (hf : ∀ t, f t ≤ 2)
    (ha : (∑ t ∈ Finset.range n, (2 * t + 1) * f t) ≤ 2 * (T * T)) :
    ∀ t < n, f t = full T t := by
  obtain ⟨hw', ha'⟩ := full_stats hn
  have line (t : ℕ) : (2 * t + 1) * full T t + 2 * T * f t ≤
      (2 * t + 1) * f t + 2 * T * full T t := by
    specialize hf t
    unfold full
    split
    · nlinarith
    · simp; nlinarith
  have he := (Finset.sum_eq_sum_iff_of_le (s := Finset.range n) (fun t _ => line t)).mp
    (le_antisymm (Finset.sum_le_sum fun t _ => line t) (by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hw, hw', ha']; omega))
  intro t ht
  specialize he t (Finset.mem_range.mpr ht)
  specialize hf t
  unfold full at he ⊢
  split at he <;> simp_all only [↓reduceIte] <;> nlinarith

private theorem expansion_iff {bs : Jobs} (hp : ∀ b ∈ bs, 0 < b.2) :
    TwoProcessorTreePrecedenceCompletionTimeFeasible (instanceOf bs) ↔ Packed bs := by
  let T := (bs.map Prod.snd).sum
  rw [instanceOf, raw_iff, packed_iff bs (full T) (fun _ => rfl)]
  constructor
  · rintro ⟨f, c, a, h, hf, hc⟩
    change c ≤ (T * T + bias bs) / 2 at hc
    obtain ⟨hl, eq⟩ := block_lower hp h
    have hh : f = full T := by
      funext t
      let n := T + c + t + 1
      obtain ⟨hw, ha⟩ := h.stats (n := n) (by unfold n; omega)
      rw [one_mul, expand_len hp] at hw
      exact moment_tight (T := T) (by unfold n; omega) hw hf (by rw [ha]; omega) t
        (by unfold n; omega)
    subst f
    have ha := (h.stats (n := T + c) (by omega)).2
    rw [(full_stats (show T ≤ T + c by omega)).2] at ha
    exact eq (by omega)
  · rintro ⟨d, b, h⟩
    obtain ⟨c, a, hc, he⟩ := block_upper hp h
    have ha := (hc.stats (n := T + c) (by omega)).2
    rw [(full_stats (show T ≤ T + c by omega)).2] at ha
    refine ⟨_, _, _, hc, fun t => by unfold full; split <;> omega, ?_⟩
    change c ≤ (T * T + bias bs) / 2
    omega

/-! ### The bit-string map -/

private def schedule (es : Edges) : Inst := instanceOf (pieces (rows es))

section Machines

open BinaryNatArith

variable {α : Type} [BitstringEncoding α] {f g : α → ℕ}

private theorem padd (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => f x + g x) :=
  (hf.pair hg).comp (g := fun p : ℕ × ℕ => p.1 + p.2) natAdd_raw

private theorem psub (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => f x - g x) :=
  (hf.pair hg).comp (g := fun p : ℕ × ℕ => p.1 - p.2) natSub_raw

private theorem pmul (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw (fun x => f x * g x) :=
  (hf.pair hg).comp (g := fun p : ℕ × ℕ => p.1 * p.2) natMul_raw

private theorem poly_sum : PolyRaw (fun l : List ℕ => l.sum) := by
  have hadd : PolyRaw (fun p : ℕ × ℕ => p.1 + p.2) := natAdd_raw
  have h := PolyRaw.foldl hadd Polynomial.X (by
    intro c l
    rw [Polynomial.eval_X]
    suffices h : (bitEncode (l.foldl (fun x y => x + y) c)).length ≤
        c.size + (bitEncode l).length by
      apply h.trans
      simp only [PolyRaw.encode_pair, length_delimit, List.length_append, PolyRaw.encode_nat,
        BinaryNatEncoding.length_encodeNat]
      omega
    induction l generalizing c with
    | nil => simp
    | cons a l ih =>
      have hs : (c + a).size ≤ c.size + a.size + 1 := by
        have h1 := Nat.size_le.mp (show c.size ≤ c.size + a.size by omega)
        have h2 := Nat.size_le.mp (show a.size ≤ c.size + a.size by omega)
        apply Nat.size_le.mpr
        rw [pow_succ]; omega
      rw [List.foldl_cons]
      apply (ih (c + a)).trans
      simp only [PolyRaw.encode_cons, List.length_append,
        length_delimit, PolyRaw.encode_nat, BinaryNatEncoding.length_encodeNat]
      omega)
  exact ((PolyRaw.const 0).pair PolyRaw.id |>.comp h).congr fun _ => List.sum_eq_foldl.symm

private theorem poly_rows : PolyRaw rows := by
  have guard : PolyRaw guardRow := PolyRaw.cons ((PolyRaw.const 0).pair PolyRaw.id)
    (PolyRaw.cons ((PolyRaw.const 1).pair PolyRaw.id)
      (PolyRaw.singleton ((PolyRaw.const 2).pair PolyRaw.id)))
  have h : PolyRaw guards := by
    have h1 : PolyRaw (fun p : Edges × (ℕ × ℕ) => guardRow p.2.1) :=
      (PolyRaw.snd.comp PolyRaw.fst).comp guard
    have h2 : PolyRaw (fun p : Edges × (ℕ × ℕ) => guardRow p.2.2) :=
      (PolyRaw.snd.comp PolyRaw.snd).comp guard
    exact PolyRaw.cons (PolyRaw.const (guardRow 0)) (PolyRaw.listFlatMap
      (f := fun _ (e : ℕ × ℕ) => [guardRow e.1, guardRow e.2]) PolyRaw.id
      (PolyRaw.cons h1 (PolyRaw.singleton h2)))
  have e : PolyRaw edgeRow := PolyRaw.cons
    ((PolyRaw.const 0).pair (PolyRaw.fst.comp PolyRaw.fst))
    (PolyRaw.cons ((PolyRaw.const 0).pair (PolyRaw.fst.comp PolyRaw.snd))
      (PolyRaw.singleton ((PolyRaw.const 3).pair PolyRaw.snd)))
  exact (h.append (PolyRaw.listMapIdx (f := fun _ => edgeRow) PolyRaw.id
    (PolyRaw.snd.comp e))).append h

private theorem poly_modulus : PolyRaw modulus :=
  padd (pmul (PolyRaw.const 6) PolyRaw.length) (PolyRaw.const 1)

private theorem poly_pieces : PolyRaw pieces := by
  have hp : PolyRaw (fun rs : Rows => rs.zipIdx.flatMap fun a =>
      [((4, 0), (a.2 + 2) * modulus rs + 1), ((4, 0), modulus rs - 1)] : Rows → Jobs) := by
    refine PolyRaw.listFlatMapIdx (f := fun rs a =>
      [((4, 0), (a.2 + 2) * modulus rs + 1), ((4, 0), modulus rs - 1)]) PolyRaw.id ?_
    have hm : PolyRaw (fun p : Rows × (List Tag × ℕ) => modulus p.1) :=
      PolyRaw.fst.comp poly_modulus
    exact PolyRaw.cons ((PolyRaw.const _).pair (padd (pmul
      (padd (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.const 2)) hm) (PolyRaw.const 1)))
      (PolyRaw.singleton ((PolyRaw.const _).pair (psub hm (PolyRaw.const 1))))
  have hc : PolyRaw clock := ((hp.append hp).append hp).append
    (PolyRaw.singleton ((PolyRaw.const _).pair (pmul (PolyRaw.const 6) PolyRaw.length)))
  have hr : PolyRaw (fun rs : Rows => List.range (3 * rs.length)) :=
    PolyRaw.range (pmul (PolyRaw.const 3) PolyRaw.length) (Polynomial.C 3 * Polynomial.X)
      (fun rs => by simpa using Nat.mul_le_mul_left 3 (PolyRaw.length_le_encode_list rs))
  refine PolyRaw.append (hc.append (PolyRaw.listFlatMapIdx (f := fun rs (a : List Tag × ℕ) =>
    a.1.map fun t => (t, (a.2 + 3) * modulus rs)) PolyRaw.id ?_))
      (PolyRaw.listMap (f := fun rs i => ((5, i), 2 * modulus rs)) hr ?_)
  · exact PolyRaw.listMap (f := fun (p : Rows × (List Tag × ℕ)) t =>
        (t, (p.2.2 + 3) * modulus p.1))
      (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.snd.pair (pmul
        (padd (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.snd)) (PolyRaw.const 3))
        (PolyRaw.fst.comp (PolyRaw.fst.comp poly_modulus))))
  · exact ((PolyRaw.const 5).pair PolyRaw.snd).pair
      (pmul (PolyRaw.const 2) (PolyRaw.fst.comp poly_modulus))

private theorem poly_arcs : PolyRaw arcs := by
  let emit := fun a b : (Tag × ℕ) × ℕ =>
    if a.1.1 == b.1.1 && decide (a.2 < b.2) then [(a.2, b.2)] else []
  have he : PolyRaw (fun p : ((Tag × ℕ) × ℕ) × ((Tag × ℕ) × ℕ) => emit p.1 p.2) := by
    have htag : PolyRaw (fun p : Tag × Tag => p.1 == p.2) := by
      have h1 : PolyRaw (fun p : Tag × Tag => decide (p.1.1 = p.2.1)) :=
        ((PolyRaw.fst.comp PolyRaw.fst).pair (PolyRaw.snd.comp PolyRaw.fst)).comp PolyRaw.natEq
      have h2 : PolyRaw (fun p : Tag × Tag => decide (p.1.2 = p.2.2)) :=
        ((PolyRaw.fst.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.snd)).comp PolyRaw.natEq
      exact (PolyRaw.boolOp Bool.and h1 h2).congr fun p => by
        apply Bool.eq_iff_iff.mpr; simp [Prod.ext_iff]
    have hi : PolyRaw (fun p : ((Tag × ℕ) × ℕ) × ((Tag × ℕ) × ℕ) => (p.1.2, p.2.2)) :=
      (PolyRaw.fst.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.snd)
    have ht : PolyRaw (fun a : (Tag × ℕ) × ℕ => a.1.1) := PolyRaw.fst.comp PolyRaw.fst
    exact PolyRaw.ite (PolyRaw.boolOp Bool.and
      (((PolyRaw.fst.comp ht).pair (PolyRaw.snd.comp ht)).comp htag) (hi.comp PolyRaw.natLt))
      (PolyRaw.singleton hi) PolyRaw.nil
  exact PolyRaw.listFlatMap (f := fun js a => js.zipIdx.flatMap (emit a)) PolyRaw.zipIdx
    (PolyRaw.listFlatMap (f := fun p => emit p.2) (PolyRaw.fst.comp PolyRaw.zipIdx)
      (((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp he))

private theorem poly_bound : PolyRaw bound := by
  have ht : PolyRaw (fun bs : Jobs => (bs.map Prod.snd).sum) :=
    (PolyRaw.listMap (f := fun _ => Prod.snd) PolyRaw.id
      (PolyRaw.snd.comp PolyRaw.snd)).comp poly_sum
  have hb : PolyRaw (fun bs : Jobs => (bs.map fun b => b.2 * (b.2 + 1)).sum) :=
    (PolyRaw.listMap (f := fun _ (b : Tag × ℕ) => b.2 * (b.2 + 1)) PolyRaw.id
      (pmul (PolyRaw.snd.comp PolyRaw.snd) ((PolyRaw.snd.comp PolyRaw.snd).comp
        PolyRaw.succ))).comp poly_sum
  exact ((padd (pmul ht ht) hb).pair (PolyRaw.const 2)).comp
    (g := fun p : ℕ × ℕ => p.1 / p.2) natDiv_raw

private def cap (rs : Rows) := (rs.length + 4) * modulus rs

private theorem piece_bound (rs : Rows) (b : Tag × ℕ) (hb : b ∈ pieces rs) : b.2 ≤ cap rs := by
  let M := modulus rs
  have hm : 0 < M := Nat.succ_pos _
  have h₁ : 2 * M ≤ cap rs := Nat.mul_le_mul_right _ (by omega)
  have h₂ (a : List Tag × ℕ) (ha : a ∈ rs.zipIdx) : (a.2 + 3) * M ≤ cap rs := by
    have hi := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ha)).choose
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ (a : List Tag × ℕ) (ha : a ∈ rs.zipIdx) : (a.2 + 2) * M + 1 ≤ cap rs := by
    have h := h₂ a ha
    rw [Nat.add_mul, Nat.mul_comm 3 M] at h
    rw [Nat.add_mul]
    omega
  have h₄ : 6 * rs.length < M := Nat.lt_succ_self _
  simp only [pieces, clock, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with ((((⟨a, ha, rfl | rfl⟩ | ⟨a, ha, rfl | rfl⟩) | ⟨a, ha, rfl | rfl⟩) | rfl) |
    ⟨a, ha, t, _, rfl⟩) | ⟨i, _, rfl⟩ <;> dsimp only <;>
    first | exact h₃ a ha | exact h₂ a ha | (dsimp [M] at *; omega)

-- On raw arbitrary inputs, clamp the requested number of unit jobs to a
-- quadratic in the row count. The clamp is inactive for every constructed piece.
private theorem poly_expand : PolyRaw (fun rs => (pieces rs).flatMap expand) := by
  let n := fun p : Rows × (Tag × ℕ) => min (p.2.2 - 1) (cap p.1)
  have hcap : PolyRaw cap := pmul (padd PolyRaw.length (PolyRaw.const 4)) poly_modulus
  have hn : PolyRaw n := by
    have hx : PolyRaw (fun p : Rows × (Tag × ℕ) => p.2.2 - 1) :=
      psub (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.const 1)
    have hy : PolyRaw (fun p : Rows × (Tag × ℕ) => cap p.1) := PolyRaw.fst.comp hcap
    exact (PolyRaw.ite ((hx.pair hy).comp PolyRaw.natLt) hx hy).congr fun p => by
      simp only [n, decide_eq_true_eq]; split <;> omega
  have hr := PolyRaw.range hn ((Polynomial.X + Polynomial.C 4) *
      (Polynomial.C 6 * Polynomial.X + 1)) (by
    intro p
    have hl : p.1.length ≤ (bitEncode p).length := by
      have h := PolyRaw.length_le_encode_list p.1
      rw [PolyRaw.encode_prod, List.length_append, length_delimit]; omega
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_one,
      Polynomial.eval_X]
    exact (min_le_right _ _).trans (Nat.mul_le_mul (by omega)
      (by unfold modulus; omega)))
  let emit := fun (rs : Rows) (b : Tag × ℕ) => (b.1, b.2 + 1) ::
    (List.range (n (rs, b))).map (fun _ => (b.1, (1 : ℕ)))
  have he : PolyRaw (fun rs => (pieces rs).flatMap (emit rs)) := by
    refine PolyRaw.listFlatMap (f := emit) poly_pieces (PolyRaw.cons
      ((PolyRaw.snd.comp PolyRaw.fst).pair ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.succ)) ?_)
    exact PolyRaw.listMap (f := fun p _ => (p.2.1, 1)) hr
      ((PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.fst)).pair (PolyRaw.const 1))
  refine he.congr fun rs => List.flatMap_congr fun b hb => ?_
  have h : b.2 - 1 ≤ cap rs := (Nat.sub_le _ _).trans (piece_bound rs b hb)
  simp [emit, n, min_eq_left h, expand, List.map_const']

private theorem poly_schedule : PolyRaw schedule := by
  have hw : PolyRaw (fun js : Jobs => js.map fun j => (j.2, (1 : ℕ))) :=
    PolyRaw.listMap (f := fun _ (j : Tag × ℕ) => (j.2, 1)) PolyRaw.id
      ((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.const 1))
  have h : PolyRaw (fun rs => instanceOf (pieces rs)) := (PolyRaw.const 2).pair
    ((poly_expand.comp hw).pair ((poly_pieces.comp poly_bound).pair (poly_expand.comp poly_arcs)))
  exact poly_rows.comp h

end Machines

private def build (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := GraphColoring.GraphColoringInstance) (convF x)).elim
    (schedule []) (fun g => schedule g.2.1))

private theorem poly_build : IsPolyTime build := by
  have hc : PolyCanonical GraphColoring.GraphColoringInstance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat)
  have hd : PolyDecodable GraphColoring.GraphColoringInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hg : PolyRaw (fun g : GraphColoring.GraphColoringInstance => schedule g.2.1) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp poly_schedule
  exact (isPolyTime_convF.comp (PolyRaw.decodeElim hc hd hg (schedule []))).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem build_correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    twoProcessorChainsTotalCompletionTimeDec (build (encodeE n es)) = col3Dec (encodeE n es) := by
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  have hw := wellFormed_target hb'
  have h : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 :=
    fun e he => ⟨(hw.2 e he).1, (hw.2 e he).2.1, (hw.2 e he).2.2.1⟩
  have hr := regular_rows (es := gad n es) (fun e he => (h e he).2.2)
  have hn : pieces (rows (gad n es)) ≠ [] := by simp [pieces, clock]
  apply Bool.eq_iff_iff.mpr
  simp only [build, convF_encodeE, bitDecode_bitEncode, Option.elim_some, target, schedule,
    twoProcessorChainsTotalCompletionTimeDec, decide_eq_true_eq, formed hn (pieces_pos hr),
    true_and, expansion_iff (pieces_pos hr), clock_iff hr, paint_rows]
  rw [col3Dec_encodeE_eq_true, and_iff_right hb', ← colorable_target_iff hb]
  exact (colorable_iff_exists_colProper h).symm

/-- **SAT reduces to TWO-PROCESSOR CHAINS SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME
(`P2|chains|∑Cᵢ`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Du, Leung and Young (1991); Brucker (2007), Table 5.3. -/
public theorem satDec_polyManyOneRed_twoProcessorChainsTotalCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorChainsTotalCompletionTimeDec := by
  refine ⟨build ∘ reduceCol, isPolyTime_reduceCol.comp poly_build, fun x => ?_⟩
  obtain ⟨n, es, h, hb⟩ := reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, h, build_correct hb]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorChainsTotalCompletionTime
