/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RegisterSufficiencyForLoopsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.PolynomialEncoding.FlatMapRange
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.Bind

/-!
# SAT reduces to REGISTER SUFFICIENCY FOR LOOPS

The reduction starts from INDEPENDENT-SET with `n` vertices, `m` edges and target size `k`.
The loop has `n + 4m + 1` registers and a full-period job. Each vertex has a track of
consecutive jobs, with one short port in each edge window. There are `k` copies of a
wrapping lock and one wrapping test per edge. A lock's gap spans all the tracks; a test's
gap is its edge window. The total load at every slot equals the number of registers.

This construction is derived here. The historical source references for the problem are
listed in `RegisterSufficiencyForLoopsDefs`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops

open Finset

/-! ### Color classes as multisets of jobs -/

-- Tags distinguish pieces of the construction, not registers. Jobs with the very same
-- endpoints may occur several times, including several copies of a single tag.
private inductive Job
  | lock
  | test (i : ℕ)
  | pad (a b : ℕ)
  | start (v : ℕ)
  | port (i v : ℕ)
  | link (i v : ℕ)
  | finish (v : ℕ)
  | enter (i v : ℕ)
  | leave (i v : ℕ)
  deriving DecidableEq

private structure Span where
  a : ℕ
  b : ℕ
  wrap : Bool := false

private def Span.Valid (N : ℕ) (x : Span) : Prop :=
  x.a < x.b ∧ x.b ≤ N ∧ (x.wrap → 0 < x.a ∧ x.b < N)

private def Span.on (x : Span) (t : ℕ) : Prop :=
  if x.wrap then t < x.a ∨ x.b ≤ t else x.a ≤ t ∧ t < x.b

private instance Span.instDecidableOn (x : Span) (t : ℕ) : Decidable (x.on t) := by
  unfold Span.on
  split <;> infer_instance

private def Span.code (N : ℕ) (x : Span) : ℕ × ℕ :=
  if x.wrap then (x.b, N - x.b + x.a) else (x.a, x.b - x.a)

private theorem Span.slot {N t : ℕ} {x : Span} (h : x.Valid N) (ht : t < N) :
    (∃ u < (x.code N).2, ((x.code N).1 + u) % N = t) ↔ x.on t := by
  obtain ⟨a, b, w⟩ := x
  cases w <;> simp only [Valid, code, on, Bool.false_eq_true, ↓reduceIte, true_implies] at h ⊢
  · constructor
    · rintro ⟨u, hu, he⟩
      rw [Nat.mod_eq_of_lt (by omega)] at he
      omega
    · exact fun ht' => ⟨t - a, by omega, by rw [Nat.add_sub_of_le ht'.1, Nat.mod_eq_of_lt ht]⟩
  · constructor
    · rintro ⟨u, hu, he⟩
      by_cases hl : b + u < N
      · rw [Nat.mod_eq_of_lt hl] at he
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he
        omega
    · rintro (hl | hr)
      · exact ⟨N - b + t, by omega, by rw [show b + (N - b + t) = N + t by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt ht]⟩
      · exact ⟨t - b, by omega, by rw [Nat.add_sub_of_le hr, Nat.mod_eq_of_lt ht]⟩

private theorem Span.overlap {N : ℕ} {x y : Span} (hx : x.Valid N) (hy : y.Valid N) :
    Overlap N (x.code N) (y.code N) ↔ ∃ t < N, x.on t ∧ y.on t := by
  constructor
  · rintro ⟨u, hu, v, hv, he⟩
    have hn : 0 < N := (Nat.zero_le _).trans_lt (hx.1.trans_le hx.2.1)
    have ht := Nat.mod_lt ((x.code N).1 + u) hn
    exact ⟨_, ht, (slot hx ht).mp ⟨_, hu, rfl⟩, (slot hy ht).mp ⟨_, hv, he.symm⟩⟩
  · rintro ⟨t, ht, a, b⟩
    obtain ⟨u, hu, e⟩ := (slot hx ht).mpr a
    obtain ⟨v, hv, f⟩ := (slot hy ht).mpr b
    exact ⟨u, hu, v, hv, e.trans f.symm⟩

private abbrev Bag := Multiset Job

private def amount (j : Job) : Bag →+ ℕ where
  toFun := Multiset.count j
  map_zero' := by simp
  map_add' := Multiset.count_add j

private noncomputable def load (p : Job → Span) (t : ℕ) : Bag →+ ℕ where
  toFun := Multiset.countP fun j => (p j).on t
  map_zero' := by simp
  map_add' := Multiset.countP_add _

private theorem load_one (p : Job → Span) (t : ℕ) (j : Job) :
    load p t {j} = if (p j).on t then 1 else 0 := by
  change Multiset.countP (fun u => (p u).on t) (j ::ₘ 0) = _
  rw [Multiset.countP_cons, Multiset.countP_zero, zero_add]

private theorem load_pos {p : Job → Span} {t : ℕ} {A : Bag} :
    0 < load p t A ↔ ∃ j ∈ A, (p j).on t := Multiset.countP_pos

private def Packed (p : Job → Span) (N k : ℕ) (A : Bag) : Prop :=
  ∃ F : Fin k → Bag, (∑ c, F c) = A ∧ ∀ c t, t < N → load p t (F c) ≤ 1

private def pile {k : ℕ} (L : List Job) (f : Fin L.length → Fin k) (c : Fin k) : Bag :=
  ∑ i, if f i = c then {L.get i} else 0

private theorem sum_pile {k : ℕ} (L : List Job) (f : Fin L.length → Fin k) :
    ∑ c, pile L f c = (L : Bag) := by
  unfold pile
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq]
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero]
    exact congrArg (fun b : Bag => {j} + b) (ih (fun i => f i.succ))

private theorem piles {k : ℕ} (L : List Job) (F : Fin k → Bag) (hs : ∑ c, F c = (L : Bag)) :
    ∃ f, pile L f = F := by
  induction L generalizing F with
  | nil =>
    refine ⟨Fin.elim0, funext fun c => ?_⟩
    have hz : ∑ c, F c = 0 := hs
    simpa [pile] using ((sum_eq_zero_iff.mp hz) c (mem_univ c)).symm
  | cons j L ih =>
    have hj : j ∈ ∑ c, F c := by rw [hs]; simp
    obtain ⟨c, hc, hm⟩ := Multiset.mem_sum.mp hj
    obtain ⟨B, he⟩ := Multiset.exists_cons_of_mem hm
    let G := Function.update F c B
    have hg : ∑ d, G d = (L : Bag) := by
      apply add_left_cancel (a := ({j} : Bag))
      rw [show (↑(j :: L) : Bag) = {j} + (L : Bag) from rfl] at hs
      rw [← hs, show G = _ from rfl, sum_update_of_mem hc, ← add_assoc, Multiset.singleton_add,
        ← he, sdiff_singleton_eq_erase, add_sum_erase _ _ hc]
    obtain ⟨f, hf⟩ := ih G hg
    refine ⟨Fin.cons c f, funext fun d => ?_⟩
    have hd := congrFun hf d
    unfold pile at hd ⊢
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.get_cons_zero]
    change (if c = d then {j} else 0) + (∑ i, if f i = d then {L.get i} else 0) = F d
    rw [hd]
    by_cases h : c = d
    · subst d; simp [G, he]
    · simp [G, h, Ne.symm h]

private theorem packed_iff {p : Job → Span} {N k : ℕ} {L : List Job}
    (hv : ∀ j ∈ L, (p j).Valid N) :
    RegisterSufficiencyForLoopsFeasible (N, L.map (fun j => (p j).code N), k) ↔ Packed p N k L := by
  let Q := fun f : Fin L.length → Fin k => ∀ i j, i ≠ j → f i = f j →
    ¬ Overlap N ((p (L.get i)).code N) ((p (L.get j)).code N)
  have h : RegisterSufficiencyForLoopsFeasible (N, L.map (fun j => (p j).code N), k) ↔
      ∃ f, Q f := by
    simp only [RegisterSufficiencyForLoopsFeasible, List.get_eq_getElem, List.getElem_map, Q]
    have he := List.length_map (as := L) (f := fun j => (p j).code N)
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨fun i => f (i.cast he.symm), fun i j hij heq =>
        hf _ _ (fun h => hij (by simpa using h)) heq⟩
    · rintro ⟨f, hf⟩
      exact ⟨fun i => f (i.cast he), fun i j hij heq =>
        hf _ _ (fun h => hij (by simpa using h)) heq⟩
  rw [h]
  have eq (f : Fin L.length → Fin k) (c : Fin k) (t : ℕ) : load p t (pile L f c) =
      #{i | f i = c ∧ (p (L.get i)).on t} := by
    rw [pile, map_sum, card_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : f i = c <;> simp [hi, load_one]
  have iff (f : Fin L.length → Fin k) : Q f ↔ ∀ c t, t < N → load p t (pile L f c) ≤ 1 := by
    simp only [eq, card_le_one, mem_filter, mem_univ, true_and]
    constructor
    · intro hf c t ht i hi j hj
      by_contra hne
      exact hf i j hne (hi.1.trans hj.1.symm) ((Span.overlap (hv _ (List.get_mem ..))
        (hv _ (List.get_mem ..))).mpr ⟨t, ht, hi.2, hj.2⟩)
    · intro h' i j hne he hov
      obtain ⟨t, ht, hi, hj⟩ := (Span.overlap (hv _ (List.get_mem ..))
        (hv _ (List.get_mem ..))).mp hov
      exact hne (h' (f j) t ht i ⟨he, hi⟩ j ⟨rfl, hj⟩)
  constructor
  · rintro ⟨f, hf⟩; exact ⟨_, sum_pile L f, (iff f).mp hf⟩
  · rintro ⟨F, hs, hb⟩
    obtain ⟨f, rfl⟩ := piles L F hs
    exact ⟨f, (iff f).mpr hb⟩

private theorem packed_add {p : Job → Span} {N a b : ℕ} {A B : Bag} (h : Packed p N a A)
    (h' : Packed p N b B) : Packed p N (a + b) (A + B) := by
  obtain ⟨F, rfl, hF⟩ := h
  obtain ⟨G, rfl, hG⟩ := h'
  let e := finSumFinEquiv (m := a) (n := b)
  let H : Fin a ⊕ Fin b → Bag := Sum.elim F G
  refine ⟨fun i => H (e.symm i), ?_, fun i => ?_⟩
  · rw [Equiv.sum_comp e.symm H, Fintype.sum_sum_type]; rfl
  · change ∀ t, t < N → load p t (H (e.symm i)) ≤ 1
    cases e.symm i with
    | inl j => exact hF j
    | inr j => exact hG j

private theorem packed_sum {p : Job → Span} {N : ℕ} {s : Finset ℕ} {F : ℕ → Bag}
    (h : ∀ i ∈ s, ∀ t < N, load p t (F i) = 1) : Packed p N s.card (∑ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.add_comm]
    refine packed_add ⟨fun _ => F i, by simp, fun _ t ht => (h i (by simp) t ht).le⟩
      (ih fun j hj => h j (mem_insert_of_mem hj))

-- Remove a last-starting interval. Any earlier interval meeting it covers its first slot.
private theorem packed_line {p : Job → Span} {N k : ℕ} {A : Bag}
    (hv : ∀ j ∈ A, (p j).Valid N ∧ (p j).wrap = false)
    (hb : ∀ t < N, load p t A ≤ k) : Packed p N k A := by
  induction A using Multiset.strongInductionOn with
  | _ A ih =>
    by_cases hz : A = 0
    · exact ⟨fun _ => 0, by simp [hz], by simp⟩
    obtain ⟨j, hj, hmax⟩ := Multiset.exists_max_image (fun j => (p j).a) hz
    obtain ⟨B, rfl⟩ := Multiset.exists_cons_of_mem hj
    have hjv := hv j hj
    have ht := hjv.1.1.trans_le hjv.1.2.1
    have hon : (p j).on (p j).a := by simp [Span.on, hjv.2, hjv.1.1]
    have sub := Multiset.le_cons_self B j
    obtain ⟨F, rfl, hf⟩ := ih B (Multiset.lt_cons_self ..)
      (fun i hi => hv i (Multiset.mem_of_le sub hi))
      (fun t h => (Multiset.countP_le_of_le _ sub).trans (hb t h))
    have hl := hb _ ht
    rw [← Multiset.singleton_add, map_add, load_one, ite_eq_left hon, map_sum] at hl
    obtain ⟨c, hc⟩ : ∃ c, load p (p j).a (F c) = 0 := by
      by_contra! bad
      have le := sum_le_sum (s := univ) (f := fun _ : Fin k => 1)
        (g := fun c => load p (p j).a (F c)) fun i _ => Nat.one_le_iff_ne_zero.mpr (bad i)
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at le
      omega
    refine ⟨fun i => (if c = i then {j} else 0) + F i, ?_, fun i t h => ?_⟩
    · rw [sum_add_distrib, Fintype.sum_ite_eq, Multiset.singleton_add]
    by_cases he : c = i
    · subst i
      simp only [↓reduceIte, map_add, load_one]
      split
      · rename_i hjt
        have h0 : load p t (F c) = 0 := by
          by_contra! ne
          obtain ⟨x, hx, hxt⟩ := load_pos.mp (Nat.pos_of_ne_zero ne)
          have hmem := Multiset.mem_of_le sub (Multiset.mem_sum.mpr ⟨c, mem_univ _, hx⟩)
          have ha := hmax x hmem
          simp only [Span.on, hjv.2, (hv x hmem).2, Bool.false_eq_true, ↓reduceIte] at hjt hxt
          have hp : 0 < load p (p j).a (F c) := load_pos.mpr ⟨x, hx,
            by simp [Span.on, (hv x hmem).2, ha, hjt.1.trans_lt hxt.2]⟩
          omega
        simp [h0]
      · simpa using hf c t h
    · simpa [he] using hf i t h

/-! ### The tracks and the edge windows -/

private structure Board where
  n : ℕ
  m : ℕ
  e : ℕ → ℕ × ℕ
  k : ℕ

namespace Board

open Job

private def Good (g : Board) : Prop :=
  g.k ≤ g.n ∧ ∀ i < g.m, (g.e i).1 < g.n ∧ (g.e i).2 < g.n

private def Free (g : Board) : Prop :=
  ∃ S : Finset ℕ, S ⊆ range g.n ∧ S.card = g.k ∧
    ∀ i < g.m, (g.e i).1 ∉ S ∨ (g.e i).2 ∉ S

-- Separate residues for the two ends of a window and the two ends of a port. There is
-- one extra column of port starts at the end, even in a graph with no edges.
private def lo (g : Board) (i : ℕ) := 4 * (i * (g.n + 1)) + 2
private def hi (g : Board) (i : ℕ) := 4 * ((i + 1) * (g.n + 1)) + 1
private def atPort (g : Board) (i v : ℕ) := 4 * (i * (g.n + 1) + v) + 3
private def stop (g : Board) := g.hi g.m
private def period (g : Board) := g.stop + 1
private def colors (g : Board) := g.n + 4 * g.m + 1

private def span (g : Board) : Job → Span
  | lock => ⟨1, g.stop, true⟩
  | test i => ⟨g.lo i, g.hi i, true⟩
  | pad a b => ⟨a, b, false⟩
  | start v => ⟨1, g.atPort 0 v, false⟩
  | port i v => ⟨g.atPort i v, g.atPort i v + 1, false⟩
  | link i v => ⟨g.atPort i v + 1, g.atPort (i + 1) v, false⟩
  | finish v => ⟨g.atPort g.m v, g.stop, false⟩
  | enter i v => ⟨g.lo i, g.atPort i v, false⟩
  | leave i v => ⟨g.atPort i v + 1, g.hi i, false⟩

private def track (g : Board) (v : ℕ) : List Job :=
  [start v, finish v] ++ (List.range g.m).flatMap fun i => [port i v, link i v]

-- Each entrance is paired with a suffix and each exit with a prefix. Both pads meet
-- every wrapping job.
private def branch (g : Board) (i v : ℕ) : List Job :=
  [enter i v, pad (g.atPort i v) g.period, pad 0 (g.atPort i v + 1), leave i v]

private def window (g : Board) (i : ℕ) : List Job :=
  [test i, pad 0 (g.lo i), pad (g.hi i) g.period] ++
    (g.branch i (g.e i).1 ++ g.branch i (g.e i).2)

private def jobs (g : Board) : List Job :=
  [pad 0 g.period] ++ List.replicate g.k lock ++
    (List.range (g.n - g.k)).flatMap (fun _ => [pad 0 1, pad g.stop g.period]) ++
    (List.range g.n).flatMap g.track ++ (List.range g.m).flatMap g.window

private def target (g : Board) : RegisterSufficiencyForLoopsInstance :=
  (g.period, g.jobs.map (fun j => (g.span j).code g.period), g.colors)

variable {g : Board} {i v : ℕ}

private theorem gap (g : Board) (i : ℕ) : 1 < g.lo i ∧ g.lo i < g.hi i := by
  unfold lo hi; rw [Nat.add_mul, one_mul]; omega

private theorem inside (i : ℕ) (hv : v < g.n) :
    g.lo i < g.atPort i v ∧ g.atPort i v + 1 < g.hi i ∧ g.hi i < g.atPort (i + 1) v := by
  unfold lo atPort hi; rw [Nat.add_mul, one_mul]; omega

private theorem before (hi' : i ≤ g.m) : g.hi i ≤ g.stop := by
  unfold stop hi; exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ hi'))) _

private theorem earlier (hi' : i < g.m) : g.hi i < g.stop := by
  unfold stop hi; exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hi') (Nat.succ_pos _)) (by decide)) _

private theorem stop_gt (g : Board) : 1 < g.stop :=
  (g.gap g.m).1.trans (g.gap g.m).2

private theorem port_lt_stop (hi' : i ≤ g.m) (hv : v < g.n) : g.atPort i v < g.stop :=
  (Nat.lt_succ_self _).trans ((inside i hv).2.1.trans_le (before hi'))

private theorem port_inj {u j : ℕ} (hu : u < g.n) (hv : v < g.n)
    (he : g.atPort i u = g.atPort j v) : i = j ∧ u = v := by
  unfold atPort at he
  have h : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have hle := Nat.mul_le_mul_right (g.n + 1) h
      rw [Nat.succ_mul] at hle; omega
    · exact h
    · have hle := Nat.mul_le_mul_right (g.n + 1) h
      rw [Nat.succ_mul] at hle; omega
  subst j; exact ⟨rfl, by omega⟩

-- `Occurs` ignores multiplicities and allows extra pads. It also permits `leave i v` for
-- any in-range vertex `v`, whereas `window i` emits exits only for the two endpoints.
private inductive Occurs (g : Board) : Job → Prop
  | lock : Occurs g lock
  | test (i : ℕ) (h : i < g.m) : Occurs g (test i)
  | pad (a b : ℕ) (h : a < b) (hb : b ≤ g.period) (hout : a = 0 ∨ b = g.period) :
    Occurs g (pad a b)
  | start (v : ℕ) (h : v < g.n) : Occurs g (start v)
  | port (i v : ℕ) (hi : i < g.m) (hv : v < g.n) : Occurs g (port i v)
  | link (i v : ℕ) (hi : i < g.m) (hv : v < g.n) : Occurs g (link i v)
  | finish (v : ℕ) (h : v < g.n) : Occurs g (finish v)
  | enter (i v : ℕ) (hi : i < g.m) (hv : v < g.n) (he : v = (g.e i).1 ∨ v = (g.e i).2) :
    Occurs g (enter i v)
  | leave (i v : ℕ) (hi : i < g.m) (hv : v < g.n) : Occurs g (leave i v)

private theorem occurs (hg : g.Good) {j : Job} (hj : j ∈ g.jobs) : g.Occurs j := by
  have hs := g.stop_gt
  have hn : g.period = g.stop + 1 := rfl
  simp only [jobs, List.mem_append, List.mem_replicate, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with (((rfl | ⟨-, rfl⟩) | ⟨_, _, rfl | rfl⟩) | ⟨v, hv, hm⟩) | ⟨i, hi', hm⟩
  · exact .pad _ _ (by omega) le_rfl (.inl rfl)
  · exact .lock
  · exact .pad _ _ (by omega) (by omega) (.inl rfl)
  · exact .pad _ _ (by omega) le_rfl (.inr rfl)
  · simp only [track, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hm
    rcases hm with (rfl | rfl) | ⟨i, hi', rfl | rfl⟩
    · exact .start _ hv
    · exact .finish _ hv
    · exact .port _ _ hi' hv
    · exact .link _ _ hi' hv
  · have hw := g.gap i
    have he := earlier hi'
    have hb (v : ℕ) (hv : v < g.n) (hv' : v = (g.e i).1 ∨ v = (g.e i).2)
        (hj : j ∈ g.branch i v) : g.Occurs j := by
      have := inside i hv
      simp only [branch, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · exact .enter _ _ hi' hv hv'
      · exact .pad _ _ (by omega) le_rfl (.inr rfl)
      · exact .pad _ _ (by omega) (by omega) (.inl rfl)
      · exact .leave _ _ hi' hv
    simp only [window, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (rfl | rfl | rfl) | hm | hm
    · exact .test _ hi'
    · exact .pad _ _ (by omega) (by omega) (.inl rfl)
    · exact .pad _ _ (by omega) le_rfl (.inr rfl)
    · exact hb _ (hg.2 i hi').1 (.inl rfl) hm
    · exact hb _ (hg.2 i hi').2 (.inr rfl) hm

private theorem valid (hg : g.Good) (j : Job) (hj : j ∈ g.jobs) : (g.span j).Valid g.period := by
  have hs := g.stop_gt
  have hn : g.period = g.stop + 1 := rfl
  cases occurs hg hj with
  | lock => simp [span, Span.Valid]; omega
  | test i h => have := g.gap i; have := earlier h; simp [span, Span.Valid]; omega
  | pad a b h hb _ => simp [span, Span.Valid, h, hb]
  | start v hv =>
    have := inside 0 hv
    have := g.gap 0
    have := port_lt_stop (Nat.zero_le _) hv
    simp [span, Span.Valid]; omega
  | finish v hv => have := port_lt_stop le_rfl hv; simp [span, Span.Valid]; omega
  | port i v hi' hv | link i v hi' hv | enter i v hi' hv _ | leave i v hi' hv =>
    have := inside i hv
    have := earlier hi'
    have hp := port_lt_stop (i := i + 1) hi' hv
    simp [span, Span.Valid]; omega

/-! ### Accounting for every time slot -/

private theorem blocks (n : ℕ) (f : ℕ → List Job) :
    (↑((List.range n).flatMap f) : Bag) = ∑ i ∈ range n, (↑(f i) : Bag) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← Multiset.coe_add,
      ih, sum_range_succ]

private theorem jobs_eq (g : Board) :
    (↑g.jobs : Bag) = {pad 0 g.period} + g.k • ({lock} : Bag) +
      (g.n - g.k) • ({pad 0 1} + {pad g.stop g.period} : Bag) +
      (∑ v ∈ range g.n, (↑(g.track v) : Bag)) + ∑ i ∈ range g.m, (↑(g.window i) : Bag) := by
  simp only [jobs, ← Multiset.coe_add, blocks, sum_const, card_range]
  have h (k : ℕ) : (↑(List.replicate k lock) : Bag) = k • ({lock} : Bag) := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, ← Multiset.cons_coe, ih, succ_nsmul, add_comm,
        Multiset.singleton_add]
  rw [h]; rfl

private theorem track_eq (g : Board) (v : ℕ) :
    (↑(g.track v) : Bag) = ({start v} + {finish v}) +
      ∑ i ∈ range g.m, ({port i v} + {link i v} : Bag) := by
  rw [track, ← Multiset.coe_add, blocks]; rfl

private theorem window_eq (g : Board) (i : ℕ) :
    (↑(g.window i) : Bag) = {test i} + ({pad 0 (g.lo i)} + {pad (g.hi i) g.period}) +
      ((↑(g.branch i (g.e i).1) : Bag) + (↑(g.branch i (g.e i).2) : Bag)) := by
  rw [window, ← Multiset.coe_add, ← Multiset.coe_add]; rfl

private theorem track_load (hv : v < g.n) (t : ℕ) :
    load g.span t (g.track v) = if 1 ≤ t ∧ t < g.stop then 1 else 0 := by
  have aux (m : ℕ) : load g.span t ({start v} +
      ∑ i ∈ range m, ({port i v} + {link i v} : Bag)) =
      if 1 ≤ t ∧ t < g.atPort m v then 1 else 0 := by
    induction m with
    | zero => simp [load_one, span, Span.on]
    | succ m ih =>
      rw [sum_range_succ, ← add_assoc, map_add, ih, map_add, load_one, load_one]
      have := inside m hv
      have := g.gap m
      simp only [span, Span.on, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> omega
  rw [track_eq, add_right_comm, map_add, aux, load_one]
  have := port_lt_stop le_rfl hv
  have := inside g.m hv
  have := g.gap g.m
  simp only [span, Span.on, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> omega

private theorem branch_load (hv : v < g.n) {t : ℕ} (ht : t < g.period) :
    load g.span t (g.branch i v) = (if g.lo i ≤ t ∧ t < g.hi i then 1 else 0) + 1 := by
  change load g.span t ({enter i v} + ({pad (g.atPort i v) g.period} +
    ({pad 0 (g.atPort i v + 1)} + {leave i v}))) = _
  have := inside i hv
  simp only [map_add, load_one, span, Span.on, Bool.false_eq_true, ↓reduceIte, ht, and_true,
    Nat.zero_le, true_and]
  split_ifs <;> omega

private theorem window_load (hg : g.Good) (hi' : i < g.m) {t : ℕ} (ht : t < g.period) :
    load g.span t (g.window i) = 4 := by
  rw [window_eq]
  simp only [map_add, load_one, branch_load (i := i) (hg.2 i hi').1 ht,
    branch_load (i := i) (hg.2 i hi').2 ht, span, Span.on, Bool.false_eq_true, ↓reduceIte,
    ht, and_true, Nat.zero_le, true_and]
  have := g.gap i
  split_ifs <;> omega

private theorem full (hg : g.Good) {t : ℕ} (ht : t < g.period) :
    load g.span t g.jobs = g.colors := by
  rw [jobs_eq]
  simp only [map_add, map_nsmul, map_sum, load_one, smul_eq_mul]
  rw [sum_const_nat (fun i h => window_load hg (mem_range.mp h) ht), card_range,
    sum_const_nat (fun v h => track_load (g := g) (mem_range.mp h) t), card_range]
  have := g.stop_gt
  have := hg.1
  simp only [span, Span.on, Bool.false_eq_true, ↓reduceIte, ht, and_true, Nat.zero_le, true_and,
    colors]
  split_ifs <;> simp only [mul_one, mul_zero, add_zero, zero_add] <;> omega

/-! ### Following a saturated register -/

private structure Row (g : Board) (B : Bag) : Prop where
  good : g.Good
  sub : ∀ j ∈ B, j ∈ g.jobs
  full : ∀ t < g.period, load g.span t B = 1

variable {B : Bag} {j x w : Job} {t : ℕ}

private theorem Row.unique (h : g.Row B) (hj : j ∈ B) (hx : x ∈ B) (ht : t < g.period)
    (hj' : (g.span j).on t) (hx' : (g.span x).on t) : j = x := by
  by_contra hne
  obtain ⟨D, rfl⟩ := Multiset.exists_cons_of_mem hj
  have hm := (Multiset.mem_cons.mp hx).resolve_left (Ne.symm hne)
  have hp := load_pos.mpr (show ∃ a ∈ D, (g.span a).on t from ⟨x, hm, hx'⟩)
  have hf := h.full t ht
  rw [← Multiset.singleton_add, map_add, load_one, ite_eq_left hj'] at hf
  omega

-- A job ending at t must hand its register to one beginning there. If the register carries
-- a wrapping job, the successor lies entirely within its gap.
private theorem Row.next (h : g.Row B) (hw : w ∈ B) (hw' : (g.span w).wrap = true)
    (ht : (g.span w).a ≤ t) (ht' : t < (g.span w).b)
    (hx : x ∈ B) (hx' : (g.span x).on (t - 1)) (hx'' : ¬(g.span x).on t) :
    ∃ j ∈ B, g.Occurs j ∧ (g.span j).wrap = false ∧ (g.span j).a = t ∧
      (g.span j).b ≤ (g.span w).b := by
  have hwv := (valid h.good w (h.sub w hw)).2.2 hw'
  have htN := ht'.trans hwv.2
  obtain ⟨j, hj, hjt⟩ := load_pos.mp (show 0 < load g.span t B by rw [h.full t htN]; decide)
  have hv := valid h.good j (h.sub j hj)
  have hnw : j ≠ w := by
    rintro rfl
    simp [Span.on, hw', not_lt.mpr ht, ht'.not_ge] at hjt
  have hnj : j ≠ x := by rintro rfl; contradiction
  have h0 : ¬(g.span j).on 0 := fun hon => hnw (h.unique hj hw (by omega) hon
    (by simp [Span.on, hw', hwv.1]))
  have hb : ¬(g.span j).on (g.span w).b := fun hon => hnw (h.unique hj hw hwv.2 hon
    (by simp [Span.on, hw']))
  have hp : ¬(g.span j).on (t - 1) := fun hon => hnj (h.unique hj hx (by omega) hon hx')
  have hf : (g.span j).wrap = false := by
    by_contra! hwj
    have hpos := hv.2.2 (by simpa using hwj)
    simp [Span.on, show (g.span j).wrap = true by simpa using hwj, hpos.1] at h0
  simp only [Span.on, hf, Bool.false_eq_true, ↓reduceIte] at hjt hb hp
  exact ⟨j, hj, occurs h.good (h.sub j hj), hf, by omega, by omega⟩

private theorem Row.begin (h : g.Row B) (hw : w ∈ B) (hw' : (g.span w).wrap = true) :
    ∃ j ∈ B, g.Occurs j ∧ (g.span j).wrap = false ∧ (g.span j).a = (g.span w).a ∧
      (g.span j).b ≤ (g.span w).b := by
  have hv := valid h.good w (h.sub w hw)
  have := hv.2.2 hw'
  exact h.next hw hw' le_rfl hv.1 hw (by simp [Span.on, hw']; omega)
    (by simp [Span.on, hw', hv.1.not_ge])

private theorem Row.step (h : g.Row B) (hw : w ∈ B) (hw' : (g.span w).wrap = true)
    (ht : (g.span w).a ≤ t) (ht' : t < (g.span w).b)
    (hx : x ∈ B) (hx' : (g.span x).wrap = false) (he : (g.span x).b = t) :
    ∃ j ∈ B, g.Occurs j ∧ (g.span j).wrap = false ∧ (g.span j).a = t ∧
      (g.span j).b ≤ (g.span w).b := by
  have := (valid h.good x (h.sub x hx)).1
  exact h.next hw hw' ht ht' hx (by simp [Span.on, hx', he]; omega) (by simp [Span.on, hx', he])

private theorem Row.port (h : g.Row B) (hw : w ∈ B) (hw' : (g.span w).wrap = true)
    (hi' : i < g.m) (hv : v < g.n) (ht : (g.span w).a ≤ g.atPort i v)
    (ht' : g.atPort i v < (g.span w).b) (hx : x ∈ B) (hx' : (g.span x).wrap = false)
    (he : (g.span x).b = g.atPort i v) : Job.port i v ∈ B := by
  obtain ⟨j, hj, ho, hf, ha, hb⟩ := h.step hw hw' ht ht' hx hx' he
  have := (valid h.good w (h.sub w hw)).2.2 hw'
  cases ho with
  | port k u _ hu =>
    obtain ⟨rfl, rfl⟩ := port_inj hu hv ha
    exact hj
  | finish u hu => exact False.elim (hi'.ne (port_inj hv hu ha.symm).1)
  | pad a b _ _ hout =>
    change a = g.atPort i v at ha
    change b ≤ (g.span w).b at hb
    omega
  | _ => simp only [span, atPort, lo] at ha; omega

private theorem Row.track (h : g.Row B) (hw : lock ∈ B) :
    ∃ v < g.n, start v ∈ B ∧ ∀ i < g.m, Job.port i v ∈ B := by
  have hn : g.period = g.stop + 1 := rfl
  have hs : ∃ v < g.n, start v ∈ B := by
    obtain ⟨j, hj, ho, hf, ha, hb⟩ := h.begin hw rfl
    cases ho with
    | start v hv => exact ⟨v, hv, hj⟩
    | lock => contradiction
    | _ => simp only [span, atPort, lo] at ha hb; omega
  obtain ⟨v, hv, hv'⟩ := hs
  refine ⟨v, hv, hv', fun i hi' => ?_⟩
  have reaches (k : ℕ) (hk : k ≤ i) : ∃ x ∈ B, (g.span x).wrap = false ∧
      (g.span x).b = g.atPort k v := by
    induction k with
    | zero => exact ⟨_, hv', rfl, rfl⟩
    | succ k ih =>
      obtain ⟨x, hx, hx', he⟩ := ih (by omega)
      have hk' : k < g.m := by omega
      have ha' := inside k hv
      have := g.gap k
      have := earlier hk'
      have hp := h.port hw rfl hk' hv (by change 1 ≤ _; omega)
        (by change _ < g.stop; omega) hx hx' he
      obtain ⟨z, hz, ho, hf, ha, hb⟩ := h.step (t := g.atPort k v + 1) hw rfl
        (by change 1 ≤ _; omega) (by change _ < g.stop; omega) hp rfl rfl
      cases ho with
      | link l u _ hu =>
        obtain ⟨rfl, rfl⟩ := port_inj hu hv (Nat.succ.inj ha)
        exact ⟨_, hz, rfl, rfl⟩
      | leave l u hl _ =>
        have := g.gap l
        obtain ⟨z', hz', ho', hf', ha', hb'⟩ := h.step (t := g.hi l) hw rfl
          (by change 1 ≤ _; omega) (earlier hl) hz rfl rfl
        have hpos : 1 < 4 * ((l + 1) * (g.n + 1)) + 1 := (g.gap l).1.trans (g.gap l).2
        cases ho' <;> simp only [span, atPort, lo, hi] at ha' hb' <;> omega
      | _ => simp only [span, atPort, lo] at ha hb; omega
  obtain ⟨x, hx, hx', he⟩ := reaches i le_rfl
  have := inside i hv
  have := g.gap i
  exact h.port hw rfl hi' hv (by change 1 ≤ _; omega) (port_lt_stop hi'.le hv) hx hx' he

private theorem Row.endpoint (h : g.Row B) (hi' : i < g.m) (hw : test i ∈ B) :
    Job.port i (g.e i).1 ∈ B ∨ Job.port i (g.e i).2 ∈ B := by
  obtain ⟨j, hj, ho, hf, ha, hb⟩ := h.begin hw rfl
  have hn : g.period = g.stop + 1 := rfl
  have := earlier hi'
  cases ho with
  | enter k v _ hv he =>
    have heq : k = i := Nat.eq_of_mul_eq_mul_right (show 0 < g.n + 1 by omega)
      (by simp only [span, lo] at ha; omega)
    subst k
    have hport := h.port hw rfl hi' hv (inside i hv).1.le
      (lt_trans (Nat.lt_succ_self _) (inside i hv).2.1) hj rfl rfl
    rcases he with rfl | rfl
    · exact .inl hport
    · exact .inr hport
  | test => contradiction
  | _ => simp only [span, atPort, lo] at ha hb; omega

private theorem amount_one (x y : Job) : amount x {y} = if x = y then 1 else 0 :=
  Multiset.count_singleton x y

private theorem amount_pos : 0 < amount j B ↔ j ∈ B := Multiset.count_pos

private theorem branch_eq (g : Board) (i v : ℕ) :
    (↑(g.branch i v) : Bag) = {enter i v} + ({pad (g.atPort i v) g.period} +
      ({pad 0 (g.atPort i v + 1)} + {leave i v})) := rfl

private theorem count_lock (g : Board) : amount lock g.jobs = g.k := by
  simp only [jobs_eq, track_eq, window_eq, branch_eq, map_add, map_sum, map_nsmul, amount_one,
    reduceCtorEq, ↓reduceIte, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, sum_const_zero]

private theorem count_test (g : Board) (i : ℕ) :
    amount (test i) g.jobs = if i ∈ range g.m then 1 else 0 := by
  simp only [jobs_eq, track_eq, window_eq, branch_eq, map_add, map_sum, map_nsmul, amount_one,
    reduceCtorEq, Job.test.injEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, zero_add,
    sum_const_zero, sum_ite_eq]

private theorem count_start (hv : v < g.n) : amount (start v) g.jobs = 1 := by
  simp only [jobs_eq, track_eq, window_eq, branch_eq, map_add, map_sum, map_nsmul, amount_one,
    reduceCtorEq, Job.start.injEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, zero_add,
    sum_const_zero, sum_ite_eq, mem_range, hv]

private theorem count_port (hi' : i < g.m) (hv : v < g.n) : amount (port i v) g.jobs = 1 := by
  simp only [jobs_eq, track_eq, window_eq, branch_eq, map_add, map_sum, map_nsmul, amount_one,
    reduceCtorEq, Job.port.injEq, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, zero_add,
    sum_const_zero, ite_and, sum_ite_eq, mem_range, hi', hv]

private theorem sound (hg : g.Good) (hp : Packed g.span g.period g.colors g.jobs) : g.Free := by
  obtain ⟨F, hs, hF⟩ := hp
  have row (c : Fin g.colors) : g.Row (F c) := by
    refine ⟨hg, fun j hj => ?_, fun t ht => ?_⟩
    · have hm := Multiset.mem_sum.mpr (show ∃ d ∈ univ, j ∈ F d from ⟨c, mem_univ _, hj⟩)
      rw [hs] at hm
      exact hm
    · apply (sum_eq_sum_iff_of_le (s := univ) (fun i _ => hF i t ht)).mp _ c (mem_univ c)
      rw [← map_sum, hs, full hg ht]; simp
  have exclusive (a : Job) (ha : amount a g.jobs = 1) {c d : Fin g.colors}
      (hc : a ∈ F c) (hd : a ∈ F d) : c = d := by
    by_contra hcd
    have hle := sum_le_sum_of_subset (f := fun i => amount a (F i))
      (subset_univ ({c, d} : Finset (Fin g.colors)))
    rw [sum_pair hcd, ← map_sum, hs, ha] at hle
    have := amount_pos.mpr hc
    have := amount_pos.mpr hd
    omega
  let C := univ.filter fun c => lock ∈ F c
  have card : C.card = g.k := by
    rw [← count_lock, ← hs, map_sum, show C = _ from rfl, card_filter]
    refine sum_congr rfl fun c _ => ?_
    split
    · rename_i hm
      obtain ⟨D, hd⟩ := Multiset.exists_cons_of_mem hm
      have h0 := (row c).full 0 (by simp [period])
      rw [hd, ← Multiset.singleton_add, map_add, load_one, ite_eq_left (by simp [span, Span.on])]
        at h0
      have hn : lock ∉ D := fun hl => by
        have hp : 0 < load g.span 0 D := load_pos.mpr ⟨_, hl, by simp [span, Span.on]⟩
        omega
      rw [hd, ← Multiset.singleton_add, map_add, amount_one,
        show amount lock D = 0 from Multiset.count_eq_zero.mpr hn]
      simp
    · rename_i hn
      exact (Multiset.count_eq_zero.mpr hn).symm
  have routes (c : Fin g.colors) (hc : c ∈ C) := (row c).track (mem_filter.mp hc).2
  choose! f hf hstart hport using routes
  refine ⟨C.image f, ?_, ?_, fun i hi' => ?_⟩
  · exact image_subset_iff.mpr fun c hc => mem_range.mpr (hf c hc)
  · rw [card_image_of_injOn, card]
    intro c hc d hd he
    exact exclusive _ (count_start (hf c hc)) (hstart c hc) (he.symm ▸ hstart d hd)
  have ht : test i ∈ ∑ c, F c := by
    rw [hs, ← amount_pos, count_test, ite_eq_left (mem_range.mpr hi')]; decide
  obtain ⟨d, _, htest⟩ := Multiset.mem_sum.mp ht
  have off (v : ℕ) (hv : port i v ∈ F d) : v ∉ C.image f := by
    intro hm
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hm
    have he := exclusive _ (count_port hi' (hf c hc)) (hport c hc i hi') hv
    subst d
    have bad := (row c).unique (mem_filter.mp hc).2 htest (t := 0) (by simp [period])
      (by simp [span, Span.on]) (by simp [span, Span.on, lo])
    contradiction
  exact ((row d).endpoint hi' htest).imp (off _) (off _)

/-! ### Routing an independent set -/

private def visit (i v : ℕ) : Bag := {test i} + ({enter i v} + {leave i v}) + {port i v}

private theorem load_visit (hv : v < g.n) (i t : ℕ) : load g.span t (visit i v) = 1 := by
  have := inside i hv
  simp only [visit, map_add, load_one, span, Span.on, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> omega

private theorem load_route (hv : v < g.n) (t : ℕ) :
    load g.span t ({lock} + (g.track v : Bag)) = 1 := by
  rw [map_add, load_one, track_load hv]
  simp only [span, Span.on, ↓reduceIte]
  split_ifs <;> omega

private theorem hits_le {S : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ i < g.m, f i < g.n ∧ f i ∉ S) :
    (∑ i ∈ range g.m, ({port i (f i)} : Bag)) ≤
      ∑ v ∈ range g.n \ S, (g.track v : Bag) := by
  apply Multiset.le_iff_count.mpr
  intro j
  change amount j _ ≤ amount j _
  by_cases h : j ∈ ∑ i ∈ range g.m, ({port i (f i)} : Bag)
  · obtain ⟨i, hi', hj⟩ := Multiset.mem_sum.mp h
    obtain rfl := Multiset.mem_singleton.mp hj
    have hv := hf i (mem_range.mp hi')
    rw [map_sum, sum_eq_single_of_mem i hi']
    · rw [amount_one, ite_eq_left rfl]
      apply amount_pos.mpr
      refine Multiset.mem_sum.mpr ⟨_, mem_sdiff.mpr ⟨mem_range.mpr hv.1, hv.2⟩, ?_⟩
      rw [track_eq]
      exact Multiset.mem_add.mpr (.inr (Multiset.mem_sum.mpr ⟨i, hi', by simp⟩))
    · intro j _ hj
      simp [amount_one, Ne.symm hj]
  · exact (Multiset.count_eq_zero.mpr h).le.trans (Nat.zero_le _)

private theorem visit_le {f : ℕ → ℕ} {S : Finset ℕ} (hS : S ⊆ range g.n) (hcard : S.card = g.k)
    (hf : ∀ i < g.m, (f i = (g.e i).1 ∨ f i = (g.e i).2) ∧ f i < g.n ∧ f i ∉ S) :
    (∑ v ∈ S, ({lock} + (g.track v : Bag))) + ∑ i ∈ range g.m, visit i (f i) ≤
      (g.jobs : Bag) := by
  have lanes := hits_le (g := g) (S := S) (f := f) fun i hi' => (hf i hi').2
  have arm (i v : ℕ) : ({enter i v} + {leave i v} : Bag) ≤ (g.branch i v : Bag) := by
    rw [branch_eq]
    exact add_le_add le_rfl (le_add_left (le_add_left le_rfl))
  have windows : (∑ i ∈ range g.m, ({test i} + ({enter i (f i)} + {leave i (f i)}) : Bag)) ≤
      ∑ i ∈ range g.m, (g.window i : Bag) := by
    refine sum_le_sum fun i hi' => ?_
    rw [window_eq]
    apply add_le_add (le_add_right le_rfl)
    rcases (hf i (mem_range.mp hi')).1 with he | he <;> rw [he]
    · exact le_add_right (arm ..)
    · exact le_add_left (arm ..)
  rw [jobs_eq, sum_add_distrib, sum_const, hcard, show (∑ i ∈ range g.m, visit i (f i)) = _
    from sum_add_distrib (s := range g.m) (f := fun i => ({test i} +
      ({enter i (f i)} + {leave i (f i)}) : Bag)) (g := fun i => ({port i (f i)} : Bag))]
  rw [add_comm (∑ i ∈ range g.m, _) (∑ i ∈ range g.m, ({port i (f i)} : Bag)),
    ← add_assoc, add_assoc (g.k • _), add_comm (∑ v ∈ S, _)]
  apply add_le_add _ windows
  apply add_le_add (le_add_right (le_add_left le_rfl))
  exact (add_le_add_left lanes _).trans_eq (sum_sdiff hS)

private theorem complete (hg : g.Good) (h : g.Free) : Packed g.span g.period g.colors g.jobs := by
  obtain ⟨S, hS, hc, he⟩ := h
  let f (i : ℕ) := if (g.e i).1 ∈ S then (g.e i).2 else (g.e i).1
  have hf (i : ℕ) (hi' : i < g.m) :
      (f i = (g.e i).1 ∨ f i = (g.e i).2) ∧ f i < g.n ∧ f i ∉ S := by
    have := hg.2 i hi'
    have := he i hi'
    unfold f; split <;> grind
  let V (v : ℕ) : Bag := {lock} + (g.track v : Bag)
  let E (i : ℕ) := visit i (f i)
  let A := (∑ v ∈ S, V v) + ∑ i ∈ range g.m, E i
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.mp (visit_le hS hc hf)
  change (g.jobs : Bag) = A + R at hR
  have hV (v : ℕ) (hv : v ∈ S) (t : ℕ) : load g.span t (V v) = 1 :=
    load_route (mem_range.mp (hS hv)) t
  have hE (i : ℕ) (hi' : i ∈ range g.m) (t : ℕ) : load g.span t (E i) = 1 :=
    load_visit (hf i (mem_range.mp hi')).2.1 i t
  have left : Packed g.span g.period (g.k + g.m) A := by
    rw [← hc, ← card_range g.m]
    exact packed_add (packed_sum fun v hv t _ => hV v hv t) (packed_sum fun i hi' t _ => hE i hi' t)
  have noWrap (j : Job) (hj : j ∈ R) : (g.span j).wrap = false := by
    have hp := amount_pos.mpr hj
    have hm := congrArg (amount j) hR
    rw [map_add] at hm
    have hlt : amount j A < amount j g.jobs := by omega
    cases j with
    | lock =>
      rw [count_lock] at hlt
      simp only [A, E, visit, V, map_add, map_sum, amount_one, ↓reduceIte, track_eq, reduceCtorEq,
        add_zero, sum_const_zero, sum_const, smul_eq_mul, mul_one, hc] at hlt
      omega
    | test i =>
      rw [count_test] at hlt
      simp only [A, E, visit, V, map_add, map_sum, amount_one, Job.test.injEq, track_eq,
        reduceCtorEq, ↓reduceIte, add_zero, zero_add, sum_const_zero, sum_ite_eq] at hlt
      omega
    | _ => rfl
  have right : Packed g.span g.period (g.colors - (g.k + g.m)) R := by
    refine packed_line (fun j hj => ⟨valid hg j ?_, noWrap j hj⟩) fun t ht => ?_
    · have hm : j ∈ (g.jobs : Bag) := by rw [hR]; exact Multiset.mem_add.mpr (.inr hj)
      exact hm
    · have ht' := full hg ht
      rw [hR, map_add, show A = _ from rfl, map_add, map_sum, map_sum,
        sum_const_nat (fun v hv => hV v hv t), sum_const_nat (fun i hi' => hE i hi' t),
        card_range, hc] at ht'
      omega
  have le : g.k + g.m ≤ g.colors := by have := hg.1; unfold colors; omega
  rw [hR, ← Nat.add_sub_of_le le]
  exact packed_add left right

private theorem correct (hg : g.Good) :
    registerSufficiencyForLoopsDec (MetaMathlibExt.BitstringEncoding.bitEncode g.target) = true ↔
      g.Free := by
  have hw : WellFormed g.target := by
    refine ⟨Nat.succ_pos _, ?_, Nat.succ_pos _⟩
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have hv := valid hg j hj
    simp only [Span.Valid] at hv
    simp only [Span.code]
    split
    · rename_i h
      have := hv.2.2 h
      dsimp; omega
    · dsimp; omega
  simp only [registerSufficiencyForLoopsDec, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    decide_eq_true_eq, hw, true_and]
  rw [target, packed_iff (valid hg)]
  exact ⟨sound hg, complete hg⟩

end Board

/-! ### Polynomial-time construction on bit strings -/

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)
open CardinalitySubsetSum (polyFramedLength)
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private abbrev Word := List Bool

-- Unary bounds for every loop, including the temporary counters used to compute endpoints.
private def Unary (f : Word → ℕ) := IsPolyTime fun x => List.replicate (f x) false

namespace Unary

variable {f g : Word → ℕ} {u : Word → Word}

private theorem const (n : ℕ) : Unary (fun _ => n) := polyConst _

private theorem len (hu : IsPolyTime u) : Unary (fun x => (u x).length) := by
  simpa only [Unary, Function.comp_def, Polynomial.eval_X] using hu.comp (polySize Polynomial.X)

private theorem index : Unary (fun s => (firstFrame s).length) := len polyFirstFrame

private theorem lift (hf : Unary f) : Unary (fun s => f (afterFrame s)) :=
  polyAfterFrame.comp (show IsPolyTime _ from hf)

private theorem add (hf : Unary f) (hg : Unary g) : Unary (fun x => f x + g x) := by
  unfold Unary at *
  simpa only [List.replicate_add] using polyAppend hf hg

private theorem mul (hf : Unary f) (hg : Unary g) : Unary (fun x => f x * g x) := by
  have h := polyFlatMapRange (n := f) (f := fun x _ => List.replicate (g x) false) hf hg.lift
  simpa only [Unary, List.flatMap_def, List.map_const', List.length_range,
    List.flatten_replicate_replicate] using h

private theorem binary (hf : Unary f) : IsPolyTime fun x => encodeNat (f x) := by
  unfold Unary at hf
  have he (a : Word) : firstFrame (delimit a) = a := by
    simpa using firstFrame_delimit a []
  simpa only [Function.comp_def, List.length_replicate, he] using
    (hf.comp polyFramedLength).comp polyFirstFrame

-- Emit one zero for each index at least the given binary number. Even an arbitrarily long
-- binary input cannot increase the unary bound.
private theorem diff (hf : Unary f) (hu : IsPolyTime u) :
    Unary (fun x => f x - decodeNat (u x)) := by
  let F := fun (x : Word) (i : ℕ) => if decide (i < decodeNat (u x)) then [] else [false]
  have h : IsPolyTime fun s => F (afterFrame s) (firstFrame s).length := by
    have hc := polyNatLt index.binary (polyAfterFrame.comp hu)
    simp only [Function.comp_def, decode_encodeNat] at hc
    exact polyIte hc (polyConst []) (polyConst [false])
  have aux (x : Word) (n : ℕ) : (List.range n).flatMap (F x) =
      List.replicate (n - decodeNat (u x)) false := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
      by_cases hlt : n < decodeNat (u x)
      · simp [F, hlt, Nat.sub_eq_zero_of_le hlt.le, Nat.sub_eq_zero_of_le hlt]
      · rw [show n + 1 - decodeNat (u x) = n - decodeNat (u x) + 1 by omega,
          List.replicate_add]
        simp [F, hlt]
  simpa only [Unary, aux] using polyFlatMapRange (n := f) (f := F) hf h

private theorem sub (hf : Unary f) (hg : Unary g) : Unary (fun x => f x - g x) := by
  simpa only [decode_encodeNat] using hf.diff hg.binary

private theorem clip (hf : Unary f) (hu : IsPolyTime u) :
    Unary (fun x => min (f x) (decodeNat (u x))) := by
  convert hf.sub (hf.diff hu) using 1
  funext x; omega

end Unary

namespace Board

open Job

-- A serialization of a list of tags is the concatenation of the framed binary pairs.
private def emit (g : Board) (jobs : List Job) : Word :=
  jobs.flatMap fun j => delimit (bitEncode ((g.span j).code g.period))

private theorem emit_append (g : Board) (l r : List Job) :
    g.emit (l ++ r) = g.emit l ++ g.emit r := List.flatMap_append

private theorem emit_range (g : Board) (n : ℕ) (a : ℕ → List Job) :
    g.emit ((List.range n).flatMap a) = (List.range n).flatMap fun i => g.emit (a i) :=
  List.flatMap_assoc

private theorem emit_repeat (g : Board) (n : ℕ) (j : Job) :
    g.emit (List.replicate n j) = (List.range n).flatMap fun _ => g.emit [j] := by
  induction n with
  | zero => simp [emit]
  | succ n ih =>
    rw [List.replicate_add, emit_append, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.replicate_one]

private structure Small (G : Word → Board) : Prop where
  n : Unary fun x => (G x).n
  m : Unary fun x => (G x).m
  k : Unary fun x => (G x).k
  edges : ∀ (u : Word → Word) (i : Word → ℕ), IsPolyTime u → Unary i →
    (Unary fun x => ((G (u x)).e (i x)).1) ∧ (Unary fun x => ((G (u x)).e (i x)).2)

namespace Small

variable {G : Word → Board} {i v : Word → ℕ}

private theorem lift (h : Small G) : Small (fun s => G (afterFrame s)) :=
  ⟨h.n.lift, h.m.lift, h.k.lift, fun _ i hu hi' => h.edges _ i (hu.comp polyAfterFrame) hi'⟩

private theorem lo (h : Small G) (hi' : Unary i) : Unary fun x => (G x).lo (i x) :=
  ((Unary.const 4).mul (hi'.mul (h.n.add (Unary.const 1)))).add (Unary.const 2)

private theorem hi (h : Small G) (hi' : Unary i) : Unary fun x => (G x).hi (i x) :=
  ((Unary.const 4).mul ((hi'.add (Unary.const 1)).mul (h.n.add (Unary.const 1)))).add
    (Unary.const 1)

private theorem pos (h : Small G) (hi' : Unary i) (hv : Unary v) :
    Unary fun x => (G x).atPort (i x) (v x) :=
  ((Unary.const 4).mul ((hi'.mul (h.n.add (Unary.const 1))).add hv)).add (Unary.const 3)

private theorem stop (h : Small G) : Unary fun x => (G x).stop := h.hi h.m

private theorem period (h : Small G) : Unary fun x => (G x).period := h.stop.add (Unary.const 1)

private theorem pair {a b : Word → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun x => delimit (bitEncode (a x, b x)) :=
  (polyPack ha.binary hb.binary).comp polyDelimit

private theorem line {a b : Word → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun x => delimit (bitEncode (a x, b x - a x)) := pair ha (hb.sub ha)

private theorem wrap (h : Small G) {a b : Word → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun x => delimit (bitEncode (b x, (G x).period - b x + a x)) :=
  pair hb ((h.period.sub hb).add ha)

private theorem branch (h : Small G) (hi' : Unary i) (hv : Unary v) :
    IsPolyTime fun x => (G x).emit ((G x).branch (i x) (v x)) := by
  have hp := h.pos hi' hv
  have hq := hp.add (Unary.const 1)
  exact polyAppend (line (h.lo hi') hp) (polyAppend (line hp h.period)
    (polyAppend (line (Unary.const 0) hq) (polyAppend (line hq (h.hi hi')) (polyConst []))))

private theorem window (h : Small G) (hi' : Unary i) :
    IsPolyTime fun x => (G x).emit ((G x).window (i x)) := by
  obtain ⟨hu, hv⟩ := h.edges id _ ⟨Turing.idComputableInPolyTime bitEncode⟩ hi'
  simp only [Board.window, emit_append]
  exact polyAppend (polyAppend (h.wrap (h.lo hi') (h.hi hi'))
    (polyAppend (line (Unary.const 0) (h.lo hi'))
      (polyAppend (line (h.hi hi') h.period) (polyConst []))))
    (polyAppend (h.branch hi' hu) (h.branch hi' hv))

private theorem track (h : Small G) (hv : Unary v) :
    IsPolyTime fun x => (G x).emit ((G x).track (v x)) := by
  simp only [Board.track, emit_append, emit_range]
  refine polyAppend (polyAppend (line (Unary.const 1) (h.pos (Unary.const 0) hv))
    (polyAppend (line (h.pos h.m hv) h.stop) (polyConst []))) ?_
  refine polyFlatMapRange (n := fun x => (G x).m)
    (f := fun x i => (G x).emit [port i (v x), link i (v x)]) h.m ?_
  have hp := h.lift.pos Unary.index hv.lift
  have hq := hp.add (Unary.const 1)
  exact polyAppend (line hp hq) (polyAppend
    (line hq (h.lift.pos (Unary.index.add (Unary.const 1)) hv.lift)) (polyConst []))

private theorem write (h : Small G) : IsPolyTime fun x => bitEncode (G x).target := by
  have hj : IsPolyTime fun x => (G x).emit (G x).jobs := by
    simp only [Board.jobs, emit_append, emit_range, emit_repeat]
    refine polyAppend (polyAppend (polyAppend (polyAppend
      (polyAppend (line (Unary.const 0) h.period) (polyConst [])) ?_) ?_) ?_) ?_
    · exact polyFlatMapRange (n := fun x => (G x).k) (f := fun x _ => (G x).emit [lock]) h.k
        (polyAppend (h.lift.wrap (Unary.const 1) h.lift.stop) (polyConst []))
    · exact polyFlatMapRange (n := fun x => (G x).n - (G x).k)
        (f := fun x _ => (G x).emit [pad 0 1, pad (G x).stop (G x).period]) (h.n.sub h.k)
        (polyAppend (line (Unary.const 0) (Unary.const 1))
          (polyAppend (line h.lift.stop h.lift.period) (polyConst [])))
    · exact polyFlatMapRange (n := fun x => (G x).n) (f := fun x i => (G x).emit ((G x).track i))
        h.n (h.lift.track Unary.index)
    · exact polyFlatMapRange (n := fun x => (G x).m) (f := fun x i => (G x).emit ((G x).window i))
        h.m (h.lift.window Unary.index)
  have hc : Unary fun x => (G x).colors := (h.n.add ((Unary.const 4).mul h.m)).add (Unary.const 1)
  have he (g : Board) : bitEncode g.target = delimit (encodeNat g.period) ++
      (delimit (g.emit g.jobs) ++ encodeNat g.colors) := by
    change delimit (encodeNat g.period) ++ (delimit (bitEncode (g.jobs.map
      (fun j => (g.span j).code g.period))) ++ encodeNat g.colors) = _
    rw [bitEncode_eq_flatMap, List.flatMap_map]; rfl
  simp only [he]
  exact polyPack h.period.binary (polyPack hj hc.binary)

end Small
end Board

/-! ### Reading Karp's independent-set instances -/

-- The conversion to a dense-subgraph instance checks the whole adjacency matrix and gives
-- us the increasing edge list. The graph size and budget were unary in the original input;
-- clamp them at its length and the endpoints at the graph size, even off the valid range.
private def edgeBits (x : Word) := firstFrame (afterFrame (cliqueToDensest x))

private def readBoard (x : Word) : Board :=
  let y := cliqueToDensest x
  let n := min x.length (decodeNat (firstFrame y))
  let es := edgeBits x
  let edge := fun i => frameAt (encodeNat i) es
  ⟨n, (frameMarks es).length,
    fun i => (min n (decodeNat (firstFrame (edge i))), min n (decodeNat (afterFrame (edge i)))),
    min x.length (decodeNat (firstFrame (afterFrame (afterFrame y))))⟩

private def convertGraph (x : Word) : Word :=
  if (cliqueToDensest x).isEmpty then [] else
    if decide ((readBoard x).n < (readBoard x).k) then [] else bitEncode (readBoard x).target

private theorem small : Board.Small readBoard := by
  have hy := isPolyTime_cliqueToDensest
  have hx := Unary.len (show IsPolyTime (fun x : Word => x) from ⟨Turing.idComputableInPolyTime _⟩)
  have hn := hx.clip (hy.comp polyFirstFrame)
  have he : IsPolyTime edgeBits := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hm : IsPolyTime frameMarks := polyScan _ _ _
  refine ⟨hn, Unary.len (he.comp hm), hx.clip (((hy.comp polyAfterFrame).comp polyAfterFrame).comp
    polyFirstFrame), fun u i hu hi => ?_⟩
  have hp := polyFrameAt hi.binary (hu.comp he)
  have hb : Unary fun x => (readBoard (u x)).n := hu.comp (show IsPolyTime _ from hn)
  exact ⟨hb.clip (hp.comp polyFirstFrame), hb.clip (hp.comp polyAfterFrame)⟩

private theorem polyConvert : IsPolyTime convertGraph := by
  have h := polyNatLt small.n.binary small.k.binary
  simp only [decode_encodeNat] at h
  exact polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    (polyIte h (polyConst []) small.write)

private theorem parsed {n k : ℕ} {b : Word} (hb : b.length = (pairs n).length) :
    let g := readBoard (encodeKG k n b)
    let es := edgesOfBits n b
    g.n = n ∧ g.k = k ∧ g.m = es.length ∧ ∀ i, ∀ h : i < es.length, g.e i = es[i] := by
  let es := edgesOfBits n b
  have hy : cliqueToDensest (encodeKG k n b) = delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]; rfl
  have hlen : (frameMarks (bitEncode es)).length = es.length := by
    change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  have hn : n ≤ (encodeKG k n b).length := by simp [encodeKG]; omega
  have hk : k ≤ (encodeKG k n b).length := by simp [encodeKG]
  simp only [readBoard, edgeBits, hy, firstFrame_delimit, afterFrame_delimit, decode_encodeNat,
    min_eq_right hn, min_eq_right hk, hlen, true_and]
  refine ⟨rfl, fun i hi => ?_⟩
  have hp := frameAt_decode (bitDecode_bitEncode es) (j := encodeNat i) (by rwa [decode_encodeNat])
  simp only [decode_encodeNat] at hp
  obtain ⟨ha, hc⟩ := decode_pair_fields hp
  obtain ⟨h₁, h₂⟩ := edge_increasing (List.getElem_mem hi)
  rw [show decodeNat (firstFrame (frameAt (encodeNat i) (bitEncode es))) = es[i].1
      from Option.some.inj ha,
    show decodeNat (afterFrame (frameAt (encodeNat i) (bitEncode es))) = es[i].2
      from Option.some.inj hc, min_eq_right (h₁.trans h₂).le, min_eq_right h₂.le]

private theorem independent {n k : ℕ} {b : Word} (hb : b.length = (pairs n).length) :
    (∃ s, (toGraph n b).IsNIndepSet k s) ↔ (readBoard (encodeKG k n b)).Free := by
  obtain ⟨hn, hk, hm, he⟩ := parsed (k := k) hb
  have hc := exists_natClique_iff n k (b.map not)
  simp only [toGraph_map_not hb, SimpleGraph.isNClique_compl] at hc
  rw [hc, Board.Free, hn, hk, hm]
  refine exists_congr fun S => ?_
  rw [show S ⊆ range n ↔ ∀ a ∈ S, a < n by simp [Finset.subset_iff]]
  refine and_congr_right fun _ => and_congr Iff.rfl ?_
  constructor
  · intro hs i hi
    rw [he i hi]
    have hm' := List.getElem_mem hi
    obtain ⟨huv, hv⟩ := edge_increasing hm'
    apply or_iff_not_imp_left.mpr
    intro hu hv'
    have hbad := hs _ (not_not.mp hu) _ hv' huv
    rw [adjBits_map_not hb huv.ne (huv.trans hv) hv, (mem_edges hb huv hv).mp hm'] at hbad
    contradiction
  · intro hs u hu v hv huv
    have hSn : ∀ a ∈ S, a < n := by assumption
    rw [adjBits_map_not hb huv.ne (hSn u hu) (hSn v hv), Bool.not_eq_true']
    by_contra! h
    obtain ⟨i, hi, hpair⟩ := List.mem_iff_getElem.mp
      ((mem_edges hb huv (hSn v hv)).mpr (by simpa using h))
    have hbad := hs i hi
    rw [he i hi, hpair] at hbad
    exact hbad.elim (fun hn => hn hu) (fun hn => hn hv)

private theorem convert_correct (x : Word) :
    indSetDec x = registerSufficiencyForLoopsDec (convertGraph x) := by
  have reject : registerSufficiencyForLoopsDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    rw [indSetDec, kgDec_of_decodeKG_eq_none hx]
    simp [convertGraph, cliqueToDensest, hx, reject]
  | some a =>
    obtain ⟨k, n, b⟩ := a
    rw [decodeKG_eq_some_iff] at hx
    subst x
    by_cases hb : b.length = (pairs n).length
    · have ne : (cliqueToDensest (encodeKG k n b)).isEmpty = false := by
        simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
        change (delimit (encodeNat n) ++ _).isEmpty = false
        cases encodeNat n <;> rfl
      obtain ⟨hn, hk, hm, he⟩ := parsed (k := k) hb
      rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, and_iff_right hb, convertGraph,
        ne, ite_eq_right (by decide), hn, hk]
      by_cases h : n < k
      · rw [ite_eq_left (decide_eq_true h), reject]
        refine iff_of_false ?_ (by decide)
        rintro ⟨S, hS⟩
        have := S.card_le_univ
        rw [Fintype.card_fin, hS.card_eq] at this
        omega
      · have good : (readBoard (encodeKG k n b)).Good := by
          rw [Board.Good, hn, hk, hm]
          refine ⟨le_of_not_gt h, fun i hi => ?_⟩
          rw [he i hi]
          obtain ⟨h₁, h₂⟩ := edge_increasing (List.getElem_mem hi)
          exact ⟨h₁.trans h₂, h₂⟩
        rw [ite_eq_right (by simpa using h : ¬decide (n < k) = true), Board.correct good]
        exact independent hb
    · rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true]
      simp [hb, convertGraph, cliqueToDensest, decodeKG_encodeKG, reject]

/-- **SAT reduces to REGISTER SUFFICIENCY FOR LOOPS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [PO3]; Garey, Johnson, Miller,
and Papadimitriou (1980). -/
public theorem satDec_polyManyOneRed_registerSufficiencyForLoops :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec registerSufficiencyForLoopsDec :=
  (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    ⟨convertGraph, polyConvert, convert_correct⟩

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyForLoops
