/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

/-!
# SAT reduces to DISJOINT CONNECTING PATHS

The intermediate problem is 3-COLOR on a unary edge list. The three tracks of each vertex
have one position per edge occurrence. Each occurrence and color has a terminal pair of its own.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths

open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory

private abbrev Edge := ℕ × ℕ
private abbrev Bits := List Bool

private inductive Request where
  | row (u : ℕ)
  | test (i k : ℕ)

private inductive Site where
  | src (d : Request)
  | dst (d : Request)
  | cell (u k j : ℕ)

open Request Site

private def requests (n m : ℕ) : List Request :=
  (List.range n).map row ++ (List.range m).flatMap fun i => (List.range 3).map (test i)

private def track (m u k : ℕ) : List (Site × Site) :=
  (src (row u), cell u k 0) :: (dst (row u), cell u k m) ::
    (List.range m).map fun j => (cell u k j, cell u k (j + 1))

private def block (m : ℕ) (e : ℕ → Edge) : Request → List (Site × Site)
  | row u => (List.range 3).flatMap (track m u)
  | test i k =>
    [(src (test i k), cell (e i).1 k i), (dst (test i k), cell (e i).1 k i),
     (src (test i k), cell (e i).2 k i), (dst (test i k), cell (e i).2 k i)]

private def wires (n m : ℕ) (e : ℕ → Edge) := (requests n m).flatMap (block m e)

-- The intervals of codes for different sums are disjoint.
private def index (a b : ℕ) := (a + b) * (a + b) + a

private def tag : Request → ℕ
  | row u => 2 * u
  | test i k => 2 * index i k + 1

private def label : Site → ℕ
  | src d => 3 * tag d
  | dst d => 3 * tag d + 1
  | cell u k j => 3 * index (index u k) j + 2

private def size (n m : ℕ) := 6 * (index (index (n + m) 3) m + 1)

private def terminals (d : Request) := (label (src d), label (dst d))

private def layout (n m : ℕ) (e : ℕ → Edge) : DisjointConnectingPathsInstance :=
  (size n m, (wires n m e).map (Prod.map label label), (requests n m).map terminals)

private def Valid (n m : ℕ) (e : ℕ → Edge) : Prop :=
  ∀ i < m, (e i).1 < n ∧ (e i).2 < n ∧ (e i).1 ≠ (e i).2

private def Routed (ds : List Request) (ws : List (Site × Site)) : Prop :=
  ∃ S : Request → Site → Prop,
    (∀ d ∈ ds, S d (src d) ∧ S d (dst d) ∧
      ∀ P : Site → Prop, P (src d) →
        (∀ x y, (x, y) ∈ ws → S d x → S d y → (P x ↔ P y)) → P (dst d)) ∧
    ∀ d ∈ ds, ∀ f ∈ ds, ∀ x, S d x → S f x → d = f

private theorem index_eq {a b c d : ℕ} (h : index a b = index c d) : a = c ∧ b = d := by
  unfold index at h
  have lt {x y u v : ℕ} (hxy : x + y < u + v) :
      (x + y) * (x + y) + x < (u + v) * (u + v) + u := by
    nlinarith [Nat.mul_le_mul hxy hxy]
  rcases lt_trichotomy (a + b) (c + d) with h' | h' | h'
  · exact (lt h').ne h |>.elim
  · rw [h'] at h
    omega
  · exact (lt h').ne h.symm |>.elim

private theorem tag_inj : Function.Injective tag := by
  intro a b h
  cases a <;> cases b <;> simp only [tag] at h
  · congr 1; omega
  · omega
  · omega
  · obtain ⟨rfl, rfl⟩ := index_eq (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.add_right_cancel h))
    rfl

private theorem label_inj : Function.Injective label := by
  intro a b h
  cases a <;> cases b <;> simp only [label] at h <;> try omega
  · congr 1; apply tag_inj; omega
  · congr 1; apply tag_inj; omega
  · obtain ⟨he, rfl⟩ := index_eq (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      (Nat.add_right_cancel h))
    obtain ⟨rfl, rfl⟩ := index_eq he
    rfl

private theorem row_mem {n m u : ℕ} : row u ∈ requests n m ↔ u < n := by
  simp [requests]

private theorem test_mem {n m i k : ℕ} : test i k ∈ requests n m ↔ i < m ∧ k < 3 := by
  simp [requests]

private theorem nodup_requests (n m : ℕ) : (requests n m).Nodup := by
  refine List.nodup_append'.mpr ⟨List.nodup_range.map (fun _ _ h => row.inj h),
    List.nodup_flatMap.mpr ⟨fun i _ => List.nodup_range.map (fun _ _ h => (test.inj h).2),
      List.nodup_range.imp ?_⟩, ?_⟩
  · intro i j hij x hx hy
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨l, _, he⟩ := List.mem_map.mp hy
    exact hij (test.inj he).1.symm
  · intro x hx hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    simp at hy

private theorem mem_track {m u k : ℕ} {z : Site × Site} : z ∈ track m u k ↔
    z = (src (row u), cell u k 0) ∨ z = (dst (row u), cell u k m) ∨
      ∃ j < m, (cell u k j, cell u k (j + 1)) = z := by
  simp [track]

private theorem track_nodup (m u : ℕ) : ((List.range 3).flatMap (track m u)).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun k _ => ?_, List.nodup_range.imp ?_⟩
  · have hi : Function.Injective fun j => (cell u k j, cell u k (j + 1)) := by
      intro i j hij; exact (cell.inj (Prod.mk.inj hij).1).2.2
    simp [track, List.nodup_range.map hi]
  · intro k l hkl z hk hl
    have key (i : ℕ) (h : z ∈ track m u i) : ∃ j, z.2 = cell u i j := by
      rcases mem_track.mp h with rfl | rfl | ⟨j, _, rfl⟩ <;> exact ⟨_, rfl⟩
    obtain ⟨_, h⟩ := key k hk
    obtain ⟨_, h'⟩ := key l hl
    exact hkl (cell.inj (h.symm.trans h')).2.1

private def origin : Site → Request
  | src d | dst d => d
  | cell u _ _ => row u

private theorem block_origin {m : ℕ} {e : ℕ → Edge} {z : Site × Site} {d : Request}
    (h : z ∈ block m e d) : origin z.1 = d := by
  cases d with
  | row u =>
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h
    rcases mem_track.mp hk with rfl | rfl | ⟨j, _, rfl⟩ <;> rfl
  | test i k =>
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> rfl

private theorem wires_nodup {n m : ℕ} {e : ℕ → Edge} (h : Valid n m e) :
    (wires n m e).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_, (nodup_requests n m).imp ?_⟩
  · rintro (u | ⟨i, k⟩) hd
    · exact track_nodup m u
    · simp [block, (h i (test_mem.mp hd).1).2.2]
  · intro d f hne z hx hy
    exact hne ((block_origin hx).symm.trans (block_origin hy))

private theorem index_mono {a b c d : ℕ} (ha : a ≤ c) (hb : b ≤ d) : index a b ≤ index c d :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add ha hb) (Nat.add_le_add ha hb)) ha

private theorem left_le_index (a b : ℕ) : a ≤ index a b := Nat.le_add_left _ _

private theorem terminal_bounds {n m : ℕ} {d : Request} (hd : d ∈ requests n m) :
    label (src d) < size n m ∧ label (dst d) < size n m := by
  have h₁ := left_le_index (n + m) 3
  have h₂ := left_le_index (index (n + m) 3) m
  cases d with
  | row u =>
    rw [row_mem] at hd
    simp only [label, tag, size]; omega
  | test i k =>
    rw [test_mem] at hd
    have := index_mono (show i ≤ n + m by omega) (show k ≤ 3 by omega)
    simp only [label, tag, size]; omega

private theorem cell_bound {n m u k j : ℕ} (hu : u < n) (hk : k < 3) (hj : j ≤ m) :
    label (cell u k j) < size n m := by
  have := index_mono (index_mono (show u ≤ n + m by omega) hk.le) hj
  simp only [label, size]; omega

-- Every wire points into a cell, and the only cell-to-cell wires advance one position.
private def level : Site → ℕ
  | src _ | dst _ => 0
  | cell _ _ j => j + 1

private theorem wire_bounds {n m : ℕ} {e : ℕ → Edge} (h : Valid n m e)
    {x y : Site} (hw : (x, y) ∈ wires n m e) :
    label x < size n m ∧ label y < size n m ∧ level x < level y := by
  obtain ⟨d, hd, hz⟩ := List.mem_flatMap.mp hw
  obtain ⟨hs, ht⟩ := terminal_bounds hd
  cases d with
  | row u =>
    have hu := row_mem.mp hd
    obtain ⟨k, hk, he⟩ := List.mem_flatMap.mp hz
    rw [List.mem_range] at hk
    rcases mem_track.mp he with he | he | ⟨j, hj, he⟩ <;> cases he
    · exact ⟨hs, cell_bound hu hk (Nat.zero_le m), Nat.zero_lt_succ _⟩
    · exact ⟨ht, cell_bound hu hk le_rfl, Nat.zero_lt_succ _⟩
    · exact ⟨cell_bound hu hk hj.le, cell_bound hu hk hj, Nat.lt_succ_self _⟩
  | test i k =>
    obtain ⟨hi, hk⟩ := test_mem.mp hd
    obtain ⟨ha, hb, _⟩ := h i hi
    simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with he | he | he | he <;> cases he <;>
      exact ⟨by assumption, by first | exact cell_bound ha hk hi.le | exact cell_bound hb hk hi.le,
        Nat.zero_lt_succ _⟩

private theorem valid_layout {n m : ℕ} {e : ℕ → Edge} (h : Valid n m e) :
    WellFormed (layout n m e) := by
  have hi : Function.Injective (Prod.map label label) := label_inj.prodMap label_inj
  refine ⟨⟨(wires_nodup h).map hi, ?_⟩, ?_, List.nodup_flatMap.mpr ⟨?_, ?_⟩⟩
  · intro p hp
    obtain ⟨⟨x, y⟩, hw, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hx, hy, hlt⟩ := wire_bounds h hw
    refine ⟨hx, hy, fun he => hlt.ne (congrArg level (label_inj he)), ?_⟩
    intro hr
    obtain ⟨z, hz, he⟩ := List.mem_map.mp hr
    have : z = (y, x) := hi he
    subst z
    exact hlt.not_ge (wire_bounds h hz).2.2.le
  · intro p hp
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
    exact terminal_bounds hd
  · intro p hp
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
    simp [terminals, label_inj.eq_iff]
  · change ((requests n m).map terminals).Pairwise _
    rw [List.pairwise_map]
    refine (nodup_requests n m).imp ?_
    intro d f hne x hx hy
    simp only [terminals, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> simp [label_inj.eq_iff, hne] at hy

/-! ### Paths and the cut criterion for connectivity -/

private theorem propagate {V : Type} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (P : V → Prop) (ha : P a)
    (step : ∀ x ∈ p.support, ∀ y ∈ p.support, G.Adj x y → P x → P y) : P b := by
  induction p with
  | nil => exact ha
  | cons h p ih =>
    have inc := p.support_subset_support_cons h
    exact ih (step _ (by simp) _ (inc p.start_mem_support) h ha)
      fun x hx y hy => step x (inc hx) y (inc hy)

private theorem read_adj {n m : ℕ} {e : ℕ → Edge} {a b : Fin (layout n m e).1}
    (h : (Graph (layout n m e)).Adj a b) :
    ∃ x y, label x = a.val ∧ label y = b.val ∧
      ((x, y) ∈ wires n m e ∨ (y, x) ∈ wires n m e) := by
  rcases h.2 with h | h
  · obtain ⟨⟨x, y⟩, hw, he⟩ := List.mem_map.mp h
    exact ⟨x, y, (Prod.mk.inj he).1, (Prod.mk.inj he).2, .inl hw⟩
  · obtain ⟨⟨y, x⟩, hw, he⟩ := List.mem_map.mp h
    exact ⟨x, y, (Prod.mk.inj he).2, (Prod.mk.inj he).1, .inr hw⟩

private def Inside (S : Site → Prop) (a : ℕ) := ∃ x, label x = a ∧ S x

private theorem extend_walk {i : DisjointConnectingPathsInstance} {u a b : Fin i.1}
    {S : Site → Prop} (h : (Graph i).Adj a b) (hb : Inside S b.val)
    (ha : ∃ p : (Graph i).Walk u a, ∀ v ∈ p.support, Inside S v.val) :
    ∃ p : (Graph i).Walk u b, ∀ v ∈ p.support, Inside S v.val := by
  obtain ⟨p, hp⟩ := ha
  refine ⟨p.concat h, fun v hv => ?_⟩
  simp only [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
  rcases hv with hv | rfl
  · exact hp _ hv
  · exact hb

private theorem make_path {n m : ℕ} {e : ℕ → Edge} (h : WellFormed (layout n m e))
    (d : Request) (hd : d ∈ requests n m) (S : Site → Prop) (hs : S (src d))
    (hc : ∀ P : Site → Prop, P (src d) →
      (∀ x y, (x, y) ∈ wires n m e → S x → S y → (P x ↔ P y)) → P (dst d)) :
    ∃ p : (u : Fin (size n m)) × (v : Fin (size n m)) × (Graph (layout n m e)).Walk u v,
      (p.1.val = label (src d) ∧ p.2.1.val = label (dst d) ∧ p.2.2.IsPath) ∧
      ∀ a ∈ p.2.2.support, Inside S a.val := by
  let u : Fin (size n m) := ⟨_, (terminal_bounds hd).1⟩
  let G := Graph (layout n m e)
  let P (x : Site) := ∃ v : Fin (size n m), v.val = label x ∧
    ∃ p : G.Walk u v, ∀ a ∈ p.support, Inside S a.val
  have hp : P (src d) := by
    refine ⟨u, rfl, .nil, fun a ha => ?_⟩
    obtain rfl : a = u := List.mem_singleton.mp ha
    exact ⟨_, rfl, hs⟩
  have step (x y) (hw : (x, y) ∈ wires n m e) (hx : S x) (hy : S y) : P x ↔ P y := by
    have hm : (label x, label y) ∈ (layout n m e).2.1 := List.mem_map.mpr ⟨_, hw, rfl⟩
    obtain ⟨ha, hb, hne, _⟩ := h.1.2 _ hm
    let a : Fin (size n m) := ⟨label x, ha⟩
    let b : Fin (size n m) := ⟨label y, hb⟩
    have hab : G.Adj a b := ⟨fun he => hne (congrArg Fin.val he), .inl hm⟩
    constructor
    · rintro ⟨v, hv, hvp⟩
      obtain rfl : v = a := Fin.ext hv
      exact ⟨b, rfl, extend_walk (i := layout n m e) hab ⟨_, rfl, hy⟩ hvp⟩
    · rintro ⟨v, hv, hvp⟩
      obtain rfl : v = b := Fin.ext hv
      exact ⟨a, rfl, extend_walk (i := layout n m e) hab.symm ⟨_, rfl, hx⟩ hvp⟩
  obtain ⟨v, hv, p, hp⟩ := hc P hp step
  exact ⟨⟨u, v, p.toPath.val⟩, ⟨rfl, hv, p.toPath.property⟩,
    fun a ha => hp a (p.support_toPath_subset_support ha)⟩

private theorem feasible_iff {n m : ℕ} {e : ℕ → Edge} (h : WellFormed (layout n m e)) :
    DisjointConnectingPathsFeasible (layout n m e) ↔ Routed (requests n m) (wires n m e) := by
  let i := layout n m e
  let J (j : Fin i.2.2.length) := (requests n m)[j.val]'(by
    simpa only [i, layout, List.length_map] using j.isLt)
  have mem (j) : J j ∈ requests n m := List.getElem_mem _
  have pair (j) : i.2.2.get j = terminals (J j) := by
    have hj : j.val < ((requests n m).map terminals).length := j.isLt
    change ((requests n m).map terminals)[j.val]'hj = terminals (J j)
    rw [List.getElem_map]
  have unique : Function.Injective J := by
    intro j l he
    have eq := (nodup_requests n m).get_inj_iff.mp
      (show (requests n m).get ⟨j.val, by simpa only [i, layout, List.length_map] using j.isLt⟩ =
        (requests n m).get ⟨l.val, by simpa only [i, layout, List.length_map] using l.isLt⟩ from he)
    exact Fin.ext (congrArg (fun z : Fin (requests n m).length => z.val) eq)
  constructor
  · rintro ⟨paths, hp, hd⟩
    let S (d : Request) (x : Site) := ∃ j, J j = d ∧ ∃ a ∈ (paths j).2.2.support, label x = a.val
    refine ⟨S, ?_, ?_⟩
    · intro d hd'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hd'
      let j : Fin i.2.2.length := ⟨k, by simpa only [i, layout, List.length_map]⟩
      change S (J j) _ ∧ S (J j) _ ∧ _
      obtain ⟨ha, hb, _⟩ := hp j
      rw [pair] at ha hb
      let p := (paths j).2.2
      refine ⟨⟨j, rfl, _, p.start_mem_support, ha.symm⟩,
        ⟨j, rfl, _, p.end_mem_support, hb.symm⟩, ?_⟩
      intro P hs step
      have hs' : Inside P (paths j).1.val := ⟨src (J j), ha.symm, hs⟩
      have ht : Inside P (paths j).2.1.val := by
        refine propagate p (fun a => Inside P a.val) hs' ?_
        rintro a h₁ b h₂ hab ⟨z, hz, hpz⟩
        obtain ⟨x, y, hx, hy, hw⟩ := read_adj hab
        obtain rfl := label_inj (hz.trans hx.symm)
        have hx' : S (J j) z := ⟨j, rfl, a, h₁, hx⟩
        have hy' : S (J j) y := ⟨j, rfl, b, h₂, hy⟩
        refine ⟨y, hy, ?_⟩
        rcases hw with hw | hw
        · exact (step _ _ hw hx' hy').mp hpz
        · exact (step _ _ hw hy' hx').mpr hpz
      obtain ⟨z, hz, hpz⟩ := ht
      obtain rfl := label_inj (hz.trans (show _ = label (dst (J j)) from hb))
      exact hpz
    · rintro _ _ _ _ x ⟨j, rfl, a, ha, hx⟩ ⟨l, rfl, b, hb, hy⟩
      obtain rfl : a = b := Fin.ext (hx.symm.trans hy)
      exact congrArg J (by by_contra hne; exact hd j l hne ha hb)
  · rintro ⟨S, hp, hd⟩
    choose paths hpaths using fun j => make_path h (J j) (mem j) (S (J j))
      (hp _ (mem j)).1 (hp _ (mem j)).2.2
    refine ⟨paths, fun j => ?_, ?_⟩
    · rw [pair]; exact (hpaths j).1
    · intro j l hne a ha hb
      obtain ⟨x, hx, hs⟩ := (hpaths j).2 a ha
      obtain ⟨y, hy, ht⟩ := (hpaths l).2 a hb
      obtain rfl := label_inj (hx.trans hy.symm)
      exact hne (unique (hd _ (mem j) _ (mem l) _ hs ht))

/-! ### The coloring and the disjoint regions -/

private def owner (c : ℕ → Fin 3) : Site → Request
  | src d | dst d => d
  | cell u k j => if (c u).val = k then row u else test j k

private theorem of_coloring {n m : ℕ} {e : ℕ → Edge} (c : ℕ → Fin 3)
    (hc : ∀ i < m, c (e i).1 ≠ c (e i).2) : Routed (requests n m) (wires n m e) := by
  refine ⟨fun d x => owner c x = d, ?_, fun _ _ _ _ _ hx hy => hx.symm.trans hy⟩
  intro d hd
  refine ⟨rfl, rfl, ?_⟩
  intro P hp step
  have pass (x y : Site) (hw : (x, y) ∈ block m e d) :=
    step x y (List.mem_flatMap.mpr ⟨d, hd, hw⟩)
  cases d with
  | row u =>
    have onTrack (j) : owner c (cell u (c u) j) = row u := by simp [owner]
    have wire (z) (hz : z ∈ track m u (c u)) : z ∈ block m e (row u) :=
      List.mem_flatMap.mpr ⟨_, List.mem_range.mpr (c u).isLt, hz⟩
    have along (j : ℕ) (hj : j ≤ m) : P (cell u (c u) j) := by
      induction j with
      | zero => exact (pass _ _ (wire _ (mem_track.mpr (.inl rfl))) rfl (onTrack 0)).mp hp
      | succ j ih =>
        exact (pass _ _ (wire _ (mem_track.mpr (.inr (.inr ⟨j, hj, rfl⟩))))
          (onTrack j) (onTrack (j + 1))).mp (ih (by omega))
    exact (pass _ _ (wire _ (mem_track.mpr (.inr (.inl rfl)))) rfl (onTrack m)).mpr
      (along m le_rfl)
  | test i k =>
    obtain ⟨u, hu, hne⟩ : ∃ u, (u = (e i).1 ∨ u = (e i).2) ∧ (c u).val ≠ k := by
      by_cases h : (c (e i).1).val = k
      · exact ⟨_, .inr rfl, fun h' => hc i (test_mem.mp hd).1 (Fin.ext (h.trans h'.symm))⟩
      · exact ⟨_, .inl rfl, h⟩
    have ht : owner c (cell u k i) = test i k := by simp [owner, hne]
    apply (pass _ _ _ rfl ht).mpr
    · exact (pass _ _ (by rcases hu with rfl | rfl <;> simp [block]) rfl ht).mp hp
    · rcases hu with rfl | rfl <;> simp [block]

-- A row path cannot pass through a terminal of any other request. A cut after the
-- initial segment of each track that lies in S therefore detects a complete track.
private def initial (S : Site → Prop) : Site → Prop
  | src _ => True
  | dst _ => False
  | cell u k j => ∀ l ≤ j, S (cell u k l)

private theorem to_coloring {n m : ℕ} {e : ℕ → Edge} (h : Valid n m e)
    (hr : Routed (requests n m) (wires n m e)) :
    ∃ c : ℕ → Fin 3, ∀ i < m, c (e i).1 ≠ c (e i).2 := by
  obtain ⟨S, path, disj⟩ := hr
  have pick (u : ℕ) : ∃ k : Fin 3, u < n → ∀ j ≤ m, S (row u) (cell u k j) := by
    by_cases hu : u < n
    · have hd : row u ∈ requests n m := row_mem.mpr hu
      by_contra hn
      apply (path _ hd).2.2 (initial (S (row u))) trivial
      intro x y hw hx hy
      obtain ⟨d, hd', hw⟩ := List.mem_flatMap.mp hw
      have front : x = src d → row u = d := fun he =>
        disj _ hd _ hd' _ hx (he.symm ▸ (path _ hd').1)
      have back : x = dst d → row u = d := fun he =>
        disj _ hd _ hd' _ hx (he.symm ▸ (path _ hd').2.1)
      cases d with
      | row v =>
        obtain ⟨k, hk, hz⟩ := List.mem_flatMap.mp hw
        rcases mem_track.mp hz with he | he | ⟨j, _, he⟩ <;> cases he
        · simp [initial, hy]
        · obtain rfl := row.inj (back rfl)
          exact ⟨False.elim, fun hf => hn ⟨⟨k, List.mem_range.mp hk⟩, fun _ => hf⟩⟩
        · simp only [initial]
          refine ⟨fun h l hl => ?_, fun h l hl => h l (by omega)⟩
          rcases eq_or_lt_of_le hl with rfl | hlt
          · exact hy
          · exact h l (by omega)
      | test i k =>
        simp only [block, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with he | he | he | he <;> cases he <;>
          first | cases front rfl | cases back rfl
    · exact ⟨0, fun h => (hu h).elim⟩
  choose c hc using pick
  refine ⟨c, fun i hi heq => ?_⟩
  let k := (c (e i).1).val
  have ht : test i k ∈ requests n m := test_mem.mpr ⟨hi, (c _).isLt⟩
  obtain ⟨ha, hb, _⟩ := h i hi
  have blocked (u : ℕ) (hu : u < n) (he : (c u).val = k) : ¬ S (test i k) (cell u k i) := by
    intro hs
    have hr := hc u hu i hi.le
    rw [he] at hr
    cases disj _ ht _ (row_mem.mpr hu) _ hs hr
  have hf := (path _ ht).2.2 (fun z => z = src (test i k)) rfl
  suffices dst (test i k) = src (test i k) by cases this
  apply hf
  intro x y hw _ hy
  refine ⟨fun he => ?_, fun he => ?_⟩
  · subst x
    obtain ⟨d, _, hw⟩ := List.mem_flatMap.mp hw
    have hd : test i k = d := block_origin hw
    subst d
    have choices : y = cell (e i).1 k i ∨ y = cell (e i).2 k i := by
      simpa [block] using hw
    rcases choices with rfl | rfl
    · exact (blocked _ ha rfl hy).elim
    · exact (blocked _ hb (congrArg Fin.val heq.symm) hy).elim
  · subst y
    have hlt := (wire_bounds h hw).2.2
    exact (Nat.not_lt_zero _ hlt).elim

/-! ### Reading the unary graph -/

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

private def runs := scan (fun (_ : Unit) b => ((), if b then [true, true] else [false]))
  (fun _ => []) ()

private theorem runs_split (u : ℕ) (r : Bits) :
    runs (List.replicate u true ++ false :: r) = delimit (List.replicate u true) ++ runs r := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [List.replicate_succ, List.cons_append]
    exact congrArg (fun t => true :: true :: t) ih

private def mark (second b : Bool) : Bool × Bits :=
  if b then (second, []) else (!second, if second then [false] else [])

private def marks := scan mark (fun _ => [])

private theorem marks_split (u : ℕ) (r : Bits) (q : Bool) :
    marks q (delimit (List.replicate u true) ++ r) =
      (if q then [false] else []) ++ marks (!q) r := by
  induction u with
  | zero => rfl
  | succ u ih => rw [List.replicate_succ]; exact ih

private theorem runs_edge (p : Edge) (es : List Edge) :
    runs (edgeBits (p :: es)) = delimit (List.replicate p.1 true) ++
      (delimit (List.replicate p.2 true) ++ runs (edgeBits es)) := by
  simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
    runs_split]

private theorem marks_length (es : List Edge) :
    (marks false (runs (edgeBits es))).length = es.length := by
  induction es with
  | nil => rfl
  | cons p es ih => simp [runs_edge, marks_split, ih]

private def skip := afterFrame ∘ afterFrame

private def entry (r : Bits) (i : ℕ) : Edge :=
  ((firstFrame (skip^[i] r)).length, (firstFrame (afterFrame (skip^[i] r))).length)

private theorem entry_eq (es : List Edge) (i : ℕ) (hi : i < es.length) :
    entry (runs (edgeBits es)) i = es[i] := by
  induction es generalizing i with
  | nil => simp at hi
  | cons p es ih =>
    cases i with
    | zero => simp [entry, runs_edge]
    | succ i =>
      have ht : skip (runs (edgeBits (p :: es))) = runs (edgeBits es) := by simp [skip, runs_edge]
      simp only [entry, Function.iterate_succ_apply, ht, List.getElem_cons_succ]
      exact ih i (by simpa using hi)

private theorem polyEntry {r : Bits → Bits} {i : Bits → ℕ} (hr : IsPolyTime r) (hi : PolyCount i) :
    PolyCount (fun s => (entry (r s) (i s)).1) ∧ PolyCount (fun s => (entry (r s) (i s)).2) := by
  have small (s : Bits) : (skip s).length ≤ s.length := by
    have := length_frames s
    have := length_frames (afterFrame s)
    simp only [skip, Function.comp_apply]; omega
  have h := polyCountIterate (g := skip) (polyAfterFrame.comp polyAfterFrame) small hi hr
  exact ⟨PolyCount.length (h.comp polyFirstFrame),
    PolyCount.length ((h.comp polyAfterFrame).comp polyFirstFrame)⟩

/-! ### Writing the two lists of pairs -/

private theorem polyIndex {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount (fun s => index (a s) (b s)) := ((ha.add hb).mul (ha.add hb)).add ha

private theorem polyCell {u k j : Bits → ℕ} (hu : PolyCount u) (hk : PolyCount k)
    (hj : PolyCount j) : PolyCount (fun s => label (cell (u s) (k s) (j s))) :=
  ((PolyCount.const 3).mul (polyIndex (polyIndex hu hk) hj)).add (.const 2)

private theorem polyTerminals {d : Bits → Request} (hd : PolyCount (fun s => tag (d s))) :
    PolyCount (fun s => label (src (d s))) ∧ PolyCount (fun s => label (dst (d s))) := by
  have h := (PolyCount.const 3).mul hd
  exact ⟨h, h.add (.const 1)⟩

private def emit (z : Site × Site) := delimit (bitEncode (Prod.map label label z))

private theorem polyEmit {a b : Bits → Site} (ha : PolyCount (fun s => label (a s)))
    (hb : PolyCount (fun s => label (b s))) : IsPolyTime fun s => emit (a s, b s) :=
  (polyPack ha.binary hb.binary).comp polyDelimit

private theorem polyTrack {m u k : Bits → ℕ} (hm : PolyCount m) (hu : PolyCount u)
    (hk : PolyCount k) : IsPolyTime fun s => (track (m s) (u s) (k s)).flatMap emit := by
  obtain ⟨hs, ht⟩ := polyTerminals (d := fun s => row (u s)) ((PolyCount.const 2).mul hu)
  simp only [track, List.flatMap_cons, List.flatMap_map]
  refine polyAppend (polyEmit hs (polyCell hu hk (.const 0)))
    (polyAppend (polyEmit ht (polyCell hu hk hm)) (polyFlatMapRange hm ?_))
  have hi := PolyCount.length polyFirstFrame
  have hu' : PolyCount (fun s => u (afterFrame s)) := polyAfterFrame.comp hu
  have hk' : PolyCount (fun s => k (afterFrame s)) := polyAfterFrame.comp hk
  exact polyEmit (polyCell hu' hk' hi) (polyCell hu' hk' (hi.add (.const 1)))

private theorem polyTest {r : Bits → Bits} {i k : Bits → ℕ} (hr : IsPolyTime r)
    (hi : PolyCount i) (hk : PolyCount k) : IsPolyTime fun s =>
    (block 0 (entry (r s)) (test (i s) (k s))).flatMap emit := by
  obtain ⟨hs, ht⟩ := polyTerminals (d := fun s => test (i s) (k s))
    (((PolyCount.const 2).mul (polyIndex hi hk)).add (.const 1))
  obtain ⟨ha, hb⟩ := polyEntry hr hi
  have h₁ := polyCell ha hk hi
  have h₂ := polyCell hb hk hi
  simp only [block, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact polyAppend (polyEmit hs h₁) (polyAppend (polyEmit ht h₁)
    (polyAppend (polyEmit hs h₂) (polyEmit ht h₂)))

private theorem polyRequests {n m : Bits → ℕ} (hn : PolyCount n) (hm : PolyCount m)
    (f : Bits → Request → Bits)
    (hr : IsPolyTime fun s => f (afterFrame s) (row (firstFrame s).length))
    (ht : IsPolyTime fun s => f (afterFrame (afterFrame s))
      (test (firstFrame (afterFrame s)).length (firstFrame s).length)) :
    IsPolyTime fun s => (requests (n s) (m s)).flatMap (f s) := by
  simp only [requests, List.flatMap_append, List.flatMap_assoc, List.flatMap_map]
  exact polyAppend (polyFlatMapRange hn hr)
    (polyFlatMapRange hm (polyFlatMapRange (.const 3) ht))

private theorem polyLayout {n m : Bits → ℕ} {r : Bits → Bits} (hn : PolyCount n)
    (hm : PolyCount m) (hr : IsPolyTime r) :
    IsPolyTime fun s => bitEncode (layout (n s) (m s) (entry (r s))) := by
  have hi := PolyCount.length polyFirstFrame
  have hj := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have hs : PolyCount (fun s => size (n s) (m s)) := (PolyCount.const 6).mul
    ((polyIndex (polyIndex (hn.add hm) (.const 3)) hm).add (.const 1))
  have hp : IsPolyTime fun s => bitEncode ((requests (n s) (m s)).map terminals) := by
    simp only [bitEncode_eq_flatMap, List.flatMap_map]
    refine polyRequests hn hm (fun _ d => delimit (bitEncode (terminals d))) ?_ ?_
    · obtain ⟨ha, hb⟩ := polyTerminals (d := fun s => row (firstFrame s).length)
        ((PolyCount.const 2).mul hi)
      exact (polyPack ha.binary hb.binary).comp polyDelimit
    · obtain ⟨ha, hb⟩ := polyTerminals
        (d := fun s => test (firstFrame (afterFrame s)).length (firstFrame s).length)
        (((PolyCount.const 2).mul (polyIndex hj hi)).add (.const 1))
      exact (polyPack ha.binary hb.binary).comp polyDelimit
  have hw : IsPolyTime fun s => bitEncode ((wires (n s) (m s) (entry (r s))).map
      (Prod.map label label)) := by
    simp only [bitEncode_eq_flatMap, List.flatMap_map, wires, List.flatMap_assoc]
    refine polyRequests hn hm (fun s d => (block (m s) (entry (r s)) d).flatMap emit) ?_ ?_
    · simp only [block, List.flatMap_assoc]
      have hm' : PolyCount (fun s => m (afterFrame (afterFrame s))) :=
        (polyAfterFrame.comp polyAfterFrame).comp hm
      exact polyFlatMapRange (.const 3) (polyTrack hm' hj hi)
    · exact polyTest ((polyAfterFrame.comp polyAfterFrame).comp hr) hj hi
  exact polyPack hs.binary (polyPack hw hp)

private theorem convert_graph : ∃ f : Bits → Bits, IsPolyTime f ∧
    ∀ n (es : List Edge), ∃ e : ℕ → Edge, (∀ i (hi : i < es.length), e i = es[i]) ∧
      f (encodeE n es) = bitEncode (layout n es.length e) := by
  have h : IsPolyTime runs := polyScan _ _ _
  have hr := h.comp polyAfterFrame
  have hm : IsPolyTime (marks false) := polyScan _ _ _
  refine ⟨_, polyLayout (PolyCount.length (h.comp polyFirstFrame))
    (PolyCount.length (hr.comp hm)) hr, fun n es => ⟨_, entry_eq es, ?_⟩⟩
  simp only [Function.comp_apply, encodeE_eq, runs_split, firstFrame_delimit, afterFrame_delimit,
    List.length_replicate, marks_length]

/-- **SAT reduces to DISJOINT CONNECTING PATHS.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND40]; Karp (1975); Lynch
(1975). -/
public theorem satDec_polyManyOneRed_disjointConnectingPaths :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec disjointConnectingPathsDec := by
  classical
  obtain ⟨f, hf, hconv⟩ := convert_graph
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  obtain ⟨e, hget, hf'⟩ := hconv n es
  have hv : Valid n es.length e := fun i hi => by rw [hget i hi]; exact hb _ (List.getElem_mem hi)
  have hr : ∀ a ∈ es, a.1 < n ∧ a.2 < n := fun a ha => ⟨(hb a ha).1, (hb a ha).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, hf', Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [disjointConnectingPathsDec, bitDecode_bitEncode, decide_eq_true_eq, valid_layout hv,
    true_and, feasible_iff (valid_layout hv)]
  constructor
  · rintro ⟨c, hc⟩
    exact of_coloring c fun i hi => by rw [hget i hi]; exact hc _ (List.getElem_mem hi)
  · intro h
    obtain ⟨c, hc⟩ := to_coloring hv h
    refine ⟨c, fun a ha => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    simpa only [hget i hi] using hc i hi

end MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths
