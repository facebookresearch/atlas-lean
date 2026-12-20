/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFreeDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to 3-colorability of triangle-free graphs without an induced five-leaf star

Use `GraphColoring.Hardness.reduceCol_range` to start with a loop-free edge list. Make a
square array of cells, with a row per vertex and a column per possible neighbor (padded to the
input length). Each cell has two terminals on the row and a port. All three must get the same
color. Consecutive cells share a terminal, so a row carries one color. For each source edge
`uv`, join the ports at `(u, v)` and `(v, u)` once, even for repeated or reversed entries.

The table and construction below are derived here. A projection to fifteen labels bounds the
degree: the neighbors of each vertex have distinct labels, with at most four possible labels.
Edges within a row project to a triangle-free graph; edges between rows form a matching.
The reduction writes the edge list with two polynomial-time loops. For a unary graph encoding
of length `n`, a vertex name uses two framed coordinates of at most `2 * n + 1` bits each and
a tag of at most 15 bits. The vertex count `2 ^ (4 * n + 17)` therefore suffices and itself
takes only `4 * n + 18` bits. Unused names represent isolated vertices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFree

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding FrameMap FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyLengthLe polySize polyDecode polyEncode)

/-! ### The cell -/

private abbrev Pin := Fin 15
private abbrev Color := Fin 3
private abbrev Vertex := ℕ × ℕ × Pin

-- Label 7 is the port. The two terminals both have label 14: the edges from 0 and 1
-- end at the current column, those from 10 and 11 at the next one.
private def pattern : List (Pin × Pin) :=
  [(7, 10), (10, 5), (5, 6), (6, 11), (7, 11), (11, 9), (5, 9), (10, 12), (6, 12),
   (9, 2), (12, 2), (9, 8), (12, 8), (8, 4), (6, 4), (2, 1), (4, 1), (8, 13), (1, 13),
   (5, 13), (2, 3), (4, 3), (13, 3), (3, 0), (7, 0), (0, 14), (1, 14), (10, 14), (11, 14)]

private def hop (p q : Pin) : ℕ := if q = 14 ∧ 10 ≤ p then 1 else 0

-- Branch in the order 7,10,5,6,11,9,12,2,8,4,1,13,3,0,left,right. Test each edge
-- as soon as its second endpoint is colored. Split the decision procedure halfway through.
private def Finish (a b c d e f g h : Color) : Prop :=
  ∀ i : Color, f ≠ i ∧ g ≠ i → ∀ j : Color, i ≠ j ∧ d ≠ j → ∀ k : Color, h ≠ k ∧ j ≠ k →
  ∀ l : Color, i ≠ l ∧ k ≠ l ∧ c ≠ l → ∀ m : Color, h ≠ m ∧ j ≠ m ∧ l ≠ m →
  ∀ n : Color, m ≠ n ∧ a ≠ n → ∀ x : Color, n ≠ x ∧ k ≠ x →
  ∀ y : Color, b ≠ y ∧ e ≠ y → x = a ∧ y = a

private instance instDecidableFinish (a b c d e f g h : Color) :
    Decidable (Finish a b c d e f g h) := by unfold Finish; infer_instance

private theorem force : ∀ a b : Color, a ≠ b →
    ∀ c : Color, b ≠ c → ∀ d : Color, c ≠ d → ∀ e : Color, d ≠ e ∧ a ≠ e →
    ∀ f : Color, e ≠ f ∧ c ≠ f → ∀ g : Color, b ≠ g ∧ d ≠ g →
    ∀ h : Color, f ≠ h ∧ g ≠ h → Finish a b c d e f g h := by decide +kernel

-- `near` lists the within-row neighbors after projecting away both coordinates. `table`
-- checks every edge against the list, including disjointness of the two neighborhoods.
private def near : Pin → List Pin :=
  ![[3, 14, 7], [2, 4, 13, 14], [9, 3, 12, 1], [0, 2, 4, 13], [8, 1, 3, 6],
    [9, 10, 13, 6], [4, 11, 12, 5], [0, 10, 11], [9, 13, 4, 12], [8, 2, 11, 5],
    [14, 12, 5, 7], [9, 14, 6, 7], [8, 2, 10, 6], [8, 1, 3, 5], [0, 1, 10, 11]]

-- Add each source color modulo three to this fixed coloring of its row. The ports all
-- receive the same offset, so two linked ports have distinct colors.
private def paint : Pin → Color := ![0, 1, 0, 1, 0, 0, 1, 2, 1, 2, 1, 0, 2, 2, 2]

private theorem table : ∀ e ∈ pattern, e.1 ≠ e.2 ∧ (e.2, e.1) ∉ pattern ∧
    e.2 ∈ near e.1 ∧ e.1 ∈ near e.2 ∧ (∀ q ∈ near e.1, q ∉ near e.2) ∧
    paint e.1 ≠ paint e.2 := by decide +kernel

private theorem pattern_unique : pattern.Nodup ∧ (7, 7) ∉ pattern := by decide +kernel

private theorem near_length : ∀ p : Pin, (near p).length + (if p = 7 then 1 else 0) ≤ 4 := by
  decide

/-! ### Edges on triples -/

private def wire (u v : ℕ) (e : Pin × Pin) : Vertex × Vertex :=
  ((u, v, e.1), (u, v + hop e.1 e.2, e.2))

private def cell (A : ℕ → ℕ → Bool) (u v : ℕ) : List (Vertex × Vertex) :=
  pattern.map (wire u v) ++ (if A u v then [((u, v, 7), (v, u, 7))] else [])

private def net (A : ℕ → ℕ → Bool) (n : ℕ) : List (Vertex × Vertex) :=
  (List.range n ×ˢ List.range n).flatMap fun z => cell A z.1 z.2

private theorem in_net {A : ℕ → ℕ → Bool} {n : ℕ} {e : Vertex × Vertex} :
    e ∈ net A n ↔ ∃ u < n, ∃ v < n, e ∈ cell A u v := by
  simp only [net, List.mem_flatMap, Prod.exists, List.mem_product, List.mem_range]
  grind

private theorem cell_nodup (A : ℕ → ℕ → Bool) (u v : ℕ) : (cell A u v).Nodup := by
  have hw : (pattern.map (wire u v)).Nodup := pattern_unique.1.map (by
    intro a b h
    exact Prod.ext (congrArg (fun e => e.1.2.2) h) (congrArg (fun e => e.2.2.2) h))
  unfold cell
  split
  · rw [List.nodup_append]
    refine ⟨hw, by simp, ?_⟩
    intro e he d hd h
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
    rw [List.mem_singleton] at hd
    have h' := congrArg (fun z : Vertex × Vertex => (z.1.2.2, z.2.2.2)) (h.trans hd)
    exact pattern_unique.2 ((show p = (7, 7) from h') ▸ hp)
  · simpa using hw

private theorem net_nodup (A : ℕ → ℕ → Bool) (n : ℕ) : (net A n).Nodup := by
  have src : ∀ z : ℕ × ℕ, ∀ e ∈ cell A z.1 z.2, (e.1.1, e.1.2.1) = z := by
    intro z e he
    rw [cell, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
      rfl
    · split at he <;> simp at he
      subst e; rfl
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ => cell_nodup .., ?_⟩
  apply (List.nodup_range.product List.nodup_range).pairwise_of_forall_ne
  intro z _ w _ h e he hd
  exact h ((src z e he).symm.trans (src w e hd))

-- A directed edge is either a wire or a link between ports in increasing row order.
private def Arc (x y : Vertex) : Prop :=
  ((x.2.2, y.2.2) ∈ pattern ∧ x.1 = y.1 ∧ y.2.1 = x.2.1 + hop x.2.2 y.2.2) ∨
    (x.2.2 = 7 ∧ y.2.2 = 7 ∧ x.1 < y.1 ∧ x.1 = y.2.1 ∧ y.1 = x.2.1)

private theorem net_arc {A : ℕ → ℕ → Bool} {n : ℕ} (ho : ∀ u v, A u v → u < v)
    {x y : Vertex} (h : (x, y) ∈ net A n) :
    Arc x y ∧ x.1 < n ∧ x.2.1 ≤ n ∧ y.1 < n ∧ y.2.1 ≤ n := by
  obtain ⟨u, hu, v, hv, he⟩ := in_net.mp h
  rw [cell, List.mem_append] at he
  rcases he with he | he
  · obtain ⟨⟨p, q⟩, hp, he⟩ := List.mem_map.mp he
    simp only [wire, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨Or.inl ⟨hp, rfl, rfl⟩, hu, hv.le, hu, ?_⟩
    dsimp only [hop]; split <;> omega
  · split at he
    · rename_i ha
      simp only [List.mem_singleton, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨Or.inr ⟨rfl, rfl, ho u v ha, rfl, rfl⟩, hu, hv.le, hv, hu.le⟩
    · simp at he

private theorem Arc.asymm {x y : Vertex} (h : Arc x y) : ¬ Arc y x := by
  rintro (h' | h') <;> rcases h with h | h
  · exact (table _ h.1).2.1 h'.1
  · exact h.2.2.1.ne h'.2.1.symm
  · exact h'.2.2.1.ne h.2.1.symm
  · exact (not_lt_of_ge h.2.2.1.le) h'.2.2.1

private def Linked (x y : Vertex) : Prop := Arc x y ∨ Arc y x

private theorem Linked.info {x y : Vertex} (h : Linked x y) :
    (x.1 = y.1 ∧ x.2.2 ≠ y.2.2 ∧ y.2.2 ∈ near x.2.2 ∧ x.2.2 ∈ near y.2.2 ∧
      ∀ p ∈ near x.2.2, p ∉ near y.2.2) ∨
    (x.1 ≠ y.1 ∧ x.2.2 = 7 ∧ y.2.2 = 7 ∧ x.1 = y.2.1 ∧ y.1 = x.2.1) := by
  rcases h with (⟨he, hr, -⟩ | ⟨a, b, c, d, e⟩) | (⟨he, hr, -⟩ | ⟨a, b, c, d, e⟩)
  · obtain ⟨hne, -, h₁, h₂, h₃, -⟩ := table _ he
    exact Or.inl ⟨hr, hne, h₁, h₂, h₃⟩
  · exact Or.inr ⟨c.ne, a, b, d, e⟩
  · obtain ⟨hne, -, h₁, h₂, h₃, -⟩ := table _ he
    exact Or.inl ⟨hr.symm, hne.symm, h₂, h₁, fun p hp hq => h₃ p hq hp⟩
  · exact Or.inr ⟨c.ne', b, a, e, d⟩

private theorem Linked.unique {x y z : Vertex} (h : Linked x y) (k : Linked x z)
    (hp : y.2.2 = z.2.2) : y = z := by
  have diag := pattern_unique.2
  have rev : (x.2.2, y.2.2) ∈ pattern → (y.2.2, x.2.2) ∉ pattern :=
    fun hxy => (table _ hxy).2.1
  simp only [Prod.ext_iff]
  grind only [Linked, Arc]

private theorem no_triangle {x y z : Vertex} (h : Linked x y) (k : Linked x z)
    (l : Linked y z) : False := by
  rcases h.info with a | a <;> rcases k.info with b | b <;> rcases l.info with c | c
  · exact a.2.2.2.2 _ b.2.2.1 c.2.2.1
  all_goals grind

/-! ### Numbering the graph and excluding the two forbidden subgraphs -/

private def zeros (n : ℕ) : Bits := List.replicate n false

private def label (x : Vertex) : Bits :=
  delimit (zeros x.1) ++ (delimit (zeros x.2.1) ++ (zeros x.2.2.val ++ [true]))

private def code (x : Vertex) := TM2Recursive.bitsVal (label x)

private theorem encode_code (x : Vertex) : bitEncode (code x) = label x :=
  EmitSS.encodeNat_bitsVal _ (by simp [label])

private theorem inj : Function.Injective code := by
  intro x y h
  have e := congrArg bitEncode h
  rw [encode_code, encode_code, label, label] at e
  have h₁ := congrArg (fun s => (firstFrame s).length) e
  have h₂ := congrArg (fun s => (firstFrame (afterFrame s)).length) e
  have h₃ := congrArg (fun s => (afterFrame (afterFrame s)).length) e
  simp only [firstFrame_delimit, afterFrame_delimit, zeros, List.length_replicate,
    List.length_append, Nat.add_right_cancel_iff] at h₁ h₂ h₃
  exact Prod.ext h₁ (Prod.ext h₂ (Fin.ext h₃))

private theorem code_lt {x : Vertex} {n : ℕ} (hu : x.1 < n) (hv : x.2.1 ≤ n) :
    code x < 2 ^ (4 * n + 17) := by
  rw [← Nat.size_le, ← BinaryNatEncoding.length_bitEncode, encode_code]
  simp only [label, zeros, List.length_append, length_delimit, List.length_replicate,
    List.length_cons, List.length_nil]
  omega

private def target (A : ℕ → ℕ → Bool) (n : ℕ) : GraphColoring.GraphColoringInstance :=
  (2 ^ (4 * n + 17), (net A n).map (Prod.map code code), 3)

private theorem wf {A : ℕ → ℕ → Bool} (n : ℕ) (ho : ∀ u v, A u v → u < v) :
    WellFormed (target A n) := by
  let G := GraphColoring.Graph (target A n)
  let read (a : Fin (target A n).1) := Function.invFun code a.val
  have left := Function.leftInverse_invFun inj
  have link : ∀ a b, G.Adj a b → Linked (read a) (read b) ∧ code (read b) = b.val := by
    intro a b h
    change a ≠ b ∧ ((a.val, b.val) ∈ (net A n).map (Prod.map code code) ∨
      (b.val, a.val) ∈ (net A n).map (Prod.map code code)) at h
    unfold read
    rcases h.2 with hab | hab <;> obtain ⟨⟨x, y⟩, he, e⟩ := List.mem_map.mp hab <;>
      simp only [Prod.map_apply, Prod.mk.injEq] at e <;> rw [← e.1, ← e.2, left x, left y]
    · exact ⟨Or.inl (net_arc ho he).1, rfl⟩
    · exact ⟨Or.inr (net_arc ho he).1, rfl⟩
  have hinj : Function.Injective (Prod.map code code) := Prod.map_injective.mpr ⟨inj, inj⟩
  refine ⟨⟨(net_nodup A n).map hinj, ?_⟩, rfl, ?_, ?_⟩
  · intro e he
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp he
    obtain ⟨h, hx, hx', hy, hy'⟩ := net_arc ho hxy
    refine ⟨code_lt hx hx', code_lt hy hy', fun h' => ?_, fun hr => ?_⟩
    · have : x = y := inj h'
      subst y
      exact h.asymm h
    · obtain ⟨⟨w, z⟩, hwz, eq⟩ := List.mem_map.mp hr
      have e : (w, z) = (y, x) := hinj eq
      rw [e] at hwz
      exact h.asymm (net_arc ho hwz).1
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    exact no_triangle (link a b hab).1 (link a c hac).1 (link b c hbc).1
  · rintro ⟨f⟩
    let p := (read (f 0)).2.2
    let pins := near p ++ (if p = 7 then [7] else [])
    have bound : pins.toFinset.card ≤ 4 := by
      apply (List.toFinset_card_le _).trans
      simpa [pins, apply_ite List.length] using near_length p
    let leaf (i : Fin 5) := read (f i.succ)
    have hl (i : Fin 5) : Linked (read (f 0)) (leaf i) ∧ code (leaf i) = (f i.succ).val :=
      link _ _ (f.map_adj_iff.mpr (SimpleGraph.starGraph_adj_center_iff.mpr i.succ_ne_zero.symm))
    have hcard : (Finset.univ : Finset (Fin 5)).card ≤ pins.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun i => (leaf i).2.2)
      · intro i _
        apply List.mem_toFinset.mpr
        rcases (hl i).1.info with h | h
        · exact List.mem_append_left _ h.2.2.1
        · exact List.mem_append_right _ (by simp [p, h.2.1, h.2.2.1])
      · intro i _ j _ hij
        have e := (hl i).1.unique (hl j).1 hij
        exact Fin.succ_injective _ (f.injective (Fin.ext
          ((hl i).2.symm.trans ((congrArg code e).trans (hl j).2))))
    have := hcard.trans bound
    simp at this

/-! ### Colorings -/

private theorem terminals (g : Vertex → Color) (u v : ℕ)
    (h : ∀ e ∈ pattern, g (wire u v e).1 ≠ g (wire u v e).2) :
    g (u, v, 14) = g (u, v, 7) ∧ g (u, v + 1, 14) = g (u, v, 7) := by
  simp only [pattern, List.forall_mem_cons] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈,
    h₁₉, h₂₀, h₂₁, h₂₂, h₂₃, h₂₄, h₂₅, h₂₆, h₂₇, h₂₈, h₂₉, -⟩ := h
  exact force _ _ h₁ _ h₂ _ h₃ _ ⟨h₄, h₅⟩ _ ⟨h₆, h₇⟩ _ ⟨h₈, h₉⟩ _ ⟨h₁₀, h₁₁⟩ _ ⟨h₁₂, h₁₃⟩
    _ ⟨h₁₄, h₁₅⟩ _ ⟨h₁₆, h₁₇⟩ _ ⟨h₁₈, h₁₉, h₂₀⟩ _ ⟨h₂₁, h₂₂, h₂₃⟩ _ ⟨h₂₄, h₂₅⟩
    _ ⟨h₂₆, h₂₇⟩ _ ⟨h₂₈, h₂₉⟩

private theorem pull {A : ℕ → ℕ → Bool} {n : ℕ} (g : Vertex → Color)
    (hg : ∀ e ∈ net A n, g e.1 ≠ g e.2) {u v : ℕ} (hu : u < n) (hv : v < n) (ha : A u v) :
    g (u, 0, 14) ≠ g (v, 0, 14) := by
  have row (i j : ℕ) (hi : i < n) (hj : j < n) : g (i, 0, 14) = g (i, j, 7) := by
    have t (k : ℕ) (hk : k < n) := terminals g i k fun e he =>
      hg _ (in_net.mpr ⟨i, hi, k, hk, List.mem_append_left _ (List.mem_map_of_mem he)⟩)
    induction j with
    | zero => exact (t 0 hj).1
    | succ j ih =>
      have hj' : j < n := by omega
      exact (ih hj').trans ((t j hj').2.symm.trans (t _ hj).1)
  rw [row u v hu hv, row v u hv hu]
  exact hg ((u, v, 7), (v, u, 7)) (in_net.mpr ⟨u, hu, v, hv, by simp [cell, ha]⟩)

private theorem feasible {A : ℕ → ℕ → Bool} {n m : ℕ} {es : List (ℕ × ℕ)} (hm : m ≤ n)
    (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2)
    (ha : ∀ u v, A u v ↔ u < v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es)) :
    threeColorabilityK15TriangleFreeDec (bitEncode (target A n)) = col3Dec (encodeE m es) := by
  have hw := wf n (fun u v h => ((ha u v).mp h).1)
  have ht : ∀ e ∈ (target A n).2.1, e.1 < (target A n).1 ∧ e.2 < (target A n).1 ∧ e.1 ≠ e.2 :=
    fun e he => by obtain ⟨a, b, c, -⟩ := hw.1.2 e he; exact ⟨a, b, c⟩
  apply Bool.eq_iff_iff.mpr
  have hb' : ∀ e ∈ es, e.1 < m ∧ e.2 < m := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [col3Dec_encodeE_eq_true, and_iff_right hb']
  simp only [threeColorabilityK15TriangleFreeDec, bitDecode_bitEncode, decide_eq_true_eq,
    hw, true_and]
  change (edgeGraph (target A n).1 (target A n).2.1).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper ht, colorable_iff_exists_colProper hb]
  constructor
  · rintro ⟨c, hc⟩
    let g := c ∘ code
    have hg : ∀ e ∈ net A n, g e.1 ≠ g e.2 := fun e he =>
      hc (Prod.map code code e) (List.mem_map_of_mem he)
    refine ⟨fun u => g (u, 0, 14), ?_⟩
    rintro ⟨u, v⟩ he
    obtain ⟨hu, hv, hne⟩ := hb (u, v) he
    rcases lt_or_gt_of_ne hne with h | h
    · exact pull g hg (hu.trans_le hm) (hv.trans_le hm) ((ha u v).mpr ⟨h, Or.inl he⟩)
    · exact (pull g hg (hv.trans_le hm) (hu.trans_le hm) ((ha v u).mpr ⟨h, Or.inr he⟩)).symm
  · rintro ⟨c, hc⟩
    let g (x : Vertex) := c x.1 + paint x.2.2
    refine ⟨Function.extend code g (fun _ => 0), fun e he => ?_⟩
    obtain ⟨⟨x, y⟩, h, rfl⟩ := List.mem_map.mp he
    simp only [Prod.map_apply, inj.extend_apply]
    obtain ⟨u, -, v, -, h⟩ := in_net.mp h
    rw [cell, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨p, hp, h⟩ := List.mem_map.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact fun eq => (table p hp).2.2.2.2.2 (add_left_cancel eq)
    · split at h
      · rename_i huv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        have hne : c u ≠ c v := by
          rcases ((ha u v).mp huv).2 with h | h
          · exact hc (u, v) h
          · exact (hc (v, u) h).symm
        exact fun eq => hne (add_right_cancel eq)
      · simp at h

/-! ### A polynomial-time loop for concatenating variable-length outputs

The state stores the remaining unary counter `w`, input `x`, padding and accumulated output.
If `q` bounds the length of the loop body on a packed counter and input of length `m`, then
`m * q(m)` padding bits release enough space to prepend one output as the counter decreases.
The length guard also handles arbitrary states, as required by `IsPolyTime.iterate`.
-/

private def state (q : Polynomial ℕ) (x w acc : Bits) : Bits :=
  let m := (delimit w ++ x).length
  delimit w ++ (delimit x ++ (delimit (zeros (m * q.eval m)) ++ acc))

private def advance (q : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let x := firstFrame (afterFrame s)
  let t := (firstFrame s).tail
  state q x t (f x t.length ++ afterFrame (afterFrame (afterFrame s)))

private def step (q : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s else
    if decide ((advance q f s).length ≤ s.length) then advance q f s else s

private theorem polyState (q : Polynomial ℕ) {x w acc : Bits → Bits}
    (hx : IsPolyTime x) (hw : IsPolyTime w) (ha : IsPolyTime acc) :
    IsPolyTime (fun s => state q (x s) (w s) (acc s)) := by
  have hp := (polyPack hw hx).comp (polySize (Polynomial.X * q))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_X] at hp
  exact polyPack hw (polyPack hx (polyPack hp ha))

private theorem polyStep (q : Polynomial ℕ) {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime (step q f) := by
  have hi : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have ht := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have h := (polyPack ht hx).comp hf
  simp only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] at h
  have ha : IsPolyTime (advance q f) := polyState q hx ht
    (polyAppend h ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame))
  exact polyIte (polyFirstFrame.comp polyIsEmpty) hi
    (polyIte ((polyPair hi ha).comp polyLengthLe) ha hi)

private theorem runRange {q : Polynomial ℕ} {f : Bits → ℕ → Bits}
    (hb : ∀ s, (f (afterFrame s) (firstFrame s).length).length ≤ q.eval s.length)
    (x w acc : Bits) (k : ℕ) (hk : w.length ≤ k) :
    (step q f)^[k] (state q x w acc) =
      state q x [] ((List.range w.length).flatMap (f x) ++ acc) := by
  induction w generalizing k acc with
  | nil =>
    simp only [List.length_nil, List.range_zero, List.flatMap_nil, List.nil_append]
    exact Function.iterate_fixed (by simp [step, state]) k
  | cons b w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      let m := (delimit w ++ x).length
      have h := hb (delimit w ++ x)
      simp only [afterFrame_delimit, firstFrame_delimit] at h
      have hpad : m * q.eval m + (f x w.length).length ≤ (m + 2) * q.eval (m + 2) := by
        apply le_trans _ (Nat.mul_le_mul_left (m + 2)
          (TM2Composition.eval_mono q (Nat.le_add_right m 2)))
        rw [Nat.add_mul, Nat.two_mul]
        change (f x w.length).length ≤ q.eval m at h
        omega
      have hm : (delimit (b :: w) ++ x).length = m + 2 := by
        simp only [m, List.length_append, length_delimit, List.length_cons]; omega
      have hle : (state q x w (f x w.length ++ acc)).length ≤ (state q x (b :: w) acc).length := by
        unfold state
        dsimp only
        rw [hm]
        change (delimit w ++ (delimit x ++ (delimit (zeros (m * q.eval m)) ++
          (f x w.length ++ acc)))).length ≤ _
        simp only [List.length_append, length_delimit, zeros, List.length_replicate,
          List.length_cons]
        omega
      have hs : step q f (state q x (b :: w) acc) = state q x w (f x w.length ++ acc) := by
        have he : advance q f (state q x (b :: w) acc) = state q x w (f x w.length ++ acc) := by
          simp [advance, state]
        have hem : (firstFrame (state q x (b :: w) acc)).isEmpty = false := by simp [state]
        simp only [step, hem, Bool.false_eq_true, ↓reduceIte, he, decide_eq_true_eq, hle]
      rw [Function.iterate_succ_apply, hs, ih _ _ (by simpa using hk)]
      simp [List.range_succ]

private theorem polyRange {n : Bits → Bits} {f : Bits → ℕ → Bits} (hn : IsPolyTime n)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (n x).length).flatMap (f x) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  have h := IsPolyTime.iterate (polyStep q hf) 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    simp only [step, decide_eq_true_eq]
    split_ifs <;> omega)
  have hi : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have hr := ((polyState q hi hn (polyConst [])).comp h).comp
    ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)
  convert hr using 1
  funext x
  simp only [Function.comp_apply]
  rw [runRange hq _ _ _ _ (by simp [length_bitEncode_bits, state]; omega)]
  simp [state]

/-! ### Testing edges in the unary source encoding -/

-- Skip the vertex count, then turn each pair of unary fields into one framed pair of words.
private def parse : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [])
  | none, false => (some false, [])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def pairCode (u v : ℕ) := delimit (zeros u) ++ zeros v

private theorem parse_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    scan parse (fun _ => []) none (encodeE n es) =
      ((es.map fun e => pairCode e.1 e.2).map delimit).flatten := by
  let read := scan parse (fun _ => [])
  have skip (m : ℕ) (xs : Bits) : read none (List.replicate m true ++ false :: xs) =
      read (some false) xs := by
    induction m with
    | zero => rfl
    | succ m ih => simpa [read, List.replicate_succ, scan, parse] using ih
  have first (u : ℕ) (xs : Bits) : read (some false) (List.replicate u true ++ false :: xs) =
      (delimit (zeros u)).flatMap (fun b => [true, b]) ++ read (some true) xs := by
    induction u with
    | zero => rfl
    | succ u ih => simpa [read, zeros, List.replicate_succ, scan, parse, delimit] using ih
  have last (v : ℕ) (xs : Bits) : read (some true) (List.replicate v true ++ false :: xs) =
      delimit (zeros v) ++ read (some false) xs := by
    induction v with
    | zero => rfl
    | succ v ih => simpa [read, zeros, List.replicate_succ, scan, parse, delimit] using ih
  change read none (encodeE n es) = _
  rw [encodeE, skip]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
      List.map_cons, List.flatten_cons, first, last, ih, pairCode, FrameMap.delimit_append]

private def samePair (c b : Bits) :=
  decide ((firstFrame c).length = (firstFrame b).length) &&
    decide ((afterFrame c).length = (afterFrame b).length)

private def hit (x : Bits) (u v : ℕ) :=
  anyF samePair (pairCode u v) (scan parse (fun _ => []) none x)

private def test (x : Bits) (u v : ℕ) := decide (u < v) && (hit x u v || hit x v u)

private theorem test_graph (n : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) :
    test (encodeE n es) u v ↔ u < v ∧ ((u, v) ∈ es ∨ (v, u) ∈ es) := by
  have h (i j : ℕ) : hit (encodeE n es) i j ↔ (i, j) ∈ es := by
    simp only [hit, parse_graph, anyF, undelimitBlocks_flatten_delimit, List.any_eq_true,
      List.mem_map, samePair, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨⟨a, b⟩, he, rfl⟩, h₁, h₂⟩
      simp only [pairCode, firstFrame_delimit, afterFrame_delimit, zeros, List.length_replicate]
        at h₁ h₂
      rwa [h₁, h₂]
    · exact fun he => ⟨_, ⟨(i, j), he, rfl⟩, rfl, rfl⟩
  simp only [test, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, h]

private theorem polyZeros {x : Bits → Bits} (hx : IsPolyTime x) :
    IsPolyTime fun s => zeros (x s).length := by
  simpa only [zeros, Function.comp_def, Polynomial.eval_X] using hx.comp (polySize Polynomial.X)

private theorem polyEqLen {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
    IsPolyTime fun s => decide ((x s).length = (y s).length) := by
  convert IsPolyTime.combine Bool.and ((polyPair hy hx).comp polyLengthLe)
    ((polyPair hx hy).comp polyLengthLe) using 1
  funext s
  apply Bool.eq_iff_iff.mpr
  simp [le_antisymm_iff]

private theorem polyHit {x u v : Bits → Bits} (hx : IsPolyTime x) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => hit (x s) (u s).length (v s).length := by
  apply polyAnyF (P := samePair) _ (polyPack (polyZeros hu) (polyZeros hv))
    (hx.comp (polyScan parse (fun _ => []) none))
  exact IsPolyTime.combine Bool.and
    (polyEqLen (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyEqLen (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

private theorem polyTest {x u v : Bits → Bits} (hx : IsPolyTime x) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s => test (x s) (u s).length (v s).length := by
  have hlt : IsPolyTime fun s => decide ((u s).length < (v s).length) := by
    convert polyNotB ((polyPair hu hv).comp polyLengthLe) using 1
    funext s
    apply Bool.eq_iff_iff.mpr
    simp
  exact IsPolyTime.combine Bool.and hlt
    (IsPolyTime.combine Bool.or (polyHit hx hu hv) (polyHit hx hv hu))

/-! ### Writing the canonical output -/

private def emit (e : Vertex × Vertex) := delimit (delimit (label e.1) ++ label e.2)

private theorem polyLabel {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (p : Pin) (d : ℕ) :
    IsPolyTime fun s => label ((u s).length, (v s).length + d, p) := by
  have h : IsPolyTime fun s => zeros ((v s).length + d) := by
    simpa only [zeros, List.replicate_append_replicate] using
      polyAppend (polyZeros hv) (polyConst (zeros d))
  exact polyPack (polyZeros hu) (polyPack h (polyConst (zeros p.val ++ [true])))

private theorem polyCell {x u v : Bits → Bits} (hx : IsPolyTime x) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun s =>
      (cell (test (x s)) (u s).length (v s).length).flatMap emit := by
  have wires (l : List (Pin × Pin)) : IsPolyTime fun s =>
      (l.map (wire (u s).length (v s).length)).flatMap emit := by
    induction l with
    | nil => exact polyConst []
    | cons e l ih =>
      have h := polyPack (polyLabel hu hv e.1 0) (polyLabel hu hv e.2 (hop e.1 e.2))
      exact polyAppend (h.comp polyDelimit) ih
  have cross := (polyPack (polyLabel hu hv 7 0) (polyLabel hv hu 7 0)).comp polyDelimit
  convert polyAppend (wires pattern) (polyIte (polyTest hx hu hv) cross (polyConst [])) using 1
  funext s
  rw [cell, List.flatMap_append]
  split <;> simp [emit]

private def convertGraph (x : Bits) := bitEncode (target (test x) x.length)

private theorem polyEdges : IsPolyTime fun x : Bits =>
    bitEncode ((net (test x) x.length).map (Prod.map code code)) := by
  let body (x : Bits) (i j : ℕ) := (cell (test x) i j).flatMap emit
  have hi : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have h := polyRange (f := fun x i => (List.range x.length).flatMap (body x i)) hi
    (polyRange (f := fun s => body (afterFrame s) (firstFrame s).length) polyAfterFrame
      (polyCell (polyAfterFrame.comp polyAfterFrame) (polyAfterFrame.comp polyFirstFrame)
        polyFirstFrame))
  convert h using 1
  funext x
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]
  change (net (test x) x.length).flatMap
    (fun e => delimit (delimit (bitEncode (code e.1)) ++ bitEncode (code e.2))) = _
  simp only [encode_code, net, SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map]
  rfl

private theorem polyConvert : IsPolyTime convertGraph := by
  have hn : IsPolyTime fun x : Bits => bitEncode (2 ^ (4 * x.length + 17) : ℕ) := by
    simp only [BinaryNatEncoding.bitEncode_nat, Emit3.encodeNat_two_pow]
    have h := polySize (Polynomial.C 4 * Polynomial.X + Polynomial.C 17)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at h
    exact polyAppend h (polyConst [true])
  exact polyPack hn (polyPack polyEdges (polyConst (bitEncode (3 : ℕ))))

/-- **SAT reduces to 3-COLORABILITY OF (K_{1,5}, TRIANGLE)-FREE GRAPHS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT4]; Maffray and Preissmann
(1996). -/
public theorem satDec_polyManyOneRed_threeColorabilityK15TriangleFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec threeColorabilityK15TriangleFreeDec := by
  refine ⟨convertGraph ∘ reduceCol, isPolyTime_reduceCol.comp polyConvert, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  have hn : n ≤ (encodeE n es).length := by simp [encodeE]
  exact (feasible hn hb (test_graph n es)).symm

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK15TriangleFree
