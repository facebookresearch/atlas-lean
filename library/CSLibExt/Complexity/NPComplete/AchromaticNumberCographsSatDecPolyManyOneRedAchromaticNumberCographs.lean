/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.AchromaticNumberDefs
public import CSLibExt.Complexity.NPComplete.AchromaticNumberCographsMemNP
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Pigeonhole

/-!
# SAT reduces to achromatic number on cographs

`WellFormed` requires a graph with no induced four-vertex path and a positive color bound.
`achromaticNumberCographsDec` asks for a complete proper coloring meeting that bound.

## Main result

`satDec_polyManyOneRed_achromaticNumberCographs` composes the reduction from SAT to exact
cover by triples with a polynomial-time construction of two disjoint cographs. One has a bin
for each triple. Each bin contains two universal vertices and three complete bipartite graphs
whose part sizes encode the elements. The other cograph complements a pattern of pieces to
pack into the bins and adds a universal vertex. Completeness of the coloring forces a packing.
The pieces that fill entire bins leave exactly enough bins for the triples of an exact cover.
Malformed inputs to the second reduction map to an instance with color bound zero.

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT5] ACHROMATIC NUMBER (not read; unverified);
H. L. Bodlaender, "Achromatic number is NP-complete for cographs and interval graphs",
Information Processing Letters 31 (1989), 135-138 (not read; unverified).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCographs

open MetaMathlibExt.Complexity.NPComplete.AchromaticNumber (AchromaticNumberInstance)

open AchromaticNumber (AchromaticNumberFeasible)
open ExactCoverBy3Sets (ExactCoverBy3SetsInstance ExactCoverBy3SetsFeasible exactCoverBy3SetsDec)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding


private def link (n : ℕ) (P H : (ℕ → ℕ → Bool)) (u v : ℕ) : Bool :=
  if u < n + 1 then decide (v < n + 1) && (decide (u = n) || decide (v = n) || !P u v)
  else decide (n < v) && H (u - (n + 1)) (v - (n + 1))

private def graph (n : ℕ) (P H : (ℕ → ℕ → Bool)) : AchromaticNumberInstance :=
  let vs := List.range (2 * n + 1)
  (2 * n + 1, (vs ×ˢ vs).filter (fun e => decide (e.1 < e.2) && link n P H e.1 e.2), n + 1)

private def SwapRule (P : (ℕ → ℕ → Bool)) := ∀ u v, P u v = P v u

section Coloring

variable {n : ℕ} {P H : ℕ → ℕ → Bool}

private theorem link_iff {u v : ℕ} :
    link n P H u v = true ↔
      (u ≤ n ∧ v ≤ n ∧ (u = n ∨ v = n ∨ P u v = false)) ∨
      (n < u ∧ n < v ∧ H (u - (n + 1)) (v - (n + 1)) = true) := by
  unfold link
  split <;> simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] <;> grind

private theorem edge_iff {u v : ℕ} :
    (u, v) ∈ (graph n P H).2.1 ↔ u < v ∧ v < 2 * n + 1 ∧ link n P H u v = true := by
  simp only [graph, List.mem_filter, List.mem_product, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  grind

private theorem listed (hp : SwapRule P) (hh : SwapRule H) {u v : ℕ}
    (hu : u < 2 * n + 1) (hv : v < 2 * n + 1) (hne : u ≠ v) :
    ((u, v) ∈ (graph n P H).2.1 ∨ (v, u) ∈ (graph n P H).2.1) ↔
      link n P H u v = true := by
  simp only [edge_iff, link_iff, hp v u, hh (v - (n + 1)) (u - (n + 1))]
  grind

private def Packs (n : ℕ) (P H : (ℕ → ℕ → Bool)) : Prop :=
  ∃ f : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≠ j → P i j = true → H (f i) (f j) = true

private theorem color (hp : SwapRule P) (hh : SwapRule H) (h : Packs n P H) :
    AchromaticNumberFeasible (graph n P H) := by
  obtain ⟨f, hf⟩ := h
  let c (v : ℕ) := if hv : v - (n + 1) < n then
    if v ≤ n then v else (f.symm ⟨v - (n + 1), hv⟩).val
    else v
  have left (v) (hv : v ≤ n) : c v = v := by simp [c, hv]
  have right (i : Fin n) : c (n + 1 + i.val) = (f.symm i).val := by
    simp [c, i.isLt, Nat.not_le.mpr (show n < n + 1 + i.val by omega)]
  have inj {u v : ℕ} (hu : u < v) (hv : v < 2 * n + 1) (hl : link n P H u v = true) :
      c u ≠ c v := by
    rcases link_iff.mp hl with ⟨a, b, -⟩ | ⟨a, b, -⟩
    · rw [left u a, left v b]
      omega
    · let i : Fin n := ⟨u - (n + 1), by omega⟩
      let j : Fin n := ⟨v - (n + 1), by omega⟩
      rw [show u = n + 1 + i.val by dsimp [i]; omega,
        show v = n + 1 + j.val by dsimp [j]; omega, right, right]
      intro e
      have := congrArg Fin.val (f.symm.injective (Fin.ext e))
      dsimp [i, j] at this
      omega
  let l := (List.range (2 * n + 1)).map c
  have get (i) (hi : i < 2 * n + 1) : l.getD i 0 = c i := by
    rw [List.getD_eq_getElem _ _ (by simpa [l] using hi)]
    simp [l]
  refine ⟨n + 1, le_rfl, l, by simp [l, graph], ?_, ?_, ?_, ?_⟩
  · intro v hv
    change v < 2 * n + 1 at hv
    rw [get v hv]
    unfold c
    split_ifs <;> omega
  · intro a ha
    exact ⟨a, show a < 2 * n + 1 by omega, (get a (by omega)).trans (left a (by omega))⟩
  · rintro ⟨u, v⟩ he
    obtain ⟨a, b, d⟩ := edge_iff.mp he
    simpa only [get u (a.trans b), get v b] using inj a b d
  · intro a ha b hb hab
    have witness (u v : ℕ) (hu : u < 2 * n + 1) (hv : v < 2 * n + 1)
        (h₁ : c u = a) (h₂ : c v = b) (he : link n P H u v = true) :
        ∃ e ∈ (graph n P H).2.1, (l.getD e.1 0 = a ∧ l.getD e.2 0 = b) ∨
          (l.getD e.1 0 = b ∧ l.getD e.2 0 = a) := by
      rcases (listed hp hh hu hv (fun e => hab (h₁.symm.trans ((congrArg c e).trans h₂)))).mpr he
          with h | h
      · exact ⟨_, h, .inl ⟨(get u hu).trans h₁, (get v hv).trans h₂⟩⟩
      · exact ⟨_, h, .inr ⟨(get v hv).trans h₂, (get u hu).trans h₁⟩⟩
    by_cases he : a = n ∨ b = n ∨ P a b = false
    · exact witness a b (by omega) (by omega) (left a (by omega)) (left b (by omega))
        (link_iff.mpr (.inl ⟨by omega, by omega, he⟩))
    let i : Fin n := ⟨a, by omega⟩
    let j : Fin n := ⟨b, by omega⟩
    refine witness (n + 1 + (f i).val) (n + 1 + (f j).val) (by omega) (by omega)
      (by simp [right, i]) (by simp [right, j]) (link_iff.mpr (.inr ⟨by omega, by omega, ?_⟩))
    simp only [Nat.add_sub_cancel_left]
    exact hf i j (fun h => hab (congrArg Fin.val h)) (by simp [i, j]; grind)

-- The smaller graph misses a color. Completeness forces the larger graph to use every
-- color exactly once. Each missing adjacency there must then be realized in the smaller graph.
private theorem pack (hp : SwapRule P) (hh : SwapRule H)
    (hn : ∀ i : Fin n, ∃ j : Fin n, i ≠ j ∧ P i j = true)
    (h : AchromaticNumberFeasible (graph n P H)) : Packs n P H := by
  obtain ⟨q, hq, l, -, bound, used, -, full⟩ := h
  change n + 1 ≤ q at hq
  change ∀ v < 2 * n + 1, l.getD v 0 < q at bound
  change ∀ c < q, ∃ v < 2 * n + 1, l.getD v 0 = c at used
  let c (v : ℕ) := l.getD v 0
  let A (i : Fin (n + 1)) : Fin q := ⟨c i, bound _ (by omega)⟩
  let B (i : Fin n) : Fin q := ⟨c (n + 1 + i.val), bound _ (by omega)⟩
  have pair (a b : Fin q) (hne : a ≠ b) :
      (∃ i j, A i = a ∧ A j = b ∧ (i.val = n ∨ j.val = n ∨ P i j = false)) ∨
      (∃ i j, B i = a ∧ B j = b ∧ H i j = true) := by
    obtain ⟨⟨u, v⟩, he, hor⟩ := full a a.isLt b b.isLt (fun e => hne (Fin.ext e))
    have huv := edge_iff.mp he
    obtain ⟨x, y, hx, hy, h₁, h₂, hl⟩ :
        ∃ x y, x < 2 * n + 1 ∧ y < 2 * n + 1 ∧ c x = a.val ∧ c y = b.val ∧
          link n P H x y = true := by
      rcases hor with h | h
      · exact ⟨u, v, huv.1.trans huv.2.1, huv.2.1, h.1, h.2, huv.2.2⟩
      · exact ⟨v, u, huv.2.1, huv.1.trans huv.2.1, h.2, h.1,
          (listed hp hh huv.2.1 (huv.1.trans huv.2.1) huv.1.ne.symm).mp (.inr he)⟩
    rcases link_iff.mp hl with ⟨hx', hy', h⟩ | ⟨hx', hy', h⟩
    · exact .inl ⟨⟨x, by omega⟩, ⟨y, by omega⟩, Fin.ext h₁, Fin.ext h₂, h⟩
    · refine .inr ⟨⟨x - (n + 1), by omega⟩, ⟨y - (n + 1), by omega⟩, ?_, ?_, h⟩
      · apply Fin.ext
        simpa only [B, Nat.add_sub_of_le hx'] using h₁
      · apply Fin.ext
        simpa only [B, Nat.add_sub_of_le hy'] using h₂
  have miss : ¬ Function.Surjective B := by
    intro s
    have := Fintype.card_le_of_surjective B s
    simp only [Fintype.card_fin] at this
    omega
  unfold Function.Surjective at miss
  push Not at miss
  obtain ⟨z, hz⟩ := miss
  have sur : Function.Surjective A := by
    intro a
    by_cases e : z = a
    · subst a
      obtain ⟨v, hv, h⟩ := used z z.isLt
      by_cases h' : v ≤ n
      · exact ⟨⟨v, by omega⟩, Fin.ext h⟩
      exact (hz ⟨v - (n + 1), by omega⟩ (Fin.ext (by
        simpa only [B, Nat.add_sub_of_le (show n + 1 ≤ v by omega)] using h))).elim
    rcases pair z a e with ⟨_, j, _, hj, -⟩ | ⟨i, _, hi, -⟩
    · exact ⟨j, hj⟩
    · exact (hz i hi).elim
  have inj : Function.Injective A := by
    have := Fintype.card_le_of_surjective A sur
    simp only [Fintype.card_fin] at this
    have eq : q = n + 1 := by omega
    subst q
    exact Finite.injective_iff_surjective.mpr sur
  have cross (i j : Fin n) (hne : i ≠ j) (he : P i j = true) :
      ∃ x y, B x = A i.castSucc ∧ B y = A j.castSucc ∧ H x y = true := by
    refine Or.resolve_left (pair _ _ (fun h =>
      hne (Fin.ext (congrArg (Fin.val (n := n + 1)) (inj h))))) ?_
    rintro ⟨x, y, ex, ey, h⟩
    rw [inj ex, inj ey] at h
    simp [he, i.isLt.ne, j.isLt.ne] at h
  have lift (i : Fin n) : ∃ x, B x = A i.castSucc := by
    obtain ⟨j, hij, he⟩ := hn i
    obtain ⟨x, _, hx, -⟩ := cross i j hij he
    exact ⟨x, hx⟩
  choose f hf using lift
  have fi : Function.Injective f := fun i j e => Fin.ext (congrArg (Fin.val (n := n + 1))
    (inj ((hf i).symm.trans ((congrArg B e).trans (hf j)))))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi, rfl⟩),
    fun i j hij he => ?_⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := cross i j hij he
  have bi : Function.Injective B := by
    intro a b e
    obtain ⟨r, rfl⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi, rfl⟩).2 a
    obtain ⟨s, rfl⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨fi, rfl⟩).2 b
    rw [hf, hf] at e
    exact congrArg f (Fin.ext (congrArg (Fin.val (n := n + 1)) (inj e)))
  rwa [bi (hx.trans (hf i).symm), bi (hy.trans (hf j).symm)] at hxy

end Coloring

private def Free (G : (ℕ → ℕ → Bool)) : Prop :=
  ∀ a b c d, G a b = true → G b c = true → G c d = true →
    G a c = false → G a d = false → G b d = false → False

private theorem graph_wf {n : ℕ} {P H : (ℕ → ℕ → Bool)} (hp : SwapRule P) (hh : SwapRule H)
    (fp : Free P) (fh : Free H) : WellFormed (graph n P H) := by
  refine ⟨⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩, ?_, Nat.succ_pos _⟩
  · rintro ⟨u, v⟩ h
    obtain ⟨a, b, -⟩ := edge_iff.mp h
    exact ⟨a.trans b, b, a.ne, fun e => a.not_gt (edge_iff.mp e).1⟩
  rintro ⟨f⟩
  let x (i : Fin 4) := (f i).val
  have adj (i j : Fin 4) (hne : i ≠ j) :
      link n P H (x i) (x j) = true ↔ (SimpleGraph.pathGraph 4).Adj i j := by
    rw [← f.map_adj_iff]
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    have ne := f.injective.ne hne
    have l := listed (n := n) (u := x i) (v := x j) hp hh (f i).isLt (f j).isLt
      (fun e => ne (Fin.ext e))
    exact ⟨fun h => ⟨ne, l.mpr h⟩, fun h => l.mp h.2⟩
  have e := (adj 0 1 (by decide)).mpr (by decide)
  have g := (adj 1 2 (by decide)).mpr (by decide)
  have k := (adj 2 3 (by decide)).mpr (by decide)
  have p := mt (adj 0 2 (by decide)).mp (by decide)
  have r := mt (adj 0 3 (by decide)).mp (by decide)
  have s := mt (adj 1 3 (by decide)).mp (by decide)
  simp only [link_iff] at e g k p r s
  rcases g with g | g
  · apply fp (x 2) (x 0) (x 3) (x 1) <;> grind [SwapRule]
  · apply fh (x 0 - (n + 1)) (x 1 - (n + 1)) (x 2 - (n + 1)) (x 3 - (n + 1)) <;> grind

/-! ### Encoding the triples -/

private abbrev Input := ExactCoverBy3SetsInstance

private def valAt (t : Input) (i j : ℕ) : ℕ := (t.2.getD i []).getD j 0

private def width (m : ℕ) := 18 * m + 9

private def cut (x : ℕ) := 3 * x + 3

private def size (m : ℕ) := m * (3 * width m + 2)

private def bin (m u : ℕ) := u / (3 * width m + 2)
private def pos (m u : ℕ) := u % (3 * width m + 2)
private def slot (m u : ℕ) := pos m u / width m
private def off (m u : ℕ) := pos m u % width m

-- In the pattern the first q bins split into independent pieces. Beyond those bins,
-- the two hubs connect to the whole bin, so its image must fill an entire host bin.
private def hubs (t : Input) (host : Bool) (u : ℕ) :=
  decide (slot t.2.length u = 3) && (host || !decide (bin t.2.length u < t.1))

private def side (t : Input) (host : Bool) (u : ℕ) :=
  let m := t.2.length
  let i := bin m u
  let j := slot m u
  if j = 3 then decide (off m u = 0)
  else if host then decide (off m u < cut (valAt t i j))
  else decide (i < t.1) && decide (off m u < cut (j + 3 * i))

private def rule (t : Input) (host : Bool) (u v : ℕ) :=
  let m := t.2.length
  decide (bin m u = bin m v) && (hubs t host u || hubs t host v ||
    (decide (slot m u = slot m v) && (side t host u != side t host v)))

private theorem rule_iff {t : Input} {b : Bool} {u v : ℕ} :
    rule t b u v = true ↔ bin t.2.length u = bin t.2.length v ∧
      (hubs t b u = true ∨ hubs t b v = true ∨
        slot t.2.length u = slot t.2.length v ∧ side t b u ≠ side t b v) := by
  simp [rule, or_assoc]

private theorem rule_sym (t : Input) (b : Bool) : SwapRule (rule t b) := by
  intro u v
  rw [Bool.eq_iff_iff, rule_iff, rule_iff]
  grind

private theorem rule_free (t : Input) (b : Bool) : Free (rule t b) := by
  intro a c d e h₁ h₂ h₃ h₄ h₅ h₆
  rw [← Bool.not_eq_true] at h₄ h₅ h₆
  simp only [rule_iff] at *
  grind

private abbrev Place (m : ℕ) := (Fin 3 × Fin (width m)) ⊕ Fin 2
private abbrev Vertex (m : ℕ) := Fin m × Place m

private def loc (m : ℕ) : Place m ≃ Fin (3 * width m + 2) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

private def num (m : ℕ) : Vertex m ≃ Fin (size m) :=
  (Equiv.prodCongr (Equiv.refl _) (loc m)).trans finProdFinEquiv

private theorem unpack {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i, j)).val / n = i.val ∧
    (finProdFinEquiv (i, j)).val % n = j.val := by
  have eq : (finProdFinEquiv (i, j)).val = j.val + n * i.val := by
    simp [finProdFinEquiv_apply_val]
  rw [eq, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  exact ⟨rfl, rfl⟩

private theorem num_bin {m : ℕ} (v : Vertex m) :
    bin m (num m v) = v.1.val := (unpack v.1 (loc m v.2)).1

private theorem num_slot {m : ℕ} (i : Fin m) (j : Fin 3) (k : Fin (width m)) :
    slot m (num m (i, .inl (j, k))) = j.val ∧ off m (num m (i, .inl (j, k))) = k.val := by
  have eq : pos m (num m (i, .inl (j, k))) = (finProdFinEquiv (j, k)).val := by
    exact (unpack i (loc m (.inl (j, k)))).2
  rw [slot, off, eq]
  exact unpack j k

private theorem num_hub {m : ℕ} (i : Fin m) (k : Fin 2) :
    slot m (num m (i, .inr k)) = 3 ∧ off m (num m (i, .inr k)) = k.val := by
  have eq : pos m (num m (i, .inr k)) = k.val + width m * 3 := by
    change (finProdFinEquiv (i, loc m (.inr k))).val % _ = _
    rw [(unpack _ _).2]
    simp [loc, finSumFinEquiv_apply_right, Nat.add_comm, Nat.mul_comm]
  have hk : k.val < width m := by unfold width; omega
  rw [slot, off, eq, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hk), Nat.div_eq_of_lt hk,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  exact ⟨rfl, rfl⟩

private def Joins (t : Input) (b : Bool) (u v : Vertex t.2.length) :=
  rule t b (num _ u) (num _ v) = true

private theorem same_bin {t : Input} {b : Bool} {u v : Vertex t.2.length}
    (h : Joins t b u v) : u.1 = v.1 := by
  apply Fin.ext
  simpa only [num_bin] using (rule_iff.mp h).1

private theorem hub_join {t : Input} {b : Bool} {i : Fin t.2.length}
    (k : Fin 2) (p : Place t.2.length) (h : b = true ∨ t.1 ≤ i.val) :
    Joins t b (i, .inr k) (i, p) := by
  simp only [Joins, rule_iff, hubs, num_bin, (num_hub i k).1]
  grind

private theorem slot_join {t : Input} (b : Bool) (i : Fin t.2.length)
    (j l : Fin 3) (k r : Fin (width t.2.length)) :
    Joins t b (i, .inl (j, k)) (i, .inl (l, r)) ↔
      j = l ∧ (b = true ∨ i.val < t.1) ∧
      (decide (k.val < cut (if b then valAt t i j else j.val + 3 * i.val)) ≠
       decide (r.val < cut (if b then valAt t i j else j.val + 3 * i.val))) := by
  simp only [Joins, rule_iff, hubs, side, num_bin, (num_slot i j k).1,
    (num_slot i l r).1, (num_slot i j k).2, (num_slot i l r).2,
    j.isLt.ne, l.isLt.ne, decide_false, Bool.false_and, Bool.false_eq_true,
    false_or, ↓reduceIte, true_and, ← Fin.ext_iff]
  by_cases e : j = l
  · subst l
    cases b <;> by_cases h : i.val < t.1 <;> simp [h]
  · simp [e]

private theorem active_hub {t : Input} {i : Fin t.2.length} (hi : i.val < t.1)
    (k : Fin 2) (p : Place t.2.length) :
    Joins t false (i, .inr k) (i, p) ↔ ∃ l, p = .inr l ∧ k ≠ l := by
  rcases p with ⟨j, r⟩ | r
  · simp [Joins, rule_iff, hubs, num_bin, hi, (num_hub i k).1,
      (num_slot i j r).1, Ne.symm j.isLt.ne]
  · simp [Joins, rule_iff, hubs, num_bin, hi, (num_hub i k).1, (num_hub i r).1,
      side, (num_hub i k).2, (num_hub i r).2]
    omega

private theorem entry_bound {t : Input} (hw : ExactCoverBy3Sets.WellFormed t)
    (i : Fin t.2.length) (j : Fin 3) : valAt t i j < 3 * t.1 := by
  obtain ⟨hl, -, hb⟩ := hw _ (List.get_mem t.2 i)
  have hj : j.val < t.2[i.val].length := hl.symm ▸ j.isLt
  unfold valAt
  rw [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ hj]
  exact hb _ (List.getElem_mem hj)

private theorem nonhub {m a : ℕ} (ha : 3 ≤ a) (f : Fin a → Vertex m)
    (hf : Function.Injective f) (i : Fin m) (hi : ∀ x, (f x).1 = i) :
    ∃ x j k, f x = (i, .inl (j, k)) := by
  by_contra h
  have ex (x) : ∃ r, f x = (i, .inr r) := by
    have e := hi x
    cases eq : f x with
    | mk b p =>
      rw [eq] at e
      change b = i at e
      subst b
      rcases p with ⟨j, k⟩ | r
      · exact (h ⟨x, j, k, eq⟩).elim
      · exact ⟨r, rfl⟩
  choose g hg using ex
  have gi : Function.Injective g := fun x y e => hf (by rw [hg, hg, e])
  have := Fintype.card_le_of_injective _ gi
  simp only [Fintype.card_fin] at this
  omega

private theorem degree_bound {t : Input} {a : ℕ} {i : Fin t.2.length} {j : Fin 3}
    {k : Fin (width t.2.length)} (f : Fin a → Vertex t.2.length) (hf : Function.Injective f)
    (h : ∀ x, Joins t true (i, .inl (j, k)) (f x)) :
    a ≤ 2 + (if k.val < cut (valAt t i j) then width t.2.length - cut (valAt t i j)
      else cut (valAt t i j)) := by
  let c := cut (valAt t i j)
  let low := if k.val < c then c else 0
  let d := if k.val < c then width t.2.length - c else c
  let g (p : Place t.2.length) := match p with
    | .inl (_, r) => 2 + (r.val - low)
    | .inr b => b.val
  have aux (x) : g (f x).2 < 2 + d ∧
      ∀ y, g (f x).2 = g (f y).2 → x = y := by
    have spec (z) : (f z).1 = i ∧
        ∀ l r, (f z).2 = .inl (l, r) → l = j ∧ low ≤ r.val ∧ r.val - low < d := by
      have e := (same_bin (h z)).symm
      refine ⟨e, fun l r hr => ?_⟩
      have he : f z = (i, .inl (l, r)) := Prod.ext e hr
      have hz := h z
      rw [he, slot_join] at hz
      simp only [↓reduceIte] at hz
      refine ⟨hz.1.symm, ?_⟩
      dsimp [low, d, c]
      split <;> grind
    obtain ⟨ex, hx⟩ := spec x
    constructor
    · rcases e : (f x).2 with ⟨l, r⟩ | b
      · exact Nat.add_lt_add_left (hx l r e).2.2 _
      · exact b.isLt.trans_le (Nat.le_add_right _ _)
    intro y hxy
    obtain ⟨ey, hy⟩ := spec y
    apply hf
    refine Prod.ext (ex.trans ey.symm) ?_
    rcases e : (f x).2 with ⟨l, r⟩ | b <;> rcases e' : (f y).2 with ⟨l', r'⟩ | b' <;>
      rw [e, e'] at hxy <;> dsimp [g] at hxy
    · obtain ⟨rfl, hr, -⟩ := hx l r e
      obtain ⟨rfl, hr', -⟩ := hy l' r' e'
      have : r = r' := by omega
      rw [this]
    · omega
    · omega
    · rw [Fin.ext hxy]
  let code (x) : Fin (2 + d) := ⟨g (f x).2, (aux x).1⟩
  have hi : Function.Injective code := fun x y e => (aux x).2 y (congrArg Fin.val e)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

-- The two hubs can increase a degree by at most two. Consecutive cut sizes differ by
-- three, so the degrees of opposite non-hub vertices determine the encoded element.
private theorem fit {t : Input} (hw : ExactCoverBy3Sets.WellFormed t)
    (hq : t.1 ≤ t.2.length) {x : ℕ} (hx : x < 3 * t.1)
    (f : Fin (cut x) → Vertex t.2.length)
    (g : Fin (width t.2.length - cut x) → Vertex t.2.length)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (h : ∀ a b, Joins t true (f a) (g b)) :
    ∃ a j, valAt t (f a).1 j = x ∧ j < 3 := by
  have ha : 3 ≤ cut x := by unfold cut; omega
  have hb : 3 ≤ width t.2.length - cut x := by unfold width cut; omega
  let i := (f ⟨0, by omega⟩).1
  have gi (b) : (g b).1 = i := (same_bin (h _ b)).symm
  have fi (a) : (f a).1 = i := (same_bin (h a ⟨0, by omega⟩)).trans (gi _)
  obtain ⟨a, j, k, e⟩ := nonhub ha f hf i fi
  obtain ⟨b, l, r, e'⟩ := nonhub hb g hg i gi
  have ab := h a b
  rw [e, e', slot_join] at ab
  obtain ⟨rfl, -, hab⟩ := ab
  have left := degree_bound g hg (i := i) (j := j) (k := k) (fun y => e ▸ h a y)
  have right := degree_bound f hf (i := i) (j := j) (k := r) (fun y => by
    unfold Joins
    rw [rule_sym]
    exact e' ▸ h y b)
  refine ⟨a, j, ?_, j.isLt⟩
  rw [fi]
  have hy := entry_bound hw i j
  simp only [↓reduceIte, cut, width] at hab left right
  split_ifs at left right <;> grind

private def Selection (t : Input) : Prop :=
  ∃ s : Fin t.1 → Fin t.2.length, Function.Injective s ∧
    ∀ x < 3 * t.1, ∃ i j, valAt t (s i) j = x ∧ j < 3

private def Fits (t : Input) : Prop :=
  ∃ f : Vertex t.2.length → Vertex t.2.length, Function.Injective f ∧
    ∀ u v, u ≠ v → Joins t false u v → Joins t true (f u) (f v)

private theorem fits_iff (t : Input) :
    Fits t ↔ Packs (size t.2.length) (rule t false) (rule t true) := by
  let e := num t.2.length
  constructor
  · rintro ⟨f, hf, h⟩
    let g := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
    refine ⟨(e.symm.trans g).trans e, fun i j hij he => ?_⟩
    apply h _ _ (e.symm.injective.ne hij)
    simpa only [Joins, ← show num t.2.length = e from rfl, Equiv.apply_symm_apply] using he
  · rintro ⟨f, hf⟩
    refine ⟨fun x => e.symm (f (e x)), e.symm.injective.comp (f.injective.comp e.injective),
      fun u v huv he => ?_⟩
    change rule t true (e (e.symm (f (e u)))) (e (e.symm (f (e v)))) = true
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hf _ _ (e.injective.ne huv) he

private theorem select_of_fit {t : Input} (hw : ExactCoverBy3Sets.WellFormed t)
    (hq : t.1 ≤ t.2.length) (h : Fits t) : Selection t := by
  obtain ⟨f, hf, edge⟩ := h
  let B := {i : Fin t.2.length // t.1 ≤ i.val}
  let z : Place t.2.length := .inr 0
  let dest (i : B) := (f (i.val, z)).1
  have row (i : B) (p : Place t.2.length) : (f (i.val, p)).1 = dest i := by
    by_cases e : z = p
    · rw [← e]
    exact (same_bin (edge (i.val, z) (i.val, p) (by simp [e])
      (hub_join 0 p (.inr i.property)))).symm
  have fill (i : B) (v) (hv : (f v).1 = dest i) : v.1 = i.val := by
    let g (p : Place t.2.length) := (f (i.val, p)).2
    have gi : Function.Injective g := by
      intro p r e
      exact congrArg Prod.snd (hf (Prod.ext ((row i p).trans (row i r).symm) e))
    obtain ⟨p, hp⟩ := (Finite.injective_iff_surjective.mp gi) (f v).2
    exact congrArg Prod.fst (hf (show f v = f (i.val, p) from
      Prod.ext (hv.trans (row i p).symm) hp.symm))
  have di : Function.Injective dest := fun i j e => Subtype.ext (fill j (i.val, z) e)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : B => i.val) dest
    Subtype.val_injective di
  refine ⟨fun i => σ (i.castLE hq), σ.injective.comp (Fin.castLE_injective hq), ?_⟩
  intro x hx
  let i : Fin t.2.length := ⟨x / 3, by omega⟩
  let j : Fin 3 := ⟨x % 3, by omega⟩
  have hi : i.val < t.1 := by dsimp [i]; omega
  have eq : j.val + 3 * i.val = x := Nat.mod_add_div _ _
  have hc : cut x < width t.2.length := by unfold width cut; omega
  let L (a : Fin (cut x)) : Vertex t.2.length :=
    (i, .inl (j, ⟨a.val, by omega⟩))
  let R (b : Fin (width t.2.length - cut x)) : Vertex t.2.length :=
    (i, .inl (j, ⟨cut x + b.val, by omega⟩))
  have li : Function.Injective L := by
    intro a b e
    simpa [L, Fin.ext_iff] using e
  have ri : Function.Injective R := by
    intro a b e
    simpa [R, Fin.ext_iff] using e
  have join (a b) : Joins t true (f (L a)) (f (R b)) := by
    apply edge
    · simp [L, R, Fin.ext_iff]
      omega
    · simp [L, R, slot_join, hi, eq, a.isLt]
  obtain ⟨a, l, ha, hl⟩ := fit hw hq hx _ _ (hf.comp li) (hf.comp ri) join
  let u := σ.symm (f (L a)).1
  have hu : u.val < t.1 := by
    by_contra! he
    let b : B := ⟨u, he⟩
    have e : (f (L a)).1 = dest b := (σ.apply_symm_apply _).symm.trans (hσ b)
    have bad : i = u := fill b (L a) e
    omega
  refine ⟨⟨u.val, hu⟩, l, ?_, hl⟩
  change valAt t (σ u) l = x
  simpa only [u, Equiv.apply_symm_apply, Function.comp_apply] using ha

private theorem fit_of_select {t : Input} (hq : t.1 ≤ t.2.length)
    (h : Selection t) : Fits t := by
  obtain ⟨s, hs, cover⟩ := h
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (Fin.castLE hq) s
    (Fin.castLE_injective hq) hs
  have pick (x : ℕ) (hx : x < 3 * t.1) :
      ∃ p : Fin t.2.length × Fin 3, valAt t p.1 p.2 = x ∧ (σ.symm p.1).val < t.1 := by
    obtain ⟨i, j, e, hj⟩ := cover x hx
    refine ⟨(s i, ⟨j, hj⟩), e, ?_⟩
    simp [← hσ]
  choose g hg using pick
  let place (i : Fin t.2.length) (j : Fin 3) :=
    if h : i.val < t.1 then g (j.val + 3 * i.val) (by omega) else (σ i, j)
  have good (i : Fin t.2.length) (j : Fin 3) (hi : i.val < t.1) :
      valAt t (place i j).1 (place i j).2 = j.val + 3 * i.val ∧
        (σ.symm (place i j).1).val < t.1 := by
    simp only [place, dite_eq_left hi]
    exact hg _ _
  have pi (i l : Fin t.2.length) (j r : Fin 3) (he : place i j = place l r) :
      i = l ∧ j = r := by
    by_cases a : i.val < t.1 <;> by_cases b : l.val < t.1
    · have eq := (good i j a).1
      rw [he, (good l r b).1] at eq
      constructor <;> omega
    · have eq := (good i j a).2
      simp [he, place, b] at eq
    · have eq := (good l r b).2
      rw [← he] at eq
      simp [place, a] at eq
    · simpa [place, a, b] using he
  let f (u : Vertex t.2.length) : Vertex t.2.length :=
    match u.2 with
    | .inl (j, k) => ((place u.1 j).1, .inl ((place u.1 j).2, k))
    | .inr k => (σ u.1, .inr k)
  have symm {b : Bool} {u v} (h : Joins t b u v) : Joins t b v u := by
    unfold Joins
    rw [rule_sym]
    exact h
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨i, ⟨j, k⟩ | k⟩ ⟨l, ⟨r, a⟩ | a⟩ e
    · simp only [f, Prod.mk.injEq, Sum.inl.injEq] at e ⊢
      obtain ⟨h₁, h₂⟩ := pi i l j r (Prod.ext e.1 e.2.1)
      exact ⟨h₁, h₂, e.2.2⟩
    · simp [f] at e
    · simp [f] at e
    · simpa [f] using e
  rintro ⟨i, p⟩ ⟨l, r⟩ _ he
  have il : i = l := same_bin he
  subst l
  rcases p with ⟨j, k⟩ | k <;> rcases r with ⟨a, b⟩ | b
  · rw [slot_join] at he
    obtain ⟨rfl, hi, hd⟩ := he
    simp only [Bool.false_eq_true, false_or] at hi
    simpa [f, slot_join, (good i j hi).1] using hd
  · have hi : ¬ i.val < t.1 := fun h => by
      simpa using (active_hub h b _).mp (symm he)
    apply symm
    simp only [f, place, dite_eq_right hi]
    exact hub_join _ _ (.inl rfl)
  · have hi : ¬ i.val < t.1 := fun h => by
      simpa using (active_hub h k _).mp he
    simp only [f, place, dite_eq_right hi]
    exact hub_join _ _ (.inl rfl)
  · exact hub_join _ _ (.inl rfl)

private theorem neighbor (t : Input) (u : Vertex t.2.length) :
    ∃ v, u ≠ v ∧ Joins t false u v := by
  rcases u with ⟨i, p⟩
  by_cases hi : i.val < t.1
  · rcases p with ⟨j, k⟩ | k
    · have hc : cut (j.val + 3 * i.val) < width t.2.length := by unfold width cut; omega
      let a := cut (j.val + 3 * i.val)
      let r : Fin (width t.2.length) := ⟨if k.val < a then a else 0, by dsimp [a]; split <;> omega⟩
      refine ⟨(i, .inl (j, r)), ?_, ?_⟩
      · simp [r, Fin.ext_iff, a, cut]
        split <;> omega
      · rw [slot_join]
        refine ⟨rfl, .inr hi, ?_⟩
        simp [r, a, cut]
        split <;> omega
    · let l : Fin 2 := ⟨1 - k.val, by omega⟩
      have ne : k ≠ l := by
        intro e
        have : k.val = 1 - k.val := congrArg Fin.val e
        omega
      exact ⟨(i, .inr l), by simp [ne], (active_hub hi _ _).mpr ⟨l, rfl, ne⟩⟩
  obtain ⟨l, hl⟩ : ∃ l : Fin 2, p ≠ .inr l := by
    by_cases h : p = .inr 0
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, h⟩
  refine ⟨(i, .inr l), by simp [hl], ?_⟩
  unfold Joins
  rw [rule_sym]
  exact hub_join l p (.inr (by omega))

private theorem reduced_iff {t : Input} (hw : ExactCoverBy3Sets.WellFormed t)
    (hq : t.1 ≤ t.2.length) :
    AchromaticNumberFeasible (graph (size t.2.length) (rule t false) (rule t true)) ↔
      Selection t := by
  have hn (i : Fin (size t.2.length)) :
      ∃ j : Fin (size t.2.length), i ≠ j ∧ rule t false i j = true := by
    obtain ⟨u, rfl⟩ := (num t.2.length).surjective i
    obtain ⟨v, h, e⟩ := neighbor t u
    exact ⟨_, (num t.2.length).injective.ne h, e⟩
  exact ⟨fun h => select_of_fit hw hq ((fits_iff t).mpr
    (pack (rule_sym _ _) (rule_sym _ _) hn h)), fun h =>
    color (rule_sym _ _) (rule_sym _ _) ((fits_iff t).mp (fit_of_select hq h))⟩

/-! ### From positions in the input to exact covers -/

private theorem positions {s : List ℕ} (h : s.length = 3) {x : ℕ} :
    x ∈ s ↔ ∃ j : Fin 3, s.getD j 0 = x := by
  constructor
  · intro hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨j, by omega⟩, List.getD_eq_getElem _ _ hj⟩
  · rintro ⟨j, rfl⟩
    rw [List.getD_eq_getElem _ _ (show j.val < s.length by omega)]
    exact List.getElem_mem _

-- Uniqueness in a cover concerns list values. Count each distinct row once and then
-- choose a representative position for it in the original list.
private theorem select_of_cover {t : Input} (hw : ExactCoverBy3Sets.WellFormed t)
    (hc : ExactCoverBy3SetsFeasible t) : Selection t := by
  classical
  obtain ⟨l, hl, h⟩ := hc
  let S := ↥l.toFinset
  have hs (s : S) : s.val ∈ l := List.mem_toFinset.mp s.property
  have wc (s : S) := hw _ (hl.subset (hs s))
  have mem (s : S) (j : Fin 3) : s.val.getD j 0 ∈ s.val :=
    (positions (wc s).1).mpr ⟨j, rfl⟩
  let v (p : S × Fin 3) : Fin (3 * t.1) :=
    ⟨p.1.val.getD p.2 0, (wc p.1).2.2 _ (mem _ _)⟩
  have bij : Function.Bijective v := by
    constructor
    · rintro ⟨s, j⟩ ⟨r, k⟩ e
      have eq : s.val.getD j 0 = r.val.getD k 0 := congrArg Fin.val e
      have a : s = r := Subtype.ext ((h (s.val.getD j 0) (v (s, j)).isLt).unique
        ⟨hs s, mem s j⟩ ⟨hs r, eq.symm ▸ mem r k⟩)
      subst r
      have len := (wc s).1
      rw [List.getD_eq_getElem _ _ (show j.val < s.val.length by omega),
        List.getD_eq_getElem _ _ (show k.val < s.val.length by omega)] at eq
      exact Prod.ext rfl (Fin.ext ((wc s).2.1.getElem_inj_iff.mp eq))
    · intro x
      obtain ⟨s, ⟨hs', hx⟩, -⟩ := h _ x.isLt
      obtain ⟨j, hj⟩ := (positions (hw _ (hl.subset hs')).1).mp hx
      exact ⟨(⟨s, List.mem_toFinset.mpr hs'⟩, j), Fin.ext hj⟩
  have card := Fintype.card_congr (Equiv.ofBijective v bij)
  simp only [Fintype.card_prod, Fintype.card_fin] at card
  let e := Fintype.equivFinOfCardEq (show Fintype.card S = t.1 by omega)
  have pick (s : S) : ∃ i : Fin t.2.length, t.2.get i = s.val :=
    List.mem_iff_get.mp (hl.subset (hs s))
  choose f hf using pick
  have fi : Function.Injective f := fun s r he => Subtype.ext
    ((hf s).symm.trans ((congrArg t.2.get he).trans (hf r)))
  refine ⟨f ∘ e.symm, fi.comp e.symm.injective, fun x hx => ?_⟩
  obtain ⟨⟨s, j⟩, hj⟩ := bij.2 ⟨x, hx⟩
  refine ⟨e s, j, ?_, j.isLt⟩
  have eq : t.2[(f s).val] = s.val := hf s
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, valAt,
    List.getD_eq_getElem _ _ (f s).isLt, eq] using
      (show s.val.getD j 0 = x from congrArg Fin.val hj)

private theorem cover_of_select {t : Input} (hw : ExactCoverBy3Sets.WellFormed t)
    (h : Selection t) : ExactCoverBy3SetsFeasible t := by
  classical
  obtain ⟨s, -, cover⟩ := h
  let row (i : Fin t.1) := t.2.get (s i)
  have mem (i) : row i ∈ t.2 := List.get_mem _ _
  have elem (i) (j : Fin 3) : valAt t (s i) j = (row i).getD j 0 := by
    unfold valAt
    rw [List.getD_eq_getElem _ _ (s i).isLt]
    rfl
  let v (p : Fin t.1 × Fin 3) : Fin (3 * t.1) :=
    ⟨valAt t (s p.1) p.2, entry_bound hw _ _⟩
  have sur : Function.Surjective v := by
    intro x
    obtain ⟨i, j, he, hj⟩ := cover _ x.isLt
    exact ⟨(i, ⟨j, hj⟩), Fin.ext he⟩
  have inj := ((Fintype.bijective_iff_surjective_and_card v).mpr
    ⟨sur, by simp [Nat.mul_comm]⟩).1
  refine ⟨t.2.filter (fun r => decide (∃ i, row i = r)), List.filter_sublist, ?_⟩
  intro x hx
  obtain ⟨⟨i, j⟩, hij⟩ := sur ⟨x, hx⟩
  refine ⟨row i, ⟨List.mem_filter.mpr ⟨mem i, decide_eq_true ⟨i, rfl⟩⟩,
    (positions (hw _ (mem i)).1).mpr ⟨j, (elem i j).symm.trans (congrArg Fin.val hij)⟩⟩, ?_⟩
  rintro r ⟨hr, hxr⟩
  obtain ⟨k, rfl⟩ := of_decide_eq_true (List.mem_filter.mp hr).2
  obtain ⟨a, ha⟩ := (positions (hw _ (mem k)).1).mp hxr
  have eq : v (k, a) = v (i, j) := (Fin.ext ((elem k a).trans ha)).trans hij.symm
  exact congrArg row (congrArg Prod.fst (inj eq))

/-! ### Polynomial-time construction -/

open FrameLoop Computability

section Operations

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem lookup_empty {l : α → List β} {i : α → ℕ} (hl : PolyRaw l)
    (hi : PolyRaw i) (d : β) (hd : bitEncode d = []) :
    PolyRaw (fun a => (l a).getD (i a) d) := by
  obtain ⟨L, pL, eL⟩ := hl
  obtain ⟨I, pI, eI⟩ := hi
  refine ⟨_, polyFrameAt pI pL, fun a => ?_⟩
  simp only [eI, eL, frameAt, PolyRaw.encode_list, undelimitBlocks_flatten_delimit,
    PolyRaw.encode_nat, decode_encodeNat]
  by_cases h : i a < (l a).length
  · rw [List.getD_eq_getElem _ _ (by simpa using h : i a < ((l a).map bitEncode).length),
      List.getElem_map, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by simpa using le_of_not_gt h :
        ((l a).map bitEncode).length ≤ i a),
      List.getD_eq_default _ _ (le_of_not_gt h), hd]

private theorem keep {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) :
    PolyRaw (fun a => (l a).filter (p a)) := by
  refine (hl.listFlatMap (f := fun a b => if p a b then [b] else [])
    (hp.ite PolyRaw.snd.singleton PolyRaw.nil)).congr fun a => ?_
  induction l a with
  | nil => rfl
  | cons b bs ih => cases h : p a b <;> simp [h, ih]

private theorem neg {b : α → Bool} (hb : PolyRaw b) : PolyRaw (fun x => !b x) :=
  PolyRaw.boolOp (fun v _ => !v) hb hb

private theorem testEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) := (hf.pair hg).comp PolyRaw.natEq

private theorem testLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) := (hf.pair hg).comp PolyRaw.natLt

private theorem poly_width {m : α → ℕ} (hm : PolyRaw m) :
    PolyRaw (fun a => width (m a)) :=
  ((PolyRaw.const 18).natMul hm).natAdd (PolyRaw.const 9)

private theorem poly_cut {x : α → ℕ} (hx : PolyRaw x) :
    PolyRaw (fun a => cut (x a)) :=
  ((PolyRaw.const 3).natMul hx).natAdd (PolyRaw.const 3)

private theorem poly_rule {t : α → Input} {u v : α → ℕ} (ht : PolyRaw t)
    (b : Bool) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => rule (t a) b (u a) (v a)) := by
  have rows := ht.comp PolyRaw.snd
  have w := poly_width (rows.comp PolyRaw.length)
  have span := ((PolyRaw.const 3).natMul w).natAdd (PolyRaw.const 2)
  have part {x : α → ℕ} (hx : PolyRaw x) :
      PolyRaw (fun a => bin (t a).2.length (x a)) ∧
      PolyRaw (fun a => slot (t a).2.length (x a)) ∧
      PolyRaw (fun a => hubs (t a) b (x a)) ∧
      PolyRaw (fun a => side (t a) b (x a)) := by
    have i := hx.natDiv span
    have p := (hx.pair span).comp BinaryNatArith.natMod_raw
    have j := p.natDiv w
    have k := (p.pair w).comp BinaryNatArith.natMod_raw
    have last := testEq j (PolyRaw.const 3)
    have active := testLt i (ht.comp PolyRaw.fst)
    have value := lookup_empty (lookup_empty rows i [] rfl) j 0 rfl
    refine ⟨i, j, PolyRaw.boolOp Bool.and last
      (PolyRaw.boolOp Bool.or (PolyRaw.const b) (neg active)), ?_⟩
    have normal := PolyRaw.boolOp Bool.and active
      (testLt k (poly_cut (j.natAdd ((PolyRaw.const 3).natMul i))))
    have hs := (PolyRaw.const b).ite (testLt k (poly_cut value)) normal
    exact (last.ite (testEq k (PolyRaw.const 0)) hs).congr fun a => by
      simp only [decide_eq_true_eq]
      rfl
  obtain ⟨iu, ju, bu, su⟩ := part hu
  obtain ⟨iv, jv, bv, sv⟩ := part hv
  exact PolyRaw.boolOp Bool.and (testEq iu iv) (PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp Bool.or bu bv)
    (PolyRaw.boolOp Bool.and (testEq ju jv) (PolyRaw.boolOp (· != ·) su sv)))

end Operations

private def make (t : Input) :=
  graph (size t.2.length) (rule t false) (rule t true)

private theorem poly_size : PolyRaw (fun t : Input => size t.2.length) := by
  have m : PolyRaw (fun t : Input => t.2.length) := PolyRaw.snd.comp PolyRaw.length
  exact m.natMul (((PolyRaw.const 3).natMul (poly_width m)).natAdd (PolyRaw.const 2))

private theorem poly_edge :
    PolyRaw (fun p : Input × ℕ × ℕ => decide (p.2.1 < p.2.2) &&
      link (size p.1.2.length) (rule p.1 false) (rule p.1 true) p.2.1 p.2.2) := by
  have t : PolyRaw (fun p : Input × ℕ × ℕ => p.1) := PolyRaw.fst
  have u : PolyRaw (fun p : Input × ℕ × ℕ => p.2.1) := PolyRaw.snd_fst
  have v : PolyRaw (fun p : Input × ℕ × ℕ => p.2.2) := PolyRaw.snd_snd
  have n := t.comp poly_size
  have m := n.natAdd (PolyRaw.const 1)
  have a := PolyRaw.boolOp Bool.and (testLt v m) (PolyRaw.boolOp Bool.or
    (PolyRaw.boolOp Bool.or (testEq u n) (testEq v n)) (neg (poly_rule t false u v)))
  have b := PolyRaw.boolOp Bool.and (testLt n v)
    (poly_rule t true (u.natSub m) (v.natSub m))
  refine (PolyRaw.boolOp Bool.and (testLt u v) ((testLt u m).ite a b)).congr fun p => ?_
  simp only [link, decide_eq_true_eq]

open Polynomial in
private theorem poly_make : PolyRaw make := by
  let count (t : Input) := 2 * size t.2.length + 1
  have pc : PolyRaw count :=
    ((PolyRaw.const 2).natMul poly_size).natAdd (PolyRaw.const 1)
  have vs := pc.range (2 * (X * (3 * (18 * X + 9) + 2)) + 1) (by
    intro t
    have h : t.2.length ≤ (bitEncode t).length := by
      rw [PolyRaw.encode_prod, List.length_append]
      exact (PolyRaw.length_le_encode_list _).trans (Nat.le_add_left _ _)
    simp only [count, size, width, eval_add, eval_mul, eval_X, eval_one, eval_ofNat]
    gcongr)
  have pairs : PolyRaw (fun t => List.range (count t) ×ˢ List.range (count t)) := by
    apply vs.listFlatMap (f := fun t u => (List.range (count t)).map fun v => (u, v))
    apply ((PolyRaw.fst (β := ℕ)).comp vs).listMap (f := fun p v => (p.2, v))
    exact (PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd
  let check (t : Input) (e : ℕ × ℕ) := decide (e.1 < e.2) &&
    link (size t.2.length) (rule t false) (rule t true) e.1 e.2
  exact pc.pair ((keep (p := check) pairs poly_edge).pair
    (poly_size.natAdd (PolyRaw.const 1)))

private def validRow (q : ℕ) (l : List ℕ) : Bool :=
  let a := l.getD 0 0
  let b := l.getD 1 0
  let c := l.getD 2 0
  decide (l.length = 3) && !decide (a = b) && !decide (a = c) && !decide (b = c) &&
    decide (a < 3 * q) && decide (b < 3 * q) && decide (c < 3 * q)

private theorem validRow_iff (q : ℕ) (l : List ℕ) :
    validRow q l = true ↔ l.length = 3 ∧ l.Nodup ∧ ∀ x ∈ l, x < 3 * q := by
  by_cases h : l.length = 3
  · obtain ⟨a, b, c, rfl⟩ : ∃ a b c, l = [a, b, c] := by
      match l with
      | a :: b :: c :: [] => exact ⟨a, b, c, rfl⟩
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at h
    simp [validRow, List.getD, and_assoc]
  · simp [validRow, h]

private def valid (t : Input) : Bool :=
  !decide (t.2.length < t.1) &&
    decide ((t.2.filter fun l => !validRow t.1 l).length = 0)

private theorem valid_iff (t : Input) :
    valid t = true ↔ t.1 ≤ t.2.length ∧ ExactCoverBy3Sets.WellFormed t := by
  simp [valid, List.filter_eq_nil_iff, validRow_iff, ExactCoverBy3Sets.WellFormed]

private theorem poly_valid : PolyRaw valid := by
  have rows : PolyRaw (fun t : Input => t.2) := PolyRaw.snd
  have row : PolyRaw (fun p : Input × List ℕ => p.2) := PolyRaw.snd
  have q : PolyRaw (fun p : Input × List ℕ => p.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have n := (PolyRaw.const 3).natMul q
  have a := lookup_empty row (PolyRaw.const 0) 0 rfl
  have b := lookup_empty row (PolyRaw.const 1) 0 rfl
  have c := lookup_empty row (PolyRaw.const 2) 0 rfl
  have len := testEq (row.comp PolyRaw.length) (PolyRaw.const 3)
  have ne := PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and len (neg (testEq a b))) (neg (testEq a c))) (neg (testEq b c))
  have ok := PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and ne (testLt a n)) (testLt b n)) (testLt c n)
  have bad := keep (p := fun (t : Input) l => !validRow t.1 l) rows (neg ok)
  exact PolyRaw.boolOp Bool.and (neg (testLt (rows.comp PolyRaw.length) PolyRaw.fst))
    (testEq (bad.comp PolyRaw.length) (PolyRaw.const 0))

private theorem valid_of_cover {t : Input} (hw : ExactCoverBy3Sets.WellFormed t)
    (hc : ExactCoverBy3SetsFeasible t) : valid t = true := by
  obtain ⟨s, hs, -⟩ := select_of_cover hw hc
  have h := Fintype.card_le_of_injective s hs
  simp only [Fintype.card_fin] at h
  exact (valid_iff t).mpr ⟨h, hw⟩

private def reject : AchromaticNumberInstance := (0, [], 0)

private theorem rejected : achromaticNumberCographsDec (bitEncode reject) = false := by
  simp [achromaticNumberCographsDec, bitDecode_bitEncode, WellFormed, reject]

private theorem from_cover :
    Cslib.Complexity.PolyManyOneRed exactCoverBy3SetsDec achromaticNumberCographsDec := by
  have hc : PolyCanonical Input := polyCanonical_prod polyCanonical_nat
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  have hd : PolyDecodable Input := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  have pf := PolyRaw.decodeElim hc hd (poly_valid.ite poly_make (PolyRaw.const reject)) reject
  refine ⟨_, pf.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  simp only [exactCoverBy3SetsDec, Function.comp_apply]
  cases h : bitDecode (α := Input) x with
  | none => exact rejected.symm
  | some t =>
    by_cases hv : valid t = true
    · obtain ⟨hq, hw⟩ := (valid_iff t).mp hv
      have wf : WellFormed (make t) := graph_wf (rule_sym t false) (rule_sym t true)
        (rule_free t false) (rule_free t true)
      rw [Bool.eq_iff_iff]
      simp only [Option.elim_some, hv, ↓reduceIte, achromaticNumberCographsDec,
        bitDecode_bitEncode, decide_eq_true_eq, hw, wf, true_and]
      rw [make, reduced_iff hw hq]
      exact ⟨select_of_cover hw, cover_of_select hw⟩
    · have hn : ¬ (ExactCoverBy3Sets.WellFormed t ∧ ExactCoverBy3SetsFeasible t) :=
        fun a => hv (valid_of_cover a.1 a.2)
      simp [hv, rejected, hn]

/-- **SAT reduces to ACHROMATIC NUMBER OF COGRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT5]; Bodlaender (1989). -/
public theorem satDec_polyManyOneRed_achromaticNumberCographs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec achromaticNumberCographsDec := by
  exact Cslib.Complexity.PolyManyOneRed.trans
    ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets from_cover

end MetaMathlibExt.Complexity.NPComplete.AchromaticNumberCographs
