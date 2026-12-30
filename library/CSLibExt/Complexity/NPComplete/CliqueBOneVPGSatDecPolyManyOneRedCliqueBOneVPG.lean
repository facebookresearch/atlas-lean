/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CliqueBOneVPGDefs
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to CLIQUE on B₁-VPG graphs

The theorem `satDec_polyManyOneRed_cliqueBOneVPG` composes SAT's reduction to CLIQUE with
a reduction on graphs. For each nonedge of the input graph, the construction subdivides the
corresponding edge of the complement twice. It takes the complement again and raises the
clique threshold by the number of nonedges. Two orientations of grid paths realize the result.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

private def rising (x y X Y : ℕ) : BendPath := ((X, y), (x, y), (x, Y))

private def falling (x y : ℕ) : BendPath := ((0, y), (x, y), (x, 0))

private theorem rising_mem {x y X Y a b : ℕ} (hx : x ≤ X) (hy : y ≤ Y) :
    (a, b) ∈ pathPoints (rising x y X Y) ↔
      (x ≤ a ∧ a ≤ X ∧ b = y) ∨ (a = x ∧ y ≤ b ∧ b ≤ Y) := by
  simp only [rising, pathPoints, Set.mem_union, legPoints, Set.mem_ofPred_eq,
    min_eq_right hx, max_eq_left hx, min_eq_left hy, max_eq_right hy, min_self, max_self]
  omega

private theorem falling_mem {x y a b : ℕ} :
    (a, b) ∈ pathPoints (falling x y) ↔ (a ≤ x ∧ b = y) ∨ (a = x ∧ b ≤ y) := by
  simp only [falling, pathPoints, Set.mem_union, legPoints, Set.mem_ofPred_eq,
    zero_min, min_zero, Nat.max_zero, Nat.zero_max, min_self, max_self, Nat.zero_le, true_and]
  omega

private theorem rising_cross {C x y X Y u v U V : ℕ}
    (hx : x ≤ C) (hy : y ≤ C) (hu : u ≤ C) (hv : v ≤ C)
    (hX : C ≤ X) (hY : C ≤ Y) (hU : C ≤ U) (hV : C ≤ V) :
    (pathPoints (rising x y X Y) ∩ pathPoints (rising u v U V)).Nonempty ↔
      (x ≤ u ∧ v ≤ y) ∨ (u ≤ x ∧ y ≤ v) := by
  constructor
  · rintro ⟨⟨a, b⟩, ha, hb⟩
    rw [rising_mem (hx.trans hX) (hy.trans hY)] at ha
    rw [rising_mem (hu.trans hU) (hv.trans hV)] at hb
    omega
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨(u, y), (rising_mem (hx.trans hX) (hy.trans hY)).2
        (Or.inl ⟨h₁, hu.trans hX, rfl⟩), (rising_mem (hu.trans hU) (hv.trans hV)).2
        (Or.inr ⟨rfl, h₂, hy.trans hV⟩)⟩
    · exact ⟨(x, v), (rising_mem (hx.trans hX) (hy.trans hY)).2
        (Or.inr ⟨rfl, h₂, hv.trans hY⟩), (rising_mem (hu.trans hU) (hv.trans hV)).2
        (Or.inl ⟨h₁, hx.trans hU, rfl⟩)⟩

private theorem falling_cross {x y u v : ℕ} :
    (pathPoints (falling x y) ∩ pathPoints (falling u v)).Nonempty ↔
      (x ≤ u ∧ v ≤ y) ∨ (u ≤ x ∧ y ≤ v) := by
  constructor
  · rintro ⟨⟨a, b⟩, ha, hb⟩
    rw [falling_mem] at ha hb
    omega
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨(x, v), falling_mem.2 (Or.inr ⟨rfl, h₂⟩),
        falling_mem.2 (Or.inl ⟨h₁, rfl⟩)⟩
    · exact ⟨(u, y), falling_mem.2 (Or.inl ⟨h₁, rfl⟩),
        falling_mem.2 (Or.inr ⟨rfl, h₂⟩)⟩

private theorem opposite_cross {x y X Y u v : ℕ} (hx : x < u) (hy : y < v)
    (hX : x ≤ X) (hY : y ≤ Y) :
    (pathPoints (rising x y X Y) ∩ pathPoints (falling u v)).Nonempty ↔
      u ≤ X ∨ v ≤ Y := by
  constructor
  · rintro ⟨⟨a, b⟩, ha, hb⟩
    rw [rising_mem hX hY] at ha
    rw [falling_mem] at hb
    omega
  · rintro (h | h)
    · exact ⟨(u, y), (rising_mem hX hY).2 (Or.inl ⟨hx.le, h, rfl⟩),
        falling_mem.2 (Or.inr ⟨rfl, hy.le⟩)⟩
    · exact ⟨(x, v), (rising_mem hX hY).2 (Or.inr ⟨rfl, hy.le, h⟩),
        falling_mem.2 (Or.inl ⟨hx.le, rfl⟩)⟩

private theorem rising_corner {x y X Y u v U V : ℕ} (hx : x ≤ X) (hy : y ≤ Y)
    (hu : u ≤ U) (hv : v ≤ V)
    (h : pathPoints (rising x y X Y) = pathPoints (rising u v U V)) : x = u ∧ y = v := by
  have h₁ := (rising_mem (a := x) (b := y) hx hy).2 (Or.inl ⟨le_rfl, hx, rfl⟩)
  have h₂ := (rising_mem (a := u) (b := v) hu hv).2 (Or.inl ⟨le_rfl, hu, rfl⟩)
  rw [h, rising_mem hu hv] at h₁
  rw [← h, rising_mem hx hy] at h₂
  omega

private theorem falling_corner {x y u v : ℕ}
    (h : pathPoints (falling x y) = pathPoints (falling u v)) : x = u ∧ y = v := by
  have h₁ := (falling_mem (x := x) (y := y) (a := x) (b := y)).2 (Or.inl ⟨le_rfl, rfl⟩)
  have h₂ := (falling_mem (x := u) (y := v) (a := u) (b := v)).2 (Or.inl ⟨le_rfl, rfl⟩)
  rw [h, falling_mem] at h₁
  rw [← h, falling_mem] at h₂
  omega

private theorem rising_ne_falling {x y X Y u v : ℕ} (hx : 0 < x) (hX : x ≤ X) (hY : y ≤ Y) :
    pathPoints (rising x y X Y) ≠ pathPoints (falling u v) := by
  intro h
  have hb := (falling_mem (x := u) (y := v) (a := 0) (b := v)).2 (Or.inl ⟨Nat.zero_le _, rfl⟩)
  rw [← h, rising_mem hX hY] at hb
  omega

private abbrev Vertex (n m : ℕ) := Fin n ⊕ (Fin m ⊕ Fin m)

private abbrev original {n m : ℕ} (i : Fin n) : Vertex n m := .inl i
private abbrev leftCopy {n m : ℕ} (e : Fin m) : Vertex n m := .inr (.inl e)
private abbrev rightCopy {n m : ℕ} (e : Fin m) : Vertex n m := .inr (.inr e)

private def enlargedAdj {n : ℕ} (es : List (ℕ × ℕ)) :
    Vertex n es.length → Vertex n es.length → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr (.inl e) | .inr (.inl e), .inl i => i.val ≠ es[e].1
  | .inl i, .inr (.inr e) | .inr (.inr e), .inl i => i.val ≠ es[e].2
  | .inr (.inl e), .inr (.inl f) | .inr (.inr e), .inr (.inr f)
  | .inr (.inl e), .inr (.inr f) | .inr (.inr e), .inr (.inl f) => e ≠ f

private theorem enlargedAdj_comm {n : ℕ} (es : List (ℕ × ℕ)) (u v : Vertex n es.length) :
    enlargedAdj es u v ↔ enlargedAdj es v u := by
  rcases u with i | (e | e) <;> rcases v with j | (f | f) <;> simp [enlargedAdj, ne_comm]

private theorem enlargedAdj_ne {n : ℕ} {es : List (ℕ × ℕ)} {u v : Vertex n es.length}
    (h : enlargedAdj es u v) : u ≠ v := by
  rintro rfl
  rcases u with i | (e | e) <;> simp [enlargedAdj] at h

private theorem digit_lt {s a b i j : ℕ} (hab : a < b) (hi : i < s) :
    s * a + i < s * b + j := by
  have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt hab)
  rw [Nat.mul_succ] at this
  omega

private theorem digit_inj {s a b i j : ℕ} (hi : i < s) (hj : j < s)
    (h : s * a + i = s * b + j) : a = b ∧ i = j := by
  rcases lt_trichotomy a b with hl | rfl | hg
  · exact (ne_of_lt (digit_lt (j := j) hl hi) h).elim
  · omega
  · exact (ne_of_lt (digit_lt (j := i) hg hj) h.symm).elim

-- The low coordinates locate the original endpoint. The offsets distinguish paths in one cell.
private def lowCorner (n m i p q : ℕ) : ℕ × ℕ :=
  ((m + 1) * i + p + 1, (m + 1) * (n - i) + q + 1)

private def lowLimit (n m : ℕ) : ℕ := (m + 1) * (n + 1) + 1

private theorem lowCorner_le {n m i p q : ℕ} (hi : i ≤ n) (hp : p ≤ m) (hq : q ≤ m) :
    (lowCorner n m i p q).1 ≤ lowLimit n m ∧ (lowCorner n m i p q).2 ≤ lowLimit n m := by
  unfold lowCorner lowLimit
  dsimp only
  have h₁ := digit_lt (j := 0) (s := m + 1) (a := i) (b := n + 1) (i := p)
    (by omega) (by omega)
  have h₂ := digit_lt (j := 0) (s := m + 1) (a := n - i) (b := n + 1) (i := q)
    (by omega) (by omega)
  omega

private theorem lowCorner_order {n m i j p q r t : ℕ}
    (hi : i < j) (hj : j ≤ n) (hp : p ≤ m) (ht : t ≤ m) :
    (lowCorner n m i p q).1 < (lowCorner n m j r t).1 ∧
      (lowCorner n m j r t).2 < (lowCorner n m i p q).2 := by
  unfold lowCorner
  dsimp only
  have h₁ := digit_lt (s := m + 1) (i := p) (j := r) hi (by omega)
  have h₂ := digit_lt (s := m + 1) (a := n - j) (b := n - i) (i := t) (j := q)
    (by omega) (by omega)
  omega

private def highKey (es : List (ℕ × ℕ)) (e : Fin es.length) : ℕ :=
  (es.length + 1) * es[e].2 + (e.val + 1)

private theorem highKey_inj (es : List (ℕ × ℕ)) : Function.Injective (highKey es) := by
  intro e f h
  unfold highKey at h
  have he := e.isLt
  have hf := f.isLt
  exact Fin.ext (by have := (digit_inj (by omega) (by omega) h).2; omega)

private def highCorner (n : ℕ) (es : List (ℕ × ℕ)) (e : Fin es.length) : ℕ × ℕ :=
  (lowLimit n es.length + highKey es e, 2 * lowLimit n es.length - highKey es e)

private theorem highKey_bounds {n : ℕ} {es : List (ℕ × ℕ)}
    (e : Fin es.length) (he : es[e].2 < n) :
    0 < highKey es e ∧ highKey es e < lowLimit n es.length := by
  have h := digit_lt (s := es.length + 1) (j := 0) (b := n + 1)
    (i := e.val + 1) (a := es[e].2) (by omega) (by have := e.isLt; omega)
  unfold highKey lowLimit
  omega

private def originalReach (n m i : ℕ) : ℕ × ℕ :=
  (lowLimit n m + (m + 1) * i, 2 * lowLimit n m - (m + 1) * (i + 1))

private theorem originalReach_le {n m i : ℕ} (hi : i < n) :
    lowLimit n m ≤ (originalReach n m i).1 ∧ lowLimit n m ≤ (originalReach n m i).2 := by
  have h := Nat.mul_le_mul_left (m + 1) (show i + 1 ≤ n + 1 by omega)
  unfold originalReach lowLimit
  omega

private theorem originalReach_cross {n : ℕ} {es : List (ℕ × ℕ)} (e : Fin es.length)
    (i : Fin n) (he : es[e].2 < n) :
    (highCorner n es e).1 ≤ (originalReach n es.length i.val).1 ∨
      (highCorner n es e).2 ≤ (originalReach n es.length i.val).2 ↔ i.val ≠ es[e].2 := by
  obtain ⟨hk, hK⟩ := highKey_bounds e he
  have hi := i.isLt
  have hM := Nat.mul_le_mul_left (es.length + 1) (show i.val + 1 ≤ n + 1 by omega)
  have hML : (es.length + 1) * (i.val + 1) < lowLimit n es.length := by
    unfold lowLimit
    omega
  unfold highCorner originalReach
  dsimp only
  rcases lt_trichotomy es[e].2 i.val with h | h | h
  · have h' := digit_lt (s := es.length + 1) (i := e.val + 1) (j := 0) h
      (by have := e.isLt; omega)
    change highKey es e < (es.length + 1) * i.val + 0 at h'
    omega
  · have h' : (es.length + 1) * (i.val + 1) = (es.length + 1) * i.val + es.length + 1 := by
      rw [Nat.mul_succ]
      omega
    have h'' := e.isLt
    unfold highKey at hk hK ⊢
    rw [h] at hk hK ⊢
    omega
  · have h' := Nat.mul_le_mul_left (es.length + 1) (show i.val + 1 ≤ es[e].2 by omega)
    unfold highKey at hk hK ⊢
    omega

private def extend (c r : ℕ × ℕ) : BendPath := rising c.1 c.2 r.1 r.2

private def paths {n : ℕ} (es : List (ℕ × ℕ)) : Vertex n es.length → BendPath
  | .inl i => extend (lowCorner n es.length i.val 0 0) (originalReach n es.length i.val)
  | .inr (.inl e) => extend (lowCorner n es.length es[e].1 (e.val + 1) (es.length - e.val))
      ((highCorner n es e).1 - 1, (highCorner n es e).2 - 1)
  | .inr (.inr e) => falling (highCorner n es e).1 (highCorner n es e).2

private theorem paths_valid {n : ℕ} (es : List (ℕ × ℕ)) (v : Vertex n es.length) :
    IsBendPath (paths es v) := by
  rcases v with i | (e | e) <;> simp [paths, extend, rising, falling, IsBendPath]

section

variable {n : ℕ} {es : List (ℕ × ℕ)}

local notation "μ" => es.length
local notation "boundCoord" => lowLimit n es.length

private def origCorner (i : Fin n) := lowCorner n μ i.val 0 0

private def copyCorner (e : Fin μ) := lowCorner n μ es[e].1 (e.val + 1) (μ - e.val)

private def copyReach (e : Fin μ) : ℕ × ℕ :=
  ((highCorner n es e).1 - 1, (highCorner n es e).2 - 1)

private theorem origCorner_le (i : Fin n) :
    (origCorner (es := es) i).1 ≤ boundCoord ∧ (origCorner (es := es) i).2 ≤ boundCoord :=
  lowCorner_le i.isLt.le (Nat.zero_le _) (Nat.zero_le _)

private theorem copyCorner_le (e : Fin μ) (he : es[e].1 < n) :
    (copyCorner (n := n) e).1 ≤ boundCoord ∧ (copyCorner (n := n) e).2 ≤ boundCoord :=
  lowCorner_le he.le e.isLt (Nat.sub_le _ _)

private theorem highCorner_gt (e : Fin μ) (he : es[e].2 < n) :
    boundCoord < (highCorner n es e).1 ∧ boundCoord < (highCorner n es e).2 := by
  obtain ⟨h₁, h₂⟩ := highKey_bounds e he
  unfold highCorner
  omega

private theorem copyReach_le (e : Fin μ) (he : es[e].2 < n) :
    boundCoord ≤ (copyReach (n := n) e).1 ∧ boundCoord ≤ (copyReach (n := n) e).2 := by
  obtain ⟨h₁, h₂⟩ := highCorner_gt e he
  unfold copyReach
  omega

private def crosses (p q : ℕ × ℕ) : Prop :=
  (p.1 ≤ q.1 ∧ q.2 ≤ p.2) ∨ (q.1 ≤ p.1 ∧ p.2 ≤ q.2)

private theorem orig_cross (i j : Fin n) (hij : i ≠ j) :
    crosses (origCorner (es := es) i) (origCorner (es := es) j) := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · obtain ⟨a, b⟩ := lowCorner_order (m := μ) (q := 0) (r := 0) h j.isLt.le
      (Nat.zero_le _) (Nat.zero_le _)
    exact Or.inl ⟨a.le, b.le⟩
  · obtain ⟨a, b⟩ := lowCorner_order (m := μ) (q := 0) (r := 0) h i.isLt.le
      (Nat.zero_le _) (Nat.zero_le _)
    exact Or.inr ⟨a.le, b.le⟩

private theorem orig_copy_cross (i : Fin n) (e : Fin μ) (he : es[e].1 < n) :
    crosses (origCorner (es := es) i) (copyCorner (n := n) e) ↔ i.val ≠ es[e].1 := by
  have hidx := e.isLt
  rcases lt_trichotomy i.val es[e].1 with h | h | h
  · obtain ⟨a, b⟩ := lowCorner_order (q := 0) (r := e.val + 1) h he.le
      (Nat.zero_le μ) (Nat.sub_le μ e.val)
    exact iff_of_true (Or.inl ⟨a.le, b.le⟩) h.ne
  · unfold crosses origCorner copyCorner lowCorner
    dsimp only
    rw [h]
    omega
  · obtain ⟨a, b⟩ := lowCorner_order (q := μ - e.val) (r := 0) h i.isLt.le hidx
      (Nat.zero_le μ)
    exact iff_of_true (Or.inr ⟨a.le, b.le⟩) h.ne.symm

private theorem copy_copy_cross (e f : Fin μ) (he : es[e].1 < n) (hf : es[f].1 < n) :
    crosses (copyCorner (n := n) e) (copyCorner (n := n) f) := by
  have he' := e.isLt
  have hf' := f.isLt
  rcases lt_trichotomy es[e].1 es[f].1 with h | h | h
  · obtain ⟨a, b⟩ := lowCorner_order (q := μ - e.val) (r := f.val + 1) h hf.le he'
      (Nat.sub_le μ f.val)
    exact Or.inl ⟨a.le, b.le⟩
  · unfold crosses copyCorner lowCorner
    dsimp only
    rw [h]
    omega
  · obtain ⟨a, b⟩ := lowCorner_order (q := μ - f.val) (r := e.val + 1) h he.le hf'
      (Nat.sub_le μ e.val)
    exact Or.inr ⟨a.le, b.le⟩

private theorem path_intersections (hb : ∀ e : Fin μ, es[e].1 < n ∧ es[e].2 < n)
    {u v : Vertex n μ} (hne : u ≠ v) :
    (pathPoints (paths es u) ∩ pathPoints (paths es v)).Nonempty ↔ enlargedAdj es u v := by
  have old₁ := fun i : Fin n => origCorner_le (es := es) i
  have old₂ := fun i : Fin n => originalReach_le (m := μ) i.isLt
  have new₁ := fun e => copyCorner_le e (hb e).1
  have new₂ := fun e => copyReach_le (n := n) e (hb e).2
  have high := fun e => highCorner_gt e (hb e).2
  have oo (i j : Fin n) (hij : i ≠ j) :
      (pathPoints (paths es (original (m := μ) i)) ∩
        pathPoints (paths es (original (m := μ) j))).Nonempty := by
    apply (rising_cross (old₁ i).1 (old₁ i).2 (old₁ j).1 (old₁ j).2
      (old₂ i).1 (old₂ i).2 (old₂ j).1 (old₂ j).2).2
    exact orig_cross i j hij
  have ol (i : Fin n) (e : Fin μ) :
      (pathPoints (paths (n := n) es (original i)) ∩
        pathPoints (paths (n := n) es (leftCopy e))).Nonempty ↔ i.val ≠ es[e].1 := by
    exact (rising_cross (old₁ i).1 (old₁ i).2 (new₁ e).1 (new₁ e).2
      (old₂ i).1 (old₂ i).2 (new₂ e).1 (new₂ e).2).trans (orig_copy_cross i e (hb e).1)
  have ore (i : Fin n) (e : Fin μ) :
      (pathPoints (paths (n := n) es (original i)) ∩
        pathPoints (paths (n := n) es (rightCopy e))).Nonempty ↔ i.val ≠ es[e].2 := by
    exact (opposite_cross ((old₁ i).1.trans_lt (high e).1) ((old₁ i).2.trans_lt (high e).2)
      ((old₁ i).1.trans (old₂ i).1) ((old₁ i).2.trans (old₂ i).2)).trans
        (originalReach_cross e i (hb e).2)
  have ll (e f : Fin μ) :
      (pathPoints (paths (n := n) es (leftCopy e)) ∩
        pathPoints (paths (n := n) es (leftCopy f))).Nonempty := by
    apply (rising_cross (new₁ e).1 (new₁ e).2 (new₁ f).1 (new₁ f).2
      (new₂ e).1 (new₂ e).2 (new₂ f).1 (new₂ f).2).2
    exact copy_copy_cross e f (hb e).1 (hb f).1
  have lr (e f : Fin μ) :
      (pathPoints (paths (n := n) es (leftCopy e)) ∩
        pathPoints (paths (n := n) es (rightCopy f))).Nonempty ↔ e ≠ f := by
    refine (opposite_cross ((new₁ e).1.trans_lt (high f).1) ((new₁ e).2.trans_lt (high f).2)
      ((new₁ e).1.trans (new₂ e).1) ((new₁ e).2.trans (new₂ e).2)).trans ?_
    obtain ⟨he, hE⟩ := highKey_bounds e (hb e).2
    obtain ⟨hf, hF⟩ := highKey_bounds f (hb f).2
    simp only [highCorner, copyReach]
    constructor
    · rintro h rfl
      omega
    · intro h
      have hh : highKey es e ≠ highKey es f := fun heq => h (highKey_inj es heq)
      omega
  have rr (e f : Fin μ) :
      (pathPoints (paths (n := n) es (rightCopy e)) ∩
        pathPoints (paths (n := n) es (rightCopy f))).Nonempty := by
    apply falling_cross.mpr
    simp only [highCorner]
    omega
  rcases u with i | (e | e) <;> rcases v with j | (f | f)
  · have h : i ≠ j := fun h => hne (congrArg Sum.inl h)
    exact iff_of_true (oo i j h) h
  · exact ol i f
  · exact ore i f
  · rw [Set.inter_comm]
    exact ol j e
  · have h : e ≠ f := fun h => hne (congrArg leftCopy h)
    exact iff_of_true (ll e f) h
  · exact lr e f
  · rw [Set.inter_comm]
    exact ore j e
  · rw [Set.inter_comm]
    exact (lr f e).trans ne_comm
  · have h : e ≠ f := fun h => hne (congrArg rightCopy h)
    exact iff_of_true (rr e f) h

private theorem paths_injective (hb : ∀ e : Fin μ, es[e].1 < n ∧ es[e].2 < n) :
    Function.Injective (fun u : Vertex n μ => pathPoints (paths es u)) := by
  have old₁ := fun i : Fin n => origCorner_le (es := es) i
  have old₂ := fun i : Fin n => originalReach_le (m := μ) i.isLt
  have new₁ := fun e => copyCorner_le e (hb e).1
  have new₂ := fun e => copyReach_le (n := n) e (hb e).2
  have rise₁ (i : Fin n) : (origCorner (es := es) i).1 ≤ (originalReach n μ i.val).1 ∧
      (origCorner (es := es) i).2 ≤ (originalReach n μ i.val).2 :=
    ⟨(old₁ i).1.trans (old₂ i).1, (old₁ i).2.trans (old₂ i).2⟩
  have rise₂ (e : Fin μ) : (copyCorner (n := n) e).1 ≤ (copyReach (n := n) e).1 ∧
      (copyCorner (n := n) e).2 ≤ (copyReach (n := n) e).2 :=
    ⟨(new₁ e).1.trans (new₂ e).1, (new₁ e).2.trans (new₂ e).2⟩
  have oo (i j : Fin n) (h : pathPoints (paths es (original (m := μ) i)) =
      pathPoints (paths es (original j))) : i = j := by
    have he := (rising_corner (rise₁ i).1 (rise₁ i).2 (rise₁ j).1 (rise₁ j).2 h).1
    change (μ + 1) * i.val + 0 + 1 = (μ + 1) * j.val + 0 + 1 at he
    have hx : (μ + 1) * i.val + 0 = (μ + 1) * j.val + 0 := by omega
    exact Fin.ext (digit_inj (Nat.zero_lt_succ μ) (Nat.zero_lt_succ μ) hx).1
  have ol (i : Fin n) (e : Fin μ) :
      pathPoints (paths es (original i)) ≠ pathPoints (paths (n := n) es (leftCopy e)) := by
    intro h
    have he := (rising_corner (rise₁ i).1 (rise₁ i).2 (rise₂ e).1 (rise₂ e).2 h).1
    have hidx := e.isLt
    change (μ + 1) * i.val + 0 + 1 = (μ + 1) * es[e].1 + (e.val + 1) + 1 at he
    exact Nat.succ_ne_zero e.val
      (digit_inj (Nat.zero_lt_succ μ) (by omega) (by omega :
        (μ + 1) * i.val + 0 = (μ + 1) * es[e].1 + (e.val + 1))).2.symm
  have ore (i : Fin n) (e : Fin μ) :
      pathPoints (paths es (original (m := μ) i)) ≠ pathPoints (paths (n := n) es (rightCopy e)) :=
    rising_ne_falling (by change 0 < (μ + 1) * i.val + 0 + 1; omega)
      (rise₁ i).1 (rise₁ i).2
  have ll (e f : Fin μ) (h : pathPoints (paths (n := n) es (leftCopy e)) =
      pathPoints (paths (n := n) es (leftCopy f))) : e = f := by
    have he := (rising_corner (rise₂ e).1 (rise₂ e).2 (rise₂ f).1 (rise₂ f).2 h).1
    have h₁ := e.isLt
    have h₂ := f.isLt
    change (μ + 1) * es[e].1 + (e.val + 1) + 1 =
      (μ + 1) * es[f].1 + (f.val + 1) + 1 at he
    apply Fin.ext
    have hd := (digit_inj (by omega) (by omega) (by omega :
      (μ + 1) * es[e].1 + (e.val + 1) = (μ + 1) * es[f].1 + (f.val + 1))).2
    omega
  have lr (e f : Fin μ) :
      pathPoints (paths (n := n) es (leftCopy e)) ≠ pathPoints (paths (n := n) es (rightCopy f)) :=
    rising_ne_falling (by change 0 < (μ + 1) * es[e].1 + (e.val + 1) + 1; omega)
      (rise₂ e).1 (rise₂ e).2
  have rr (e f : Fin μ) (h : pathPoints (paths (n := n) es (rightCopy e)) =
      pathPoints (paths (n := n) es (rightCopy f))) : e = f := by
    have he := (falling_corner h).1
    change boundCoord + highKey es e = boundCoord + highKey es f at he
    exact highKey_inj es (by omega)
  intro u v h
  rcases u with i | (e | e) <;> rcases v with j | (f | f)
  · exact congrArg original (oo i j h)
  · exact (ol i f h).elim
  · exact (ore i f h).elim
  · exact (ol j e h.symm).elim
  · exact congrArg leftCopy (ll e f h)
  · exact (lr e f h).elim
  · exact (ore j e h.symm).elim
  · exact (lr f e h.symm).elim
  · exact congrArg rightCopy (rr e f h)

end

private abbrev RawVertex := Fin 3 × ℕ

private def rawVertices (n m : ℕ) : List RawVertex :=
  (List.range n).map (0, ·) ++ ((List.range m).map (1, ·) ++ (List.range m).map (2, ·))

private def rawOf {n m : ℕ} : Vertex n m → RawVertex
  | .inl i => (0, i)
  | .inr (.inl i) => (1, i)
  | .inr (.inr i) => (2, i)

private def vertexIndex {n m : ℕ} : Vertex n m ≃ Fin (n + (m + m)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

private def rawIndex (n m : ℕ) (u : RawVertex) :=
  if u.1 = 0 then u.2 else if u.1 = 1 then n + u.2 else n + m + u.2

private theorem rawIndex_rawOf {n m : ℕ} (u : Vertex n m) :
    rawIndex n m (rawOf u) = (vertexIndex u).val := by
  rcases u with i | (i | i) <;>
    simp [rawIndex, rawOf, vertexIndex, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Nat.add_comm, Nat.add_left_comm]

private theorem rawOf_mem {n m : ℕ} (u : Vertex n m) : rawOf u ∈ rawVertices n m := by
  rcases u with i | (i | i) <;> simp [rawOf, rawVertices, i.isLt]

private theorem exists_rawOf {n m : ℕ} {u : RawVertex} (hu : u ∈ rawVertices n m) :
    ∃ v : Vertex n m, rawOf v = u := by
  simp only [rawVertices, List.mem_append, List.mem_map, List.mem_range] at hu
  rcases hu with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨original ⟨i, hi⟩, rfl⟩
  · exact ⟨leftCopy ⟨i, hi⟩, rfl⟩
  · exact ⟨rightCopy ⟨i, hi⟩, rfl⟩

private theorem rawIndex_inj {n m : ℕ} {a b : RawVertex} (ha : a ∈ rawVertices n m)
    (hb : b ∈ rawVertices n m) (h : rawIndex n m a = rawIndex n m b) : a = b := by
  obtain ⟨u, rfl⟩ := exists_rawOf ha
  obtain ⟨v, rfl⟩ := exists_rawOf hb
  rw [rawIndex_rawOf, rawIndex_rawOf] at h
  exact congrArg rawOf (vertexIndex.injective (Fin.ext h))

private theorem rawVertices_nodup (n m : ℕ) : (rawVertices n m).Nodup := by
  simp only [rawVertices, List.nodup_append', List.nodup_map_iff (Prod.mk_right_injective _),
    List.nodup_range, true_and]
  simp [List.disjoint_left, List.mem_map]

private def rawAdj (es : List (ℕ × ℕ)) (u v : RawVertex) : Bool :=
  if u.1 = v.1 then true
  else if u.1 = 0 then
    if v.1 = 1 then !(decide (u.2 = (es[v.2]?.getD (0, 0)).1))
    else !(decide (u.2 = (es[v.2]?.getD (0, 0)).2))
  else !(decide (u.2 = v.2))

private theorem rawAdj_spec {n : ℕ} {es : List (ℕ × ℕ)} {u v : Vertex n es.length}
    (h : rawIndex n es.length (rawOf u) < rawIndex n es.length (rawOf v)) :
    rawAdj es (rawOf u) (rawOf v) = true ↔ enlargedAdj es u v := by
  rcases u with i | (i | i) <;> rcases v with j | (j | j)
  · exact iff_of_true rfl (fun heq => by subst j; exact lt_irrefl _ h)
  · change (!decide (i.val = (es[j.val]?.getD (0, 0)).1)) = true ↔ i.val ≠ es[j].1
    simp
  · change (!decide (i.val = (es[j.val]?.getD (0, 0)).2)) = true ↔ i.val ≠ es[j].2
    simp
  · change n + i.val < j.val at h
    have := j.isLt
    omega
  · exact iff_of_true rfl (fun heq => by subst j; exact lt_irrefl _ h)
  · change (!decide (i.val = j.val)) = true ↔ i ≠ j
    simp [Fin.ext_iff]
  · change n + es.length + i.val < j.val at h
    have := j.isLt
    omega
  · change n + es.length + i.val < n + j.val at h
    have := j.isLt
    omega
  · exact iff_of_true rfl (fun heq => by subst j; exact lt_irrefl _ h)

private def emitEdge (n : ℕ) (es : List (ℕ × ℕ)) (u v : RawVertex) : List (ℕ × ℕ) :=
  let i := rawIndex n es.length u
  let j := rawIndex n es.length v
  if i < j ∧ rawAdj es u v = true then [(i, j)] else []

private def enlargedEdges (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let vs := rawVertices n es.length
  (vs.product vs).flatMap fun (u, v) => emitEdge n es u v

private theorem mem_enlargedEdges {n : ℕ} {es : List (ℕ × ℕ)} {a b : ℕ} :
    (a, b) ∈ enlargedEdges n es ↔ ∃ u v : Vertex n es.length,
      (vertexIndex u).val = a ∧ (vertexIndex v).val = b ∧ a < b ∧ enlargedAdj es u v := by
  simp only [enlargedEdges, List.mem_flatMap]
  constructor
  · rintro ⟨⟨p, q⟩, hpq, hm⟩
    obtain ⟨hp, hq⟩ := List.mem_product.mp hpq
    obtain ⟨u, rfl⟩ := exists_rawOf hp
    obtain ⟨v, rfl⟩ := exists_rawOf hq
    dsimp only [emitEdge] at hm
    split at hm
    · rename_i h
      obtain ⟨rfl, rfl⟩ : a = rawIndex n es.length (rawOf u) ∧
          b = rawIndex n es.length (rawOf v) := by
        simpa only [List.mem_singleton, Prod.mk.injEq] using hm
      exact ⟨u, v, (rawIndex_rawOf u).symm, (rawIndex_rawOf v).symm, h.1, (rawAdj_spec h.1).1 h.2⟩
    · simp at hm
  · rintro ⟨u, v, rfl, rfl, hlt, hadj⟩
    have h : rawIndex n es.length (rawOf u) < rawIndex n es.length (rawOf v) := by
      simpa only [rawIndex_rawOf] using hlt
    refine ⟨(rawOf u, rawOf v), List.mem_product.mpr ⟨rawOf_mem u, rawOf_mem v⟩, ?_⟩
    dsimp only [emitEdge]
    rw [ite_eq_left ⟨h, (rawAdj_spec h).2 hadj⟩]
    simp [rawIndex_rawOf]

private theorem enlargedEdges_nodup (n : ℕ) (es : List (ℕ × ℕ)) :
    (enlargedEdges n es).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨?_, ((rawVertices_nodup n es.length).product (rawVertices_nodup n es.length)).imp_of_mem
    ?_⟩
  · rintro ⟨u, v⟩ _
    change (emitEdge n es u v).Nodup
    dsimp only [emitEdge]
    split <;> simp
  · rintro ⟨u, v⟩ ⟨u', v'⟩ h₁ h₂ hne ⟨a, b⟩ ha hb
    simp only [List.mem_product] at h₁ h₂
    have eq {x y : RawVertex} (h : (a, b) ∈ emitEdge n es x y) :
        a = rawIndex n es.length x ∧ b = rawIndex n es.length y := by
      dsimp only [emitEdge] at h
      split at h
      · simpa only [List.mem_singleton, Prod.mk.injEq] using h
      · contradiction
    exact hne (Prod.ext (rawIndex_inj h₁.1 h₂.1 ((eq ha).1.symm.trans (eq hb).1))
      (rawIndex_inj h₁.2 h₂.2 ((eq ha).2.symm.trans (eq hb).2)))

private def enlarged (n k : ℕ) (es : List (ℕ × ℕ)) : CliqueBOneVPGInstance :=
  (n + (es.length + es.length), enlargedEdges n es, k + es.length)

private theorem enlarged_spec {n k : ℕ} {es : List (ℕ × ℕ)} (u v : Vertex n es.length) :
    (Graph (enlarged n k es)).Adj (vertexIndex u) (vertexIndex v) ↔ enlargedAdj es u v := by
  change (vertexIndex u ≠ vertexIndex v ∧
    (((vertexIndex u).val, (vertexIndex v).val) ∈ enlargedEdges n es ∨
      ((vertexIndex v).val, (vertexIndex u).val) ∈ enlargedEdges n es)) ↔ _
  constructor
  · rintro ⟨_, h | h⟩
    · obtain ⟨a, b, ha, hb, _, hab⟩ := mem_enlargedEdges.mp h
      obtain rfl : a = u := vertexIndex.injective (Fin.ext ha)
      obtain rfl : b = v := vertexIndex.injective (Fin.ext hb)
      exact hab
    · obtain ⟨a, b, ha, hb, _, hab⟩ := mem_enlargedEdges.mp h
      obtain rfl : a = v := vertexIndex.injective (Fin.ext ha)
      obtain rfl : b = u := vertexIndex.injective (Fin.ext hb)
      exact (enlargedAdj_comm es _ _).1 hab
  · intro h
    have hne : vertexIndex u ≠ vertexIndex v :=
      fun he => enlargedAdj_ne h (vertexIndex.injective he)
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hl | hl
    · exact Or.inl (mem_enlargedEdges.mpr ⟨u, v, rfl, rfl, hl, h⟩)
    · exact Or.inr (mem_enlargedEdges.mpr ⟨v, u, rfl, rfl, hl, (enlargedAdj_comm es u v).1 h⟩)

private theorem enlarged_wellFormed {n k : ℕ} {es : List (ℕ × ℕ)}
    (hk : 0 < k + es.length) (hkn : k ≤ n) (hb : ∀ j : Fin es.length, es[j].1 < n ∧ es[j].2 < n) :
    WellFormed (enlarged n k es) := by
  refine ⟨⟨enlargedEdges_nodup n es, ?_⟩, hk, ?_, ?_⟩
  · rintro ⟨a, b⟩ h
    obtain ⟨u, v, hu, hv, hab, _⟩ := mem_enlargedEdges.mp h
    refine ⟨hu ▸ (vertexIndex u).isLt, hv ▸ (vertexIndex v).isLt, hab.ne, ?_⟩
    intro hr
    obtain ⟨_, _, _, _, hh, _⟩ := mem_enlargedEdges.mp hr
    exact hab.not_gt hh
  · change k + es.length ≤ n + (es.length + es.length)
    omega
  · refine ⟨paths es ∘ vertexIndex.symm, fun v => paths_valid _ _, ?_, ?_⟩
    · exact (paths_injective hb).comp vertexIndex.symm.injective
    · intro u v hne
      obtain ⟨u, rfl⟩ := vertexIndex.surjective u
      obtain ⟨v, rfl⟩ := vertexIndex.surjective v
      change (Graph (enlarged n k es)).Adj (vertexIndex u) (vertexIndex v) ↔
        (pathPoints (paths es (vertexIndex.symm (vertexIndex u))) ∩
          pathPoints (paths es (vertexIndex.symm (vertexIndex v)))).Nonempty
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact (enlarged_spec u v).trans
        (path_intersections hb (fun h => hne (congrArg vertexIndex h))).symm

private def Avoids {n : ℕ} (es : List (ℕ × ℕ)) (s : Finset (Fin n)) : Prop :=
  ∀ e : Fin es.length, ∀ a ∈ s, ∀ b ∈ s, a.val = es[e].1 → b.val ≠ es[e].2

private theorem enlarged_feasible {n k : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ j : Fin es.length, es[j].1 < n ∧ es[j].2 < n) :
    CliqueBOneVPGFeasible (enlarged n k es) ↔
      ∃ s : Finset (Fin n), k ≤ s.card ∧ Avoids es s := by
  classical
  let a (e : Fin es.length) : Fin n := ⟨es[e].1, (hb e).1⟩
  let b (e : Fin es.length) : Fin n := ⟨es[e].2, (hb e).2⟩
  constructor
  · rintro ⟨S, hS, hcl⟩
    let s := S.map vertexIndex.symm.toEmbedding
    let left := s.toRight.toLeft
    let right := s.toRight.toRight
    let old := s.toLeft
    have fromMap (u : Vertex n es.length) (hu : u ∈ s) : vertexIndex u ∈ S := by
      obtain ⟨w, hw, hwu⟩ := Finset.mem_map.mp hu
      have he : w = vertexIndex u := by
        simpa only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] using congrArg vertexIndex hwu
      exact he ▸ hw
    have hc : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → enlargedAdj es u v := by
      intro u hu v hv hn
      exact (enlarged_spec u v).1
        (hcl (fromMap u hu) (fromMap v hv) fun h => hn (vertexIndex.injective h))
    have emptyCopies (e : Fin es.length) (ha : a e ∈ old) (hb' : b e ∈ old) :
        e ∉ left ∧ e ∉ right := by
      constructor
      · intro he
        exact hc (original (a e)) (Finset.mem_toLeft.mp ha) (leftCopy e)
          (Finset.mem_toRight.mp (Finset.mem_toLeft.mp he)) (by simp) rfl
      · intro he
        exact hc (original (b e)) (Finset.mem_toLeft.mp hb') (rightCopy e)
          (Finset.mem_toRight.mp (Finset.mem_toRight.mp he)) (by simp) rfl
    have disj : Disjoint left right := by
      refine Finset.disjoint_left.mpr fun e he hf => ?_
      exact hc (leftCopy e) (Finset.mem_toRight.mp (Finset.mem_toLeft.mp he))
        (rightCopy e) (Finset.mem_toRight.mp (Finset.mem_toRight.mp hf)) (by simp) rfl
    let free := Finset.univ \ (left ∪ right)
    let removed := free.image a
    let keep := old \ removed
    have hsum : old.card + (left.card + right.card) = S.card := by
      rw [Finset.card_toLeft_add_card_toRight, Finset.card_toLeft_add_card_toRight]
      exact Finset.card_map _
    have hfree := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (left ∪ right))
    rw [Finset.card_union_of_disjoint disj, Finset.card_univ, Fintype.card_fin] at hfree
    have hrem : removed.card ≤ free.card := Finset.card_image_le
    have hold := Finset.card_le_card (s := old) (t := keep ∪ removed) (by
      intro i hi
      by_cases h : i ∈ removed
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, h⟩))
    have hkept := Finset.card_union_le keep removed
    refine ⟨keep, ?_, ?_⟩
    · change k + es.length ≤ S.card at hS
      change free.card + (left.card + right.card) = es.length at hfree
      omega
    · intro e i hi j hj he hf
      obtain rfl : i = a e := Fin.ext he
      obtain rfl : j = b e := Fin.ext hf
      obtain ⟨hl, hr⟩ := emptyCopies e (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hj).1
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨e, by simp [free, hl, hr], rfl⟩)
  · rintro ⟨s, hcard, hs⟩
    let f (e : Fin es.length) : Fin es.length ⊕ Fin es.length :=
      if a e ∈ s then .inr e else .inl e
    have hf : Function.Injective f := by
      intro e e' h
      by_cases he : a e ∈ s <;> by_cases he' : a e' ∈ s <;> simp_all [f]
    let t := Finset.univ.map (⟨f, hf⟩ : Fin es.length ↪ Fin es.length ⊕ Fin es.length)
    let S := (s.disjSum t).map vertexIndex.toEmbedding
    refine ⟨S, ?_, ?_⟩
    · change k + es.length ≤ S.card
      simpa [S, t, Finset.card_disjSum] using Nat.add_le_add_right hcard es.length
    have hm (w : Fin es.length ⊕ Fin es.length) : w ∈ t ↔ ∃ e, f e = w := by
      simp [t, Finset.mem_map]
    have hl {e : Fin es.length} (h : Sum.inl e ∈ t) : a e ∉ s := by
      obtain ⟨j, hj⟩ := (hm _).1 h
      by_cases h' : a j ∈ s
      · simp [f, h'] at hj
      · have he : j = e := by simpa [f, h'] using hj
        exact he ▸ h'
    have hr {e : Fin es.length} (h : Sum.inr e ∈ t) : a e ∈ s := by
      obtain ⟨j, hj⟩ := (hm _).1 h
      by_cases h' : a j ∈ s
      · have : j = e := by simpa [f, h'] using hj
        exact this ▸ h'
      · simp [f, h'] at hj
    intro u hu v hv huv
    obtain ⟨u, hU, rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v, hV, rfl⟩ := Finset.mem_map.mp hv
    apply (enlarged_spec u v).2
    have hvu : u ≠ v := fun he => huv (congrArg vertexIndex he)
    have oldLeft (i : Fin n) (hi : i ∈ s) (e : Fin es.length)
        (he : Sum.inl e ∈ t) : i.val ≠ es[e].1 :=
      fun hh => hl he ((show i = a e from Fin.ext hh) ▸ hi)
    have oldRight (i : Fin n) (hi : i ∈ s) (e : Fin es.length)
        (he : Sum.inr e ∈ t) : i.val ≠ es[e].2 := hs e (a e) (hr he) i hi rfl
    have diffCopy (e j : Fin es.length) (he : Sum.inl e ∈ t) (hj : Sum.inr j ∈ t) :
        e ≠ j := fun hh => hl he (hh ▸ hr hj)
    change u ∈ s.disjSum t at hU
    change v ∈ s.disjSum t at hV
    rcases u with i | (e | e) <;> rcases v with j | (g | g) <;>
      simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hU hV
    · exact fun h => hvu (congrArg original h)
    · exact oldLeft i hU g hV
    · exact oldRight i hU g hV
    · exact oldLeft j hV e hU
    · exact fun h => hvu (congrArg leftCopy h)
    · exact diffCopy e g hU hV
    · exact oldRight j hV e hU
    · exact (diffCopy g e hV hU).symm
    · exact fun h => hvu (congrArg rightCopy h)

/-! ### Generating the edge list in polynomial time -/

open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap StreamScan
open MetaMathlibExt.BitstringEncoding (bitDecode delimit length_delimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polyDecode polyEncode polyLengthLe polySize)
open Computability (encodeNat decodeNat decode_encodeNat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)



private noncomputable def reserve (p : Polynomial ℕ) (c fuel : (List Bool)) : (List Bool) :=
  List.replicate ((delimit c ++ fuel).length * p.eval ((delimit c ++ fuel).length)) false

private noncomputable def loopState (p : Polynomial ℕ) (c fuel out : (List Bool)) : (List Bool) :=
  delimit c ++ (delimit fuel ++ (delimit (reserve p c fuel) ++ out))

private def nextFuel (s : (List Bool)) : (List Bool) := (firstFrame (afterFrame s)).tail

private def finishLoop (s : (List Bool)) : (List Bool) := afterFrame (afterFrame (afterFrame s))

private noncomputable def loopUpdate (p : Polynomial ℕ) (f : (List Bool) → ℕ → (List Bool)) (s : (List Bool)) : (List Bool) :=
  let c := firstFrame s
  let fuel := nextFuel s
  loopState p c fuel (f c fuel.length ++ finishLoop s)

private noncomputable def loopStep (p : Polynomial ℕ) (f : (List Bool) → ℕ → (List Bool)) (s : (List Bool)) : (List Bool) :=
  if (firstFrame (afterFrame s)).isEmpty || !(decide ((loopUpdate p f s).length ≤ s.length))
  then s else loopUpdate p f s

private theorem polyLoopState (p : Polynomial ℕ) {c fuel out : (List Bool) → (List Bool)} (hc : IsPolyTime c)
    (hf : IsPolyTime fuel) (ho : IsPolyTime out) :
    IsPolyTime fun s => loopState p (c s) (fuel s) (out s) := by
  have hc' : IsPolyTime fun s => (delimit (c s) ++ fuel s) := polyPack hc hf
  have hsize := hc'.comp (polySize (Polynomial.X * p))
  simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_X] at hsize
  exact polyPack hc (polyPack hf (polyPack hsize ho))

private theorem loopStep_poly (p : Polynomial ℕ) {f : (List Bool) → ℕ → (List Bool)}
    (hf : IsPolyTime fun w => f (firstFrame w) (afterFrame w).length) :
    IsPolyTime (loopStep p f) := by
  have htail : IsPolyTime nextFuel := (polyAfterFrame.comp polyFirstFrame).comp polyTail
  have hchunk := (polyPack polyFirstFrame htail).comp hf
  have hup : IsPolyTime (loopUpdate p f) := by
    apply polyLoopState p polyFirstFrame htail
    refine polyAppend ?_ (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using hchunk
  exact polyIte
    (combine Bool.or ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty)
      (polyNotB ((polyPair (polyDecode polyEncode) hup).comp polyLengthLe))) (polyDecode polyEncode) hup

private theorem loopStep_length (p : Polynomial ℕ) (f : (List Bool) → ℕ → (List Bool)) (s : (List Bool)) :
    (loopStep p f s).length ≤ s.length := by
  unfold loopStep
  split
  · exact le_rfl
  · rename_i h
    by_contra hbad
    simp [hbad] at h

private theorem loopStep_cons (p : Polynomial ℕ) (f : (List Bool) → ℕ → (List Bool))
    (bound : ∀ w : (List Bool), (f (firstFrame w) (afterFrame w).length).length ≤ p.eval w.length)
    (c fuel out : (List Bool)) (b : Bool) :
    loopStep p f (loopState p c (b :: fuel) out) =
      loopState p c fuel (f c fuel.length ++ out) := by
  let w := delimit c ++ fuel
  have hlen : (delimit c ++ b :: fuel).length = w.length + 1 := by simp [w, Nat.add_assoc]
  have hchunk : (f c fuel.length).length ≤ p.eval w.length := by simpa [w] using bound w
  have hp : p.eval w.length ≤ p.eval (w.length + 1) :=
    TM2Composition.eval_mono p (Nat.le_succ w.length)
  have hmul : w.length * p.eval w.length ≤ w.length * p.eval (w.length + 1) :=
    Nat.mul_le_mul_left w.length hp
  have stateLength (r o : (List Bool)) : (loopState p c r o).length =
      2 * c.length + 1 + (2 * r.length + 1 +
        (2 * ((delimit c ++ r).length * p.eval ((delimit c ++ r).length)) + 1 + o.length)) := by
    simp only [loopState, reserve, List.length_append, length_delimit, List.length_replicate]
  have hbudget : (loopState p c fuel (f c fuel.length ++ out)).length ≤
      (loopState p c (b :: fuel) out).length := by
    have hout : (f c fuel.length ++ out).length = (f c fuel.length).length + out.length :=
      List.length_append
    rw [stateLength, stateLength, hlen, hout, List.length_cons]
    change 2 * c.length + 1 + (2 * fuel.length + 1 +
      (2 * (w.length * p.eval w.length) + 1 + ((f c fuel.length).length + out.length))) ≤ _
    have pays : w.length * p.eval w.length + (f c fuel.length).length ≤
        (w.length + 1) * p.eval (w.length + 1) := by
      rw [Nat.add_one_mul w.length]
      exact Nat.add_le_add hmul (hchunk.trans hp)
    omega
  have hu : loopUpdate p f (loopState p c (b :: fuel) out) =
      loopState p c fuel (f c fuel.length ++ out) := by
    simp [loopUpdate, nextFuel, finishLoop, loopState]
  have ht : (firstFrame (afterFrame (loopState p c (b :: fuel) out))).isEmpty = false := by
    simp [loopState]
  simp [loopStep, ht, hu, hbudget]

private theorem finishLoop_iterate (p : Polynomial ℕ) (f : (List Bool) → ℕ → (List Bool))
    (bound : ∀ w : (List Bool), (f (firstFrame w) (afterFrame w).length).length ≤ p.eval w.length)
    (c fuel out : (List Bool)) (t : ℕ) (ht : fuel.length ≤ t) :
    finishLoop ((loopStep p f)^[t] (loopState p c fuel out)) =
      (List.range fuel.length).flatMap (f c) ++ out := by
  induction t generalizing fuel out with
  | zero =>
    have h : fuel = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ht)
    simp [h, finishLoop, loopState]
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    cases fuel with
    | nil =>
      have h : loopStep p f (loopState p c [] out) = loopState p c [] out := by
        simp [loopStep, loopState]
      rw [h, ih [] out (Nat.zero_le _)]
    | cons b fuel =>
      rw [loopStep_cons p f bound, ih fuel _ (by simpa using ht)]
      simp only [List.length_cons, List.range_succ, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc]

private theorem polyEmitRange {f : (List Bool) → ℕ → (List Bool)}
    (hf : IsPolyTime fun w => f (firstFrame w) (afterFrame w).length)
    {c fuel : (List Bool) → (List Bool)} (hc : IsPolyTime c) (ht : IsPolyTime fuel) :
    IsPolyTime fun x => (List.range (fuel x).length).flatMap (f (c x)) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  have hl := (loopStep_poly p hf).iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits, Nat.add_zero]
    exact Nat.mul_le_mul_left 3 (loopStep_length p f s))
  have h := ((polyLoopState p hc ht (polyConst [])).comp hl).comp
    (polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame))
  convert h using 2 with x
  simp only [Function.comp_apply]
  change _ = finishLoop _
  rw [finishLoop_iterate p f hp, List.append_nil]
  simp only [length_bitEncode_bits, loopState, length_delimit, List.length_append]
  omega

private theorem polyCountBits : IsPolyTime (fun s : (List Bool) => encodeNat s.length) := by
  let comp := UnaryNat.component false
  apply Cslib.Complexity.Host.isPolyTime_reduction (c := comp)
    (cX := EmitSS.K.A) (cO := EmitSS.K.O) (gX := fun _ => EmitSS.U)
    (start := .emit .hv) (done := .done) (Equiv.refl Bool)
    _ (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl
  intro s
  let σ : (k : EmitSS.K) → List (EmitSS.Γ k) :=
    Function.update (fun _ => []) .A (s.map fun _ => EmitSS.U)
  obtain ⟨v, τ, hstep, hout, _⟩ := UnaryNat.run_raw s.length [] false σ
    (by simp [σ, MetaMathlibExt.TM2Program.cnt]) (by simp [σ]) (by simp [σ])
    (by simp [σ]) (by simp [σ])
  refine ⟨v, τ, ?_, ?_⟩
  · simpa [σ, comp, UnaryNat.component] using hstep
  · change τ .O = List.map id (encodeNat s.length)
    simpa using hout

private theorem polyFrameMarks : IsPolyTime frameMarks :=
  polyScan marksStep (fun _ => []) false

private def bankWidth (t : Fin 3) (c : (List Bool)) : (List Bool) :=
  if t = 0 then firstFrame c else frameMarks (afterFrame c)

private theorem polyBankWidth (t : Fin 3) : IsPolyTime (bankWidth t) := by
  unfold bankWidth
  split
  · exact polyFirstFrame
  · exact polyAfterFrame.comp polyFrameMarks

private def indexBits (t : Fin 3) (c : (List Bool)) (i : ℕ) : (List Bool) :=
  encodeNat (rawIndex (firstFrame c).length (frameMarks (afterFrame c)).length (t, i))

private theorem polyIndexBits (t : Fin 3) {c i : (List Bool) → (List Bool)} (hc : IsPolyTime c)
    (hi : IsPolyTime i) : IsPolyTime fun s => indexBits t (c s) (i s).length := by
  let hn := (hc.comp polyFirstFrame).comp polyCountBits
  let hm := (hc.comp (polyAfterFrame.comp polyFrameMarks)).comp polyCountBits
  have hi' := hi.comp polyCountBits
  by_cases h₀ : t = 0
  · simpa [indexBits, rawIndex, h₀, Function.comp_def] using hi'
  by_cases h₁ : t = 1
  · simpa [indexBits, rawIndex, h₀, h₁, Function.comp_def, decode_encodeNat] using
      polyEncodeAdd hn hi'
  · simpa [indexBits, rawIndex, h₀, h₁, Function.comp_def, decode_encodeNat] using
      polyEncodeAdd (polyEncodeAdd hn hm) hi'

private def cellFlag (t u : Fin 3) (c : (List Bool)) (i j : ℕ) : Bool :=
  if t = u then true else
  if t = 0 then
    let w := frameAt (encodeNat j) (afterFrame c)
    !(decide (i = decodeNat (if u = 1 then firstFrame w else afterFrame w)))
  else !(decide (i = j))

private theorem polyCellFlag (t u : Fin 3) {c i j : (List Bool) → (List Bool)}
    (hc : IsPolyTime c) (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime fun s => cellFlag t u (c s) (i s).length (j s).length := by
  have hi' := hi.comp polyCountBits
  have hj' := hj.comp polyCountBits
  have hw := polyFrameAt hj' (hc.comp polyAfterFrame)
  by_cases h : t = u
  · simp only [cellFlag, h, ite_true]
    exact polyDecode (polyConst (bitEncode true))
  by_cases ht : t = 0
  · have h0 : (0 : Fin 3) ≠ u := ht ▸ h
    by_cases hu : u = 1
    · simpa [cellFlag, ht, h0, hu, Function.comp_def, decode_encodeNat]
        using polyNotB (polyNatEq hi' (hw.comp polyFirstFrame))
    · simpa [cellFlag, ht, h0, hu, Function.comp_def, decode_encodeNat]
        using polyNotB (polyNatEq hi' (hw.comp polyAfterFrame))
  · simpa [cellFlag, h, ht, Function.comp_def, decode_encodeNat]
      using polyNotB (polyNatEq hi' hj')

private def cellBits (t u : Fin 3) (c : (List Bool)) (i j : ℕ) : (List Bool) :=
  let a := indexBits t c i
  let b := indexBits u c j
  if decide (decodeNat a < decodeNat b) && cellFlag t u c i j then delimit (delimit a ++ b) else []

private theorem polyCellBits (t u : Fin 3) {c i j : (List Bool) → (List Bool)}
    (hc : IsPolyTime c) (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime fun s => cellBits t u (c s) (i s).length (j s).length := by
  have ha := polyIndexBits t hc hi
  have hb := polyIndexBits u hc hj
  exact polyIte (combine Bool.and (polyNatLt ha hb) (polyCellFlag t u hc hi hj))
    ((polyPack ha hb).comp polyDelimit) (polyConst [])

private def eachBank {α : Type} (c : (List Bool)) (f : Fin 3 → ℕ → List α) : List α :=
  ((List.range (bankWidth 0 c).length).flatMap (f 0)) ++
    (((List.range (bankWidth 1 c).length).flatMap (f 1)) ++
      ((List.range (bankWidth 2 c).length).flatMap (f 2)))

private theorem polyEachBank {f : Fin 3 → (List Bool) → ℕ → (List Bool)}
    (hf : ∀ t, IsPolyTime fun s => f t (firstFrame s) (afterFrame s).length)
    {c w : (List Bool) → (List Bool)} (hc : IsPolyTime c) (hw : IsPolyTime w) :
    IsPolyTime fun s => eachBank (w s) (fun t => f t (c s)) := by
  have h (t : Fin 3) := polyEmitRange (hf t) hc (hw.comp (polyBankWidth t))
  exact polyAppend (h 0) (polyAppend (h 1) (h 2))

private def graphBits (c : (List Bool)) : (List Bool) :=
  eachBank c fun t i => eachBank c fun u j => cellBits t u c i j

private theorem polyGraphBits : IsPolyTime graphBits := by
  refine polyEachBank (f := fun t c i => eachBank c fun u j => cellBits t u c i j)
    (c := id) (w := id) ?_ (polyDecode polyEncode) (polyDecode polyEncode)
  intro t
  refine polyEachBank (f := fun u s j => cellBits t u (firstFrame s) (afterFrame s).length j)
    (c := id) (w := firstFrame) ?_ (polyDecode polyEncode) polyFirstFrame
  intro u
  exact polyCellBits t u (polyFirstFrame.comp polyFirstFrame)
    (polyFirstFrame.comp polyAfterFrame) polyAfterFrame

private theorem width_eq (v : (List Bool)) (es : List (ℕ × ℕ)) (t : Fin 3) :
    (bankWidth t (delimit v ++ bitEncode es)).length =
      if t = 0 then v.length else es.length := by
  have he : frameMarks (bitEncode es) = List.replicate es.length true := by
    change frameMarks ((es.map bitEncode).map delimit).flatten = _
    rw [frameMarks_frames, List.length_map]
  by_cases ht : t = 0 <;> simp [bankWidth, ht, he]

private theorem indexBits_eq (v : (List Bool)) (es : List (ℕ × ℕ)) (t : Fin 3) (i : ℕ) :
    indexBits t (delimit v ++ bitEncode es) i = encodeNat (rawIndex v.length es.length (t, i)) := by
  have he := width_eq v es 1
  simp [bankWidth] at he
  simp [indexBits, he]

private theorem cellFlag_eq (v : (List Bool)) (es : List (ℕ × ℕ)) (t u : Fin 3) {i j : ℕ}
    (hj : j < (bankWidth u (delimit v ++ bitEncode es)).length) :
    cellFlag t u (delimit v ++ bitEncode es) i j = rawAdj es (t, i) (u, j) := by
  unfold cellFlag rawAdj
  by_cases htu : t = u
  · simp [htu]
  by_cases ht : t = 0
  · have hu : u ≠ 0 := fun h => htu (ht.trans h.symm)
    rw [width_eq, ite_eq_right hu] at hj
    have hd := frameAt_decode (bitDecode_bitEncode es)
      (j := encodeNat j) (by simpa [decode_encodeNat] using hj)
    simp only [decode_encodeNat] at hd
    obtain ⟨hd₁, hd₂⟩ := decode_pair_fields hd
    change some (decodeNat (firstFrame (frameAt (encodeNat j) (bitEncode es)))) =
      some es[j].1 at hd₁
    change some (decodeNat (afterFrame (frameAt (encodeNat j) (bitEncode es)))) =
      some es[j].2 at hd₂
    have h0 : (0 : Fin 3) ≠ u := ht ▸ htu
    have h₁ := Option.some.inj hd₁
    have h₂ := Option.some.inj hd₂
    by_cases h : u = 1 <;>
      simp [ht, h0, h, List.getElem?_eq_getElem hj, h₁, h₂]
  · simp [htu, ht]

private theorem eachBank_eq {α : Type} (v : (List Bool)) (es : List (ℕ × ℕ))
    (f : Fin 3 → ℕ → List α) :
    eachBank (delimit v ++ bitEncode es) f =
      (rawVertices v.length es.length).flatMap (fun u => f u.1 u.2) := by
  simp [eachBank, width_eq, rawVertices, List.flatMap_append, List.flatMap_map]

private theorem graphBits_eq (v : (List Bool)) (es : List (ℕ × ℕ)) :
    graphBits (delimit v ++ bitEncode es) = bitEncode (enlargedEdges v.length es) := by
  let c := delimit v ++ bitEncode es
  have h (t u : Fin 3) (i : ℕ) :
      (List.range (bankWidth u c).length).flatMap (cellBits t u c i) =
      (List.range (bankWidth u c).length).flatMap fun j =>
        bitEncode (emitEdge v.length es (t, i) (u, j)) := by
    apply List.flatMap_congr
    intro j hj
    have hj' := List.mem_range.mp hj
    simp only [cellBits, c, indexBits_eq, decode_encodeNat, cellFlag_eq v es t u hj', emitEdge,
      Bool.and_eq_true, decide_eq_true_eq]
    split
    · change _ = _ ++ []
      rw [List.append_nil]
      rfl
    · rfl
  have row (t : Fin 3) (i : ℕ) :
      eachBank c (fun u j => cellBits t u c i j) =
        (rawVertices v.length es.length).flatMap
          (fun u => bitEncode (emitEdge v.length es (t, i) u)) := by
    calc
      _ = eachBank c (fun u j => bitEncode (emitEdge v.length es (t, i) (u, j))) := by
        simp only [eachBank]
        rw [h t 0 i, h t 1 i, h t 2 i]
      _ = _ := eachBank_eq v es _
  unfold graphBits
  rw [eachBank_eq]
  change (rawVertices v.length es.length).flatMap
    (fun t => eachBank c (fun u j => cellBits t.1 u c t.2 j)) = _
  simp_rw [row]
  simp only [enlargedEdges, List.product, List.flatMap_map, List.flatMap_assoc,
    DenseSAT.Converter.bitEncode_eq_flatMap]

open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)

private def unaryScan (suffix : Bool) : (List Bool) → (List Bool) :=
  scan (fun past b => if past then (true, if suffix then [b] else [])
    else (!b, if b && !suffix then [true] else [])) (fun _ => []) false

private theorem polyUnaryScan (suffix : Bool) : IsPolyTime (unaryScan suffix) :=
  polyScan _ _ _

private theorem unaryScan_eq (suffix : Bool) (n : ℕ) (r : (List Bool)) :
    unaryScan suffix (List.replicate n true ++ false :: r) =
      if suffix then r else List.replicate n true := by
  have rest (w : (List Bool)) :
      scan (fun past b => if past then (true, if suffix then [b] else [])
        else (!b, if b && !suffix then [true] else [])) (fun _ => []) true w =
        if suffix then w else [] := by
    cases suffix <;> induction w with
    | nil => rfl
    | cons b w ih => simpa only [scan, ite_true, Bool.false_eq_true, ite_false,
        List.cons_append, List.nil_append, List.cons.injEq, true_and] using ih
  induction n with
  | zero => simpa [unaryScan, scan] using rest r
  | succ n ih =>
    cases suffix
    · simpa [List.replicate_succ, unaryScan, scan] using congrArg (true :: ·) ih
    · simpa [List.replicate_succ, unaryScan, scan] using ih

private def yesInstance : CliqueBOneVPGInstance := enlarged 1 1 []

private def noInstance : CliqueBOneVPGInstance := (0, [], 1)

private theorem yesInstance_accepts : cliqueBOneVPGDec (bitEncode yesInstance) = true := by
  simp only [cliqueBOneVPGDec, bitDecode_bitEncode, decide_eq_true_eq, yesInstance]
  have hb : ∀ j : Fin ([] : List (ℕ × ℕ)).length, ([] : List (ℕ × ℕ))[j].1 < 1 ∧
      ([] : List (ℕ × ℕ))[j].2 < 1 := fun j => Fin.elim0 j
  refine ⟨enlarged_wellFormed (by decide) (by decide) hb, (enlarged_feasible hb).2 ?_⟩
  exact ⟨Finset.univ, by simp, fun e => Fin.elim0 e⟩

private theorem noInstance_rejects : cliqueBOneVPGDec (bitEncode noInstance) = false := by
  have hn : ¬ WellFormed noInstance := fun h => (by decide : ¬ 1 ≤ 0) h.2.2.1
  simp [cliqueBOneVPGDec, bitDecode_bitEncode, hn]

private def assemble (v y : (List Bool)) : (List Bool) :=
  let n := firstFrame y
  let es := firstFrame (afterFrame y)
  let k := firstFrame (afterFrame (afterFrame y))
  let m := frameMarks es
  if y.isEmpty || decide (decodeNat n < decodeNat k) then bitEncode noInstance else
  if decide (decodeNat k = 0) then bitEncode yesInstance else
  delimit (encodeNat (v ++ (m ++ m)).length) ++
    (delimit (graphBits (delimit v ++ es)) ++ encodeNat (decodeNat k + m.length))

private theorem polyAssemble {v y : (List Bool) → (List Bool)} (hv : IsPolyTime v) (hy : IsPolyTime y) :
    IsPolyTime fun x => assemble (v x) (y x) := by
  have hn := hy.comp polyFirstFrame
  have he := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hk := (hy.comp (polyAfterFrame.comp polyAfterFrame)).comp polyFirstFrame
  have hm := he.comp polyFrameMarks
  exact polyIte (combine Bool.or (hy.comp polyIsEmpty) (polyNatLt hn hk))
    (polyConst _) (polyIte (polyNatEq hk (polyConst (encodeNat 0))) (polyConst _)
      (polyPack ((polyAppend hv (polyAppend hm hm)).comp polyCountBits)
        (polyPack ((polyPack hv he).comp polyGraphBits)
          (by simpa only [Function.comp_def, decode_encodeNat] using
            polyEncodeAdd hk (hm.comp polyCountBits)))))

private def convert (x : (List Bool)) : (List Bool) :=
  assemble (unaryScan false (unaryScan true x)) (cliqueToDensest (flipKG x))

private theorem polyConvert : IsPolyTime convert :=
  polyAssemble ((polyUnaryScan true).comp (polyUnaryScan false))
    (isPolyTime_flipKG.comp isPolyTime_cliqueToDensest)

private theorem assemble_eq (v : (List Bool)) (n k : ℕ) (es : List (ℕ × ℕ)) (r : (List Bool))
    (hv : v.length = n) :
    assemble v (delimit (encodeNat n) ++ (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ r)))
      = if n < k then bitEncode noInstance else if k = 0 then bitEncode yesInstance
        else bitEncode (enlarged n k es) := by
  have h : (delimit (encodeNat n)).isEmpty = false := by cases encodeNat n <;> rfl
  have hm := width_eq v es 1
  simp [bankWidth] at hm
  have he : bitEncode (enlarged n k es) =
      delimit (encodeNat (n + (es.length + es.length))) ++
        (delimit (bitEncode (enlargedEdges n es)) ++ encodeNat (k + es.length)) := rfl
  simp [assemble, h, decode_encodeNat, hm, graphBits_eq, hv, he]

private theorem conflict_bounds {n : ℕ} {bits : (List Bool)} {p : ℕ × ℕ}
    (hp : p ∈ edgesOfBits n (bits.map not)) : p.1 < p.2 ∧ p.2 < n := by
  simp only [edgesOfBits, markedEdges, List.mem_filterMap] at hp
  obtain ⟨⟨q, b⟩, hq, hb⟩ := hp
  cases b
  · cases hb
  · obtain rfl := Option.some.inj hb
    exact mem_pairs.mp (List.of_mem_zip hq).1

private theorem conflict_iff {n a b : ℕ} {bits : (List Bool)} (hb : bits.length = (pairs n).length)
    (hab : a < b) (hbn : b < n) :
    (a, b) ∈ edgesOfBits n (bits.map not) ↔ adjBits n bits a b = false := by
  have hlen : (bits.map not).length = (pairs n).length := by simpa using hb
  have mask : (a, b) ∉ edgesOfBits n (bits.map not) ↔
      ((pairs n).zip (bits.map not)).all (fun pb => !(pb.1 == (a, b) && pb.2)) = true := by
    simp only [edgesOfBits, markedEdges, List.mem_filterMap, List.all_eq_true, not_exists]
    constructor
    · intro h ⟨p, b'⟩ hmem
      cases b'
      · simp
      · have hp : p ≠ (a, b) := fun he => h _ ⟨hmem, by simp [he]⟩
        simp [hp]
    · intro h ⟨p, b'⟩ ⟨hmem, he⟩
      cases b'
      · cases he
      · have hp : p = (a, b) := Option.some.inj he
        subst p
        simpa using h ((a, b), true) hmem
  rw [KGVerify.all_zip_pairs hlen (fun p d => !(p == (a, b) && d))] at mask
  have hnone : (∀ i j, i < j → j < n →
      (!(((i, j) : ℕ × ℕ) == (a, b) && adjBits n (bits.map not) i j)) = true) ↔
      adjBits n (bits.map not) a b = false := by
    constructor
    · intro h
      simpa using h a b hab hbn
    · intro h i j _ _
      by_cases hh : (i, j) = (a, b)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
        simp [h]
      · simp [hh]
  have hh := (mask.trans hnone)
  rw [adjBits_map_not hb hab.ne (hab.trans hbn) hbn] at hh
  cases h : adjBits n bits a b <;> simp_all

private theorem avoids_iff {n : ℕ} {bits : (List Bool)} (hb : bits.length = (pairs n).length)
    (S : Finset (Fin n)) :
    Avoids (edgesOfBits n (bits.map not)) S ↔ (toGraph n bits).IsClique (S : Set (Fin n)) := by
  constructor
  · intro h u hu v hv huv
    have ordered (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hij : i.val < j.val) :
        adjBits n bits i.val j.val = true := by
      apply Bool.eq_true_of_not_eq_false
      intro ha
      obtain ⟨e, he, hh⟩ := List.mem_iff_getElem.mp ((conflict_iff hb hij j.isLt).2 ha)
      exact h ⟨e, he⟩ i hi j hj (congrArg Prod.fst hh.symm) (congrArg Prod.snd hh.symm)
    refine ⟨huv, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv) with hl | hl
    · exact ordered u v hu hv hl
    · rw [adjBits_comm]
      exact ordered v u hv hu hl
  · intro h e u hu v hv hu' hv'
    have hmem : (u.val, v.val) ∈ edgesOfBits n (bits.map not) := by
      rw [hu', hv']
      simp
    obtain ⟨hlt, hlt'⟩ := conflict_bounds hmem
    exact Bool.noConfusion ((h hu hv (fun he => hlt.ne (congrArg Fin.val he))).2.symm.trans
      ((conflict_iff hb hlt hlt').1 hmem))

private theorem convert_preserves (x : (List Bool)) : cliqueDec x = cliqueBOneVPGDec (convert x) := by
  cases hd : decodeKG x with
  | none =>
    have hfalse : cliqueDec x = false := kgDec_of_decodeKG_eq_none hd
    rw [hfalse, convert, flipKG, hd]
    change false = cliqueBOneVPGDec (bitEncode noInstance)
    exact noInstance_rejects.symm
  | some data =>
    obtain ⟨k, n, bits⟩ := data
    rw [decodeKG_eq_some_iff] at hd
    subst x
    apply Bool.eq_iff_iff.mpr
    rw [cliqueDec, kgDec_encodeKG_eq_true]
    unfold convert flipKG cliqueToDensest
    simp only [decodeKG_encodeKG, List.length_map]
    by_cases hb : bits.length = (pairs n).length
    · simp only [hb, true_and, ite_true]
      have hv : (unaryScan false (unaryScan true (encodeKG k n bits))).length = n := by
        simp [encodeKG, unaryScan_eq]
      have hout := assemble_eq _ n k (edgesOfBits n (bits.map not)) (encodeNat (k.choose 2)) hv
      change assemble _ (bitEncode (n, edgesOfBits n (bits.map not), k, k.choose 2)) = _ at hout
      rw [hout]
      by_cases hk : n < k
      · simp only [ite_eq_left hk, noInstance_rejects, Bool.false_eq_true, iff_false]
        rintro ⟨S, hS⟩
        have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
        have hcard := hS.card_eq
        omega
      by_cases hz : k = 0
      · subst k
        simp only [Nat.not_lt_zero, ite_false, ite_true, yesInstance_accepts, iff_true]
        exact ⟨∅, by simp [SimpleGraph.isNClique_iff]⟩
      have he (j : Fin (edgesOfBits n (bits.map not)).length) :
          (edgesOfBits n (bits.map not))[j].1 < n ∧ (edgesOfBits n (bits.map not))[j].2 < n := by
        obtain ⟨h₁, h₂⟩ := conflict_bounds (List.getElem_mem (l := edgesOfBits n (bits.map not))
          j.isLt)
        exact ⟨h₁.trans h₂, h₂⟩
      have hp : 0 < k + (edgesOfBits n (bits.map not)).length := by omega
      have hw := enlarged_wellFormed hp (Nat.le_of_not_gt hk) he
      simp only [ite_eq_right hk, ite_eq_right hz, cliqueBOneVPGDec, bitDecode_bitEncode,
        decide_eq_true_eq, hw, true_and, enlarged_feasible he]
      constructor
      · rintro ⟨S, hS⟩
        exact ⟨S, hS.card_eq.ge, (avoids_iff hb S).2 hS.isClique⟩
      · rintro ⟨S, hS, ha⟩
        obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq hS
        refine ⟨T, ?_⟩
        rw [SimpleGraph.isNClique_iff]
        exact ⟨fun _ hu _ hv hne => (avoids_iff hb S).1 ha (hT hu) (hT hv) hne, hc⟩
    · simp [hb, assemble, noInstance_rejects]

/-- **SAT reduces to CLIQUE on `B₁-VPG` graphs.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Middendorf and Pfeiffer (1992), as recorded by Felsner,
Knauer, Mertzios and Ueckerdt (2016); Asinowski et al. (2012) (the class); Garey and Johnson
(1979), [GT19]. -/
public theorem satDec_polyManyOneRed_cliqueBOneVPG :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueBOneVPGDec := by
  refine ⟨convert ∘ reduceClique, isPolyTime_reduceClique.comp polyConvert, fun x => ?_⟩
  exact (satDec_eq_cliqueDec_reduceClique x).trans (convert_preserves (reduceClique x))

end MetaMathlibExt.Complexity.NPComplete.CliqueBOneVPG
