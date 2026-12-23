/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.EuclideanLineCoverDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairProjection
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Fin
import Mathlib.Tactic.LinearCombination

/-!
# SAT reduces to Euclidean line cover

`satDec_polyManyOneRed_euclideanLineCover` uses three groups of three points on a parabola
per vertex of a graph. Chords between different groups force the cover to leave one group
unused. Chords between adjacent vertices then require different unused colors.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EuclideanLineCover

open GeometricTravelingSalesman (toInt)
open Cslib.Complexity.Karp
open BitstringEncoding ComplexityTheory

-- Each vertex has three colors with three sites per color. The offsets are powers of
-- two so that the sum of two different offsets determines the pair.
private abbrev Tag := Fin 3 × Fin 3
private abbrev Site := ℕ × Tag
private abbrev Link := Site × Site

private def offset (a : Tag) : ℕ := 2 ^ (3 * a.1.val + a.2.val)
private def rank (a : Site) := 1024 * a.1 + offset a.2
private def coord (a : Site) : ℕ := 16 ^ rank a
private noncomputable def pt (a : Site) : ℝ × ℝ := (coord a, (coord a : ℝ) ^ 2)

private def chord (e : Link) : Line :=
  ((coord e.1 + coord e.2, 0), (0, 1), (coord e.1 * coord e.2, 0))

private theorem small : ∀ a : Tag, offset a ≤ 256 := by decide

private theorem offset_lt : ∀ a b : Tag, a.1 < b.1 → offset a < offset b := by decide

private theorem rank_inj : Function.Injective rank := by
  rintro ⟨v, a⟩ ⟨w, b⟩ h
  change 1024 * v + offset a = 1024 * w + offset b at h
  have := small a
  have := small b
  have hi : ∀ c d, offset c = offset d → c = d := by decide
  exact Prod.ext (by dsimp; omega) (hi a b (by omega))

private theorem offset_pair {a b c d : Tag} (hab : offset a < offset b)
    (h : offset a + offset b = offset c + offset d) :
    offset b = offset c ∨ offset b = offset d := by
  have sep (u v : Tag) (hlt : offset u < offset v) : 2 * offset u ≤ offset v := by
    unfold offset at *
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (Nat.lt_of_not_ge
      (fun hh => hlt.not_ge (Nat.pow_le_pow_right (by decide) hh)))
  by_contra! hn
  rcases lt_or_gt_of_ne hn.1 with hl | hl
  · have := sep _ _ hl
    omega
  rcases lt_or_gt_of_ne hn.2 with hr | hr
  · have := sep _ _ hr
    omega
  have := sep _ _ hl
  have := sep _ _ hr
  have : 0 < offset a := by unfold offset; positivity
  omega

private theorem inc (a b : Site) (p : ℝ × ℝ) :
    p ∈ lineSet (chord (a, b)) ↔
      ((16 : ℝ) ^ rank a + 16 ^ rank b) * p.1 - p.2 = 16 ^ rank a * 16 ^ rank b := by
  simp [lineSet, chord, toInt, coord, sub_eq_add_neg]

private theorem pt_inc (a b c : Site) :
    pt c ∈ lineSet (chord (a, b)) ↔ c = a ∨ c = b := by
  rw [inc]
  simp only [pt, coord, Nat.cast_pow, Nat.cast_ofNat]
  have h (u v : ℝ) (w : ℝ) : (u + v) * w - w ^ 2 = u * v ↔ w = u ∨ w = v := by
    rw [← sub_eq_zero, show (u + v) * w - w ^ 2 - u * v = -(w - u) * (w - v) by ring]
    simp [sub_eq_zero, eq_comm]
  rw [h]
  have hi : Function.Injective (fun u => (16 : ℝ) ^ rank u) :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 16)).injective.comp rank_inj
  exact or_congr hi.eq_iff hi.eq_iff

private theorem magnitude {i j : ℕ} (h : i < j) : 16 * (16 : ℝ) ^ i ≤ 16 ^ j := by
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by norm_num) h

-- Concurrence would give an equality of two sums of six powers of 16. Order the
-- chords by their larger endpoint. One term then dominates the entire opposite sum.
private theorem det_ne {a b c d e f : ℕ} (ha : a < b) (hc : c < d) (he : e < f)
    (hbd : b < d) (hdf : d < f) (h₁ : a + b ≠ c + d) (h₂ : a + b ≠ e + d)
    (h₃ : c ≠ e) (x y : ℝ)
    (p : (16 ^ a + 16 ^ b) * x - y = 16 ^ a * 16 ^ b)
    (q : (16 ^ c + 16 ^ d) * x - y = 16 ^ c * 16 ^ d)
    (r : (16 ^ e + 16 ^ f) * x - y = 16 ^ e * 16 ^ f) : False := by
  have eq : (16 : ℝ) ^ (a+b+c) + 16 ^ (a+b+d) + 16 ^ (c+d+e) + 16 ^ (c+d+f) +
      16 ^ (e+f+a) + 16 ^ (e+f+b) = 16 ^ (a+b+e) + 16 ^ (a+b+f) +
      16 ^ (c+d+a) + 16 ^ (c+d+b) + 16 ^ (e+f+c) + 16 ^ (e+f+d) := by
    simp only [pow_add]
    linear_combination (16^e + 16^f - (16^c + 16^d)) * p +
      (16^a + 16^b - (16^e + 16^f)) * q + (16^c + 16^d - (16^a + 16^b)) * r
  have dom (i j k l m n t : ℕ) (h : i < t ∧ j < t ∧ k < t ∧ l < t ∧ m < t ∧ n < t) :
      (16 : ℝ)^i + 16^j + 16^k + 16^l + 16^m + 16^n < 16^t := by
    obtain ⟨u, v, w, z, s, g⟩ := h
    linarith only [magnitude u, magnitude v, magnitude w, magnitude z, magnitude s,
      magnitude g, show 0 < (16 : ℝ)^t by positivity]
  rcases show (a+b < c+d ∧ e < c) ∨ (c+d < a+b ∧ e+d < a+b) ∨
      (a+b < e+d ∧ c < e) by omega with h | h | h
  · have ht := dom (a+b+e) (a+b+f) (c+d+a) (c+d+b) (e+f+c) (e+f+d) (c+d+f) (by omega)
    rw [← eq] at ht
    linarith only [ht, show 0 ≤ (16 : ℝ)^(a+b+c) + 16^(a+b+d) + 16^(c+d+e) +
      16^(e+f+a) + 16^(e+f+b) by positivity]
  · have ht := dom (a+b+c) (a+b+d) (c+d+e) (c+d+f) (e+f+a) (e+f+b) (a+b+f) (by omega)
    rw [eq] at ht
    linarith only [ht, show 0 ≤ (16 : ℝ)^(a+b+e) + 16^(c+d+a) + 16^(c+d+b) +
      16^(e+f+c) + 16^(e+f+d) by positivity]
  · have ht := dom (a+b+c) (a+b+d) (c+d+e) (c+d+f) (e+f+a) (e+f+b) (e+f+d) (by omega)
    rw [eq] at ht
    linarith only [ht, show 0 ≤ (16 : ℝ)^(a+b+e) + 16^(a+b+f) + 16^(c+d+a) +
      16^(c+d+b) + 16^(e+f+c) by positivity]

private abbrev Inside (l : Link) : Prop := l.1.1 = l.2.1 ∧ l.1.2.1 < l.2.2.1

private theorem ranks {l : Link} (h : Inside l) : rank l.1 < rank l.2 := by
  unfold rank
  rw [h.1]
  exact Nat.add_lt_add_left (offset_lt _ _ h.2) _

private theorem separated {l m n : Link} (hl : Inside l) (_hm : Inside m) (hn : Inside n)
    (h : rank l.2 < rank m.2) (k : rank m.2 ≤ rank n.2) (hne : rank l.2 ≠ rank n.1) :
    rank l.1 + rank l.2 ≠ rank n.1 + rank m.2 := by
  intro hh
  have h₁ := small l.1.2
  have h₂ := small l.2.2
  have h₃ := small m.2.2
  have h₄ := small n.1.2
  have h₅ := small n.2.2
  unfold rank at *
  rw [hl.1, hn.1] at hh
  rw [hn.1] at hne
  have ho := offset_pair (offset_lt _ _ hl.2)
    (show offset l.1.2 + offset l.2.2 = offset n.1.2 + offset m.2.2 by omega)
  omega

private theorem shared {p : ℝ × ℝ} {a b c : Site} (hp : ∀ u, pt u ≠ p)
    (h : p ∈ lineSet (chord (a, b))) (k : p ∈ lineSet (chord (a, c))) : b = c := by
  by_contra hne
  have hh : (16 : ℝ) ^ rank b ≠ 16 ^ rank c :=
    fun e => hne (rank_inj ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 16)).injective e))
  rw [inc] at h k
  have hx : p.1 = (16 : ℝ) ^ rank a := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show ((16 : ℝ)^rank b - 16^rank c) * (p.1 - 16^rank a) = 0 by
      linear_combination h - k)).resolve_left (sub_ne_zero.mpr hh)
  apply hp a
  simp only [pt, coord, Nat.cast_pow, Nat.cast_ofNat, Prod.ext_iff]
  rw [hx] at h
  exact ⟨hx.symm, by linear_combination h⟩

private theorem flip_inc {p : ℝ × ℝ} {a b : Site} (h : p ∈ lineSet (chord (a, b))) :
    p ∈ lineSet (chord (b, a)) := by
  rwa [inc, add_comm, mul_comm ((16 : ℝ)^rank b) ((16 : ℝ)^rank a), ← inc]

private theorem meeting {p : ℝ × ℝ} (hp : ∀ u, pt u ≠ p)
    {l m : Link} (hl : Inside l) (hm : Inside m) (h : p ∈ lineSet (chord l))
    (k : p ∈ lineSet (chord m)) (hne : l ≠ m) :
    rank l.2 ≠ rank m.2 ∧ rank l.2 ≠ rank m.1 ∧ rank l.1 ≠ rank m.1 := by
  rcases l with ⟨a, b⟩
  rcases m with ⟨c, d⟩
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · have : b = d := rank_inj e
    subst d
    exact hne (Prod.ext (shared hp (flip_inc h) (flip_inc k)) rfl)
  · have : b = c := rank_inj e
    subst c
    have : a = d := shared hp (flip_inc h) k
    subst d
    exact (ranks hl).not_ge (ranks hm).le
  · have : a = c := rank_inj e
    subst c
    exact hne (Prod.ext rfl (shared hp h k))

private theorem atMostTwo (p : ℝ × ℝ) (hp : ∀ u, pt u ≠ p) (s : Finset Link)
    (hs : ∀ l ∈ s, Inside l ∧ p ∈ lineSet (chord l)) : s.card ≤ 2 := by
  have sep {l m : Link} (hl : l ∈ s) (hm : m ∈ s) (ne : l ≠ m) :=
    meeting hp (hs l hl).1 (hs m hm).1 (hs l hl).2 (hs m hm).2 ne
  have bad (l m n : Link) (hl : l ∈ s) (hm : m ∈ s) (hn : n ∈ s)
      (h : rank l.2 < rank m.2) (k : rank m.2 < rank n.2) : False := by
    obtain ⟨u, hu⟩ := hs l hl
    obtain ⟨v, hv⟩ := hs m hm
    obtain ⟨w, hw⟩ := hs n hn
    have e := sep hl hm (fun e => h.ne (e ▸ rfl))
    have f := sep hl hn (fun e => (h.trans k).ne (e ▸ rfl))
    have g := sep hm hn (fun e => k.ne (e ▸ rfl))
    exact det_ne (ranks u) (ranks v) (ranks w) h k
      (separated u v v h le_rfl e.2.1) (separated u v w h k.le f.2.1) g.2.2 p.1 p.2
      ((inc _ _ _).mp hu) ((inc _ _ _).mp hv) ((inc _ _ _).mp hw)
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := Finset.two_lt_card.mp h
  have hab := (sep ha hb ab).1
  have hac := (sep ha hc ac).1
  have hbc := (sep hb hc bc).1
  rcases lt_or_gt_of_ne hab with h | h
  · rcases lt_or_gt_of_ne hbc with k | k
    · exact bad a b c ha hb hc h k
    rcases lt_or_gt_of_ne hac with i | i
    · exact bad a c b ha hc hb i k
    exact bad c a b hc ha hb i h
  rcases lt_or_gt_of_ne hac with k | k
  · exact bad b a c hb ha hc h k
  rcases lt_or_gt_of_ne hbc with i | i
  · exact bad b c a hb hc ha i k
  exact bad c b a hc hb ha i h

open Finset

-- Here s consists of the omitted sites at one vertex. Each chord between two
-- omitted sites costs at least half a point, by the bound on concurrence above.
private def fiber (s : Finset Tag) (c : Fin 3) := s.filter fun a => a.1 = c

private def gaps (s : Finset Tag) :=
  (univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2).biUnion fun p =>
    fiber s p.1 ×ˢ fiber s p.2

private theorem gap_iff (s : Finset Tag) (a b : Tag) :
    (a, b) ∈ gaps s ↔ a ∈ s ∧ b ∈ s ∧ a.1 < b.1 := by
  simp [gaps, fiber]
  grind

private theorem gap_count (s : Finset Tag) :
    (gaps s).card = (fiber s 0).card * (fiber s 1).card +
      (fiber s 0).card * (fiber s 2).card + (fiber s 1).card * (fiber s 2).card := by
  unfold gaps
  rw [card_biUnion]
  · have e : (univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2) =
        {(0, 1), (0, 2), (1, 2)} := by decide
    rw [e]
    simp [add_assoc]
  intro i _ j _ h
  apply disjoint_left.mpr
  intro x hx hy
  simp only [mem_product, fiber, mem_filter] at hx hy
  exact h (Prod.ext (hx.1.2.symm.trans hy.1.2) (hx.2.2.symm.trans hy.2.2))

private theorem site_cost (s : Finset Tag) :
    12 ≤ 2 * sᶜ.card + (gaps s).card ∧
    (2 * sᶜ.card + (gaps s).card ≤ 12 →
      sᶜ.card = 6 ∧ ∃ c, ∀ i, (c, i) ∈ s) := by
  have smallF (c : Fin 3) : (fiber s c).card ≤ 3 := by
    have h : fiber s c ⊆ {c} ×ˢ (univ : Finset (Fin 3)) := by
      intro a ha
      simp only [fiber, mem_filter] at ha
      exact mem_product.mpr ⟨mem_singleton.mpr ha.2, mem_univ _⟩
    simpa using card_le_card h
  have full (c : Fin 3) (h : (fiber s c).card = 3) : ∀ i, (c, i) ∈ s := by
    have he : fiber s c = {c} ×ˢ (univ : Finset (Fin 3)) := by
      apply eq_of_subset_of_card_le _ (by simp [h])
      intro a ha
      simp only [fiber, mem_filter] at ha
      exact mem_product.mpr ⟨mem_singleton.mpr ha.2, mem_univ _⟩
    intro i
    exact (mem_filter.mp (show (c, i) ∈ fiber s c by simp [he])).1
  have htot : s.card = (fiber s 0).card + (fiber s 1).card + (fiber s 2).card := by
    have h := card_eq_sum_card_fiberwise (s := s) (t := univ) (f := Prod.fst)
      (fun x _ => mem_univ _)
    simpa [fiber, Fin.sum_univ_succ, add_assoc] using h
  have arith : ∀ a b c : Fin 4, let k := 9 - (a.val + b.val + c.val)
      let cost := 2 * k + (a.val * b.val + a.val * c.val + b.val * c.val)
      12 ≤ cost ∧ (cost ≤ 12 → k = 6 ∧ (a.val = 3 ∨ b.val = 3 ∨ c.val = 3)) := by
    decide
  rw [card_compl, htot, gap_count, show Fintype.card Tag = 9 by decide]
  have hp := arith ⟨_, Nat.lt_succ_of_le (smallF 0)⟩ ⟨_, Nat.lt_succ_of_le (smallF 1)⟩
    ⟨_, Nat.lt_succ_of_le (smallF 2)⟩
  refine ⟨hp.1, fun h => ⟨(hp.2 h).1, ?_⟩⟩
  rcases (hp.2 h).2 with e | e | e
  · exact ⟨0, full 0 e⟩
  · exact ⟨1, full 1 e⟩
  · exact ⟨2, full 2 e⟩

private def joinSites (v : ℕ) (p : Tag × Tag) : Link := ((v, p.1), (v, p.2))

private def selected (n : ℕ) (s : ℕ → Finset Tag) : Finset Site :=
  (range n).biUnion fun v => (s v)ᶜ.image (Prod.mk v)

private def residual (n : ℕ) (s : ℕ → Finset Tag) : Finset Link :=
  (range n).biUnion fun v => (gaps (s v)).image (joinSites v)

private theorem selected_iff (n : ℕ) (s : ℕ → Finset Tag) (v : ℕ) (a : Tag) :
    (v, a) ∈ selected n s ↔ v < n ∧ a ∉ s v := by
  simp [selected]

private theorem selected_count (n : ℕ) (s : ℕ → Finset Tag) :
    (selected n s).card = ∑ v ∈ range n, (s v)ᶜ.card := by
  unfold selected
  rw [card_biUnion]
  · exact sum_congr rfl fun v _ => card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)
  intro i _ j _ h
  apply disjoint_left.mpr
  rintro x hx hy
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, e⟩ := mem_image.mp hy
  exact h (Prod.mk.inj e.symm).1

private theorem residual_count (n : ℕ) (s : ℕ → Finset Tag) :
    (residual n s).card = ∑ v ∈ range n, (gaps (s v)).card := by
  unfold residual
  rw [card_biUnion]
  · refine sum_congr rfl fun v _ => card_image_of_injective _ ?_
    intro a b h
    exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj (Prod.mk.inj h).2).2
  intro i _ j _ h
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, e⟩ := mem_image.mp hy
  exact h (congrArg (fun z : Link => z.1.1) e.symm)

private abbrev Edges := List (ℕ × ℕ)

private def arrange (p : (ℕ × ℕ) × Tag × Tag) : Link :=
  ((p.1.1, p.2.1), (p.1.2, p.2.2))

-- Within each vertex, join every pair of differently colored sites. Across a graph
-- edge, join the first copy of each color to the second copy of that same color.
private def useLink (es : Edges) (l : Link) : Bool :=
  decide (Inside l ∨ ((l.1.1, l.2.1) ∈ es ∧
    l.1.2.1 = l.2.2.1 ∧ l.1.2.2 = 0 ∧ l.2.2.2 = 1))

private noncomputable def links (n : ℕ) (es : Edges) :=
  (((List.range n ×ˢ List.range n) ×ˢ (univ : Finset (Tag × Tag)).toList).map
    arrange).filter (useLink es)

private theorem mem_links {n : ℕ} {es : Edges} {v w : ℕ} {a b : Tag} :
    ((v, a), (w, b)) ∈ links n es ↔ v < n ∧ w < n ∧
      ((v = w ∧ a.1 < b.1) ∨ ((v, w) ∈ es ∧ a.1 = b.1 ∧ a.2 = 0 ∧ b.2 = 1)) := by
  simp [links, arrange, useLink, Inside]
  grind

private theorem ordered {n : ℕ} {es : Edges} {l : Link} (h : l ∈ links n es) :
    l.1.2.1 < l.2.2.1 ∨ (l.1.2.1 = l.2.2.1 ∧ l.1.2.2 < l.2.2.2) := by
  obtain ⟨_, _, h | h⟩ := mem_links.mp h
  · exact .inl h.2
  exact .inr ⟨h.2.1, by rw [h.2.2.1, h.2.2.2]; decide⟩

private noncomputable def output (n : ℕ) (es : Edges) : EuclideanLineCoverInstance :=
  ((links n es).map chord, 6 * n)

private theorem valid {n : ℕ} (hn : 0 < n) (es : Edges) : WellFormed (output n es) := by
  refine ⟨?_, ?_, Nat.mul_pos (by decide) hn⟩
  · intro l hl
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hl
    right
    simp [chord, toInt]
  have nd : (links n es).Nodup := by
    have hi : Function.Injective arrange := by
      rintro ⟨⟨i, j⟩, a, b⟩ ⟨⟨v, w⟩, c, d⟩ h
      simp [arrange] at h
      simp [h]
    exact (((List.nodup_range.product List.nodup_range).product
      (nodup_toList _)).map hi).filter _
  change (((links n es).map chord).map lineSet).Nodup
  rw [List.map_map]
  apply nd.map_on
  intro l hl m hm he
  change lineSet (chord l) = lineSet (chord m) at he
  have h (x : Site) : x = l.1 ∨ x = l.2 ↔ x = m.1 ∨ x = m.2 := by
    rw [← pt_inc, ← pt_inc]
    exact Set.ext_iff.mp he _
  have a := (h l.1).mp (.inl rfl)
  have b := (h l.2).mp (.inr rfl)
  have u := ordered hl
  have v := ordered hm
  apply Prod.ext <;> grind

private theorem pt_injective : Function.Injective pt := by
  intro a b h
  have e := congrArg Prod.fst h
  simp only [pt, coord, Nat.cast_pow, Nat.cast_ofNat] at e
  exact rank_inj ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 16)).injective e)

private theorem forward {n : ℕ} {es : Edges} {f : ℕ → Fin 3} (hf : ColProper f es) :
    EuclideanLineCoverFeasible (output n es) := by
  unfold EuclideanLineCoverFeasible output
  dsimp only
  let s := fun v => ({f v} ×ˢ (univ : Finset (Fin 3)))
  have size : (selected n s).card = 6 * n := by
    rw [selected_count]
    simp [s, card_compl, Tag, mul_comm]
  let e := Fintype.equivFinOfCardEq (α := ↥(selected n s)) (by simpa using size)
  refine ⟨fun i => pt (e.symm i).val, ?_⟩
  intro l hl
  obtain ⟨⟨⟨v, a⟩, w, b⟩, h, rfl⟩ := List.mem_map.mp hl
  obtain ⟨hv, hw, h⟩ := mem_links.mp h
  have hs : (v, a) ∈ selected n s ∨ (w, b) ∈ selected n s := by
    rw [selected_iff, selected_iff]
    simp only [s, mem_product, mem_singleton, mem_univ, and_true, hv, hw, true_and]
    rcases h with ⟨rfl, lt⟩ | ⟨he, eq, _⟩
    · grind
    · have : f v ≠ f w := hf (v, w) he
      grind
  rcases hs with h | h
  · refine ⟨e ⟨_, h⟩, ?_⟩
    simp only [Equiv.symm_apply_apply, pt_inc]
    exact .inl trivial
  · refine ⟨e ⟨_, h⟩, ?_⟩
    simp only [Equiv.symm_apply_apply, pt_inc]
    exact .inr trivial

private theorem tight {n : ℕ} {s : ℕ → Finset Tag}
    (h : 2 * (selected n s).card + (residual n s).card ≤ 2 * (6 * n)) :
    (selected n s).card = 6 * n ∧ ∀ v < n, ∃ c, ∀ i, (c, i) ∈ s v := by
  rw [selected_count, residual_count, mul_sum, ← sum_add_distrib] at h
  have each (v : ℕ) (hv : v ∈ range n) :
      ((s v)ᶜ).card = 6 ∧ ∃ c, ∀ i, (c, i) ∈ s v := by
    apply (site_cost _).2
    by_contra! ht
    have bad := sum_lt_sum (s := range n) (fun i _ => (site_cost (s i)).1) ⟨v, hv, ht⟩
    simp only [sum_const, card_range, smul_eq_mul] at bad
    omega
  refine ⟨?_, fun v hv => (each v (mem_range.mpr hv)).2⟩
  rw [selected_count, sum_congr rfl (fun v hv => (each v hv).1)]
  simp [mul_comm]

private theorem backward {n : ℕ} {es : Edges} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n)
    (h : EuclideanLineCoverFeasible (output n es)) : ∃ f, ColProper f es := by
  classical
  obtain ⟨q, hq⟩ := h
  let P := univ.image q
  have hp : P.card ≤ 6 * n :=
    card_image_le.trans (card_univ.trans (Fintype.card_fin _)).le
  have covers (l : Link) (hl : l ∈ links n es) : ∃ p ∈ P, p ∈ lineSet (chord l) := by
    obtain ⟨i, hi⟩ := hq _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
    exact ⟨q i, mem_image_of_mem _ (mem_univ _), hi⟩
  let s := fun v => univ.filter fun a : Tag => pt (v, a) ∉ P
  let T := (selected n s).image pt
  have size : T.card = (selected n s).card := card_image_of_injective _ pt_injective
  have sub : T ⊆ P := by
    intro p h
    obtain ⟨⟨v, a⟩, hv, rfl⟩ := mem_image.mp h
    simpa [s] using (selected_iff _ _ _ _).mp hv |>.2
  -- Only points outside the set of sites can cover residual chords.
  let R := P.filter fun p => ∀ u, pt u ≠ p
  have bound : (residual n s).card ≤ R.card * 2 := by
    let bucket := fun p => (residual n s).filter fun l => p ∈ lineSet (chord l)
    have desc (l : Link) (hl : l ∈ residual n s) :
        Inside l ∧ l ∈ links n es ∧ pt l.1 ∉ P ∧ pt l.2 ∉ P := by
      obtain ⟨v, hv, h⟩ := mem_biUnion.mp hl
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp h
      obtain ⟨ha, hb, lt⟩ := (gap_iff _ _ _).mp hab
      exact ⟨⟨rfl, lt⟩, mem_links.mpr ⟨mem_range.mp hv, mem_range.mp hv, .inl ⟨rfl, lt⟩⟩,
        (mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
    have hsub : residual n s ⊆ R.biUnion bucket := by
      intro l hl
      obtain ⟨_, he, ha, hb⟩ := desc l hl
      obtain ⟨p, hP, hit⟩ := covers l he
      refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hP, ?_⟩, mem_filter.mpr ⟨hl, hit⟩⟩
      rintro u rfl
      rcases (pt_inc l.1 l.2 u).mp hit with rfl | rfl
      · exact ha hP
      · exact hb hP
    calc
      _ ≤ (R.biUnion bucket).card := card_le_card hsub
      _ ≤ ∑ p ∈ R, (bucket p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ R, 2 := sum_le_sum fun p h => atMostTwo p (mem_filter.mp h).2 _ fun l hl =>
        ⟨(desc l (mem_filter.mp hl).1).1, (mem_filter.mp hl).2⟩
      _ = _ := by simp
  have dis : Disjoint T R := by
    apply disjoint_left.mpr
    intro p hT hR
    obtain ⟨a, _, e⟩ := mem_image.mp hT
    exact (mem_filter.mp hR).2 a e
  have count : T.card + R.card ≤ P.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset sub (filter_subset _ _))
  obtain ⟨eq, all⟩ := tight (n := n) (s := s) (by omega)
  have hT : T = P := eq_of_subset_of_card_le sub (by omega)
  have choices (v : ℕ) : ∃ c, v < n → ∀ i, (c, i) ∈ s v := by
    by_cases hv : v < n
    · obtain ⟨c, hc⟩ := all v hv
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose f hf using choices
  refine ⟨f, ?_⟩
  rintro ⟨v, w⟩ he e
  obtain ⟨hv, hw⟩ := hb _ he
  obtain ⟨p, hP, hit⟩ := covers ((v, f v, 0), (w, f w, 1))
    (mem_links.mpr ⟨hv, hw, .inr ⟨he, e, rfl, rfl⟩⟩)
  have h' : p ∈ T := hT.symm ▸ hP
  obtain ⟨a, _, rfl⟩ := mem_image.mp h'
  rcases (pt_inc _ _ _).mp hit with rfl | rfl
  · exact (mem_filter.mp (hf v hv 0)).2 hP
  · exact (mem_filter.mp (hf w hw 1)).2 hP

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe)
open GraphColoring.Hardness GraphColoring.Transducer

private abbrev Bits := List Bool

private theorem copyBits : IsPolyTime (id : Bits → Bits) :=
  isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst

-- A countdown over an arbitrary word, using the lengths of the successive tails as
-- indices. The third field reserves space for the accumulated output. Rejecting any
-- increase in size keeps iteration bounded even on invalid intermediate states.
private theorem enumerate {w : Bits → Bits} (hw : IsPolyTime w) (g : Bits → ℕ → Bits)
    (hg : IsPolyTime fun z => g (afterFrame z) (firstFrame z).length) :
    IsPolyTime fun x => (List.range (w x).length).flatMap (g x) := by
  obtain ⟨q, hq⟩ := hg.length_bound
  let pack := fun (r x acc : Bits) => delimit r ++ (delimit x ++
    (delimit (List.replicate ((Polynomial.X * q).eval (delimit r ++ x).length) false) ++ acc))
  have build {r x acc : Bits → Bits} (hr : IsPolyTime r) (hx : IsPolyTime x)
      (ha : IsPolyTime acc) : IsPolyTime fun z => pack (r z) (x z) (acc z) :=
    polyPack hr (polyPack hx (polyPack ((polyPack hr hx).comp
      (polySize (Polynomial.X * q))) ha))
  let rest := afterFrame ∘ afterFrame ∘ afterFrame
  have hr : IsPolyTime rest := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  let shift := fun z => pack (firstFrame z).tail (firstFrame (afterFrame z))
    (g (firstFrame (afterFrame z)) (firstFrame z).tail.length ++ rest z)
  have hs : IsPolyTime shift := by
    have hi := polyFirstFrame.comp polyTail
    have hx := polyAfterFrame.comp polyFirstFrame
    apply build hi hx
    apply polyAppend _ hr
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hi hx).comp hg
  let next := fun z => if (firstFrame z).isEmpty then z
    else if decide ((shift z).length ≤ z.length) then shift z else z
  have hn : IsPolyTime next := polyIte (polyFirstFrame.comp polyIsEmpty) copyBits
    (polyIte ((polyPair copyBits hs).comp polyLengthLe) hs copyBits)
  have iter := hn.iterate 0 (fun z => by
    simp only [length_bitEncode_bits, next, decide_eq_true_eq]
    split_ifs <;> omega)
  have one (b : Bool) (r x a : Bits) :
      next (pack (b :: r) x a) = pack r x (g x r.length ++ a) := by
    have h : shift (pack (b :: r) x a) = pack r x (g x r.length ++ a) := by
      simp only [shift, rest, Function.comp_apply, pack, firstFrame_delimit,
        afterFrame_delimit, List.tail_cons]
    have cap : (pack r x (g x r.length ++ a)).length ≤ (pack (b :: r) x a).length := by
      have out := hq (delimit r ++ x)
      simp only [firstFrame_delimit, afterFrame_delimit] at out
      have le : (delimit r ++ x).length + 1 ≤ (delimit (b :: r) ++ x).length := by
        simp only [List.length_append, length_delimit, List.length_cons]
        omega
      have hh := Nat.mul_le_mul le (TM2Composition.eval_mono q (Nat.le_of_succ_le le))
      rw [Nat.succ_mul] at hh
      simp only [pack, length_delimit, List.length_append, Polynomial.eval_mul,
        Polynomial.eval_X, List.length_replicate, List.length_cons] at hh out ⊢
      omega
    have fr : firstFrame (pack (b :: r) x a) = b :: r := firstFrame_delimit _ _
    simp only [next, fr, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, h,
      decide_eq_true_eq, cap]
  have run (x r a : Bits) (k : ℕ) (hk : r.length ≤ k) :
      next^[k] (pack r x a) =
        pack [] x (((List.range r.length).flatMap (g x)) ++ a) := by
    induction r generalizing k a with
    | nil =>
      have h : next (pack [] x a) = pack [] x a := by simp [next, pack]
      exact Function.iterate_fixed h k
    | cons b r ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        rw [Function.iterate_succ_apply, one, ih _ k (by simpa using hk)]
        simp [List.range_succ, List.flatMap_append]
  have init := build hw copyBits (polyConst [])
  convert (init.comp iter).comp hr using 2 with x
  simp only [Function.comp_apply, id_eq]
  rw [run _ _ _ _ (by
    simp only [length_bitEncode_bits, pack, List.length_append, length_delimit]
    omega)]
  simp [rest, pack]

open Computability (encodeNat decodeNat decode_encodeNat)

private theorem binaryLength {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime fun z => bitEncode (w z).length := by
  let mark := fun (_ : Unit) (_ : Bool) => ((), [true])
  have marked (x : Bits) :
      scan mark (fun _ => [false]) () x = encodeE x.length [] := by
    induction x with
    | nil => rfl
    | cons b x ih =>
      simp only [scan, mark, ih, encodeE, List.length_cons, List.replicate_succ]
      rfl
  convert ((hw.comp (polyScan mark (fun _ => [false]) ())).comp
    isPolyTime_convF).comp polyFirstFrame using 2 with z
  simp only [Function.comp_apply, marked, convF_encodeE]
  change _ = firstFrame (delimit (bitEncode ((w z).length + 3 * ([] : Edges).length)) ++
    bitEncode (gad (w z).length [], 3))
  simp

-- The abscissas can be large, but their binary representations consist of a
-- linear number of zero bits followed by one set bit.
private theorem coordinateTime {w : Bits → Bits} (hw : IsPolyTime w) (a : Tag) :
    IsPolyTime fun z => bitEncode (coord ((w z).length, a)) := by
  let q : Polynomial ℕ :=
    Polynomial.C 4 * (Polynomial.C 1024 * Polynomial.X + Polynomial.C (offset a))
  convert polyAppend (hw.comp (polySize q)) (polyConst [true]) using 2 with z
  rw [BinaryNatEncoding.bitEncode_nat, coord, show 16 = (2 : ℕ) ^ 4 by decide,
    ← pow_mul, Emit3.encodeNat_two_pow]
  simp [q, rank]

private theorem chordTime {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v)
    (a b : Tag) : IsPolyTime fun z =>
      bitEncode (chord (((u z).length, a), ((v z).length, b))) := by
  have hx := coordinateTime hu a
  have hy := coordinateTime hv b
  have plus := polyEncodeAdd hx hy
  have times := polyEncodeMul hx hy
  simp only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] at plus times
  exact polyPack (polyPack plus (polyConst [])) (polyPack
    (polyConst (bitEncode ((0, 1) : ℕ × ℕ))) (polyPack times (polyConst [])))

-- Appending a high bit makes equality of natural numbers test equality of the
-- original payloads, including any trailing zeros.
private theorem edgeTest {es : Bits → Edges} {u v : Bits → Bits}
    (he : IsPolyTime fun z => bitEncode (es z)) (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun z => decide (((u z).length, (v z).length) ∈ es z) := by
  let cmp := fun x y : Bits => decide (decodeNat (x ++ [true]) = decodeNat (y ++ [true]))
  have hp : IsPolyTime fun z => cmp (firstFrame z) (afterFrame z) :=
    polyNatEq (polyAppend polyFirstFrame (polyConst [true]))
      (polyAppend polyAfterFrame (polyConst [true]))
  have inj : Function.Injective (fun x : Bits => decodeNat (x ++ [true])) := by
    have canon (x : Bits) : encodeNat (decodeNat (x ++ [true])) = x ++ [true] :=
      (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).mpr (.inr (by simp))
    intro x y h
    simpa only [canon, List.append_cancel_right_eq] using congrArg encodeNat h
  have hi : Function.Injective (bitEncode (α := ℕ × ℕ)) := by
    intro x y h
    simpa using congrArg (bitDecode (α := ℕ × ℕ)) h
  have hc : IsPolyTime fun z => bitEncode ((u z).length, (v z).length) :=
    polyPack (binaryLength hu) (binaryLength hv)
  convert polyAnyF (P := cmp) hp hc he using 2 with z
  have blocks : undelimitBlocks (bitEncode (es z)) = some ((es z).map bitEncode) :=
    undelimitBlocks_flatten_delimit _
  apply Bool.eq_iff_iff.mpr
  simp only [anyF, blocks, List.any_eq_true, List.mem_map, cmp, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨_, ⟨_, h, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨e, he', rfl⟩, eq⟩
    exact (hi (inj eq)).symm ▸ he'

private def emit (es : Edges) (i j : ℕ) (p : Tag × Tag) : Bits :=
  let l := arrange ((i, j), p)
  if useLink es l then delimit (bitEncode (chord l)) else []

private theorem emitTime {es : Bits → Edges} {u v : Bits → Bits}
    (he : IsPolyTime fun z => bitEncode (es z)) (hu : IsPolyTime u) (hv : IsPolyTime v)
    (p : Tag × Tag) : IsPolyTime fun z => emit (es z) (u z).length (v z).length p := by
  have eq : IsPolyTime fun z => decide ((u z).length = (v z).length) := by
    simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
      polyNatEq (binaryLength hu) (binaryLength hv)
  have test : IsPolyTime fun z =>
      useLink (es z) (arrange (((u z).length, (v z).length), p)) := by
    let op := fun i j : Bool => (i && decide (p.1.1 < p.2.1)) ||
      (j && decide (p.1.1 = p.2.1 ∧ p.1.2 = 0 ∧ p.2.2 = 1))
    convert IsPolyTime.combine op eq (edgeTest he hu hv) using 2 with z
    apply Bool.eq_iff_iff.mpr
    unfold useLink
    rw [decide_eq_true_eq]
    simp [op, arrange, Inside]
  exact polyIte test ((chordTime hu hv p.1 p.2).comp polyDelimit) (polyConst [])

private theorem emitAll {es : Bits → Edges} {u v : Bits → Bits}
    (he : IsPolyTime fun z => bitEncode (es z)) (hu : IsPolyTime u) (hv : IsPolyTime v)
    (ps : List (Tag × Tag)) :
    IsPolyTime fun z => ps.flatMap (emit (es z) (u z).length (v z).length) := by
  induction ps with
  | nil => exact polyConst []
  | cons p ps ih => exact polyAppend (emitTime he hu hv p) ih

private theorem payload (n : ℕ) (es : Edges) :
    bitEncode ((links n es).map chord) =
      (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
        (univ : Finset (Tag × Tag)).toList.flatMap (emit es i j) := by
  have aux (xs : List Link) :
      bitEncode ((xs.filter (useLink es)).map chord) =
        xs.flatMap fun l => if useLink es l then delimit (bitEncode (chord l)) else [] := by
    induction xs with
    | nil => rfl
    | cons l xs ih =>
      cases h : useLink es l <;>
        simp [h, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, ih]
  unfold links
  rw [aux]
  have prod {α β : Type} (xs : List α) (ys : List β) :
      xs ×ˢ ys = xs.flatMap fun x => ys.map (Prod.mk x) := by
    rfl
  simp only [prod, List.flatMap_map, List.flatMap_assoc]
  rfl

private theorem outputTime {es : Bits → Edges} {w : Bits → Bits}
    (he : IsPolyTime fun z => bitEncode (es z)) (hw : IsPolyTime w) :
    IsPolyTime fun z => bitEncode (output (w z).length (es z)) := by
  have gen : IsPolyTime fun z => bitEncode ((links (w z).length (es z)).map chord) := by
    simp only [payload]
    apply enumerate hw
    apply enumerate (polyAfterFrame.comp hw)
    exact emitAll (polyAfterFrame.comp (polyAfterFrame.comp he))
      (polyAfterFrame.comp polyFirstFrame) polyFirstFrame _
  have k : IsPolyTime fun z => bitEncode (6 * (w z).length) := by
    simpa only [BinaryNatEncoding.bitEncode_nat, decode_encodeNat] using
      polyEncodeMul (polyConst (encodeNat 6)) (binaryLength hw)
  exact polyPack gen k

-- Pad with isolated vertices so that the vertex bound is available as a word length.
private def padding (x : Bits) := x ++ (x ++ x)

private theorem capacity (n : ℕ) (es : Edges) :
    0 < (padding (encodeE n es)).length ∧
    n + 3 * es.length ≤ (padding (encodeE n es)).length := by
  have h : es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      omega
  simp only [padding, encodeE_eq, List.length_append, List.length_cons, List.length_replicate]
  omega

private theorem correct {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) =
      euclideanLineCoverDec (bitEncode (output (padding (encodeE n es)).length (gad n es))) := by
  have bounds : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he =>
    ⟨(hb e he).1, (hb e he).2.1⟩
  have good (e) (he : e ∈ gad n es) := (gad_good n es n le_rfl bounds).2 e he
  have hg : ∀ e ∈ gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧
      e.1 ≠ e.2 := fun e he =>
    ⟨(good e he).2.1, (good e he).2.2.1, (good e he).2.2.2.1⟩
  have equiv : (edgeGraph n es).Colorable 3 ↔ ∃ f, ColProper f (gad n es) :=
    (colorable_target_iff hb).symm.trans (colorable_iff_exists_colProper hg)
  obtain ⟨pos, cap⟩ := capacity n es
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, equiv]
  simp only [euclideanLineCoverDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · rintro ⟨_, f, hf⟩
    exact ⟨valid pos _, forward hf⟩
  · rintro ⟨_, h⟩
    exact ⟨bounds, backward (fun e he =>
      ⟨lt_of_lt_of_le (hg e he).1 cap, lt_of_lt_of_le (hg e he).2.1 cap⟩) h⟩

/-- **SAT reduces to EUCLIDEAN LINE COVER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Megiddo and Tamir (1982); Johnson (1982). -/
public theorem satDec_polyManyOneRed_euclideanLineCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec euclideanLineCoverDec
    := by
  choose n es code bounds using reduceCol_range
  have he : IsPolyTime fun x => bitEncode (gad (n x) (es x)) := by
    convert ((isPolyTime_reduceCol.comp isPolyTime_convF).comp polyAfterFrame).comp
      polyFirstFrame using 2 with x
    simp only [Function.comp_apply, code x, convF_encodeE]
    change _ = firstFrame (afterFrame (delimit (bitEncode (n x + 3 * (es x).length)) ++
      (delimit (bitEncode (gad (n x) (es x))) ++ bitEncode (3 : ℕ))))
    rw [afterFrame_delimit, firstFrame_delimit]
  have hw : IsPolyTime fun x => padding (reduceCol x) :=
    polyAppend isPolyTime_reduceCol (polyAppend isPolyTime_reduceCol isPolyTime_reduceCol)
  refine ⟨_, outputTime (es := fun x => gad (n x) (es x)) he hw, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, code x]
  exact correct (bounds x)

end MetaMathlibExt.Complexity.NPComplete.EuclideanLineCover
