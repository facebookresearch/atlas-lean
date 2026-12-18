/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Combinatorics.Additive.MaxMinIndecomposabilityLunarLevelSupport
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Tactic

/-!
# Nonextremal lunar numbers with level or degree restrictions

We prove the bound of Lemma 26 of Baily et al. by counting Boolean level supports and then
counting the digit strings above each support. The Boolean count uses a direct encoding,
rather than importing the paper's unformalized small-sumset counting lemma.

Normalize both factor supports to start at zero, and order them by their spans. Record the
translation, total span, smaller factor, and the two exceptional sets outside the unions
`A ∪ (k + B)` and `B ∪ (l + A)`. Each exceptional set has at most `d + 1` elements when
`|A + B| ≤ |A| + |B| + d`; it excludes zero and the total span. Sorted tuples padded with zero
therefore encode these sets in `n ^ ⌊d + 1⌋₊` ways each. The smaller factor needs at most `n / 2`
Boolean digits. Strong induction reconstructs the larger factor, giving at most
`n ^ (2 * d + 4) * 2 ^ (n / 2)` supports, including all translations.

For `a = b / 2`, a support of cardinality `k` lifts to at most `a ^ (n + 1 - k) * (b - a) ^ k`
digit strings. Nonextremality bounds `k`; the inequalities `a ≤ b - a ≤ 2 * a` and
`(b - a) / b ≤ 2 / 3` bound every such fiber by
`(b / 2) ^ (n + 1) * 2 ^ ((n + 1) / 6 + d / 2)`. Multiplying these estimates gives the wanted
bound, with a spare factor `2 ^ (-5 / 6)`. The zero-degree case has no nontrivial level factors.

For the low-degree bound use level one. The smaller span is at most `⌊v⌋₊`. The two deviation
centers differ by `(b - 1) / b ≥ 1 / 2`, so each exceptional set has size at most `d + 1 / 2`.
This saves one power of `n` across the two sets. Only digits on the support have a choice.

Outside the level-decomposable set, one factor reaches the middle level at most once.
If its degree exceeds `v`, the middle support of the product misses at least `v` positions
outside a translated interval. Otherwise the low-degree estimate applies, and replacing
`b - 1` by `b` in the exponential absorbs the extra factor of `n`.

## References

* Benjamin Baily, Justine Dell, Henry L. Fleischmann, Faye Jackson, Ethan Pesikoff,
  Steven J. Miller and Luke Reifenberg, *Indecomposability Over the Max-Min Semiring*,
  Journal of Integer Sequences 28 (2025), Article 25.2.7, Lemma 26.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Jackson/jackson5.html
-/

open Pointwise
namespace MetaMathlibExt

@[expose] public section

/-- **Level-decomposable lunar numbers.** Let $b$ and $n$ be natural numbers and
$a = \lfloor b/2 \rfloor$. For a lunar number $f$ of base $b$ and degree at most $n$, given by its
digits $f_0, \dots, f_n \in \{0, \dots, b - 1\}$, write $|f_a|$ for the number of indices $k \le n$
with $f_k \ge a$. The set $\mathcal{D}_b^n$ consists of the lunar numbers $h$ of base $b$ and
degree at most $n$ such that $h = f \otimes g$ for some lunar numbers $f$ and $g$ of base $b$ and
degree at most $n$ with $|f_a| \ge 2$ and $|g_a| \ge 2$, where $\otimes$ is the max-min product of
coefficient sequences.

For $b \ge 2$ we have $a \ge 1$, so $|f_a| \ge 2$ implies that $f$ has at least two nonzero
digits; hence $\mathcal{D}_b^n$ is contained in the set $\Sigma_b^n$ of decomposable lunar numbers
of degree at most $n$, and one writes $\mathcal{I}_b^n = \Sigma_b^n \setminus \mathcal{D}_b^n$.

Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7,
Section 2, before Remark 22. -/
public def lunarLevelDecomposableSet (b n : ℕ) : Set (Fin (n + 1) → Fin b) :=
  {h | ∃ f g : Fin (n + 1) → Fin b, 2 ≤ lunarLevelCount (b / 2) f ∧
    2 ≤ lunarLevelCount (b / 2) g ∧ maxMinMul (digitSeq f) (digitSeq g) = digitSeq h}



private def levelSupport {n b : ℕ} (a : ℕ) (f : Fin (n + 1) → Fin b) : Finset ℕ :=
  (Finset.univ.filter fun j => a ≤ (f j : ℕ)).map ⟨Fin.val, Fin.val_injective⟩

private theorem mem_levelSupport {n b a t : ℕ} (ha : 0 < a) (f : Fin (n + 1) → Fin b) :
    t ∈ levelSupport a f ↔ a ≤ digitSeq f t := by
  unfold levelSupport
  by_cases ht : t < n + 1
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, digitSeq, dite_eq_left ht]
    constructor
    · rintro ⟨j, hj, hjt⟩
      have heq : j = ⟨t, ht⟩ := Fin.ext hjt
      simpa only [heq] using hj
    · intro h
      exact ⟨⟨t, ht⟩, h, rfl⟩
  · rw [digitSeq_of_le f (Nat.le_of_not_gt ht)]
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact (ht j.isLt).elim
    · intro h
      omega

private theorem card_levelSupport {n b : ℕ} (a : ℕ) (f : Fin (n + 1) → Fin b) :
    (levelSupport a f).card = lunarLevelCount a f := by
  simp [levelSupport, lunarLevelCount]

private theorem levelSupport_add {n b a : ℕ} (ha : 0 < a) {f g h : Fin (n + 1) → Fin b}
    (hfg : maxMinMul (digitSeq f) (digitSeq g) = digitSeq h) :
    levelSupport a f + levelSupport a g = levelSupport a h := by
  ext t
  rw [Finset.mem_add, mem_levelSupport ha h, ← hfg, maxMinMul]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    have hle := le_min ((mem_levelSupport ha f).mp hi) ((mem_levelSupport ha g).mp hj)
    exact hle.trans (Finset.le_sup (f := fun p : ℕ × ℕ => min (digitSeq f p.1) (digitSeq g p.2))
      (b := (i, j)) (Finset.mem_antidiagonal.mpr rfl))
  · intro hle
    by_contra! hnone
    have hlt :
        (Finset.antidiagonal t).sup (fun p => min (digitSeq f p.1) (digitSeq g p.2)) < a := by
      apply (Finset.sup_lt_iff ha).mpr
      intro p hp
      by_contra! hp'
      exact hnone p.1 ((mem_levelSupport ha f).mpr (hp'.trans (min_le_left _ _))) p.2
        ((mem_levelSupport ha g).mpr (hp'.trans (min_le_right _ _)))
        (Finset.mem_antidiagonal.mp hp)
    exact (not_lt_of_ge hle) hlt

private theorem levelSupport_subset_range {n b : ℕ} (a : ℕ) (f : Fin (n + 1) → Fin b) :
    levelSupport a f ⊆ Finset.range (n + 1) := by
  intro j hj
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
  exact Finset.mem_range.mpr i.isLt

private theorem nonextremal_support_factorization {b n : ℕ} (hb : 2 ≤ b) {d : ℝ}
    {f g h : Fin (n + 1) → Fin b} (hh : h ∉ lunarHoeffdingExtremalSet b n d)
    (hfg : maxMinMul (digitSeq f) (digitSeq g) = digitSeq h) :
    levelSupport (b / 2) f + levelSupport (b / 2) g = levelSupport (b / 2) h ∧
      (((levelSupport (b / 2) f + levelSupport (b / 2) g).card : ℕ) : ℝ) ≤
        (levelSupport (b / 2) f).card + (levelSupport (b / 2) g).card + d := by
  have ha : 0 < b / 2 := by omega
  have heq := levelSupport_add ha hfg
  refine ⟨heq, ?_⟩
  rw [heq, card_levelSupport, card_levelSupport, card_levelSupport]
  exact lunarLevelCount_le_of_not_mem_lunarHoeffdingExtremalSet hfg hh
    (by omega : 1 ≤ b / 2) (by omega : b / 2 ≤ b - 1)



private def exceptions (A B : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (A + B) \ (A ∪ B.image (k + ·))

private theorem card_union_translate_ge (A B : Finset ℕ) (k : ℕ)
    (hA : ∀ x ∈ A, x ≤ k) : A.card + B.card ≤ (A ∪ B.image (k + ·)).card + 1 := by
  have hi : (A ∩ B.image (k + ·)).card ≤ 1 := by
    calc
      _ ≤ ({k} : Finset ℕ).card := Finset.card_le_card (by
        intro t ht
        obtain ⟨htA, htB⟩ := Finset.mem_inter.mp ht
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp htB
        have := hA _ htA
        exact Finset.mem_singleton.mpr (by omega))
      _ = 1 := Finset.card_singleton _
  have hc : (B.image (k + ·)).card = B.card :=
    Finset.card_image_of_injective _ (fun a b h => by omega)
  have he := Finset.card_union_add_card_inter A (B.image (k + ·))
  omega

private theorem union_translate_subset_add (A B : Finset ℕ) {k : ℕ} (hk : k ∈ A)
    (hB0 : 0 ∈ B) : A ∪ B.image (k + ·) ⊆ A + B := by
  intro t ht
  rcases Finset.mem_union.mp ht with h | h
  · exact Finset.mem_add.mpr ⟨t, h, 0, hB0, Nat.add_zero _⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_add.mpr ⟨k, hk, b, hb, rfl⟩

private theorem exceptions_card_le {A B : Finset ℕ} {k : ℕ} (hk : k ∈ A) (hB0 : 0 ∈ B)
    (hA : ∀ x ∈ A, x ≤ k) {d : ℝ} (hD : ((A + B).card : ℝ) ≤ A.card + B.card + d) :
    ((exceptions A B k).card : ℝ) ≤ d + 1 := by
  have hsize := Finset.card_sdiff_add_card_eq_card (union_translate_subset_add A B hk hB0)
  have hs : ((exceptions A B k).card : ℝ) + (A ∪ B.image (k + ·)).card = (A + B).card := by
    exact_mod_cast hsize
  have hmin : (A.card : ℝ) + B.card ≤ (A ∪ B.image (k + ·)).card + 1 := by
    exact_mod_cast card_union_translate_ge A B k hA
  linarith

private theorem exception_lt {n k l : ℕ} {A B : Finset ℕ}
    (hA : ∀ x ∈ A, x ≤ k) (hB : ∀ x ∈ B, x ≤ l) (hl : l ∈ B) (hn : k + l ≤ n)
    {t : ℕ} (ht : t ∈ exceptions A B k) : t < n := by
  have h := Finset.mem_sdiff.mp ht
  obtain ⟨x, hx, y, hy, e⟩ := Finset.mem_add.mp h.1
  have hx' := hA x hx
  have hy' := hB y hy
  have hn' : t ≠ k + l := by
    intro ht'
    apply h.2
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l, hl, ht'.symm⟩)
  omega

private theorem zero_not_mem_exceptions {A B : Finset ℕ} {k : ℕ} (hA0 : 0 ∈ A) :
    0 ∉ exceptions A B k := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hA0)

private def pad {m q z : ℕ} (hz : z < m) (E : Finset ℕ)
    (hE : ∀ t ∈ E, t < m) : Fin q → Fin m :=
  fun i => if hi : i.val < E.card then
    ⟨E.orderEmbOfFin rfl ⟨i, hi⟩, hE _ (E.orderEmbOfFin_mem rfl ⟨i, hi⟩)⟩
  else ⟨z, hz⟩

private theorem mem_iff_pad {m q z : ℕ} (hz : z < m) (E : Finset ℕ)
    (hE : ∀ t ∈ E, t < m) (hcard : E.card ≤ q) (hnz : z ∉ E) (t : ℕ) :
    t ∈ E ↔ t ≠ z ∧ ∃ i : Fin q, (pad hz E hE i : ℕ) = t := by
  constructor
  · intro ht
    have hmem : t ∈ Set.range (E.orderEmbOfFin (k := E.card) rfl) := by
      rwa [Finset.range_orderEmbOfFin]
    obtain ⟨i, hi⟩ := hmem
    refine ⟨fun e => hnz (e ▸ ht), ⟨⟨i, i.isLt.trans_le hcard⟩, ?_⟩⟩
    simpa only [pad, dite_eq_left i.isLt] using hi
  · rintro ⟨ht, i, hi⟩
    by_cases hsmall : i.val < E.card
    · rw [pad, dite_eq_left hsmall] at hi
      rw [← hi]
      exact E.orderEmbOfFin_mem rfl ⟨i, hsmall⟩
    · exact (ht (by simpa [pad, hsmall] using hi.symm)).elim

private theorem mem_second_of_first {t : ℕ} {C F G : Finset ℕ}
    (hF : F ⊆ C) (hG : G ⊆ C) :
    t ∈ G ↔ t ∉ C \ G ∧ (t ∈ F ∨ t ∈ C \ F) := by
  simp only [Finset.mem_sdiff, not_and, not_not]
  constructor
  · intro ht
    refine ⟨fun _ => ht, ?_⟩
    by_cases h : t ∈ F
    · exact Or.inl h
    · exact Or.inr ⟨hG ht, h⟩
  · rintro ⟨hf, hg | ⟨hc, _⟩⟩
    · exact hf (hF hg)
    · exact hf hc

private theorem reconstruct_second {k l : ℕ} (hk : 0 < k) (A B B' : Finset ℕ)
    (hB : ∀ x ∈ B, x ≤ l) (hB' : ∀ x ∈ B', x ≤ l)
    (h0 : 0 ∈ A) (hB0 : 0 ∈ B) (hB0' : 0 ∈ B')
    (h1 : k ∈ A) (h2 : l ∈ B) (h2' : l ∈ B')
    (hX : exceptions A B k = exceptions A B' k)
    (hY : exceptions B A l = exceptions B' A l) : B = B' := by
  let F (S : Finset ℕ) := A ∪ S.image (k + ·)
  let G (S : Finset ℕ) := S ∪ A.image (l + ·)
  have hGsub (S : Finset ℕ) (hl : l ∈ S) : G S ⊆ A + S := by
    rw [add_comm]
    exact union_translate_subset_add _ _ hl h0
  have hGiff (S : Finset ℕ) (hl : l ∈ S) {t : ℕ} (ht : t < l) : t ∈ G S ↔ t ∈ S := by
    change t ∈ S ∪ A.image (l + ·) ↔ t ∈ S
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h
      · exact h
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
        omega
    · exact Finset.mem_union_left _
  have hXeq (t : ℕ) : t ∈ exceptions A B k ↔ t ∈ exceptions A B' k := by rw [hX]
  have hYeq (t : ℕ) : t ∈ (A + B) \ G B ↔ t ∈ (A + B') \ G B' := by
    rw [add_comm A B, add_comm A B']
    exact Iff.of_eq (congrArg (t ∈ ·) hY)
  ext t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    obtain ht | rfl | ht := lt_trichotomy t l
    · have hf : t ∈ F B ↔ t ∈ F B' := by
        by_cases ha : t ∈ A
        · simp [F, ha]
        · simp only [F, Finset.mem_union, ha, false_or, Finset.mem_image]
          constructor
          · rintro ⟨b, hb, rfl⟩
            exact ⟨b, (ih b (by omega)).mp hb, rfl⟩
          · rintro ⟨b, hb, rfl⟩
            exact ⟨b, (ih b (by omega)).mpr hb, rfl⟩
      have recover (S : Finset ℕ) (h0S : 0 ∈ S) (hl : l ∈ S) :
          t ∈ G S ↔ t ∉ (A + S) \ G S ∧ (t ∈ F S ∨ t ∈ exceptions A S k) :=
        mem_second_of_first (union_translate_subset_add _ _ h1 h0S) (hGsub _ hl)
      rw [← hGiff B h2 ht, ← hGiff B' h2' ht, recover B hB0 h2, recover B' hB0' h2',
        hf, hXeq t, hYeq t]
    · simp [h2, h2']
    · simp [show t ∉ B from fun h => (not_le_of_gt ht) (hB _ h),
        show t ∉ B' from fun h => (not_le_of_gt ht) (hB' _ h)]

private structure FactorCodeInput (n w : ℕ) (d : ℝ) where
  shift : ℕ
  k : ℕ
  l : ℕ
  small : Finset ℕ
  large : Finset ℕ
  k_pos : 0 < k
  k_le_width : k ≤ w
  degree_le : shift + k + l ≤ n
  small_zero : 0 ∈ small
  large_zero : 0 ∈ large
  small_top : k ∈ small
  large_top : l ∈ large
  small_le : ∀ t ∈ small, t ≤ k
  large_le : ∀ t ∈ large, t ≤ l
  small_excess : ((small + large).card : ℝ) ≤ small.card + large.card + d

private abbrev FactorCode (n w q : ℕ) :=
  Fin n × Fin n × (Fin w → Bool) × (Fin q → Fin n) × (Fin q → Fin n)

private noncomputable def encode {n w : ℕ} {d : ℝ} (p : FactorCodeInput n w d) :
    FactorCode n w ⌊d + 1⌋₊ :=
  ⟨⟨p.shift, by have := p.k_pos; have := p.degree_le; omega⟩,
    ⟨p.k + p.l - 1, by have := p.k_pos; have := p.degree_le; omega⟩,
    (fun i => decide (i.val + 1 ∈ p.small)),
    pad (by have := p.k_pos; have := p.degree_le; omega : 0 < n)
      (exceptions p.small p.large p.k) (fun _ => exception_lt p.small_le p.large_le p.large_top
        (by have := p.degree_le; omega)),
    pad (by have := p.k_pos; have := p.degree_le; omega : 0 < n)
      (exceptions p.large p.small p.l) (fun _ => exception_lt p.large_le p.small_le p.small_top
        (by have := p.degree_le; omega))⟩

private theorem encode_injective {n w : ℕ} {d : ℝ} (hd : 0 ≤ d + 1) :
    Function.Injective (encode (n := n) (w := w) (d := d)) := by
  intro p r e
  have es := congrArg (fun c : FactorCode n w ⌊d + 1⌋₊ => c.1.val) e
  have em := congrArg (fun c : FactorCode n w ⌊d + 1⌋₊ => c.2.1.val) e
  have eA : p.small = r.small := by
    ext t
    rcases t with _ | t
    · simp [p.small_zero, r.small_zero]
    by_cases ht : t < w
    · have hc := congrFun (congrArg (fun c : FactorCode n w ⌊d + 1⌋₊ => c.2.2.1) e)
        (⟨t, ht⟩ : Fin w)
      change decide (t + 1 ∈ p.small) = decide (t + 1 ∈ r.small) at hc
      simpa only [decide_eq_decide] using hc
    · have hp : t + 1 ∉ p.small := fun h => by
        have := (p.small_le _ h).trans p.k_le_width
        omega
      have hr : t + 1 ∉ r.small := fun h => by
        have := (r.small_le _ h).trans r.k_le_width
        omega
      simp [hp, hr]
  have ek : p.k = r.k := by
    have h₁ := p.small_le _ (eA.symm ▸ r.small_top)
    have h₂ := r.small_le _ (eA ▸ p.small_top)
    omega
  have el : p.l = r.l := by
    change p.k + p.l - 1 = r.k + r.l - 1 at em
    have := p.k_pos
    have := r.k_pos
    omega
  have pad_inj {E F : Finset ℕ} (hE : ∀ t ∈ E, t < n) (hF : ∀ t ∈ F, t < n)
      (zE : 0 ∉ E) (zF : 0 ∉ F) (bE : (E.card : ℝ) ≤ d + 1)
      (bF : (F.card : ℝ) ≤ d + 1) (hn : 0 < n)
      (h : pad (q := ⌊d + 1⌋₊) hn E hE = pad hn F hF) : E = F := by
    ext t
    rw [mem_iff_pad hn E hE ((Nat.le_floor_iff hd).mpr bE) zE,
      mem_iff_pad hn F hF ((Nat.le_floor_iff hd).mpr bF) zF, h]
  have deg (x : FactorCodeInput n w d) : x.k + x.l ≤ n := by
    have := x.degree_le
    omega
  have eX : exceptions p.small p.large p.k = exceptions r.small r.large r.k := by
    apply pad_inj (fun _ => exception_lt p.small_le p.large_le p.large_top (deg p))
      (fun _ => exception_lt r.small_le r.large_le r.large_top (deg r))
      (zero_not_mem_exceptions p.small_zero) (zero_not_mem_exceptions r.small_zero)
      (exceptions_card_le p.small_top p.large_zero p.small_le p.small_excess)
      (exceptions_card_le r.small_top r.large_zero r.small_le r.small_excess)
    exact congrArg (fun c : FactorCode n w ⌊d + 1⌋₊ => c.2.2.2.1) e
  have eY : exceptions p.large p.small p.l = exceptions r.large r.small r.l := by
    apply pad_inj
      (fun _ => exception_lt p.large_le p.small_le p.small_top (by simpa [add_comm] using deg p))
      (fun _ => exception_lt r.large_le r.small_le r.small_top (by simpa [add_comm] using deg r))
      (zero_not_mem_exceptions p.large_zero) (zero_not_mem_exceptions r.large_zero)
    · exact exceptions_card_le p.large_top p.small_zero p.large_le
        (by simpa only [add_comm p.large p.small, add_comm (p.large.card : ℝ) p.small.card]
          using p.small_excess)
    · exact exceptions_card_le r.large_top r.small_zero r.large_le
        (by simpa only [add_comm r.large r.small, add_comm (r.large.card : ℝ) r.small.card]
          using r.small_excess)
    · exact congrArg (fun c : FactorCode n w ⌊d + 1⌋₊ => c.2.2.2.2) e
  have eB : p.large = r.large :=
    reconstruct_second p.k_pos p.small p.large r.large p.large_le
      (el.symm ▸ r.large_le) p.small_zero p.large_zero r.large_zero p.small_top p.large_top
      (el.symm ▸ r.large_top) (by rwa [← eA, ← ek] at eX) (by rwa [← eA, ← el] at eY)
  change p.shift = r.shift at es
  cases p
  cases r
  simp_all

private def supportProduct {n w : ℕ} {d : ℝ} (p : FactorCodeInput n w d) : Finset ℕ :=
  (p.small + p.large).image (p.shift + ·)

private theorem normalize_pair {n w : ℕ} {d : ℝ} {A B : Finset ℕ}
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) (hN : ∀ t ∈ A + B, t ≤ n)
    (hw : n / 2 ≤ w ∨ ∀ x ∈ A, x ≤ w)
    (hD : ((A + B).card : ℝ) ≤ A.card + B.card + d) :
    ∃ p : FactorCodeInput n w d, supportProduct p = A + B := by
  let a := A.min' (Finset.card_pos.mp (by omega : 0 < A.card))
  let b := B.min' (Finset.card_pos.mp (by omega : 0 < B.card))
  have ha : a ∈ A := Finset.min'_mem _ _
  have hb : b ∈ B := Finset.min'_mem _ _
  have hamin {x : ℕ} (hx : x ∈ A) : a ≤ x := Finset.min'_le _ x hx
  have hbmin {x : ℕ} (hx : x ∈ B) : b ≤ x := Finset.min'_le _ x hx
  let F := A.image (· - a)
  let G := B.image (· - b)
  have hF0 : 0 ∈ F := Finset.mem_image.mpr ⟨a, ha, Nat.sub_self a⟩
  have hG0 : 0 ∈ G := Finset.mem_image.mpr ⟨b, hb, Nat.sub_self b⟩
  have hF : F.card = A.card := Finset.card_image_of_injOn (fun _ hx _ hy h => by
    have := hamin hx
    have := hamin hy
    omega)
  have hG : G.card = B.card := Finset.card_image_of_injOn (fun _ hx _ hy h => by
    have := hbmin hx
    have := hbmin hy
    omega)
  let k := F.max' ⟨0, hF0⟩
  let l := G.max' ⟨0, hG0⟩
  have hk : k ∈ F := Finset.max'_mem _ _
  have hl : l ∈ G := Finset.max'_mem _ _
  have hkmax {x : ℕ} (hx : x ∈ F) : x ≤ k := Finset.le_max' _ x hx
  have hlmax {x : ℕ} (hx : x ∈ G) : x ≤ l := Finset.le_max' _ x hx
  have hkp : 0 < k := by
    by_contra! e
    have hsub : F ⊆ {0} := fun _ hx => Finset.mem_singleton.mpr (by have := hkmax hx; omega)
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hh
    omega
  have hlp : 0 < l := by
    by_contra! e
    have hsub : G ⊆ {0} := fun _ hx => Finset.mem_singleton.mpr (by have := hlmax hx; omega)
    have hh := Finset.card_le_card hsub
    simp only [Finset.card_singleton] at hh
    omega
  have he : (F + G).image ((a + b) + ·) = A + B := by
    ext t
    simp only [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨_, ⟨_, hx, _, hy, rfl⟩, rfl⟩
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x, hx', y, hy', by have := hamin hx'; have := hbmin hy'; omega⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨(x - a) + (y - b), ⟨x - a, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        y - b, Finset.mem_image.mpr ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
      have := hamin hx
      have := hbmin hy
      omega
  have hdeg : a + b + k + l ≤ n := by
    have ht : (a + b) + (k + l) ∈ A + B := by
      rw [← he]
      exact Finset.mem_image.mpr ⟨k + l, Finset.mem_add.mpr ⟨k, hk, l, hl, rfl⟩, rfl⟩
    simpa only [add_assoc] using hN _ ht
  have hfg : (F + G).card = (A + B).card := by
    rw [← he, Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  have hexc : ((F + G).card : ℝ) ≤ F.card + G.card + d := by rwa [hfg, hF, hG]
  have hwidth : min k l ≤ w := by
    rcases hw with hw | hw
    · omega
    · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hk
      have := hw x hx
      omega
  by_cases hkl : k ≤ l
  · exact ⟨⟨a + b, k, l, F, G, hkp, by omega, hdeg, hF0, hG0, hk, hl,
      fun _ => hkmax, fun _ => hlmax, hexc⟩, he⟩
  · refine ⟨⟨a + b, l, k, G, F, hlp, by omega, by omega, hG0, hF0, hl, hk,
      fun _ => hlmax, fun _ => hkmax, ?_⟩, ?_⟩
    · simpa only [add_comm G F, add_comm (G.card : ℝ) F.card] using hexc
    · simpa only [supportProduct, add_comm G F] using he

private theorem count_supports {n w : ℕ} (hn : 0 < n) {d u : ℝ} (hd : 0 ≤ d + 1)
    (hw : (w : ℝ) ≤ u) :
    ((Set.range (supportProduct (n := n) (w := w) (d := d))).ncard : ℝ) ≤
      (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ u := by
  let : Finite (FactorCodeInput n w d) := Finite.of_injective _ (encode_injective hd)
  have hc : Nat.card (FactorCodeInput n w d) ≤
      n * (n * (2 ^ w * (n ^ ⌊d + 1⌋₊ * n ^ ⌊d + 1⌋₊))) := by
    have h := Nat.card_le_card_of_injective _ (encode_injective (n := n) (w := w) hd)
    simpa [FactorCode, Nat.card_eq_fintype_card] using h
  have hr := Set.ncard_image_le (s := (Set.univ : Set (FactorCodeInput n w d)))
    (f := supportProduct)
  rw [Set.image_univ, Set.ncard_univ] at hr
  have hb : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (⌊d + 1⌋₊ : ℝ) ≤ d + 1 := Nat.floor_le hd
  have hc' : ((Set.range (supportProduct (n := n) (w := w) (d := d))).ncard : ℝ) ≤
      (n : ℝ) * ((n : ℝ) * ((2 : ℝ) ^ w *
        ((n : ℝ) ^ ⌊d + 1⌋₊ * (n : ℝ) ^ ⌊d + 1⌋₊))) := by
    exact_mod_cast hr.trans hc
  refine hc'.trans ?_
  calc
    _ = (n : ℝ) ^ (2 + (⌊d + 1⌋₊ : ℝ) + (⌊d + 1⌋₊ : ℝ)) *
        (2 : ℝ) ^ (w : ℝ) := by
      simp only [Real.rpow_add (by positivity : 0 < (n : ℝ)), Real.rpow_two,
        Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hb (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hw) (by positivity) (by positivity)



private theorem digit_fiber_bound {b m k : ℕ} (hb : 2 ≤ b) (hkm : k ≤ m)
    {d : ℝ} (hd : 0 ≤ d)
    (hk : (k : ℝ) ≤ ((b : ℝ) - (b / 2 : ℕ)) * m / b + d / 2) :
    ((b / 2 : ℕ) : ℝ) ^ (m - k) * ((b - b / 2 : ℕ) : ℝ) ^ k ≤
      ((b : ℝ) / 2) ^ m * (2 : ℝ) ^ ((m : ℝ) / 6 + d / 2) := by
  let a : ℝ := (b / 2 : ℕ)
  let c : ℝ := (b - b / 2 : ℕ)
  let r := c / a
  have ha : 0 < a := by
    change (0 : ℝ) < ((b / 2 : ℕ) : ℝ)
    exact_mod_cast (show 0 < b / 2 by omega)
  have hc : c = (b : ℝ) - a := Nat.cast_sub (by omega : b / 2 ≤ b)
  have hbpos : (0 : ℝ) < b := by positivity
  have hca : a ≤ c := by
    dsimp only [a, c]
    exact_mod_cast (show b / 2 ≤ b - b / 2 by omega)
  have hc2a : c ≤ 2 * a := by
    dsimp only [a, c]
    exact_mod_cast (show b - b / 2 ≤ 2 * (b / 2) by omega)
  have hc3 : 3 * c ≤ 2 * (b : ℝ) := by
    dsimp only [c]
    exact_mod_cast (show 3 * (b - b / 2) ≤ 2 * b by omega)
  have hr₁ : 1 ≤ r := (le_div_iff₀ ha).2 (by simpa using hca)
  have hr₂ : r ≤ 2 := (div_le_iff₀ ha).2 hc2a
  have hr0 : 0 < r := zero_lt_one.trans_le hr₁
  have hcb : c / (b : ℝ) ≤ 2 / 3 := (div_le_iff₀ hbpos).2 (by linarith)
  have hk' : (k : ℝ) ≤ (m : ℝ) / 2 + ((m : ℝ) / 6 + d / 2) := by
    have hh := mul_le_mul_of_nonneg_right hcb (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    rw [← hc, mul_div_right_comm] at hk
    linarith
  have har : a * r = c := by dsimp [r]; field_simp
  have hfactor : a ^ (m - k) * c ^ k = a ^ m * r ^ (k : ℝ) := by
    rw [← har, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkm, Real.rpow_natCast]
  have hp (x : ℝ) (hx : 0 < x) : (x * x) ^ ((m : ℝ) / 2) = x ^ m := by
    rw [Real.mul_rpow hx.le hx.le, ← Real.rpow_add hx,
      show (m : ℝ) / 2 + (m : ℝ) / 2 = m by ring, Real.rpow_natCast]
  have hgeom : a ^ m * r ^ ((m : ℝ) / 2) ≤ ((b : ℝ) / 2) ^ m := by
    rw [← hp a ha, ← Real.mul_rpow (by positivity : 0 ≤ a * a) hr0.le, mul_assoc, har,
      ← hp _ (by positivity : 0 < (b : ℝ) / 2)]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (a - c), hc]) (by positivity)
  change a ^ (m - k) * c ^ k ≤ _
  rw [hfactor]
  calc
    _ ≤ a ^ m * r ^ ((m : ℝ) / 2 + ((m : ℝ) / 6 + d / 2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hk') (by positivity)
    _ = (a ^ m * r ^ ((m : ℝ) / 2)) * r ^ ((m : ℝ) / 6 + d / 2) := by
      rw [Real.rpow_add hr0, mul_assoc]
    _ ≤ _ := mul_le_mul hgeom (Real.rpow_le_rpow hr0.le hr₂ (by positivity))
      (by positivity) (by positivity)


private theorem val_mem_support_iff {n b a : ℕ} (f : Fin (n + 1) → Fin b) (i : Fin (n + 1)) :
    i.val ∈ levelSupport a f ↔ a ≤ (f i : ℕ) := by
  constructor
  · intro hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
    have he : j = i := Fin.ext hji
    subst j
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩

private theorem ncard_fiber_le {b n a : ℕ} (ha : a ≤ b) {S : Finset ℕ}
    (hS : S ⊆ Finset.range (n + 1)) :
    {f : Fin (n + 1) → Fin b | levelSupport a f = S}.ncard ≤
      a ^ (n + 1 - S.card) * (b - a) ^ S.card := by
  classical
  let X := {f : Fin (n + 1) → Fin b | levelSupport a f = S}
  let K (i : Fin (n + 1)) : ℕ := if i.val ∈ S then b - a else a
  let enc (f : X) (i : Fin (n + 1)) : Fin (K i) :=
    if hp : i.val ∈ S then ⟨(f.val i).val - a, by
      have hx : a ≤ (f.val i).val := (val_mem_support_iff _ i).1 (f.prop.symm ▸ hp)
      have hlt := (f.val i).isLt
      simp only [K, ite_eq_left hp]
      omega⟩
    else ⟨(f.val i).val, by
      have hx : ¬ a ≤ (f.val i).val := fun h => hp (f.prop ▸ (val_mem_support_iff _ i).2 h)
      simpa [K, hp] using Nat.lt_of_not_ge hx⟩
  have hf : Function.Injective enc := by
    intro f g h
    apply Subtype.ext
    funext i
    apply Fin.ext
    have hvals := congrArg (fun e : (j : Fin (n + 1)) → Fin (K j) => (e i).val) h
    by_cases hp : i.val ∈ S
    · have hx := (val_mem_support_iff f.val i).1 (f.prop.symm ▸ hp)
      have hy := (val_mem_support_iff g.val i).1 (g.prop.symm ▸ hp)
      simp only [enc, dite_eq_left hp] at hvals
      omega
    · simpa [enc, hp] using hvals
  have hcard := Nat.card_le_card_of_injective enc hf
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_pi] at hcard
  simp only [Fintype.card_fin, K] at hcard
  let T := (Finset.univ : Finset (Fin (n + 1))).filter (fun i => i.val ∈ S)
  have hTS : T.map ⟨Fin.val, Fin.val_injective⟩ = S := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ht
      exact (Finset.mem_filter.mp hi).2
    · intro ht
      have ht' := Finset.mem_range.mp (hS ht)
      exact Finset.mem_map.mpr ⟨⟨t, ht'⟩, by simp [T, ht], rfl⟩
  have htc : T.card = S.card := by simpa only [Finset.card_map] using congrArg Finset.card hTS
  have hTc : Tᶜ.card = n + 1 - S.card := by simp [Finset.card_compl, htc]
  have hprod : (∏ i : Fin (n + 1), if i.val ∈ S then b - a else a) =
      a ^ (n + 1 - S.card) * (b - a) ^ S.card := by
    rw [← Finset.prod_mul_prod_compl T]
    have h₁ : (∏ i ∈ T, if i.val ∈ S then b - a else a) = (b - a) ^ S.card := by
      rw [← htc, ← Finset.prod_const]
      exact Finset.prod_congr rfl (fun _ hi => ite_eq_left ((Finset.mem_filter.mp hi).2))
    have h₂ : (∏ i ∈ Tᶜ, if i.val ∈ S then b - a else a) = a ^ (n + 1 - S.card) := by
      rw [← hTc, ← Finset.prod_const]
      exact Finset.prod_congr rfl (fun i hi => ite_eq_right (fun h => (Finset.mem_compl.mp hi)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))
    rw [h₁, h₂, mul_comm]
  simpa only [hprod] using hcard

private theorem finish_estimate (b n : ℕ) (d : ℝ) :
    ((2 : ℝ) ^ ((n : ℝ) / 2)) *
      (((b : ℝ) / 2) ^ (n + 1) * (2 : ℝ) ^ (((n : ℝ) + 1) / 6 + d / 2)) ≤
      (2 : ℝ) ^ (d / 2 - (n : ℝ) / 3) * (b : ℝ) ^ (n + 1) := by
  have h₂ : (0 : ℝ) < 2 := by norm_num
  rw [div_pow]
  calc
    _ = (b : ℝ) ^ (n + 1) *
        ((2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (((n : ℝ) + 1) / 6 + d / 2) /
          (2 : ℝ) ^ (n + 1)) := by ring
    _ = (b : ℝ) ^ (n + 1) * (2 : ℝ) ^ (d / 2 - (n : ℝ) / 3 - 5 / 6) := by
      rw [← Real.rpow_natCast (2 : ℝ) (n + 1), ← Real.rpow_add h₂, ← Real.rpow_sub h₂]
      congr 2
      push_cast
      ring
    _ ≤ _ := by
      rw [mul_comm ((2 : ℝ) ^ _) ((b : ℝ) ^ (n + 1))]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)

-- Partition by support, then bound each fiber by the choices for its digits.
private theorem count_by_support {b n a w : ℕ} {d u M : ℝ} {D : Set (Fin (n + 1) → Fin b)}
    (ha : a ≤ b) (hd : 0 ≤ d + 1) (hw : (w : ℝ) ≤ u) (hM : 0 ≤ M)
    (hs : ∀ h ∈ D, levelSupport a h ∈ Set.range (supportProduct (n := n) (w := w) (d := d)))
    (hbound : ∀ h ∈ D, (a : ℝ) ^ (n + 1 - (levelSupport a h).card) *
      ((b - a : ℕ) : ℝ) ^ (levelSupport a h).card ≤ M) :
    (D.ncard : ℝ) ≤ (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ u * M := by
  classical
  obtain hD | ⟨h, hh⟩ := D.eq_empty_or_nonempty
  · rw [hD, Set.ncard_empty, Nat.cast_zero]
    positivity
  obtain ⟨p, _⟩ := hs h hh
  have hnp : 0 < n := by have := p.k_pos; have := p.degree_le; omega
  let U := D.toFinite.toFinset
  let I := U.image (levelSupport a)
  have hU : U.card = D.ncard := by rw [Set.ncard_eq_toFinset_card D D.toFinite]
  have hsubset : (I : Set (Finset ℕ)) ⊆ Set.range (supportProduct (n := n) (w := w) (d := d)) := by
    intro t ht
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ht
    exact hs _ (D.toFinite.mem_toFinset.mp hh)
  let _ : Finite (FactorCodeInput n w d) := Finite.of_injective _ (encode_injective hd)
  have hI : (I.card : ℝ) ≤ (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ u := by
    have hc := Set.ncard_le_ncard hsubset (Set.finite_range _)
    rw [Set.ncard_coe_finset] at hc
    exact (Nat.cast_le.mpr hc).trans (count_supports hnp hd hw)
  have hF (S : Finset ℕ) (hS : S ∈ I) :
      (((U.filter fun h => levelSupport a h = S).card : ℕ) : ℝ) ≤ M := by
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hS
    have hSa := levelSupport_subset_range a h
    have hfib : ((U.filter fun f => levelSupport a f = levelSupport a h) :
        Set (Fin (n + 1) → Fin b)) ⊆ {f | levelSupport a f = levelSupport a h} := by
      intro f hf
      exact (Finset.mem_filter.mp hf).2
    have hcount := (Set.ncard_le_ncard hfib).trans
      (ncard_fiber_le ha hSa)
    rw [Set.ncard_coe_finset] at hcount
    have hcount' : (((U.filter fun f => levelSupport a f = levelSupport a h).card : ℕ) : ℝ) ≤
        (a : ℝ) ^ (n + 1 - (levelSupport a h).card) *
          ((b - a : ℕ) : ℝ) ^ (levelSupport a h).card := by exact_mod_cast hcount
    exact hcount'.trans (hbound _ (D.toFinite.mem_toFinset.mp hh))
  have hpart : (U.card : ℝ) = ∑ S ∈ I, ((U.filter fun h => levelSupport a h = S).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image (levelSupport a) U
  rw [← hU, hpart]
  calc
    _ ≤ ∑ _S ∈ I, M := Finset.sum_le_sum hF
    _ = (I.card : ℝ) * M := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hI hM

/-- **Bound on level-decomposable lunar numbers that are not Hoeffding extremal.** Let $b \ge 2$
and $n$ be natural numbers and $d > 0$ a real number. The number of elements of
$\mathcal{D}_b^n \setminus \mathcal{H}_b^n(d)$ is at most $n^{2d+4} 2^{d/2-n/3} b^{n+1}$, where
$\mathcal{D}_b^n$ is the set of level-decomposable lunar numbers of base $b$ and degree at most
$n$ and $\mathcal{H}_b^n(d)$ is the set of $d$-Hoeffding extremal ones.

Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7,
Lemma 26 (`jis-2025-25.2.7-lem-26`). -/
public theorem lunarLevelDecomposableSet_diff_ncard_le {b : ℕ} (hb : 2 ≤ b) (n : ℕ)
    {d : ℝ} (hd : 0 < d) :
    ((lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n d).ncard : ℝ) ≤
      (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ (d / 2 - n / 3) * (b : ℝ) ^ (n + 1) := by
  let D := lunarLevelDecomposableSet b n \ lunarHoeffdingExtremalSet b n d
  let a := b / 2
  have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    exact_mod_cast (Nat.div_mul_le_self n 2)
  have hs h (hh : h ∈ D) :
      levelSupport a h ∈ Set.range (supportProduct (n := n) (w := n / 2) (d := d)) := by
    obtain ⟨⟨f, g, hf, hg, hfg⟩, hH⟩ := hh
    obtain ⟨heq, hexc⟩ := nonextremal_support_factorization hb hH hfg
    have ht : ∀ t ∈ levelSupport a f + levelSupport a g, t ≤ n := by
      rw [heq]
      exact fun t ht => Nat.le_of_lt_succ (Finset.mem_range.mp (levelSupport_subset_range a h ht))
    obtain ⟨p, hp⟩ := normalize_pair (by rwa [card_levelSupport])
      (by rwa [card_levelSupport]) ht (Or.inl (le_refl (n / 2))) hexc
    exact ⟨p, hp.trans heq⟩
  let M := ((b : ℝ) / 2) ^ (n + 1) * (2 : ℝ) ^ (((n : ℝ) + 1) / 6 + d / 2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbound (h) (hh : h ∈ D) : (a : ℝ) ^ (n + 1 - (levelSupport a h).card) *
      ((b - a : ℕ) : ℝ) ^ (levelSupport a h).card ≤ M := by
    have hH := hh.2
    have haux := ((notMem_lunarHoeffdingExtremalSet_iff.mp hH) a
      (by dsimp [a]; omega) (by dsimp [a]; omega)).1
    have hsc : (levelSupport a h).card ≤ n + 1 := by
      simpa using Finset.card_le_card (levelSupport_subset_range a h)
    have hsmall : ((levelSupport a h).card : ℝ) ≤
        ((b : ℝ) - (a : ℝ)) * (n + 1 : ℕ) / b + d / 2 := by
      have ha : (a : ℝ) ≤ b := by dsimp [a]; exact_mod_cast (show b / 2 ≤ b by omega)
      have hl := abs_le.mp haux |>.2
      rw [← card_levelSupport] at hl
      have hc := mul_le_mul_of_nonneg_left (show (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) by
        exact_mod_cast (Nat.le_succ n)) (sub_nonneg.mpr ha)
      have := div_le_div_of_nonneg_right hc (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
      linarith
    simpa only [Nat.cast_add, Nat.cast_one] using digit_fiber_bound hb hsc hd.le hsmall
  calc
    (D.ncard : ℝ) ≤ (n : ℝ) ^ (2 * d + 4) * (2 : ℝ) ^ ((n : ℝ) / 2) * M :=
      count_by_support (by dsimp [a]; omega) (by positivity) hhalf hM hs hbound
    _ = (n : ℝ) ^ (2 * d + 4) * ((2 : ℝ) ^ ((n : ℝ) / 2) * M) := by rw [mul_assoc]
    _ ≤ (n : ℝ) ^ (2 * d + 4) * ((2 : ℝ) ^ (d / 2 - (n : ℝ) / 3) * (b : ℝ) ^ (n + 1)) :=
      mul_le_mul_of_nonneg_left (finish_estimate b n d) (by positivity)
    _ = _ := by rw [mul_assoc]

/-- **Decomposable lunar numbers.** For natural numbers $b$ and $n$, let $\mathcal{L}_b^n$ be the
set of lunar numbers of base $b$ and degree at most $n$, that is, polynomials
$c_0 \oplus c_1 x \oplus \dots \oplus c_n x^n$ with digits $c_k \in \{0, \dots, b - 1\}$. The set
$\Sigma_b^n$ of decomposable lunar numbers consists of the $h \in \mathcal{L}_b^n$ that factor as
$h = f \otimes g$ under the max-min product, with $f, g \in \mathcal{L}_b^n$ each having at least
two nonzero digits.

A monomial is $t x^m$ with $t \in \{0, \dots, b - 1\}$, so the factors are exactly the
non-monomials. Every factor of a nonzero lunar number of degree at most $n$ lies in
$\mathcal{L}_b^n$.

Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7,
Section 2, before Proposition 21. -/
public def lunarDecomposableSet (b n : ℕ) : Set (Fin (n + 1) → Fin b) :=
  {h | ∃ f g : Fin (n + 1) → Fin b, 2 ≤ lunarLevelCount 1 f ∧ 2 ≤ lunarLevelCount 1 g ∧
    maxMinMul (digitSeq f) (digitSeq g) = digitSeq h}

/-- **Decomposable lunar numbers with a low-degree factor.** Let $b \ge 2$ and $n$ be natural
numbers and let $d > 0$ and $v > 0$ be reals. Count the lunar numbers $h$ of base $b$ and degree at
most $n$ that lie in $\Sigma_b^n \setminus \mathcal{H}_b^n(d)$ (decomposable but not $d$-Hoeffding
extremal) and can be written as $h = f \otimes g$, with $\otimes$ the max-min product, where $f$
and $g$ are lunar numbers of base $b$ and degree at most $n$, each with at least two nonzero
digits, and every digit $f_k$ with $k > v$ is zero. Their number is at most
$v \, n^{2d+3} \, 2^v \, (b - 1)^{(b-1)n/b + d/2}$.

The factorization is required to be nontrivial, as in the source's proof; if trivial
factorizations $h = (b - 1) \otimes h$ counted, the claim would fail at $b = 2$, $n = 2$, $d = 5$,
$v = 10^{-4}$: the lunar number with digit string $(1, 1, 1)$, that is $1 \oplus x \oplus x^2$
with $\oplus$ the lunar sum (digitwise maximum), lies in $\Sigma_2^2 \setminus \mathcal{H}_2^2(5)$,
but the bound is $8192 \cdot 10^{-4} \cdot 2^{10^{-4}} < 1$.

Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7,
Lemma 27 (`jis-2025-25.2.7-lem-27`). -/
public theorem lunar_low_degree_factor_ncard_le {b : ℕ} (hb : 2 ≤ b) (n : ℕ) {d v : ℝ}
    (hd : 0 < d) (hv : 0 < v) :
    ({h | h ∈ lunarDecomposableSet b n \ lunarHoeffdingExtremalSet b n d ∧
        ∃ f g : Fin (n + 1) → Fin b, 2 ≤ lunarLevelCount 1 f ∧ 2 ≤ lunarLevelCount 1 g ∧
          (∀ k : Fin (n + 1), v < (k : ℝ) → (f k : ℕ) = 0) ∧
          maxMinMul (digitSeq f) (digitSeq g) = digitSeq h}.ncard : ℝ) ≤
      v * (n : ℝ) ^ (2 * d + 3) * (2 : ℝ) ^ v *
        ((b : ℝ) - 1) ^ (((b : ℝ) - 1) * n / b + d / 2) := by
  let D := {h | h ∈ lunarDecomposableSet b n \ lunarHoeffdingExtremalSet b n d ∧
    ∃ f g : Fin (n + 1) → Fin b, 2 ≤ lunarLevelCount 1 f ∧ 2 ≤ lunarLevelCount 1 g ∧
      (∀ k : Fin (n + 1), v < (k : ℝ) → (f k : ℕ) = 0) ∧
      maxMinMul (digitSeq f) (digitSeq g) = digitSeq h}
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hb₁ : (1 : ℝ) ≤ (b : ℝ) - 1 := by linarith
  have hib : 1 ≤ b - 1 := by omega
  have hs h (hh : h ∈ D) : levelSupport 1 h ∈
      Set.range (supportProduct (n := n) (w := ⌊v⌋₊) (d := d - 1 / 2)) := by
    obtain ⟨⟨_, hH⟩, f, g, hf, hg, hlow, hfg⟩ := hh
    have heq := levelSupport_add (by decide : 0 < 1) hfg
    have ht : ∀ t ∈ levelSupport 1 f + levelSupport 1 g, t ≤ n := by
      rw [heq]
      exact fun t ht => Nat.le_of_lt_succ (Finset.mem_range.mp (levelSupport_subset_range 1 h ht))
    have hw : ∀ x ∈ levelSupport 1 f, x ≤ ⌊v⌋₊ := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      have hi' := (Finset.mem_filter.mp hi).2
      apply (Nat.le_floor_iff hv.le).mpr
      exact le_of_not_gt fun e => (Nat.ne_of_gt hi') (hlow i e)
    -- Retain the gap between the two centers rather than bounding it below by zero.
    have hexc : ((levelSupport 1 f + levelSupport 1 g).card : ℝ) ≤
        (levelSupport 1 f).card + (levelSupport 1 g).card + (d - 1 / 2) := by
      rw [heq, card_levelSupport, card_levelSupport, card_levelSupport]
      obtain ⟨hprod, hfac⟩ := notMem_lunarHoeffdingExtremalSet_iff.mp hH 1 le_rfl hib
      have hgap : ((b : ℝ) - 1) * n / b + 1 / 2 ≤ ((b : ℝ) - 1) * (n + 1) / b := by
        rw [mul_add, mul_one, add_div]
        exact add_le_add_right ((le_div_iff₀ (by positivity : (0 : ℝ) < b)).mpr (by linarith)) _
      have hh₁ := (abs_le.mp hprod).2
      have hh₂ := (abs_le.mp (hfac f g hfg)).1
      rw [Nat.cast_one] at hh₁ hh₂
      linarith
    obtain ⟨p, hp⟩ := normalize_pair (by rwa [card_levelSupport])
      (by rwa [card_levelSupport]) ht (Or.inr hw) hexc
    exact ⟨p, hp.trans heq⟩
  let M := ((b : ℝ) - 1) ^ (((b : ℝ) - 1) * n / b + d / 2)
  have hM : 0 ≤ M := Real.rpow_nonneg (by linarith) _
  have hbound h (hh : h ∈ D) : (1 : ℝ) ^ (n + 1 - (levelSupport 1 h).card) *
      ((b - 1 : ℕ) : ℝ) ^ (levelSupport 1 h).card ≤ M := by
    have hcnt := (abs_le.mp ((notMem_lunarHoeffdingExtremalSet_iff.mp hh.1.2 1 le_rfl hib).1)).2
    rw [Nat.cast_one] at hcnt
    rw [one_pow, one_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one, card_levelSupport,
      ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hb₁ (by linarith)
  change (D.ncard : ℝ) ≤ _
  obtain hD | ⟨h, hh⟩ := D.eq_empty_or_nonempty
  · rw [hD, Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (by positivity) hM
  -- A nontrivial factor has positive span, so the extra factor v is at least one.
  obtain ⟨p, _⟩ := hs h hh
  have hv₁ : 1 ≤ v := by
    have hk : 1 ≤ ⌊v⌋₊ := p.k_pos.trans_le p.k_le_width
    simpa using (Nat.le_floor_iff hv.le).mp hk
  have hc := count_by_support (by omega : 1 ≤ b) (by linarith : 0 ≤ d - 1 / 2 + 1)
    (Nat.floor_le hv.le) hM hs (by simpa only [Nat.cast_one] using hbound)
  rw [show 2 * (d - 1 / 2) + 4 = 2 * d + 3 by ring] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) hv₁) (by positivity)) hM)

/- A factor reaching the middle level at most once confines the product's middle
support to a translate of the other factor's support. The second index is a nonzero
position of the first factor, so it bounds the degree lost by the other factor. -/
private def highWindow {n : ℕ} (b : ℕ) (v : ℝ) (p : Fin (n + 1) × Fin (n + 1)) :
    Set (Fin (n + 1) → Fin b) :=
  {h | v ≤ (p.2.val : ℝ) ∧ levelSupport (b / 2) h ⊆
    Finset.Icc p.1.val (p.1.val + (n - p.2.val))}

private theorem mem_highWindow {n b k : ℕ} (hb : 2 ≤ b) {v : ℝ}
    {f g h : Fin (n + 1) → Fin b} (hk : k ∈ levelSupport 1 f) (hv : v ≤ k)
    (hf : lunarLevelCount (b / 2) f ≤ 1)
    (hdeg : ∀ t ∈ levelSupport 1 f + levelSupport 1 g, t ≤ n)
    (he : levelSupport (b / 2) f + levelSupport (b / 2) g = levelSupport (b / 2) h) :
    h ∈ ⋃ p, highWindow b v p := by
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp hf
  have hkn := Finset.mem_range.mp (levelSupport_subset_range 1 f hk)
  refine Set.mem_iUnion.mpr ⟨(i, ⟨k, hkn⟩), hv, ?_⟩
  rw [← he]
  intro t ht
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp ht
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
  have hji : j = i := Finset.mem_singleton.mp (hi hj)
  have hy' : y ∈ levelSupport 1 g := (mem_levelSupport one_pos g).mpr
    (le_trans (by omega) ((mem_levelSupport (by omega : 0 < b / 2) g).mp hy))
  have hky := hdeg _ (Finset.mem_add.mpr ⟨k, hk, y, hy', rfl⟩)
  subst j
  change i.val + y ∈ Finset.Icc i.val (i.val + (n - k))
  rw [Finset.mem_Icc]
  omega

private theorem highWindow_ncard_le {n b : ℕ} (v : ℝ)
    (p : Fin (n + 1) × Fin (n + 1)) :
    ((highWindow b v p).ncard : ℝ) ≤ (2 : ℝ) ^ (-v) * (b : ℝ) ^ (n + 1) := by
  classical
  let W := highWindow b v p
  rcases W.eq_empty_or_nonempty with hW | ⟨h, hh⟩
  · change (W.ncard : ℝ) ≤ _
    rw [hW, Set.ncard_empty, Nat.cast_zero]
    positivity
  let J := Finset.Icc p.1.val (p.1.val + (n - p.2.val))
  let T := Finset.univ.filter (fun i : Fin (n + 1) => i.val ∈ J)
  have hT : T.card ≤ n - p.2.val + 1 := by
    have hle : T.card ≤ J.card := Finset.card_le_card_of_injOn Fin.val
      (fun _ hi => (Finset.mem_filter.mp hi).2) Fin.val_injective.injOn
    simpa [J, Nat.card_Icc, Nat.add_assoc] using hle
  let K (i : Fin (n + 1)) := if i ∈ T then b else b / 2
  let enc (f : W) (i : Fin (n + 1)) : Fin (K i) := ⟨(f.val i).val, by
    unfold K
    split_ifs with hi
    · exact (f.val i).isLt
    · exact lt_of_not_ge fun hge => hi (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, f.prop.2 ((val_mem_support_iff _ i).mpr hge)⟩)⟩
  have hinj : Function.Injective enc := by
    intro f g he
    apply Subtype.ext
    funext i
    exact Fin.ext (congrArg (@Fin.val (K i)) (congrFun he i))
  have hc := Nat.card_le_card_of_injective enc hinj
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_pi] at hc
  simp only [Fintype.card_fin, K, Finset.prod_ite, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.prod_const] at hc
  have hcomp : (Finset.univ.filter fun i => i ∉ T) = Tᶜ := by ext; simp
  rw [hcomp, Finset.card_compl, Fintype.card_fin] at hc
  let m := n + 1 - T.card
  have hm : v ≤ (m : ℝ) := hh.1.trans (by exact_mod_cast (show p.2.val ≤ m by
    dsimp [m]; have := p.2.isLt; omega))
  have ha : ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast Nat.div_mul_le_self b 2
  have hsum : T.card + m = n + 1 := by dsimp [m]; omega
  calc
    _ ≤ (b : ℝ) ^ T.card * ((b / 2 : ℕ) : ℝ) ^ m := by exact_mod_cast hc
    _ ≤ (b : ℝ) ^ T.card * ((b : ℝ) / 2) ^ m := by gcongr
    _ = (2 : ℝ) ^ (-(m : ℝ)) * (b : ℝ) ^ (n + 1) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, div_pow,
        ← mul_div_assoc, ← pow_add, hsum, div_eq_inv_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hm)) (by positivity)

/- With `r = (b - 1) / b`, the loss from replacing `b - 1` by `b` in a fiber
absorbs the extra power of `n` in the low-degree estimate. -/
private theorem exists_lift_constant {b : ℕ} (hb : 2 ≤ b) :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ n : ℕ, ∀ d : ℝ, 0 < d →
      (n : ℝ) * ((b : ℝ) - 1) ^ (((b : ℝ) - 1) * n / b + d / 2) ≤
        C * (b : ℝ) ^ (((b : ℝ) - 1) * n / b + d / 2) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  let r := ((b : ℝ) - 1) / b
  have hr : 0 < r := div_pos (by linarith) (by positivity)
  have hr' : r < 1 := (div_lt_one (by positivity : (0 : ℝ) < b)).mpr (by linarith)
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (by positivity) (Real.rpow_lt_one hr.le hr' hr)).bddAbove_range
  refine ⟨max 4 M, le_max_left _ _, ?_⟩
  intro n d hd
  have hbound : (n : ℝ) * (r ^ r) ^ n ≤ M := by
    simpa only [pow_one] using hM (Set.mem_range_self n)
  rw [← div_le_iff₀ (by positivity : 0 < (b : ℝ) ^ (((b : ℝ) - 1) * n / b + d / 2)),
    mul_div_assoc, ← Real.div_rpow (by linarith : 0 ≤ (b : ℝ) - 1) (by positivity)]
  refine le_trans ?_ (hbound.trans (le_max_right _ _))
  rw [← Real.rpow_mul_natCast hr.le]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  exact Real.rpow_le_rpow_of_exponent_ge hr hr'.le (by
    dsimp [r]; rw [div_mul_eq_mul_div]; linarith)

/-- **Bound on decomposable lunar numbers neither level decomposable nor extremal.** Fix an integer
$b \ge 2$. For a natural number $n$ let $\mathcal{I}_b^n = \Sigma_b^n \setminus \mathcal{D}_b^n$,
where $\Sigma_b^n$ is the set of decomposable lunar numbers of base $b$ and degree at most $n$ and
$\mathcal{D}_b^n$ the set of level-decomposable ones, and for a real $d$ let $\mathcal{H}_b^n(d)$
be the set of $d$-Hoeffding extremal ones. There is a constant $C > 0$ such that for every natural
number $n$ and all reals $d > 0$ and $v > 0$,
$$|\mathcal{I}_b^n \setminus \mathcal{H}_b^n(d)| \le
C \Big(v n^{2d+2} 2^v b^{(b-1)n/b + d/2} + n^2 2^{-v} b^{n+1}\Big).$$

Source: Baily, Dell, Fleischmann, Jackson, Pesikoff, Miller and Reifenberg, *Indecomposability
Over the Max-Min Semiring*, Journal of Integer Sequences 28 (2025), Article 25.2.7,
Lemma 28 (`jis-2025-25.2.7-lem-28`). -/
public theorem lunarIndecomposableLevel_diff_ncard_le {b : ℕ} (hb : 2 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ d v : ℝ, 0 < d → 0 < v →
      (((lunarDecomposableSet b n \ lunarLevelDecomposableSet b n) \
          lunarHoeffdingExtremalSet b n d).ncard : ℝ) ≤
        C * (v * (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v *
            (b : ℝ) ^ (((b : ℝ) - 1) * n / b + d / 2) +
          (n : ℝ) ^ 2 * (2 : ℝ) ^ (-v) * (b : ℝ) ^ (n + 1)) := by
  obtain ⟨C, hC, hbound⟩ := exists_lift_constant hb
  have hCpos : 0 < C := by linarith
  refine ⟨C, hCpos, ?_⟩
  intro n d v hd hv
  let D := (lunarDecomposableSet b n \ lunarLevelDecomposableSet b n) \
    lunarHoeffdingExtremalSet b n d
  change (D.ncard : ℝ) ≤ _
  by_cases hn : n = 0
  · subst n
    have he : D = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro h ⟨⟨⟨f, g, hf, _, _⟩, _⟩, _⟩
      rw [lunarLevelCount_singleton] at hf
      split at hf <;> omega
    rw [he, Set.ncard_empty, Nat.cast_zero]
    positivity
  have hn' := Nat.pos_of_ne_zero hn
  let W := ⋃ p : Fin (n + 1) × Fin (n + 1), highWindow b v p
  have hsplit : D ⊆ (D \ W) ∪ W := by grind
  have hc := (Set.ncard_le_ncard hsplit).trans (Set.ncard_union_le _ _)
  rw [mul_add]
  refine (show (D.ncard : ℝ) ≤ ((D \ W).ncard : ℝ) + W.ncard by exact_mod_cast hc).trans
    (add_le_add ?_ ?_)
  · have hlow : D \ W ⊆ {h | h ∈ lunarDecomposableSet b n \ lunarHoeffdingExtremalSet b n d ∧
        ∃ f g : Fin (n + 1) → Fin b, 2 ≤ lunarLevelCount 1 f ∧ 2 ≤ lunarLevelCount 1 g ∧
          (∀ k : Fin (n + 1), v < (k : ℝ) → (f k : ℕ) = 0) ∧
          maxMinMul (digitSeq f) (digitSeq g) = digitSeq h} := by
      rintro h ⟨⟨⟨hdec, hD⟩, hH⟩, hw⟩
      refine ⟨⟨hdec, hH⟩, ?_⟩
      obtain ⟨f, g, hf, hg, hfg⟩ := hdec
      have ht : ∀ t ∈ levelSupport 1 f + levelSupport 1 g, t ≤ n := by
        rw [levelSupport_add one_pos hfg]
        exact fun _ hm => Nat.le_of_lt_succ (Finset.mem_range.mp (levelSupport_subset_range 1 h hm))
      have he := levelSupport_add (by omega : 0 < b / 2) hfg
      by_cases hfl : 2 ≤ lunarLevelCount (b / 2) f
      · have hgl : lunarLevelCount (b / 2) g ≤ 1 := by
          by_contra! hgl
          exact hD ⟨f, g, hfl, hgl, hfg⟩
        refine ⟨g, f, hg, hf, ?_, ?_⟩
        · intro k hk
          by_contra hne
          rw [add_comm] at ht he
          exact hw (mem_highWindow hb ((val_mem_support_iff g k).mpr (Nat.pos_of_ne_zero hne))
            hk.le hgl ht he)
        · rw [← hfg]
          funext k
          have swap (x y : ℕ → ℕ) : maxMinMul x y k ≤ maxMinMul y x k := by
            apply Finset.sup_le
            rintro ⟨i, j⟩ hij
            change min (x i) (y j) ≤ _
            rw [min_comm]
            exact Finset.le_sup (f := fun p : ℕ × ℕ => min (y p.1) (x p.2)) (b := (j, i))
              (Finset.mem_antidiagonal.mpr ((add_comm j i).trans (Finset.mem_antidiagonal.mp hij)))
          exact le_antisymm (swap _ _) (swap _ _)
      · refine ⟨f, g, hf, hg, ?_, hfg⟩
        intro k hk
        by_contra hne
        exact hw (mem_highWindow hb ((val_mem_support_iff f k).mpr (Nat.pos_of_ne_zero hne))
          hk.le (by omega) ht he)
    refine (Nat.cast_le.mpr (Set.ncard_le_ncard hlow)).trans
      ((lunar_low_degree_factor_ncard_le hb n hd hv).trans ?_)
    have hpow : (n : ℝ) ^ (2 * d + 3) = (n : ℝ) ^ (2 * d + 2) * n := by
      rw [show 2 * d + 3 = 2 * d + 2 + 1 by ring, Real.rpow_add (by positivity), Real.rpow_one]
    rw [hpow]
    have h := mul_le_mul_of_nonneg_left (hbound n d hd)
      (by positivity : 0 ≤ v * (n : ℝ) ^ (2 * d + 2) * (2 : ℝ) ^ v)
    convert h using 1 <;> ring
  · let M := (2 : ℝ) ^ (-v) * (b : ℝ) ^ (n + 1)
    have hW := Set.ncard_iUnion_le_of_fintype (highWindow (n := n) b v)
    calc
      _ ≤ ∑ p : Fin (n + 1) × Fin (n + 1), ((highWindow b v p).ncard : ℝ) := by
        exact_mod_cast hW
      _ ≤ ∑ _p : Fin (n + 1) × Fin (n + 1), M :=
        Finset.sum_le_sum fun p _ => highWindow_ncard_le v p
      _ = ((n : ℝ) + 1) ^ 2 * M := by simp [sq]
      _ ≤ C * (n : ℝ) ^ 2 * M := by
        apply mul_le_mul_of_nonneg_right _ (by dsimp [M]; positivity)
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn'
        nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sq_nonneg (n : ℝ))]
      _ = _ := by dsimp [M]; ring

end

end MetaMathlibExt
