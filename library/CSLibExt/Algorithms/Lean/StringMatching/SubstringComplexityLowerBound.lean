/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.SubstringComplexity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.GetD

/-!
# Worst-case optimality of the substring-complexity space bound

For a string of length `n` and substring complexity `δ` (`substringComplexity`), block trees use
`O(δ * max 1 (log (n / δ)))` words. This module proves that no encoding does better in the worst
case: for all integers `2 ≤ δ ≤ n`, every encoding that is injective on the strings of length `n`
over `n` letters with complexity exactly `δ` gives one of them a code of
`Ω(δ * max 1 (log (n / δ)) * log n)` bits (`exists_long_encoding_of_substringComplexity`). The value
`δ = 1` is different: it is attained exactly by the nonempty powers of a letter
(`substringComplexity_eq_one_iff`).

The proof counts strings.

* If `n < 16 * δ`, the words `σ 0, …, σ (δ - 1), σ (δ - 1), …, σ (δ - 1)` for the permutations `σ`
  of `δ` letters are `δ!` strings of complexity `δ`.
* If `16 * δ ≤ n`, put about `δ / 8` markers into a blank string at each of about
  `log₁₆ (n / δ)` geometrically growing scales. Each marker has its own range of positions and
  one of `δ / 2` letters, and the letters not used by a marker follow at the end. Two markers at
  positions `p < q` satisfy `p + 1 ≤ (δ - δ / 2) * (q - p)`, so a window of length `k` that
  contains two markers starts at one of the first `(δ - δ / 2) * (k - 1)` positions. This leaves
  at most `δ * k` distinct windows of each length `k ≥ 1`, and exactly `δ` letters.
-/

public section

namespace Cslib.CombinatoricsOnWords

/-! ### Code lengths -/

/-- If `β` has at most `2 ^ w` symbols and `1 ≤ w`, then an injective map `enc` from a nonempty
finite type `ι` to the words over `β` has a value of some length `ℓ` with
`|ι| ≤ 2 ^ (2 * (w * ℓ))`. -/
private theorem exists_long_code {ι β : Type*} [Fintype ι] [Nonempty ι] [Finite β] {w : ℕ}
    (hw : 1 ≤ w) (hβ : Nat.card β ≤ 2 ^ w) (enc : ι → List β)
    (inj : Function.Injective enc) :
    ∃ i, Fintype.card ι ≤ 2 ^ (2 * (w * (enc i).length)) := by
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card] at hβ
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ (enc i).length
  refine ⟨i, ?_⟩
  let look (j : ι) : Fin (enc i).length → Option β := fun r ↦ (enc j)[r.val]?
  have look_inj : Function.Injective look := by
    intro a b hab
    apply inj
    apply List.ext_getElem?
    intro r
    by_cases hr : r < (enc i).length
    · exact congrFun hab ⟨r, hr⟩
    · rw [List.getElem?_eq_none ((hi a).trans (not_lt.mp hr)),
        List.getElem?_eq_none ((hi b).trans (not_lt.mp hr))]
  have base : Fintype.card β + 1 ≤ 2 ^ (2 * w) := by
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have h2 : 2 ^ 1 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    calc Fintype.card β + 1 ≤ 2 ^ w * 2 := by omega
      _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_left _ (by simpa using h2)
      _ = 2 ^ (2 * w) := by rw [← pow_add, two_mul]
  calc Fintype.card ι ≤ Fintype.card (Fin (enc i).length → Option β) :=
        Fintype.card_le_of_injective look look_inj
    _ = (Fintype.card β + 1) ^ (enc i).length := by simp
    _ ≤ (2 ^ (2 * w)) ^ (enc i).length := Nat.pow_le_pow_left base _
    _ = 2 ^ (2 * (w * (enc i).length)) := by rw [← pow_mul, mul_assoc]

/-! ### Counting windows -/

/-- The number of distinct windows of length `k` of the word `g 0, …, g (n - 1)` is at most
`|A| + |B|` if every window either starts at a position in `A` or is a word in `B`. -/
private theorem count_le {α : Type*} (g : ℕ → α) (n k : ℕ) (A : Finset ℕ) (B : Finset (List α))
    (cover : ∀ x, x + k ≤ n → x ∈ A ∨ (List.range k).map (fun r ↦ g (x + r)) ∈ B) :
    distinctSubstringCount ((List.range n).map g) k ≤ A.card + B.card := by
  classical
  have sub : {s : List α | s.IsInfix ((List.range n).map g) ∧ s.length = k} ⊆
      ↑(A.image (fun x ↦ (List.range k).map (fun r ↦ g (x + r))) ∪ B) := by
    rintro s ⟨⟨u, v, huv⟩, rfl⟩
    have len : u.length + s.length + v.length = n := by
      simpa [add_assoc] using congrArg List.length huv
    have eq : s = (List.range s.length).map (fun r ↦ g (u.length + r)) := by
      apply List.ext_getElem?
      intro r
      by_cases hr : r < s.length
      · have h := congrArg (·[u.length + r]?) huv
        simp only [List.append_assoc] at h
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_append_left hr] at h
        rw [h]
        simp [List.getElem?_range hr, List.getElem?_range (show u.length + r < n by omega)]
      · rw [List.getElem?_eq_none (not_lt.mp hr), List.getElem?_eq_none (by simpa using hr)]
    rw [Finset.coe_union, Finset.coe_image]
    rcases cover u.length (by omega) with h | h
    · exact Or.inl ⟨_, h, eq.symm⟩
    · exact Or.inr (eq ▸ h)
  calc distinctSubstringCount ((List.range n).map g) k
      ≤ (A.image (fun x ↦ (List.range k).map (fun r ↦ g (x + r))) ∪ B).card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ ≤ A.card + B.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_image_le _)

/-- If all elements of `A` are letters of `T`, then `T` has at least `|A|` substrings of length
one. -/
private theorem card_le_count_one {α : Type*} (T : List α) (A : Finset α) (h : ∀ a ∈ A, a ∈ T) :
    A.card ≤ distinctSubstringCount T 1 := by
  classical
  rw [← Finset.card_image_of_injective A (f := fun a ↦ [a]) List.singleton_injective,
    ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (T.sublists.finite_toSet.subset fun s hs ↦
    List.mem_sublists.mpr hs.1.sublist)
  intro s hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
  obtain ⟨p, q, eq⟩ := List.mem_iff_append.mp (h a ha)
  exact ⟨⟨p, q, by simp [eq]⟩, rfl⟩

/-- If `T` has at least `δ` distinct substrings of length one and at most `δ * k` of each length
`k ≥ 1`, then its substring complexity is `δ`. -/
private theorem complexity_eq {α : Type*} (T : List α) {δ : ℕ}
    (lower : δ ≤ distinctSubstringCount T 1)
    (upper : ∀ k, 1 ≤ k → distinctSubstringCount T k ≤ δ * k) :
    (substringComplexity T).val = δ := by
  refine (substringComplexity T).property.unique ⟨⟨1, le_rfl, ?_⟩, ?_⟩
  · have h := upper 1 le_rfl
    rw [show distinctSubstringCount T 1 = δ by omega]
    simp
  · rintro r ⟨k, hk, rfl⟩
    rw [div_le_iff₀ (by exact_mod_cast hk)]
    exact_mod_cast upper k hk

/-! ### Complexity one -/

/-- **Strings of substring complexity one.** A string `T` over any alphabet has substring
complexity `1` if and only if it is a power `a ^ m` of a single letter `a` with `m ≥ 1`. Here the
substring complexity is the maximum over `k ≥ 1` of the number of distinct substrings of length
`k` divided by `k`; the empty string has complexity `0`. -/
theorem substringComplexity_eq_one_iff {α : Type*} (T : List α) :
    (substringComplexity T).val = 1 ↔ ∃ (a : α) (m : ℕ), 1 ≤ m ∧ T = List.replicate m a := by
  classical
  constructor
  · intro h
    have le_one : T.toFinset.card ≤ 1 := by
      have h1 := (substringComplexity T).property.2 ⟨1, le_rfl, rfl⟩
      rw [h, Nat.cast_one, div_one, Nat.cast_le_one] at h1
      exact (card_le_count_one T T.toFinset fun a ↦ List.mem_toFinset.mp).trans h1
    cases T with
    | nil =>
      obtain ⟨k, hk, eq⟩ := (substringComplexity ([] : List α)).property.1
      have empty : {s : List α | s.IsInfix [] ∧ s.length = k} = ∅ :=
        Set.eq_empty_of_forall_notMem fun s hs ↦ by
          have h1 := hs.1.length_le
          have h2 := hs.2
          rw [List.length_nil] at h1
          omega
      rw [h, distinctSubstringCount, empty, Set.ncard_empty, Nat.cast_zero, zero_div] at eq
      exact absurd eq one_ne_zero
    | cons a T =>
      refine ⟨a, (a :: T).length, by simp, List.eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ ?_⟩⟩
      exact Finset.card_le_one.mp le_one b (List.mem_toFinset.mpr hb) a (by simp)
  · rintro ⟨a, m, hm, rfl⟩
    have eq : List.replicate m a = (List.range m).map fun _ ↦ a := by simp
    refine (complexity_eq (δ := 1) _ ?_ fun k hk ↦ ?_).trans Nat.cast_one
    · exact card_le_count_one _ {a} (by simpa using by omega)
    · rw [eq]
      refine (count_le _ m k ∅ {List.replicate k a} fun x _ ↦ Or.inr (by simp)).trans ?_
      simpa using hk

/-! ### Sparse words -/

/-- Let `g 0, …, g (n - 1)` be a word whose last `tail` letters are arbitrary, and which before
them carries a letter from `U` at each position in `pos` and the blank `z` elsewhere. Suppose that
`|U| ≤ s ≤ δ`, that `tail + |U| + 1 = δ`, and that `p + 1 ≤ (δ - s) * (q - p)` for all positions
`p < q` in `pos`. Then the word has at most `δ * k` distinct windows of each length `k ≥ 1`. -/
private theorem sparse_count_le {α : Type*} (z : α) (g : ℕ → α) {n δ s tail k : ℕ}
    (pos : Set ℕ) (U : Finset α) (hU : U.card ≤ s) (hs : s ≤ δ) (ht : tail + U.card + 1 = δ)
    (mark : ∀ x ∈ pos, x < n - tail → g x ∈ U)
    (blank : ∀ x ∉ pos, x < n - tail → g x = z)
    (sep : ∀ p ∈ pos, ∀ q ∈ pos, p < q → p + 1 ≤ (δ - s) * (q - p)) (hk : 1 ≤ k) :
    distinctSubstringCount ((List.range n).map g) k ≤ δ * k := by
  classical
  let single (a : α) (r : ℕ) : List α := (List.range k).map (fun i ↦ if i = r then a else z)
  let A : Finset ℕ := Finset.Ico (n + 1 - k - tail) (n + 1 - k) ∪ Finset.range ((δ - s) * (k - 1))
  let B : Finset (List α) :=
    insert (List.replicate k z) ((U ×ˢ Finset.range k).image fun a ↦ single a.1 a.2)
  have cA : A.card ≤ tail + (δ - s) * (k - 1) :=
    (Finset.card_union_le _ _).trans (by simp only [Nat.card_Ico, Finset.card_range]; omega)
  have cB : B.card ≤ U.card * k + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans (by simp)) _)
  refine (count_le g n k A B ?_).trans ?_
  · intro x hx
    by_cases last : n - tail < x + k
    · refine Or.inl (Finset.mem_union_left _ (Finset.mem_Ico.mpr ?_))
      omega
    have inside (r : ℕ) (hr : r < k) : x + r < n - tail := by omega
    by_cases two : ∃ p ∈ pos, ∃ q ∈ pos, x ≤ p ∧ p < q ∧ q < x + k
    · obtain ⟨p, hp, q, hq, hxp, hpq, hqk⟩ := two
      refine Or.inl (Finset.mem_union_right _ (Finset.mem_range.mpr ?_))
      have h := sep p hp q hq hpq
      have h' : (δ - s) * (q - p) ≤ (δ - s) * (k - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    right
    by_cases one : ∃ p ∈ pos, x ≤ p ∧ p < x + k
    · obtain ⟨p, hp, hxp, hpk⟩ := one
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(g p, p - x), ?_, ?_⟩)
      · exact Finset.mem_product.mpr ⟨mark p hp (by have := inside (p - x) (by omega); omega),
          Finset.mem_range.mpr (by simp only; omega)⟩
      · refine List.map_congr_left fun r hr ↦ ?_
        have hr' := List.mem_range.mp hr
        by_cases e : r = p - x
        · simp only [e, ite_true]
          congr 1; omega
        · simp only [e, ite_false]
          refine (blank (x + r) (fun mem ↦ two ?_) (inside r hr')).symm
          rcases lt_or_gt_of_ne (show x + r ≠ p by omega) with h | h
          · exact ⟨x + r, mem, p, hp, by omega, h, hpk⟩
          · exact ⟨p, hp, x + r, mem, hxp, h, by omega⟩
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
      intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
      have hr' := List.mem_range.mp hr
      exact blank (x + r) (fun mem ↦ one ⟨x + r, mem, by omega, by omega⟩) (inside r hr')
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h1 : U.card * j ≤ s * j := Nat.mul_le_mul_right _ hU
    have h2 : s * j + (δ - s) * j = δ * j := by rw [← add_mul, Nat.add_sub_cancel' hs]
    simp only [Nat.add_sub_cancel, mul_add, mul_one] at cA cB ⊢
    omega

/-! ### Markers at geometrically growing scales -/

/-- The slot `(i, g)` with `g < m` holds the positions `R * (4 ^ i * (2 * (m + g))) + o` with
`o < R`. If `(i, g)` precedes `(i', g')` lexicographically, `g' < m`, `1 ≤ c`, and `m = 1` or
`4 * m ≤ c + 1`, then every position `p` in the first slot precedes every position `q` of the form
`R * (4 ^ i' * (2 * (m + g'))) + o'`, and `p + 1 ≤ c * (q - p)`. -/
private theorem slot_sep {R m c i i' g g' o o' : ℕ} (hc : 1 ≤ c) (hm : m = 1 ∨ 4 * m ≤ c + 1)
    (hg : g < m) (hg' : g' < m) (ho : o < R) (lt : i < i' ∨ i = i' ∧ g < g') :
    R * (4 ^ i * (2 * (m + g))) + o < R * (4 ^ i' * (2 * (m + g'))) + o' ∧
      R * (4 ^ i * (2 * (m + g))) + o + 1 ≤
        c * (R * (4 ^ i' * (2 * (m + g'))) + o' - (R * (4 ^ i * (2 * (m + g))) + o)) := by
  let X := R * 4 ^ i
  have hX : R ≤ X := Nat.le_mul_of_pos_right _ (by positivity)
  have first : R * (4 ^ i * (2 * (m + g))) = 2 * (X * m) + 2 * (X * g) := by simp only [X]; ring
  rw [first]
  rcases lt with lt | ⟨rfl, lt⟩
  · have grow : 8 * (X * m) ≤ R * (4 ^ i' * (2 * (m + g'))) := by
      calc 8 * (X * m) = R * (4 ^ (i + 1) * (2 * m)) := by simp only [X]; ring
        _ ≤ R * (4 ^ i' * (2 * (m + g'))) := by gcongr <;> omega
    have room : X * g + X ≤ X * m := by
      calc X * g + X = X * (g + 1) := by ring
        _ ≤ X * m := Nat.mul_le_mul_left _ hg
    refine ⟨by omega, ?_⟩
    exact le_trans (by omega) (Nat.mul_le_mul_right _ hc)
  · have second : R * (4 ^ i * (2 * (m + g'))) = 2 * (X * m) + 2 * (X * g') := by
      simp only [X]; ring
    have step : X * g + X ≤ X * g' := by
      calc X * g + X = X * (g + 1) := by ring
        _ ≤ X * g' := Nat.mul_le_mul_left _ lt
    have room : X * g + 2 * X ≤ X * m := by
      calc X * g + 2 * X = X * (g + 2) := by ring
        _ ≤ X * m := Nat.mul_le_mul_left _ (by omega)
    have budget : 4 * (X * m) ≤ X * c + X := by
      calc 4 * (X * m) = X * (4 * m) := by ring
        _ ≤ X * (c + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = X * c + X := by ring
    rw [second]
    refine ⟨by omega, ?_⟩
    calc 2 * (X * m) + 2 * (X * g) + o + 1 ≤ c * X := by rw [mul_comm c X]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Let `2 ≤ δ`, `1 ≤ R` and `1 ≤ m`, let `m = 1` or `4 * m ≤ δ - δ / 2 + 1`, and let
`R * 4 ^ L * m + δ ≤ n`. Then the assignments of an offset below `R` and one of `δ / 2` letters to
each of `L * m` markers embed into the strings of length `n` over `n` letters with substring
complexity `δ`. -/
private theorem exists_marker_family {n δ L m R : ℕ} (hδ : 2 ≤ δ) (hR : 1 ≤ R) (hm₁ : 1 ≤ m)
    (hm : m = 1 ∨ 4 * m ≤ δ - δ / 2 + 1) (fit : R * 4 ^ L * m + δ ≤ n) :
    ∃ φ : (Fin L × Fin m → Fin R × Fin (δ / 2)) → List (Fin n), Function.Injective φ ∧
      ∀ θ, (φ θ).length = n ∧ (substringComplexity (φ θ)).val = δ := by
  classical
  let e (v : ℕ) : Fin n := ⟨v % n, Nat.mod_lt _ (by omega)⟩
  have e_inj {a b : ℕ} (ha : a < n) (hb : b < n) (h : e a = e b) : a = b := by
    simpa [e, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h
  let p (θ : Fin L × Fin m → Fin R × Fin (δ / 2)) (u : Fin L × Fin m) : ℕ :=
    R * (4 ^ u.1.val * (2 * (m + u.2.val))) + (θ u).1.val
  have sep (θ θ' u u') (h : u.1 < u'.1 ∨ u.1 = u'.1 ∧ u.2 < u'.2) :
      p θ u < p θ' u' ∧ p θ u + 1 ≤ (δ - δ / 2) * (p θ' u' - p θ u) :=
    slot_sep (by omega) hm u.2.isLt u'.2.isLt (θ u).1.isLt (by
      rcases h with h | ⟨h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨congrArg Fin.val h, h'⟩)
  have tri (u u' : Fin L × Fin m) : (u.1 < u'.1 ∨ u.1 = u'.1 ∧ u.2 < u'.2) ∨ u = u' ∨
      (u'.1 < u.1 ∨ u'.1 = u.1 ∧ u'.2 < u.2) := by
    rcases lt_trichotomy u.1 u'.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy u.2 u'.2 with h' | h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inl (Prod.ext h h'))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  have p_inj {θ θ' u u'} (h : p θ u = p θ' u') : u = u' := by
    rcases tri u u' with t | t | t
    · exact absurd h (sep θ θ' u u' t).1.ne
    · exact t
    · exact absurd h.symm (sep θ' θ u' u t).1.ne
  have p_lt (θ u) : p θ u < R * 4 ^ L * m := by
    have h1 : 4 ^ (u.1.val + 1) ≤ 4 ^ L := Nat.pow_le_pow_right (by decide) u.1.isLt
    have h2 : R * 4 ^ u.1.val * (u.2.val + 1) ≤ R * 4 ^ u.1.val * m :=
      Nat.mul_le_mul_left _ u.2.isLt
    have h3 : R ≤ R * 4 ^ u.1.val := Nat.le_mul_of_pos_right _ (by positivity)
    have h4 := (θ u).1.isLt
    calc p θ u < 4 * (R * 4 ^ u.1.val * m) := by
          have : p θ u = 2 * (R * 4 ^ u.1.val * m) + 2 * (R * 4 ^ u.1.val * u.2.val) +
              (θ u).1.val := by simp only [p]; ring
          rw [this]
          rw [mul_add, mul_one] at h2
          omega
      _ = R * 4 ^ (u.1.val + 1) * m := by ring
      _ ≤ R * 4 ^ L * m := by gcongr
  have p_pos (θ u) : 0 < p θ u := by
    have : 0 < R * (4 ^ u.1.val * (2 * (m + u.2.val))) := by positivity
    exact this.trans_le (Nat.le_add_right _ _)
  -- The letters used by the markers, and the letters that a tail has to supply.
  let used (θ : Fin L × Fin m → Fin R × Fin (δ / 2)) : Finset ℕ :=
    Finset.univ.image fun u ↦ (θ u).2.val + 1
  have used_sub (θ) : used θ ⊆ Finset.Ioc 0 (δ / 2) := by
    intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_Ioc.mpr ⟨Nat.succ_pos _, (θ u).2.isLt⟩
  have used_card (θ) : (used θ).card ≤ δ / 2 := by
    simpa using Finset.card_le_card (used_sub θ)
  let rest (θ : Fin L × Fin m → Fin R × Fin (δ / 2)) : List ℕ :=
    (Finset.Ico 1 δ \ used θ).toList
  have rest_len (θ) : (rest θ).length + (used θ).card + 1 = δ := by
    have h := Finset.card_sdiff_add_card_eq_card
      ((used_sub θ).trans (fun v hv ↦ by
        simp only [Finset.mem_Ioc, Finset.mem_Ico] at hv ⊢; omega) : used θ ⊆ Finset.Ico 1 δ)
    simp only [Nat.card_Ico] at h
    simp only [rest, Finset.length_toList]
    omega
  let G (θ : Fin L × Fin m → Fin R × Fin (δ / 2)) (x : ℕ) : ℕ :=
    if h : ∃ u, p θ u = x then (θ h.choose).2.val + 1
    else if n - (rest θ).length ≤ x then (rest θ).getD (x - (n - (rest θ).length)) 0 else 0
  have G_mark (θ u) : G θ (p θ u) = (θ u).2.val + 1 := by
    have h : ∃ u', p θ u' = p θ u := ⟨u, rfl⟩
    simp only [G, dite_eq_left h]
    rw [p_inj h.choose_spec]
  have G_blank (θ x) (h : ¬∃ u, p θ u = x) (hx : x < n - (rest θ).length) : G θ x = 0 := by
    simp only [G, dite_eq_right h, ite_eq_right (not_le.mpr hx)]
  have rest_lt (θ v) (hv : v ∈ rest θ) : v < δ :=
    (Finset.mem_Ico.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hv)).1).2
  have G_lt (θ x) : G θ x < n := by
    by_cases h : ∃ u, p θ u = x
    · obtain ⟨u, rfl⟩ := h
      rw [G_mark]
      have := (θ u).2.isLt
      omega
    · simp only [G, dite_eq_right h]
      split_ifs with hx
      · by_cases hi : x - (n - (rest θ).length) < (rest θ).length
        · rw [List.getD_eq_getElem _ _ hi]
          have := rest_lt θ _ (List.getElem_mem hi)
          omega
        · rw [List.getD_eq_default _ _ (not_lt.mp hi)]
          omega
      · omega
  refine ⟨fun θ ↦ (List.range n).map fun x ↦ e (G θ x), ?_, ?_⟩
  · intro θ θ' h
    have eqG (x : ℕ) (hx : x < n) : G θ x = G θ' x :=
      e_inj (G_lt θ x) (G_lt θ' x) (List.map_inj_left.mp h x (List.mem_range.mpr hx))
    funext u
    have h1 := eqG (p θ u) (by have := p_lt θ u; omega)
    have h2 : ∃ u', p θ' u' = p θ u := by
      by_contra none
      have := G_blank θ' _ none (by have := p_lt θ u; have := rest_len θ'; omega)
      rw [G_mark] at h1
      omega
    obtain ⟨u', hu'⟩ := h2
    obtain rfl := p_inj hu'
    rw [G_mark, ← hu', G_mark] at h1
    refine Prod.ext (Fin.ext ?_) (Fin.ext (by omega))
    simp only [p] at hu'
    omega
  · intro θ
    have tail_le := rest_len θ
    refine ⟨by simp, complexity_eq _ ?_ ?_⟩
    · have card : ((Finset.range δ).image e).card = δ := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        simp only [Finset.coe_range, Set.mem_Iio] at ha hb
        exact e_inj (by omega) (by omega) hab
      refine card.symm.le.trans (card_le_count_one _ _ ?_)
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      have hv := Finset.mem_range.mp hv
      suffices h : ∃ x < n, G θ x = v by
        obtain ⟨x, hx, rfl⟩ := h
        exact List.mem_map.mpr ⟨x, List.mem_range.mpr hx, rfl⟩
      rcases Nat.eq_zero_or_pos v with rfl | hv0
      · exact ⟨0, by omega, G_blank θ 0 (fun ⟨u, hu⟩ ↦ (p_pos θ u).ne' hu) (by omega)⟩
      by_cases hu : v ∈ used θ
      · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨p θ u, by have := p_lt θ u; omega, G_mark θ u⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (show v ∈ rest θ from
          Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_Ico.mpr ⟨hv0, hv⟩, hu⟩))
        refine ⟨n - (rest θ).length + j, by omega, ?_⟩
        have away : ¬∃ u, p θ u = n - (rest θ).length + j := by
          rintro ⟨u, hu⟩
          have := p_lt θ u
          omega
        simp only [G, dite_eq_right away, ite_eq_left (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
        exact List.getD_eq_getElem _ _ hj
    · intro k hk
      refine sparse_count_le (e 0) (fun x ↦ e (G θ x)) (s := δ / 2) (tail := (rest θ).length)
        {x | ∃ u, p θ u = x} ((used θ).image e) (Finset.card_image_le.trans (used_card θ))
        (by omega) ?_ ?_ ?_ ?_ hk
      · rw [Finset.card_image_of_injOn, rest_len]
        intro a ha b hb hab
        have h1 := Finset.mem_Ioc.mp (used_sub θ ha)
        have h2 := Finset.mem_Ioc.mp (used_sub θ hb)
        exact e_inj (by omega) (by omega) hab
      · rintro x ⟨u, rfl⟩ -
        exact Finset.mem_image_of_mem _ (by
          rw [G_mark]; exact Finset.mem_image_of_mem _ (Finset.mem_univ u))
      · intro x hx hlt
        exact congrArg e (G_blank θ x hx hlt)
      · rintro a ⟨u, rfl⟩ b ⟨u', rfl⟩ hab
        rcases tri u u' with t | t | t
        · exact (sep θ θ u u' t).2
        · exact absurd (congrArg (p θ) t) hab.ne
        · exact absurd hab (sep θ θ u' u t).1.not_gt

/-! ### Permutations of the letters -/

/-- For `1 ≤ δ ≤ n`, the permutations of `δ` letters embed into the strings of length `n` over `n`
letters with substring complexity `δ`. -/
private theorem exists_permutation_family {n δ : ℕ} (hδ : 1 ≤ δ) (hδn : δ ≤ n) :
    ∃ φ : Equiv.Perm (Fin δ) → List (Fin n), Function.Injective φ ∧
      ∀ σ, (φ σ).length = n ∧ (substringComplexity (φ σ)).val = δ := by
  classical
  let g (σ : Equiv.Perm (Fin δ)) (x : ℕ) : Fin n :=
    (σ ⟨min x (δ - 1), by omega⟩).castLE hδn
  have g_eq (σ) (i : Fin δ) : g σ i.val = (σ i).castLE hδn := by
    simp only [g]
    congr 2
    exact Fin.ext (Nat.min_eq_left (by omega))
  refine ⟨fun σ ↦ (List.range n).map (g σ), ?_, fun σ ↦ ⟨by simp, complexity_eq _ ?_ ?_⟩⟩
  · intro σ τ h
    ext i
    have h' := List.map_inj_left.mp h i.val (List.mem_range.mpr (by omega))
    rw [g_eq, g_eq] at h'
    exact congrArg (Fin.val ·) (Fin.castLE_injective hδn h')
  · have card : (Finset.univ.image fun i ↦ (σ i).castLE hδn).card = δ := by
      exact (Finset.card_image_of_injective _
        ((Fin.castLE_injective hδn).comp σ.injective)).trans (by simp)
    refine card.symm.le.trans (card_le_count_one _ _ fun a ha ↦ ?_)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_map.mpr ⟨i.val, List.mem_range.mpr (by omega), g_eq σ i⟩
  · intro k hk
    refine (count_le (g σ) n k (Finset.range (δ - 1))
      {List.replicate k (g σ (δ - 1))} ?_).trans ?_
    · intro x _
      by_cases hx : x < δ - 1
      · exact Or.inl (Finset.mem_range.mpr hx)
      · refine Or.inr (Finset.mem_singleton.mpr (List.eq_replicate_iff.mpr ⟨by simp, ?_⟩))
        intro b hb
        obtain ⟨r, -, rfl⟩ := List.mem_map.mp hb
        simp only [g]
        congr 3
        omega
    · simp only [Finset.card_range, Finset.card_singleton, Nat.sub_add_cancel hδ]
      exact Nat.le_mul_of_pos_right _ hk

private theorem pow_self_le_factorial_sq (n : ℕ) : n ^ n ≤ n.factorial ^ 2 := by
  calc n ^ n = ∏ _i ∈ Finset.range n, n := by simp
    _ ≤ ∏ i ∈ Finset.range n, (i + 1) * (n - 1 - i + 1) := by
        refine Finset.prod_le_prod fun i hi ↦ ?_
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.mp hi)
        rw [show i + j + 1 - 1 - i + 1 = j + 1 by omega]
        calc i + j + 1 ≤ i * j + (i + j + 1) := Nat.le_add_left _ _
          _ = (i + 1) * (j + 1) := by ring
    _ = n.factorial ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_range_reflect (fun i ↦ i + 1) n,
          Finset.prod_range_add_one_eq_factorial, sq]

private theorem two_pow_le_factorial_sq {n : ℕ} (hn : 2 ≤ n) : 2 ^ n ≤ n.factorial ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ, mul_pow, pow_succ, mul_comm]
    exact Nat.mul_le_mul (by nlinarith) ih

/-- **Worst-case optimality of $\delta\log(n/\delta)$ space.** There is an absolute constant
$c > 0$ with the following property. Let $2 \le \delta \le n$ be integers, let $w \ge 1$, and let
$\beta$ be a finite code alphabet with at most $2^w$ symbols. Let `encode` map the strings over an
alphabet of $n$ letters to finite words over $\beta$, and suppose that it is injective on the set of
strings of length $n$ whose substring complexity is exactly $\delta$. Then some string $T$ in this
set has a code word of $\ell$ symbols with
$w\,\ell \ge c\,\delta\max\{1, \log_2(n/\delta)\}\log_2 n$.

The substring complexity of $T$ is the maximum over $k \ge 1$ of the number of distinct substrings
of length $k$ divided by $k$ (`substringComplexity`). For $w = 1$ and two code symbols the
conclusion bounds the number of bits; for words of $w$ bits it bounds $w$ times the number of words.
It holds for some string of the set, not for every one: a particular string can have a short code.

Source: Tomasz Kociumaka, Gonzalo Navarro, and Nicola Prezza, *Toward a Definitive Compressibility
Measure for Repetitive Sequences*, IEEE Transactions on Information Theory 69(4) (2023), Lemma IV.6,
Theorem IV.8, Corollaries VI.1 and VI.7; LATIN (2020), arXiv:1910.02151 (not read; unverified). The
family of strings and the constant used in the proof are derived here. -/
theorem exists_long_encoding_of_substringComplexity :
    ∃ c : ℝ, 0 < c ∧ ∀ n δ : ℕ, 2 ≤ δ → δ ≤ n →
      ∀ (β : Type*) [Finite β] (w : ℕ), 1 ≤ w → Nat.card β ≤ 2 ^ w →
        ∀ encode : List (Fin n) → List β,
          Set.InjOn encode {T | T.length = n ∧ (substringComplexity T).val = δ} →
          ∃ T : List (Fin n), T.length = n ∧ (substringComplexity T).val = δ ∧
            c * (δ * max 1 (Real.logb 2 (n / δ)) * Real.logb 2 n) ≤ w * (encode T).length := by
  refine ⟨1 / 1280, by norm_num, fun n δ hδ hδn β _ w hw hβ encode inj ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast (by omega : 0 < δ)
  have two : (1 : ℝ) < 2 := by norm_num
  have log_n : 0 ≤ Real.logb 2 n := Real.logb_nonneg two (by exact_mod_cast (by omega : 1 ≤ n))
  -- A family indexed by a finite type, with a bound on its size, gives the claim.
  have finish {ι : Type} [Fintype ι] [Nonempty ι] (φ : ι → List (Fin n))
      (φ_inj : Function.Injective φ)
      (hφ : ∀ i, (φ i).length = n ∧ (substringComplexity (φ i)).val = δ)
      (size : δ * max 1 (Real.logb 2 (n / δ)) * Real.logb 2 n ≤
        640 * Real.logb 2 (Fintype.card ι)) :
      ∃ T : List (Fin n), T.length = n ∧ (substringComplexity T).val = δ ∧
        1 / 1280 * (δ * max 1 (Real.logb 2 (n / δ)) * Real.logb 2 n) ≤
          w * (encode T).length := by
    obtain ⟨i, hi⟩ := exists_long_code hw hβ (fun i ↦ encode (φ i))
      (fun a b h ↦ φ_inj (inj (hφ a) (hφ b) h))
    refine ⟨φ i, (hφ i).1, (hφ i).2, ?_⟩
    have h : Real.logb 2 (Fintype.card ι) ≤ 2 * (w * (encode (φ i)).length) := by
      rw [Real.logb_le_iff_le_rpow two (by exact_mod_cast Fintype.card_pos)]
      exact_mod_cast hi
    linarith
  by_cases dense : n < 16 * δ
  · obtain ⟨φ, φ_inj, hφ⟩ := exists_permutation_family (by omega : 1 ≤ δ) hδn
    refine finish φ φ_inj hφ ?_
    have fact0 : (0 : ℝ) < δ.factorial := by exact_mod_cast δ.factorial_pos
    have pow_le : n ^ δ ≤ δ.factorial ^ 10 := by
      calc n ^ δ ≤ (16 * δ) ^ δ := Nat.pow_le_pow_left dense.le _
        _ = (2 ^ δ) ^ 4 * δ ^ δ := by rw [mul_pow, ← pow_mul, mul_comm δ 4, pow_mul]; norm_num
        _ ≤ (δ.factorial ^ 2) ^ 4 * δ.factorial ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (two_pow_le_factorial_sq hδ) _)
            (pow_self_le_factorial_sq δ)
        _ = δ.factorial ^ 10 := by ring
    have h1 : δ * Real.logb 2 n ≤ 10 * Real.logb 2 δ.factorial := by
      rw [← Real.logb_pow, ← Nat.cast_ofNat (R := ℝ) (n := 10), ← Real.logb_pow]
      exact Real.logb_le_logb_of_le two (by positivity) (by exact_mod_cast pow_le)
    have h2 : max 1 (Real.logb 2 (n / δ)) ≤ 4 := by
      refine max_le (by norm_num) ?_
      rw [Real.logb_le_iff_le_rpow two (by positivity), div_le_iff₀ hδ0]
      calc (n : ℝ) ≤ 16 * δ := by exact_mod_cast dense.le
        _ = 2 ^ (4 : ℝ) * δ := by norm_num
    have h3 : 0 ≤ Real.logb 2 δ.factorial :=
      Real.logb_nonneg two (by exact_mod_cast δ.factorial_pos)
    rw [Fintype.card_perm, Fintype.card_fin]
    calc δ * max 1 (Real.logb 2 (n / δ)) * Real.logb 2 n
        = max 1 (Real.logb 2 (n / δ)) * (δ * Real.logb 2 n) := by ring
      _ ≤ 4 * (10 * Real.logb 2 δ.factorial) := by gcongr
      _ ≤ 640 * Real.logb 2 δ.factorial := by linarith
  · have sparse : 16 * δ ≤ n := not_lt.mp dense
    let L := Nat.log 16 (n / δ)
    let m := max 1 ((δ - δ / 2 + 1) / 4)
    have hdiv : 16 ≤ n / δ := (Nat.le_div_iff_mul_le (by omega)).mpr sparse
    have hL : 1 ≤ L := Nat.log_pos (by decide) hdiv
    have lowL : 16 ^ L * δ ≤ n :=
      (Nat.le_div_iff_mul_le (by omega)).mp (Nat.pow_log_le_self 16 (by omega))
    have highL : n < 16 ^ (L + 1) * δ :=
      (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_pow_succ_log_self (by decide) _)
    have hm2 : 2 * m ≤ δ := by omega
    have hm16 : δ ≤ 16 * m := by omega
    have fit : 4 ^ L * 4 ^ L * m + δ ≤ n := by
      have h : 2 * (4 ^ L * 4 ^ L * m) ≤ 16 ^ L * δ := by
        calc 2 * (4 ^ L * 4 ^ L * m) = 16 ^ L * (2 * m) := by
              rw [← mul_pow]; ring
          _ ≤ _ := Nat.mul_le_mul_left _ hm2
      omega
    obtain ⟨φ, φ_inj, hφ⟩ := exists_marker_family (L := L) (m := m) hδ
      (Nat.one_le_pow _ _ (by decide)) (by omega) (by omega) fit
    have : Nonempty (Fin (4 ^ L)) := ⟨⟨0, by positivity⟩⟩
    have : Nonempty (Fin (δ / 2)) := ⟨⟨0, by omega⟩⟩
    refine finish φ φ_inj hφ ?_
    have hs : 1 ≤ δ / 2 := by omega
    have n_le : n ≤ (4 ^ L * (δ / 2)) ^ 5 := by
      calc n ≤ 16 ^ (L + 1) * δ := highL.le
        _ ≤ 16 ^ (L + 1) * (4 * (δ / 2)) := Nat.mul_le_mul_left _ (by omega)
        _ = (4 ^ L) ^ 2 * (4 ^ 3 * (δ / 2)) := by
            rw [← pow_mul, mul_comm L 2, pow_mul]; ring
        _ ≤ (4 ^ L) ^ 2 * ((4 ^ L) ^ 3 * (δ / 2) ^ 5) := by
            gcongr
            · exact Nat.le_self_pow (by omega) 4
            · exact Nat.le_self_pow (by decide) _
        _ = (4 ^ L * (δ / 2)) ^ 5 := by ring
    let y : ℝ := Real.logb 2 ((4 ^ L * (δ / 2) : ℕ) : ℝ)
    have base1 : 1 ≤ 4 ^ L * (δ / 2) := Nat.mul_pos (by positivity) hs
    have hy : 0 ≤ y := Real.logb_nonneg two (by exact_mod_cast base1)
    have h1 : Real.logb 2 n ≤ 5 * y := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 5), ← Real.logb_pow]
      exact Real.logb_le_logb_of_le two hn0 (by exact_mod_cast n_le)
    have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h2 : max 1 (Real.logb 2 (n / δ)) ≤ 8 * L := by
      refine max_le (by linarith) ?_
      have : Real.logb 2 (n / δ) ≤ 4 * (L + 1) := by
        rw [Real.logb_le_iff_le_rpow two (by positivity), div_le_iff₀ hδ0, Real.rpow_mul (by simp)]
        have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
        rw [h16]
        exact_mod_cast highL.le
      linarith
    have card : (Fintype.card (Fin L × Fin m → Fin (4 ^ L) × Fin (δ / 2)) : ℕ) =
        (4 ^ L * (δ / 2)) ^ (L * m) := by simp
    rw [card, Nat.cast_pow, Real.logb_pow, Nat.cast_mul]
    calc δ * max 1 (Real.logb 2 (n / δ)) * Real.logb 2 n
        ≤ (16 * m : ℕ) * (8 * L) * (5 * y) := by gcongr
      _ = 640 * (L * m * y) := by push_cast; ring

end Cslib.CombinatoricsOnWords
