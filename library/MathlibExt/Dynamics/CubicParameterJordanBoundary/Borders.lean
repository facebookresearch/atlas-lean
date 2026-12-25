/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Borders of prefixes of an infinite binary word

For an infinite binary word `s` which is not periodic and not eventually constant, the sum of
`2 ^ (-b N)` over the positions `N` at which two consecutive letters differ diverges, where `b N`
is the number of borders of the prefix of length `N`, the prefix itself included.
-/

@[expose] public section

namespace MathlibExt.Dynamics.CubicParameterJordanBoundary

/- The prefix of length `N` of `s` occurs at position `m`. -/
def Occ (s : ℕ → Bool) (m N : ℕ) : Prop := ∀ i < N, s (m + i) = s i

open Classical in
/- The number of borders of the prefix of length `N`, the prefix itself included. -/
noncomputable def borderCount (s : ℕ → Bool) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun m => Occ s m (N - m)).card

variable {s : ℕ → Bool}

theorem Occ.mono {m N N' : ℕ} (h : Occ s m N) (hN : N' ≤ N) : Occ s m N' :=
  fun i hi => h i (lt_of_lt_of_le hi hN)

theorem occ_zero (N : ℕ) : Occ s 0 N := fun i _ => by simp

/- `N'` is a child of `N`: the prefix of length `N` is the longest proper border of the prefix
of length `N'`. -/
def IsChild (s : ℕ → Bool) (N N' : ℕ) : Prop :=
  N < N' ∧ Occ s (N' - N) N ∧ ∀ m, 0 < m → m < N' - N → ¬ Occ s m (N' - m)

theorem occ_shift_iff {m N j L : ℕ} (h : Occ s m N) (hj : j + L ≤ N) :
    Occ s (m + j) L ↔ Occ s j L := by
  refine forall₂_congr fun i hi => ?_
  rw [add_assoc, h (j + i) (by omega)]

theorem IsChild.borderCount_eq {N N' : ℕ} (h : IsChild s N N') :
    borderCount s N' = borderCount s N + 1 := by
  classical
  obtain ⟨hlt, hocc, hno⟩ := h
  unfold borderCount
  have : ((Finset.range N').filter fun m => Occ s m (N' - m)) =
      insert 0 (((Finset.range N).filter fun m => Occ s m (N - m)).image
        fun m => (N' - N) + m) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨hm, ho⟩
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact Or.inl h0
      · right
        have hge : N' - N ≤ m := by
          by_contra hcon
          exact hno m h0 (by omega) ho
        refine ⟨m - (N' - N), ⟨by omega, ?_⟩, by omega⟩
        rw [← occ_shift_iff hocc (by omega)]
        have e1 : N' - N + (m - (N' - N)) = m := by omega
        have e2 : N - (m - (N' - N)) = N' - m := by omega
        rw [e1, e2]; exact ho
    · rintro (rfl | ⟨j, ⟨hj, ho⟩, rfl⟩)
      · exact ⟨by omega, occ_zero _⟩
      · refine ⟨by omega, ?_⟩
        rw [← occ_shift_iff hocc (by omega)] at ho
        have e2 : N' - (N' - N + j) = N - j := by omega
        rw [e2]; exact ho
  rw [this, Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · intro a b hab; simpa using hab
  · simp only [Finset.mem_image, not_exists, not_and]
    intro j _ hj0
    omega

theorem IsChild.parent_unique {N₁ N₂ N' : ℕ} (h₁ : IsChild s N₁ N') (h₂ : IsChild s N₂ N') :
    N₁ = N₂ := by
  by_contra hne
  wlog hlt : N₁ < N₂ generalizing N₁ N₂
  · exact this h₂ h₁ (Ne.symm hne) (by omega)
  refine h₁.2.2 (N' - N₂) (by have := h₂.1; omega) (by have := h₂.1; omega) ?_
  have : N' - (N' - N₂) = N₂ := by have := h₂.1; omega
  rw [this]; exact h₂.2.1

/- Following an occurrence of the prefix of length `N` back to the last earlier occurrence that
covers it produces a child of `N`. -/
theorem exists_child_of_occ {N m : ℕ} (hm : 1 ≤ m) (hocc : Occ s m N) :
    ∃ m₀ < m, Occ s m₀ (m + N - m₀) ∧ IsChild s N (m + N - m₀) := by
  classical
  obtain ⟨S, hSd⟩ : ∃ S, S = (Finset.range m).filter fun j => Occ s j (m + N - j) := ⟨_, rfl⟩
  have hS : S.Nonempty := ⟨0, by simp [hSd, occ_zero]; omega⟩
  obtain ⟨hlt, ho⟩ : S.max' hS < m ∧ Occ s (S.max' hS) (m + N - S.max' hS) := by
    have := S.max'_mem hS
    simpa [hSd] using this
  refine ⟨S.max' hS, hlt, ho, by omega, ?_, ?_⟩
  · have e : m + N - S.max' hS - N = m - S.max' hS := by omega
    rw [e, ← occ_shift_iff ho (by omega)]
    have e2 : S.max' hS + (m - S.max' hS) = m := by omega
    rw [e2]; exact hocc
  · intro j hj0 hj hoj
    rw [← occ_shift_iff ho (by omega)] at hoj
    have hmem : S.max' hS + j ∈ S := by
      refine (Finset.ext_iff.1 hSd _).2 ?_
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have e : m + N - (S.max' hS + j) = m + N - S.max' hS - j := by omega
      rw [e]; exact hoj
    have := S.le_max' _ hmem
    omega

/- In a recurrent word which is not periodic, every prefix length has two children. -/
theorem exists_two_children (hrec : ∀ k M, ∃ m, M ≤ m ∧ Occ s m k)
    (hper : ∀ p, 0 < p → ∃ n, s (n + p) ≠ s n) (N : ℕ) :
    ∃ N₁ N₂, N₁ ≠ N₂ ∧ IsChild s N N₁ ∧ IsChild s N N₂ := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ Occ s m N := hrec N 1
  set m₁ := Nat.find hex with hm₁
  obtain ⟨h1, ho1⟩ : 1 ≤ m₁ ∧ Occ s m₁ N := Nat.find_spec hex
  have hmin : ∀ m, 1 ≤ m → Occ s m N → m₁ ≤ m := fun m h h' => Nat.find_min' hex ⟨h, h'⟩
  have hc1 : IsChild s N (m₁ + N) := by
    refine ⟨by omega, by simpa using ho1, fun m hm0 hm ho => ?_⟩
    have := hmin m hm0 (ho.mono (by omega))
    omega
  -- some occurrence of the prefix breaks before length `m₁ + N`
  have hbreak : ∃ m, 1 ≤ m ∧ Occ s m N ∧ ¬ Occ s m (m₁ + N) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ k, Occ s (k * m₁ + m₁) N := by
      intro k
      induction k with
      | zero => simpa using ho1
      | succ k ih =>
        have h2 := hcon _ (by omega) ih
        have := (occ_shift_iff (j := m₁) (L := N) h2 (by omega)).2 ho1
        have e : (k + 1) * m₁ + m₁ = k * m₁ + m₁ + m₁ := by ring
        rw [e]; exact this
    obtain ⟨n, hn⟩ := hper m₁ (by omega)
    apply hn
    have hall' : ∀ k, Occ s (k * m₁) (m₁ + N) := by
      intro k
      cases k with
      | zero => simpa using occ_zero _
      | succ k =>
        have e : (k + 1) * m₁ = k * m₁ + m₁ := by ring
        rw [e]; exact hcon _ (by omega) (hall k)
    have hr : n % m₁ < m₁ := Nat.mod_lt _ (by omega)
    have e1 : n = (n / m₁) * m₁ + n % m₁ := by rw [mul_comm]; exact (Nat.div_add_mod n m₁).symm
    have e2 : n + m₁ = (n / m₁ + 1) * m₁ + n % m₁ := by
      calc n + m₁ = ((n / m₁) * m₁ + n % m₁) + m₁ := by rw [← e1]
        _ = _ := by ring
    rw [e2, hall' _ _ (by omega)]
    conv_rhs => rw [e1]
    rw [hall' _ _ (by omega)]
  set q := Nat.find hbreak with hq
  obtain ⟨hq1, hqo, hqn⟩ : 1 ≤ q ∧ Occ s q N ∧ ¬ Occ s q (m₁ + N) := Nat.find_spec hbreak
  have hqmin : ∀ m, 1 ≤ m → Occ s m N → ¬ Occ s m (m₁ + N) → q ≤ m :=
    fun m h h' h'' => Nat.find_min' hbreak ⟨h, h', h''⟩
  -- the length of the match at `q`
  have hexl : ∃ l, s (q + l) ≠ s l := by
    by_contra hcon; push Not at hcon
    exact hqn fun i _ => hcon i
  set l := Nat.find hexl with hl
  have hlne : s (q + l) ≠ s l := Nat.find_spec hexl
  have hlo : Occ s q l := fun i hi => by
    by_contra hcon
    exact Nat.find_min hexl hi hcon
  have hNl : N ≤ l := by
    by_contra hcon
    exact hlne (hqo l (by omega))
  have hlN : l < m₁ + N := by
    by_contra hcon
    exact hqn (hlo.mono (by omega))
  -- the first occurrence ending after the break
  have hex3 : ∃ m, q + l < m + N ∧ Occ s m N := by
    obtain ⟨m, hm, ho⟩ := hrec N (q + l + 1)
    exact ⟨m, by omega, ho⟩
  set m₃ := Nat.find hex3 with hm₃
  obtain ⟨h3, h3o⟩ : q + l < m₃ + N ∧ Occ s m₃ N := Nat.find_spec hex3
  have h3min : ∀ m, m < m₃ → Occ s m N → m + N ≤ q + l := fun m h h' => by
    by_contra hcon
    exact Nat.find_min hex3 h ⟨by omega, h'⟩
  obtain ⟨m₀, hm₀, ho₀, hc⟩ := exists_child_of_occ (s := s) (by omega : 1 ≤ m₃) h3o
  refine ⟨m₁ + N, m₃ + N - m₀, fun heq => ?_, hc1, hc⟩
  have hm1q : m₁ ≤ q := hmin q hq1 hqo
  have hm₀1 : 1 ≤ m₀ := by
    by_contra hcon
    omega
  have h0N : Occ s m₀ N := ho₀.mono (by omega)
  have hend := h3min m₀ hm₀ h0N
  rcases lt_trichotomy m₀ q with hlt | heq' | hgt
  · -- the break reappears earlier
    have hd : ∀ i ≤ l, s (q - m₀ + i) = s (q + i) := by
      intro i hi
      have := ho₀ (q - m₀ + i) (by omega)
      have e : m₀ + (q - m₀ + i) = q + i := by omega
      rw [e] at this; exact this.symm
    have hdo : Occ s (q - m₀) l := fun i hi => by rw [hd i hi.le]; exact hlo i hi
    have := hqmin (q - m₀) (by omega) (hdo.mono hNl) (fun h => hlne (by
      rw [← hd l le_rfl]; exact h l hlN))
    omega
  · rw [heq'] at ho₀
    exact hlne (ho₀ l (by omega))
  · have hd : Occ s (m₀ - q) N := by
      rw [← occ_shift_iff hlo (by omega)]
      have e : q + (m₀ - q) = m₀ := by omega
      rw [e]; exact h0N
    have := hmin _ (by omega) hd
    omega

/- If some prefix recurs only finitely often, the number of borders is bounded. -/
theorem borderCount_bounded_of_not_recurrent (hper : ∀ p, 0 < p → ∃ n, s (n + p) ≠ s n)
    {k M : ℕ} (hk : ∀ m, M ≤ m → ¬ Occ s m k) : ∃ B, ∀ N, borderCount s N ≤ B := by
  classical
  choose! e he using hper
  -- beyond `E`, a border has length less than `k`
  set E := (Finset.range (M + 1)).sup (fun m => m + e m) + 1 with hE
  refine ⟨E + k + 1, fun N => ?_⟩
  rcases le_or_gt N E with hN | hN
  · unfold borderCount
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_range]; omega
  unfold borderCount
  have hsub : ((Finset.range N).filter fun m => Occ s m (N - m)) ⊆
      insert 0 ((Finset.range k).image fun j => N - 1 - j) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact Or.inl h0
    right
    refine ⟨N - 1 - m, ?_, by omega⟩
    by_contra hcon
    have hkm : Occ s m k := hm.2.mono (by omega)
    have hmM : m < M := by
      by_contra h; exact hk m (by omega) hkm
    have h2 : m + e m ≤ (Finset.range (M + 1)).sup (fun m => m + e m) :=
      Finset.le_sup (f := fun m => m + e m) (by simp; omega)
    apply he m h0
    rw [add_comm]
    exact hm.2 (e m) (by omega)
  calc _ ≤ (insert 0 ((Finset.range k).image fun j => N - 1 - j)).card := Finset.card_le_card hsub
    _ ≤ ((Finset.range k).image fun j => N - 1 - j).card + 1 := Finset.card_insert_le _ _
    _ ≤ k + 1 := by
      have := Finset.card_image_le (s := Finset.range k) (f := fun j => N - 1 - j)
      simp only [Finset.card_range] at this
      omega
    _ ≤ E + k + 1 := by omega

/- In a recurrent word which is not periodic there are at least `2 ^ k` prefixes with exactly
`k` borders. -/
theorem exists_generation (hrec : ∀ k M, ∃ m, M ≤ m ∧ Occ s m k)
    (hper : ∀ p, 0 < p → ∃ n, s (n + p) ≠ s n) (k : ℕ) :
    ∃ G : Finset ℕ, G.card = 2 ^ k ∧ ∀ N ∈ G, borderCount s N = k := by
  classical
  induction k with
  | zero => exact ⟨{0}, by simp, by simp [borderCount]⟩
  | succ k ih =>
    obtain ⟨G, hG, hGb⟩ := ih
    choose c₁ c₂ hne h₁ h₂ using exists_two_children hrec hper
    have inj₁ : Set.InjOn c₁ G := fun a _ b _ h => (h₁ a).parent_unique (h ▸ h₁ b)
    have inj₂ : Set.InjOn c₂ G := fun a _ b _ h => (h₂ a).parent_unique (h ▸ h₂ b)
    refine ⟨G.image c₁ ∪ G.image c₂, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn inj₁,
        Finset.card_image_of_injOn inj₂, hG]
      · ring
      · rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_image] at hx hx'
        obtain ⟨a, _, rfl⟩ := hx
        obtain ⟨b, _, hb⟩ := hx'
        have := (h₁ a).parent_unique (hb ▸ h₂ b)
        subst this
        exact hne a hb.symm
    · intro N hN
      simp only [Finset.mem_union, Finset.mem_image] at hN
      rcases hN with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · rw [(h₁ a).borderCount_eq, hGb a ha]
      · rw [(h₂ a).borderCount_eq, hGb a ha]

/- In a recurrent word which is not periodic, the sum of `2 ^ (-b N)` over all prefix lengths
diverges. -/
theorem not_summable_all (hrec : ∀ k M, ∃ m, M ≤ m ∧ Occ s m k)
    (hper : ∀ p, 0 < p → ∃ n, s (n + p) ≠ s n) :
    ¬ Summable fun N => ((1 : ℝ) / 2) ^ borderCount s N := by
  classical
  intro hsum
  choose G hG hGb using exists_generation hrec hper
  have hdisj : ∀ n, (Finset.range n : Set ℕ).PairwiseDisjoint G := by
    intro n i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact hij ((hGb i x hx).symm.trans (hGb j x hx'))
  have hle : ∀ n : ℕ, (n : ℝ) ≤ ∑' N, ((1 : ℝ) / 2) ^ borderCount s N := by
    intro n
    have h1 := hsum.sum_le_tsum ((Finset.range n).biUnion G) (fun i _ => by positivity)
    rw [Finset.sum_biUnion (hdisj n)] at h1
    have h2 : ∀ k ∈ Finset.range n, ∑ N ∈ G k, ((1 : ℝ) / 2) ^ borderCount s N = 1 := by
      intro k _
      rw [Finset.sum_congr rfl fun N hN => by rw [hGb k N hN]]
      rw [Finset.sum_const, hG, nsmul_eq_mul]
      push_cast
      rw [← mul_pow]; norm_num
    rw [Finset.sum_congr rfl h2] at h1
    simpa using h1
  obtain ⟨n, hn⟩ := exists_nat_gt (∑' N, ((1 : ℝ) / 2) ^ borderCount s N)
  exact absurd (hle n) (not_le.2 hn)

/- Extending a prefix along a constant block creates at most as many new borders as the length
of the initial constant block. -/
theorem borderCount_le_of_const {a q N : ℕ} (ha : s a ≠ s 0) (hqN : q ≤ N)
    (hconst : ∀ i, q ≤ i → i < N → s i = s q) :
    borderCount s N ≤ borderCount s q + a := by
  classical
  unfold borderCount
  have hsub : ((Finset.range N).filter fun m => Occ s m (N - m)) ⊆
      ((Finset.range q).filter fun m => Occ s m (q - m)) ∪
        ((Finset.range a).image fun j => N - 1 - j) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    rcases lt_or_ge m q with h | h
    · exact Or.inl ⟨h, hm.2.mono (by omega)⟩
    · right
      refine ⟨N - 1 - m, ?_, by omega⟩
      by_contra hcon
      apply ha
      have h1 := hm.2 a (by omega)
      have h0 := hm.2 0 (by omega)
      rw [← h1, ← h0, hconst (m + a) (by omega) (by omega), hconst (m + 0) (by omega) (by omega)]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by
      have := Finset.card_image_le (s := Finset.range a) (f := fun j => N - 1 - j)
      simp only [Finset.card_range] at this
      omega

/- The end of the constant block that starts at `q`. -/
theorem exists_blockEnd (hconst : ∀ n, ∃ m, n ≤ m ∧ s m ≠ s (m + 1)) (q : ℕ) :
    ∃ N, q ≤ N ∧ s N ≠ s (N + 1) ∧ ∀ i, q ≤ i → i ≤ N → s i = s q := by
  classical
  have hex : ∃ m, q ≤ m ∧ s m ≠ s (m + 1) := hconst q
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; rfl
  | succ i hi ih =>
    intro hiN
    have h1 := Nat.find_min hex (show i < Nat.find hex by omega)
    push Not at h1
    rw [← h1 hi]; exact ih (by omega)

/- **Divergence over the block ends.** For a binary word which is neither periodic nor
eventually constant, the sum of `2 ^ (-b N)` over the positions `N` at which a constant block ends
diverges. -/
theorem not_summable_blockEnds (hper : ∀ p, 0 < p → ∃ n, s (n + p) ≠ s n)
    (hconst : ∀ n, ∃ m, n ≤ m ∧ s m ≠ s (m + 1)) :
    ¬ Summable fun N => if s N ≠ s (N + 1) then ((1 : ℝ) / 2) ^ borderCount s N else 0 := by
  classical
  intro hsum
  -- infinitely many block ends with a bounded number of borders contradict summability
  have key : ∀ B, ¬ ∀ n, ∃ N, n ≤ N ∧ s N ≠ s (N + 1) ∧ borderCount s N ≤ B := by
    intro B hB
    have ht := hsum.tendsto_atTop_zero
    have hpos : (0 : ℝ) < (1 / 2) ^ B := by positivity
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hpos))
    obtain ⟨N, hnN, hN, hNB⟩ := hB n
    have h1 := hn N hnN
    rw [ite_eq_left hN] at h1
    exact absurd h1 (not_lt.2 (pow_le_pow_of_le_one (by norm_num) (by norm_num) hNB))
  obtain ⟨a, ha⟩ : ∃ a, s a ≠ s 0 := by
    obtain ⟨n, hn⟩ := hper 1 one_pos
    by_contra hcon
    push Not at hcon
    exact hn ((hcon _).trans (hcon _).symm)
  by_cases hrec : ∀ k M, ∃ m, M ≤ m ∧ Occ s m k
  swap
  · push Not at hrec
    obtain ⟨k, M, hk⟩ := hrec
    obtain ⟨B, hB⟩ := borderCount_bounded_of_not_recurrent hper hk
    exact key B fun n => by
      obtain ⟨m, hm, h⟩ := hconst n
      exact ⟨m, hm, h, hB m⟩
  by_cases hblock : ∀ R, ∃ p, ∀ i < R, s (p + i) = s p
  · -- arbitrarily long constant blocks
    refine key (1 + a + a) fun n => ?_
    set R := n + a + 1 with hR
    set p := Nat.find (hblock R) with hp
    have hpc : ∀ i < R, s (p + i) = s p := Nat.find_spec (hblock R)
    have hp1 : 1 ≤ p := by
      by_contra h0
      have h0' : p = 0 := by omega
      apply ha
      have := hpc a (by omega)
      rw [h0'] at this
      simpa using this
    have hq : borderCount s (p + R) ≤ 1 + a := by
      unfold borderCount
      have hsub : ((Finset.range (p + R)).filter fun m => Occ s m (p + R - m)) ⊆
          insert 0 ((Finset.range a).image fun j => p + R - 1 - j) := by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_range] at hm
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · exact Or.inl h0
        right
        refine ⟨p + R - 1 - m, ?_, by omega⟩
        by_contra hcon
        rcases le_or_gt m p with hmp | hmp
        · -- an earlier block of length `R`
          refine Nat.find_min (hblock R) (show p - m < Nat.find (hblock R) by omega) ?_
          intro i hi
          have h1 := hm.2 (p - m + i) (by omega)
          have h2 := hm.2 (p - m) (by omega)
          have e1 : m + (p - m + i) = p + i := by omega
          have e2 : m + (p - m) = p := by omega
          rw [e1] at h1; rw [e2] at h2
          rw [← h1, ← h2, hpc i hi]
        · apply ha
          have h1 := hm.2 a (by omega)
          have h2 := hm.2 0 (by omega)
          have e1 : m + a = p + (m - p + a) := by omega
          have e2 : m + 0 = p + (m - p) := by omega
          rw [← h1, ← h2, e1, e2, hpc _ (by omega), hpc _ (by omega)]
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ ((Finset.range a).image fun j => p + R - 1 - j).card + 1 := Finset.card_insert_le _ _
        _ ≤ 1 + a := by
          have := Finset.card_image_le (s := Finset.range a) (f := fun j => p + R - 1 - j)
          simp only [Finset.card_range] at this
          omega
    obtain ⟨N, hN, hNe, hNc⟩ := exists_blockEnd hconst (p + R)
    refine ⟨N, by omega, hNe, ?_⟩
    have := borderCount_le_of_const ha hN fun i hi hi' => hNc i hi hi'.le
    omega
  · -- bounded blocks
    push Not at hblock
    obtain ⟨R, hR⟩ := hblock
    apply not_summable_all hrec hper
    set g : ℕ → ℝ := fun N => if s N ≠ s (N + 1) then ((1 : ℝ) / 2) ^ borderCount s N else 0 with hg
    have hg0 : ∀ N, 0 ≤ g N := fun N => by
      simp only [hg]; split_ifs <;> positivity
    have hshift : Summable fun N => 2 ^ a * ∑ i ∈ Finset.range R, g (N + i) :=
      (summable_sum fun i _ => (summable_nat_add_iff i).2 hsum).mul_left _
    refine Summable.of_nonneg_of_le (fun N => by positivity) (fun N => ?_) hshift
    obtain ⟨N', hN, hNe, hNc⟩ := exists_blockEnd hconst N
    have hlt : N' - N < R := by
      by_contra hcon
      obtain ⟨i, hi, hne⟩ := hR N
      exact hne (hNc _ (by omega) (by omega))
    have h1 : g N' ≤ ∑ i ∈ Finset.range R, g (N + i) := by
      have := Finset.single_le_sum (f := fun i => g (N + i)) (fun i _ => hg0 _)
        (Finset.mem_range.2 hlt)
      have e : N + (N' - N) = N' := by omega
      simpa [e] using this
    have h2 : g N' = (1 / 2) ^ borderCount s N' := by simp [hg, hNe]
    have h3 := borderCount_le_of_const ha hN fun i hi hi' => hNc i hi hi'.le
    calc ((1 : ℝ) / 2) ^ borderCount s N = 2 ^ a * (1 / 2) ^ (borderCount s N + a) := by
          rw [pow_add, mul_comm, mul_assoc, ← mul_pow]; norm_num
      _ ≤ 2 ^ a * (1 / 2) ^ borderCount s N' := by
          gcongr ?_ * ?_
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
      _ ≤ _ := by rw [← h2]; gcongr

end MathlibExt.Dynamics.CubicParameterJordanBoundary
