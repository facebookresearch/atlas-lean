/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AccessibleSets
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A dilation avoiding the integers for a finite union of lacunary sets

In the band from `N` to `2^d * N`, each lacunary sequence has only linearly many
terms in `d`. A parent interval has room for more disjoint open slots than there are
frequencies in the band. For any such frequency, the scaled parent spans at most one
unit, so its interior contains at most one integer. Keep the closed middle third of a
surviving slot. The resulting lower bound is uniform over the bands; the actual infimum
need not equal this particular bound.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025),
Article A64, Theorem 6, p. 4, <https://math.colgate.edu/~integers/z64/z64.pdf#page=4>.
-/

namespace MetaMathlibExt
namespace LacunaryDilation

open Finset

-- A fixed number of steps doubles every term of a lacunary sequence. Thus
-- spanning d doublings costs only a linear number of sequence indices.
private lemma doubling (m : ℕ → ℕ) (hm : IsLacunary m) :
    Monotone m ∧ ∃ p : ℕ, ∀ n d, 2 ^ d * m n ≤ m (n + p * d) := by
  obtain ⟨pos, q, hq, step⟩ := hm
  have grow (n d : ℕ) : q ^ d * (m n : ℝ) ≤ m (n + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc q ^ (d + 1) * (m n : ℝ) = q * (q ^ d * (m n : ℝ)) := by ring
           _ ≤ q * (m (n + d) : ℝ) := mul_le_mul_of_nonneg_left ih (by linarith)
           _ ≤ _ := step _
  have mon : Monotone m := monotone_nat_of_le_succ fun n => by
    have := step n; have hn : (0 : ℝ) < m n := by exact_mod_cast pos n
    exact_mod_cast (show (m n : ℝ) ≤ m (n + 1) by nlinarith)
  obtain ⟨p, hp⟩ := pow_unbounded_of_one_lt (2 : ℝ) hq
  refine ⟨mon, p, fun n d => ?_⟩
  have lim : (2 : ℝ) ^ d ≤ (q ^ p) ^ d := by gcongr
  have h := (mul_le_mul_of_nonneg_right lim (Nat.cast_nonneg (m n))).trans
    (by simpa only [pow_mul] using grow n (p * d))
  exact_mod_cast h

private noncomputable def band (s : Set ℕ) (N R : ℕ) : Finset ℕ := by
  classical exact (Ico N (R * N)).filter (· ∈ s)

private lemma mem_band {s N R t} : t ∈ band s N R ↔ N ≤ t ∧ t < R * N ∧ t ∈ s := by
  classical simp [band, and_assoc]

private lemma one_band {s : Set ℕ} (lac : IsLacunarySet s) :
    ∃ p : ℕ, ∀ N d, (band s N (2 ^ d)).card ≤ p * d := by
  classical
  obtain ⟨m, hm, rfl⟩ := lac
  obtain ⟨mon, p, doubles⟩ := doubling m hm
  refine ⟨p, fun N d => ?_⟩
  by_cases ex : ∃ k, N ≤ m k
  · let k := Nat.find ex
    have start : N ≤ m k := Nat.find_spec ex
    have last : 2 ^ d * N ≤ m (k + p * d) := (Nat.mul_le_mul_left _ start).trans (doubles k d)
    have incl : band (Set.range m) N (2 ^ d) ⊆ (Ico k (k + p * d)).image m := by
      intro t ht; obtain ⟨lo, hi, i, rfl⟩ := mem_band.mp ht
      have h₁ : k ≤ i := Nat.find_min' ex lo
      have h₂ : i < k + p * d := lt_of_not_ge fun h => hi.not_ge (last.trans (mon h))
      exact mem_image.mpr ⟨i, mem_Ico.mpr ⟨h₁, h₂⟩, rfl⟩
    exact (card_le_card incl).trans (card_image_le.trans (by simp))
  · have empty : band (Set.range m) N (2 ^ d) = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro t ht; obtain ⟨lo, _, i, rfl⟩ := mem_band.mp ht; exact ex ⟨i, lo⟩)
    simp [empty]

private lemma square_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih => rw [pow_succ]; nlinarith

private lemma union_bands {ℓ : ℕ} (S : Fin ℓ → Set ℕ) (hS : ∀ i, IsLacunarySet (S i)) :
    ∃ R : ℕ, 1 < R ∧ ∀ N, 3 * ((band (⋃ i, S i) N R).card + 1) ≤ R := by
  classical
  choose p hp using fun i => one_band (hS i)
  let K := ∑ i, p i
  let d := 3 * K + 4
  refine ⟨2 ^ d, one_lt_pow₀ (by decide) (by dsimp [d]; omega), fun N => ?_⟩
  have cover : band (⋃ i, S i) N (2 ^ d) ⊆ univ.biUnion (fun i => band (S i) N (2 ^ d)) := by
    intro t ht; obtain ⟨lo, hi, mem⟩ := mem_band.mp ht; obtain ⟨i, si⟩ := Set.mem_iUnion.mp mem
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_band.mpr ⟨lo, hi, si⟩⟩
  have bound : (band (⋃ i, S i) N (2 ^ d)).card ≤ K * d := by
    calc _ ≤ _ := (card_le_card cover).trans card_biUnion_le
         _ ≤ ∑ i, p i * d := sum_le_sum fun i _ => hp i N d
         _ = _ := (sum_mul ..).symm
  apply le_trans _ (square_le_two_pow d (by dsimp [d]; omega)); dsimp only [d] at *; nlinarith

-- Reserve one empty open guard interval. A single frequency s can spoil at
-- most one guard: its integer multiples on the scaled parent interval have
-- spacing one, and the open scaled parent has length at most one.
private lemma child (F : Finset ℕ) (R : ℕ) (a h : ℝ) (hpos : 0 < h)
    (slots : 3 * (F.card + 1) ≤ R) (pos : ∀ s ∈ F, 0 < s)
    (span : ∀ s ∈ F, (s : ℝ) * ((R : ℝ) * h) ≤ 1) :
    ∃ b : ℝ, a ≤ b ∧ b + h ≤ a + (R : ℝ) * h ∧
      ∀ u ∈ Set.Icc b (b + h), ∀ s ∈ F, ∀ k : ℤ, (s : ℝ) * h ≤ |u * (s : ℝ) - (k : ℝ)| := by
  classical
  let left (j : Fin (F.card + 1)) := a + 3 * (j.val : ℝ) * h
  let Hit (j : Fin (F.card + 1)) (s : ℕ) :=
    ∃ k : ℤ, left j < (k : ℝ) / s ∧ (k : ℝ) / s < left j + 3 * h
  have within (j : Fin (F.card + 1)) : a ≤ left j ∧ left j + 3 * h ≤ a + (R : ℝ) * h := by
    have endp : (3 : ℝ) * (j.val + 1) ≤ R := by
      exact_mod_cast (Nat.le_trans (Nat.mul_le_mul_left 3 j.isLt) slots)
    dsimp only [left]; have := mul_le_mul_of_nonneg_right endp hpos.le
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) j.val]
  have uniq {i j : Fin (F.card + 1)} {s} (mem : s ∈ F) (hi : Hit i s) (hj : Hit j s) : i = j := by
    obtain ⟨k, kl, kr⟩ := hi; obtain ⟨l, ll, lr⟩ := hj
    have sp : 0 < (s : ℝ) := by exact_mod_cast pos s mem
    have cap := span s mem
    have fits {t : Fin (F.card + 1)} {v : ℤ} (lv : left t < (v : ℝ) / s)
        (vr : (v : ℝ) / s < left t + 3 * h) :
        a * s < (v : ℝ) ∧ (v : ℝ) < a * s + 1 := by
      refine ⟨(lt_div_iff₀ sp).mp ((within t).1.trans_lt lv), ?_⟩
      have := (div_lt_iff₀ sp).mp (vr.trans_le (within t).2); nlinarith
    have fk := fits kl kr; have fl := fits ll lr
    have same : k = l := by
      apply sub_eq_zero.mp; apply Int.abs_lt_one_iff.mp
      exact_mod_cast (show |(k : ℝ) - (l : ℝ)| < 1 from abs_lt.mpr ⟨by linarith, by linarith⟩)
    subst l
    have ordered {p q : Fin (F.card + 1)} (lt : p < q) : left p + 3 * h ≤ left q := by
      have sep : (p.val : ℝ) + 1 ≤ q.val := by exact_mod_cast lt
      have := mul_le_mul_of_nonneg_right sep hpos.le; dsimp [left]; linarith
    rcases lt_trichotomy i j with e | e | e
    · exact (ll.not_ge (kr.le.trans (ordered e))).elim
    · exact e
    · exact (kl.not_ge (lr.le.trans (ordered e))).elim
  have avail : ∃ j, ∀ s ∈ F, ¬Hit j s := by
    by_contra! all
    choose f hf hit using all
    let map (i : Fin (F.card + 1)) : F := ⟨f i, hf i⟩
    have inj : Function.Injective map := by
      intro i j eqn; have e : f i = f j := congrArg Subtype.val eqn
      exact uniq (hf i) (hit i) (e ▸ hit j)
    have := Fintype.card_le_of_injective map inj; simp at this
  obtain ⟨j, clear⟩ := avail
  refine ⟨left j + h, by linarith [(within j).1], by linarith [(within j).2], ?_⟩
  intro u hu s mem k; have sp : 0 < (s : ℝ) := by exact_mod_cast pos s mem
  by_contra! close
  obtain ⟨l, r⟩ := abs_lt.mp close
  apply clear s mem; refine ⟨k, (lt_div_iff₀ sp).mpr ?_, (div_lt_iff₀ sp).mpr ?_⟩
  · have := mul_le_mul_of_nonneg_right hu.1 sp.le; nlinarith
  · have := mul_le_mul_of_nonneg_right hu.2 sp.le; nlinarith

-- At stage k the interval has length 1 / R ^ (k + 1) and the new frequencies are
-- between R ^ k and R ^ (k + 1). One child width of margin therefore gives the
-- same lower bound 1 / R² at every stage.
private lemma scale {ℓ : ℕ} (S : Fin ℓ → Set ℕ) (hS : ∀ i, IsLacunarySet (S i)) :
    ∃ α δ : ℝ, 0 < δ ∧ ∀ s ∈ ⋃ i, S i, ∀ z : ℤ, δ ≤ |α * (s : ℝ) - (z : ℝ)| := by
  classical
  obtain ⟨R, gt, slots⟩ := union_bands S hS
  have rp : 0 < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  let N (k : ℕ) := R ^ k
  let w (k : ℕ) : ℝ := ((R : ℝ) ^ (k + 1))⁻¹
  have wp (k) : 0 < w k := by unfold w; positivity
  have rescale (k) : (R : ℝ) * w (k + 1) = w k := by
    dsimp [w]; rw [pow_succ (R : ℝ) (k + 1)]; field_simp
  have sp {s : ℕ} (h : s ∈ ⋃ i, S i) : 0 < s := by
    obtain ⟨i, si⟩ := Set.mem_iUnion.mp h; obtain ⟨m, hm, eq⟩ := hS i
    rw [eq] at si; obtain ⟨j, rfl⟩ := si; exact hm.1 j
  have step (k : ℕ) (a : ℝ) : ∃ b, a ≤ b ∧ b + w (k + 1) ≤ a + w k ∧
      ∀ u ∈ Set.Icc b (b + w (k + 1)), ∀ s ∈ band (⋃ i, S i) (N k) R, ∀ z : ℤ,
        (s : ℝ) * w (k + 1) ≤ |u * (s : ℝ) - (z : ℝ)| := by
    rw [← rescale k]
    apply child _ _ _ _ (wp _) (slots _) (fun s hs => sp (mem_band.mp hs).2.2)
    intro s hs; rw [rescale k]; have hi := (mem_band.mp hs).2.1.le
    have bound : (s : ℝ) ≤ (R : ℝ) ^ (k + 1) := by
      dsimp [N] at hi; rw [pow_succ, mul_comm]; exact_mod_cast hi
    change (s : ℝ) * ((R : ℝ) ^ (k + 1))⁻¹ ≤ 1
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact bound
  let a : ℕ → ℝ := Nat.rec 0 fun k prev => (step k prev).choose
  let I (k : ℕ) := Set.Icc (a k) (a k + w k)
  have nest (k) : I (k + 1) ⊆ I k := Set.Icc_subset_Icc (step k (a k)).choose_spec.1
    (step k (a k)).choose_spec.2.1
  have nonempty (k) : (I k).Nonempty := Set.nonempty_Icc.mpr (le_add_of_nonneg_right (wp k).le)
  obtain ⟨α, inside⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed I nest
    nonempty isCompact_Icc (fun _ => isClosed_Icc)
  refine ⟨α, ((R : ℝ) ^ 2)⁻¹, by positivity, ?_⟩
  intro s hs z
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ s from sp hs) gt
  have mem : s ∈ band (⋃ i, S i) (N k) R :=
    mem_band.mpr ⟨lo, by simpa [N, pow_succ, mul_comm] using hi, hs⟩
  have delta := (step k (a k)).choose_spec.2.2 α (Set.mem_iInter.mp inside (k + 1)) s mem z
  apply le_trans _ delta
  have low : (R : ℝ) ^ k ≤ (s : ℝ) := by exact_mod_cast lo
  calc ((R : ℝ) ^ 2)⁻¹ = (R : ℝ) ^ k * w (k + 1) := by
         dsimp [w]; rw [pow_succ _ (k + 1), pow_succ _ k]; field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_right low (wp _).le

end LacunaryDilation

/-- **Dilates of a finite union of lacunary sets stay away from the integers.** Let $\ell \ge 1$
and let $S_0, \dots, S_{\ell-1} \subseteq \mathbb{N}$ be lacunary sets with union
$S = \bigcup_i S_i$. Then there are real numbers $\alpha$ and $\varepsilon > 0$ such that the
infimum over $s \in S$ of the distance $|\alpha s - \operatorname{round}(\alpha s)|$ from
$\alpha s$ to its nearest integer $\operatorname{round}(\alpha s)$ equals $\varepsilon$.

Source: Oscar Quester, *On Some Properties of Accessible Sets*, INTEGERS 25 (2025), Article A64,
        Theorem 6. -/
public theorem lacunary_union_avoids_integers (ℓ : ℕ) (hℓ : 0 < ℓ)
    (S : Fin ℓ → Set ℕ) (hS : ∀ i, IsLacunarySet (S i)) :
    ∃ α ε : ℝ, 0 < ε ∧
      sInf ((fun s : ℕ => |α * (s : ℝ) - round (α * (s : ℝ))|) '' (⋃ i, S i)) = ε := by
  obtain ⟨α, δ, positive, safe⟩ := LacunaryDilation.scale S hS
  let D := (fun s : ℕ => |α * (s : ℝ) - round (α * (s : ℝ))|) '' (⋃ i, S i)
  have nonempty : D.Nonempty := by
    let i : Fin ℓ := ⟨0, hℓ⟩
    obtain ⟨m, _, eqn⟩ := hS i
    have mem : m 0 ∈ S i := eqn ▸ ⟨0, rfl⟩
    exact ⟨_, m 0, Set.mem_iUnion.mpr ⟨i, mem⟩, rfl⟩
  refine ⟨α, sInf D, positive.trans_le (le_csInf nonempty ?_), rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact safe s hs _

end MetaMathlibExt
