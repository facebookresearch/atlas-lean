/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.NumberTheory.ContinuedFractions.LagrangePeriodic
public import MathlibExt.NumberTheory.MallowsRepresentation
public import MathlibExt.NumberTheory.SternBrocotRepresentation
import Mathlib.Data.Nat.Periodic

/-!
# Eventual periodicity of the Mallows and Stern–Brocot representations

For an irrational number in the open unit interval, the Mallows representation is eventually
periodic if and only if the Stern–Brocot representation is eventually periodic.
-/

namespace MetaMathlibExt

local notation "Gap" => (ℕ × ℕ) × (ℕ × ℕ)

private def parity (g : Gap) : Fin 2 × Fin 2 :=
  (⟨g.1.1 % 2, Nat.mod_lt _ (by decide)⟩, ⟨g.2.1 % 2, Nat.mod_lt _ (by decide)⟩)

private lemma parity_child {g h : Gap} (he : parity g = parity h) (c : MallowsLetter) :
    parity (mallowsChild g c) = parity (mallowsChild h c) := by
  have ha := congrArg (fun s : Fin 2 × Fin 2 => s.1.val) he
  have hb := congrArg (fun s : Fin 2 × Fin 2 => s.2.val) he
  change g.1.1 % 2 = h.1.1 % 2 at ha
  change g.2.1 % 2 = h.2.1 % 2 at hb
  cases c <;> by_cases hz : h.1.1 % 2 = 0 <;>
    apply Prod.ext <;> apply Fin.ext <;>
    simp only [parity, mallowsChild, mallowsInsert, ha, hz, ↓reduceIte] <;> omega

private inductive Block
  | one (a : SternBrocotLetter)
  | two (a b : SternBrocotLetter)

private def Block.length : Block → ℕ
  | .one _ => 1
  | .two _ _ => 2

private lemma Block.positive (w : Block) : 0 < w.length := by cases w <;> simp [length]

private def Block.Matches (s : ℕ → SternBrocotLetter) (k : ℕ) : Block → Prop
  | .one a => s k = a
  | .two a b => s k = a ∧ s (k + 1) = b

private def code (p : Fin 2) (c : MallowsLetter) : Block :=
  if p.val = 0 then
    match c with
    | .L => .one .L
    | .M => .two .R .L
    | .R => .two .R .R
  else
    match c with
    | .L => .two .L .L
    | .M => .two .L .R
    | .R => .one .R

private lemma ordered_cuts (α : ℝ) (n : ℕ) :
    let g := mallowsInterval α n
    natPairToReal (mallowsInsert g.1 g.2).1 < natPairToReal (mallowsInsert g.1 g.2).2 := by
  obtain ⟨w, hw⟩ : ∃ w, mallowsInterval α n = mallowsNode w := by
    induction n with
    | zero => exact ⟨[], rfl⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w ++ [mallowsRep α n], by simp [mallowsInterval, hw, mallowsNode, mallowsRep]⟩
  simpa only [hw, mallowsLabel] using mallowsTree_label_unique_order.2.1 w

-- At a Mallows boundary the comparisons with the two cuts read precisely one codeword.
private lemma read_step (α : ℝ) (k : ℕ) (g : Gap) (hg : sternBrocotInterval α k = g)
    (ho : natPairToReal (mallowsInsert g.1 g.2).1 < natPairToReal (mallowsInsert g.1 g.2).2) :
    let c := mallowsChoose α g
    let w := code (parity g).1 c
    w.Matches (sternBrocotRep α) k ∧ sternBrocotInterval α (k + w.length) = mallowsChild g c := by
  dsimp only
  by_cases he : g.1.1 % 2 = 0 <;>
    by_cases hl : α < natPairToReal (mallowsInsert g.1 g.2).1 <;>
    by_cases hr : α < natPairToReal (mallowsInsert g.1 g.2).2
  all_goals try exact False.elim (hr (hl.trans ho))
  all_goals
    simp only [mallowsChoose, hl, hr, ↓reduceIte, code, parity, he, Block.length]
    simp only [mallowsInsert, he, ↓reduceIte, two_mul, Nat.add_assoc] at hl hr
    simp [Block.Matches, sternBrocotRep, sternBrocotInterval, hg, sternBrocotChoose,
      sternBrocotChild, gapMediant, mallowsChild, mallowsInsert, he, two_mul, Nat.add_assoc, hl, hr]

private noncomputable def blockAt (α : ℝ) (n : ℕ) :=
  code (parity (mallowsInterval α n)).1 (mallowsRep α n)

private noncomputable def boundary (α : ℝ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => boundary α n + (blockAt α n).length

private lemma boundary_mono (α : ℝ) : StrictMono (boundary α) :=
  strictMono_nat_of_lt_succ fun n => Nat.lt_add_of_pos_right (blockAt α n).positive

private lemma aligned (α : ℝ) (n : ℕ) :
    sternBrocotInterval α (boundary α n) = mallowsInterval α n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (read_step α _ _ ih (ordered_cuts α n)).2

private lemma matches_boundary (α : ℝ) (n : ℕ) :
    (blockAt α n).Matches (sternBrocotRep α) (boundary α n) :=
  (read_step α _ _ (aligned α n) (ordered_cuts α n)).1

private def SameTail {A : Type*} (s : ℕ → A) (i j : ℕ) : Prop :=
  ∀ d, s (i + d) = s (j + d)

private lemma SameTail.shift {A : Type*} {s : ℕ → A} {i j : ℕ} (h : SameTail s i j) (l : ℕ) :
    SameTail s (i + l) (j + l) :=
  fun d => by simpa only [Nat.add_assoc] using h (l + d)

private lemma periodic_of_sameTail {A : Type*} {s : ℕ → A} {i j : ℕ} (hlt : i < j)
    (h : SameTail s i j) : IsEventuallyPeriodic s := by
  refine ⟨j - i, i, by omega, fun n hn => ?_⟩
  convert (h (n - i)).symm using 1 <;> congr 1 <;> omega

-- Sample a periodic tail at increasing positions, remembering also a finite auxiliary state.
private lemma sample_tails {A Q : Type*} [Finite Q] {s : ℕ → A} (hs : IsEventuallyPeriodic s)
    {f : ℕ → ℕ} (hf : StrictMono f) (q : ℕ → Q) :
    ∃ i j, i < j ∧ q i = q j ∧ SameTail s (f i) (f j) := by
  obtain ⟨p, N, hp, h⟩ := hs
  let v (n : ℕ) := s (N + n)
  have hv : Function.Periodic v p := fun n => by
    simpa [v, Nat.add_assoc] using h (N + n) (by omega)
  let phase (i : ℕ) : Fin p := ⟨(f i - N) % p, Nat.mod_lt _ hp⟩
  let obs (t : ℕ) := (q (N + t), phase (N + t))
  obtain ⟨a, b, hab, he⟩ : ∃ a b, a < b ∧ obs a = obs b := by
    obtain ⟨a, b, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite obs
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨a, b, hl, he⟩
    · exact ⟨b, a, hl, he.symm⟩
  let i := N + a
  let j := N + b
  refine ⟨i, j, by dsimp [i, j]; omega, congrArg Prod.fst he, fun d => ?_⟩
  have hi : N ≤ f i := (Nat.le_add_right N a).trans (hf.id_le i)
  have hj : N ≤ f j := (Nat.le_add_right N b).trans (hf.id_le j)
  have hm : Nat.ModEq p (f i - N) (f j - N) :=
    congrArg (fun z : Q × Fin p => z.2.val) he
  have hr : (f i - N + d) % p = (f j - N + d) % p := hm.add_right d
  calc
    s (f i + d) = v (f i - N + d) := congrArg s (by omega)
    _ = v ((f i - N + d) % p) := (hv.map_mod_nat _).symm
    _ = v ((f j - N + d) % p) := congrArg v hr
    _ = v (f j - N + d) := hv.map_mod_nat _
    _ = s (f j + d) := congrArg s (by omega)

private lemma within_block {s : ℕ → SternBrocotLetter} {i j d : ℕ} {w : Block}
    (hi : w.Matches s i) (hj : w.Matches s j) (hd : d < w.length) : s (i + d) = s (j + d) := by
  cases w with
  | one a =>
    have : d = 0 := by change d < 1 at hd; omega
    subst d
    exact hi.trans hj.symm
  | two a b =>
    change d < 2 at hd
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · exact hi.1.trans hj.1.symm
    · exact hi.2.trans hj.2.symm

private lemma decode {s : ℕ → SternBrocotLetter} {i j : ℕ} (p : Fin 2) (a b : MallowsLetter)
    (hi : (code p a).Matches s i) (hj : (code p b).Matches s j) (ht : SameTail s i j) :
    a = b := by
  have h₀ : s i = s j := ht 0
  have h₁ := ht 1
  by_cases hp : p.val = 0 <;> cases a <;> cases b <;> simp_all [code, Block.Matches]

private lemma parity_succ {α : ℝ} {i j : ℕ}
    (hs : parity (mallowsInterval α i) = parity (mallowsInterval α j))
    (hc : mallowsRep α i = mallowsRep α j) :
    parity (mallowsInterval α (i + 1)) = parity (mallowsInterval α (j + 1)) := by
  change parity (mallowsChild _ (mallowsRep α i)) = parity (mallowsChild _ (mallowsRep α j))
  rw [hc]
  exact parity_child hs _

private lemma encode_tail (α : ℝ) {i j : ℕ}
    (hs : parity (mallowsInterval α i) = parity (mallowsInterval α j))
    (ht : SameTail (mallowsRep α) i j) :
    SameTail (sternBrocotRep α) (boundary α i) (boundary α j) := by
  intro d
  induction d using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    have hc : mallowsRep α i = mallowsRep α j := ht 0
    have hw : blockAt α i = blockAt α j := by simp only [blockAt, hs, hc]
    by_cases hd : d < (blockAt α i).length
    · exact within_block (matches_boundary α i) (hw ▸ matches_boundary α j) hd
    let r := d - (blockAt α i).length
    have hr : r < d := by dsimp [r]; have := (blockAt α i).positive; omega
    have he := ih r hr (parity_succ hs hc) (ht.shift 1)
    rw [boundary, boundary, ← hw] at he
    simpa only [r, Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt hd)] using he

private lemma decode_tail (α : ℝ) {i j : ℕ}
    (hs : parity (mallowsInterval α i) = parity (mallowsInterval α j))
    (ht : SameTail (sternBrocotRep α) (boundary α i) (boundary α j)) :
    SameTail (mallowsRep α) i j := by
  intro d
  have head_eq {i j} (hs : parity (mallowsInterval α i) = parity (mallowsInterval α j))
      (ht : SameTail (sternBrocotRep α) (boundary α i) (boundary α j)) :
      mallowsRep α i = mallowsRep α j := by
    have hi := matches_boundary α i
    unfold blockAt at hi
    rw [hs] at hi
    exact decode _ _ _ hi (matches_boundary α j) ht
  induction d generalizing i j with
  | zero => exact head_eq hs ht
  | succ d ih =>
    have hc := head_eq hs ht
    have hw : blockAt α i = blockAt α j := by simp only [blockAt, hs, hc]
    have ht' : SameTail (sternBrocotRep α) (boundary α (i + 1)) (boundary α (j + 1)) := by
      simpa only [boundary, hw] using ht.shift (blockAt α j).length
    simpa only [Nat.succ_add, Nat.add_succ] using ih (parity_succ hs hc) ht'

/-- **Mallows and Stern–Brocot representations are eventually periodic together.** For every
irrational $\alpha \in (0, 1)$, the Mallows representation $M(\alpha)$ is eventually periodic if
and only if the Stern–Brocot representation $\mathrm{SB}(\alpha)$ is eventually periodic.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Theorem 3 (`integers-2025-A78-thm-3`). -/
public theorem isEventuallyPeriodic_mallowsRep_iff_sternBrocotRep (α : ℝ)
    (hα : α ∈ Set.Ioo 0 1)
    (hirr : Irrational α) :
    IsEventuallyPeriodic (mallowsRep α) ↔ IsEventuallyPeriodic (sternBrocotRep α)
    := by
  lift α to {x : ℝ // x ∈ Set.Ioo 0 1 ∧ Irrational x} using ⟨hα, hirr⟩
  let q (i : ℕ) := parity (mallowsInterval α i)
  constructor
  · intro h
    obtain ⟨i, j, hij, hs, ht⟩ := sample_tails h (f := id) strictMono_id q
    exact periodic_of_sameTail (boundary_mono α hij) (encode_tail α hs ht)
  · intro h
    obtain ⟨i, j, hij, hs, ht⟩ := sample_tails h (boundary_mono α) q
    exact periodic_of_sameTail hij (decode_tail α hs ht)

end MetaMathlibExt
