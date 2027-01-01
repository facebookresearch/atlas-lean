/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.O2UnitChainsLateJobsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to OPEN SHOP `O2|p_ij=1;chains|ΣU_i`

This module proves `satDec_polyManyOneRed_o2UnitChainsLateJobs`: a polynomial-time many-one
reduction from SAT (`Cslib.CookLevin.satDec`) to the two-machine unit-time open shop with chain
precedence constraints and a bound on the number of late jobs (`o2UnitChainsLateJobsDec`). The
problem and its encoding are described in
`CSLibExt.Complexity.NPComplete.O2UnitChainsLateJobsDefs`; membership in `Cslib.Complexity.NP` is
proved in `CSLibExt.Complexity.NPComplete.O2UnitChainsLateJobsMemNP`.

Source: derived here. The reduction starts from the library's reduction of SAT to 3-COLOR
(`Cslib.Complexity.Karp.reduceCol`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsLateJobs

open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance WellFormed ChainsWellFormed)
open UnitOpenShopOutTreeMaxLateness (IsUnitOpenShopSchedule)
open UnitFlowShopPrecedenceMakespan (Prec)

/-! ### Rows of jobs and double covers -/

-- The jobs form a table with `H` levels and one row for each element of `ρ`. Time is cut into
-- blocks of two units, `V` for each level, and the job of row `r` at level `p` is due at the end of
-- block `p * V + χ p r`. A block has room for two jobs, one starting on each machine.
section Levels

variable {ρ : Type} {H V : ℕ}

-- The due date of the job of row `x.2` at level `x.1`: block `b` ends at time `2 * (b + 1)`.
private def dueAt (V : ℕ) (χ : ℕ → ρ → ℕ) (x : Fin H × ρ) : ℕ := 2 * (x.1 * V + χ x.1 x.2 + 1)

-- The jobs of level `p` are due by time `2 * V * (p + 1)`.
private theorem dueAt_le {χ : ℕ → ρ → ℕ} (hχ : ∀ p r, χ p r < V) (x : Fin H × ρ) :
    dueAt V χ x ≤ 2 * V * (x.1 + 1) := by
  have := hχ x.1 x.2
  unfold dueAt
  nlinarith

-- Let `s` give the start times on one machine: no two jobs start together, and each row runs in
-- the order of its levels. If at least `2 * V * H` jobs are on time, then there are `2 * V` rows of
-- which, at each level, at most `2 * t` are due in the first `t ≤ V` blocks. (These are the rows
-- with all jobs on time.)
private theorem onTime_rows {χ : ℕ → ρ → ℕ} (hχ : ∀ p r, χ p r < V) (hH : 0 < H)
    {s : Fin H × ρ → ℕ} (hs : Function.Injective s)
    (hrow : ∀ (p q : Fin H) (r : ρ), p < q → s (p, r) < s (q, r))
    {T : Finset (Fin H × ρ)} (hT : ∀ x ∈ T, s x < dueAt V χ x) (hcard : 2 * V * H ≤ T.card) :
    ∃ Q : Finset ρ, Q.card = 2 * V ∧
      ∀ (p : Fin H) (t : ℕ), t ≤ V → (Q.filter fun r => χ p r < t).card ≤ 2 * t := by
  classical
  have hlt : ∀ x ∈ T, s x < 2 * V * H := fun x hx =>
    (hT x hx).trans_le ((dueAt_le hχ x).trans (Nat.mul_le_mul_left _ x.1.isLt))
  -- The start times of the jobs on time fill the whole horizon.
  have himage : T.image s = Finset.range (2 * V * H) := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_range.mpr (hlt x hx)
    · rwa [Finset.card_range, Finset.card_image_of_injective _ hs]
  have hprefix : ∀ (p q : Fin H) (r : ρ), p ≤ q → (q, r) ∈ T → (p, r) ∈ T := by
    intro p q r hpq hq
    rcases hpq.eq_or_lt with rfl | hpq
    · exact hq
    have : s (p, r) ∈ T.image s := by
      rw [himage]
      exact Finset.mem_range.mpr ((hrow p q r hpq).trans (hlt _ hq))
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp this
    exact hs he ▸ hy
  let Q := T.image Prod.snd
  have hQ : Q.card ≤ 2 * V := by
    rw [← Finset.card_range (2 * V)]
    apply Finset.card_le_card_of_injOn fun r => s (⟨0, hH⟩, r)
    · intro r hr
      obtain ⟨⟨q, r⟩, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hr)
      have h0 := hprefix ⟨0, hH⟩ q r (Nat.zero_le _) hx
      simpa using (hT _ h0).trans_le (dueAt_le hχ _)
    · intro r _ r' _ h
      exact congrArg Prod.snd (hs h)
  have hTQ : T = Finset.univ ×ˢ Q := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hx⟩
    · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      calc H * Q.card ≤ H * (2 * V) := Nat.mul_le_mul_left _ hQ
        _ = 2 * V * H := Nat.mul_comm _ _
        _ ≤ T.card := hcard
  have hQ' : Q.card = 2 * V := by
    apply hQ.antisymm
    rw [hTQ, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm] at hcard
    exact Nat.le_of_mul_le_mul_left hcard hH
  refine ⟨Q, hQ', fun p t ht => ?_⟩
  -- The jobs of earlier levels and those due in the first `t` blocks of level `p`.
  let A := Finset.Iio p ×ˢ Q
  let B := ({p} : Finset (Fin H)) ×ˢ Q.filter fun r => χ p r < t
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hA hB
    have h1 := Finset.mem_Iio.mp (Finset.mem_product.mp hA).1
    have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp hB).1
    exact h1.ne h2
  have hle : (A ∪ B).card ≤ 2 * V * p + 2 * t := by
    rw [← Finset.card_range (2 * V * p + 2 * t)]
    apply Finset.card_le_card_of_injOn s _ hs.injOn
    intro x hx
    apply Finset.mem_coe.mpr
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx | hx
    · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      have hxT : x ∈ T := by rw [hTQ]; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, h2⟩
      have h1' : (x.1 : ℕ) + 1 ≤ p := Finset.mem_Iio.mp h1
      exact ((hT x hxT).trans_le ((dueAt_le hχ x).trans
        (Nat.mul_le_mul_left _ h1'))).trans_le (Nat.le_add_right _ _)
    · obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
      obtain ⟨h2, h3⟩ := Finset.mem_filter.mp h2
      have h1' := Finset.mem_singleton.mp h1
      have hxT : x ∈ T := by rw [hTQ]; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, h2⟩
      have h4 := hT x hxT
      unfold dueAt at h4
      rw [h1'] at h4
      have : 2 * V * (p : ℕ) = 2 * ((p : ℕ) * V) := by ring
      omega
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product, Fin.card_Iio,
    Finset.card_singleton, hQ', one_mul, Nat.mul_comm (p : ℕ)] at hle
  omega

-- Let a set of `2 * V` elements carry values below `V`. If for each `t ≤ V` at most `2 * t`
-- elements have one of the first `t` values and at most `2 * t` have one of the last `t`, then each
-- value occurs exactly twice.
private theorem card_fiber_eq_two {Q : Finset ρ} {f : ρ → ℕ} (hf : ∀ r, f r < V)
    (hQ : Q.card = 2 * V)
    (hlow : ∀ t ≤ V, (Q.filter fun r => f r < t).card ≤ 2 * t)
    (hhigh : ∀ t ≤ V, (Q.filter fun r => V - 1 - f r < t).card ≤ 2 * t) {a : ℕ} (ha : a < V) :
    (Q.filter fun r => f r = a).card = 2 := by
  classical
  have hcount : ∀ t ≤ V, (Q.filter fun r => f r < t).card = 2 * t := by
    intro t ht
    apply (hlow t ht).antisymm
    have h1 := hhigh (V - t) (Nat.sub_le _ _)
    have h2 : (Q.filter fun r => V - 1 - f r < V - t) = Q.filter fun r => ¬ f r < t := by
      apply Finset.filter_congr
      intro r _
      have := hf r
      omega
    have h3 := Finset.card_filter_add_card_filter_not (s := Q) fun r => f r < t
    rw [h2] at h1
    omega
  have hsplit : (Q.filter fun r => f r < a + 1) =
      (Q.filter fun r => f r < a) ∪ Q.filter fun r => f r = a := by
    rw [← Finset.filter_or]
    apply Finset.filter_congr
    intro r _
    omega
  have hdisj : Disjoint (Q.filter fun r => f r < a) (Q.filter fun r => f r = a) := by
    rw [Finset.disjoint_filter]
    intro r _ h1 h2
    omega
  have h1 := hcount (a + 1) ha
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcount a ha.le] at h1
  omega

-- A set with at most two elements has distinct labels in `{0, 1}`.
private theorem exists_label {F : Finset ρ} (hF : F.card ≤ 2) :
    ∃ g : ρ → ℕ, (∀ r, g r < 2) ∧ Set.InjOn g F := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := F) (β := Fin 2) (by simpa using hF)
  refine ⟨fun r => if h : r ∈ F then f ⟨r, h⟩ else 0, fun r => ?_, fun r hr r' hr' h => ?_⟩
  · dsimp only
    split
    · exact (f _).isLt
    · exact Nat.zero_lt_two
  · have hr := Finset.mem_coe.mp hr
    have hr' := Finset.mem_coe.mp hr'
    simp only [hr, hr', dite_true] at h
    exact congrArg Subtype.val (f.injective (Fin.ext h))

-- If at each level at most two rows of `Q` share a block, then some start times on the two machines
-- respect the order of every row and finish the jobs of the rows of `Q` on time. The jobs of the
-- other rows start after all blocks.
private theorem exists_starts [Finite ρ] {χ : ℕ → ρ → ℕ} (hχ : ∀ p r, χ p r < V) {Q : Finset ρ}
    (hQ : ∀ (p : Fin H) (a : ℕ), (Q.filter fun r => χ p r = a).card ≤ 2) :
    ∃ σ : Fin 2 → Fin H × ρ → ℕ, (∀ k, Function.Injective (σ k)) ∧
      (∀ x, Function.Injective fun k => σ k x) ∧
      (∀ (p q : Fin H) (r : ρ), p < q → ∀ k k', σ k (p, r) + 1 ≤ σ k' (q, r)) ∧
      ∀ x : Fin H × ρ, x.2 ∈ Q → ∀ k, σ k x + 1 ≤ dueAt V χ x := by
  classical
  have := Fintype.ofFinite ρ
  choose g hg hinj using fun (p : Fin H) (a : ℕ) => exists_label (hQ p a)
  let lab (x : Fin H × ρ) : ℕ := g x.1 (χ x.1 x.2) x.2
  have hlab (x) : lab x < 2 := hg _ _ _
  let block (x : Fin H × ρ) : ℕ := x.1 * V + χ x.1 x.2
  -- A number for each job, increasing along its row.
  let num (x : Fin H × ρ) : ℕ := finProdFinEquiv (x.1, Fintype.equivFin ρ x.2)
  have hnum : Function.Injective num := fun x y h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (finProdFinEquiv.injective (Fin.ext h))
    exact Prod.ext h1 ((Fintype.equivFin ρ).injective h2)
  have hblock (x) : 2 * block x + 2 ≤ 2 * V * H :=
    (dueAt_le hχ x).trans (Nat.mul_le_mul_left _ x.1.isLt)
  have hstep {p q : Fin H} (r r' : ρ) (hpq : p < q) : block (p, r) < block (q, r') := by
    have h1 := hχ p r
    have h2 : ((p : ℕ) + 1) * V ≤ q * V := Nat.mul_le_mul_right _ hpq
    rw [Nat.succ_mul] at h2
    simp only [block]
    omega
  have hstep' {p q : Fin H} (r : ρ) (hpq : p < q) : num (p, r) < num (q, r) := by
    have h1 := (Fintype.equivFin ρ r).isLt
    have h2 : Fintype.card ρ * ((p : ℕ) + 1) ≤ Fintype.card ρ * q := Nat.mul_le_mul_left _ hpq
    rw [Nat.mul_succ] at h2
    simp only [num, finProdFinEquiv_apply_val]
    omega
  -- In its block, a job with label `0` starts on machine `0` and one with label `1` on machine `1`.
  let turn (k : Fin 2) (a : ℕ) : ℕ := if k = 0 then a else 1 - a
  have hturn (k : Fin 2) {a : ℕ} (ha : a < 2) : turn k a < 2 := by
    simp only [turn]; split <;> omega
  refine ⟨fun k x => if x.2 ∈ Q then 2 * block x + turn k (lab x)
    else 2 * V * H + 2 * num x + turn k 0, fun k x y h => ?_, fun x k k' h => ?_,
    fun p q r hpq k k' => ?_, fun x hx k => ?_⟩
  · have hx := hturn k (hlab x)
    have hy := hturn k (hlab y)
    have hbx := hblock x
    have hby := hblock y
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨p, r⟩ := x
      obtain ⟨q, r'⟩ := y
      have hb : block (p, r) = block (q, r') := by omega
      obtain rfl : p = q := by
        rcases lt_trichotomy p q with h | h | h
        · exact absurd hb (hstep r r' h).ne
        · exact h
        · exact absurd hb.symm (hstep r' r h).ne
      have hc : χ p r' = χ p r := by simpa [block] using hb.symm
      have hl : lab (p, r) = lab (p, r') := by
        have h1 := hlab (p, r)
        have h2 := hlab (p, r')
        have h3 : turn k (lab (p, r)) = turn k (lab (p, r')) := by omega
        simp only [turn] at h3
        split at h3 <;> omega
      simp only [lab, hc] at hl
      rw [hinj p (χ p r) (by simpa using h1) (by simpa [hc] using h2) hl]
    · omega
    · omega
    · exact hnum (by omega)
  · have := hlab x
    simp only [turn] at h
    by_contra hne
    split_ifs at h <;> omega
  · have h1 := hstep r r hpq
    have h2 := hstep' r hpq
    have h3 := hturn k (hlab (p, r))
    have h4 := hturn k Nat.zero_lt_two
    dsimp only
    split <;> omega
  · have h1 := hturn k (hlab x)
    simp only [hx, ite_true, dueAt, block]
    omega

end Levels

/-! ### Proper 3-colorings as double covers -/

-- A row is a color of an object. Each edge `q` has a stage, at which its three corners exchange
-- their slots by color. A proper 3-coloring leaves out one row of each object, and the other rows
-- fill each slot twice at every stage.
section Coloring

variable {n m : ℕ} {u : ℕ → ℕ × ℕ}

-- The pairs `u q` with two different entries are the edges of a graph on `0, …, n - 1`; they all
-- have an index `q < m`.
private def IsGraph (n m : ℕ) (u : ℕ → ℕ × ℕ) : Prop :=
  ∀ q, (u q).1 ≠ (u q).2 → q < m ∧ (u q).1 < n ∧ (u q).2 < n

-- The objects are the `n` vertices and one new object `n + q` for each index `q < m`. The three
-- corners of an edge `u q` are its two ends and its new object.
private def corner (n : ℕ) (u : ℕ → ℕ × ℕ) (q i : ℕ) : ℕ :=
  if i = 0 then (u q).1 else if i = 1 then (u q).2 else n + q

-- The slot of color `c` of object `a` at stage `q`. If `u q` is an edge, then each of its corners
-- has its color `c` in the slot of the `c`-th corner. Any other object has its three colors in its
-- own slot, and so does every object if `u q` is no edge.
private def slot (n : ℕ) (u : ℕ → ℕ × ℕ) (q c a : ℕ) : ℕ :=
  if (u q).1 ≠ (u q).2 ∧ (a = corner n u q 0 ∨ a = corner n u q 1 ∨ a = corner n u q 2) then
    corner n u q c else a

private theorem corner_lt (hu : IsGraph n m u) {q : ℕ} (hq : (u q).1 ≠ (u q).2) (i : ℕ) :
    corner n u q i < n + m := by
  have := hu q hq
  unfold corner
  split_ifs <;> omega

private theorem corner_injective (hu : IsGraph n m u) {q : ℕ} (hq : (u q).1 ≠ (u q).2) :
    Function.Injective fun i : Fin 3 => corner n u q i := by
  have := hu q hq
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  simp only [corner] at h
  split_ifs at h <;> omega

private theorem slot_lt (hu : IsGraph n m u) (q c : ℕ) {a : ℕ} (ha : a < n + m) :
    slot n u q c a < n + m := by
  unfold slot
  split_ifs with h
  · exact corner_lt hu h.1 c
  · exact ha

-- At a stage with an edge, the slot of the `c`-th corner holds only the color `c` of the three
-- corners. Any other slot, and any slot at a stage with no edge, holds only the colors of its own
-- object.
private theorem slot_eq {q : ℕ} {c : Fin 3} {a b : ℕ} (h : slot n u q c a = b) :
    (a = b ∧ ¬ ((u q).1 ≠ (u q).2 ∧ ∃ i : Fin 3, b = corner n u q i)) ∨
      ((u q).1 ≠ (u q).2 ∧ b = corner n u q c ∧ ∃ i : Fin 3, a = corner n u q i) := by
  unfold slot at h
  split_ifs at h with hc
  · refine .inr ⟨hc.1, h.symm, ?_⟩
    rcases hc.2 with h | h | h
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · refine .inl ⟨h, fun ⟨hq, i, hi⟩ => hc ⟨hq, ?_⟩⟩
    subst h
    rcases i with ⟨i, hi'⟩
    interval_cases i
    exacts [.inl hi, .inr (.inl hi), .inr (.inr hi)]

-- If a set of rows fills each slot exactly twice at every stage `q ≤ m`, then giving each vertex a
-- color that the set leaves out is a proper coloring.
private theorem colProper_of_cover (hu : IsGraph n m u) {Q : Finset (Fin 3 × Fin (n + m))}
    (hQ : ∀ q ≤ m, ∀ b < n + m, (Q.filter fun r => slot n u q r.1 r.2 = b).card = 2) :
    ∃ col : ℕ → Fin 3, ∀ q, (u q).1 ≠ (u q).2 → col (u q).1 ≠ col (u q).2 := by
  have hmiss (a : Fin (n + m)) : ∃ c, (c, a) ∉ Q := by
    by_contra! h
    have h1 := hQ m le_rfl a a.isLt
    have h2 : (Finset.univ.image fun c : Fin 3 => (c, a)) ⊆
        Q.filter fun r => slot n u m r.1 r.2 = a := by
      intro r hr
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_filter.mpr ⟨h c, ite_eq_right fun hm => (hu m hm.1).1.ne rfl⟩
    have h3 := Finset.card_le_card h2
    rw [Finset.card_image_of_injective _ fun c d h => congrArg Prod.fst h, h1] at h3
    simp at h3
  choose col hcol using hmiss
  refine ⟨fun a => if h : a < n + m then col ⟨a, h⟩ else 0, fun q hq heq => ?_⟩
  dsimp only at heq
  have hlt := corner_lt hu hq
  have h0 : corner n u q 0 = (u q).1 := rfl
  have h1 : corner n u q 1 = (u q).2 := rfl
  rw [← h0, ← h1, dite_eq_left (hlt 0), dite_eq_left (hlt 1)] at heq
  -- The slot of the common color holds at most that color of the third corner.
  have hsub : (Q.filter fun r => slot n u q r.1 r.2 = corner n u q (col ⟨_, hlt 0⟩)) ⊆
      {(col ⟨_, hlt 0⟩, ⟨_, hlt 2⟩)} := by
    intro r hr
    obtain ⟨hr, hs⟩ := Finset.mem_filter.mp hr
    obtain ⟨c, a⟩ := r
    rcases slot_eq hs with ⟨-, h⟩ | ⟨-, hc, i, hi⟩
    · exact (h ⟨hq, _, rfl⟩).elim
    · obtain rfl := corner_injective hu hq hc
      have hi' : a = ⟨_, hlt i⟩ := Fin.ext hi
      subst hi'
      fin_cases i
      · exact (hcol _ hr).elim
      · rw [heq] at hr
        exact (hcol _ hr).elim
      · exact Finset.mem_singleton_self _
  have h2 := Finset.card_le_card hsub
  rw [hQ q (hu q hq).1.le _ (hlt _), Finset.card_singleton] at h2
  omega

-- A proper coloring gives a set of rows that leaves out one color of each object and fills no slot
-- more than twice at any stage.
private theorem cover_of_colProper (hu : IsGraph n m u) {col : ℕ → Fin 3}
    (hc : ∀ q, (u q).1 ≠ (u q).2 → col (u q).1 ≠ col (u q).2) :
    ∃ Q : Finset (Fin 3 × Fin (n + m)), Qᶜ.card ≤ n + m ∧
      ∀ q b, (Q.filter fun r => slot n u q r.1 r.2 = b).card ≤ 2 := by
  -- The new object of an edge takes the color that its two ends leave free.
  let ext (a : ℕ) : Fin 3 :=
    if a < n then col a else -(col (u (a - n)).1 + col (u (a - n)).2)
  have hext {q : ℕ} (hq : (u q).1 ≠ (u q).2) (c : Fin 3) :
      ∃ i : Fin 3, ext (corner n u q i) = c := by
    have h := hu q hq
    have h' := hc q hq
    have h0 : ext (corner n u q 0) = col (u q).1 := by simp [corner, ext, h.2.1]
    have h1 : ext (corner n u q 1) = col (u q).2 := by simp [corner, ext, h.2.2]
    have h2 : ext (corner n u q 2) = -(col (u q).1 + col (u q).2) := by simp [corner, ext]
    have key : ∀ x y c : Fin 3, x ≠ y → c = x ∨ c = y ∨ c = -(x + y) := by decide
    rcases key _ _ c h' with rfl | rfl | rfl
    exacts [⟨0, h0⟩, ⟨1, h1⟩, ⟨2, h2⟩]
  refine ⟨Finset.univ.filter fun r => r.1 ≠ ext r.2, ?_, fun q b => ?_⟩
  · have hsub : (Finset.univ.filter fun r : Fin 3 × Fin (n + m) => r.1 ≠ ext r.2)ᶜ ⊆
        Finset.univ.image fun a : Fin (n + m) => (ext a, a) := by
      intro r hr
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hr
      exact Finset.mem_image.mpr ⟨r.2, Finset.mem_univ _, Prod.ext hr.symm rfl⟩
    simpa using (Finset.card_le_card hsub).trans Finset.card_image_le
  -- Two colors or two corners remain in each slot.
  have two (x : Fin 3) (f : Fin 3 → Fin 3 × Fin (n + m)) :
      ((Finset.univ.erase x).image f).card ≤ 2 := by
    simpa using Finset.card_image_le (s := Finset.univ.erase x) (f := f)
  by_cases hcor : (u q).1 ≠ (u q).2 ∧ ∃ i : Fin 3, b = corner n u q i
  · obtain ⟨hq, c, rfl⟩ := hcor
    obtain ⟨i₀, hi₀⟩ := hext hq c
    refine (Finset.card_le_card fun r hr => ?_).trans
      (two i₀ fun i => (c, ⟨_, corner_lt hu hq i⟩))
    obtain ⟨hQ, hs⟩ := Finset.mem_filter.mp hr
    have hne := (Finset.mem_filter.mp hQ).2
    obtain ⟨d, a⟩ := r
    rcases slot_eq hs with ⟨-, h⟩ | ⟨-, hd, i, hi⟩
    · exact (h ⟨hq, _, rfl⟩).elim
    · obtain rfl := corner_injective hu hq hd
      refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · rintro rfl
        exact hne (hi₀.symm.trans (congrArg ext hi.symm))
      · exact Prod.ext rfl (Fin.ext hi.symm)
  · by_cases hbV : b < n + m
    · refine (Finset.card_le_card fun r hr => ?_).trans (two (ext b) fun c => (c, ⟨b, hbV⟩))
      obtain ⟨hQ, hs⟩ := Finset.mem_filter.mp hr
      have hne := (Finset.mem_filter.mp hQ).2
      obtain ⟨d, a⟩ := r
      rcases slot_eq hs with ⟨rfl, -⟩ | ⟨hq, hd, -⟩
      · exact Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, rfl⟩
      · exact (hcor ⟨hq, _, hd⟩).elim
    · have : (Finset.univ.filter fun r : Fin 3 × Fin (n + m) => r.1 ≠ ext r.2).filter
          (fun r => slot n u q r.1 r.2 = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r _ h
        exact hbV (h ▸ slot_lt hu q r.1 r.2.isLt)
      simp [this]

end Coloring

/-! ### The instance -/

section Shop

variable {n m : ℕ} {u : ℕ → ℕ × ℕ}

-- The block of color `c` of object `a` within level `p`. Each stage `q ≤ m` has two levels: its
-- slots come in their order at level `q` and in the reverse order at level `m + 1 + q`.
private def place (n m : ℕ) (u : ℕ → ℕ × ℕ) (p c a : ℕ) : ℕ :=
  if p < m + 1 then slot n u p c a else n + m - 1 - slot n u (p - (m + 1)) c a

-- The due date of that job: the end of its block.
private def due (n m : ℕ) (u : ℕ → ℕ × ℕ) (p c a : ℕ) : ℕ :=
  2 * (p * (n + m) + place n m u p c a + 1)

-- One job for each level, color and object, listed in this order. An arc keeps the color and the
-- object and raises the level by one, so the chains are the rows. A third of the jobs may be late.
private def shop (n m : ℕ) (u : ℕ → ℕ × ℕ) : F3UnitChainsLateJobsInstance :=
  ((List.range (2 * (m + 1))).flatMap fun p => (List.range 3).flatMap fun c =>
      (List.range (n + m)).map fun a => due n m u p c a,
    (List.range ((2 * m + 1) * (3 * (n + m)))).map fun x => (x, x + 3 * (n + m)),
    2 * (m + 1) * (n + m))

-- Two nested loops over ranges as one loop.
private theorem flatMap_range_map {α : Type} (A B : ℕ) (f : ℕ → ℕ → α) :
    ((List.range A).flatMap fun i => (List.range B).map (f i)) =
      (List.range (A * B)).map fun x => f (x / B) (x % B) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add, List.map_append,
      List.flatMap_singleton, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b hb
    have hb := List.mem_range.mp hb
    simp [Nat.mul_comm A B, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb,
      Nat.mod_eq_of_lt hb]

private theorem shop_due : (shop n m u).1 = (List.range (2 * (m + 1) * (3 * (n + m)))).map
    fun x => due n m u (x / (3 * (n + m))) (x % (3 * (n + m)) / (n + m))
      (x % (3 * (n + m)) % (n + m)) := by
  simp only [shop, flatMap_range_map]

private theorem wellFormed_shop : WellFormed (shop n m u) := by
  have hlen : (shop n m u).1.length = 2 * (m + 1) * (3 * (n + m)) := by
    rw [shop_due, List.length_map, List.length_range]
  have harc : ∀ a ∈ (shop n m u).2.1, a.1 < (2 * m + 1) * (3 * (n + m)) ∧
      a.2 = a.1 + 3 * (n + m) := by
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact ⟨List.mem_range.mp hx, rfl⟩
  unfold WellFormed ChainsWellFormed
  rw [hlen]
  refine ⟨?_, fun a ha => ?_, fun a ha b hb h => ?_, fun a ha b hb h => ?_, fun i h => ?_⟩
  · exact List.nodup_range.map fun x y h => congrArg Prod.fst h
  · obtain ⟨h1, h2⟩ := harc a ha
    have h3 : 2 * (m + 1) * (3 * (n + m)) =
      (2 * m + 1) * (3 * (n + m)) + 3 * (n + m) := by ring
    omega
  · have h1 := (harc a ha).2
    have h2 := (harc b hb).2
    exact Prod.ext h (by omega)
  · have h1 := (harc a ha).2
    have h2 := (harc b hb).2
    exact Prod.ext (by omega) h
  · have hlt : ∀ x y, Relation.TransGen (fun i j => (i, j) ∈ (shop n m u).2.1) x y → x < y := by
      intro x y h
      have step : ∀ x y, (x, y) ∈ (shop n m u).2.1 → x < y := by
        intro x y h
        obtain ⟨h1, h2⟩ := harc _ h
        have : 0 < 3 * (n + m) := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, Nat.mul_zero] at h1
          exact Nat.not_lt_zero _ h1
        dsimp only at h2
        omega
      induction h with
      | single h => exact step _ _ h
      | tail _ h ih => exact ih.trans (step _ _ h)
    exact lt_irrefl _ (hlt i i h)

private theorem feasible_range_iff (M : ℕ) (f : ℕ → ℕ) (A : List (ℕ × ℕ)) (K : ℕ) :
    O2UnitChainsLateJobsFeasible ((List.range M).map f, A, K) ↔
      ∃ σ : Fin 2 → Fin M → ℕ, IsUnitOpenShopSchedule 2 M A σ ∧
        (Finset.univ.filter fun j : Fin M => f j < max (σ 0 j) (σ 1 j) + 1).card ≤ K := by
  simp only [O2UnitChainsLateJobsFeasible, List.get_eq_getElem, List.getElem_map,
    List.getElem_range]
  rw [List.length_map, List.length_range]

-- The job of level `p`, color `c` and object `a` has number `p * (3 * V) + (c * V + a)`.
private def jobEquiv (H V : ℕ) : Fin H × Fin 3 × Fin V ≃ Fin (H * (3 * V)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

private theorem jobEquiv_val {H V : ℕ} (x : Fin H × Fin 3 × Fin V) :
    (jobEquiv H V x : ℕ) = x.2.2 + V * x.2.1 + 3 * V * x.1 := by
  simp [jobEquiv]

private theorem feasible_shop_iff (hu : IsGraph n m u) :
    O2UnitChainsLateJobsFeasible (shop n m u) ↔
      ∃ col : ℕ → Fin 3, ∀ q, (u q).1 ≠ (u q).2 → col (u q).1 ≠ col (u q).2 := by
  set V := n + m
  let H := 2 * (m + 1)
  let χ (p : ℕ) (r : Fin 3 × Fin V) : ℕ := place n m u p r.1 r.2
  have hχ (p : ℕ) (r : Fin 3 × Fin V) : χ p r < V := by
    have h (q) := slot_lt hu q r.1 r.2.isLt
    simp only [χ, place]
    split
    · exact h _
    · have := h (p - (m + 1))
      omega
  let E := jobEquiv H V
  have hdue (j : Fin (H * (3 * V))) : due n m u (j / (3 * V)) (j % (3 * V) / V) (j % (3 * V) % V) =
      dueAt V χ (E.symm j) := rfl
  have harc (x y : Fin H × Fin 3 × Fin V) : Prec (shop n m u).2.1 (E x) (E y) ↔
      (y.1 : ℕ) = x.1 + 1 ∧ y.2 = x.2 := by
    have hlt : (x.2.2 : ℕ) + V * x.2.1 < 3 * V := by
      have h1 := (finProdFinEquiv x.2).isLt
      rwa [finProdFinEquiv_apply_val] at h1
    have hiff : Prec (shop n m u).2.1 (E x) (E y) ↔
        (E x : ℕ) < (2 * m + 1) * (3 * V) ∧ (E y : ℕ) = E x + 3 * V := by
      simp only [Prec, shop, List.mem_map, List.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨z, hz, h1, h2⟩
        exact ⟨h1 ▸ hz, by rw [← h2, h1]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨_, h1, rfl, h2.symm⟩
    have hnext (h : (x.1 : ℕ) + 1 < H) :
        (E (⟨x.1 + 1, h⟩, x.2) : ℕ) = E x + 3 * V := by
      simp only [E, jobEquiv_val]
      ring
    rw [hiff]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : (x.1 : ℕ) < 2 * m + 1 := by
        apply Nat.lt_of_mul_lt_mul_left (a := 3 * V)
        rw [Nat.mul_comm _ (2 * m + 1)]
        refine lt_of_le_of_lt ?_ h1
        simp only [E, jobEquiv_val]
        omega
      have h4 : (x.1 : ℕ) + 1 < H := by simp only [H]; omega
      have h5 := E.injective (Fin.ext (h2.trans (hnext h4).symm))
      rw [h5]
      exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      have h3 : (x.1 : ℕ) + 1 < H := h1 ▸ y.1.isLt
      have h4 : y = (⟨x.1 + 1, h3⟩, x.2) := Prod.ext (Fin.ext h1) h2
      rw [h4, hnext h3]
      refine ⟨?_, rfl⟩
      have h5 : (x.1 : ℕ) + 1 ≤ 2 * m + 1 := by simp only [H] at h3; omega
      have h6 := Nat.mul_le_mul_left (3 * V) h5
      rw [Nat.mul_succ, Nat.mul_comm _ (2 * m + 1)] at h6
      simp only [E, jobEquiv_val]
      omega
  have hK : (shop n m u).2.2 = H * V := rfl
  rw [show shop n m u = ((shop n m u).1, (shop n m u).2.1, (shop n m u).2.2) from rfl, shop_due,
    feasible_range_iff, hK]
  constructor
  · rintro ⟨σ, ⟨hinj, -, hprec⟩, hlate⟩
    let s (x : Fin H × Fin 3 × Fin V) : ℕ := σ 0 (E x)
    have hrow : ∀ (p q : Fin H) (r : Fin 3 × Fin V), p < q → s (p, r) < s (q, r) := by
      rintro p ⟨q, hq⟩ r hpq
      induction q with
      | zero => exact absurd hpq (Nat.not_lt_zero _)
      | succ q ih =>
        have hstep : s (⟨q, by omega⟩, r) < s (⟨q + 1, hq⟩, r) :=
          hprec _ _ ((harc (⟨q, by omega⟩, r) (⟨q + 1, hq⟩, r)).mpr ⟨rfl, rfl⟩) 0 0
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show (p : ℕ) < q + 1 from hpq) with h | h
        · exact (ih (by omega) h).trans hstep
        · rwa [show p = ⟨q, by omega⟩ from Fin.ext h]
    let late (x : Fin H × Fin 3 × Fin V) : Prop :=
      dueAt V χ x < max (σ 0 (E x)) (σ 1 (E x)) + 1
    have hlate' : (Finset.univ.filter late).card ≤ H * V := by
      rw [Finset.card_equiv E (t := Finset.univ.filter fun j : Fin (H * (3 * V)) =>
        due n m u (j / (3 * V)) (j % (3 * V) / V) (j % (3 * V) % V) <
          max (σ 0 j) (σ 1 j) + 1)]
      · exact hlate
      · intro x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdue, E.symm_apply_apply, late]
    have hcard : 2 * V * H ≤ (Finset.univ.filter fun x => ¬ late x).card := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin H × Fin 3 × Fin V))) late
      have h2 : (Finset.univ : Finset (Fin H × Fin 3 × Fin V)).card = H * V + 2 * V * H := by
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        ring
      omega
    obtain ⟨Q, hQ, hcount⟩ := onTime_rows hχ (by simp only [H]; omega)
      ((hinj 0).comp E.injective) hrow (fun x hx => by
        have h := (Finset.mem_filter.mp hx).2
        simp only [late] at h
        have := le_max_left (σ 0 (E x)) (σ 1 (E x))
        simp only [Function.comp_apply]
        omega) hcard
    refine colProper_of_cover hu (Q := Q) fun q hq b hbV =>
      card_fiber_eq_two (f := fun r => slot n u q r.1 r.2) (fun r => slot_lt hu q r.1 r.2.isLt)
        hQ (fun t ht => ?_) (fun t ht => ?_) hbV
    · have h := hcount ⟨q, by simp only [H]; omega⟩ t ht
      simpa only [χ, place, show q < m + 1 by omega, ite_true] using h
    · have h := hcount ⟨m + 1 + q, by simp only [H]; omega⟩ t ht
      simpa only [χ, place, show ¬ m + 1 + q < m + 1 by omega, ite_false,
        Nat.add_sub_cancel_left] using h
  · rintro ⟨col, hcol⟩
    obtain ⟨Q, hQ, hcount⟩ := cover_of_colProper hu hcol
    obtain ⟨σ, h1, h2, h3, h4⟩ := exists_starts (H := H) hχ (Q := Q) fun p b => by
      simp only [χ, place]
      split
      · exact hcount p b
      · refine (Finset.card_le_card fun r hr => ?_).trans
          (hcount (p - (m + 1)) (V - 1 - b))
        obtain ⟨hr, h⟩ := Finset.mem_filter.mp hr
        have := slot_lt hu (p - (m + 1)) r.1 r.2.isLt
        exact Finset.mem_filter.mpr ⟨hr, by omega⟩
    refine ⟨fun k j => σ k (E.symm j), ⟨fun k => (h1 k).comp E.symm.injective,
      fun j => h2 _, fun i j hij k k' => ?_⟩, ?_⟩
    · obtain ⟨x, rfl⟩ := E.surjective i
      obtain ⟨y, rfl⟩ := E.surjective j
      obtain ⟨h5, h6⟩ := (harc x y).mp hij
      simp only [E.symm_apply_apply]
      rw [show y = (y.1, x.2) from Prod.ext rfl h6]
      exact h3 x.1 y.1 x.2 (by rw [Fin.lt_def]; omega) k k'
    · calc _ ≤ ((Finset.univ : Finset (Fin H)) ×ˢ Qᶜ).card := by
            apply Finset.card_le_card_of_injOn E.symm _ E.symm.injective.injOn
            intro j hj
            have hj := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
            rw [hdue] at hj
            dsimp only at hj
            refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _,
              Finset.mem_compl.mpr fun hjQ => ?_⟩)
            have h5 := h4 _ hjQ 0
            have h6 := h4 _ hjQ 1
            omega
        _ = H * Qᶜ.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
        _ ≤ H * V := Nat.mul_le_mul_left _ hQ

-- The instance of a loopless edge list with at most `m` edges.
private theorem feasible_shop_list_iff {es : List (ℕ × ℕ)} (hm : es.length ≤ m)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    O2UnitChainsLateJobsFeasible (shop n m fun q => es.getD q (0, 0)) ↔
      ∃ col, Cslib.Complexity.Karp.ColProper col es := by
  have hmem {q : ℕ} (hq : (es.getD q (0, 0)).1 ≠ (es.getD q (0, 0)).2) :
      q < es.length ∧ es.getD q (0, 0) ∈ es := by
    rcases Nat.lt_or_ge q es.length with h | h
    · exact ⟨h, by simp [h]⟩
    · exact (hq (by simp [h])).elim
  rw [feasible_shop_iff fun q hq =>
    ⟨(hmem hq).1.trans_le hm, (hb _ (hmem hq).2).1, (hb _ (hmem hq).2).2.1⟩]
  refine exists_congr fun col => ⟨fun h e he => ?_, fun h q hq => h _ (hmem hq).2⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.mp he
  simpa [hq] using h q (by simpa [hq] using (hb _ he).2.2)

end Shop

/-! ### Writing the instance in polynomial time -/

section Writer

open BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.Karp (encodeE)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

-- Writing each `true` twice turns the unary numbers of a graph encoding into frames.
private def frames (x : Bits) : Bits := x.flatMap fun b => if b then [true, true] else [false]

private theorem poly_frames : IsPolyTime frames := by
  convert polyScan (fun (_ : Unit) b => ((), if b then [true, true] else [false]))
    (fun _ => []) () using 1
  exact (funext (ZipXor.scan_const_eq_flatMap _)).symm

-- Number `i` of a graph encoding: the vertex count comes first, then the two ends of each edge.
private def number (x : Bits) (i : ℕ) : ℕ := (frameAt (Computability.encodeNat i) (frames x)).length

private theorem number_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) :
    number (encodeE n es) i = (n :: es.flatMap fun e => [e.1, e.2]).getD i 0 := by
  have one (k : ℕ) (r : Bits) : frames (List.replicate k true ++ false :: r) =
      delimit (List.replicate k true) ++ frames r := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg ([true, true] ++ ·) ih
  have all : frames (encodeE n es) = (((n :: es.flatMap fun e => [e.1, e.2]).map
      fun k => List.replicate k true).map delimit).flatten := by
    rw [encodeE, one, List.map_cons, List.map_cons, List.flatten_cons]
    congr 1
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons, List.append_assoc, List.cons_append, List.append_assoc, one,
        List.singleton_append, one, ih]
      simp
  rw [number, all, frameAt, undelimitBlocks_flatten_delimit]
  dsimp only
  rw [Computability.decode_encodeNat]
  exact (congrArg List.length (List.getD_map (f := fun k => List.replicate k true) _ 0)).trans
    List.length_replicate

-- The two ends of edge `q`, or two zeros if there is no edge `q`.
private def ends (x : Bits) (q : ℕ) : ℕ × ℕ := (number x (2 * q + 1), number x (2 * q + 2))

private theorem ends_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (q : ℕ) :
    ends (encodeE n es) q = es.getD q (0, 0) := by
  simp only [ends, number_encodeE, List.getD_cons_succ]
  induction es generalizing q with
  | nil => simp
  | cons e es ih =>
    cases q with
    | zero => simp
    | succ q => simpa [Nat.mul_succ] using ih q

-- Read a graph encoding and write the encoding of an instance for its graph. The length of the
-- input serves as a bound on the number of edges.
private def writeShop (x : Bits) : Bits := bitEncode (shop (number x 0) x.length (ends x))

private theorem writeShop_encodeE (n : ℕ) (es : List (ℕ × ℕ)) : writeShop (encodeE n es) =
    bitEncode (shop n (encodeE n es).length fun q => es.getD q (0, 0)) := by
  rw [writeShop, number_encodeE, List.getD_cons_zero, funext (ends_encodeE n es)]

-- Unary counts computable in polynomial time are closed under truncated subtraction and choice.
private theorem polyCount_sub {a b : Bits → ℕ} (ha : PolyCount a) (hb : PolyCount b) :
    PolyCount fun x => a x - b x := by
  have h := polyCountIterate polyTail (by simp) hb ha
  simpa only [PolyCount, List.tail_iterate, List.drop_replicate] using h

private theorem polyCount_ite {p : Bits → Bool} {a b : Bits → ℕ} (hp : IsPolyTime p)
    (ha : PolyCount a) (hb : PolyCount b) : PolyCount fun x => if p x then a x else b x := by
  unfold PolyCount at *
  convert polyIte hp ha hb using 2 with x
  dsimp only
  split <;> rfl

variable {x : Bits → Bits} {p c a : Bits → ℕ}

-- Each part of the instance is computable in polynomial time in unary, for a graph encoding, a
-- level, a color and an object that are themselves computed from the input.
private theorem polyCount_number {i : Bits → ℕ} (hx : IsPolyTime x) (hi : PolyCount i) :
    PolyCount fun s => number (x s) (i s) :=
  PolyCount.length (polyFrameAt hi.binary (hx.comp poly_frames))

-- The number of objects.
private def objects (x : Bits) : ℕ := number x 0 + x.length

private theorem polyCount_objects (hx : IsPolyTime x) : PolyCount fun s => objects (x s) :=
  (polyCount_number hx (PolyCount.const 0)).add (PolyCount.length hx)

private theorem polyCount_ends (hx : IsPolyTime x) (hp : PolyCount p) :
    PolyCount (fun s => (ends (x s) (p s)).1) ∧ PolyCount fun s => (ends (x s) (p s)).2 := by
  have h := (PolyCount.const 2).mul hp
  exact ⟨polyCount_number hx (h.add (PolyCount.const 1)),
    polyCount_number hx (h.add (PolyCount.const 2))⟩

private theorem polyCount_corner (hx : IsPolyTime x) (hp : PolyCount p) (hc : PolyCount c) :
    PolyCount fun s => corner (number (x s) 0) (ends (x s)) (p s) (c s) := by
  have hends := polyCount_ends hx hp
  have h := polyCount_ite (hc.eq (PolyCount.const 0)) hends.1
    (polyCount_ite (hc.eq (PolyCount.const 1)) hends.2
      ((polyCount_number hx (PolyCount.const 0)).add hp))
  simpa only [corner, decide_eq_true_eq] using h

private theorem polyCount_slot (hx : IsPolyTime x) (hp : PolyCount p) (hc : PolyCount c)
    (ha : PolyCount a) :
    PolyCount fun s => slot (number (x s) 0) (ends (x s)) (p s) (c s) (a s) := by
  have hends := polyCount_ends hx hp
  have hcor (i : ℕ) := ha.eq (polyCount_corner hx hp (PolyCount.const i))
  have htest := IsPolyTime.combine Bool.and (polyNotB (hends.1.eq hends.2))
    (IsPolyTime.combine Bool.or (hcor 0) (IsPolyTime.combine Bool.or (hcor 1) (hcor 2)))
  have h := polyCount_ite htest (polyCount_corner hx hp hc) ha
  simpa only [slot, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] using h

-- The due date of one job, framed.
private def cell (x : Bits) (p c a : ℕ) : Bits :=
  delimit (bitEncode (due (number x 0) x.length (ends x) p c a))

private theorem poly_cell (hx : IsPolyTime x) (hp : PolyCount p) (hc : PolyCount c)
    (ha : PolyCount a) : IsPolyTime fun s => cell (x s) (p s) (c s) (a s) := by
  have h1 := PolyCount.const 1
  have hh := (PolyCount.length hx).add h1
  have hV := polyCount_objects hx
  have hplace := polyCount_ite ((hp.add h1).le hh) (polyCount_slot hx hp hc ha)
    (polyCount_sub (polyCount_sub hV h1) (polyCount_slot hx (polyCount_sub hp hh) hc ha))
  have h := (PolyCount.const 2).mul (((hp.mul hV).add hplace).add h1)
  simp only [decide_eq_true_eq, Nat.add_one_le_iff] at h
  exact h.binary.comp polyDelimit

private theorem poly_writeShop : IsPolyTime writeShop := by
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime _⟩
  have hf : PolyCount fun s : Bits => (firstFrame s).length := PolyCount.length polyFirstFrame
  have h1 := polyAfterFrame
  have h2 := h1.comp polyAfterFrame
  have hE := PolyCount.length hid
  have hV := polyCount_objects hid
  have hH := (PolyCount.const 2).mul (hE.add (PolyCount.const 1))
  -- The due dates, in nested loops over the level, the color and the object.
  have hobj := polyFlatMapRange (f := fun s a => cell (afterFrame (afterFrame s))
      (firstFrame (afterFrame s)).length (firstFrame s).length a) (polyCount_objects h2)
    (poly_cell (h2.comp polyAfterFrame) (PolyCount.length (h2.comp polyFirstFrame))
      (PolyCount.length (h1.comp polyFirstFrame)) hf)
  have hcol := polyFlatMapRange (f := fun s c => (List.range (objects (afterFrame s))).flatMap
    (cell (afterFrame s) (firstFrame s).length c)) (PolyCount.const 3) hobj
  have hdue := polyFlatMapRange (f := fun x p => (List.range 3).flatMap fun c =>
    (List.range (objects x)).flatMap (cell x p c)) hH hcol
  -- The arcs.
  have harcs := polyFlatMapRange
    (f := fun x i => delimit (delimit (bitEncode i) ++ bitEncode (i + 3 * objects x)))
    ((((PolyCount.const 2).mul hE).add (PolyCount.const 1)).mul ((PolyCount.const 3).mul hV))
    ((polyPack hf.binary (hf.add ((PolyCount.const 3).mul (polyCount_objects h1))).binary).comp
      polyDelimit)
  have h := polyPack hdue (polyPack harcs (hH.mul hV).binary)
  convert h using 2 with x
  change delimit (bitEncode (shop _ _ _).1) ++ (delimit (bitEncode (shop _ _ _).2.1) ++
    bitEncode (shop _ _ _).2.2) = _
  simp only [shop, bitEncode_eq_flatMap, List.flatMap_assoc, List.flatMap_map]
  rfl

end Writer

/-- **SAT reduces to OPEN SHOP `O2|p_ij=1;chains|ΣU_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003), as recorded in the Brucker-Knust
classification of scheduling problems. -/
public theorem satDec_polyManyOneRed_o2UnitChainsLateJobs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec o2UnitChainsLateJobsDec := by
  refine ⟨writeShop ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp poly_writeShop, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hm : es.length ≤ (Cslib.Complexity.Karp.encodeE n es).length := by
    simp only [Cslib.Complexity.Karp.encodeE, List.length_append, List.length_cons,
      List.length_flatMap, List.length_replicate, List.length_nil, List.sum_map_add,
      List.map_const', List.sum_replicate, smul_eq_mul]
    omega
  rw [Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol, Function.comp_apply, hx,
    writeShop_encodeE, Bool.eq_iff_iff, Cslib.Complexity.Karp.col3Dec_encodeE_eq_true,
    and_iff_right fun e he => ⟨(hb e he).1, (hb e he).2.1⟩,
    Cslib.Complexity.Karp.colorable_iff_exists_colProper hb]
  simp only [o2UnitChainsLateJobsDec, BitstringEncoding.bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_shop, true_and, feasible_shop_list_iff hm hb]

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsLateJobs
