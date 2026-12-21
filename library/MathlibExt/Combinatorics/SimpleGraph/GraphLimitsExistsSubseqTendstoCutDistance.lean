/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.GraphonCounting
public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.GraphonSampling
public import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.LimitTheorem
import MathlibExt.Combinatorics.SimpleGraph.GraphLimits.WeakRegularity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Compactness of the graphon space

This module proves `exists_subseq_tendsto_cutDistance`: every sequence of graphons (in the sense
of `IsGraphon`) has a subsequence converging in the cut distance `cutDistance` to a graphon
(L. Lovász and B. Szegedy, *Szemerédi's lemma for the analyst*, Geom. Funct. Anal. 17 (2007);
C. Borgs, J. T. Chayes, L. Lovász, V. T. Sós and K. Vesztergombi, *Convergent sequences of dense
graphs I*, Adv. Math. 219 (2008), Proposition 3.6).

The proof follows the martingale argument of Lovász and Szegedy, run on finite approximations.

* Each graphon `Wₙ` is within `1 / (n + 1)` in `L¹([0, 1]²)` of a weighted graph `wₙ` on the
  `Nₙ + 1` grid cells of `[0, 1]` (a continuous approximation, symmetrized, clamped to `[0, 1]`
  and sampled at the grid points).
* The nested weak regularity lemma for weighted graphs gives bit labellings of the grid cells:
  the partition by the first `bitLevel (k + 1)` bits is weakly `1 / (k + 1)`-regular.
* Along a subsequence the masses and edge masses of all cells converge. The limit masses define
  nested cells of `[0, 1]` by binary search and the limit averaged weights define step kernels;
  these form a bounded martingale, and its almost everywhere limit is the limit graphon `W`.
* Sorting the grid cells lexicographically by their bit labels is a measure-preserving
  rearrangement `τₙ` of `[0, 1]` that carries the partition average of `wₙ` to the step kernel
  of the masses of `wₙ`. Hence `δ_□(Wₙ, W) ≤ ‖Wₙ - W^{τₙ}‖_□` is at most the `L¹` error of the
  approximation, plus the weak regularity error, plus the `L¹` distance from the step kernel of
  `wₙ` to `W`. The last term is small since the step kernels of `wₙ` converge to those of the
  limit masses, and those converge to `W`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted

open MathlibExt.Combinatorics.SimpleGraph.GraphLimits
open MathlibExt.Combinatorics.FinitelyForcibleOptimumOWR4212Problem011Wanted (IsGraphon)
open Filter Topology

section Helpers

open MeasureTheory Set

section Bits

variable {V : Type*}

/-- The label of `v` formed by its first `j` bits. -/
private def pre (β : V → ℕ → Bool) (j : ℕ) (v : V) : Fin j → Bool := fun l => β v l

private lemma pre_eq_pre_iff (β : V → ℕ → Bool) (j : ℕ) (x y : V) :
    pre β j x = pre β j y ↔ ∀ l < j, β x l = β y l := by
  simp only [pre, funext_iff, Fin.forall_iff]

variable [DecidableEq V]

/-- Write the membership bits of `S` and `T` at the positions `j` and `j + 1`. -/
private def addBits (β : V → ℕ → Bool) (j : ℕ) (S T : Finset V) : V → ℕ → Bool :=
  fun v i => if i = j then decide (v ∈ S) else if i = j + 1 then decide (v ∈ T) else β v i

private lemma addBits_of_lt {β : V → ℕ → Bool} {j : ℕ} {S T : Finset V} {v : V} {i : ℕ}
    (hi : i < j) : addBits β j S T v i = β v i := by
  have h1 : i ≠ j := hi.ne
  have h2 : i ≠ j + 1 := by omega
  simp [addBits, h1, h2]

private lemma pre_addBits_eq_iff (β : V → ℕ → Bool) (j : ℕ) (S T : Finset V) (x y : V) :
    pre (addBits β j S T) (j + 2) x = pre (addBits β j S T) (j + 2) y ↔
      pre β j x = pre β j y ∧ (x ∈ S ↔ y ∈ S) ∧ (x ∈ T ↔ y ∈ T) := by
  rw [pre_eq_pre_iff, pre_eq_pre_iff]
  constructor
  · intro h
    refine ⟨fun l hl => ?_, ?_, ?_⟩
    · have := h l (by omega)
      rwa [addBits_of_lt hl, addBits_of_lt hl] at this
    · simpa [addBits] using h j (by omega)
    · simpa [addBits] using h (j + 1) (by omega)
  · rintro ⟨h1, h2, h3⟩ l hl
    rcases (show l < j ∨ l = j ∨ l = j + 1 by omega) with h | rfl | rfl
    · rw [addBits_of_lt h, addBits_of_lt h]
      exact h1 l h
    · simp [addBits, h2]
    · simp [addBits, h3]

end Bits

section Labels

variable {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]

/-- The relation "same label" of a labelling. -/
private def labelSetoid (lab : V → L) : Setoid V where
  r x y := lab x = lab y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private instance labelSetoid.decidableRel (lab : V → L) : DecidableRel (labelSetoid lab).r :=
  fun x y => inferInstanceAs (Decidable (lab x = lab y))

/-- The partition of `V` into the fibres of a labelling. -/
private def labelPartition (lab : V → L) : Finpartition (Finset.univ : Finset V) :=
  Finpartition.ofSetoid (labelSetoid lab)

private lemma part_labelPartition (lab : V → L) (x : V) :
    (labelPartition lab).part x = Finset.univ.filter (fun y => lab y = lab x) := by
  ext y
  rw [labelPartition, Finpartition.mem_part_ofSetoid_iff_rel]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change lab x = lab y ↔ lab y = lab x
  exact eq_comm

omit [DecidableEq V] in
private lemma filter_label_eq_iff (lab : V → L) (x y : V) :
    Finset.univ.filter (fun z => lab z = lab x) = Finset.univ.filter (fun z => lab z = lab y) ↔
      lab x = lab y := by
  constructor
  · intro h
    have hx : x ∈ Finset.univ.filter (fun z => lab z = lab y) := by
      rw [← h]
      simp
    simpa using hx
  · intro h
    rw [h]

private lemma partitionAverage_congr {P Q : Finpartition (Finset.univ : Finset V)}
    (h : ∀ x, P.part x = Q.part x) (w : Sym2 V → ℝ) :
    partitionAverage P w = partitionAverage Q w := by
  funext z
  induction z using Sym2.ind with
  | _ x y => rw [partitionAverage_apply, partitionAverage_apply, h x, h y]

private lemma partitionEnergy_congr {P Q : Finpartition (Finset.univ : Finset V)}
    (h : ∀ x, P.part x = Q.part x) (w : Sym2 V → ℝ) :
    partitionEnergy P w = partitionEnergy Q w := by
  simp only [partitionEnergy, partitionAverage_congr h w]

private lemma part_refineBy_labelPartition (β : V → ℕ → Bool) (j : ℕ) (S T : Finset V)
    (x : V) : (refineBy (labelPartition (pre β j)) S T).part x =
      (labelPartition (pre (addBits β j S T) (j + 2))).part x := by
  ext y
  rw [part_labelPartition, Finset.mem_filter, refineBy, Finpartition.mem_part_ofSetoid_iff_rel]
  change (labelPartition (pre β j)).part x = (labelPartition (pre β j)).part y ∧
      (x ∈ S ↔ y ∈ S) ∧ (x ∈ T ↔ y ∈ T) ↔ _
  rw [part_labelPartition, part_labelPartition, filter_label_eq_iff, eq_comm,
    pre_addBits_eq_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2.symm, h3.symm⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2.symm, h3.symm⟩

private lemma partitionAverage_addBits_empty (β : V → ℕ → Bool) (j : ℕ) (w : Sym2 V → ℝ) :
    partitionAverage (labelPartition (pre (addBits β j ∅ ∅) (j + 2))) w =
      partitionAverage (labelPartition (pre β j)) w := by
  refine partitionAverage_congr (fun x => ?_) w
  rw [part_labelPartition, part_labelPartition]
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [pre_addBits_eq_iff]
  simp

/-- One step of the energy increment argument, with the witnessing sets made explicit. -/
private lemma exists_sets_energy_gain (hV : 0 < Fintype.card V)
    (P : Finpartition (Finset.univ : Finset V)) (w : Sym2 V → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hP : ε * kernelL2Norm w < cutNorm (w - partitionAverage P w)) :
    ∃ S T : Finset V, partitionEnergy P w + ε ^ 2 * ∑ x, ∑ y, w s(x, y) ^ 2 <
      partitionEnergy (refineBy P S T) w := by
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn : 0 < n := by rw [hn_def]; exact_mod_cast hV
  set A2 := ∑ x, ∑ y, w s(x, y) ^ 2 with hA2
  have hA2nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨⟨S, T⟩, -, hST⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty (α := Finset V × Finset V))
    (fun p => |∑ x ∈ p.1, ∑ y ∈ p.2, (w - partitionAverage P w) s(x, y)|)
  refine ⟨S, T, ?_⟩
  have hinc := sq_sum_sub_partitionAverage_le P w S T
  have hL2 : kernelL2Norm w = Real.sqrt A2 / n := by
    rw [kernelL2Norm, ← hA2, ← hn_def, Real.sqrt_div' _ (sq_nonneg n), Real.sqrt_sq hn.le]
  have hcut : cutNorm (w - partitionAverage P w) =
      |∑ x ∈ S, ∑ y ∈ T, (w - partitionAverage P w) s(x, y)| / n ^ 2 := by
    rw [cutNorm, cutMax, hST]
  rw [hcut, hL2, lt_div_iff₀ (by positivity)] at hP
  have hbig : ε * n * Real.sqrt A2 <
      |∑ x ∈ S, ∑ y ∈ T, (w - partitionAverage P w) s(x, y)| := by
    have : ε * (Real.sqrt A2 / n) * n ^ 2 = ε * n * Real.sqrt A2 := by field_simp
    linarith
  have h0 : 0 ≤ ε * n * Real.sqrt A2 := by positivity
  have hsq : (ε * n * Real.sqrt A2) ^ 2 <
      (∑ x ∈ S, ∑ y ∈ T, (w - partitionAverage P w) s(x, y)) ^ 2 := by
    rw [← sq_abs (∑ x ∈ S, ∑ y ∈ T, (w - partitionAverage P w) s(x, y))]
    exact pow_lt_pow_left₀ hbig h0 two_ne_zero
  have hexp : (ε * n * Real.sqrt A2) ^ 2 = n ^ 2 * (ε ^ 2 * A2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hA2nn]
    ring
  rw [hexp] at hsq
  have := lt_of_lt_of_le hsq hinc
  have h' := lt_of_mul_lt_mul_left this (by positivity : (0 : ℝ) ≤ n ^ 2)
  linarith

/-- **One level of nested weak regularity.** If `(m + 1) ε² ≥ 1`, then starting from any bit
labelling, `m` further steps, each writing two bits after position `j` (the membership bits of a
witnessing rectangle, or two zero bits once the partition is good), give a partition whose average
is within `ε ‖w‖₂` of `w` in the cut norm; the first `j` bits are unchanged. -/
private lemma exists_extend_good (hV : 0 < Fintype.card V) (w : Sym2 V → ℝ) {ε : ℝ}
    (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ ((m : ℝ) + 1) * ε ^ 2) (β₀ : V → ℕ → Bool) (j : ℕ) :
    ∃ β : V → ℕ → Bool, (∀ v, ∀ i < j, β v i = β₀ v i) ∧
      cutNorm (w - partitionAverage (labelPartition (pre β (j + 2 * m))) w) ≤
        ε * kernelL2Norm w := by
  set A2 := ∑ x, ∑ y, w s(x, y) ^ 2 with hA2
  have hA2nn : 0 ≤ A2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have claim : ∀ t ≤ m, ∃ β : V → ℕ → Bool, (∀ v, ∀ i < j, β v i = β₀ v i) ∧
      (cutNorm (w - partitionAverage (labelPartition (pre β (j + 2 * t))) w) ≤
          ε * kernelL2Norm w ∨
        (t : ℝ) * (ε ^ 2 * A2) ≤ partitionEnergy (labelPartition (pre β (j + 2 * t))) w) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨β₀, fun _ _ _ => rfl, Or.inr ?_⟩
      simp only [CharP.cast_eq_zero, zero_mul]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    | succ t ih =>
      intro ht
      obtain ⟨β, hβ, hprev⟩ := ih (by omega)
      have hj : j + 2 * (t + 1) = j + 2 * t + 2 := by ring
      by_cases hgood : cutNorm (w - partitionAverage (labelPartition (pre β (j + 2 * t))) w) ≤
          ε * kernelL2Norm w
      · refine ⟨addBits β (j + 2 * t) ∅ ∅, fun v i hi => ?_, Or.inl ?_⟩
        · rw [addBits_of_lt (by omega)]
          exact hβ v i hi
        · rw [hj, partitionAverage_addBits_empty]
          exact hgood
      · have hE := hprev.resolve_left hgood
        obtain ⟨S, T, hST⟩ := exists_sets_energy_gain hV _ w hε (not_le.1 hgood)
        refine ⟨addBits β (j + 2 * t) S T, fun v i hi => ?_, Or.inr ?_⟩
        · rw [addBits_of_lt (by omega)]
          exact hβ v i hi
        · rw [hj, ← partitionEnergy_congr (part_refineBy_labelPartition β _ S T) w]
          push_cast
          linarith
  obtain ⟨β, hβ, h⟩ := claim m le_rfl
  refine ⟨β, hβ, ?_⟩
  by_contra hgood
  have hE := h.resolve_left hgood
  obtain ⟨S, T, hST⟩ := exists_sets_energy_gain hV _ w hε (not_le.1 hgood)
  have hle := partitionEnergy_le (refineBy (labelPartition (pre β (j + 2 * m))) S T) w
  have h1 : A2 ≤ ((m : ℝ) + 1) * ε ^ 2 * A2 := by nlinarith
  nlinarith

omit [DecidableEq V] in
private lemma kernelL2Norm_le_one (hV : 0 < Fintype.card V) {w : Sym2 V → ℝ}
    (hw : ∀ z, w z ∈ Icc (0 : ℝ) 1) : kernelL2Norm w ≤ 1 := by
  rw [kernelL2Norm, Real.sqrt_le_one, div_le_one (by positivity)]
  calc ∑ x, ∑ y, w s(x, y) ^ 2 ≤ ∑ _x : V, ∑ _y : V, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
          have := hw s(x, y)
          nlinarith [this.1, this.2]
    _ = (Fintype.card V : ℝ) ^ 2 := by simp [sq]

/-- The bit budget of the nested partitions: the partition by the first `bitLevel (k + 1)` bits
is weakly `1 / (k + 1)`-regular. -/
private def bitLevel : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitLevel k + 2 * (k + 1) ^ 2

private lemma bitLevel_succ (k : ℕ) : bitLevel (k + 1) = bitLevel k + 2 * (k + 1) ^ 2 := rfl

private lemma bitLevel_strictMono : StrictMono bitLevel :=
  strictMono_nat_of_lt_succ fun k => by
    rw [bitLevel_succ]
    have : 0 < 2 * (k + 1) ^ 2 := by positivity
    omega

private lemma le_bitLevel (k : ℕ) : k ≤ bitLevel k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [bitLevel_succ]; nlinarith

/-- **Nested weak regularity.** Every weighted graph with weights in `[0, 1]` on a nonempty finite
vertex set has a bit labelling such that, for every `k`, the partition by the first
`bitLevel (k + 1)` bits is weakly `1 / (k + 1)`-regular. -/
private lemma exists_bits (hV : 0 < Fintype.card V) (w : Sym2 V → ℝ)
    (hw : ∀ z, w z ∈ Icc (0 : ℝ) 1) :
    ∃ β : V → ℕ → Bool, ∀ k : ℕ,
      cutNorm (w - partitionAverage (labelPartition (pre β (bitLevel (k + 1)))) w) ≤
        1 / (k + 1) := by
  have hL2 := kernelL2Norm_le_one hV hw
  have step : ∀ (k : ℕ) (β₀ : V → ℕ → Bool), ∃ β : V → ℕ → Bool,
      (∀ v, ∀ i < bitLevel k, β v i = β₀ v i) ∧
      cutNorm (w - partitionAverage (labelPartition (pre β (bitLevel (k + 1)))) w) ≤
        1 / (k + 1) := by
    intro k β₀
    have hε : (0 : ℝ) < 1 / (k + 1) := by positivity
    have hm : 1 ≤ ((((k + 1) ^ 2 : ℕ) : ℝ) + 1) * (1 / ((k : ℝ) + 1)) ^ 2 := by
      have hk : (0 : ℝ) < (k + 1) ^ 2 := by positivity
      push_cast
      rw [div_pow, one_pow, mul_one_div, le_div_iff₀ hk]
      linarith
    obtain ⟨β, hβ, hgood⟩ := exists_extend_good hV w hε hm β₀ (bitLevel k)
    refine ⟨β, hβ, ?_⟩
    calc _ ≤ 1 / ((k : ℝ) + 1) * kernelL2Norm w := hgood
      _ ≤ 1 / ((k : ℝ) + 1) * 1 := by gcongr
      _ = _ := mul_one _
  choose ext hext_agree hext_good using step
  let seq : ℕ → V → ℕ → Bool := fun k => Nat.rec (fun _ _ => false) (fun k b => ext k b) k
  have hseq_succ : ∀ k, seq (k + 1) = ext k (seq k) := fun k => rfl
  have hagree : ∀ k k', k ≤ k' → ∀ v, ∀ i < bitLevel k, seq k' v i = seq k v i := by
    intro k k' hkk'
    induction k', hkk' using Nat.le_induction with
    | base => intros; rfl
    | succ k' hk ih =>
      intro v i hi
      rw [hseq_succ, hext_agree k' (seq k') v i
        (lt_of_lt_of_le hi (bitLevel_strictMono.monotone hk))]
      exact ih v i hi
  refine ⟨fun v i => seq (i + 1) v i, fun k => ?_⟩
  have hpre : pre (fun v i => seq (i + 1) v i) (bitLevel (k + 1)) =
      pre (seq (k + 1)) (bitLevel (k + 1)) := by
    funext v l
    simp only [pre]
    rcases le_total ((l : ℕ) + 1) (k + 1) with h | h
    · exact (hagree _ _ h v l (lt_of_lt_of_le (Nat.lt_succ_self _) (le_bitLevel _))).symm
    · exact hagree _ _ h v l l.2
  rw [hpre]
  exact hext_good k (seq k)

end Labels


section Masses

variable {V L : Type*} [Fintype V] [DecidableEq L]

/-- The number of vertices with label `s`. -/
private def cnt (lab : V → L) (s : L) : ℝ := ∑ v, if lab v = s then (1 : ℝ) else 0

/-- The total weight between the vertices labelled `s` and those labelled `s'`. -/
private def esum (lab : V → L) (w : Sym2 V → ℝ) (s s' : L) : ℝ :=
  ∑ p : V × V, if (lab p.1, lab p.2) = (s, s') then w s(p.1, p.2) else 0

private lemma sum_filter_sum_ite {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [DecidableEq Z] (f : X → Y) (g : Y → Z) (z : Z) (c : X → ℝ) :
    ∑ y ∈ Finset.univ.filter (fun y => g y = z), ∑ x, (if f x = y then c x else 0) =
      ∑ x, if g (f x) = z then c x else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq]
  simp

private lemma cnt_comp {L' : Type*} [Fintype L] [DecidableEq L'] (lab : V → L) (g : L → L')
    (s : L') : cnt (g ∘ lab) s = ∑ t ∈ Finset.univ.filter (fun t => g t = s), cnt lab t := by
  simp only [cnt]
  rw [sum_filter_sum_ite]
  rfl

private lemma esum_comp {L' : Type*} [Fintype L] [DecidableEq L'] (lab : V → L) (g : L → L')
    (w : Sym2 V → ℝ) (s s' : L') :
    esum (g ∘ lab) w s s' = ∑ q ∈ Finset.univ.filter (fun q : L × L => (g q.1, g q.2) = (s, s')),
      esum lab w q.1 q.2 := by
  simp only [esum]
  have h := sum_filter_sum_ite (fun p : V × V => (lab p.1, lab p.2))
    (fun q : L × L => (g q.1, g q.2)) (s, s') (fun p => w s(p.1, p.2))
  rw [h]
  rfl

private lemma cnt_eq_card (lab : V → L) (s : L) :
    cnt lab s = ((Finset.univ.filter (fun v => lab v = s)).card : ℝ) := by
  rw [cnt, Finset.sum_boole]

private lemma esum_eq_sum_filter (lab : V → L) (w : Sym2 V → ℝ) (s s' : L) :
    esum lab w s s' = ∑ a ∈ Finset.univ.filter (fun v => lab v = s),
      ∑ b ∈ Finset.univ.filter (fun v => lab v = s'), w s(a, b) := by
  rw [esum, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_filter]
  by_cases h : lab a = s <;> simp [h]

private lemma partitionAverage_labelPartition [DecidableEq V] (lab : V → L) (w : Sym2 V → ℝ)
    (x y : V) : partitionAverage (labelPartition lab) w s(x, y) =
      esum lab w (lab x) (lab y) / (cnt lab (lab x) * cnt lab (lab y)) := by
  rw [partitionAverage_apply, part_labelPartition, part_labelPartition, esum_eq_sum_filter,
    cnt_eq_card, cnt_eq_card]

private lemma esum_comm (lab : V → L) (w : Sym2 V → ℝ) (s s' : L) :
    esum lab w s s' = esum lab w s' s := by
  rw [esum, esum, ← (Equiv.prodComm V V).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Prod.mk.injEq]
  exact if_congr and_comm (congrArg w Sym2.eq_swap) rfl

private lemma cnt_nonneg (lab : V → L) (s : L) : 0 ≤ cnt lab s :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

private lemma cnt_le_card (lab : V → L) (s : L) : cnt lab s ≤ Fintype.card V := by
  calc cnt lab s ≤ ∑ _v : V, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = Fintype.card V := by simp

private lemma esum_nonneg (lab : V → L) {w : Sym2 V → ℝ} (hw : ∀ z, 0 ≤ w z) (s s' : L) :
    0 ≤ esum lab w s s' :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> simp [hw]

private lemma esum_le (lab : V → L) {w : Sym2 V → ℝ} (hw : ∀ z, w z ≤ 1) (s s' : L) :
    esum lab w s s' ≤ cnt lab s * cnt lab s' := by
  rw [cnt, cnt, Finset.sum_mul_sum, esum, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  by_cases ha : lab a = s <;> by_cases hb : lab b = s' <;> simp [ha, hb, hw]

/-- Restriction of a bit string to its first `i` bits. -/
private def res {i j : ℕ} (h : i ≤ j) (t : Fin j → Bool) : Fin i → Bool :=
  fun l => t (Fin.castLE h l)

omit [Fintype V] in
private lemma res_comp_pre (β : V → ℕ → Bool) {i j : ℕ} (h : i ≤ j) :
    res h ∘ pre β j = pre β i := rfl

omit [Fintype V] in
private lemma pre_succ (β : V → ℕ → Bool) (j : ℕ) (v : V) :
    pre β (j + 1) v = Fin.snoc (pre β j v) (β v j) := by
  funext l
  induction l using Fin.lastCases with
  | last => simp [pre]
  | cast l => simp [pre]

private lemma cnt_pre_succ (β : V → ℕ → Bool) (j : ℕ) (s : Fin j → Bool) :
    cnt (pre β j) s = cnt (pre β (j + 1)) (Fin.snoc s false) +
      cnt (pre β (j + 1)) (Fin.snoc s true) := by
  simp only [cnt, ← Finset.sum_add_distrib, pre_succ]
  refine Finset.sum_congr rfl fun v _ => ?_
  have key : ∀ b : Bool, (Fin.snoc (pre β j v) (β v j) = (Fin.snoc s b : Fin (j + 1) → Bool)) ↔
      pre β j v = s ∧ β v j = b := fun b => Fin.snoc_injective2.eq_iff
  simp only [key]
  by_cases h : pre β j v = s <;> cases β v j <;> simp [h]

private lemma cnt_pre_zero (β : V → ℕ → Bool) (s : Fin 0 → Bool) :
    cnt (pre β 0) s = Fintype.card V := by
  simp only [cnt, show ∀ v, pre β 0 v = s from fun v => Subsingleton.elim _ _, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Sums over maps into the vertices, grouped by the labels of the images. -/
private lemma sum_comp_eq_sum_prod_cnt {α : Type*} [Fintype α] [DecidableEq α] [Fintype L]
    (lab : V → L) (g : (α → L) → ℝ) :
    ∑ φ : α → V, g (lab ∘ φ) = ∑ σ : α → L, (∏ i, cnt lab (σ i)) * g σ := by
  have h1 : ∀ σ : α → L, ∏ i, cnt lab (σ i) = ∑ φ : α → V, if lab ∘ φ = σ then (1 : ℝ) else 0 := by
    intro σ
    simp only [cnt]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [Finset.prod_boole]
    simp [funext_iff]
  simp_rw [h1, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- **Densities in a partition average.** The density of `F` in the partition average of `w` over
the fibres of a labelling is a polynomial in the masses of the classes and the averaged weights. -/
private lemma homDensity_partitionAverage {α : Type*} [Fintype α] [DecidableEq α] [DecidableEq V]
    [Fintype L] (F : SimpleGraph α) [DecidableRel F.Adj] (lab : V → L) (w : Sym2 V → ℝ)
    (Dt : Sym2 L → ℝ)
    (hD : ∀ x y, partitionAverage (labelPartition lab) w s(x, y) = Dt s(lab x, lab y)) :
    homDensity F (partitionAverage (labelPartition lab) w) =
      ∑ σ : α → L, (∏ i, (cnt lab (σ i) / Fintype.card V)) * homWeight F Dt σ := by
  have hw : ∀ φ : α → V, homWeight F (partitionAverage (labelPartition lab) w) φ =
      homWeight F Dt (lab ∘ φ) := by
    intro φ
    unfold homWeight
    refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b => simp [hD]
  rw [homDensity]
  simp_rw [hw]
  rw [sum_comp_eq_sum_prod_cnt lab (homWeight F Dt), Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
  ring

end Masses

section Cells

variable (a : ∀ j, (Fin j → Bool) → ℝ)

/-- Left endpoints of the cells of the bit strings, for the masses `a`. -/
private noncomputable def leftEnd : ∀ j, (Fin j → Bool) → ℝ
  | 0, _ => 0
  | j + 1, s => leftEnd j (Fin.init s) +
      if s (Fin.last j) then a (j + 1) (Fin.snoc (Fin.init s) false) else 0

/-- The first `j` bits of `x` in the binary search through the cells of the masses `a`. -/
private noncomputable def cellOf (x : ℝ) : ∀ j, Fin j → Bool
  | 0 => fun l => l.elim0
  | j + 1 => Fin.snoc (cellOf x j)
      (decide (leftEnd a j (cellOf x j) + a (j + 1) (Fin.snoc (cellOf x j) false) ≤ x))

private lemma leftEnd_snoc (j : ℕ) (s : Fin j → Bool) (b : Bool) :
    leftEnd a (j + 1) (Fin.snoc s b) =
      leftEnd a j s + if b then a (j + 1) (Fin.snoc s false) else 0 := by
  simp [leftEnd, Fin.init_snoc]

private lemma cellOf_succ (x : ℝ) (j : ℕ) : cellOf a x (j + 1) = Fin.snoc (cellOf a x j)
    (decide (leftEnd a j (cellOf a x j) + a (j + 1) (Fin.snoc (cellOf a x j) false) ≤ x)) :=
  rfl

variable {a}

private lemma leftEnd_bounds (ha0 : ∀ j s, 0 ≤ a j s) (ha1 : ∀ s, a 0 s = 1)
    (ha2 : ∀ j s, a j s = a (j + 1) (Fin.snoc s false) + a (j + 1) (Fin.snoc s true)) :
    ∀ j s, 0 ≤ leftEnd a j s ∧ leftEnd a j s + a j s ≤ 1
  | 0, s => by simp [leftEnd, ha1]
  | j + 1, s => by
    obtain ⟨s', b, rfl⟩ : ∃ s' b, s = Fin.snoc s' b :=
      ⟨Fin.init s, s (Fin.last j), (Fin.snoc_init_self s).symm⟩
    have ih := leftEnd_bounds ha0 ha1 ha2 j s'
    have h2 := ha2 j s'
    have h0f := ha0 (j + 1) (Fin.snoc s' false)
    have h0t := ha0 (j + 1) (Fin.snoc s' true)
    rw [leftEnd_snoc]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

private lemma cellOf_eq_iff (ha0 : ∀ j s, 0 ≤ a j s) (ha1 : ∀ s, a 0 s = 1)
    (ha2 : ∀ j s, a j s = a (j + 1) (Fin.snoc s false) + a (j + 1) (Fin.snoc s true))
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∀ j s, cellOf a x j = s ↔ leftEnd a j s ≤ x ∧ x < leftEnd a j s + a j s
  | 0, s => by
    simp only [leftEnd, ha1, zero_add]
    exact ⟨fun _ => ⟨hx0, hx1⟩, fun _ => Subsingleton.elim _ _⟩
  | j + 1, s => by
    obtain ⟨s', b, rfl⟩ : ∃ s' b, s = Fin.snoc s' b :=
      ⟨Fin.init s, s (Fin.last j), (Fin.snoc_init_self s).symm⟩
    have ih := cellOf_eq_iff ha0 ha1 ha2 hx0 hx1 j s'
    have h2 := ha2 j s'
    have h0f := ha0 (j + 1) (Fin.snoc s' false)
    have h0t := ha0 (j + 1) (Fin.snoc s' true)
    rw [cellOf_succ, Fin.snoc_injective2.eq_iff, leftEnd_snoc]
    have e1 : (cellOf a x j = s' ∧ decide (leftEnd a j (cellOf a x j) +
        a (j + 1) (Fin.snoc (cellOf a x j) false) ≤ x) = b) ↔
        (cellOf a x j = s' ∧ decide (leftEnd a j s' + a (j + 1) (Fin.snoc s' false) ≤ x) = b) := by
      constructor <;> rintro ⟨hc, hd⟩ <;> subst hc <;> exact ⟨rfl, hd⟩
    rw [e1, ih]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_false_iff_not, not_le]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩
        exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨h1, by linarith⟩, h3⟩
    · simp only [↓reduceIte, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨-, h2⟩, h3⟩
        exact ⟨h3, by linarith⟩
      · rintro ⟨h1, h3⟩
        exact ⟨⟨by linarith, by linarith⟩, h1⟩

variable (a) in
private lemma measurable_cellOf : ∀ j, Measurable fun x => cellOf a x j
  | 0 => measurable_const
  | j + 1 => by
    have ih := measurable_cellOf j
    have hθ : Measurable fun x =>
        leftEnd a j (cellOf a x j) + a (j + 1) (Fin.snoc (cellOf a x j) false) :=
      (measurable_of_countable (fun s => leftEnd a j s + a (j + 1) (Fin.snoc s false))).comp ih
    have hb : Measurable fun x => decide
        (leftEnd a j (cellOf a x j) + a (j + 1) (Fin.snoc (cellOf a x j) false) ≤ x) := by
      apply measurable_to_bool
      have := measurableSet_le hθ measurable_id
      simpa [Set.preimage] using this
    simp only [cellOf_succ]
    refine measurable_pi_iff.2 fun l => ?_
    induction l using Fin.lastCases with
    | last => simpa using hb
    | cast l =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply l).comp ih

private lemma cellOf_res (x : ℝ) {i j : ℕ} (h : i ≤ j) : res h (cellOf a x j) = cellOf a x i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [← ih]
    funext l
    simp only [res, cellOf_succ]
    have : (Fin.castLE (by omega) l : Fin (j + 1)) = Fin.castSucc (Fin.castLE hij l) :=
      Fin.ext rfl
    rw [this, Fin.snoc_castSucc]

/-- The uniform probability measure on `[0, 1]`. -/
private noncomputable abbrev unitI : Measure ℝ := volume.restrict (Icc 0 1)

private instance unitI.isProbabilityMeasure : IsProbabilityMeasure unitI :=
  ⟨by simp [unitI]⟩

private lemma unitI_cellOf (ha0 : ∀ j s, 0 ≤ a j s) (ha1 : ∀ s, a 0 s = 1)
    (ha2 : ∀ j s, a j s = a (j + 1) (Fin.snoc s false) + a (j + 1) (Fin.snoc s true))
    (j : ℕ) (s : Fin j → Bool) : unitI.real {x | cellOf a x j = s} = a j s := by
  have hmeas : MeasurableSet {x | cellOf a x j = s} :=
    measurable_cellOf a j (measurableSet_singleton s)
  have hset : {x | cellOf a x j = s} ∩ Ico 0 1 = Ico (leftEnd a j s) (leftEnd a j s + a j s) := by
    ext x
    simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Ico]
    have hb := leftEnd_bounds ha0 ha1 ha2 j s
    constructor
    · rintro ⟨h, h0, h1⟩
      exact (cellOf_eq_iff ha0 ha1 ha2 h0 h1 j s).1 h
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ x := le_trans hb.1 h1
      have h1' : x < 1 := lt_of_lt_of_le h2 hb.2
      exact ⟨(cellOf_eq_iff ha0 ha1 ha2 h0 h1' j s).2 ⟨h1, h2⟩, h0, h1'⟩
  rw [measureReal_def, unitI, ← Measure.restrict_congr_set Ico_ae_eq_Icc,
    Measure.restrict_apply hmeas, hset, Real.volume_Ico, add_sub_cancel_left,
    ENNReal.toReal_ofReal (ha0 j s)]

end Cells

section Martingale

/-- Integrals of functions of a map into a finite type are finite sums. -/
private lemma integral_comp_fintype {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [Fintype β] [MeasurableSingletonClass β] {ν : Measure Ω} [IsFiniteMeasure ν] {f : Ω → β}
    (hf : Measurable f) (G : β → ℝ) :
    ∫ p, G (f p) ∂ν = ∑ b, ν.real (f ⁻¹' {b}) * G b := by
  rw [← integral_map hf.aemeasurable (measurable_of_finite G).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hf (measurableSet_singleton b),
    measureReal_def]

variable (a : ∀ j, (Fin j → Bool) → ℝ) (e : ∀ j, (Fin j → Bool) → (Fin j → Bool) → ℝ)

/-- The averaged weight between two cells of level `j`. -/
private noncomputable def stepD (j : ℕ) (s s' : Fin j → Bool) : ℝ := e j s s' / (a j s * a j s')

/-- The pair of level-`j` cells of a point of the plane. -/
private noncomputable def cellPair (j : ℕ) (p : ℝ × ℝ) : (Fin j → Bool) × (Fin j → Bool) :=
  (cellOf a p.1 j, cellOf a p.2 j)

/-- The step kernel of level `j`. -/
private noncomputable def stepK (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  stepD a e j (cellPair a j p).1 (cellPair a j p).2

private lemma measurable_cellPair (j : ℕ) : Measurable (cellPair a j) :=
  ((measurable_cellOf a j).comp measurable_fst).prodMk ((measurable_cellOf a j).comp measurable_snd)

private lemma cellPair_res {i j : ℕ} (h : i ≤ j) (p : ℝ × ℝ) :
    cellPair a i p = (res h (cellPair a j p).1, res h (cellPair a j p).2) := by
  simp [cellPair, cellOf_res]

/-- The filtration generated by the cells of the successive levels. -/
private noncomputable def cellFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℝ × ℝ)) where
  seq j := MeasurableSpace.comap (cellPair a j) inferInstance
  mono' i j hij := by
    have : cellPair a i = (fun q : (Fin j → Bool) × (Fin j → Bool) =>
        (res hij q.1, res hij q.2)) ∘ cellPair a j := by
      funext p
      exact cellPair_res a hij p
    simp only
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
  le' j := (measurable_cellPair a j).comap_le

private lemma measurable_stepK (j : ℕ) : Measurable (stepK a e j) :=
  (measurable_of_countable (fun q : (Fin j → Bool) × (Fin j → Bool) => stepD a e j q.1 q.2)).comp
    (measurable_cellPair a j)

private lemma stronglyMeasurable_stepK (j : ℕ) :
    StronglyMeasurable[cellFiltration a j] (stepK a e j) := by
  have h1 : Measurable[cellFiltration a j] (cellPair a j) := comap_measurable (cellPair a j)
  exact ((measurable_of_countable
    (fun q : (Fin j → Bool) × (Fin j → Bool) => stepD a e j q.1 q.2)).comp h1).stronglyMeasurable

private lemma div_mem_unitInterval {x y : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ y) : x / y ∈ Icc (0 : ℝ) 1 := by
  have hy : 0 ≤ y := le_trans h0 h1
  refine ⟨div_nonneg h0 hy, ?_⟩
  rcases hy.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · exact (div_le_one h).2 h1

variable {a e}

private lemma stepK_mem (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s') (j : ℕ)
    (p : ℝ × ℝ) : stepK a e j p ∈ Icc (0 : ℝ) 1 :=
  div_mem_unitInterval (hle _ _ _).1 (hle _ _ _).2

private lemma norm_stepK_le (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s') (j : ℕ)
    (p : ℝ × ℝ) : ‖stepK a e j p‖ ≤ 1 := by
  have := stepK_mem hle j p
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [this.1, this.2]

private lemma integrable_stepK (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s')
    (j : ℕ) : Integrable (stepK a e j) (unitI.prod unitI) :=
  Integrable.of_bound (measurable_stepK a e j).aestronglyMeasurable 1
    (ae_of_all _ (norm_stepK_le hle j))

private lemma measureReal_cellPair (hcell : ∀ j s, unitI.real {x | cellOf a x j = s} = a j s)
    (j : ℕ) (q : (Fin j → Bool) × (Fin j → Bool)) :
    (unitI.prod unitI).real (cellPair a j ⁻¹' {q}) = a j q.1 * a j q.2 := by
  have : cellPair a j ⁻¹' {q} = {x | cellOf a x j = q.1} ×ˢ {y | cellOf a y j = q.2} := by
    ext p
    simp [cellPair, Prod.ext_iff]
  rw [this, measureReal_prod_prod, hcell, hcell]

private lemma mul_stepD (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s') (j : ℕ)
    (s s' : Fin j → Bool) : a j s * a j s' * stepD a e j s s' = e j s s' := by
  rw [stepD]
  by_cases h : a j s * a j s' = 0
  · have := hle j s s'
    rw [h, zero_mul]
    linarith [this.1, this.2]
  · rw [mul_comm]
    exact div_mul_cancel₀ _ h

open scoped Classical in
private lemma setIntegral_stepK (hcell : ∀ j s, unitI.real {x | cellOf a x j = s} = a j s)
    (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s') {i j : ℕ} (hij : i ≤ j)
    (B : Set ((Fin i → Bool) × (Fin i → Bool))) :
    ∫ p in cellPair a i ⁻¹' B, stepK a e j p ∂(unitI.prod unitI) =
      ∑ q : (Fin j → Bool) × (Fin j → Bool),
        if (res hij q.1, res hij q.2) ∈ B then e j q.1 q.2 else 0 := by
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  rw [← integral_indicator (measurable_cellPair a i hB)]
  have hfun : (cellPair a i ⁻¹' B).indicator (stepK a e j) = fun p =>
      (fun q : (Fin j → Bool) × (Fin j → Bool) =>
        if (res hij q.1, res hij q.2) ∈ B then stepD a e j q.1 q.2 else 0) (cellPair a j p) := by
    funext p
    simp only [Set.indicator, Set.mem_preimage, cellPair_res a hij p, stepK]
  rw [hfun, integral_comp_fintype (measurable_cellPair a j)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [measureReal_cellPair hcell]
  split_ifs
  · exact mul_stepD hle j q.1 q.2
  · simp

open scoped Classical in
private lemma setIntegral_stepK_self (hcell : ∀ j s, unitI.real {x | cellOf a x j = s} = a j s)
    (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s') {i : ℕ}
    (B : Set ((Fin i → Bool) × (Fin i → Bool))) :
    ∫ p in cellPair a i ⁻¹' B, stepK a e i p ∂(unitI.prod unitI) =
      ∑ r : (Fin i → Bool) × (Fin i → Bool), if r ∈ B then e i r.1 r.2 else 0 :=
  -- `res le_rfl` is definitionally the identity
  setIntegral_stepK hcell hle le_rfl B

/-- **The step kernels form a martingale** for the filtration generated by the cells: the average
of the level-`j` kernel over a level-`i` cell is the level-`i` kernel, because the edge masses are
additive under refinement. -/
private lemma martingale_stepK (hcell : ∀ j s, unitI.real {x | cellOf a x j = s} = a j s)
    (hres : ∀ i j (h : i ≤ j) (r : (Fin i → Bool) × (Fin i → Bool)), e i r.1 r.2 =
      ∑ q ∈ Finset.univ.filter (fun q : (Fin j → Bool) × (Fin j → Bool) =>
        (res h q.1, res h q.2) = r), e j q.1 q.2)
    (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s') :
    Martingale (fun j => stepK a e j) (cellFiltration a) (unitI.prod unitI) := by
  refine ⟨fun j => stronglyMeasurable_stepK a e j, fun i j hij => ?_⟩
  have : IsFiniteMeasure ((unitI.prod unitI).trim ((cellFiltration a).le i)) :=
    isFiniteMeasure_trim _
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((cellFiltration a).le i)
    (integrable_stepK hle j) (fun s _ _ => (integrable_stepK hle i).integrableOn)
    (fun s hs _ => ?_) (stronglyMeasurable_stepK a e i).aestronglyMeasurable).symm
  obtain ⟨B, -, rfl⟩ := hs
  rw [setIntegral_stepK hcell hle hij B, setIntegral_stepK_self hcell hle B]
  conv_rhs => rw [← Finset.sum_fiberwise Finset.univ
    (fun q : (Fin j → Bool) × (Fin j → Bool) => (res hij q.1, res hij q.2))]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ B
  · rw [ite_eq_left hr, hres i j hij r]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.1 hq).2, ite_eq_left hr]
  · rw [ite_eq_right hr]
    refine (Finset.sum_eq_zero fun q hq => ?_).symm
    rw [(Finset.mem_filter.1 hq).2, ite_eq_right hr]

private lemma ae_tendsto_stepK (hcell : ∀ j s, unitI.real {x | cellOf a x j = s} = a j s)
    (hres : ∀ i j (h : i ≤ j) (r : (Fin i → Bool) × (Fin i → Bool)), e i r.1 r.2 =
      ∑ q ∈ Finset.univ.filter (fun q : (Fin j → Bool) × (Fin j → Bool) =>
        (res h q.1, res h q.2) = r), e j q.1 q.2)
    (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s') :
    ∀ᵐ p ∂(unitI.prod unitI), ∃ c, Tendsto (fun j => stepK a e j p) atTop (𝓝 c) := by
  refine (martingale_stepK hcell hres hle).submartingale.exists_ae_tendsto_of_bdd
    (lt_of_le_of_lt (iSup_le fun j => ?_) ENNReal.one_lt_top)
  have := eLpNorm_le_of_ae_bound (μ := unitI.prod unitI) (p := 1)
    (measurable_stepK a e j).aestronglyMeasurable (ae_of_all _ (norm_stepK_le hle j))
  simpa using this

variable (a e) in
/-- The limit kernel: the upper limit of the step kernels, clamped to `[0, 1]`. -/
private noncomputable def limK (p : ℝ × ℝ) : ℝ :=
  max 0 (min 1 (limsup (fun j => stepK a e j p) atTop))

variable (a e) in
private lemma measurable_limK : Measurable (limK a e) :=
  measurable_const.max (measurable_const.min (Measurable.limsup fun j => measurable_stepK a e j))

variable (a e) in
private lemma limK_mem (p : ℝ × ℝ) : limK a e p ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma stepK_swap (hsymm : ∀ j s s', e j s s' = e j s' s) (j : ℕ) (x y : ℝ) :
    stepK a e j (x, y) = stepK a e j (y, x) := by
  simp only [stepK, cellPair, stepD, hsymm j (cellOf a x j), mul_comm (a j (cellOf a x j))]

private lemma limK_swap (hsymm : ∀ j s s', e j s s' = e j s' s) (x y : ℝ) :
    limK a e (x, y) = limK a e (y, x) := by
  simp only [limK, stepK_swap hsymm _ x y]

private lemma ae_tendsto_limK (hcell : ∀ j s, unitI.real {x | cellOf a x j = s} = a j s)
    (hres : ∀ i j (h : i ≤ j) (r : (Fin i → Bool) × (Fin i → Bool)), e i r.1 r.2 =
      ∑ q ∈ Finset.univ.filter (fun q : (Fin j → Bool) × (Fin j → Bool) =>
        (res h q.1, res h q.2) = r), e j q.1 q.2)
    (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s') :
    ∀ᵐ p ∂(unitI.prod unitI), Tendsto (fun j => stepK a e j p) atTop (𝓝 (limK a e p)) := by
  filter_upwards [ae_tendsto_stepK hcell hres hle] with p ⟨c, hc⟩
  have hc01 : c ∈ Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hc (Eventually.of_forall fun j => stepK_mem hle j p)
  have : limK a e p = c := by
    rw [limK, hc.limsup_eq, min_eq_right hc01.2, max_eq_right hc01.1]
  rw [this]
  exact hc

private lemma tendsto_integral_abs_sub
    (hcell : ∀ j s, unitI.real {x | cellOf a x j = s} = a j s)
    (hres : ∀ i j (h : i ≤ j) (r : (Fin i → Bool) × (Fin i → Bool)), e i r.1 r.2 =
      ∑ q ∈ Finset.univ.filter (fun q : (Fin j → Bool) × (Fin j → Bool) =>
        (res h q.1, res h q.2) = r), e j q.1 q.2)
    (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s') :
    Tendsto (fun j => ∫ p, |stepK a e j p - limK a e p| ∂(unitI.prod unitI)) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (μ := unitI.prod unitI) (fun _ => (1 : ℝ))
    (F := fun j p => |stepK a e j p - limK a e p|) (f := fun _ => 0)
    (fun j => (continuous_abs.measurable.comp
      ((measurable_stepK a e j).sub (measurable_limK a e))).aestronglyMeasurable)
    (integrable_const 1)
    (fun j => ae_of_all _ fun p => by
      have h1 := stepK_mem hle j p
      have h2 := limK_mem a e p
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    (by
      filter_upwards [ae_tendsto_limK hcell hres hle] with p hp
      simpa using (hp.sub_const (limK a e p)).abs)
  simpa using this

end Martingale

private lemma partitionAverage_mem {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) {w : Sym2 V → ℝ}
    (hw : ∀ z, w z ∈ Icc (0 : ℝ) 1) (z : Sym2 V) :
    0 ≤ partitionAverage P w z ∧ partitionAverage P w z ≤ 1 := by
  induction z using Sym2.ind with
  | _ x y =>
    rw [partitionAverage_apply]
    have hx : 0 < ((P.part x).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨x, P.mem_part (Finset.mem_univ x)⟩
    have hy : 0 < ((P.part y).card : ℝ) := by
      exact_mod_cast Finset.card_pos.2 ⟨y, P.mem_part (Finset.mem_univ y)⟩
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (hw _).1)
        (by positivity)
    · rw [div_le_one (by positivity)]
      calc ∑ a ∈ P.part x, ∑ b ∈ P.part y, w s(a, b) ≤
            ∑ _a ∈ P.part x, ∑ _b ∈ P.part y, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => (hw _).2
        _ = _ := by simp

section Grid

/-- The index of the cell of `x` among the `N + 1` cells of `[0, 1]` of equal length. -/
private noncomputable def gridIdx (N : ℕ) (x : ℝ) : Fin (N + 1) :=
  ⟨min ⌊((N : ℝ) + 1) * x⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩

private lemma gridIdx_val (N : ℕ) (x : ℝ) :
    (gridIdx N x : ℕ) = min ⌊((N : ℝ) + 1) * x⌋₊ N := rfl

private lemma measurable_gridIdx (N : ℕ) : Measurable (gridIdx N) := by
  have h : Measurable fun x : ℝ => ⌊((N : ℝ) + 1) * x⌋₊ :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  exact (measurable_from_nat (f := fun k : ℕ =>
    (⟨min k N, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (N + 1)))).comp h

private lemma gridIdx_bounds (N : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ((gridIdx N x : ℕ) : ℝ) ≤ ((N : ℝ) + 1) * x ∧
      ((N : ℝ) + 1) * x ≤ ((gridIdx N x : ℕ) : ℝ) + 1 := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hy : 0 ≤ ((N : ℝ) + 1) * x := mul_nonneg hN.le hx.1
  rw [gridIdx_val]
  rcases le_total ⌊((N : ℝ) + 1) * x⌋₊ N with h | h
  · rw [min_eq_left h]
    exact ⟨Nat.floor_le hy, (Nat.lt_floor_add_one _).le⟩
  · rw [min_eq_right h]
    have h1 : (N : ℝ) ≤ ((N : ℝ) + 1) * x :=
      le_trans (by exact_mod_cast h) (Nat.floor_le hy)
    have h2 : ((N : ℝ) + 1) * x ≤ (N : ℝ) + 1 := by nlinarith [hx.2]
    exact ⟨h1, h2⟩

private lemma gridIdx_of_mem_Ico (N : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (gridIdx N x : ℕ) = ⌊((N : ℝ) + 1) * x⌋₊ := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hy : 0 ≤ ((N : ℝ) + 1) * x := mul_nonneg hN.le hx.1
  have hlt : ((N : ℝ) + 1) * x < (N : ℝ) + 1 := mul_lt_of_lt_one_right hN hx.2
  have h := (Nat.floor_lt hy).2 (show ((N : ℝ) + 1) * x < ((N + 1 : ℕ) : ℝ) by push_cast; exact hlt)
  rw [gridIdx_val, min_eq_left (by omega)]

private lemma volume_gridIdx_le (N : ℕ) (i : Fin (N + 1)) :
    volume (gridIdx N ⁻¹' {i} ∩ Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  calc volume (gridIdx N ⁻¹' {i} ∩ Icc (0 : ℝ) 1)
      ≤ volume (Icc (((i : ℕ) : ℝ) / ((N : ℝ) + 1)) ((((i : ℕ) : ℝ) + 1) / ((N : ℝ) + 1))) := by
        refine measure_mono fun x hx => ?_
        obtain ⟨hxi, hx01⟩ := hx
        have hi : gridIdx N x = i := hxi
        have hb := gridIdx_bounds N hx01
        rw [hi] at hb
        constructor
        · rw [div_le_iff₀ hN]
          linarith [hb.1]
        · rw [le_div_iff₀ hN]
          linarith [hb.2]
    _ = ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
        rw [Real.volume_Icc]
        congr 1
        ring

/-- **Cut norm of a grid step kernel.** Rectangle integrals of the step kernel of a weighted graph
on the grid cells are bounded by the cut norm of the weighted graph. -/
private lemma abs_setIntegral_grid_le {N : ℕ} (u : Sym2 (Fin (N + 1)) → ℝ) (q : CutPair) :
    |∫ z in q.1.1 ×ˢ q.1.2, u s(gridIdx N z.1, gridIdx N z.2)| ≤ cutNorm u := by
  obtain ⟨⟨S, T⟩, hS, hT, hS1, hT1⟩ := q
  dsimp only
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfin : ∀ R : Set ℝ, R ⊆ Icc 0 1 → volume R ≠ ⊤ := fun R hR =>
    ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hR)
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 (hfin S hS1)
  have : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.2 (hfin T hT1)
  have hμ : (volume.restrict (S ×ˢ T) : Measure (ℝ × ℝ)) =
      (volume.restrict S).prod (volume.restrict T) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hf : Measurable fun z : ℝ × ℝ => (gridIdx N z.1, gridIdx N z.2) :=
    ((measurable_gridIdx N).comp measurable_fst).prodMk ((measurable_gridIdx N).comp measurable_snd)
  rw [hμ, integral_comp_fintype hf (fun ij : Fin (N + 1) × Fin (N + 1) => u s(ij.1, ij.2))]
  set a : Fin (N + 1) → ℝ := fun i => ((N : ℝ) + 1) * (volume.restrict S).real (gridIdx N ⁻¹' {i})
    with ha
  set b : Fin (N + 1) → ℝ := fun i => ((N : ℝ) + 1) * (volume.restrict T).real (gridIdx N ⁻¹' {i})
    with hb
  have hpre : ∀ ij : Fin (N + 1) × Fin (N + 1),
      (fun z : ℝ × ℝ => (gridIdx N z.1, gridIdx N z.2)) ⁻¹' {ij} =
        (gridIdx N ⁻¹' {ij.1}) ×ˢ (gridIdx N ⁻¹' {ij.2}) := by
    intro ij
    ext z
    simp [Prod.ext_iff]
  have hsum : ∑ ij : Fin (N + 1) × Fin (N + 1),
      ((volume.restrict S).prod (volume.restrict T)).real
        ((fun z : ℝ × ℝ => (gridIdx N z.1, gridIdx N z.2)) ⁻¹' {ij}) * u s(ij.1, ij.2) =
      (∑ i, ∑ j, a i * b j * u s(i, j)) / ((N : ℝ) + 1) ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpre, measureReal_prod_prod, ha, hb]
    field_simp
  rw [hsum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((N : ℝ) + 1) ^ 2), cutNorm,
    Fintype.card_fin]
  have h01 : ∀ R : Set ℝ, R ⊆ Icc 0 1 → ∀ i, 0 ≤ ((N : ℝ) + 1) *
      (volume.restrict R).real (gridIdx N ⁻¹' {i}) ∧ ((N : ℝ) + 1) *
        (volume.restrict R).real (gridIdx N ⁻¹' {i}) ≤ 1 := by
    intro R hR1 i
    refine ⟨mul_nonneg hN.le measureReal_nonneg, ?_⟩
    rw [measureReal_restrict_apply (measurable_gridIdx N (measurableSet_singleton i))]
    have h2 : volume.real (gridIdx N ⁻¹' {i} ∩ R) ≤ 1 / ((N : ℝ) + 1) := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono (inter_subset_inter_right _ hR1)).trans (volume_gridIdx_le N i))
    calc ((N : ℝ) + 1) * volume.real (gridIdx N ⁻¹' {i} ∩ R) ≤
        ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1)) := by gcongr
      _ = 1 := by field_simp
  push_cast
  exact div_le_div_of_nonneg_right (abs_sum_sum_mul_le_cutMax a b (h01 S hS1) (h01 T hT1) u)
    (by positivity)

private lemma abs_sub_clamp_le {x t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x - max 0 (min 1 t)| ≤ |x - t| := by
  rcases le_total t 0 with h | h
  · rw [min_eq_right (h.trans zero_le_one), max_eq_left h, sub_zero, abs_of_nonneg hx.1,
      abs_of_nonneg (by linarith [hx.1])]
    linarith
  · rcases le_total t 1 with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right zero_le_one, abs_of_nonpos (by linarith [hx.2]),
        abs_of_nonpos (by linarith [hx.2])]
      linarith

private lemma unitI_prod_eq :
    unitI.prod unitI = volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc 0 1) := by
  rw [unitI, Measure.prod_restrict, ← Measure.volume_eq_prod]

private lemma integrable_of_abs_le {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ p, |f p| ≤ C) : Integrable f (unitI.prod unitI) :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun p => by
    rw [Real.norm_eq_abs]
    exact hb p)

/-- **Grid approximation.** Every graphon is close in `L¹([0, 1]²)` to the step kernel of a
weighted graph on the grid cells with weights in `[0, 1]`. -/
private lemma exists_grid_approx {W : ℝ → ℝ → ℝ} (hW : IsGraphon W) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (w : Sym2 (Fin (N + 1)) → ℝ), (∀ z, w z ∈ Icc (0 : ℝ) 1) ∧
      ∫ p, |W p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2)| ∂(unitI.prod unitI) ≤ ε := by
  have hWb : ∀ p : ℝ × ℝ, |W p.1 p.2| ≤ 1 := fun p => by
    have := hW.2.2 p.1 p.2
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have hf : Integrable (fun p : ℝ × ℝ => W p.1 p.2) (unitI.prod unitI) :=
    integrable_of_abs_le hW.1 hWb
  obtain ⟨g, hgc, hgint, hgcont, hgi⟩ := hf.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.1
    (hgc.uniformContinuous_of_continuous hgcont) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let pt : Fin (N + 1) → ℝ := fun i => ((i : ℕ) : ℝ) / ((N : ℝ) + 1)
  let w : Sym2 (Fin (N + 1)) → ℝ := Sym2.lift ⟨fun i j =>
    max 0 (min 1 ((g (pt i, pt j) + g (pt j, pt i)) / 2)), fun i j => by
      dsimp only
      rw [add_comm]⟩
  refine ⟨N, w, fun z => ?_, ?_⟩
  · induction z using Sym2.ind with
    | _ i j => exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclose : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → dist x (pt (gridIdx N x)) < δ := by
    intro x hx
    have hb := gridIdx_bounds N hx
    have h1 : 0 ≤ x - pt (gridIdx N x) := by
      simp only [pt]
      rw [sub_nonneg, div_le_iff₀ hNpos]
      linarith [hb.1]
    have h2 : x - pt (gridIdx N x) ≤ 1 / ((N : ℝ) + 1) := by
      simp only [pt]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]
      linarith [hb.2]
    rw [Real.dist_eq, abs_of_nonneg h1]
    linarith
  have hpt : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      |W p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2)| ≤
        (|W p.1 p.2 - g p| + |W p.2 p.1 - g p.swap|) / 2 + ε / 2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    dsimp only at hx hy ⊢
    set P : ℝ × ℝ := (pt (gridIdx N x), pt (gridIdx N y)) with hP
    have hd : dist (x, y) P < δ := by
      rw [Prod.dist_eq]
      exact max_lt (hclose hx) (hclose hy)
    have hd' : dist (y, x) P.swap < δ := by
      rw [Prod.dist_eq]
      exact max_lt (hclose hy) (hclose hx)
    have k2 := hgδ hd
    have k3 := hgδ hd'
    rw [Real.dist_eq] at k2 k3
    have hs : W y x = W x y := hW.2.1 y x
    have hwv : w s(gridIdx N x, gridIdx N y) = max 0 (min 1 ((g P + g P.swap) / 2)) := rfl
    rw [hwv]
    refine (abs_sub_clamp_le (hW.2.2 x y)).trans ?_
    simp only [Prod.swap_prod_mk] at k3 ⊢
    rw [hs]
    have a2 := abs_lt.1 k2
    have a3 := abs_lt.1 k3
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (W x y - g (x, y)), neg_abs_le (W x y - g (y, x))]
    · linarith [le_abs_self (W x y - g (x, y)), le_abs_self (W x y - g (y, x))]
  set F : ℝ × ℝ → ℝ := fun p => |W p.1 p.2 - g p| with hF
  have hFi : Integrable F (unitI.prod unitI) := (hf.sub hgi).abs
  have hFs : Integrable (fun p : ℝ × ℝ => F p.swap) (unitI.prod unitI) := hFi.swap
  have hswap : ∫ p, F p.swap ∂(unitI.prod unitI) = ∫ p, F p ∂(unitI.prod unitI) :=
    integral_prod_swap F
  have hgint' : ∫ p, F p ∂(unitI.prod unitI) ≤ ε / 2 := by
    simpa only [hF, Real.norm_eq_abs] using hgint
  calc ∫ p, |W p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2)| ∂(unitI.prod unitI)
      ≤ ∫ p, ((F p + F p.swap) / 2 + ε / 2) ∂(unitI.prod unitI) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (((hFi.add hFs).div_const 2).add (integrable_const _)) ?_
        rw [unitI_prod_eq]
        filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
        exact hpt p hp
    _ = (∫ p, F p ∂(unitI.prod unitI) + ∫ p, F p.swap ∂(unitI.prod unitI)) / 2 + ε / 2 := by
        rw [integral_add (f := fun p => (F p + F p.swap) / 2) (g := fun _ => ε / 2)
          ((hFi.add hFs).div_const 2) (integrable_const _), integral_div,
          integral_add (f := F) (g := fun p => F p.swap) hFi hFs, integral_const]
        simp
    _ ≤ ε := by
        rw [hswap]
        linarith

end Grid

section Rank

/-- The strict lexicographic order on bit strings of length `j`, with `false < true`. -/
private def flt {j : ℕ} (t s : Fin j → Bool) : Prop :=
  ∃ i : Fin j, (∀ l : Fin j, l < i → t l = s l) ∧ t i = false ∧ s i = true

private instance flt.decidableRel {j : ℕ} : DecidableRel (@flt j) := fun t s => by
  unfold flt
  infer_instance

private lemma not_flt_zero (t s : Fin 0 → Bool) : ¬ flt t s := fun ⟨i, _⟩ => i.elim0

private lemma not_flt_self {j : ℕ} (t : Fin j → Bool) : ¬ flt t t := fun ⟨_, _, h1, h2⟩ => by
  rw [h1] at h2
  exact Bool.false_ne_true h2

private lemma flt_snoc {j : ℕ} (t s : Fin j → Bool) (c b : Bool) :
    flt (Fin.snoc t c : Fin (j + 1) → Bool) (Fin.snoc s b) ↔
      flt t s ∨ (t = s ∧ c = false ∧ b = true) := by
  constructor
  · rintro ⟨i, hagree, hti, hsi⟩
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last] at hti hsi
      refine Or.inr ⟨funext fun l => ?_, hti, hsi⟩
      simpa using hagree (Fin.castSucc l) (Fin.castSucc_lt_last l)
    | cast i =>
      simp only [Fin.snoc_castSucc] at hti hsi
      refine Or.inl ⟨i, fun l hl => ?_, hti, hsi⟩
      simpa using hagree (Fin.castSucc l) (Fin.castSucc_lt_castSucc_iff.2 hl)
  · rintro (⟨i, hagree, hti, hsi⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨Fin.castSucc i, fun l hl => ?_, by simpa using hti, by simpa using hsi⟩
      induction l using Fin.lastCases with
      | last => exact absurd hl (not_lt.2 (Fin.castSucc_lt_last i).le)
      | cast l => simpa using hagree l (Fin.castSucc_lt_castSucc_iff.1 hl)
    · refine ⟨Fin.last j, fun l hl => ?_, by simp, by simp⟩
      induction l using Fin.lastCases with
      | last => exact absurd hl (lt_irrefl _)
      | cast l => simp

variable {V : Type*} [Fintype V] [LinearOrder V] (β : V → ℕ → Bool)

/-- The sorting key of a vertex: its bit sequence in lexicographic order, ties broken by the order
of the vertices. -/
private noncomputable def key (v : V) : Lex (Lex (ℕ → Bool) × V) := toLex (toLex (β v), v)

/-- The rank of a vertex in the sorted order. -/
private noncomputable def rk (v : V) : ℕ := (Finset.univ.filter fun u => key β u < key β v).card

private lemma rk_lt_card (v : V) : rk β v < Fintype.card V :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, Finset.mem_univ _, lt_irrefl _⟩)

private lemma rk_lt_rk {u v : V} (h : key β u < key β v) : rk β u < rk β v := by
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans h
  · have := hsub (show u ∈ Finset.univ.filter fun x => key β x < key β v by simp [h])
    simp at this

private lemma rk_injective : Function.Injective (rk β) := by
  intro u v huv
  by_contra hne
  have hk : key β u ≠ key β v := fun h => hne (congrArg (fun x => (ofLex x).2) h)
  rcases lt_or_gt_of_ne hk with h | h
  · exact absurd huv (rk_lt_rk β h).ne
  · exact absurd huv (rk_lt_rk β h).ne'

omit [Fintype V] in
private lemma key_lt_of_flt {j : ℕ} {u v : V} (h : flt (pre β j u) (pre β j v)) :
    key β u < key β v := by
  obtain ⟨i, hagree, hu, hv⟩ := h
  have hlex : toLex (β u) < toLex (β v) := by
    refine ⟨(i : ℕ), fun l hl => ?_, ?_⟩
    · exact hagree ⟨l, lt_trans hl i.2⟩ (Fin.lt_def.2 hl)
    · change β u i < β v i
      have hu' : β u i = false := hu
      have hv' : β v i = true := hv
      rw [hu', hv']
      exact Bool.false_lt_true
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hlex)

omit [Fintype V] in
private lemma flt_or_eq_of_key_lt {j : ℕ} {u v : V} (h : key β u < key β v) :
    flt (pre β j u) (pre β j v) ∨ pre β j u = pre β j v := by
  rcases Prod.Lex.toLex_lt_toLex.1 h with h | ⟨h, -⟩
  · obtain ⟨i, hagree, hi⟩ := h
    by_cases hij : i < j
    · left
      have hb : β u i = false ∧ β v i = true := by
        have hi' : β u i < β v i := hi
        cases hu : β u i <;> cases hv : β v i <;> rw [hu, hv] at hi' <;>
          first | exact ⟨rfl, rfl⟩ | exact absurd hi' (by decide)
      exact ⟨⟨i, hij⟩, fun l hl => hagree l (Fin.lt_def.1 hl), hb.1, hb.2⟩
    · right
      funext l
      exact hagree l (by omega)
  · right
    funext l
    have h' : β u = β v := toLex.injective h
    simp only [pre, h']

/-- **Sorted positions.** In the sorted order, the vertices whose first `j` bits are those of `v`
form a block preceded exactly by the vertices with lexicographically smaller first `j` bits. -/
private lemma rk_bounds {j : ℕ} (v : V) :
    (Finset.univ.filter fun u => flt (pre β j u) (pre β j v)).card ≤ rk β v ∧
      rk β v + 1 ≤ (Finset.univ.filter fun u => flt (pre β j u) (pre β j v)).card +
        (Finset.univ.filter fun u => pre β j u = pre β j v).card := by
  constructor
  · refine Finset.card_le_card fun u hu => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact key_lt_of_flt β hu
  · set A := Finset.univ.filter fun u => flt (pre β j u) (pre β j v)
    set B := Finset.univ.filter fun u => pre β j u = pre β j v
    have hsub : (Finset.univ.filter fun u => key β u < key β v) ⊆ A ∪ B.erase v := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases flt_or_eq_of_key_lt β (j := j) hu with h | h
      · exact Finset.mem_union_left _ (by simp [A, h])
      · refine Finset.mem_union_right _ (Finset.mem_erase.2 ⟨fun huv => ?_, by simp [B, h]⟩)
        subst huv
        exact lt_irrefl _ hu
    have hv : v ∈ B := by simp [B]
    have h1 : rk β v ≤ A.card + (B.erase v).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hv] at h1
    have := Finset.card_pos.2 ⟨v, hv⟩
    omega

/-- **Left endpoints count the smaller blocks.** For the masses of a bit labelling, the left
endpoint of the cell of `s` is the proportion of vertices with lexicographically smaller first
bits. -/
private lemma leftEnd_cnt : ∀ (j : ℕ) (s : Fin j → Bool),
    leftEnd (fun j s => cnt (pre β j) s / (Fintype.card V : ℝ)) j s =
      ((Finset.univ.filter fun u => flt (pre β j u) s).card : ℝ) / Fintype.card V
  | 0, s => by simp [leftEnd, not_flt_zero]
  | j + 1, s => by
    obtain ⟨s', b, rfl⟩ : ∃ s' b, s = Fin.snoc s' b :=
      ⟨Fin.init s, s (Fin.last j), (Fin.snoc_init_self s).symm⟩
    rw [leftEnd_snoc, leftEnd_cnt j s']
    have hiff : ∀ u, flt (pre β (j + 1) u) (Fin.snoc s' b) ↔
        flt (pre β j u) s' ∨ (pre β j u = s' ∧ β u j = false ∧ b = true) := by
      intro u
      rw [pre_succ, flt_snoc]
    cases b
    · have hfilt : (Finset.univ.filter fun u => flt (pre β (j + 1) u) (Fin.snoc s' false)) =
          Finset.univ.filter fun u => flt (pre β j u) s' := by
        ext u
        simp [hiff u]
      simp [hfilt]
    · have hfilt : (Finset.univ.filter fun u => flt (pre β (j + 1) u) (Fin.snoc s' true)) =
          (Finset.univ.filter fun u => flt (pre β j u) s') ∪
            Finset.univ.filter fun u => pre β (j + 1) u = Fin.snoc s' false := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        rw [hiff u, pre_succ, Fin.snoc_injective2.eq_iff]
        simp
      have hdisj : Disjoint (Finset.univ.filter fun u => flt (pre β j u) s')
          (Finset.univ.filter fun u => pre β (j + 1) u = Fin.snoc s' false) := by
        refine Finset.disjoint_filter.2 fun u _ h1 h2 => ?_
        rw [pre_succ, Fin.snoc_injective2.eq_iff] at h2
        rw [h2.1] at h1
        exact not_flt_self _ h1
      rw [hfilt, Finset.card_union_of_disjoint hdisj, cnt_eq_card]
      simp only [↓reduceIte]
      push_cast
      ring

end Rank

section Shuffle

/-- The rearrangement of the grid cells by the sorted order of a bit labelling. -/
private noncomputable def rkE {N : ℕ} (β : Fin (N + 1) → ℕ → Bool) : Fin (N + 1) ≃ Fin (N + 1) :=
  Equiv.ofBijective (fun v => ⟨rk β v, by simpa using rk_lt_card β v⟩)
    (Finite.injective_iff_bijective.1 fun u v h =>
      rk_injective β (by simpa using congrArg Fin.val h))

/-- The piecewise translation of `[0, 1]` moving the `p`-th grid cell to the `e p`-th one. -/
private noncomputable def shuffle (N : ℕ) (e : Fin (N + 1) ≃ Fin (N + 1)) (x : ℝ) : ℝ :=
  (((e (gridIdx N x) : ℕ) : ℝ) + Int.fract (((N : ℝ) + 1) * x)) / ((N : ℝ) + 1)

private lemma measurable_shuffle (N : ℕ) (e : Fin (N + 1) ≃ Fin (N + 1)) :
    Measurable (shuffle N e) :=
  (((measurable_of_finite fun i : Fin (N + 1) => ((e i : ℕ) : ℝ)).comp
    (measurable_gridIdx N)).add
      (measurable_fract.comp (measurable_const.mul measurable_id))).div_const _

/-- **The rearrangement is measure preserving.** -/
private lemma measurePreserving_shuffle (N : ℕ) (e : Fin (N + 1) ≃ Fin (N + 1)) :
    MeasurePreserving (shuffle N e) unitI unitI := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set I : Fin (N + 1) → Set ℝ := fun p =>
    Ico (((p : ℕ) : ℝ) / ((N : ℝ) + 1)) ((((p : ℕ) : ℝ) + 1) / ((N : ℝ) + 1)) with hI
  have hfloor : ∀ p x, x ∈ I p → ⌊((N : ℝ) + 1) * x⌋₊ = (p : ℕ) := by
    intro p x hx
    obtain ⟨h1, h2⟩ := hx
    rw [div_le_iff₀ hN] at h1
    rw [lt_div_iff₀ hN] at h2
    have h0 : 0 ≤ ((N : ℝ) + 1) * x := by
      have : (0 : ℝ) ≤ ((p : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [Nat.floor_eq_iff h0]
    constructor <;> linarith
  have hunion : (⋃ p, I p) = Ico (0 : ℝ) 1 := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨p, h1, h2⟩
      refine ⟨le_trans (by positivity) h1, lt_of_lt_of_le h2 ?_⟩
      rw [div_le_one hN]
      have : ((p : ℕ) : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        have := p.2
        have : (p : ℕ) ≤ N := by omega
        exact_mod_cast Nat.add_le_add_right this 1
      exact this
    · rintro ⟨h0, h1⟩
      have hy0 : 0 ≤ ((N : ℝ) + 1) * x := by positivity
      have hlt : ⌊((N : ℝ) + 1) * x⌋₊ < N + 1 :=
        (Nat.floor_lt hy0).2 (by push_cast; exact mul_lt_of_lt_one_right hN h1)
      refine ⟨⟨_, hlt⟩, ?_, ?_⟩
      · rw [div_le_iff₀ hN]
        have := Nat.floor_le hy0
        dsimp only
        linarith
      · rw [lt_div_iff₀ hN]
        have := Nat.lt_floor_add_one (((N : ℝ) + 1) * x)
        dsimp only
        linarith
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro p q hpq
    refine Set.disjoint_left.2 fun x hp hq => hpq (Fin.ext ?_)
    rw [← hfloor p x hp, ← hfloor q x hq]
  have hmeas : ∀ p, MeasurableSet (I p) := fun p => measurableSet_Ico
  have hU : unitI = volume.restrict (⋃ p, I p) := by
    rw [hunion]
    exact (Measure.restrict_congr_set Ico_ae_eq_Icc).symm
  refine ⟨measurable_shuffle N e, ?_⟩
  rw [hU, Measure.restrict_iUnion hdisj hmeas,
    Measure.map_sum (measurable_shuffle N e).aemeasurable]
  have hpiece : ∀ p, Measure.map (shuffle N e) (volume.restrict (I p)) =
      volume.restrict (I (e p)) := by
    intro p
    set c : ℝ := (((e p : ℕ) : ℝ) - (p : ℕ)) / ((N : ℝ) + 1) with hc
    have hae : shuffle N e =ᵐ[volume.restrict (I p)] fun x => x + c := by
      filter_upwards [ae_restrict_mem (hmeas p)] with x hx
      have hx01 : x ∈ Ico (0 : ℝ) 1 := hunion ▸ mem_iUnion.2 ⟨p, hx⟩
      have hg : gridIdx N x = p := Fin.ext (by rw [gridIdx_of_mem_Ico N hx01, hfloor p x hx])
      have hfl : ⌊((N : ℝ) + 1) * x⌋ = (((p : ℕ) : ℤ)) := by
        have h0 : 0 ≤ ((N : ℝ) + 1) * x := mul_nonneg hN.le hx01.1
        rw [← Int.natCast_floor_eq_floor h0, hfloor p x hx]
      have hfr : Int.fract (((N : ℝ) + 1) * x) = ((N : ℝ) + 1) * x - ((p : ℕ) : ℝ) := by
        rw [← Int.self_sub_floor, hfl]
        push_cast
        ring
      simp only [shuffle, hg, hfr, hc]
      field_simp
      ring
    rw [Measure.map_congr hae]
    have hpre : (fun x => x + c) ⁻¹' I (e p) = I p := by
      ext x
      simp only [mem_preimage, hI, mem_Ico, hc]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · rw [div_le_iff₀ hN] at h1 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne'] at h1
          linarith
        · rw [lt_div_iff₀ hN] at h2 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne'] at h2
          linarith
      · rintro ⟨h1, h2⟩
        constructor
        · rw [div_le_iff₀ hN] at h1 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne']
          linarith
        · rw [lt_div_iff₀ hN] at h2 ⊢
          rw [add_mul, div_mul_cancel₀ _ hN.ne']
          linarith
    have := (measurePreserving_add_right volume c).restrict_preimage (hmeas (e p))
    rw [hpre] at this
    exact this.map_eq
  simp_rw [hpiece]
  exact Measure.sum_comp_equiv e (fun q => volume.restrict (I q))

/-- **Cells of the rearranged grid.** After the rearrangement by the sorted order, the binary
search cell of level `j` for the masses of the labelling is the label of the grid cell. -/
private lemma cellOf_shuffle (N : ℕ) (β : Fin (N + 1) → ℕ → Bool) (x : ℝ) (j : ℕ) :
    cellOf (fun j s => cnt (pre β j) s / ((N : ℝ) + 1)) (shuffle N (rkE β) x) j =
      pre β j (gridIdx N x) := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hcardR : (Fintype.card (Fin (N + 1)) : ℝ) = (N : ℝ) + 1 := by simp
  have hm0 : ∀ j s, 0 ≤ (fun j s => cnt (pre β j) s / ((N : ℝ) + 1)) j s :=
    fun j s => div_nonneg (cnt_nonneg _ _) hN.le
  have hm1 : ∀ s, (fun j s => cnt (pre β j) s / ((N : ℝ) + 1)) 0 s = 1 := fun s => by
    simp only [cnt_pre_zero, hcardR]
    exact div_self hN.ne'
  have hm2 : ∀ j s, (fun j s => cnt (pre β j) s / ((N : ℝ) + 1)) j s =
      (fun j s => cnt (pre β j) s / ((N : ℝ) + 1)) (j + 1) (Fin.snoc s false) +
        (fun j s => cnt (pre β j) s / ((N : ℝ) + 1)) (j + 1) (Fin.snoc s true) := fun j s => by
    simp only [cnt_pre_succ β j s, add_div]
  set v := gridIdx N x with hv
  have hr := rk_bounds β (j := j) v
  have hfr0 := Int.fract_nonneg (((N : ℝ) + 1) * x)
  have hfr1 := Int.fract_lt_one (((N : ℝ) + 1) * x)
  have hrN : rk β v + 1 ≤ N + 1 := by
    have := rk_lt_card β v
    simp only [Fintype.card_fin] at this
    omega
  have hval : ((rkE β v : Fin (N + 1)) : ℕ) = rk β v := rfl
  have hle := leftEnd_cnt β j (pre β j v)
  rw [hcardR] at hle
  have hτ : shuffle N (rkE β) x =
      ((rk β v : ℝ) + Int.fract (((N : ℝ) + 1) * x)) / ((N : ℝ) + 1) := by
    simp only [shuffle, ← hv, hval]
  have hrN' : (rk β v : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast hrN
  have h0 : 0 ≤ shuffle N (rkE β) x := by
    rw [hτ]
    positivity
  have h1 : shuffle N (rkE β) x < 1 := by
    rw [hτ, div_lt_one hN]
    linarith
  rw [cellOf_eq_iff hm0 hm1 hm2 h0 h1 j (pre β j v), hle, hτ]
  rw [cnt_eq_card]
  have hA : ((Finset.univ.filter fun u => flt (pre β j u) (pre β j v)).card : ℝ) ≤ rk β v := by
    exact_mod_cast hr.1
  have hB : (rk β v : ℝ) + 1 ≤
      ((Finset.univ.filter fun u => flt (pre β j u) (pre β j v)).card : ℝ) +
      ((Finset.univ.filter fun u => pre β j u = pre β j v).card : ℝ) := by
    exact_mod_cast hr.2
  constructor
  · rw [div_le_div_iff_of_pos_right hN]
    linarith
  · rw [← add_div, div_lt_div_iff_of_pos_right hN]
    linarith

end Shuffle


section Continuity

private lemma tendsto_leftEnd {A : ℕ → ∀ j, (Fin j → Bool) → ℝ} {a : ∀ j, (Fin j → Bool) → ℝ}
    (hA : ∀ j s, Tendsto (fun n => A n j s) atTop (𝓝 (a j s))) :
    ∀ j s, Tendsto (fun n => leftEnd (A n) j s) atTop (𝓝 (leftEnd a j s))
  | 0, s => by
    simp only [leftEnd]
    exact tendsto_const_nhds
  | j + 1, s => by
    simp only [leftEnd]
    refine (tendsto_leftEnd hA j _).add ?_
    by_cases h : s (Fin.last j)
    · simp only [h, ↓reduceIte]
      exact hA _ _
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact tendsto_const_nhds

private lemma eventually_cellOf_eq {A : ℕ → ∀ j, (Fin j → Bool) → ℝ}
    {a : ∀ j, (Fin j → Bool) → ℝ} (hA : ∀ j s, Tendsto (fun n => A n j s) atTop (𝓝 (a j s)))
    (hA0 : ∀ n j s, 0 ≤ A n j s) (hA1 : ∀ n s, A n 0 s = 1)
    (hA2 : ∀ n j s, A n j s = A n (j + 1) (Fin.snoc s false) + A n (j + 1) (Fin.snoc s true))
    (ha0 : ∀ j s, 0 ≤ a j s) (ha1 : ∀ s, a 0 s = 1)
    (ha2 : ∀ j s, a j s = a (j + 1) (Fin.snoc s false) + a (j + 1) (Fin.snoc s true))
    {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (j : ℕ) (hxe : ∀ s, x ≠ leftEnd a j s) :
    0 < a j (cellOf a x j) ∧ ∀ᶠ n in atTop, cellOf (A n) x j = cellOf a x j := by
  set s := cellOf a x j
  have h := (cellOf_eq_iff ha0 ha1 ha2 hx.1 hx.2 j s).1 rfl
  have h1 : leftEnd a j s < x := lt_of_le_of_ne h.1 (hxe s).symm
  refine ⟨by linarith [h.2], ?_⟩
  have e1 : ∀ᶠ n in atTop, leftEnd (A n) j s < x :=
    (tendsto_leftEnd hA j s).eventually (eventually_lt_nhds h1)
  have e2 : ∀ᶠ n in atTop, x < leftEnd (A n) j s + A n j s :=
    ((tendsto_leftEnd hA j s).add (hA j s)).eventually (eventually_gt_nhds h.2)
  filter_upwards [e1, e2] with n h1 h2
  exact (cellOf_eq_iff (hA0 n) (hA1 n) (hA2 n) hx.1 hx.2 j s).2 ⟨h1.le, h2⟩

/-- **Continuity of the step kernels in the masses.** If the masses and edge masses converge, the
step kernels of a fixed level converge in `L¹`. -/
private lemma tendsto_integral_abs_stepK_sub {A : ℕ → ∀ j, (Fin j → Bool) → ℝ}
    {E : ℕ → ∀ j, (Fin j → Bool) → (Fin j → Bool) → ℝ} {a : ∀ j, (Fin j → Bool) → ℝ}
    {e : ∀ j, (Fin j → Bool) → (Fin j → Bool) → ℝ}
    (hA : ∀ j s, Tendsto (fun n => A n j s) atTop (𝓝 (a j s)))
    (hE : ∀ j s s', Tendsto (fun n => E n j s s') atTop (𝓝 (e j s s')))
    (hA0 : ∀ n j s, 0 ≤ A n j s) (hA1 : ∀ n s, A n 0 s = 1)
    (hA2 : ∀ n j s, A n j s = A n (j + 1) (Fin.snoc s false) + A n (j + 1) (Fin.snoc s true))
    (hEle : ∀ n j s s', 0 ≤ E n j s s' ∧ E n j s s' ≤ A n j s * A n j s')
    (ha0 : ∀ j s, 0 ≤ a j s) (ha1 : ∀ s, a 0 s = 1)
    (ha2 : ∀ j s, a j s = a (j + 1) (Fin.snoc s false) + a (j + 1) (Fin.snoc s true))
    (hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s') (j : ℕ) :
    Tendsto (fun n => ∫ p, |stepK (A n) (E n) j p - stepK a e j p| ∂(unitI.prod unitI)) atTop
      (𝓝 0) := by
  set G : Set ℝ := {x | x ∈ Ico (0 : ℝ) 1 ∧ ∀ s, x ≠ leftEnd a j s} with hGdef
  have hG : ∀ᵐ x ∂unitI, x ∈ G := by
    have h1 : ∀ᵐ x ∂unitI, x ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
    have hc : (Set.range (leftEnd a j) ∪ {1}).Countable :=
      (Set.countable_range _).union (Set.countable_singleton _)
    have h2 : ∀ᵐ x ∂unitI, x ∉ Set.range (leftEnd a j) ∪ {1} :=
      ae_restrict_of_ae (hc.ae_notMem volume)
    filter_upwards [h1, h2] with x hx1 hx2
    simp only [mem_union, mem_range, mem_singleton_iff, not_or, not_exists] at hx2
    exact ⟨⟨hx1.1, lt_of_le_of_ne hx1.2 hx2.2⟩, fun s h => hx2.1 s h.symm⟩
  have hGG : ∀ᵐ p ∂(unitI.prod unitI), p.1 ∈ G ∧ p.2 ∈ G := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hG,
      Measure.quasiMeasurePreserving_snd.ae hG] with p h1 h2
    exact ⟨h1, h2⟩
  have := tendsto_integral_of_dominated_convergence (μ := unitI.prod unitI) (fun _ => (1 : ℝ))
    (F := fun n p => |stepK (A n) (E n) j p - stepK a e j p|) (f := fun _ => 0)
    (fun n => (continuous_abs.measurable.comp
      ((measurable_stepK (A n) (E n) j).sub (measurable_stepK a e j))).aestronglyMeasurable)
    (integrable_const 1)
    (fun n => ae_of_all _ fun p => by
      have h1 := stepK_mem (hEle n) j p
      have h2 := stepK_mem hle j p
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
    (by
      filter_upwards [hGG] with p hp
      obtain ⟨hpos1, ev1⟩ := eventually_cellOf_eq hA hA0 hA1 hA2 ha0 ha1 ha2 hp.1.1 j hp.1.2
      obtain ⟨hpos2, ev2⟩ := eventually_cellOf_eq hA hA0 hA1 hA2 ha0 ha1 ha2 hp.2.1 j hp.2.2
      have hc : Tendsto (fun n => stepD (A n) (E n) j (cellOf a p.1 j) (cellOf a p.2 j)) atTop
          (𝓝 (stepK a e j p)) := by
        simp only [stepD, stepK, cellPair]
        exact (hE j _ _).div ((hA j _).mul (hA j _)) (mul_pos hpos1 hpos2).ne'
      have hlim : Tendsto (fun n => stepK (A n) (E n) j p) atTop (𝓝 (stepK a e j p)) := by
        refine Tendsto.congr' ?_ hc
        filter_upwards [ev1, ev2] with n h1 h2
        simp only [stepK, cellPair, h1, h2]
      simpa using (hlim.sub_const (stepK a e j p)).abs)
  simpa using this

end Continuity

section Estimate

private lemma abs_setIntegral_le_integral_abs {f : ℝ × ℝ → ℝ}
    (hf : Integrable f (unitI.prod unitI)) (q : CutPair) :
    |∫ z in q.1.1 ×ˢ q.1.2, f z| ≤ ∫ p, |f p| ∂(unitI.prod unitI) := by
  rw [unitI_prod_eq] at hf ⊢
  calc |∫ z in q.1.1 ×ˢ q.1.2, f z| ≤ ∫ z in q.1.1 ×ˢ q.1.2, |f z| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z in Icc (0 : ℝ) 1 ×ˢ Icc 0 1, |f z| :=
        setIntegral_mono_set hf.abs (ae_of_all _ fun _ => abs_nonneg _)
          (Eventually.of_forall fun z hz => prod_mono q.2.2.2.1 q.2.2.2.2 hz)

private lemma integrableOn_cutPair {f : ℝ × ℝ → ℝ} (hf : Integrable f (unitI.prod unitI))
    (q : CutPair) : IntegrableOn f (q.1.1 ×ˢ q.1.2) := by
  rw [unitI_prod_eq] at hf
  exact IntegrableOn.mono_set hf (prod_mono q.2.2.2.1 q.2.2.2.2)

/-- **The cut distance estimate.** If the partition average `P` of a grid approximation `w` of `W`
is carried by a measure-preserving rearrangement `τ` to a kernel `K`, then `δ_□(W, W')` is at most
the `L¹` error of the approximation, plus the cut norm of `w - P`, plus the `L¹` distance from `K`
to `W'`. -/
private lemma cutDistance_le {W W' : ℝ → ℝ → ℝ} (hW : IsGraphon W) (hW' : IsGraphon W') {N : ℕ}
    (w P : Sym2 (Fin (N + 1)) → ℝ) (hw : ∀ z, w z ∈ Icc (0 : ℝ) 1)
    (hP : ∀ z, P z ∈ Icc (0 : ℝ) 1) {K : ℝ × ℝ → ℝ} (hK : Measurable K)
    (hK01 : ∀ p, K p ∈ Icc (0 : ℝ) 1) {τ : ℝ → ℝ} (hτ : MeasurePreserving τ unitI unitI)
    (hPK : ∀ x y, P s(gridIdx N x, gridIdx N y) = K (τ x, τ y)) :
    cutDistance W W' ≤ ∫ p, |W p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2)| ∂(unitI.prod unitI) +
      cutNorm (w - P) + ∫ p, |K p - W' p.1 p.2| ∂(unitI.prod unitI) := by
  have hne : Nonempty CutPair :=
    ⟨⟨(∅, ∅), MeasurableSet.empty, MeasurableSet.empty, empty_subset _, empty_subset _⟩⟩
  have hnn : ∀ f : ℝ → ℝ → ℝ, 0 ≤ graphonCutNorm f := fun f =>
    Real.iSup_nonneg fun _ => abs_nonneg _
  let φ₀ : UnitIntervalMP := ⟨id, MeasurePreserving.id _⟩
  let φ₁ : UnitIntervalMP := ⟨τ, hτ⟩
  refine (ciInf_le ⟨0, by rintro _ ⟨p, rfl⟩; exact hnn _⟩ (φ₀, φ₁)).trans ?_
  refine ciSup_le fun q => ?_
  have hg : Measurable fun p : ℝ × ℝ => (gridIdx N p.1, gridIdx N p.2) :=
    ((measurable_gridIdx N).comp measurable_fst).prodMk ((measurable_gridIdx N).comp measurable_snd)
  have hττ : MeasurePreserving (Prod.map τ τ) (unitI.prod unitI) (unitI.prod unitI) := hτ.prod hτ
  set f1 : ℝ × ℝ → ℝ := fun p => W p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2) with hf1
  set f2 : ℝ × ℝ → ℝ := fun p => (w - P) s(gridIdx N p.1, gridIdx N p.2) with hf2
  set f3 : ℝ × ℝ → ℝ := fun p => K (τ p.1, τ p.2) - W' (τ p.1) (τ p.2) with hf3
  have m1 : Measurable f1 := hW.1.sub
    ((measurable_of_finite fun ij : Fin (N + 1) × Fin (N + 1) => w s(ij.1, ij.2)).comp hg)
  have m2 : Measurable f2 :=
    (measurable_of_finite fun ij : Fin (N + 1) × Fin (N + 1) => (w - P) s(ij.1, ij.2)).comp hg
  have m3 : Measurable f3 :=
    (hK.comp hττ.measurable).sub (hW'.1.comp hττ.measurable)
  have b1 : ∀ p, |f1 p| ≤ 1 := fun p => by
    have h1 := hW.2.2 p.1 p.2
    have h2 := hw s(gridIdx N p.1, gridIdx N p.2)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have b2 : ∀ p, |f2 p| ≤ 1 := fun p => by
    have h1 := hw s(gridIdx N p.1, gridIdx N p.2)
    have h2 := hP s(gridIdx N p.1, gridIdx N p.2)
    simp only [hf2, Pi.sub_apply]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have b3 : ∀ p, |f3 p| ≤ 1 := fun p => by
    have h1 := hK01 (τ p.1, τ p.2)
    have h2 := hW'.2.2 (τ p.1) (τ p.2)
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have i1 := integrable_of_abs_le m1 b1
  have i2 := integrable_of_abs_le m2 b2
  have i3 := integrable_of_abs_le m3 b3
  have hsplit : (fun z : ℝ × ℝ => W (φ₀.1 z.1) (φ₀.1 z.2) - W' (φ₁.1 z.1) (φ₁.1 z.2)) =
      fun z => f1 z + f2 z + f3 z := by
    funext z
    simp only [φ₀, φ₁, id, hf1, hf2, hf3, Pi.sub_apply, ← hPK]
    ring
  change |∫ z in q.1.1 ×ˢ q.1.2, W (φ₀.1 z.1) (φ₀.1 z.2) - W' (φ₁.1 z.1) (φ₁.1 z.2)| ≤ _
  rw [hsplit, integral_add (f := fun z => f1 z + f2 z) (g := f3)
    ((integrableOn_cutPair i1 q).add (integrableOn_cutPair i2 q)) (integrableOn_cutPair i3 q),
    integral_add (f := f1) (g := f2) (integrableOn_cutPair i1 q) (integrableOn_cutPair i2 q)]
  have c1 := abs_setIntegral_le_integral_abs i1 q
  have c2 := abs_setIntegral_grid_le (w - P) q
  have c3 := abs_setIntegral_le_integral_abs i3 q
  have e3 : ∫ p, |K p - W' p.1 p.2| ∂(unitI.prod unitI) = ∫ p, |f3 p| ∂(unitI.prod unitI) := by
    conv_lhs => rw [← hττ.map_eq]
    exact integral_map hττ.measurable.aemeasurable
      ((continuous_abs.measurable.comp (hK.sub hW'.1)).aestronglyMeasurable)
  set x1 := ∫ z in q.1.1 ×ˢ q.1.2, f1 z
  set x2 := ∫ z in q.1.1 ×ˢ q.1.2, f2 z
  set x3 := ∫ z in q.1.1 ×ˢ q.1.2, f3 z
  rw [e3]
  rw [abs_le]
  constructor
  · linarith [neg_abs_le x1, neg_abs_le x2, neg_abs_le x3]
  · linarith [le_abs_self x1, le_abs_self x2, le_abs_self x3]

end Estimate

/-- **Compactness, in sequential form.** -/
private lemma exists_subseq_tendsto_cutDistance_aux (W : ℕ → ℝ → ℝ → ℝ)
    (hW : ∀ n, IsGraphon (W n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W' : ℝ → ℝ → ℝ, IsGraphon W' ∧
      Tendsto (fun n => cutDistance (W (φ n)) W') atTop (𝓝 0) := by
  -- grid approximations and their nested weakly regular bit labellings
  have hgrid : ∀ n : ℕ, ∃ (N : ℕ) (w : Sym2 (Fin (N + 1)) → ℝ), (∀ z, w z ∈ Icc (0 : ℝ) 1) ∧
      ∫ p, |W n p.1 p.2 - w s(gridIdx N p.1, gridIdx N p.2)| ∂(unitI.prod unitI) ≤
        1 / ((n : ℝ) + 1) :=
    fun n => exists_grid_approx (hW n) (by positivity)
  choose N w hw01 hwapprox using hgrid
  have hcard : ∀ n, 0 < Fintype.card (Fin (N n + 1)) := fun n => by simp
  choose β hβ using fun n => exists_bits (hcard n) (w n) (hw01 n)
  -- masses and edge masses of the cells
  set A : ℕ → ∀ j, (Fin j → Bool) → ℝ := fun n j s => cnt (pre (β n) j) s / ((N n : ℝ) + 1)
    with hA_def
  set E : ℕ → ∀ j, (Fin j → Bool) → (Fin j → Bool) → ℝ := fun n j s s' =>
    esum (pre (β n) j) (w n) s s' / ((N n : ℝ) + 1) ^ 2 with hE_def
  have hNpos : ∀ n, (0 : ℝ) < (N n : ℝ) + 1 := fun n => by positivity
  have hcardR : ∀ n, (Fintype.card (Fin (N n + 1)) : ℝ) = (N n : ℝ) + 1 := fun n => by simp
  have hA01 : ∀ n j s, A n j s ∈ Icc (0 : ℝ) 1 := fun n j s => by
    refine ⟨div_nonneg (cnt_nonneg _ _) (hNpos n).le, (div_le_one (hNpos n)).2 ?_⟩
    have := cnt_le_card (pre (β n) j) s
    rw [hcardR] at this
    exact this
  have hEle : ∀ n j s s', 0 ≤ E n j s s' ∧ E n j s s' ≤ A n j s * A n j s' := fun n j s s' => by
    refine ⟨div_nonneg (esum_nonneg _ (fun z => (hw01 n z).1) _ _) (by positivity), ?_⟩
    have h := esum_le (pre (β n) j) (fun z => (hw01 n z).2) s s'
    simp only [hA_def, hE_def]
    rw [div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right h (by positivity)
  have hA0n : ∀ n j s, 0 ≤ A n j s := fun n j s => (hA01 n j s).1
  have hA1n : ∀ n s, A n 0 s = 1 := fun n s => by
    simp only [hA_def, cnt_pre_zero, hcardR]
    exact div_self (hNpos n).ne'
  have hA2n : ∀ n j s, A n j s = A n (j + 1) (Fin.snoc s false) + A n (j + 1) (Fin.snoc s true) :=
    fun n j s => by simp only [hA_def, cnt_pre_succ (β n) j s, add_div]
  -- a subsequence along which all masses and edge masses converge
  obtain ⟨ψ, hψ, a, e, hAa, hEe⟩ : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ (a : ∀ j, (Fin j → Bool) → ℝ) (e : ∀ j, (Fin j → Bool) → (Fin j → Bool) → ℝ),
        (∀ j s, Tendsto (fun n => A (ψ n) j s) atTop (𝓝 (a j s))) ∧
        (∀ j s s', Tendsto (fun n => E (ψ n) j s s') atTop (𝓝 (e j s s'))) := by
    let X : ℕ → (Bool × Σ j : ℕ, (Fin j → Bool) × (Fin j → Bool)) → ℝ := fun n i =>
      if i.1 then A n i.2.1 i.2.2.1 else E n i.2.1 i.2.2.1 i.2.2.2
    have hX : ∀ n, X n ∈ Set.univ.pi fun _ => Icc (0 : ℝ) 1 := by
      intro n i _
      by_cases h : i.1
      · simp only [X, h, ↓reduceIte]
        exact hA01 n _ _
      · simp only [X, h, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨h0, h1⟩ := hEle n i.2.1 i.2.2.1 i.2.2.2
        have hx := hA01 n i.2.1 i.2.2.1
        have hy := hA01 n i.2.1 i.2.2.2
        exact ⟨h0, h1.trans ((mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans (one_mul 1).le)⟩
    obtain ⟨x, -, ψ, hψ, hlim⟩ := (isCompact_univ_pi fun _ => isCompact_Icc).tendsto_subseq hX
    have hcoord := tendsto_pi_nhds.1 hlim
    exact ⟨ψ, hψ, fun j s => x (true, ⟨j, s, s⟩), fun j s s' => x (false, ⟨j, s, s'⟩),
      fun j s => hcoord (true, ⟨j, s, s⟩), fun j s s' => hcoord (false, ⟨j, s, s'⟩)⟩
  -- the limits form a mass system with additive edge masses
  have ha0 : ∀ j s, 0 ≤ a j s := fun j s => ge_of_tendsto' (hAa j s) fun n => (hA01 _ j s).1
  have ha1 : ∀ s, a 0 s = 1 := fun s => by
    refine tendsto_nhds_unique (hAa 0 s) ?_
    simp only [hA1n]
    exact tendsto_const_nhds
  have ha2 : ∀ j s, a j s = a (j + 1) (Fin.snoc s false) + a (j + 1) (Fin.snoc s true) := by
    intro j s
    refine tendsto_nhds_unique (hAa j s) ?_
    have : ∀ n, A (ψ n) j s = A (ψ n) (j + 1) (Fin.snoc s false) +
        A (ψ n) (j + 1) (Fin.snoc s true) := fun n => hA2n (ψ n) j s
    simp only [this]
    exact (hAa _ _).add (hAa _ _)
  have hle : ∀ j s s', 0 ≤ e j s s' ∧ e j s s' ≤ a j s * a j s' := fun j s s' =>
    ⟨ge_of_tendsto' (hEe j s s') fun n => (hEle _ j s s').1,
      le_of_tendsto_of_tendsto' (hEe j s s') ((hAa j s).mul (hAa j s'))
        fun n => (hEle _ j s s').2⟩
  have hsymm : ∀ j s s', e j s s' = e j s' s := fun j s s' => by
    refine tendsto_nhds_unique (hEe j s s') ?_
    have : ∀ n, E (ψ n) j s s' = E (ψ n) j s' s := fun n => by
      simp only [hE_def, esum_comm]
    simp only [this]
    exact hEe j s' s
  have hres : ∀ i j (h : i ≤ j) (r : (Fin i → Bool) × (Fin i → Bool)), e i r.1 r.2 =
      ∑ q ∈ Finset.univ.filter (fun q : (Fin j → Bool) × (Fin j → Bool) =>
        (res h q.1, res h q.2) = r), e j q.1 q.2 := by
    intro i j h r
    refine tendsto_nhds_unique (hEe i r.1 r.2) ?_
    have : ∀ n, E (ψ n) i r.1 r.2 = ∑ q ∈ Finset.univ.filter
        (fun q : (Fin j → Bool) × (Fin j → Bool) => (res h q.1, res h q.2) = r),
          E (ψ n) j q.1 q.2 := fun n => by
      simp only [hE_def]
      rw [← Finset.sum_div, ← res_comp_pre (β (ψ n)) h, esum_comp, Prod.mk.eta]
    simp only [this]
    exact tendsto_finsetSum _ fun q _ => hEe j q.1 q.2
  have hcell := unitI_cellOf ha0 ha1 ha2
  -- the limit graphon
  set W' : ℝ → ℝ → ℝ := fun x y => limK a e (x, y) with hW'_def
  have hW' : IsGraphon W' :=
    ⟨measurable_limK a e, fun x y => limK_swap hsymm x y, fun x y => limK_mem a e (x, y)⟩
  refine ⟨ψ, hψ, W', hW', ?_⟩
  -- the estimate for a single graphon and a single level
  have hbound : ∀ n k₀ : ℕ, cutDistance (W n) W' ≤ 1 / ((n : ℝ) + 1) + 1 / ((k₀ : ℝ) + 1) +
      ∫ p, |stepK (A n) (E n) (bitLevel (k₀ + 1)) p - limK a e p| ∂(unitI.prod unitI) := by
    intro n k₀
    set j := bitLevel (k₀ + 1) with hj
    set P := partitionAverage (labelPartition (pre (β n) j)) (w n) with hP
    have hPK : ∀ x y, P s(gridIdx (N n) x, gridIdx (N n) y) =
        stepK (A n) (E n) j (shuffle (N n) (rkE (β n)) x, shuffle (N n) (rkE (β n)) y) := by
      intro x y
      simp only [stepK, cellPair, stepD]
      rw [cellOf_shuffle, cellOf_shuffle, hP, partitionAverage_labelPartition]
      simp only [hA_def, hE_def]
      have hN0 : (N n : ℝ) + 1 ≠ 0 := (hNpos n).ne'
      rw [div_mul_div_comm, ← sq, div_div_div_cancel_right₀ (pow_ne_zero 2 hN0)]
    have h := cutDistance_le (hW n) hW' (w n) P (hw01 n)
      (fun z => partitionAverage_mem _ (hw01 n) z)
      (measurable_stepK (A n) (E n) j) (stepK_mem (hEle n) j)
      (measurePreserving_shuffle (N n) (rkE (β n))) hPK
    have h2 := hβ n k₀
    have h3 := hwapprox n
    have hWW : ∫ p, |stepK (A n) (E n) j p - W' p.1 p.2| ∂(unitI.prod unitI) =
        ∫ p, |stepK (A n) (E n) j p - limK a e p| ∂(unitI.prod unitI) := rfl
    linarith
  -- let the level, then the index, tend to infinity
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  have hlev : Tendsto (fun k₀ : ℕ => ∫ p, |stepK a e (bitLevel (k₀ + 1)) p - limK a e p|
      ∂(unitI.prod unitI)) atTop (𝓝 0) :=
    (tendsto_integral_abs_sub hcell hres hle).comp
      (bitLevel_strictMono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨k₀, hk1, hk2⟩ := ((hlev.eventually (eventually_lt_nhds hδ)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hδ))).exists
  set j := bitLevel (k₀ + 1) with hj
  have hcont := tendsto_integral_abs_stepK_sub (A := fun n => A (ψ n)) (E := fun n => E (ψ n))
    hAa hEe (fun n => hA0n (ψ n)) (fun n => hA1n (ψ n)) (fun n => hA2n (ψ n))
    (fun n => hEle (ψ n)) ha0 ha1 ha2 hle j
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hcont.eventually (eventually_lt_nhds hδ)).and
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (eventually_lt_nhds hδ)))
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨hn1, hn2⟩ := hM n hn
  have hψn : 1 / ((ψ n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (hψ.id_le n) 1)
  have hb := hbound (ψ n) k₀
  have m1 : Measurable fun p => |stepK (A (ψ n)) (E (ψ n)) j p - stepK a e j p| :=
    continuous_abs.measurable.comp ((measurable_stepK _ _ j).sub (measurable_stepK a e j))
  have m2 : Measurable fun p => |stepK a e j p - limK a e p| :=
    continuous_abs.measurable.comp ((measurable_stepK a e j).sub (measurable_limK a e))
  have m0 : Measurable fun p => |stepK (A (ψ n)) (E (ψ n)) j p - limK a e p| :=
    continuous_abs.measurable.comp ((measurable_stepK _ _ j).sub (measurable_limK a e))
  have bnd : ∀ {f g : ℝ × ℝ → ℝ}, (∀ p, f p ∈ Icc (0 : ℝ) 1) → (∀ p, g p ∈ Icc (0 : ℝ) 1) →
      ∀ p, |(fun p => |f p - g p|) p| ≤ 1 := fun hf hg p => by
    have h1 := hf p
    have h2 := hg p
    rw [abs_abs, abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have i1 := integrable_of_abs_le m1 (bnd (stepK_mem (hEle (ψ n)) j) (stepK_mem hle j))
  have i2 := integrable_of_abs_le m2 (bnd (stepK_mem hle j) (limK_mem a e))
  have i0 := integrable_of_abs_le m0 (bnd (stepK_mem (hEle (ψ n)) j) (limK_mem a e))
  have htri : ∫ p, |stepK (A (ψ n)) (E (ψ n)) j p - limK a e p| ∂(unitI.prod unitI) ≤
      ∫ p, |stepK (A (ψ n)) (E (ψ n)) j p - stepK a e j p| ∂(unitI.prod unitI) +
        ∫ p, |stepK a e j p - limK a e p| ∂(unitI.prod unitI) := by
    rw [← integral_add i1 i2]
    exact integral_mono i0 (i1.add i2) fun p => abs_sub_le _ _ _
  have hnn : 0 ≤ cutDistance (W (ψ n)) W' :=
    Real.iInf_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end Helpers

/-- **Compactness of the graphon space.** Every sequence of graphons has a subsequence converging
in the cut distance to a graphon: after identifying graphons at cut distance `0`, the space of
`[0, 1]`-valued graphons with `δ_□` is compact (Lovász and Szegedy, *Szemerédi's lemma for the
analyst*, Geom. Funct. Anal. 17 (2007), as quoted in Borgs–Chayes–Lovász–Sós–Vesztergombi,
*Convergent sequences of dense graphs I* (2008), Proposition 3.6 with `I = [0, 1]`; stated here
in sequential form). -/
public theorem exists_subseq_tendsto_cutDistance (W : ℕ → ℝ → ℝ → ℝ)
    (hW : ∀ n, IsGraphon (W n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W' : ℝ → ℝ → ℝ, IsGraphon W' ∧
      Tendsto (fun n => cutDistance (W (φ n)) W') atTop (𝓝 0)
    := exists_subseq_tendsto_cutDistance_aux W hW

end MathlibExt.Combinatorics.SimpleGraph.GraphLimitsWanted
