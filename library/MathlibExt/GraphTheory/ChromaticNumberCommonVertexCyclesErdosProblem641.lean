/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Set.Card.Arithmetic
import MathlibExt.Combinatorics.BinomialPowerBounds

/-!
# Edge-disjoint cycles on a common vertex set (Erdős Problem 641)

Erdős and Hajnal asked whether there is a function `f` such that, for all `k ≥ 1`, every finite
graph with chromatic number at least `f(k)` has `k` edge-disjoint cycles on the same set of
vertices. The answer is no.

Cycles are closed walks with `Walk.IsCycle`; `k` cycles are on the same vertex set when their
supports coincide, and edge-disjoint when no edge lies on two of them. Graphs are on `Fin n`;
`chromaticNumber` is Mathlib's (in `ℕ∞`). Compared with the formal-conjectures statement
`ErdosProblems/641.lean` (equivalent; formal-conjectures encodes the cycles as an embedded union of
connected `2`-regular graphs; no code imported).

Source: T. F. Bloom, Erdős Problems, Problem #641, https://www.erdosproblems.com/641 (status
DISPROVED). UnsolvedMath record UM-30006964 (`EP-641`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

namespace MathlibExt.GraphTheory.ChromaticNumberCommonVertexCyclesErdosProblem641Wanted

@[expose] public section

/-- `G` has `k` pairwise edge-disjoint cycles all with the same vertex set `S`. -/
def HasEdgeDisjointCyclesOnCommonVertices {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (S : Set V) (v : Fin k → V) (w : ∀ i, G.Walk (v i) (v i)),
    (∀ i, (w i).IsCycle ∧ {x | x ∈ (w i).support} = S) ∧
      ∀ i j, i ≠ j → ∀ e ∈ (w i).edges, e ∉ (w j).edges

/-- Erdős Problem 641 (Erdős and Hajnal): there is `f` such that for every `k ≥ 1` every finite
graph with chromatic number at least `f(k)` has `k` edge-disjoint cycles on the same vertex
set. -/
def chromaticForcesCommonVertexCycles : Prop :=
  ∃ f : ℕ → ℕ, ∀ k : ℕ, 1 ≤ k → ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (f k : ℕ∞) ≤ G.chromaticNumber → HasEdgeDisjointCyclesOnCommonVertices G k

end

open Finset

variable {m : ℕ} {n : Fin m → ℕ}

/-- The vertices come in `m` levels: level `i` has `n i` of them. -/
private abbrev Vert (n : Fin m → ℕ) : Type := Σ i, Fin (n i)

/-- A choice of one vertex in each level for every vertex. -/
private abbrev Choice (n : Fin m → ℕ) : Type := ∀ p : Vert n × Fin m, Fin (n p.2)

/-- The graph in which every vertex is joined to its chosen vertex in each later level. -/
private def choiceGraph (f : Choice n) : SimpleGraph (Vert n) where
  Adj x y := (x.1 < y.1 ∧ f (x, y.1) = y.2) ∨ (y.1 < x.1 ∧ f (y, x.1) = x.2)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by simp at h⟩

/-- For every level `i` and nonempty set `A` of vertices with `#A * K ≤ n i ^ 2`, fewer than
`2 * #A` of the choices that the vertices of `A` make in the levels up to `i` lie in `A`. -/
private def IsSparse (K : ℕ) (f : Choice n) : Prop :=
  ∀ (i : Fin m) (A : Finset (Vert n)), A.Nonempty → #A * K ≤ n i ^ 2 →
    #{p ∈ A ×ˢ Iic i | (⟨p.2, f p⟩ : Vert n) ∈ A} < 2 * #A

/-- If `B p` contains at most the proportion `r p` of `Y p` for every `p ∈ E`, then at most the
proportion `∏ p ∈ E, r p` of all functions have their values at `E` in these sets. -/
private theorem card_filter_forall_mem_le {P : Type*} [Fintype P] [DecidableEq P]
    {Y : P → Type*} [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)] (E : Finset P)
    (B : ∀ p, Finset (Y p)) (r : P → ℝ)
    (hr : ∀ p ∈ E, (#(B p) : ℝ) ≤ r p * Fintype.card (Y p)) :
    (#{f : ∀ p, Y p | ∀ p ∈ E, f p ∈ B p} : ℝ) ≤ (∏ p ∈ E, r p) * Fintype.card (∀ p, Y p) := by
  have h : ({f : ∀ p, Y p | ∀ p ∈ E, f p ∈ B p} : Finset _) =
      Fintype.piFinset fun p => if p ∈ E then B p else univ := by
    ext f
    simp only [mem_filter_univ, Fintype.mem_piFinset]
    exact forall_congr' fun p => by by_cases hp : p ∈ E <;> simp [hp]
  rw [h, Fintype.card_piFinset, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, ← univ_inter E,
    ← prod_ite_mem, ← prod_mul_distrib, univ_inter]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun p _ => ?_
  by_cases hp : p ∈ E <;> simp [hp, hr p]

/-! ### Sparse choices -/

/-- Few choices send all the pairs in `E` into `A`. -/
private theorem card_filter_mem_le (hn : ∀ i, 0 < n i) (hanti : Antitone n) (i : Fin m)
    (A : Finset (Vert n)) (E : Finset (Vert n × Fin m)) (hE : ∀ p ∈ E, p.2 ≤ i) :
    (#{f : Choice n | ∀ p ∈ E, (⟨p.2, f p⟩ : Vert n) ∈ A} : ℝ) ≤
      ((#A : ℝ) / n i) ^ #E * Fintype.card (Choice n) := by
  have hi : (0 : ℝ) < n i := Nat.cast_pos.mpr (hn i)
  have h := card_filter_forall_mem_le E (fun p => {y | (⟨p.2, y⟩ : Vert n) ∈ A})
    (fun _ => (#A : ℝ) / n i) fun p hp => ?_
  · simpa only [mem_filter_univ, prod_const] using h
  · have h1 : #({y | (⟨p.2, y⟩ : Vert n) ∈ A} : Finset (Fin (n p.2))) ≤ #A :=
      card_le_card_of_injOn (fun y => ⟨p.2, y⟩) (fun y hy => by simpa using hy)
        fun y _ y' _ hyy => by simpa using hyy
    calc _ ≤ (#A : ℝ) := Nat.cast_le.mpr h1
      _ = #A / n i * n i := (div_mul_cancel₀ _ hi.ne').symm
      _ ≤ #A / n i * Fintype.card (Fin (n p.2)) := by
        rw [Fintype.card_fin]
        gcongr
        exact hanti (hE p hp)

/-- The bound for the sets with `a` vertices in the count of choices that are not sparse. -/
private theorem choose_mul_pow_le {N a s : ℕ} (hm : 0 < m) (ha : 0 < a) (haN : a ≤ N) (hs : 0 < s)
    (h : a * (48 * m * 2 ^ m * N) ≤ s ^ 2) :
    (N.choose a : ℝ) * (2 ^ m * ((a : ℝ) / s) ^ 2) ^ a ≤ 1 / (8 * m) * (1 / 2) ^ a := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have h' : (a : ℝ) * (48 * m * 2 ^ m * N) ≤ s ^ 2 := by exact_mod_cast h
  have hx : Real.exp 1 * N / a * (2 ^ m * ((a : ℝ) / s) ^ 2) ≤ 1 / (16 * m) := by
    calc Real.exp 1 * N / a * (2 ^ m * ((a : ℝ) / s) ^ 2)
        = Real.exp 1 * (N * 2 ^ m * a) / (s : ℝ) ^ 2 := by field_simp
      _ ≤ 3 * (N * 2 ^ m * a) / (s : ℝ) ^ 2 := by
          gcongr
          exact Real.exp_one_lt_three.le
      _ ≤ 1 / (16 * m : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
  calc (N.choose a : ℝ) * (2 ^ m * ((a : ℝ) / s) ^ 2) ^ a
      ≤ (Real.exp 1 * N / a) ^ a * (2 ^ m * ((a : ℝ) / s) ^ 2) ^ a := by
        gcongr
        exact Nat.choose_le_exp_mul_div_pow ha haN
    _ = (Real.exp 1 * N / a * (2 ^ m * ((a : ℝ) / s) ^ 2)) ^ a := (mul_pow _ _ _).symm
    _ ≤ (1 / (16 * m)) ^ a := by gcongr
    _ = 1 / (16 * m) * (1 / (16 * m)) ^ (a - 1) := (mul_pow_sub_one ha.ne' _).symm
    _ ≤ 1 / (16 * m) * (1 / 2) ^ (a - 1) := by
        gcongr
        linarith
    _ = 1 / (8 * m) * (1 / 2) ^ a := by
        rw [← mul_pow_sub_one ha.ne' (1 / 2 : ℝ)]
        field_simp
        norm_num

/-- At most a quarter of the choices are not sparse. -/
private theorem card_not_isSparse_le (hn : ∀ i, 0 < n i) (hanti : Antitone n) :
    (Nat.card {f : Choice n // ¬ IsSparse (48 * m * 2 ^ m * Fintype.card (Vert n)) f} : ℝ) ≤
      1 / 4 * Fintype.card (Choice n) := by
  classical
  set N := Fintype.card (Vert n)
  set K := 48 * m * 2 ^ m * N
  let T (i : Fin m) : Finset (Finset (Vert n)) := {A | A.Nonempty ∧ #A * K ≤ n i ^ 2}
  let F (i : Fin m) (A : Finset (Vert n)) : Finset (Finset (Vert n × Fin m)) :=
    (A ×ˢ Iic i).powersetCard (2 * #A)
  let Ev (A : Finset (Vert n)) (E : Finset (Vert n × Fin m)) : Finset (Choice n) :=
    {f | ∀ p ∈ E, (⟨p.2, f p⟩ : Vert n) ∈ A}
  have hsub : ({f : Choice n | ¬ IsSparse K f} : Finset _) ⊆
      univ.biUnion fun i => (T i).biUnion fun A => (F i A).biUnion fun E => Ev A E := by
    intro f hf
    simp only [mem_filter_univ, IsSparse, not_forall, not_lt] at hf
    obtain ⟨i, A, hA, hAK, hcard⟩ := hf
    obtain ⟨E, hE, hEc⟩ := exists_subset_card_eq hcard
    simp only [mem_biUnion, mem_univ, true_and]
    exact ⟨i, A, by simp [T, hA, hAK], E,
      mem_powersetCard.mpr ⟨hE.trans (filter_subset _ _), hEc⟩,
      (mem_filter_univ _).mpr fun p hp => (mem_filter.mp (hE hp)).2⟩
  have hF (i : Fin m) (A : Finset (Vert n)) : ∑ E ∈ F i A, (#(Ev A E) : ℝ) ≤
      (2 ^ m * ((#A : ℝ) / n i) ^ 2) ^ #A * Fintype.card (Choice n) := by
    have hc : #(F i A) ≤ 2 ^ (m * #A) := by
      rw [card_powersetCard, card_product, Fin.card_Iic, mul_comm m]
      exact (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ i.isLt))
    calc ∑ E ∈ F i A, (#(Ev A E) : ℝ)
        ≤ ∑ E ∈ F i A, ((#A : ℝ) / n i) ^ (2 * #A) * Fintype.card (Choice n) := by
          refine sum_le_sum fun E hE => ?_
          obtain ⟨hE, hEc⟩ := mem_powersetCard.mp hE
          rw [← hEc]
          exact card_filter_mem_le hn hanti i A E fun p hp =>
            mem_Iic.mp (mem_product.mp (hE hp)).2
      _ = #(F i A) * (((#A : ℝ) / n i) ^ (2 * #A) * Fintype.card (Choice n)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ (m * #A) * (((#A : ℝ) / n i) ^ (2 * #A) * Fintype.card (Choice n)) := by
          gcongr
          exact_mod_cast hc
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc]
  have hT (i : Fin m) : ∑ A ∈ T i, (2 ^ m * ((#A : ℝ) / n i) ^ 2) ^ #A ≤ (1 / (4 * m) : ℝ) := by
    let g (a : ℕ) : ℝ := if 0 < a ∧ a * K ≤ n i ^ 2 then (2 ^ m * ((a : ℝ) / n i) ^ 2) ^ a else 0
    calc ∑ A ∈ T i, (2 ^ m * ((#A : ℝ) / n i) ^ 2) ^ #A = ∑ A ∈ T i, g #A :=
          sum_congr rfl fun A hA => by
            simp only [T, mem_filter_univ] at hA
            simp [g, card_pos.mpr hA.1, hA.2]
      _ ≤ ∑ A ∈ (univ : Finset (Vert n)).powerset, g #A :=
          sum_le_sum_of_subset_of_nonneg (fun A _ => by simp) fun A _ _ => by
            simp only [g]; split_ifs <;> positivity
      _ = ∑ a ∈ range (N + 1), (N.choose a : ℝ) * g a := by
          rw [sum_powerset_apply_card, card_univ]
          simp only [nsmul_eq_mul]
          rfl
      _ ≤ ∑ a ∈ range (N + 1), 1 / (8 * m) * (1 / 2 : ℝ) ^ a := by
          refine sum_le_sum fun a ha => ?_
          simp only [g]
          split_ifs with h
          · exact choose_mul_pow_le i.pos h.1 (mem_range_succ_iff.mp ha) (hn i) h.2
          · rw [mul_zero]; positivity
      _ ≤ 1 / (8 * m) * 2 := by
          rw [← mul_sum]
          gcongr
          exact sum_geometric_two_le _
      _ = 1 / (4 * m) := by field_simp; norm_num
  calc (Nat.card {f : Choice n // ¬ IsSparse K f} : ℝ)
      ≤ ∑ i, ∑ A ∈ T i, ∑ E ∈ F i A, (#(Ev A E) : ℝ) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact_mod_cast (card_le_card hsub).trans <| card_biUnion_le.trans <| sum_le_sum fun i _ =>
          card_biUnion_le.trans <| sum_le_sum fun A _ => card_biUnion_le
    _ ≤ ∑ i : Fin m, 1 / (4 * m) * (Fintype.card (Choice n) : ℝ) := by
        refine sum_le_sum fun i _ => (sum_le_sum fun A _ => hF i A).trans ?_
        rw [← sum_mul]
        gcongr
        exact hT i
    _ = m * (1 / (4 * m)) * Fintype.card (Choice n) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    _ ≤ 1 / 4 * Fintype.card (Choice n) := by
        gcongr
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp
        · field_simp
          exact le_rfl

/-! ### Colorings -/

/-- The proportion of the vertices in level `j` that have color `x`. -/
private noncomputable def density {q : ℕ} (c : Vert n → Fin q) (j : Fin m) (x : Fin q) : ℝ :=
  #{v | c ⟨j, v⟩ = x} / n j

private theorem sum_density {q : ℕ} (hn : ∀ i, 0 < n i) (c : Vert n → Fin q) (j : Fin m) :
    ∑ x, density c j x = 1 := by
  simp only [density]
  rw [← sum_div, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (hn j).ne'), ← Nat.cast_sum,
    ← card_eq_sum_card_fiberwise (fun _ _ => mem_univ _), card_univ, Fintype.card_fin]

/-- Among sufficiently many probability vectors on `q` points, one has a large total inner product
with the later ones. -/
private theorem exists_le_sum_inner {q : ℕ} (L : ℕ) (hm : 0 < m) (hq : q * (2 * L + 1) ≤ m)
    (β : Fin m → Fin q → ℝ) (h0 : ∀ i x, 0 ≤ β i x) (h1 : ∀ i, ∑ x, β i x = 1) :
    ∃ i, (L : ℝ) ≤ ∑ j ∈ Ioi i, ∑ x, β i x * β j x := by
  by_contra! hcon
  have hcs : (m : ℝ) ^ 2 ≤ q * ∑ i, ∑ j, ∑ x, β i x * β j x := by
    have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin q))) (f := fun x => ∑ i, β i x)
    have h2 : ∑ x, (∑ i, β i x) ^ 2 = ∑ i, ∑ j, ∑ x, β i x * β j x := by
      simp only [sq, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_comm
    rw [sum_comm, h2] at h
    simpa [h1] using h
  have hdiag (i : Fin m) : ∑ x, β i x * β i x ≤ 1 := by
    rw [← h1 i]
    refine sum_le_sum fun x _ => mul_le_of_le_one_left (h0 i x) ?_
    rw [← h1 i]
    exact single_le_sum (f := β i) (fun y _ => h0 i y) (mem_univ x)
  have hsplit (i : Fin m) : ∑ j, ∑ x, β i x * β j x =
      ∑ x, β i x * β i x + ∑ j ∈ Iio i, ∑ x, β i x * β j x + ∑ j ∈ Ioi i, ∑ x, β i x * β j x := by
    have hu : (univ : Finset (Fin m)) = insert i (Iio i ∪ Ioi i) := by
      ext j
      simpa using em (j = i)
    rw [hu, sum_insert (by simp), sum_union, add_assoc]
    exact disjoint_left.mpr fun j hj hj' => (mem_Iio.mp hj).not_gt (mem_Ioi.mp hj')
  have hswap : ∑ i, ∑ j ∈ Iio i, ∑ x, β i x * β j x = ∑ i, ∑ j ∈ Ioi i, ∑ x, β i x * β j x := by
    rw [sum_comm' (t' := univ) (s' := fun j => Ioi j) (by simp)]
    simp only [mul_comm]
  have hsum : ∑ i, ∑ j ∈ Ioi i, ∑ x, β i x * β j x < m * L := by
    simpa using sum_lt_sum_of_nonempty (s := (univ : Finset (Fin m))) ⟨⟨0, hm⟩, mem_univ _⟩
      fun i _ => hcon i
  have hd : ∑ i, ∑ x, β i x * β i x ≤ m := by
    simpa using sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => hdiag i
  simp only [hsplit, sum_add_distrib] at hcs
  rw [hswap] at hcs
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq0 : (0 : ℝ) < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · simpa using h1 ⟨0, hm⟩
    · exact_mod_cast hq0
  have hq' : (q : ℝ) * (2 * L + 1) ≤ m := by exact_mod_cast hq
  nlinarith [mul_le_mul_of_nonneg_left hq' hm'.le, mul_lt_mul_of_pos_left hsum hq0,
    mul_le_mul_of_nonneg_left hd hq0.le]

/-- Few choices give every vertex in level `i` a color different from the colors of the vertices
that it chooses in the later levels. -/
private theorem card_filter_ne_le {q : ℕ} (hn : ∀ i, 0 < n i) (c : Vert n → Fin q) (i : Fin m) :
    (#{f : Choice n | ∀ v, ∀ j > i, c ⟨j, f (⟨i, v⟩, j)⟩ ≠ c ⟨i, v⟩} : ℝ) ≤
      Real.exp (-(n i * ∑ j ∈ Ioi i, ∑ x, density c i x * density c j x)) *
        Fintype.card (Choice n) := by
  have hn0 (j : Fin m) : (n j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn j).ne'
  have h := card_filter_forall_mem_le (univ.map (.sigmaMk i) ×ˢ Ioi i)
    (fun p : Vert n × Fin m => {y | c ⟨p.2, y⟩ ≠ c p.1})
    (fun p => Real.exp (-density c p.2 (c p.1))) fun p _ => ?_
  · convert h using 2
    · congr! 2 with f
      simp only [mem_filter_univ, mem_product, mem_map, mem_univ, true_and, mem_Ioi]
      exact ⟨by rintro hf ⟨x, j⟩ ⟨⟨v, rfl⟩, hj⟩; exact hf v j hj,
        fun hf v j hj => hf (⟨i, v⟩, j) ⟨⟨v, rfl⟩, hj⟩⟩
    · rw [← Real.exp_sum, sum_neg_distrib, sum_product, sum_map,
        sum_comm (s := (univ : Finset (Fin (n i)))), mul_sum]
      refine congrArg (fun t => Real.exp (-t)) (sum_congr rfl fun j _ => ?_)
      refine Eq.trans ?_ (sum_fiberwise' (univ : Finset (Fin (n i))) (fun v => c ⟨i, v⟩)
        (fun x => density c j x))
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_const, nsmul_eq_mul, density, ← mul_assoc, mul_div_cancel₀ _ (hn0 i)]
  · have h1 : (#{y : Fin (n p.2) | c ⟨p.2, y⟩ = c p.1} : ℝ) +
        #{y : Fin (n p.2) | c ⟨p.2, y⟩ ≠ c p.1} = n p.2 := by
      rw [← Nat.cast_add, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
    calc (#{y : Fin (n p.2) | c ⟨p.2, y⟩ ≠ c p.1} : ℝ)
        = (-density c p.2 (c p.1) + 1) * n p.2 := by
          rw [density, add_mul, neg_mul, div_mul_cancel₀ _ (hn0 _)]
          linarith
      _ ≤ _ := by
          rw [Fintype.card_fin]
          gcongr
          exact Real.add_one_le_exp _

/-- At most a quarter of the choices give a graph with a proper coloring by `q + 1` colors. -/
private theorem card_colorable_le {q : ℕ} (hm : 0 < m)
    (hq : (q + 1) * (4 * (q + 1) + 3) ≤ m) (hn : ∀ i, 4 * m ≤ n i)
    (hsum : ∀ i, ∑ j ∈ Ioi i, n j ≤ n i) :
    (Nat.card {f : Choice n // (choiceGraph f).Colorable (q + 1)} : ℝ) ≤
      1 / 4 * Fintype.card (Choice n) := by
  classical
  have hn0 (i : Fin m) : 0 < n i := by have := hn i; omega
  -- The colorings of the levels from `i` on, extended by `0`.
  let C (i : Fin m) : Finset (Vert n → Fin (q + 1)) :=
    Fintype.piFinset fun x => if i ≤ x.1 then univ else {0}
  let T (i : Fin m) : Finset (Vert n → Fin (q + 1)) :=
    {c ∈ C i | ((2 * (q + 1) + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Ioi i, ∑ x, density c i x * density c j x}
  let Ev (i : Fin m) (c : Vert n → Fin (q + 1)) : Finset (Choice n) :=
    {f | ∀ v, ∀ j > i, c ⟨j, f (⟨i, v⟩, j)⟩ ≠ c ⟨i, v⟩}
  have hsub : ({f : Choice n | (choiceGraph f).Colorable (q + 1)} : Finset _) ⊆
      univ.biUnion fun i => (T i).biUnion fun c => Ev i c := by
    intro f hf
    obtain ⟨c⟩ := (mem_filter_univ _).mp hf
    obtain ⟨i, hi⟩ := exists_le_sum_inner (2 * (q + 1) + 1) hm (by linarith) (density c)
      (fun j x => by unfold density; positivity) (sum_density hn0 c)
    let c' : Vert n → Fin (q + 1) := fun x => if i ≤ x.1 then c x else 0
    have hc' (j : Fin m) (hj : i ≤ j) (v : Fin (n j)) : c' ⟨j, v⟩ = c ⟨j, v⟩ := ite_eq_left hj
    have hd (j : Fin m) (hj : i ≤ j) (x : Fin (q + 1)) : density c' j x = density c j x := by
      simp only [density, hc' j hj]
    simp only [mem_biUnion, mem_univ, true_and]
    refine ⟨i, c', mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun x => ?_, ?_⟩, ?_⟩
    · by_cases hx : i ≤ x.1 <;> simp [c', hx]
    · refine hi.trans_eq (sum_congr rfl fun j hj => sum_congr rfl fun x _ => ?_)
      rw [hd i le_rfl, hd j (mem_Ioi.mp hj).le]
    · refine (mem_filter_univ _).mpr fun v j hj => ?_
      rw [hc' j (le_of_lt hj), hc' i le_rfl]
      exact (c.valid (v := (⟨i, v⟩ : Vert n)) (w := ⟨j, f (⟨i, v⟩, j)⟩) (.inl ⟨hj, rfl⟩)).symm
  have hC (i : Fin m) : (#(T i) : ℝ) ≤ Real.exp (n i * (2 * (q + 1))) := by
    have h1 : #(T i) ≤ (q + 1) ^ (2 * n i) := by
      calc #(T i) ≤ #(C i) := card_filter_le _ _
        _ = ∏ j, ∏ _v : Fin (n j), if i ≤ j then q + 1 else 1 := by
            rw [Fintype.card_piFinset, Fintype.prod_sigma]
            refine prod_congr rfl fun j _ => prod_congr rfl fun v _ => ?_
            by_cases hj : i ≤ j <;> simp [hj]
        _ = ∏ j ∈ Ici i, (q + 1) ^ n j := by
            rw [← univ_inter (Ici i), ← prod_ite_mem]
            refine prod_congr rfl fun j _ => ?_
            by_cases hj : i ≤ j <;> simp [hj]
        _ = (q + 1) ^ (n i + ∑ j ∈ Ioi i, n j) := by
            rw [prod_pow_eq_pow_sum, ← insert_Ioi, sum_insert (by simp)]
        _ ≤ (q + 1) ^ (2 * n i) :=
            Nat.pow_le_pow_right (Nat.succ_pos q) (by have := hsum i; omega)
    calc (#(T i) : ℝ) ≤ ((q : ℝ) + 1) ^ (2 * n i) := by exact_mod_cast h1
      _ ≤ (Real.exp (q + 1)) ^ (2 * n i) := by
          gcongr
          linarith [Real.add_one_le_exp ((q : ℝ) + 1)]
      _ = Real.exp (n i * (2 * (q + 1))) := by
          rw [← Real.exp_nat_mul]
          push_cast
          ring_nf
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  calc (Nat.card {f : Choice n // (choiceGraph f).Colorable (q + 1)} : ℝ)
      ≤ ∑ i, ∑ c ∈ T i, (#(Ev i c) : ℝ) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact_mod_cast (card_le_card hsub).trans <| card_biUnion_le.trans <| sum_le_sum fun i _ =>
          card_biUnion_le
    _ ≤ ∑ i : Fin m, 1 / (4 * m) * (Fintype.card (Choice n) : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        calc ∑ c ∈ T i, (#(Ev i c) : ℝ)
            ≤ ∑ c ∈ T i, Real.exp (-(n i * (2 * (q + 1) + 1))) * Fintype.card (Choice n) := by
              refine sum_le_sum fun c hc => (card_filter_ne_le hn0 c i).trans ?_
              gcongr
              exact_mod_cast (mem_filter.mp hc).2
          _ = #(T i) * Real.exp (-(n i * (2 * (q + 1) + 1))) * Fintype.card (Choice n) := by
              rw [sum_const, nsmul_eq_mul, mul_assoc]
          _ ≤ Real.exp (n i * (2 * (q + 1))) * Real.exp (-(n i * (2 * (q + 1) + 1))) *
                Fintype.card (Choice n) := by
              gcongr
              exact hC i
          _ = (Real.exp (n i))⁻¹ * Fintype.card (Choice n) := by
              rw [← Real.exp_add, ← Real.exp_neg]
              ring_nf
          _ ≤ (4 * m : ℝ)⁻¹ * Fintype.card (Choice n) := by
              gcongr
              have h1 : (4 * m : ℝ) ≤ n i := by exact_mod_cast hn i
              linarith [Real.add_one_le_exp (n i : ℝ)]
          _ = 1 / (4 * m) * Fintype.card (Choice n) := by rw [one_div]
    _ = 1 / 4 * Fintype.card (Choice n) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-! ### Graphs with all degrees six -/

/-- In a sparse choice, a small set of vertices spans fewer than twice as many edges as it has
vertices. The left-hand side counts every edge twice. -/
private theorem IsSparse.sum_card_lt {K : ℕ} {f : Choice n} (hf : IsSparse K f)
    {h : Vert n → Vert n → Prop} [∀ x y, Decidable (h x y)]
    (hadj : ∀ x y, h x y → (choiceGraph f).Adj x y) {i : Fin m} {A : Finset (Vert n)}
    (hA : A.Nonempty) (hAi : ∀ x ∈ A, x.1 ≤ i) (hAK : #A * K ≤ n i ^ 2) :
    ∑ x ∈ A, #{y ∈ A | h x y} < 4 * #A := by
  let r (x y : Vert n) : Prop := x.1 < y.1 ∧ f (x, y.1) = y.2
  have h1 : ∑ x ∈ A, #{y ∈ A | r x y} ≤ #{p ∈ A ×ˢ Iic i | (⟨p.2, f p⟩ : Vert n) ∈ A} := by
    rw [card_filter, sum_product]
    refine sum_le_sum fun x _ => ?_
    rw [← card_filter]
    refine card_le_card_of_injOn (fun y => y.1) (fun y hy => ?_) fun y hy z hz hyz => ?_
    · obtain ⟨hy, -, hxy⟩ := mem_filter.mp hy
      simpa [hxy] using ⟨hAi y hy, hy⟩
    · obtain ⟨-, -, hxy⟩ := mem_filter.mp hy
      obtain ⟨-, -, hxz⟩ := mem_filter.mp hz
      obtain ⟨j, y⟩ := y
      obtain ⟨k, z⟩ := z
      obtain rfl : j = k := hyz
      exact congrArg _ (hxy.symm.trans hxz)
  have h2 : ∑ x ∈ A, #{y ∈ A | r y x} = ∑ x ∈ A, #{y ∈ A | r x y} :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r).symm
  have h3 : ∑ x ∈ A, #{y ∈ A | h x y} ≤ ∑ x ∈ A, (#{y ∈ A | r x y} + #{y ∈ A | r y x}) := by
    refine sum_le_sum fun x _ => (card_le_card fun y hy => ?_).trans (card_union_le _ _)
    obtain ⟨hy, hxy⟩ := mem_filter.mp hy
    exact mem_union.mpr <| (hadj x y hxy).imp (fun h => mem_filter.mpr ⟨hy, h⟩)
      fun h => mem_filter.mpr ⟨hy, h⟩
  rw [sum_add_distrib, h2] at h3
  have h4 := hf i A hA hAK
  omega

/-- The graph of a sparse choice has no nonempty subgraph `h` with all degrees six if the levels
shrink fast enough. -/
private theorem false_of_isSparse {K : ℕ} {f : Choice n} (hf : IsSparse K f)
    (hn : ∀ i, 8 * (∑ j ∈ Ioi i, n j) * K ≤ n i ^ 2) {S : Finset (Vert n)} (hS : S.Nonempty)
    {h : Vert n → Vert n → Prop} (hsymm : ∀ x y, h x y → h y x)
    (hadj : ∀ x y, h x y → (choiceGraph f).Adj x y) (hmem : ∀ x y, h x y → x ∈ S)
    (hdeg : ∀ x ∈ S, Nat.card {y // h x y} = 6) : False := by
  classical
  let e (P Q : Finset (Vert n)) : ℕ := ∑ x ∈ P, #{y ∈ Q | h x y}
  have hcomm (P Q : Finset (Vert n)) : e P Q = e Q P := by
    refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow h).trans ?_
    exact sum_congr rfl fun x _ => congrArg card <| filter_congr fun y _ =>
      ⟨hsymm y x, hsymm x y⟩
  have hS6 (P : Finset (Vert n)) (hP : P ⊆ S) : e P S = 6 * #P := by
    have h1 (x : Vert n) (hx : x ∈ P) : #{y ∈ S | h x y} = 6 := by
      rw [← hdeg x (hP hx), Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine congrArg card (ext fun y => ?_)
      simpa using fun hxy => hmem y x (hsymm x y hxy)
    simp only [e]
    rw [sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]
  have key (i : Fin m) : #{x ∈ S | x.1 ≤ i} * K ≤ n i ^ 2 := by
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      by_contra! hlt
      -- The vertices of `S` before level `i`, in level `i` and after level `i`.
      set A : Finset (Vert n) := {x ∈ S | x.1 < i} with hA
      set B : Finset (Vert n) := {x ∈ S | x.1 = i} with hB
      set L : Finset (Vert n) := {x ∈ S | i < x.1} with hL
      have hAB : #{x ∈ S | x.1 ≤ i} = #A + #B := by
        rw [hA, hB, ← card_union_of_disjoint
          (disjoint_filter.mpr fun x _ h1 h2 => h1.ne h2), ← filter_or]
        simp only [le_iff_lt_or_eq]
      have hsplit (P : Finset (Vert n)) : e P S = e P A + e P B + e P L := by
        simp only [e, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        simp only [hA, hB, hL, filter_filter]
        rw [← card_union_of_disjoint, ← card_union_of_disjoint, ← filter_or, ← filter_or]
        · refine congrArg card (filter_congr fun y _ => ?_)
          have h1 := lt_trichotomy y.1 i
          tauto
        · rw [← filter_or]
          refine disjoint_filter.mpr fun y _ h1 h2 => ?_
          rcases h1 with h1 | h1
          · exact h1.1.not_gt h2.1
          · exact h2.1.ne' h1.1
        · exact disjoint_filter.mpr fun y _ h1 h2 => h1.1.ne h2.1
      have hA6 := (hsplit A).symm.trans (hS6 A (filter_subset _ _))
      have hB6 := (hsplit B).symm.trans (hS6 B (filter_subset _ _))
      have hL6 := (hsplit L).symm.trans (hS6 L (filter_subset _ _))
      have hAB1 : e A B ≤ #A := by
        have h1 (x : Vert n) (hx : x ∈ A) : #{y ∈ B | h x y} ≤ 1 := by
          have h2 (y : Vert n) (hy : y ∈ ({y ∈ B | h x y} : Finset _)) : y = ⟨i, f (x, i)⟩ := by
            obtain ⟨hy, hxy⟩ := mem_filter.mp hy
            obtain ⟨j, y⟩ := y
            obtain rfl : j = i := (mem_filter.mp hy).2
            rcases hadj _ _ hxy with h3 | h3
            · exact congrArg _ h3.2.symm
            · exact absurd h3.1 (mem_filter.mp hx).2.not_gt
          exact card_le_one.mpr fun y hy z hz => (h2 y hy).trans (h2 z hz).symm
        simpa using sum_le_sum h1
      have hBB : e B B = 0 := by
        refine sum_eq_zero fun x hx => card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
        intro y hy hxy
        have h1 : x.1 = y.1 := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        rcases hadj _ _ hxy with h2 | h2
        · exact h2.1.ne h1
        · exact h2.1.ne' h1
      have hAA : #A = 0 ∧ e A A = 0 ∨ e A A < 4 * #A := by
        rcases A.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
        · exact .inl ⟨by simp [h0], by simp [e, h0]⟩
        · have hi : 0 < (i : ℕ) := (Nat.zero_le _).trans_lt (mem_filter.mp hx).2
          have hi' : (⟨i - 1, by omega⟩ : Fin m) < i := Nat.sub_lt hi one_pos
          have hAeq : A = {x ∈ S | x.1 ≤ (⟨i - 1, by omega⟩ : Fin m)} :=
            filter_congr fun y _ => by rw [Fin.lt_def, Fin.le_def]; exact Nat.lt_iff_le_pred hi
          refine .inr (hf.sum_card_lt hadj ⟨x, hx⟩ (fun y hy => ?_) (hAeq ▸ ih _ hi'))
          rw [hAeq] at hy
          exact (mem_filter.mp hy).2
      have hL8 : 8 * #L < #A + #B := by
        have h1 : #L ≤ ∑ j ∈ Ioi i, n j := by
          calc #L ≤ #((Ioi i).sigma fun j => (univ : Finset (Fin (n j)))) :=
                card_le_card fun x hx => by simpa using (mem_filter.mp hx).2
            _ = _ := by simp
        rw [hAB] at hlt
        refine Nat.lt_of_mul_lt_mul_right (a := K) (lt_of_le_of_lt ?_ hlt)
        exact (Nat.mul_le_mul_right K (Nat.mul_le_mul_left 8 h1)).trans (hn i)
      have hAL := hcomm A L
      have hBL := hcomm B L
      have hBA := hcomm B A
      omega
  obtain ⟨x, hx⟩ := hS
  have hm : 0 < m := x.1.pos
  have hlast (y : Vert n) : y.1 ≤ (⟨m - 1, by omega⟩ : Fin m) := Nat.le_sub_one_of_lt y.1.isLt
  have h1 := key ⟨m - 1, by omega⟩
  rw [filter_true_of_mem fun y _ => hlast y] at h1
  have h2 : e S S < 4 * #S := hf.sum_card_lt hadj ⟨x, hx⟩ (fun y _ => hlast y) h1
  have h3 := hS6 S Subset.rfl
  omega

/-- Three edge-disjoint cycles on a common vertex set form a graph in which every vertex of that
set has degree six. -/
private theorem HasEdgeDisjointCyclesOnCommonVertices.exists_degree_six {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : HasEdgeDisjointCyclesOnCommonVertices G 3) :
    ∃ (S : Set V) (h : V → V → Prop), S.Nonempty ∧ (∀ x y, h x y → h y x) ∧
      (∀ x y, h x y → G.Adj x y) ∧ (∀ x y, h x y → x ∈ S) ∧
      ∀ x ∈ S, Nat.card {y // h x y} = 6 := by
  obtain ⟨S, v, w, hw, hdisj⟩ := hG
  have hS (i : Fin 3) (x : V) : x ∈ (w i).support ↔ x ∈ S := Set.ext_iff.mp (hw i).2 x
  refine ⟨S, fun x y => ∃ i, (w i).toSubgraph.Adj x y, ⟨v 0, (hS 0 _).mp (w 0).start_mem_support⟩,
    fun x y ⟨i, h⟩ => ⟨i, h.symm⟩, fun x y ⟨i, h⟩ => h.adj_sub,
    fun x y ⟨i, h⟩ => (hS i x).mp ((w i).mem_verts_toSubgraph.mp h.fst_mem), fun x hx => ?_⟩
  have h1 : {y | ∃ i, (w i).toSubgraph.Adj x y} = ⋃ i, (w i).toSubgraph.neighborSet x := by
    ext y
    simp
  have h2 (i : Fin 3) : ((w i).toSubgraph.neighborSet x).ncard = 2 :=
    (hw i).1.ncard_neighborSet_toSubgraph_eq_two ((hS i x).mpr hx)
  change Set.ncard {y | ∃ i, (w i).toSubgraph.Adj x y} = 6
  rw [h1, Set.ncard_iUnion_of_finite fun _ => Set.toFinite _]
  · simp [finsum_eq_sum_of_fintype, h2]
  · refine fun i j hij => Set.disjoint_left.mpr fun y hy hy' => ?_
    exact hdisj i j hij s(x, y) (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hy)
      (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hy')

/-! ### Graphs of large chromatic number -/

/-- Level sizes for which all the bounds above apply. -/
private theorem exists_sizes (m : ℕ) : ∃ n : Fin m → ℕ, Antitone n ∧
    (∀ i, 4 * m ≤ n i) ∧ (∀ i, ∑ j ∈ Ioi i, n j ≤ n i) ∧
      ∀ i, 8 * (∑ j ∈ Ioi i, n j) * (48 * m * 2 ^ m * Fintype.card (Vert n)) ≤ n i ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ => 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 384 * m ^ 3 * 2 ^ m := ⟨_, rfl⟩
  have hM4 : 4 * m ≤ M := by
    have h1 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
    calc 4 * m ≤ 384 * m ^ 3 * 1 := by omega
      _ ≤ M := hM ▸ Nat.mul_le_mul_left _ Nat.one_le_two_pow
  have hM0 : 0 < M := by omega
  have hpow (i : Fin m) : 1 ≤ 2 ^ (i : ℕ) ∧ 2 * 2 ^ (i : ℕ) ≤ 2 ^ m :=
    ⟨Nat.one_le_two_pow, by rw [← pow_succ']; exact Nat.pow_le_pow_right two_pos i.isLt⟩
  have hsum (i : Fin m) : ∑ j ∈ Ioi i, M ^ (2 ^ m - 2 ^ (j : ℕ)) ≤
      m * M ^ (2 ^ m - 2 * 2 ^ (i : ℕ)) := by
    calc ∑ j ∈ Ioi i, M ^ (2 ^ m - 2 ^ (j : ℕ))
        ≤ ∑ j ∈ Ioi i, M ^ (2 ^ m - 2 * 2 ^ (i : ℕ)) := by
          refine sum_le_sum fun j hj => Nat.pow_le_pow_right hM0 (Nat.sub_le_sub_left ?_ _)
          rw [← pow_succ']
          exact Nat.pow_le_pow_right two_pos (mem_Ioi.mp hj)
      _ = #(Ioi i) * M ^ (2 ^ m - 2 * 2 ^ (i : ℕ)) := by rw [sum_const, smul_eq_mul]
      _ ≤ m * M ^ (2 ^ m - 2 * 2 ^ (i : ℕ)) := by
          gcongr
          simpa using card_le_univ (Ioi i)
  refine ⟨fun i => M ^ (2 ^ m - 2 ^ (i : ℕ)), fun i j hij => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · exact Nat.pow_le_pow_right hM0 (Nat.sub_le_sub_left (Nat.pow_le_pow_right two_pos hij) _)
  · have h1 := hpow i
    exact hM4.trans (Nat.le_self_pow (by omega) M)
  · have h1 := hpow i
    calc ∑ j ∈ Ioi i, M ^ (2 ^ m - 2 ^ (j : ℕ))
        ≤ M ^ 2 ^ (i : ℕ) * M ^ (2 ^ m - 2 * 2 ^ (i : ℕ)) :=
          (hsum i).trans (Nat.mul_le_mul_right _
            ((show m ≤ M by omega).trans (Nat.le_self_pow (by omega) M)))
      _ = M ^ (2 ^ m - 2 ^ (i : ℕ)) := by rw [← pow_add]; congr 1; omega
  · have h1 := hpow i
    have h2 : Fintype.card (Vert fun j : Fin m => M ^ (2 ^ m - 2 ^ (j : ℕ))) ≤
        m * M ^ (2 ^ m - 1) := by
      rw [Fintype.card_sigma]
      calc ∑ j : Fin m, Fintype.card (Fin (M ^ (2 ^ m - 2 ^ (j : ℕ))))
          ≤ ∑ _j : Fin m, M ^ (2 ^ m - 1) := by
            refine sum_le_sum fun j _ => ?_
            rw [Fintype.card_fin]
            exact Nat.pow_le_pow_right hM0 (Nat.sub_le_sub_left Nat.one_le_two_pow _)
        _ = m * M ^ (2 ^ m - 1) := by simp
    calc 8 * (∑ j ∈ Ioi i, M ^ (2 ^ m - 2 ^ (j : ℕ))) *
          (48 * m * 2 ^ m * Fintype.card (Vert fun j : Fin m => M ^ (2 ^ m - 2 ^ (j : ℕ))))
        ≤ 8 * (m * M ^ (2 ^ m - 2 * 2 ^ (i : ℕ))) * (48 * m * 2 ^ m * (m * M ^ (2 ^ m - 1))) := by
          gcongr
          exact hsum i
      _ = 384 * m ^ 3 * 2 ^ m * M ^ (2 ^ m - 2 * 2 ^ (i : ℕ)) * M ^ (2 ^ m - 1) := by ring
      _ = (M ^ (2 ^ m - 2 ^ (i : ℕ))) ^ 2 := by
          rw [← hM, ← pow_succ', ← pow_add, ← pow_mul]
          congr 1
          omega

/-- Finite graphs without three edge-disjoint cycles on a common vertex set can need more than
`q + 1` colors. -/
private theorem exists_not_colorable (q : ℕ) : ∃ (N : ℕ) (G : SimpleGraph (Fin N)),
    ¬ G.Colorable (q + 1) ∧ ¬ HasEdgeDisjointCyclesOnCommonVertices G 3 := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = (q + 1) * (4 * (q + 1) + 3) := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ by positivity
  obtain ⟨n, hanti, hn, hsum, hsize⟩ := exists_sizes m
  have hn0 (i : Fin m) : 0 < n i := by have := hn i; omega
  obtain ⟨f, hf, hcol⟩ : ∃ f : Choice n, IsSparse (48 * m * 2 ^ m * Fintype.card (Vert n)) f ∧
      ¬ (choiceGraph f).Colorable (q + 1) := by
    by_contra! hcon
    have h1 := card_not_isSparse_le hn0 hanti
    have h2 := card_colorable_le hm0 hm.ge hn hsum
    have h3 : (Fintype.card (Choice n) : ℝ) ≤
        Nat.card {f : Choice n // ¬ IsSparse (48 * m * 2 ^ m * Fintype.card (Vert n)) f} +
          Nat.card {f : Choice n // (choiceGraph f).Colorable (q + 1)} := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Fintype.card_subtype, ← card_univ]
      refine mod_cast (card_le_card fun f _ => ?_).trans (card_union_le _ _)
      by_cases hf : IsSparse (48 * m * 2 ^ m * Fintype.card (Vert n)) f
      · exact mem_union_right _ (by simpa using hcon f hf)
      · exact mem_union_left _ (by simpa using hf)
    have h4 : (0 : ℝ) < Fintype.card (Choice n) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun p => ⟨0, hn0 p.2⟩⟩)
    linarith
  let e := Fintype.equivFin (Vert n)
  let G := (choiceGraph f).comap e.symm
  refine ⟨_, G, fun hG => hcol (hG.of_hom ⟨e, fun {x y} hxy => by simpa [G] using hxy⟩),
    fun hG => ?_⟩
  obtain ⟨S, h, ⟨a, ha⟩, hsymm, hadj, hmem, hdeg⟩ := hG.exists_degree_six
  refine false_of_isSparse hf hsize (S := {x | e x ∈ S}) (h := fun x y => h (e x) (e y))
    ⟨e.symm a, by simpa using ha⟩ (fun x y => hsymm _ _)
    (fun x y hxy => by simpa [G] using hadj _ _ hxy) (fun x y hxy => by simpa using hmem _ _ hxy)
    fun x hx => ?_
  rw [← hdeg (e x) (by simpa using hx)]
  exact Nat.card_congr (e.subtypeEquiv fun y => Iff.rfl)

/--
Resolved false: Janzer, Steiner and Sudakov constructed `n`-vertex graphs with (fractional)
chromatic number `Ω(log log n / log log log n)` and no `4`-regular subgraph; two edge-disjoint
cycles on the same vertex set form a `4`-regular subgraph, so the claim fails already for `k = 2`.
erdosproblems.com/641 lists the problem as disproved. Source: T. F. Bloom, Erdős Problems, Problem
#641, https://www.erdosproblems.com/641 (status DISPROVED); resolution: B. Janzer, R. Steiner and B.
Sudakov, Chromatic number and regular subgraphs, arXiv:2410.02437 (2024), abstract: there are
n-vertex graphs with fractional chromatic number Ω(log log n / log log log n) and no 4-regular
subgraph, so no such F(r) exists for r ≥ 2, https://arxiv.org/abs/2410.02437.
-/
public theorem chromaticForcesCommonVertexCycles_refuted :
    ¬ chromaticForcesCommonVertexCycles := by
  rintro ⟨f, hf⟩
  obtain ⟨N, G, hcol, hcyc⟩ := exists_not_colorable (f 3)
  refine hcyc (hf 3 (by norm_num) N G ?_)
  by_contra! hlt
  exact hcol ((SimpleGraph.chromaticNumber_le_iff_colorable.mp hlt.le).mono (Nat.le_succ _))

end MathlibExt.GraphTheory.ChromaticNumberCommonVertexCyclesErdosProblem641Wanted
