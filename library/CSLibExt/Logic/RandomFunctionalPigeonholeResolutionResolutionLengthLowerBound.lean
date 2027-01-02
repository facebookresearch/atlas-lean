/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Pairing

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resolution length for random functional pigeonhole formulas

For `n ^ k` pigeons with `k ≥ 2` and `ε > 0`, `resolution_length_lower_bound` gives
an exponential lower bound in `n ^ (1 - ε)` with probability tending to one. Each pigeon
independently chooses a uniform neighbourhood of size `leftDegree k ε` among the `n` holes.

When `ε < 1`, expansion of small sets of pigeons lets us extend partial matchings.
Polynomial interpolation and averaging over thresholds turn this extension property into
a lower bound on the number of lines. A union bound controls the probability of failure
of expansion. When `1 ≤ ε`, the fact that a refutation has at least two lines suffices.
-/

@[expose] public section

namespace MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted

open Cslib.Logic.LegacyPL Filter
open scoped Asymptotics

/-- Neighbourhoods of `m` pigeons among `n` holes. -/
abbrev Neighbourhoods (m n : ℕ) := Fin m → Finset (Fin n)

/-- The Cartesian product of all `d`-element neighbourhood choices. Uniform counting on this
product makes the pigeons' choices independent and individually uniform. -/
def graphChoices (m n d : ℕ) : Finset (Neighbourhoods m n) :=
  Fintype.piFinset fun _ : Fin m => (Finset.univ : Finset (Fin n)).powersetCard d

/-- An injective encoding of pigeon-hole pairs, restricted to edges in the formula. -/
def edgeVariable (m n : ℕ) (p : Fin m) (h : Fin n) : ℕ :=
  Nat.pair p.val h.val

/-- Functional pigeonhole CNF: pigeon existence, pigeon functionality, and hole injectivity,
respectively. Each unordered pair is enumerated once using the order on `Fin`. -/
noncomputable def functionalPigeonholeCNF (m n : ℕ) (G : Neighbourhoods m n) : CNF := by
  classical
  exact
    ((List.finRange m).map fun p =>
      (G p).toList.map fun h => (edgeVariable m n p h, true)) ++
    ((List.finRange m).flatMap fun p =>
      (G p).toList.flatMap fun h =>
        ((G p).filter fun h' => h < h').toList.map fun h' =>
          [(edgeVariable m n p h, false), (edgeVariable m n p h', false)]) ++
    ((List.finRange m).flatMap fun p =>
      (G p).toList.flatMap fun h =>
        ((List.finRange m).filter fun p' => p < p' ∧ h ∈ G p').map fun p' =>
          [(edgeVariable m n p h, false), (edgeVariable m n p' h, false)])

/-- The proportion of graphs for which every sequence-based resolution refutation has at
least `L` clause lines, including repeated lines and the final empty clause. For `d ≤ n`,
this is the probability under independent uniform neighbourhood choices. When `n < d` and
`0 < m`, the sample space is empty and the assigned value is zero; along a degree schedule
`d(n)` satisfying `d(n) ≤ n` eventually (such as `⌈log₂ m(n)⌉` in
`randomFunctionalPigeonholeResolutionLength`), only finitely many dimensions have `n < d(n)`
and they do not affect the limit. -/
noncomputable def longRefutationProbability (m n d : ℕ) (L : ℝ) : ℝ := by
  classical
  exact
    (((graphChoices m n d).filter fun G =>
      ∀ π : List CNFClause, (functionalPigeonholeCNF m n G).IsResolutionRefutation π →
        L ≤ (π.length : ℝ)).card : ℝ) / (graphChoices m n d).card

/-- For a natural number `k` and real `ε`, the left degree is `⌈(16k/ε)²⌉`, with value zero when
`ε = 0`. -/
noncomputable def leftDegree (k : ℕ) (ε : ℝ) : ℕ :=
  ⌈((16 * (k : ℝ)) / ε) ^ (2 : ℕ)⌉₊

open Finset

variable {m n d a t : ℕ} {G : Neighbourhoods m n}

private def Expands (G : Neighbourhoods m n) (d a t : ℕ) : Prop :=
  ∀ S : Finset (Fin m), S.card ≤ 8 * t →
    d * S.card ≤ (S.biUnion G).card + a * S.card

-- A stable set stays small and leaves enough neighbours for disjoint sets of pigeons.
private def Stable (G : Neighbourhoods m n) (d a t : ℕ) (S : Finset (Fin m)) : Prop :=
  S.card ≤ 2 * t ∧ ∀ T : Finset (Fin m), Disjoint T S → T.card ≤ 6 * t →
    d * T.card ≤ (T.biUnion G \ S.biUnion G).card + 2 * a * T.card

-- Minimize the excess of the neighbourhood size over (d - 2a) times the set size.
-- Adding a set that breaks stability would lower this excess.
private theorem closeSet (hd : ∀ i, (G i).card = d) (ha : 0 < a)
    (hex : Expands G d a t) (U : Finset (Fin m)) (hu : U.card ≤ t) :
    ∃ S, U ⊆ S ∧ Stable G d a t S := by
  let F := univ.filter fun S : Finset (Fin m) => U ⊆ S ∧ S.card ≤ 8 * t
  let cost (S : Finset (Fin m)) :=
    ((S.biUnion G).card : ℤ) + 2 * a * (S.card : ℤ) - d * (S.card : ℤ)
  have hU : U ∈ F := mem_filter.mpr ⟨mem_univ _, Subset.rfl, by omega⟩
  obtain ⟨S, hs, hmin⟩ := exists_min_image F cost ⟨_, hU⟩
  obtain ⟨hus, hst⟩ := (mem_filter.mp hs).2
  have hcard : S.card ≤ 2 * t := by
    have h1 : (U.biUnion G).card ≤ d * U.card := by
      simpa [hd, mul_comm] using (card_biUnion_le (s := U) (t := G))
    have h2 := hex S hst
    have h3 := hmin U hU
    dsimp [cost] at h3
    have h4 : a * S.card ≤ a * (2 * U.card) := by
      zify at h1 h2 ⊢
      linarith
    have := Nat.le_of_mul_le_mul_left h4 ha
    omega
  refine ⟨S, hus, hcard, ?_⟩
  intro T hdis ht
  have hc := card_union_of_disjoint hdis
  have h := hmin (T ∪ S) (mem_filter.mpr ⟨mem_univ _, hus.trans subset_union_right, by omega⟩)
  have hb : ((T ∪ S).biUnion G).card ≤
      (T.biUnion G \ S.biUnion G).card + (S.biUnion G).card := by
    rw [union_biUnion, ← sdiff_union_self_eq_union]
    exact card_union_le _ _
  dsimp [cost] at h
  rw [hc] at h
  push_cast at h
  zify at hb ⊢
  linarith

private def fresh (G : Neighbourhoods m n) (S T : Finset (Fin m)) (i : Fin m) :=
  G i \ (S ∪ T.erase i).biUnion G

-- Count each new hole at least twice, giving an extra count to holes with only one
-- neighbour in T. Some pigeon then has at most 4a holes shared with the other pigeons.
private theorem peel (hd : ∀ i, (G i).card = d) {S T : Finset (Fin m)}
    (hs : Stable G d a t S) (hdis : Disjoint T S) (ht : T.card ≤ 6 * t)
    (hne : T.Nonempty) : ∃ i ∈ T, d ≤ (fresh G S T i).card + 4 * a := by
  let N := T.biUnion G \ S.biUnion G
  have hcount : 2 * N.card ≤ ∑ i ∈ T, ((fresh G S T i).card + (G i).card) := by
    let f (i : Fin m) (x : Fin n) :=
      (if x ∈ fresh G S T i then 1 else 0 : ℕ) + if x ∈ G i then 1 else 0
    have hsum (i) : ∑ x, f i x = (fresh G S T i).card + (G i).card := by
      simp [f, sum_add_distrib]
    simp_rw [← hsum]
    rw [sum_comm]
    calc
      _ = ∑ _x ∈ N, 2 := by simp [mul_comm]
      _ ≤ ∑ x ∈ N, ∑ i ∈ T, f i x := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp h1
        by_cases hx' : x ∈ fresh G S T i
        · exact le_trans (by simp [f, hx', hxi]) (single_le_sum (f := fun j => f j x)
            (fun _ _ => Nat.zero_le _) hi)
        have hmem : x ∈ (S ∪ T.erase i).biUnion G :=
          Classical.byContradiction fun h => hx' (mem_sdiff.mpr ⟨hxi, h⟩)
        rw [union_biUnion] at hmem
        obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp ((mem_union.mp hmem).resolve_left h2)
        rw [← add_sum_erase T _ hi]
        have := single_le_sum (f := fun k => f k x) (fun _ _ => Nat.zero_le _) hj
        simp only [f, ite_eq_left hxi, ite_eq_left hxj] at this ⊢
        omega
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have he := hs.2 T hdis ht
  change d * T.card ≤ N.card + _ at he
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty hne h
  simp only [hd, sum_add_distrib, sum_const, smul_eq_mul] at hcount hlt
  linarith

private def node (x : Fin n) : ℚ := x.val

private theorem node_inj : Function.Injective (node (n := n)) := by
  intro x y h
  exact Fin.ext (Nat.cast_injective h)

-- At a nonzero point we can move coordinate i into any set of r i holes while
-- keeping the value nonzero. The degree bound in one variable gives this property.
private def Flexible (r : Fin m → ℕ) (P : (Fin m → Fin n) → ℚ) : Prop :=
  ∀ x, P x ≠ 0 → ∀ i (B : Finset (Fin n)), r i ≤ B.card →
    ∃ y ∈ B, P (Function.update x i y) ≠ 0

-- Products of Lagrange basis polynomials give one independent coefficient per grid
-- point. Vanishing on B imposes fewer linear conditions than there are coefficients.
open Polynomial in
private theorem interpolate (R : Fin m → Finset (Fin n)) (B : Finset (Fin m → Fin n))
    (hb : B.card < (Fintype.piFinset R).card) :
    ∃ P : (Fin m → Fin n) → ℚ, Flexible (fun i => (R i).card) P ∧
      (∃ x, P x ≠ 0) ∧ ∀ x ∈ B, P x = 0 := by
  classical
  let D := Fintype.piFinset R
  let L (u : ↥D) (i : Fin m) := Lagrange.basis (R i) node (u.val i)
  let val (c : ↥D → ℚ) (x : Fin m → Fin n) :=
    ∑ u : ↥D, c u * ∏ i, eval (node (x i)) (L u i)
  let M : (↥D → ℚ) →ₗ[ℚ] (↥B → ℚ) :=
    { toFun := fun c x => val c x.val
      map_add' := by intros; ext; simp [val, add_mul, sum_add_distrib]
      map_smul' := by intros; ext; simp [val, mul_assoc, mul_sum] }
  have hn : ¬Function.Injective M := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective h
    simp only [Module.finrank_pi, Fintype.card_coe] at hle
    exact hb.not_ge hle
  obtain ⟨c, hc, hM⟩ : ∃ c, c ≠ 0 ∧ M c = 0 := by
    by_contra! h
    exact hn fun x y he => sub_eq_zero.mp (by
      by_contra hh
      exact h _ hh (by rw [map_sub, he, sub_self]))
  refine ⟨val c, ?_, ?_, fun x hx => congrFun hM ⟨x, hx⟩⟩
  · intro x hx i A ha
    let w (u : ↥D) := c u * ∏ j ∈ univ.erase i, eval (node (x j)) (L u j)
    let p := ∑ u : ↥D, C (w u) * L u i
    have he (y) : eval (node y) p = val c (Function.update x i y) := by
      simp only [p, eval_finsetSum, eval_mul, eval_C, val]
      refine sum_congr rfl fun u _ => ?_
      rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self]
      dsimp only [w]
      rw [mul_assoc]
      congr 2
      exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    have hdeg : p.degree < (↑(A.image node).card : WithBot ℕ) := by
      rw [card_image_of_injective _ node_inj]
      refine (degree_sum_le _ _).trans_lt (Finset.sup_lt_iff ?_ |>.mpr ?_)
      · exact WithBot.bot_lt_coe _
      intro u _
      have hu := Fintype.mem_piFinset.mp u.property i
      by_cases hw : w u = 0
      · simp [hw]
      dsimp only [L]
      rw [degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hw),
        Lagrange.degree_basis node_inj.injOn hu]
      have := card_pos.mpr ⟨_, hu⟩
      exact WithBot.coe_lt_coe.mpr (Nat.lt_of_lt_of_le (Nat.sub_lt this Nat.one_pos) ha)
    by_contra! h
    have hz := eq_zero_of_degree_lt_of_eval_finset_eq_zero _ hdeg (by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      rw [he, h y hy])
    apply hx
    simpa [hz] using (he (x i)).symm
  · obtain ⟨u, hu⟩ := Function.ne_iff.mp hc
    refine ⟨u.val, ?_⟩
    dsimp only [val]
    rw [sum_eq_single u]
    · have h (i) : eval (node (u.val i)) (L u i) = 1 :=
        Lagrange.eval_basis_self node_inj.injOn (Fintype.mem_piFinset.mp u.property i)
      simpa [h] using hu
    · intro v _ hv
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (show v.val ≠ u.val from
        fun e => hv (Subtype.ext e))
      rw [prod_eq_zero (mem_univ i) (Lagrange.eval_basis_of_ne hi
        (Fintype.mem_piFinset.mp u.property i)), mul_zero]
    · simp

-- Choosing y for pigeon i must falsify every literal of C about that pigeon.
open scoped Classical in
private noncomputable def allowed (G : Neighbourhoods m n) (C : CNFClause) (i : Fin m) :=
  (G i).filter fun y => ∀ h b, (edgeVariable m n i h, b) ∈ C → decide (y = h) ≠ b

private def Witness (G : Neighbourhoods m n) (P : (Fin m → Fin n) → ℚ)
    (C : CNFClause) (S : Finset (Fin m)) : Prop :=
  ∃ x, P x ≠ 0 ∧ Set.InjOn x ↑S ∧ ∀ i ∈ S, x i ∈ allowed G C i

private theorem extend (hd : ∀ i, (G i).card = d) {r : Fin m → ℕ}
    {P : (Fin m → Fin n) → ℚ} (hp : Flexible r P)
    {C : CNFClause} {S : Finset (Fin m)} (hs : Stable G d a t S)
    (hl : ∀ i ∉ S, r i + 4 * a ≤ (allowed G C i).card) (hw : Witness G P C S)
    (T : Finset (Fin m)) (ht : T.card ≤ 6 * t) (hdis : Disjoint T S) :
    Witness G P C (S ∪ T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simpa using hw
    obtain ⟨i, hi, hcard⟩ := peel hd hs hdis ht hne
    have his := disjoint_left.mp hdis hi
    obtain ⟨x, hx, hinj, hallow⟩ := ih (T.erase i) (erase_ssubset hi)
      ((card_le_card (erase_subset _ _)).trans ht) (Disjoint.mono_left (erase_subset _ _) hdis)
    let B := allowed G C i ∩ fresh G S T i
    have hb : r i ≤ B.card := by
      have hu : (allowed G C i ∪ fresh G S T i).card ≤ d := by
        rw [← hd i]
        exact card_le_card (union_subset (filter_subset _ _) sdiff_subset)
      have := card_union_add_card_inter (allowed G C i) (fresh G S T i)
      have := hl i his
      dsimp [B]
      omega
    obtain ⟨y, hy, hy'⟩ := hp x hx i _ hb
    obtain ⟨hya, hyf⟩ := mem_inter.mp hy
    let U := S ∪ T.erase i
    have hxy (j) (hj : j ∈ U) : y ≠ x j := by
      rintro rfl
      apply (mem_sdiff.mp hyf).2
      exact mem_biUnion.mpr ⟨j, hj, (mem_filter.mp (hallow j hj)).1⟩
    have heq : S ∪ T = insert i U := by
      simp [U, ← union_insert, hi]
    rw [heq]
    refine ⟨_, hy', ?_, ?_⟩
    · intro j hj k hk he
      rcases mem_insert.mp hj with rfl | hj
      · by_cases e : k = j
        · exact e.symm
        rw [Function.update_self, Function.update_of_ne e] at he
        exact (hxy k ((mem_insert.mp hk).resolve_left e) he).elim
      have hji : j ≠ i := fun e => by subst j; simp [U, his] at hj
      rw [Function.update_of_ne hji] at he
      rcases mem_insert.mp hk with rfl | hk
      · rw [Function.update_self] at he
        exact (hxy j hj he.symm).elim
      have hki : k ≠ i := fun e => by subst k; simp [U, his] at hk
      rw [Function.update_of_ne hki] at he
      exact hinj hj hk he
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using hya
      have hji : j ≠ i := fun e => by subst j; simp [U, his] at hj
      rw [Function.update_of_ne hji]
      exact hallow j hj

variable {r : Fin m → ℕ} {P : (Fin m → Fin n) → ℚ} {C D : CNFClause}

-- The other pigeons have enough allowed holes for the extension argument, even
-- after losing 4a holes to overlaps. Only heavy pigeons need to be placed in advance.
private noncomputable def heavy (G : Neighbourhoods m n) (r : Fin m → ℕ) (a : ℕ)
    (C : CNFClause) :=
  univ.filter fun i => (allowed G C i).card < r i + 4 * a

private theorem parentSize {v : ℕ} (h : ∀ l ∈ D, l.1 ≠ v → l ∈ C) :
    (heavy G r a D).card ≤ (heavy G r a C).card + 1 := by
  let U := heavy G r a D \ heavy G r a C
  have hv (i) (hi : i ∈ U) : i.val = v.unpair.1 := by
    by_contra hn
    have hsub : allowed G C i ⊆ allowed G D i := by
      intro y hy
      obtain ⟨hg, hy⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hg, fun z b hz => hy z b (h _ hz ?_)⟩
      change edgeVariable m n i z ≠ v
      rintro rfl
      simp [edgeVariable] at hn
    obtain ⟨hd, hc⟩ := mem_sdiff.mp hi
    exact hc (mem_filter.mpr ⟨mem_univ _, (card_le_card hsub).trans_lt (mem_filter.mp hd).2⟩)
  have hu : U.card ≤ 1 := card_le_one.mpr fun i hi j hj => Fin.ext ((hv i hi).trans (hv j hj).symm)
  have he : heavy G r a D ⊆ U ∪ heavy G r a C := by
    rw [sdiff_union_self_eq_union]
    exact subset_union_left
  exact (card_le_card he).trans ((card_union_le _ _).trans (by omega))

private def Blocked (G : Neighbourhoods m n) (t : ℕ) (P : (Fin m → Fin n) → ℚ)
    (C : CNFClause) : Prop :=
  ∃ S : Finset (Fin m), S.card ≤ 2 * t ∧ ¬ Witness G P C S

private theorem inputBlocked (ht : 0 < t) (hc : C ∈ functionalPigeonholeCNF m n G) :
    Blocked G t P C := by
  simp only [functionalPigeonholeCNF, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, mem_toList, mem_filter, decide_eq_true_eq] at hc
  rcases hc with (⟨i, _, rfl⟩ | ⟨i, _, h, _, z, ⟨_, hlt⟩, rfl⟩) |
    ⟨i, _, h, _, j, ⟨_, hlt, _⟩, rfl⟩
  · refine ⟨{i}, by simp; omega, ?_⟩
    rintro ⟨x, _, _, hx⟩
    obtain ⟨hy, hm⟩ := mem_filter.mp (hx i (by simp))
    exact hm (x i) true (List.mem_map.mpr ⟨_, mem_toList.mpr hy, rfl⟩) (by simp)
  · refine ⟨{i}, by simp; omega, ?_⟩
    rintro ⟨x, _, _, hx⟩
    have h1 := (mem_filter.mp (hx i (by simp))).2
    have h2 : x i = h := by simpa using h1 h false (by simp)
    have h3 : x i = z := by simpa using h1 z false (by simp)
    exact hlt.ne (h2.symm.trans h3)
  · refine ⟨{i, j}, (card_insert_le _ _).trans (by simp; omega), ?_⟩
    rintro ⟨x, _, hinj, hx⟩
    have h2 : x i = h := by
      simpa using (mem_filter.mp (hx i (by simp))).2 h false (by simp)
    have h3 : x j = h := by
      simpa using (mem_filter.mp (hx j (by simp))).2 h false (by simp)
    exact hlt.ne (hinj (by simp) (by simp) (h2.trans h3.symm))

private theorem conflict {S U : Finset (Fin m)} {x : Fin m → Fin n}
    (hp : P x ≠ 0) (hi : Set.InjOn x ↑U) (hs : S ⊆ U) (hb : ¬ Witness G P D S)
    (hx : ∀ i ∈ U, x i ∈ allowed G C i) :
    ∃ i h b, (edgeVariable m n i h, b) ∈ D ∧ (edgeVariable m n i h, b) ∉ C ∧
      decide (x i = h) = b := by
  by_contra! h
  refine hb ⟨x, hp, hi.mono (coe_subset.mpr hs), fun i hmem => ?_⟩
  obtain ⟨hg, hy⟩ := mem_filter.mp (hx i (hs hmem))
  exact mem_filter.mpr ⟨hg, fun z b hz he => h i z b hz (fun hc => hy z b hc he) he⟩

private theorem enlarge (hd : ∀ i, (G i).card = d) (hp : Flexible r P)
    {S : Finset (Fin m)} (hs : Stable G d a t S) (hsub : heavy G r a C ⊆ S)
    (hw : Witness G P C S) (U : Finset (Fin m)) (hu : U.card ≤ 6 * t) :
    Witness G P C (S ∪ U) := by
  have hl (i) (hi : i ∉ S) : r i + 4 * a ≤ (allowed G C i).card :=
    le_of_not_gt fun h => hi (hsub (mem_filter.mpr ⟨mem_univ _, h⟩))
  have he := extend hd hp hs hl hw (U \ S) ((card_le_card sdiff_subset).trans hu)
    sdiff_disjoint
  rwa [union_comm, sdiff_union_self_eq_union, union_comm] at he

-- Every line with at most 2t heavy pigeons is blocked on a set of size at most 2t.
-- For a line with at most t heavy pigeons, extend a putative witness to both parents'
-- blocking sets. The same matching cannot make the two opposite pivot literals true.
private theorem noRefutation (hd : ∀ i, (G i).card = d) (ha : 0 < a) (ht : 0 < t)
    (hex : Expands G d a t) (hr : ∀ i, r i + 4 * a ≤ d) (hp : Flexible r P)
    (hn : ∃ x, P x ≠ 0) {π : List CNFClause}
    (hπ : (functionalPigeonholeCNF m n G).IsResolutionRefutation π)
    (hb : ∀ C ∈ π, t < (heavy G r a C).card → ¬ Witness G P C (heavy G r a C)) :
    False := by
  have key (i : ℕ) (hi : i < π.length) :
      (heavy G r a π[i]).card ≤ 2 * t → Blocked G t P π[i] := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hsize
      by_cases hsmall : (heavy G r a π[i]).card ≤ t
      · obtain ⟨S, hsub, hs⟩ := closeSet hd ha hex _ hsmall
        have earlier (D) (hD : D ∈ π.take i) (v : ℕ)
            (h : ∀ l ∈ D, l.1 ≠ v → l ∈ π[i]) : Blocked G t P D := by
          have hcard := parentSize (G := G) (r := r) (a := a) h
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hD
          rw [List.length_take] at hj
          rw [List.getElem_take] at hcard ⊢
          exact ih j (lt_of_lt_of_le hj (min_le_left _ _)) _ (by omega)
        rcases hπ.1 i hi with hc | ⟨v, D, hD, E, hE, _, _, he⟩ | ⟨D, hD, h⟩
        · exact inputBlocked ht hc
        · obtain ⟨A, hA, hdA⟩ := earlier D hD v fun l hl hv => he.symm ▸
            CNFClause.mem_resolvent.mpr (.inl ⟨hl, fun e => hv (congrArg Prod.fst e)⟩)
          obtain ⟨B, hB, heB⟩ := earlier E hE v fun l hl hv => he.symm ▸
            CNFClause.mem_resolvent.mpr (.inr ⟨hl, fun e => hv (congrArg Prod.fst e)⟩)
          refine ⟨S, hs.1, fun hw => ?_⟩
          obtain ⟨x, hx, hinj, hx'⟩ := enlarge hd hp hs hsub hw (A ∪ B)
            ((card_union_le _ _).trans (by omega))
          obtain ⟨j, y, b, hj, hnD, hy⟩ := conflict hx hinj
            (subset_union_left.trans subset_union_right) hdA hx'
          obtain ⟨k, z, c, hk, hnE, hz⟩ := conflict hx hinj
            (subset_union_right.trans subset_union_right) heB hx'
          rw [he, CNFClause.mem_resolvent] at hnD hnE
          have e1 : (edgeVariable m n j y, b) = (v, true) :=
            Classical.byContradiction fun h => hnD (.inl ⟨hj, h⟩)
          have e2 : (edgeVariable m n k z, c) = (v, false) :=
            Classical.byContradiction fun h => hnE (.inr ⟨hk, h⟩)
          simp only [Prod.mk.injEq] at e1 e2
          have e := Nat.pair_eq_pair.mp (e1.1.trans e2.1.symm)
          rw [Fin.ext e.1, Fin.ext e.2, hz, e2.2, e1.2] at hy
          contradiction
        · obtain ⟨A, hA, hdA⟩ := earlier D hD 0 fun l hl _ => h l hl
          refine ⟨S, hs.1, fun hw => ?_⟩
          obtain ⟨x, hx, hinj, hx'⟩ := enlarge hd hp hs hsub hw A (by omega)
          obtain ⟨_, _, _, h1, h2, _⟩ := conflict hx hinj subset_union_right hdA hx'
          exact h2 (h _ h1)
      · exact ⟨_, hsize, hb _ (List.getElem_mem hi) (by omega)⟩
  have he : heavy G r a [] = ∅ := by
    ext i
    simp [heavy, allowed, hd, hr i]
  obtain ⟨i, hi, hc⟩ := List.getElem_of_mem (List.mem_of_getLast? hπ.2)
  have hlast := key i hi
  rw [hc, he] at hlast
  obtain ⟨A, hA, hno⟩ := hlast (by simp)
  have hs : Stable G d a t ∅ := by
    refine ⟨by simp, fun U _ hu => ?_⟩
    simpa using (hex U (by omega)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show a ≤ 2 * a by omega)) _)
  obtain ⟨x, hx⟩ := hn
  have hw : Witness G P [] ∅ := ⟨x, hx, by simp, by simp⟩
  apply hno
  simpa using enlarge hd hp hs (by rw [he]) hw A (by omega)

-- Keep all allowed values in coordinates with fewer than r i choices. Elsewhere
-- flexibility lets us move into the original grid without imposing further conditions.
private noncomputable def box (G : Neighbourhoods m n) (R : Neighbourhoods m n)
    (C : CNFClause) (i : Fin m) :=
  if (allowed G C i).card < (R i).card then allowed G C i else R i

private theorem meetsBox {R : Neighbourhoods m n}
    (hp : Flexible (fun i => (R i).card) P)
    (hw : Witness G P C (heavy G (fun i => (R i).card) a C)) :
    ∃ x ∈ Fintype.piFinset (box G R C), P x ≠ 0 := by
  let A := univ.filter fun i => (allowed G C i).card < (R i).card
  have aux (S : Finset (Fin m)) : ∃ x, P x ≠ 0 ∧ ∀ i ∈ A ∪ S, x i ∈ box G R C i := by
    induction S using Finset.induction_on with
    | empty =>
      rw [union_empty]
      obtain ⟨x, hx, _, h⟩ := hw
      refine ⟨x, hx, fun i hi => ?_⟩
      have hi' := (mem_filter.mp hi).2
      rw [box, ite_eq_left hi']
      exact h i (mem_filter.mpr ⟨mem_univ _, hi'.trans_le (Nat.le_add_right _ _)⟩)
    | @insert i S _ ih =>
      obtain ⟨x, hx, h⟩ := ih
      rw [union_insert]
      by_cases hi : i ∈ A
      · rw [insert_eq_of_mem (mem_union_left _ hi)]
        exact ⟨x, hx, h⟩
      have he : box G R C i = R i := ite_eq_right fun hh => hi (mem_filter.mpr ⟨mem_univ _, hh⟩)
      obtain ⟨y, hy, hne⟩ := hp x hx i (R i) le_rfl
      refine ⟨_, hne, fun j hj => ?_⟩
      by_cases e : j = i
      · subst j
        simpa [he] using hy
      rw [Function.update_of_ne e]
      exact h j ((mem_insert.mp hj).resolve_left e)
  obtain ⟨x, hx, h⟩ := aux univ
  exact ⟨x, Fintype.mem_piFinset.mpr fun i => h i (by simp), hx⟩

private noncomputable def charge (a r w : ℕ) (y : ℝ) : ℝ :=
  (min w r : ℕ) * (if w < r + 4 * a then Real.exp y else 1 : ℝ)

private theorem charge_nonneg (a r w : ℕ) (y : ℝ) : 0 ≤ charge a r w y := by
  unfold charge
  split <;> positivity

-- If the boxes for lines with more than t heavy pigeons covered fewer points than
-- the size of the grid, interpolation would give the polynomial in noRefutation.
private theorem cover (hd : ∀ i, (G i).card = d) (ha : 0 < a) (ht : 0 < t)
    (hex : Expands G d a t) (hr : ∀ i, r i + 4 * a ≤ d)
    {π : List CNFClause} (hπ : (functionalPigeonholeCNF m n G).IsResolutionRefutation π)
    {y : ℝ} (hy : 0 ≤ y) :
    (∏ i, (r i : ℝ)) * Real.exp (t * y) ≤
      ∑ C ∈ π.toFinset, ∏ i, charge a (r i) (allowed G C i).card y := by
  classical
  choose R hsub hR using fun i =>
    exists_subset_card_eq (s := G i) (n := r i) (by
      rw [hd]
      exact (Nat.le_add_right _ _).trans (hr i))
  let F := π.toFinset.filter fun C => t < (heavy G r a C).card
  let B := F.biUnion fun C => Fintype.piFinset (box G R C)
  have hcard : (Fintype.piFinset R).card ≤ B.card := by
    by_contra! h
    obtain ⟨P, hp, hn, hz⟩ := interpolate R B h
    simp only [hR] at hp
    apply noRefutation hd ha ht hex hr hp hn hπ
    intro C hC hw hW
    obtain ⟨x, hx, hx'⟩ := meetsBox (R := R) (G := G) (C := C) (a := a)
      (by simpa only [hR] using hp) (by simpa only [hR] using hW)
    exact hx' (hz x (mem_biUnion.mpr
      ⟨C, mem_filter.mpr ⟨List.mem_toFinset.mpr hC, hw⟩, hx⟩))
  rw [Fintype.card_piFinset] at hcard
  simp only [hR] at hcard
  have hub : (∏ i, (r i : ℝ)) ≤ ∑ C ∈ F, ((Fintype.piFinset (box G R C)).card : ℝ) := by
    exact_mod_cast hcard.trans (card_biUnion_le (s := F)
      (t := fun C => Fintype.piFinset (box G R C)))
  refine (mul_le_mul_of_nonneg_right hub (Real.exp_pos _).le).trans ?_
  rw [sum_mul]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun C _ _ => prod_nonneg fun _ _ => charge_nonneg ..)
  intro C hC
  have hc : t < (heavy G r a C).card := (mem_filter.mp hC).2
  have hbox (i) : (box G R C i).card = min (allowed G C i).card (r i) := by
    unfold box
    rw [hR]
    split
    · omega
    · rw [hR]; omega
  simp only [Fintype.card_piFinset, Nat.cast_prod, hbox, charge, prod_mul_distrib]
  rw [← prod_filter, prod_const, ← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc.le) hy))
    (prod_nonneg fun _ _ => Nat.cast_nonneg _)

private def level (a j : ℕ) := 1 + 4 * a * j

private theorem level_bound (had : 1 + 4 * a * a ≤ d) {j : ℕ} (hj : j < a) :
    level a j + 4 * a ≤ d := by
  unfold level
  have := Nat.mul_le_mul_left (4 * a) (show j + 1 ≤ a from hj)
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

-- Give level j weight x^j. A heavy pigeon at this level costs at most x extra,
-- but its allowed set has size strictly below the next level. That saves at least
-- one unit there. The weighted differences telescope, leaving an error at most x^a.
private theorem averageCharge (had : 1 + 4 * a * a ≤ d) {x y : ℝ} (hx : 0 ≤ x)
    (hy : d * (Real.exp y - 1) ≤ x) (hy' : 0 ≤ y) (w : ℕ) :
    ∑ j ∈ range a, x ^ j * charge a (level a j) w y ≤
      (∑ j ∈ range a, x ^ j * (level a j : ℝ)) + x ^ a := by
  let f (j : ℕ) := if w < level a j then x ^ j else 0
  have step (j : ℕ) (hj : j ∈ range a) :
      x ^ j * charge a (level a j) w y ≤
        x ^ j * (level a j : ℝ) + (f (j + 1) - f j) := by
    have he : level a (j + 1) = level a j + 4 * a := by simp [level, mul_add, add_assoc]
    have hr := level_bound had (mem_range.mp hj)
    simp only [f, he, charge]
    by_cases hw : w < level a j + 4 * a
    · simp only [hw, ↓reduceIte, pow_succ]
      have hw' : ((min w (level a j) : ℕ) : ℝ) ≤ d := by
        exact_mod_cast (min_le_right _ _).trans (show level a j ≤ d by omega)
      have h := (mul_le_mul_of_nonneg_right hw'
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hy'))).trans hy
      by_cases hlt : w < level a j
      · rw [ite_eq_left hlt, min_eq_left hlt.le]
        rw [min_eq_left hlt.le] at h
        have hle : (w : ℝ) + 1 ≤ level a j := by exact_mod_cast hlt
        apply le_trans (mul_le_mul_of_nonneg_left
          (show (w : ℝ) * Real.exp y ≤ level a j + (x - 1) by linarith) (pow_nonneg hx j))
        exact le_of_eq (by ring)
      · rw [ite_eq_right hlt, min_eq_right (le_of_not_gt hlt)]
        rw [min_eq_right (le_of_not_gt hlt)] at h
        apply le_trans (mul_le_mul_of_nonneg_left
          (show (level a j : ℝ) * Real.exp y ≤ level a j + x by linarith) (pow_nonneg hx j))
        exact le_of_eq (by ring)
    · have hw' : level a j ≤ w := by omega
      simp [hw, hw'.not_gt, min_eq_right hw']
  have h := sum_le_sum step
  rw [sum_add_distrib, sum_range_sub] at h
  refine h.trans (add_le_add_right ?_ _)
  have ha : f a ≤ x ^ a := by unfold f; split <;> simp [hx]
  have h0 : 0 ≤ f 0 := by unfold f; split <;> simp
  linarith

-- Sum the covering inequality over all independent assignments of levels. The
-- resulting products of single-coordinate sums are bounded using averageCharge.
private theorem lengthBound (hd : ∀ i, (G i).card = d) (ha : 0 < a) (ht : 0 < t)
    (hex : Expands G d a t) (had : 1 + 4 * a * a ≤ d)
    {π : List CNFClause} (hπ : (functionalPigeonholeCNF m n G).IsResolutionRefutation π)
    {x y : ℝ} (hx : 0 ≤ x) (hy : d * (Real.exp y - 1) ≤ x) (hy' : 0 ≤ y) :
    Real.exp (t * y - m * x ^ a) ≤ π.length := by
  let J := fun _ : Fin m => range a
  let v (j : ℕ) := x ^ j * (level a j : ℝ)
  let Z := ∑ j ∈ range a, v j
  have hz : 1 ≤ Z := by
    have h := single_le_sum (f := v) (s := range a)
      (fun i _ => mul_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) (mem_range.mpr ha)
    simpa [v, level, Z] using h
  have hz' : 0 < Z := by linarith
  let u (C : CNFClause) (i : Fin m) (j : ℕ) :=
    x ^ j * charge a (level a j) (allowed G C i).card y
  have hc (C : CNFClause) :
      ∑ z ∈ Fintype.piFinset J, ∏ i, u C i (z i) ≤ Z ^ m * Real.exp (m * x ^ a) := by
    rw [← prod_univ_sum J (u C)]
    calc
      _ ≤ ∏ _i : Fin m, (Z + x ^ a) := by
        refine prod_le_prod₀ (fun i _ => sum_nonneg fun j _ =>
          mul_nonneg (pow_nonneg hx j) (charge_nonneg ..)) ?_
        exact fun i _ => averageCharge had hx hy hy' _
      _ ≤ (Z * Real.exp (x ^ a)) ^ m := by
        rw [prod_const, card_univ, Fintype.card_fin]
        apply pow_le_pow_left₀ (by positivity)
        have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x ^ a)) hz'.le
        nlinarith [mul_le_mul_of_nonneg_right hz (pow_nonneg hx a)]
      _ = _ := by rw [mul_pow, Real.exp_nat_mul]
  have hZ : Z ^ m = ∑ z ∈ Fintype.piFinset J, ∏ i, v (z i) := by
    simpa [J, Z] using prod_univ_sum J (fun _ j => v j)
  have total : Z ^ m * Real.exp (t * y) ≤
      (π.length : ℝ) * (Z ^ m * Real.exp (m * x ^ a)) := by
    calc
      _ ≤ ∑ z ∈ Fintype.piFinset J, ∑ C ∈ π.toFinset, ∏ i, u C i (z i) := by
        rw [hZ, sum_mul]
        refine sum_le_sum fun z hzj => ?_
        have hr (i) := level_bound had (mem_range.mp (Fintype.mem_piFinset.mp hzj i))
        have hcov := cover hd ha ht hex (r := fun i => level a (z i)) hr hπ hy'
        have hw : 0 ≤ ∏ i, x ^ z i := prod_nonneg fun i _ => pow_nonneg hx _
        simp only [v, u, prod_mul_distrib, mul_assoc, ← mul_sum]
        exact mul_le_mul_of_nonneg_left hcov hw
      _ ≤ ∑ _C ∈ π.toFinset, Z ^ m * Real.exp (m * x ^ a) := by
        rw [sum_comm]
        exact sum_le_sum fun C _ => hc C
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr π.toFinset_card_le) (by positivity)
  rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
  apply le_of_mul_le_mul_left _ (pow_pos hz' m)
  exact total.trans_eq (by ring)

private theorem choicesCard (m n d : ℕ) :
    (graphChoices m n d).card = (n.choose d) ^ m := by
  simp [graphChoices, Fintype.card_piFinset, card_powersetCard]

private def restrictedChoices (S : Finset (Fin m)) (H : Finset (Fin n)) (d : ℕ) :=
  Fintype.piFinset fun i => (if i ∈ S then H else univ).powersetCard d

private theorem countRestricted (S : Finset (Fin m)) (H : Finset (Fin n))
    (hd : d ≤ n) :
    ((restrictedChoices S H d).card : ℝ) =
      ((H.card.choose d : ℝ) / n.choose d) ^ S.card * (graphChoices m n d).card := by
  have hn : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos hd
  have he (i : Fin m) :
      (((if i ∈ S then H else univ).powersetCard d).card : ℝ) =
        (if i ∈ S then (H.card.choose d : ℝ) / n.choose d else 1) * n.choose d := by
    split <;> simp [card_powersetCard, hn.ne']
  rw [restrictedChoices, Fintype.card_piFinset, Nat.cast_prod, choicesCard, Nat.cast_pow]
  simp_rw [he]
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_const, card_univ,
    Fintype.card_fin]

private theorem ratioChoices {b : ℕ} (hn : 0 < n) (hd : 2 * d ≤ n) :
    (b.choose d : ℝ) / n.choose d ≤ (2 * ((b : ℝ) / n)) ^ d := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnd : (0 : ℝ) < n.choose d := by exact_mod_cast Nat.choose_pos (show d ≤ n by omega)
  rw [div_le_iff₀ hnd]
  refine (Nat.choose_le_pow_div d b).trans ?_
  have he : (n : ℝ) / 2 ≤ (↑(n + 1 - d) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show n ≤ (n + 1 - d) * 2 by omega)
  calc
    _ = (2 * ((b : ℝ) / n)) ^ d * (((n : ℝ) / 2) ^ d / d.factorial) := by
      rw [← mul_div_assoc, ← mul_pow]
      congr 2
      field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (Nat.pow_le_choose d n)
      gcongr

private theorem chooseExp (b : ℕ) (hn : 0 < n) :
    (n.choose b : ℝ) * ((b : ℝ) / n) ^ b ≤ Real.exp b := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div b n)
    (by positivity : 0 ≤ ((b : ℝ) / n) ^ b)).trans ?_
  rw [div_mul_eq_mul_div, ← mul_pow, mul_div_cancel₀ _ hn'.ne']
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

private theorem smallUnionBound {s b : ℕ} (hn : 0 < n) (hd : 2 * d ≤ n)
    (hb : b + a * s = d * s) :
    (m.choose s : ℝ) * (n.choose b : ℝ) * ((b.choose d : ℝ) / n.choose d) ^ s ≤
      ((m : ℝ) * 2 ^ d * Real.exp d * ((b : ℝ) / n) ^ a) ^ s := by
  have hm : (m.choose s : ℝ) ≤ (m : ℝ) ^ s := by exact_mod_cast Nat.choose_le_pow _ _
  have he : Real.exp b ≤ Real.exp d ^ s := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp, mul_comm]
    exact_mod_cast (show b ≤ d * s by omega)
  calc
    _ ≤ (m : ℝ) ^ s * (n.choose b : ℝ) * ((2 * ((b : ℝ) / n)) ^ d) ^ s := by
      gcongr
      exact ratioChoices hn hd
    _ = (m : ℝ) ^ s * (2 ^ d) ^ s *
        ((n.choose b : ℝ) * ((b : ℝ) / n) ^ b) * (((b : ℝ) / n) ^ a) ^ s := by
      rw [mul_pow (2 : ℝ), mul_pow, ← pow_mul ((b : ℝ) / n), ← hb, pow_add, pow_mul]
      ring
    _ ≤ _ := by
      simp only [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((chooseExp b hn).trans he) (by positivity)) (by positivity)

-- A violation on s pigeons fits all their neighbours into some (d - a) * s holes.
private def badAt (m n d a s : ℕ) : Finset (Neighbourhoods m n) :=
  ((univ : Finset (Fin m)).powersetCard s).biUnion fun S =>
    ((univ : Finset (Fin n)).powersetCard ((d - a) * s)).biUnion fun H =>
      restrictedChoices S H d

private theorem badAtCard {s : ℕ} (hn : 0 < n) (hd : 2 * d ≤ n) (ha : a ≤ d) :
    ((badAt m n d a s).card : ℝ) ≤
      ((m : ℝ) * 2 ^ d * Real.exp d * (((d - a) * s : ℕ) / (n : ℝ)) ^ a) ^ s *
        (graphChoices m n d).card := by
  let b := (d - a) * s
  let U := (univ : Finset (Fin m)).powersetCard s
  let V := (univ : Finset (Fin n)).powersetCard b
  have hb : b + a * s = d * s := by rw [← add_mul, Nat.sub_add_cancel ha]
  let q := ((b.choose d : ℝ) / n.choose d) ^ s * (graphChoices m n d).card
  calc
    _ ≤ ∑ S ∈ U, ∑ H ∈ V, ((restrictedChoices S H d).card : ℝ) := by
      have h : (badAt m n d a s).card ≤ ∑ S ∈ U, ∑ H ∈ V, (restrictedChoices S H d).card :=
        card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
      exact_mod_cast h
    _ = ∑ _S ∈ U, ∑ _H ∈ V, q := by
      refine sum_congr rfl fun S hS => sum_congr rfl fun H hH => ?_
      rw [countRestricted _ _ (by omega), (mem_powersetCard.mp hS).2, (mem_powersetCard.mp hH).2]
    _ = ((m.choose s : ℝ) * n.choose b * ((b.choose d : ℝ) / n.choose d) ^ s) *
          (graphChoices m n d).card := by
      simp [U, V, card_powersetCard, q, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (smallUnionBound hn hd hb) (Nat.cast_nonneg _)

private theorem degreeOfMem (hg : G ∈ graphChoices m n d) (i) : (G i).card = d :=
  (mem_powersetCard.mp (Fintype.mem_piFinset.mp hg i)).2

private theorem expandsOutside (hg : G ∈ graphChoices m n d)
    (hsize : d * (8 * t) ≤ n) (ha : a ≤ d)
    (hout : G ∉ (range (8 * t)).biUnion fun j => badAt m n d a (j + 1)) :
    Expands G d a t := by
  intro S hs
  by_contra! h
  have hpos : 0 < S.card := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have he : (d - a) * S.card + a * S.card = d * S.card := by
    rw [← add_mul, Nat.sub_add_cancel ha]
  have hle : d * S.card ≤ n := (Nat.mul_le_mul_left _ hs).trans hsize
  obtain ⟨H, hH, hsub, hcard⟩ := exists_subsuperset_card_eq
    (subset_univ (S.biUnion G)) (n := (d - a) * S.card) (by omega) (by simp; omega)
  apply hout
  refine mem_biUnion.mpr ⟨S.card - 1, mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel hpos]
  refine mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
    mem_biUnion.mpr ⟨H, mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩⟩
  refine Fintype.mem_piFinset.mpr fun i => mem_powersetCard.mpr ⟨?_, degreeOfMem hg i⟩
  split
  next hi => exact fun x hx => hH (mem_biUnion.mpr ⟨i, hi, hx⟩)
  exact subset_univ _

private theorem probabilityBounds (hd : d ≤ n) (B : Finset (Neighbourhoods m n))
    {L z : ℝ} (hb : (B.card : ℝ) ≤ z * (graphChoices m n d).card)
    (hl : ∀ G ∈ graphChoices m n d, G ∉ B →
      ∀ π, (functionalPigeonholeCNF m n G).IsResolutionRefutation π → L ≤ (π.length : ℝ)) :
    1 - z ≤ longRefutationProbability m n d L ∧ longRefutationProbability m n d L ≤ 1 := by
  classical
  let U := graphChoices m n d
  let W := U.filter fun G => ∀ π, (functionalPigeonholeCNF m n G).IsResolutionRefutation π →
      L ≤ (π.length : ℝ)
  have hpos : 0 < (U.card : ℝ) := by
    have h := Nat.pow_pos (Nat.choose_pos hd) (n := m)
    rw [show U = _ from rfl, choicesCard]
    exact_mod_cast h
  have hu : U ⊆ W ∪ B := by
    intro G hg
    by_cases h : G ∈ B
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_filter.mpr ⟨hg, hl G hg h⟩)
  have h1 : (U.card : ℝ) ≤ W.card + (B.card : ℝ) := by
    exact_mod_cast (card_le_card hu).trans (card_union_le _ _)
  have h2 : (W.card : ℝ) ≤ U.card := by exact_mod_cast card_le_card (filter_subset _ U)
  change (B.card : ℝ) ≤ z * U.card at hb
  change 1 - z ≤ (W.card : ℝ) / U.card ∧ (W.card : ℝ) / U.card ≤ 1
  rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
  constructor <;> linarith

private theorem highProbability (hn : 0 < n) (hd : 2 * d ≤ n) (ha : a ≤ d)
    (hsize : d * (8 * t) ≤ n)
    (hsmall : (m : ℝ) * 2 ^ d * Real.exp d * ((d * (8 * t) : ℕ) / (n : ℝ)) ^ a ≤
      1 / (n : ℝ))
    {L : ℝ} (hl : ∀ G ∈ graphChoices m n d, Expands G d a t →
      ∀ π, (functionalPigeonholeCNF m n G).IsResolutionRefutation π → L ≤ (π.length : ℝ)) :
    1 - 8 * (t : ℝ) / n ≤ longRefutationProbability m n d L ∧
      longRefutationProbability m n d L ≤ 1 := by
  apply probabilityBounds (by omega)
    ((range (8 * t)).biUnion fun j => badAt m n d a (j + 1)) _
    (fun G hg hout => hl G hg (expandsOutside hg hsize ha hout))
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
  calc
    _ ≤ ∑ j ∈ range (8 * t), ((badAt m n d a (j + 1)).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _j ∈ range (8 * t), 1 / (n : ℝ) * (graphChoices m n d).card := by
      refine sum_le_sum fun j hj => (badAtCard hn hd ha).trans ?_
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      refine le_trans ?_ (pow_le_of_le_one (by positivity) h2 (Nat.succ_ne_zero j))
      apply pow_le_pow_left₀ (by positivity)
      refine le_trans ?_ hsmall
      have := mem_range.mp hj
      have he : j + 1 ≤ 8 * t := by omega
      gcongr
      omega
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_range]
      push_cast
      ring

private theorem twoLines (hd : 0 < d) (hg : G ∈ graphChoices m n d)
    {π : List CNFClause} (hπ : (functionalPigeonholeCNF m n G).IsResolutionRefutation π) :
    2 ≤ π.length := by
  have hpos := List.length_pos_of_mem (List.mem_of_getLast? hπ.2)
  by_contra! h
  obtain ⟨C, rfl⟩ := List.length_eq_one_iff.mp (show π.length = 1 by omega)
  have he : C = [] := by simpa using hπ.2
  subst C
  have h0 := hπ.1 0 hpos
  obtain ⟨i, hi⟩ : ∃ i, G i = ∅ := by
    simpa [CNF.IsResolutionStep, functionalPigeonholeCNF] using h0
  exact hd.ne (by simpa [hi] using degreeOfMem hg i)

private theorem boundedExponent (hd : 0 < d) {ε : ℝ} (hε : 1 ≤ ε) :
    Tendsto (fun n : ℕ => longRefutationProbability (n ^ m) n d
      (Real.exp (Real.log 2 * (n : ℝ) ^ (1 - ε)))) atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop d] with n hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hd.trans_le hn
  have hl : Real.exp (Real.log 2 * (n : ℝ) ^ (1 - ε)) ≤ 2 := by
    have hp := Real.rpow_le_rpow_of_exponent_le hn' (show 1 - ε ≤ 0 by linarith)
    rw [Real.rpow_zero] at hp
    exact (Real.exp_le_exp.mpr (mul_le_of_le_one_right
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hp)).trans_eq (Real.exp_log (by norm_num))
  obtain ⟨h1, h2⟩ := probabilityBounds (m := n ^ m) hn ∅ (z := 0) (by simp)
    (L := Real.exp (Real.log 2 * (n : ℝ) ^ (1 - ε))) fun G hg _ _ hπ =>
      hl.trans (by exact_mod_cast twoLines hd hg hπ)
  rw [sub_zero] at h1
  exact le_antisymm h1 h2

private theorem chargeParameter {x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    d * (Real.exp (x / (2 * d)) - 1) ≤ x := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let y := x / (2 * d)
  have hy : 0 ≤ y := by unfold y; positivity
  have hy' : y ≤ 1 / 2 := by
    unfold y
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
    linarith
  have h : Real.exp y ≤ 1 + 2 * y := by
    refine (Real.exp_bound_div_one_sub_of_interval hy (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith : 0 < 1 - y)]
    nlinarith
  calc
    _ ≤ d * (2 * y) := mul_le_mul_of_nonneg_left (by change Real.exp y - 1 ≤ _; linarith)
        (Nat.cast_nonneg _)
    _ = x := by unfold y; field_simp

private theorem graphEstimate {x : ℝ} (hn : 0 < n)
    (hx : 0 ≤ x) (ht : (t : ℝ) ≤ 2 * n * x) (hs : 16 * d * x ≤ 1)
    (hc : 2 ^ d * Real.exp d * (16 * d) ^ a ≤ (n : ℝ))
    (hm : (m : ℝ) * n ^ 2 * x ^ a ≤ 1) :
    d * (8 * t) ≤ n ∧
      (m : ℝ) * 2 ^ d * Real.exp d * ((d * (8 * t) : ℕ) / (n : ℝ)) ^ a ≤ 1 / (n : ℝ) ∧
      8 * (t : ℝ) / n ≤ 16 * x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (↑(d * (8 * t)) : ℝ) / n ≤ 16 * d * x := by
    rw [div_le_iff₀ hn']
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  refine ⟨?_, ?_, ?_⟩
  · have h := (div_le_iff₀ hn').mp (hb.trans hs)
    rw [one_mul] at h
    exact_mod_cast h
  · rw [le_div_iff₀ hn']
    calc
      _ ≤ (m : ℝ) * 2 ^ d * Real.exp d * (16 * d * x) ^ a * n := by gcongr
      _ = (m : ℝ) * n * (2 ^ d * Real.exp d * (16 * d) ^ a) * x ^ a := by
        rw [mul_pow]
        ring
      _ ≤ (m : ℝ) * n * n * x ^ a := by gcongr
      _ = (m : ℝ) * n ^ 2 * x ^ a := by ring
      _ ≤ _ := hm
  · rw [div_le_iff₀ hn']
    linarith

private theorem scaledBounds {x : ℝ} (hn : 0 < n) (hd : 2 * d ≤ n)
    (ha : 0 < a) (had : 1 + 4 * a * a ≤ d) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ht : 1 ≤ n * x) (hs : 16 * d * x ≤ 1)
    (hc : 2 ^ d * Real.exp d * (16 * d) ^ a ≤ (n : ℝ))
    (hm : (m : ℝ) * n ^ 2 * x ^ a ≤ 1) (hl : 4 * d ≤ (n : ℝ) * x * x) :
    1 - 16 * x ≤ longRefutationProbability m n d
        (Real.exp (1 / (4 * d) * ((n : ℝ) * x * x))) ∧
      longRefutationProbability m n d (Real.exp (1 / (4 * d) * ((n : ℝ) * x * x))) ≤ 1 := by
  let t := ⌈(n : ℝ) * x⌉₊
  have ht' : 0 < t := Nat.ceil_pos.mpr (by linarith)
  have hlow : (n : ℝ) * x ≤ t := Nat.le_ceil _
  have hup : (t : ℝ) ≤ 2 * n * x := by
    have : (t : ℝ) < n * x + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  obtain ⟨hsize, hsmall, herr⟩ := graphEstimate hn hx hup hs hc hm
  have hdp : 0 < d := by omega
  have had' : a ≤ d := by nlinarith
  have hh : (m : ℝ) * x ^ a ≤ 1 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine le_trans ?_ hm
    gcongr
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hn')
  have hlin : 1 / (4 * d) * ((n : ℝ) * x * x) ≤ t * (x / (2 * d)) - m * x ^ a := by
    have h1 : 1 ≤ 1 / (4 * d) * ((n : ℝ) * x * x) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      simpa using hl
    have h2 : 2 * (1 / (4 * d) * ((n : ℝ) * x * x)) ≤ t * (x / (2 * d)) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hlow hx]
    linarith
  have h := highProbability hn hd had' hsize hsmall
    (L := Real.exp (1 / (4 * d) * ((n : ℝ) * x * x))) fun G hg he _ hπ =>
      (Real.exp_le_exp.mpr hlin).trans
        (lengthBound (degreeOfMem hg) ha ht' he had hπ hx (chargeParameter hdp hx hx')
          (by positivity))
  exact ⟨(sub_le_sub_left herr 1).trans h.1, h.2⟩

private theorem parameters {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) (he : ε < 1) :
    ∃ a : ℕ, 0 < a ∧ 1 + 4 * a * a ≤ leftDegree k ε ∧ (k : ℝ) + 2 ≤ ε / 2 * a := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let z := 4 * (k : ℝ) / ε
  have hz : 2 ≤ z := (le_div_iff₀ hε).mpr (by linarith)
  have hz' : 0 < z := by linarith
  refine ⟨⌈z⌉₊, Nat.ceil_pos.mpr hz', ?_, ?_⟩
  · have hu : (⌈z⌉₊ : ℝ) ≤ z + 1 := (Nat.ceil_lt_add_one hz'.le).le
    have hd : (4 * z) ^ 2 ≤ (leftDegree k ε : ℝ) := by
      rw [show 4 * z = 16 * k / ε by unfold z; ring]
      exact Nat.le_ceil _
    have h : 1 + 4 * (⌈z⌉₊ : ℝ) * ⌈z⌉₊ ≤ (leftDegree k ε : ℝ) := by
      calc
        _ ≤ 1 + 4 * (z + 1) * (z + 1) := by gcongr
        _ ≤ (4 * z) ^ 2 := by nlinarith
        _ ≤ _ := hd
    exact_mod_cast h
  · have h := (div_le_iff₀ hε).mp (show 4 * (k : ℝ) / ε ≤ ⌈z⌉₊ from Nat.le_ceil _)
    linarith

-- With x = n^(-ε/2), the expansion estimate costs at most 16x in probability.
-- Taking t = ⌈n x⌉ gives an exponent proportional to n x² = n^(1-ε).
private theorem growingExponent {k : ℕ} {ε : ℝ} (hε : 0 < ε) (he : ε < 1)
    (ha : 0 < a) (had : 1 + 4 * a * a ≤ d) (hak : (k : ℝ) + 2 ≤ ε / 2 * a) :
    Tendsto (fun n : ℕ => longRefutationProbability (n ^ k) n d
      (Real.exp (1 / (4 * d) * (n : ℝ) ^ (1 - ε)))) atTop (nhds 1) := by
  let x (n : ℕ) := (n : ℝ) ^ (-(ε / 2))
  have hx : Tendsto x atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (half_pos hε)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ε)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr he)).comp tendsto_natCast_atTop_atTop
  have hs : ∀ᶠ n in atTop, 16 * d * x n ≤ 1 :=
    (hx.const_mul (16 * (d : ℝ))).eventually (ge_mem_nhds (by simp))
  have hbounds : ∀ᶠ n : ℕ in atTop,
      1 - 16 * x n ≤ longRefutationProbability (n ^ k) n d
          (Real.exp (1 / (4 * d) * (n : ℝ) ^ (1 - ε))) ∧
        longRefutationProbability (n ^ k) n d
          (Real.exp (1 / (4 * d) * (n : ℝ) ^ (1 - ε))) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 * d), hs,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop (2 ^ d * Real.exp d * (16 * d) ^ a)),
      hl.eventually (eventually_ge_atTop (4 * (d : ℝ)))] with n hn hd hsmall hc hlarge
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hpow : (n : ℝ) ^ (1 - ε) = (n : ℝ) * x n * x n := by
      conv_lhs => rw [show 1 - ε = 1 + -(ε / 2) + -(ε / 2) by ring]
      rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_one]
    have hx0 : 0 ≤ x n := Real.rpow_nonneg hn0.le _
    have hx1 : x n ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn' (show -(ε / 2) ≤ 0 by linarith)
    have ht : 1 ≤ (n : ℝ) * x n := by
      have hu := Real.rpow_le_rpow_of_exponent_le hn' (show (0 : ℝ) ≤ 1 + -(ε / 2) by linarith)
      rwa [Real.rpow_zero, Real.rpow_add hn0, Real.rpow_one] at hu
    have hm : (↑(n ^ k) : ℝ) * (n : ℝ) ^ 2 * x n ^ a ≤ 1 := by
      have hh := Real.rpow_le_rpow_of_exponent_le hn'
        (show (k : ℝ) + 2 + -(ε / 2) * a ≤ 0 by linarith)
      rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_mul_natCast hn0.le,
        Real.rpow_natCast, Real.rpow_two, Real.rpow_zero] at hh
      rw [Nat.cast_pow]
      exact hh
    rw [hpow] at hlarge ⊢
    exact scaledBounds hn hd ha had hx0 hx1 ht hsmall hc hm hlarge
  have hlim : Tendsto (fun n => 1 - 16 * x n) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hx.const_mul 16)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    (hbounds.mono fun _ h => h.1) (hbounds.mono fun _ h => h.2)

/-- For each integer `k ≥ 2` and real `ε > 0`, with `m = n^k` pigeons and left degree
`⌈(16k/ε)^2⌉`, the probability that every resolution refutation of the functional
pigeonhole CNF has at least `exp(c * n^(1-ε))` clause lines tends to one, for some real
`c > 0` independent of `n`. There are no clauses requiring a hole to be selected.
The sample space is nonempty and `m > n` for all sufficiently large `n`.

Source: S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov,
*Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching
Formulas over Sparse Graphs*, CCC 2020, Corollary 17 and the degree condition of
Corollary 15, §4.1, p. 28:14; clauses (1a)–(1c), p. 28:2; distribution and refutation
length in §2. https://doi.org/10.4230/LIPIcs.CCC.2020.28 -/
public theorem resolution_length_lower_bound (k : ℕ) (hk : 2 ≤ k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ =>
        longRefutationProbability (n ^ k) n (leftDegree k ε)
          (Real.exp (c * (n : ℝ) ^ (1 - ε)))) atTop (nhds 1) := by
  have hk' : 0 < k := by omega
  have hd : 0 < leftDegree k ε := Nat.ceil_pos.mpr (by positivity)
  by_cases he : ε < 1
  · obtain ⟨a, ha, had, hak⟩ := parameters hk hε he
    exact ⟨1 / (4 * leftDegree k ε), by positivity, growingExponent hε he ha had hak⟩
  · exact ⟨Real.log 2, Real.log_pos (by norm_num), boundedExponent hd (le_of_not_gt he)⟩

end MathlibExt.Logic.RandomFunctionalPigeonholeResolutionWanted
