/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
import MathlibExt.Combinatorics.SimpleGraph.DependentRandomChoice
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A power saving for the extremal number of a subdivided clique

Count paths of length two whose ends are in a candidate set. If every pair of a clique
has many common neighbours, the extension lemma gives the subdivision. Otherwise Turán's
bound in each neighbourhood leaves many paths on pairs of small positive codegree.
We use the same count twice: first to control the cost of dropping high-degree vertices,
then to choose successive branch vertices. At each choice we forbid a third branch in
any neighbourhood already containing two. This makes the middle vertices distinct.
The integer scales in this proof give a saving of `1/(4k + 6)`.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0,
record `UM-00002442`, `EP-1021`), CC BY 4.0. The problem is attributed to Erdős and
Simonovits; T. F. Bloom, *Erdős Problems*, https://www.erdosproblems.com/1021
(Problem #1021) (not read; unverified).

## Historical credits

The earlier ATLAS statement credits a saving of `6^(-k)` to Conlon and Lee (pp. 9122–9145)
(not read; unverified) and `1/(4k - 6)` to Janzer (Paper No. 3.3) (not read; unverified).
It also points to `formal-conjectures`, `ErdosProblems/1021.lean` (not read; unverified), and
`plby/lean-proofs`, `src/latest/ErdosProblems/Erdos1021.lean`, revision
`8822f7ddef30fadbd92e1c6ab4ed897af356af5e`, line 2359 (not read; unverified).
The proof here is independent of those formalizations.
-/

namespace MathlibExt.GraphTheory.CliqueSubdivisionExtremalErdosProblem1021Wanted

open SimpleGraph Finset

/-- The `1`-subdivision `G_k` of `K_k`: the bipartite graph between `{y₁, …, y_k}` (`Fin k`) and the
two-element subsets of `Fin k`, each subset joined to its two elements. -/
@[expose] public def cliqueSubdivision (k : ℕ) :
    SimpleGraph (Fin k ⊕ {p : Finset (Fin k) // p.card = 2}) :=
  SimpleGraph.fromRel fun x y => ∃ i p, x = Sum.inl i ∧ y = Sum.inr p ∧ i ∈ p.1

/-- Erdős Problem 1021: for every `k ≥ 3` there is `c_k > 0` with `ex(n, G_k) = O(n^{3/2 - c_k})`.
-/
@[expose] public def cliqueSubdivisionExtremalPowerSaving : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ => (SimpleGraph.extremalNumber n (cliqueSubdivision k) : ℝ))
      (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 2 - c))

private abbrev Pair (k : ℕ) := {p : Finset (Fin k) // p.card = 2}
private abbrev quota (k : ℕ) := k + Fintype.card (Pair k)

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

private abbrev joint (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x y : V) :=
  S.filter fun v => G.Adj v x ∧ G.Adj v y

private def Light (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (k : ℕ) (x y : V) :
    Prop := x ≠ y ∧ (joint G S x y).Nonempty ∧ #(joint G S x y) < quota k

-- A clique of high-codegree pairs in any set already suffices, by the bipartite
-- extension lemma. The quota allows the middle vertices to avoid all branches.
private lemma rich_free [Finite V] (hk : 3 ≤ k) (hf : (cliqueSubdivision k).Free G)
    (S D : Finset V) :
    (fromRel fun x y : D => quota k ≤ #(joint G S x y)).CliqueFree k := by
  classical
  let _ := Fintype.ofFinite V
  by_contra h
  obtain ⟨c⟩ := (not_cliqueFree_iff_top_isContained k).mp h
  let f := c.toEmbedding.trans (Function.Embedding.subtype (· ∈ D))
  let U := univ.map f
  have large (s : Finset V) (sub : s ⊆ U) (hs : #s = 2) :
      Fintype.card (Fin k) + Fintype.card (Pair k) ≤ #(G.commonNeighborFinsetOf s) := by
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hs
    obtain ⟨i, _, rfl⟩ := mem_map.mp (sub (show x ∈ {x, y} by simp))
    obtain ⟨j, _, rfl⟩ := mem_map.mp (sub (show y ∈ {f i, y} by simp))
    have e := c.toHom.map_rel' (show (completeGraph (Fin k)).Adj i j from mt (congrArg f) hxy)
    rw [Fintype.card_fin]
    rcases (fromRel_adj ..).mp e with ⟨_, h | h⟩
    all_goals
      refine h.trans (card_le_card ?_)
      intro v hv
      obtain ⟨_, a, b⟩ := mem_filter.mp hv
      suffices G.Adj (f i) v ∧ G.Adj (f j) v by simpa [commonNeighborFinsetOf]
      first | exact ⟨a.symm, b.symm⟩ | exact ⟨b.symm, a.symm⟩
  have bip : cliqueSubdivision k ≤ completeBipartiteGraph (Fin k) (Pair k) := by
    rintro (i | p) (j | q) h <;> simp [cliqueSubdivision, fromRel_adj] at h <;> simp
  have bounded (p : Pair k) : (cliqueSubdivision k).degree (.inr p) ≤ 2 := by
    rw [← card_neighborFinset_eq_degree]
    refine (card_le_card (t := p.val.map (Function.Embedding.inl : Fin k ↪ Fin k ⊕ Pair k))
      ?_).trans_eq ((card_map _).trans p.property)
    intro a h
    rw [mem_neighborFinset] at h
    rcases (fromRel_adj ..).mp h with ⟨_, ⟨_, _, e, _⟩ | ⟨i, q, rfl, e, hi⟩⟩
    · cases e
    cases e
    exact mem_map.mpr ⟨i, hi, rfl⟩
  obtain ⟨C, _⟩ := G.exists_copy_extending_of_common_neighbors (cliqueSubdivision k) U
    (by simp [U]; omega : 2 ≤ #U) large bip bounded f (fun i => mem_map_of_mem f (mem_univ i))
  exact hf ⟨C⟩

-- Apply Turán to the neighbours of v that are still candidates, counting the diagonal
-- among the missing ordered pairs. Non-diagonal missing pairs have positive codegree.
open Classical in
private lemma neighbourhood [Finite V] (hk : 3 ≤ k) (hf : (cliqueSubdivision k).Free G)
    (S A : Finset V) (v : V) (hv : v ∈ S) :
    #(A.filter (G.Adj v)) ^ 2 ≤ k * #((A ×ˢ A).filter fun p =>
      G.Adj v p.1 ∧ G.Adj v p.2 ∧ (p.1 = p.2 ∨ Light G S k p.1 p.2)) := by
  classical
  let D := A.filter (G.Adj v)
  let H := fromRel fun x y : D => quota k ≤ #(joint G S x y)
  have hH : H.CliqueFree (k + 1) := CliqueFree.mono (Nat.le_succ _) (rich_free hk hf S D)
  let M := (univ : Finset (D × D)).filter fun p => ¬ H.Adj p.1 p.2
  have split : 2 * #H.edgeFinset + #M = #D ^ 2 := by
    rw [H.two_mul_card_edgeFinset]
    simpa only [card_univ, Fintype.card_prod, Fintype.card_coe, sq] using
      (card_filter_add_card_filter_not (s := (univ : Finset (D × D))) (fun p => H.Adj p.1 p.2))
  have bound := (Nat.mul_le_mul_left (2 * k) hH.card_edgeFinset_le).trans mul_turanNumber_le
  rw [Fintype.card_coe] at bound
  have lower : #D ^ 2 ≤ k * #M := by
    nlinarith only [bound, congrArg (k * ·) split,
      congrArg (· * #D ^ 2) (Nat.sub_add_cancel (show 1 ≤ k by omega))]
  refine lower.trans (Nat.mul_le_mul_left k (card_le_card_of_injOn
    (fun p : D × D => (p.1.val, p.2.val)) ?_ ?_))
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, ax⟩ := mem_filter.mp x.property
    obtain ⟨hy, ay⟩ := mem_filter.mp y.property
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ax, ay, or_iff_not_imp_left.mpr fun ne =>
      ⟨ne, ⟨v, mem_filter.mpr ⟨hv, ax, ay⟩⟩, lt_of_not_ge fun many => ?_⟩⟩
    exact (mem_filter.mp hp).2 ((fromRel_adj ..).mpr ⟨mt (congrArg Subtype.val) ne, .inl many⟩)
  · intro p _ q _ e
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))

variable [Fintype V]

-- If each candidate has at most L light partners, counting the middle vertex last
-- charges at most B on the diagonal and at most quota k on each light pair.
open Classical in
private lemma path_bound (hk : 3 ≤ k) (hf : (cliqueSubdivision k).Free G)
    (S A : Finset V) {B L : ℕ} (cap : ∀ x ∈ A, G.degree x ≤ B)
    (few : ∀ x ∈ A, #(A.filter (Light G S k x)) ≤ L) :
    (∑ v ∈ S, #(A.filter (G.Adj v)) ^ 2) ≤ k * (#A * (B + quota k * L)) := by
  classical
  let R (v : V) (p : V × V) := G.Adj v p.1 ∧ G.Adj v p.2 ∧
    (p.1 = p.2 ∨ Light G S k p.1 p.2)
  have swap : (∑ v ∈ S, #((A ×ˢ A).filter (R v))) =
      ∑ p ∈ A ×ˢ A, #(S.filter fun v => R v p) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have h := sum_le_sum (s := S) (fun v hv => neighbourhood hk hf S A v hv)
  rw [← mul_sum, swap, sum_product] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  have row (y : V) : #(S.filter fun v => R v (x,y)) ≤
      (if y = x then B else 0) + (if Light G S k x y then quota k else 0) := by
    by_cases eq : y = x
    · rw [ite_eq_left eq]
      refine le_add_right ((card_le_card (t := G.neighborFinset x) ?_).trans
        ((G.card_neighborFinset_eq_degree x).le.trans (cap x hx)))
      exact fun v hv => (G.mem_neighborFinset ..).mpr (mem_filter.mp hv).2.1.symm
    by_cases light : Light G S k x y
    · rw [ite_eq_left light]
      refine le_add_left ((card_le_card ?_).trans light.2.2.le)
      exact fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1,
        (mem_filter.mp hv).2.2.1⟩
    have empty : (S.filter fun v => R v (x,y)) = ∅ := eq_empty_iff_forall_notMem.mpr
      fun v hv => (mem_filter.mp hv).2.2.2.elim (Ne.symm eq) light
    simp [empty]
  refine (sum_le_sum (s := A) fun y _ => row y).trans ?_
  rw [sum_add_distrib, sum_ite_eq' A x, ite_eq_left hx, ← sum_filter]
  simpa [mul_comm] using Nat.add_le_add_left (Nat.mul_le_mul_left (quota k) (few x hx)) B

omit [Fintype V] in
private lemma incidence (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V) :
    (∑ v ∈ S, #(A.filter (G.Adj v))) = ∑ x ∈ A, #(S.filter (G.Adj x)) := by
  have h : (∑ v ∈ S, #(A.filter (G.Adj v))) =
      ∑ x ∈ A, #(S.filter fun v => G.Adj v x) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
  rw [h]
  refine sum_congr rfl fun x _ => congrArg card (filter_congr fun v _ => G.adj_comm v x)

private abbrev loss (k : ℕ) := k * (1 + quota k * (2 + k * quota k))

-- One step can afford to lose a factor loss k * r² when n ≤ d² r².
open Classical in
private lemma many_light (hk : 3 ≤ k) (hf : (cliqueSubdivision k).Free G)
    (S A : Finset V) {d r B t : ℕ} (hd : 0 < d) (order : #S ≤ d ^ 2 * r ^ 2)
    (cap : ∀ x ∈ A, G.degree x ≤ B) (high : ∀ x ∈ A, d ≤ #(S.filter (G.Adj x)))
    (ht : B ≤ t) (big : loss k * r ^ 2 * t < #A) :
    ∃ x ∈ A, (2 + k * quota k) * t < #(A.filter (Light G S k x)) := by
  classical
  by_contra! few
  have lower : #A * d ≤ ∑ v ∈ S, #(A.filter (G.Adj v)) := by
    rw [incidence, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum high
  have cs : (∑ v ∈ S, #(A.filter (G.Adj v))) ^ 2 ≤
      #S * ∑ v ∈ S, #(A.filter (G.Adj v)) ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ)) (fun v => #(A.filter (G.Adj v)))
  have hA : 0 < #A := Nat.zero_lt_of_lt big
  apply (not_lt_of_ge (Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hA (pow_pos hd 2)))) big
  calc
    #A * d ^ 2 * #A = (#A * d) ^ 2 := by ring
    _ ≤ _ := (Nat.pow_le_pow_left lower 2).trans cs
    _ ≤ d ^ 2 * r ^ 2 * (k * (#A * (B + quota k * ((2 + k * quota k) * t)))) :=
      Nat.mul_le_mul order (path_bound hk hf S A cap few)
    _ ≤ d ^ 2 * r ^ 2 * (k * (#A * (t + quota k * ((2 + k * quota k) * t)))) := by gcongr
    _ = #A * d ^ 2 * (loss k * r ^ 2 * t) := by unfold loss; ring

-- In the final branch set, each chosen middle vertex recovers its pair as its
-- entire neighbourhood on the branches. This simultaneously proves injectivity.
omit [Fintype V] in
private lemma copy_of_branches (S P : Finset V) (size : #P = k)
    (pairs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (joint G S x y).Nonempty ∧ ¬ G.Adj x y)
    (sparse : ∀ v ∈ S, #(P.filter (G.Adj v)) ≤ 2) : (cliqueSubdivision k).IsContained G := by
  classical
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin k) ≤ #P by simp [size])
  have inside (i : Fin k) : f i ∈ P := hf ⟨i, rfl⟩
  have witness (p : Pair k) : ∃ v : V, v ∉ P ∧ p.val.map f = P.filter (G.Adj v) := by
    obtain ⟨i, j, ne, h⟩ := card_eq_two.mp p.property
    obtain ⟨v, hv⟩ := (pairs _ (inside i) _ (inside j) (f.injective.ne ne)).1
    obtain ⟨vs, a, b⟩ := mem_filter.mp hv
    refine ⟨v, fun vp => (pairs v vp _ (inside i) a.ne).2 a,
      eq_of_subset_of_card_le ?_ (by rw [card_map, p.property]; exact sparse v vs)⟩
    intro x hx
    obtain ⟨l, hl, rfl⟩ := mem_map.mp hx
    refine mem_filter.mpr ⟨inside l, ?_⟩
    rw [h, mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl <;> assumption
  choose z hz he using witness
  have inj : Function.Injective z := fun p q eq => Subtype.ext <| map_injective f <|
    (he p).trans (by rw [eq, he q])
  have edge (i) (p : Pair k) (hi : i ∈ p.val) : G.Adj (f i) (z p) := by
    have mem := mem_map_of_mem f hi
    rw [he p] at mem
    exact (mem_filter.mp mem).2.symm
  refine ⟨⟨⟨Sum.elim f z, ?_⟩, ?_⟩⟩
  · intro a b h
    rcases (fromRel_adj ..).mp h with ⟨_, ⟨i, p, rfl, rfl, hi⟩ | ⟨i, p, rfl, rfl, hi⟩⟩
    · exact edge i p hi
    · exact (edge i p hi).symm
  · change Function.Injective (Sum.elim f z)
    rintro (i | p) (j | q) eq <;> simp only [Sum.elim_inl, Sum.elim_inr] at eq
    · exact congrArg Sum.inl (f.injective eq)
    · exact (hz q (eq ▸ inside i)).elim
    · exact (hz p (eq.symm ▸ inside j)).elim
    · exact congrArg Sum.inr (inj eq)

-- P consists of the branches chosen so far, A of possible next branches. Every
-- candidate avoids the neighbourhoods that have already received two branches.
private lemma grow (hk : 3 ≤ k) (hf : (cliqueSubdivision k).Free G)
    (S : Finset V) {d r B : ℕ} (hd : 0 < d) (hr : 0 < r) (order : #S ≤ d ^ 2 * r ^ 2)
    (cap : ∀ v ∈ S, G.degree v ≤ B) (s : ℕ) (P A : Finset V) (size : #P + s = k)
    (sub : A ⊆ S) (high : ∀ x ∈ A, d ≤ #(S.filter (G.Adj x)))
    (big : (loss k * r ^ 2) ^ s * B < #A)
    (pairs : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → (joint G S x y).Nonempty ∧ ¬ G.Adj x y)
    (sparse : ∀ v ∈ S, #(P.filter (G.Adj v)) ≤ 2)
    (nextPair : ∀ x ∈ A, ∀ y ∈ P, Light G S k x y ∧ ¬ G.Adj x y)
    (safe : ∀ x ∈ A, ∀ v ∈ S, G.Adj v x → #(P.filter (G.Adj v)) ≤ 1) : False := by
  classical
  induction s generalizing P A with
  | zero => exact hf (copy_of_branches S P size pairs sparse)
  | succ s ih =>
    let t := (loss k * r ^ 2) ^ s * B
    have pos : 0 < loss k := by unfold loss; positivity
    have ht : B ≤ t := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ', mul_assoc] at big
    obtain ⟨x, hx, many⟩ := many_light hk hf S A hd order (fun y hy => cap y (sub hy)) high ht big
    have fresh : x ∉ P := fun h => (nextPair x hx x h).1.1 rfl
    let C := P.biUnion (joint G S x)
    let F := G.neighborFinset x ∪ C.biUnion (fun v => G.neighborFinset v)
    let A' := A.filter (Light G S k x) \ F
    have hC : #C ≤ k * quota k :=
      (card_biUnion_le_card_mul P _ _ fun y hy => (nextPair x hx y hy).1.2.2.le).trans
        (Nat.mul_le_mul_right _ (by omega))
    have hF : #F ≤ B + k * quota k * B := by
      refine (card_union_le ..).trans (Nat.add_le_add ?_ ?_)
      · rw [card_neighborFinset_eq_degree]; exact cap x (sub hx)
      · refine (card_biUnion_le_card_mul C _ B ?_).trans (Nat.mul_le_mul_right _ hC)
        intro v hv
        obtain ⟨y, _, h⟩ := mem_biUnion.mp hv
        rw [card_neighborFinset_eq_degree]
        exact cap v (mem_filter.mp h).1
    have large : t < #A' := by
      apply lt_of_lt_of_le _ (le_card_sdiff _ _)
      have h : #F + t < #(A.filter (Light G S k x)) := calc
        _ ≤ (t + k * quota k * t) + t := Nat.add_le_add_right (hF.trans (by gcongr)) t
        _ = (2 + k * quota k) * t := by ring
        _ < _ := many
      omega
    have orig : A' ⊆ A := sdiff_subset.trans (filter_subset ..)
    refine ih (insert x P) A' (by rw [card_insert_of_notMem fresh]; omega)
      (orig.trans sub) (fun y hy => high y (orig hy)) large ?_ ?_ ?_ ?_
    · intro a ha b hb ne
      rcases mem_insert.mp ha with e | ap <;> rcases mem_insert.mp hb with e' | bp
      · exact (ne (e.trans e'.symm)).elim
      · subst a
        exact ⟨(nextPair _ hx _ bp).1.2.1, (nextPair _ hx _ bp).2⟩
      · subst b
        obtain ⟨⟨_, ⟨v, hv⟩, _⟩, na⟩ := nextPair _ hx _ ap
        obtain ⟨vs, vx, va⟩ := mem_filter.mp hv
        exact ⟨⟨v, mem_filter.mpr ⟨vs, va, vx⟩⟩, fun e => na e.symm⟩
      · exact pairs _ ap _ bp ne
    · intro v hv
      rw [filter_insert]
      split
      · exact (card_insert_le ..).trans (Nat.add_le_add_right (safe x hx v hv ‹_›) 1)
      · exact sparse v hv
    · intro y hy a ha
      rcases mem_insert.mp ha with rfl | ha
      · obtain ⟨mem, out⟩ := mem_sdiff.mp hy
        obtain ⟨ne, h, l⟩ := (mem_filter.mp mem).2
        have eq : joint G S y a = joint G S a y := filter_congr fun _ _ => and_comm
        exact ⟨⟨ne.symm, eq.symm ▸ h, eq.symm ▸ l⟩,
          fun e => out (mem_union_left _ ((G.mem_neighborFinset ..).mpr e.symm))⟩
      · exact nextPair y (orig hy) a ha
    · intro y hy v hv adj
      rw [filter_insert]
      split
      · rename_i vx
        have empty : P.filter (G.Adj v) = ∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun a ha => (mem_sdiff.mp hy).2 ?_
          obtain ⟨ap, va⟩ := mem_filter.mp ha
          exact mem_union_right _ (mem_biUnion.mpr ⟨v, mem_biUnion.mpr
            ⟨a, ap, mem_filter.mpr ⟨hv, vx, va⟩⟩, (G.mem_neighborFinset ..).mpr adj⟩)
        simp [empty]
      · exact safe y (orig hy) v hv adj

private abbrev cost (k : ℕ) := k * (1 + quota k)

-- The path bound with no restrictions controls the total degree of the vertices
-- above the cutoff. Each discarded edge then costs at most two incidences.
private lemma trimmed (hk : 3 ≤ k) (hf : (cliqueSubdivision k).Free G)
    {B T : ℕ} (pos : 0 < B) (budget : cost k * Fintype.card V ^ 2 ≤ B * T) :
    ∃ S : Finset V, (∀ v ∈ S, G.degree v ≤ B) ∧
      #G.edgeFinset ≤ 2 * T + ∑ x ∈ S, #(S.filter (G.Adj x)) := by
  classical
  let S := univ.filter (fun x => G.degree x ≤ B)
  have moment : (∑ x, G.degree x ^ 2) ≤ cost k * Fintype.card V ^ 2 := by
    have h := path_bound hk hf univ univ (B := Fintype.card V) (L := Fintype.card V)
      (fun x _ => (G.degree_lt_card_verts x).le) (fun x _ => card_le_univ _)
    simp only [← neighborFinset_eq_filter, card_neighborFinset_eq_degree, card_univ] at h
    exact h.trans_eq (by unfold cost; ring)
  have tail : ∑ x ∈ Sᶜ, G.degree x ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [mul_sum]
    refine le_trans (b := ∑ x ∈ Sᶜ, G.degree x ^ 2) (sum_le_sum fun x hx => ?_)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)).trans
        (moment.trans budget))
    have gt : B < G.degree x := by simpa [S] using hx
    rw [sq]; exact Nat.mul_le_mul_right _ gt.le
  have swap := incidence G S univ
  simp only [← neighborFinset_eq_filter, card_neighborFinset_eq_degree] at swap
  have h : ∑ x ∈ Sᶜ, #(S.filter (G.Adj x)) ≤ T := by
    refine le_trans (sum_le_sum fun x _ => ?_) tail
    rw [degree, neighborFinset_eq_filter]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have split := sum_add_sum_compl S (fun x => #(S.filter (G.Adj x)))
  have split' := sum_add_sum_compl S (fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at split'
  exact ⟨S, fun x hx => (mem_filter.mp hx).2, by omega⟩

private lemma edge_bound (hk : 3 ≤ k) (hf : (cliqueSubdivision k).Free G)
    {d r B T : ℕ} (hd : 0 < d) (hr : 0 < r) (order : Fintype.card V ≤ d ^ 2 * r ^ 2)
    (pos : 0 < B) (budget : cost k * Fintype.card V ^ 2 ≤ B * T) :
    #G.edgeFinset ≤ 2 * T + (Fintype.card V * d + (loss k * r ^ 2) ^ k * B * B) := by
  classical
  obtain ⟨S, cap, bound⟩ := trimmed hk hf pos budget
  let A := S.filter fun x => d ≤ #(S.filter (G.Adj x))
  have small : #A ≤ (loss k * r ^ 2) ^ k * B := by
    by_contra! big
    exact grow hk hf S hd hr ((card_le_univ S).trans order) cap k ∅ A (by simp)
      (filter_subset ..) (fun x hx => (mem_filter.mp hx).2) big (by simp) (by simp)
      (by simp) (by simp)
  have row (x) (hx : x ∈ S) : #(S.filter (G.Adj x)) ≤ d + if x ∈ A then B else 0 := by
    split
    · refine le_add_left (le_trans ?_ (cap x hx))
      rw [degree, neighborFinset_eq_filter]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    · rename_i h
      exact le_add_right (le_of_not_ge fun hx' => h (mem_filter.mpr ⟨hx, hx'⟩))
  refine bound.trans (Nat.add_le_add_left ((sum_le_sum row).trans ?_) _)
  have eq : S.filter (· ∈ A) = A := filter_mem_eq_inter.trans
    (inter_eq_right.mpr (show A ⊆ S from filter_subset ..))
  rw [sum_add_distrib, ← sum_filter, eq, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (card_le_univ _)) (Nat.mul_le_mul_right _ small)

private abbrev factor (k : ℕ) := 2 * cost k + (1 + loss k ^ k)

-- Work at integer scales: d = r^(2k+2), cutoff B = d r². Thus the three terms
-- in edge_bound are all O(d³ r²), whereas the three-halves power is d³ r³.
private lemma scale_bound (hk : 3 ≤ k) {n r : ℕ} (hr : 0 < r)
    (hn : n ≤ r ^ (2 * (2 * k + 2) + 2)) :
    extremalNumber n (cliqueSubdivision k) ≤ factor k * r ^ (3 * (2 * k + 2) + 2) := by
  let d := r ^ (2 * k + 2)
  have hd : 0 < d := pow_pos hr _
  have order : n ≤ d ^ 2 * r ^ 2 := hn.trans_eq (by unfold d; rw [pow_add, mul_comm 2, pow_mul])
  have budget : cost k * n ^ 2 ≤ d * r ^ 2 * (cost k * (d ^ 3 * r ^ 2)) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left order 2)).trans_eq (by ring)
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hf
  classical
  rw [← Fintype.card_fin n] at order budget
  refine (edge_bound hk hf hd hr order (by positivity) budget).trans ?_
  have bal : (r ^ 2) ^ k * r ^ 2 = d := by rw [← pow_mul, ← pow_add]
  have term : (loss k * r ^ 2) ^ k * (d * r ^ 2) * (d * r ^ 2) =
      loss k ^ k * (d ^ 3 * r ^ 2) := by
    rw [mul_pow]
    calc
      _ = loss k ^ k * ((r ^ 2) ^ k * r ^ 2) * (d ^ 2 * r ^ 2) := by ring
      _ = _ := by rw [bal]; ring
  rw [term, pow_add, mul_comm 3, pow_mul]
  exact (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right d order) _) _).trans_eq
    (by change _ = factor k * (d ^ 3 * r ^ 2); unfold factor; ring)

/-- **Resolution of Erdős Problem 1021.** For every natural number $k \ge 3$ there is a real $c > 0$
such that $\mathrm{ex}(n;G_k) = O(n^{3/2-c})$ as $n$ tends to infinity. Here $G_k$ is the
$1$-subdivision of $K_k$: its vertices are the $k$ branches and their unordered pairs, and
its edges join each pair to its two branches. The extremal number is the largest edge count
of an $n$-vertex simple graph containing no copy of $G_k$ as a subgraph, not necessarily
induced, or zero if no such graph exists.

Source: [T. F. Bloom, *Erdős Problems* (Problem #1021)][bloomErdos1021] (not read; unverified).

Source: D. Conlon and J. Lee, *On the extremal number of subdivisions*, Int. Math. Res.
Not. IMRN (2021), 9122–9145 (not read; unverified), via
[Problem #1021][conlonLee2021subdivisions] (not read; unverified).

Source: O. Janzer, *Improved bounds for the extremal number of subdivisions*, Electron. J.
Combin. (2019), Paper No. 3.3 (not read; unverified), via
[Problem #1021][janzer2019subdivisions] (not read; unverified). -/
public theorem cliqueSubdivisionExtremalPowerSaving_holds :
    cliqueSubdivisionExtremalPowerSaving := by
  intro k hk
  let m := 2 * k + 2
  let a := 2 * m + 2
  let b := 3 * m + 2
  have ha : 0 < (a : ℝ) := by unfold a; positivity
  refine ⟨1 / (a : ℝ), by positivity, Asymptotics.IsBigO.of_bound
    ((factor k : ℝ) * 2 ^ b) ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  let x := (n : ℝ) ^ (1 / (a : ℝ))
  have hx : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hn) (by positivity)
  have hceil : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    linarith only [Nat.ceil_lt_add_one (show 0 ≤ x by linarith), hx]
  have nr : n ≤ ⌈x⌉₊ ^ a := by
    have eq : (n : ℝ) = x ^ a := by
      unfold x
      rw [← Real.rpow_mul_natCast (by positivity), one_div_mul_cancel ha.ne', Real.rpow_one]
    exact_mod_cast eq.trans_le (pow_le_pow_left₀ (by linarith) (Nat.le_ceil x) a)
  have eq : x ^ b = (n : ℝ) ^ ((3 : ℝ) / 2 - 1 / (a : ℝ)) := by
    unfold x
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    field_simp
    unfold a b
    push_cast
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  calc
    _ ≤ (factor k : ℝ) * (⌈x⌉₊ : ℝ) ^ b := by
      exact_mod_cast scale_bound hk (Nat.ceil_pos.mpr (by linarith : 0 < x)) nr
    _ ≤ (factor k : ℝ) * (2 * x) ^ b := by gcongr
    _ = _ := by rw [mul_pow, eq, mul_assoc]

end MathlibExt.GraphTheory.CliqueSubdivisionExtremalErdosProblem1021Wanted
