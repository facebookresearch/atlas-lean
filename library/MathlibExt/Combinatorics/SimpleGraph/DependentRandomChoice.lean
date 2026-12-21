/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Dependent random choice and one-sided bipartite embeddings

Count ordered samples with replacement rather than introducing a probability space. Each
vertex survives in exactly its degree to the sample-size power many samples. Each bad
subset survives in exactly its common-neighborhood size to that same power many samples.
Delete one representative of each surviving bad subset. For embedding, the neighbors of
each vertex on the bounded-degree side then have enough possible images for Hall's theorem.
-/

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Common neighbors of a finite vertex set.** In a finite simple graph, this finset
consists of the vertices adjacent to every member of $S$; for the empty set it is all vertices.

Source: J. Fox and B. Sudakov, *Dependent Random Choice*, [§2, p. 2](https://arxiv.org/pdf/0909.3271#page=2),
for the common neighborhood of a subset. -/
@[expose] public def commonNeighborFinsetOf (S : Finset V) : Finset V :=
  univ.filter fun v => ∀ u ∈ S, G.Adj u v

private abbrev sample {t : ℕ} (f : Fin t → V) := univ.filter fun v => ∀ i, G.Adj v (f i)

private lemma tuples {t : ℕ} (S : Finset V) :
    (univ.filter (fun f : Fin t → V => ∀ i, f i ∈ S)).card = S.card ^ t := by
  rw [← Fintype.card_piFinset_const S t]; congr 1; ext f; simp

omit [DecidableEq V] in
private lemma sum_sample (t : ℕ) : (∑ f : Fin t → V, (sample G f).card) = ∑ v, G.degree v ^ t := by
  classical
  simp only [sample, card_filter]; rw [sum_comm]; apply sum_congr rfl; intro v _
  rw [sum_boole, ← card_neighborFinset_eq_degree, ← tuples]; simp only [Nat.cast_id]
  congr 1; ext f; simp

private lemma sum_bad (t : ℕ) (B : Finset (Finset V)) :
    (∑ f : Fin t → V, (B.filter (· ⊆ sample G f)).card) =
      ∑ s ∈ B, (G.commonNeighborFinsetOf s).card ^ t := by
  simp only [card_filter]; rw [sum_comm]; apply sum_congr rfl; intro s _
  rw [sum_boole, ← tuples]; simp only [Nat.cast_id]
  congr 1; ext f; simp [subset_iff, sample, commonNeighborFinsetOf]; tauto

omit [Fintype V] in
private lemma prune (A : Finset V) (B : Finset (Finset V)) (pos : ∀ s ∈ B, s.Nonempty) :
    ∃ U ⊆ A, A.card ≤ U.card + (B.filter (· ⊆ A)).card ∧ ∀ s ∈ B, ¬s ⊆ U := by
  classical
  -- Representatives need not be distinct: repeated deletions only improve the bound.
  let C := B.filter (· ⊆ A)
  let remove (s : C) := (pos s.val (mem_filter.mp s.property).1).choose
  have mem (s : C) : remove s ∈ s.val := (pos s.val (mem_filter.mp s.property).1).choose_spec
  let R := univ.image remove
  have sub : R ⊆ A := by
    intro v hv; obtain ⟨s, _, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp s.property).2 (mem s)
  refine ⟨A \ R, sdiff_subset, ?_, ?_⟩
  · have eq := card_sdiff_add_card_eq_card sub
    have le : R.card ≤ C.card := card_image_le.trans (by simp)
    change A.card ≤ (A \ R).card + C.card; omega
  · intro s hs left
    let q : C := ⟨s, mem_filter.mpr ⟨hs, left.trans sdiff_subset⟩⟩
    exact (mem_sdiff.mp (left (mem q))).2 (mem_image_of_mem _ (mem_univ q))

/-- **Dependent random choice with an exact bad-set budget.** In a nonempty finite simple
graph on $n$ vertices let $B$ be a family of nonempty vertex sets. If the sum of the $t$th
powers of the degrees is at least $a n^t+\sum_{S\in B}|N(S)|^t$, some vertex set of size
at least $a$ contains no member of $B$. Here $t$ counts ordered samples with replacement.

Source: J. Fox and B. Sudakov, *Dependent Random Choice*, [proof of Lemma 2.1, pp. 2–3](https://arxiv.org/pdf/0909.3271#page=2),
for averaging common neighborhoods and removing a vertex from each surviving bad set.
The arbitrary-family integer budget is not stated there and is proved here. -/
public theorem exists_avoiding_of_degree_moment [Nonempty V] (B : Finset (Finset V))
    (non : ∀ s ∈ B, s.Nonempty) (t a : ℕ) (budget : a * (Fintype.card V) ^ t +
      ∑ s ∈ B, (G.commonNeighborFinsetOf s).card ^ t ≤ ∑ v, G.degree v ^ t) :
    ∃ U : Finset V, a ≤ U.card ∧ ∀ s ∈ B, ¬s ⊆ U := by
  classical
  have ex : ∃ f : Fin t → V, a + (B.filter (· ⊆ sample G f)).card ≤ (sample G f).card := by
    by_contra! low
    have lt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun f _ => low f)
    rw [sum_sample, sum_add_distrib, sum_bad, sum_const, card_univ, Fintype.card_pi_const] at lt
    simp only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm _ a] at lt; omega
  obtain ⟨f, enough⟩ := ex
  obtain ⟨U, _, size, safe⟩ := prune (sample G f) B non
  exact ⟨U, by omega, safe⟩

omit [DecidableEq V] in
private lemma degree_moment (t : ℕ) :
    (2 * G.edgeFinset.card) ^ (t + 1) ≤ (Fintype.card V) ^ t * ∑ v, G.degree v ^ (t + 1) := by
  classical
  have h := pow_sum_le_card_mul_sum_pow (s := univ) (f := fun v => G.degree v)
    (fun v _ => Nat.zero_le _) t
  simpa only [G.sum_degrees_eq_twice_card_edges, card_univ, Nat.cast_id] using h

/-- **Dependent random choice lemma.** Let $G$ be a finite simple graph on $n>0$ vertices
with average degree $d=2|E|/n$. For positive $r,t$, if
$d^t/n^{t-1}-\binom nr(m/n)^t\ge a$, there are at least $a$ vertices such that each
$r$-subset of them has at least $m$ common neighbors in $G$. The numerical hypothesis is
written after clearing positive denominators.

Source: J. Fox and B. Sudakov, *Dependent Random Choice*, [§2, Lemma 2.1, pp. 2–3](https://arxiv.org/pdf/0909.3271#page=2),
for positive integral parameters and integral average degree. The nonintegral average degree
and zero-target cases are not stated there and are proved here. -/
public theorem dependent_random_choice [Nonempty V] {r t : ℕ} (hr : 0 < r) (ht : 0 < t)
    (a m : ℕ) (budget : (Fintype.card V) ^ (t - 1) *
      (a * (Fintype.card V) ^ t + (Fintype.card V).choose r * m ^ t) ≤
        (2 * G.edgeFinset.card) ^ t) :
    ∃ U : Finset V, a ≤ U.card ∧ ∀ s ⊆ U, s.card = r → m ≤ (G.commonNeighborFinsetOf s).card := by
  classical
  let P := (univ : Finset V).powersetCard r
  let B := P.filter fun s => (G.commonNeighborFinsetOf s).card < m
  have rB {s} (h : s ∈ B) : s.card = r := (mem_powersetCard.mp (mem_filter.mp h).1).2
  have le : ∑ s ∈ B, (G.commonNeighborFinsetOf s).card ^ t ≤
      (Fintype.card V).choose r * m ^ t := calc
    _ ≤ ∑ _s ∈ B, m ^ t := sum_le_sum fun s hs => Nat.pow_le_pow_left (mem_filter.mp hs).2.le _
    _ ≤ ∑ _s ∈ P, m ^ t := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; omega)
    _ = _ := by simp [P]
  have moment := degree_moment G (t - 1)
  rw [Nat.sub_add_cancel ht] at moment
  have scale := Nat.pow_pos (Fintype.card_pos (α := V)) (n := t - 1)
  have huge := (Nat.mul_le_mul_left_iff scale).mp (budget.trans moment)
  obtain ⟨U, size, safe⟩ := G.exists_avoiding_of_degree_moment B
    (fun s hs => card_pos.mp ((rB hs) ▸ hr)) t a ((Nat.add_le_add_left le _).trans huge)
  exact ⟨U, size, fun s sub eq => by
    by_contra! bad
    exact safe s (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, eq⟩, bad⟩) sub⟩

/-- **Dependent random choice in average-degree form.** In a finite simple graph on $n>0$
vertices let $d=2|E|/n$. Given positive integers $r,t$, if
$d^t/n^{t-1}-\binom nr (m/n)^t\ge a$, some set of at least $a$ vertices has at least $m$
common neighbors for each of its $r$-subsets.

Source: J. Fox and B. Sudakov, *Dependent Random Choice*, [§2, Lemma 2.1, pp. 2–3](https://arxiv.org/pdf/0909.3271#page=2),
for positive integral parameters including the average degree. Allowing real average degree
and nonnegative $a,m$ is not stated there and is proved here. -/
public theorem dependent_random_choice_of_average_degree [Nonempty V] {r t : ℕ}
    (hr : 0 < r) (ht : 0 < t) (a m : ℕ)
    (budget : let n : ℝ := Fintype.card V
      let d := 2 * (G.edgeFinset.card : ℝ) / n
      (a : ℝ) ≤ d ^ t / n ^ (t - 1) - ((Fintype.card V).choose r : ℝ) * ((m : ℝ) / n) ^ t) :
    ∃ U : Finset V, a ≤ U.card ∧ ∀ s ⊆ U, s.card = r → m ≤ (G.commonNeighborFinsetOf s).card := by
  apply G.dependent_random_choice hr ht
  let n : ℝ := Fintype.card V
  have pos : 0 < n := by dsimp only [n]; exact_mod_cast Fintype.card_pos (α := V)
  change (a : ℝ) ≤ (2 * (G.edgeFinset.card : ℝ) / n) ^ t / n ^ (t - 1) -
    ((Fintype.card V).choose r : ℝ) * ((m : ℝ) / n) ^ t at budget
  rw [div_pow, div_pow] at budget
  have calcBound : n ^ (t - 1) * ((a : ℝ) * n ^ t + ((Fintype.card V).choose r : ℝ) * (m : ℝ) ^ t) ≤
      (2 * (G.edgeFinset.card : ℝ)) ^ t := by
    field_simp [pos.ne'] at budget; nlinarith only [budget]
  dsimp [n] at calcBound; exact_mod_cast calcBound

variable {A B : Type*} [Fintype A] [Fintype B] (H : SimpleGraph (A ⊕ B)) [DecidableRel H.Adj]

/-- **Extending a prescribed side of a bipartite embedding.** Let $H$ have sides $A,B$ with
all degrees on $B$ at most $r$. In a finite host graph $G$, inject $A$ into a vertex set $U$
of size at least $r$. If every $r$-subset of $U$ has at least $|A|+|B|$ common neighbors,
then the prescribed injection extends to a (not necessarily induced) copy of $H$ in $G$.

Source: J. Fox and B. Sudakov, *Dependent Random Choice*, [§3.1, Lemma 3.2 and proof, pp. 3–4](https://arxiv.org/pdf/0909.3271#page=3),
for extending an arbitrary injection into a set of size $|A|$. Here $r\le |U|$ is explicit
so smaller neighborhoods can be padded. The larger-reservoir formulation is proved here. -/
public theorem exists_copy_extending_of_common_neighbors {r : ℕ} (U : Finset V) (room : r ≤ U.card)
    (large : ∀ s ⊆ U, s.card = r →
      Fintype.card A + Fintype.card B ≤ (G.commonNeighborFinsetOf s).card)
    (bip : H ≤ completeBipartiteGraph A B) (bounded : ∀ b : B, H.degree (.inr b) ≤ r)
    (f : A ↪ V) (inside : ∀ a, f a ∈ U) : ∃ C : Copy H G, ∀ a, C (.inl a) = f a := by
  classical
  let used := univ.map f
  let N (b : B) := (univ : Finset A).filter fun a => H.Adj (.inl a) (.inr b)
  let cand (b : B) := G.commonNeighborFinsetOf ((N b).map f) \ used
  have avail (b) : Fintype.card B ≤ (cand b).card := by
    have small : (N b).card ≤ H.degree (.inr b) := by
      rw [← card_neighborFinset_eq_degree, ← card_map (f := (Function.Embedding.inl : A ↪ A ⊕ B))]
      apply card_le_card; intro v hv; obtain ⟨a, ha, rfl⟩ := mem_map.mp hv
      exact (H.mem_neighborFinset ..).mpr (mem_filter.mp ha).2.symm
    have sub : (N b).map f ⊆ U := fun y hy => by obtain ⟨a, _, rfl⟩ := mem_map.mp hy; exact inside a
    obtain ⟨s, extend, su, size⟩ := exists_subsuperset_card_eq sub
      (by simpa using small.trans (bounded b)) room
    have rev : G.commonNeighborFinsetOf s ⊆ G.commonNeighborFinsetOf ((N b).map f) := by
      intro y hy; exact mem_filter.mpr ⟨mem_univ _, fun v hv => (mem_filter.mp hy).2 v (extend hv)⟩
    have total := (large s su size).trans (card_le_card rev)
    have lost := le_card_sdiff used (G.commonNeighborFinsetOf ((N b).map f))
    have count : used.card = Fintype.card A := by simp [used]
    change _ ≤ (G.commonNeighborFinsetOf ((N b).map f) \ used).card; omega
  -- Every right-side candidate family has at least |B| available vertices after the
  -- prescribed images have been excluded. Any nonempty subfamily therefore satisfies Hall.
  obtain ⟨g, inj, hg⟩ := (all_card_le_biUnion_card_iff_exists_injective cand).mp (by
    intro S; rcases S.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
    · simp
    · exact S.card_le_univ.trans ((avail b).trans (card_le_card (subset_biUnion_of_mem cand hb))))
  have cross (a b) : f a ≠ g b := by
    intro eq; exact (mem_sdiff.mp (hg b)).2 (eq ▸ mem_map.mpr ⟨a, mem_univ _, rfl⟩)
  have edge {a b} (adj : H.Adj (.inl a) (.inr b)) : G.Adj (f a) (g b) :=
    (mem_filter.mp (mem_sdiff.mp (hg b)).1).2 _
      (mem_map.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, adj⟩, rfl⟩)
  refine ⟨⟨⟨Sum.elim f g, ?_⟩, ?_⟩, fun _ => rfl⟩
  · rintro (a | b) (a' | b') h
    · simpa using bip h
    · exact edge h
    · exact (edge h.symm).symm
    · simpa using bip h
  · rintro (a | b) (a' | b') eq
    · exact congrArg Sum.inl (f.injective eq)
    · exact False.elim (cross _ _ eq)
    · exact False.elim (cross _ _ eq.symm)
    · exact congrArg Sum.inr (inj eq)

omit [DecidableEq V] in
private lemma forcing [Nonempty V] {r : ℕ} (hr : 0 < r) (bip : H ≤ completeBipartiteGraph A B)
    (bounded : ∀ b : B, H.degree (.inr b) ≤ r)
    (dense : (Fintype.card V) ^ (r - 1) * (max (Fintype.card A) r * (Fintype.card V) ^ r +
      (Fintype.card V).choose r * (Fintype.card A + Fintype.card B) ^ r) ≤
        (2 * G.edgeFinset.card) ^ r) :
    H ⊑ G := by
  classical
  obtain ⟨U, size, codeg⟩ := G.dependent_random_choice hr hr _ _ dense
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset ((le_max_left ..).trans size)
  obtain ⟨C, _⟩ := G.exists_copy_extending_of_common_neighbors H U ((le_max_right ..).trans size)
    codeg bip bounded f (fun a => hf ⟨a, rfl⟩)
  exact ⟨C⟩

/-- **One-sided bounded-degree bipartite Turán bound.** Fix a finite bipartite graph $H$
with sides $A,B$, and a positive integer $r$ bounding the degrees on $B$ only. The extremal
number satisfies $\operatorname{ex}(n,H)\le C n^{2-1/r}$ for every positive $n$. Here one may
take $C=(\max\{|A|,r\}+(|A|+|B|)^r)^{1/r}/2$.

Source: J. Fox and B. Sudakov, *Dependent Random Choice*, [§3.1, Theorem 3.1, p. 3](https://arxiv.org/pdf/0909.3271#page=3),
for the Alon–Krivelevich–Sudakov exponent when one side has degree bound $r$. The displayed
constant and the padding by $\max\{|A|,r\}$ are not stated there and are proved here. -/
public theorem extremalNumber_bipartite_bounded_degree {r : ℕ} (hr : 0 < r)
    (bip : H ≤ completeBipartiteGraph A B) (bounded : ∀ b : B, H.degree (.inr b) ≤ r)
    {n : ℕ} (hn : 0 < n) : (extremalNumber n H : ℝ) ≤
      ((max (Fintype.card A) r + (Fintype.card A + Fintype.card B) ^ r : ℕ) : ℝ) ^ ((r : ℝ)⁻¹) / 2 *
        (n : ℝ) ^ (2 - 1 / (r : ℝ)) := by
  classical
  let D := max (Fintype.card A) r + (Fintype.card A + Fintype.card B) ^ r
  let : NeZero n := ⟨hn.ne'⟩
  rw [← Fintype.card_fin n, extremalNumber_le_iff_of_nonneg H (by positivity)]
  intro K _ free
  have low := mt (forcing K H hr bip bounded) free
  simp only [Fintype.card_fin, not_le] at low
  have estimate : (2 * K.edgeFinset.card) ^ r ≤ D * n ^ (r - 1 + r) := by
    rw [pow_add]; unfold D
    have h := Nat.mul_le_mul_left ((Fintype.card A + Fintype.card B) ^ r) (Nat.choose_le_pow n r)
    have ext := Nat.mul_le_mul_left (n ^ (r - 1))
      (Nat.add_le_add_left h (max (Fintype.card A) r * n ^ r))
    apply low.le.trans; nlinarith only [ext]
  have cast : (2 * (K.edgeFinset.card : ℝ)) ^ r ≤ (D : ℝ) * (n : ℝ) ^ (r - 1 + r) := by
    exact_mod_cast estimate
  have root := Real.rpow_le_rpow (by positivity) cast (inv_nonneg.mpr (Nat.cast_nonneg r))
  rw [Real.pow_rpow_inv_natCast (by positivity) hr.ne',
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg n)] at root
  have exp : ((r - 1 + r : ℕ) : ℝ) * (r : ℝ)⁻¹ = 2 - 1 / (r : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hr, Nat.cast_one]; field_simp; ring
  rw [exp] at root; simp only [Fintype.card_fin]; change _ ≤ (D : ℝ) ^ _ / 2 * _; linarith

end SimpleGraph
