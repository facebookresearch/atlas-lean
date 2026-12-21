/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matrix.EdmondsMatchingTest
public import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic

/-!
# One Edmonds valuation for a family of bipartite matching queries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16; §3.2, Proposition 3.5 and Example 3.6, pp. 53–54. Vadhan gives a
nonuniform simultaneous valuation for all bipartite graphs of a fixed size. The finite family
estimates, their scope for subinstances, and the recovery procedure with a supplied valuation are
established here; no deterministic NC construction is asserted.
-/

open Finset MvPolynomial Cslib.Algorithms.Lean.Matrix

namespace Cslib.SimultaneousMatchingValuation

/-- **Balanced query in an ambient bipartite graph.** Each side of the ambient graph has
$n$ vertices. The row and column embeddings name $k$ distinct vertices on each side, and
$E$ specifies the surviving edges in these local coordinates. Thus balanced induced minors
and further edge deletions can use the same ambient edge names.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, uses a graph with equal-sized sides. Embedding a query in a larger
shared table is the convention here. -/
public structure Query (n : ℕ) where
  k : ℕ
  row : Fin k ↪ Fin n
  col : Fin k ↪ Fin n
  E : Finset (Fin k × Fin k)

variable {n : ℕ} {R J : Type*}

/-- **Matching in local coordinates.** A permutation assigns to each local column a distinct
local row, and all of its pairs must belong to the surviving edge set of the query.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, indexes matching terms by permutations. Here they use the local
indices of each balanced subinstance. -/
@[expose] public def Query.Match (q : Query n) : Prop :=
  ∃ σ : Equiv.Perm (Fin q.k), ∀ j, (σ j, j) ∈ q.E

/-- **Evaluated minor with deleted edges masked out.** Given one table $v$ of ring elements
on the ambient edge pairs, use the entry named by the two embeddings at each surviving local
edge and zero elsewhere, then take the determinant of this $k$-by-$k$ matrix.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, evaluates a symbolic Edmonds matrix. This definition restricts a
common ambient valuation before masking the local graph. -/
@[expose] public noncomputable def Query.det [CommRing R] (q : Query n)
    (v : Fin n × Fin n → R) : R :=
  (_root_.Matrix.of fun i j ↦ if (i, j) ∈ q.E then v (q.row i, q.col j) else 0).det

private def coord (q : Query n) (p : Fin q.k × Fin q.k) := finProdFinEquiv (q.row p.1, q.col p.2)
private noncomputable def poly (R : Type*) [CommRing R] (q : Query n) :=
  rename (coord q) (edmondsDet (fun i j ↦ (i, j) ∈ q.E) R)

private theorem poly_ne [CommRing R] [Nontrivial R] (q : Query n) : poly R q ≠ 0 ↔ q.Match := by
  have hi : Function.Injective (coord q) := fun _ _ h ↦
    Prod.ext (q.row.injective (congrArg Prod.fst (finProdFinEquiv.injective h)))
      (q.col.injective (congrArg Prod.snd (finProdFinEquiv.injective h)))
  rw [poly, ← map_zero (rename (coord q))]; exact (rename_injective _ hi).ne_iff.trans
    (edmondsDet_ne_zero_iff _ R)

private theorem eval_poly [CommRing R] (q : Query n) (w : Fin (n * n) → R) :
    eval w (poly R q) = q.det (w ∘ finProdFinEquiv) := by
  rw [poly, eval_rename, eval_edmondsDet]; rfl

private theorem degree_poly (R : Type*) [CommRing R] (q : Query n) : (poly R q).totalDegree ≤ q.k :=
  (totalDegree_rename_le ..).trans ((Finset.sup_mono (support_map_subset ..)).trans
    (edmondsMatrix_det_totalDegree_le _))

open scoped Classical in
/-- **Finite simultaneous error bound.** Sample all $n^2$ entries independently from a
nonempty finite subset $S$ of a commutative domain. The fraction of tables failing any query
indexed by $L$ is at most the sum of the side sizes of *matchable* queries divided by $|S|$.
Ambient pairs are flattened in row/column product order. No independence between queries
is required; the same entry is reused whenever two queries contain the same edge.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5 and Example 3.6, pp. 53–54, bound failure on any input by a union bound.
Here the union is the zero set of the product of the nonzero embedded determinants, with an
explicit budget for unequal query sizes. -/
public theorem family_bound [CommRing R] [IsDomain R] [DecidableEq R] (S : Finset R)
    (Q : J → Query n) (L : Finset J) :
    let U := Fintype.piFinset fun _ : Fin (n * n) ↦ S
    let bad := U.filter fun w ↦ ¬ ∀ j ∈ L, (Q j).det (w ∘ finProdFinEquiv) ≠ 0 ↔ (Q j).Match
    (bad.card : ℚ≥0) / S.card ^ (n * n) ≤
      (∑ j ∈ L, if (Q j).Match then (Q j).k else 0 : ℕ) / (S.card : ℚ≥0) := by
  classical
  intro U bad
  let M := L.filter fun j ↦ (Q j).Match
  let P := ∏ j ∈ M, poly R (Q j)
  have hn : P ≠ 0 := prod_ne_zero_iff.mpr fun j hj ↦ (poly_ne _).mpr (mem_filter.mp hj).2
  have hz (w : Fin (n * n) → R) : eval w P = 0 ↔ ¬ ∀ j ∈ L,
      (Q j).det (w ∘ finProdFinEquiv) ≠ 0 ↔ (Q j).Match := by
    simp only [P, map_prod, prod_eq_zero_iff, M, mem_filter, eval_poly]
    constructor
    · rintro ⟨j, ⟨hj, hm⟩, h0⟩ h; exact ((h j hj).mpr hm) h0
    · contrapose!; intro h j hj
      refine ⟨fun hd ↦ (poly_ne (R := R) _).mp
        (fun he ↦ hd (by rw [← eval_poly, he, map_zero])), ?_⟩
      exact fun hm ↦ h j ⟨hj, hm⟩
  have h := schwartz_zippel_totalDegree hn S
  have eqs : (U.filter fun w ↦ eval w P = 0) = bad := by ext; simp only [bad, mem_filter, hz]
  change ((U.filter fun w ↦ eval w P = 0).card : ℚ≥0) / _ ≤ _ at h
  rw [eqs] at h; apply h.trans; gcongr
  exact_mod_cast ((totalDegree_finsetProd ..).trans
    ((sum_le_sum fun j _ ↦ degree_poly R (Q j)).trans_eq (sum_filter ..)))

open scoped Classical in
/-- **Fixing a single successful valuation.** For a finite family of balanced queries on
$n$ ambient vertices per side, suppose $|S|$ exceeds the sum of side sizes of its matchable
members. Some ambient table with every entry in $S$ decides all queries correctly over the
given commutative domain. This is existence, not an efficient procedure for finding the table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5 and Example 3.6, pp. 53–54, fix randomness when total error is below one.
This criterion accounts for matchable minors individually. -/
public theorem exists_table [CommRing R] [IsDomain R] (S : Finset R) (Q : J → Query n)
    (L : Finset J)
    (hs : (∑ j ∈ L, if (Q j).Match then (Q j).k else 0) < S.card) :
    ∃ v : Fin n × Fin n → R, (∀ e, v e ∈ S) ∧ ∀ j ∈ L, (Q j).det v ≠ 0 ↔ (Q j).Match := by
  classical
  let U := Fintype.piFinset fun _ : Fin (n * n) ↦ S
  let bad := U.filter fun w ↦ ¬ ∀ j ∈ L, (Q j).det (w ∘ finProdFinEquiv) ≠ 0 ↔ (Q j).Match
  have h := family_bound S Q L
  change (bad.card : ℚ≥0) / _ ≤ _ at h
  have hpos : (0 : ℚ≥0) < S.card := by exact_mod_cast (Nat.zero_le _).trans_lt hs
  have hlt : (bad.card : ℚ≥0) / (S.card : ℚ≥0) ^ (n * n) < 1 :=
    h.trans_lt ((div_lt_one hpos).mpr (by exact_mod_cast hs))
  have hh := (div_lt_one (pow_pos hpos _)).mp hlt
  have hc : U.card = S.card ^ (n * n) := by simp [U, Fintype.card_piFinset]
  obtain ⟨w, hw, hgood⟩ := exists_mem_notMem_of_card_lt_card (show bad.card < U.card by
    rw [hc]; exact_mod_cast hh)
  refine ⟨w ∘ finProdFinEquiv, fun e ↦ Fintype.mem_piFinset.mp hw _, ?_⟩
  by_contra hb; exact hgood (mem_filter.mpr ⟨hw, hb⟩)

/-- **Full-size edge query.** Both embeddings are the identity; an ambient edge set $E$
records the incidences between two copies of the $n$-element vertex set; isolated vertices remain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Example 3.6, pp. 53–54, uses all graphs of a fixed order. Here the identity embeddings
recover that setting. -/
@[expose] public def full (E : Finset (Fin n × Fin n)) : Query n :=
  ⟨n, Function.Embedding.refl _, Function.Embedding.refl _, E⟩

/-- **One table for all graphs of one size.** For $n$ labeled vertices per side, a finite
set of more than $n2^{n^2}$ values in a domain suffices. The very same table decides every
edge-deletion subgraph, with no restriction on the order in which the queries are chosen.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Example 3.6, pp. 53–54, gives the integer grid starting at zero and ending at $n2^{n^2}$.
Here only the number of distinct available values is used. -/
public theorem all_graphs [CommRing R] [IsDomain R] (n : ℕ) (S : Finset R)
    (hs : n * 2 ^ (n * n) < S.card) : ∃ v : Fin n × Fin n → R, (∀ e, v e ∈ S) ∧
      ∀ E, (full E).det v ≠ 0 ↔ (full E).Match := by
  classical
  apply (by simpa only [mem_univ, forall_const] using exists_table S (full (n := n)) univ : _ → _)
  apply lt_of_le_of_lt _ hs
  exact (sum_le_sum (fun E _ ↦ show (if (full E).Match then (full E).k else 0) ≤ n by
    split_ifs <;> simp [full])).trans_eq
      (by simp [Fintype.card_finset, Fintype.card_prod, mul_comm])

/-- **Induced balanced subinstance.** For an ambient edge set $G$ on $n$ labeled vertices
per side, choose two injections from $k$ positions into the rows and columns. Pull back
exactly the surviving edges, retaining the original ambient names for the valuation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, associates variables to edges. This construction specifies which of
those same variables an induced subinstance uses. -/
@[expose] public def induced {k : ℕ} (G : Finset (Fin n × Fin n))
    (r c : Fin k ↪ Fin n) : Query n :=
  ⟨k, r, c, univ.filter fun e ↦ (r e.1, c e.2) ∈ G⟩

private abbrev Codes (n : ℕ) := Σ k : Fin (n + 1),
  (Fin k.val ↪ Fin n) × (Fin k.val ↪ Fin n) × Finset (Fin k.val × Fin k.val)

private def unpack (x : Codes n) : Query n := ⟨x.1.val, x.2.1, x.2.2.1, x.2.2.2⟩

/-- **All balanced minors and all edge masks.** One table on the ambient $n$-by-$n$ edge
positions decides every square minor, allowing arbitrary further deletions. The budget sums
$k(n^{\underline{k}})^2 2^{k^2}$ for $0≤k≤n$: ordered row and column injections, local masks,
and the determinant degree. Reorderings can overcount; this is a sufficient size, not a minimum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Example 3.6, pp. 53–54, treats all graphs of one size. Here the restrictions of one table
handle all embedded sizes, including the empty minor. -/
public theorem all_minors [CommRing R] [IsDomain R] (n : ℕ) (S : Finset R)
    (hs : (∑ k : Fin (n + 1), k.val * n.descFactorial k.val ^ 2 * 2 ^ (k.val * k.val)) < S.card) :
    ∃ v : Fin n × Fin n → R, (∀ e, v e ∈ S) ∧ ∀ q : Query n, q.det v ≠ 0 ↔ q.Match := by
  classical
  obtain ⟨v, hv, h⟩ := exists_table S (@unpack n) univ (by
    apply lt_of_le_of_lt _ hs
    refine (sum_le_sum (fun x _ ↦ show (if (unpack x).Match then (unpack x).k else 0) ≤ x.1.val
      by split_ifs <;> simp [unpack])).trans_eq ?_
    rw [Fintype.sum_sigma]; simp [Fintype.card_embedding_eq, Fintype.card_finset, Fintype.card_prod,
      sq, mul_comm, mul_assoc])
  refine ⟨v, hv, fun q ↦ ?_⟩
  have hk : q.k ≤ n := by simpa using Fintype.card_le_of_embedding q.row
  exact h ⟨⟨q.k, Nat.lt_succ_of_le hk⟩, q.row, q.col, q.E⟩ (mem_univ _)

private abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

/-- **Single-pass edge-deletion sweep.** For $n$ vertices per side, a Boolean graph test,
a list of candidate edges and a current graph, try each deletion once. Record each graph
tested and retain the deletion if the answer is true. No matching witness is needed as input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, gives a matching decision test. This sweep is the sequential search
step used here, with every query visible in the trace. -/
@[expose] public def sweep (ok : Finset (Fin n × Fin n) → Bool) : List (Fin n × Fin n) →
    Finset (Fin n × Fin n) → Finset (Fin n × Fin n) × List (Finset (Fin n × Fin n))
  | [], G => (G, [])
  | e :: es, G =>
    let D := G.erase e
    let out := sweep ok es (if ok D then D else G)
    (out.1, D :: out.2)

/-- **Find a matching by testing deletions.** Start with the edges in the given list, and
return `none` if the initial query is negative. Otherwise, in list order, delete an edge
whenever the remaining graph still tests positive. Return the actual remaining edge set
and the ordered trace of queried masks. The Boolean test is passed in, not a matching oracle
that supplies witnesses. Repetitions in the input list are allowed but cost extra queries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, Algorithm 2.7, p. 16, tests existence by a determinant. The sequential Boolean-query
procedure and its trace here recover edges rather than a decision. -/
@[expose] public def recover (ok : Finset (Fin n × Fin n) → Bool) (es : List (Fin n × Fin n)) :
    Option (Finset (Fin n × Fin n)) × List (Finset (Fin n × Fin n)) :=
  let G := es.toFinset
  if ok G then let out := sweep ok es G; (some out.1, G :: out.2) else (none, [G])

private theorem mono_match {G H : Edges n} (hs : G ⊆ H) : (full G).Match → (full H).Match :=
  fun ⟨σ, h⟩ ↦ ⟨σ, fun j ↦ hs (h j)⟩

private theorem sweep_spec {ok : Edges n → Bool} {A : Edges n}
    (valid : ∀ D ⊆ A, ok D = true ↔ (full D).Match) (es : List (Fin n × Fin n))
    (G : Edges n) (sub : G ⊆ A) (hm : (full G).Match) :
    let (H, trace) := sweep ok es G
    H ⊆ G ∧ (full H).Match ∧ trace.length = es.length ∧
      ∀ e ∈ es, e ∈ H → ¬ (full (H.erase e)).Match := by
  induction es generalizing G with
  | nil => exact ⟨Subset.rfl, hm, rfl, by simp⟩
  | cons e es ih =>
    let D := G.erase e
    let G' := if ok D then D else G
    have hs : G' ⊆ G := by dsimp [G']; split_ifs <;> first | exact erase_subset _ _ | rfl
    have hm' : (full G').Match := by
      dsimp [G']; split_ifs with h
      · exact (valid D (erase_subset _ _ |>.trans sub)).mp h
      · exact hm
    let H := (sweep ok es G').1
    obtain ⟨hle, hmH, hlen, hmin⟩ := ih G' (hs.trans sub) hm'
    change H ⊆ G ∧ (full H).Match ∧ _ ∧ _
    refine ⟨hle.trans hs, hmH, congrArg Nat.succ hlen, ?_⟩
    intro x hx hmem hmatch
    rcases List.mem_cons.mp hx with rfl | h
    · by_cases hb : ok D = true
      · have hd : x ∈ G' := hle hmem; simp [G', hb, D] at hd
      · apply hb; apply (valid D ((erase_subset _ _).trans sub)).mpr
        exact mono_match (fun i hi ↦ mem_erase.mpr ⟨(mem_erase.mp hi).1,
          hs (hle (mem_erase.mp hi).2)⟩) hmatch
    · exact hmin x h hmem hmatch

/-- **A single good valuation recovers an actual permutation's edge set.** Assume the fixed
ambient table $v$ over a domain answers correctly on all subgraphs of the input edge list
$es$. Using its evaluated determinant for every test, the algorithm returns `none` exactly
when no perfect matching exists. Every returned set is contained in the input and is
*equal* to the graph of a permutation. The trace has $1+|es|$ determinant queries on success
and one on failure; this is not a time or parallel-depth bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Example 3.6, pp. 53–54, fixes one valuation for decision on all full-size graphs. Here
adaptive edge deletion reuses that table to produce a matching. -/
public theorem recover_spec [CommRing R] [DecidableEq R] (v : Fin n × Fin n → R)
    (es : List (Fin n × Fin n)) (valid : ∀ D ⊆ es.toFinset, (full D).det v ≠ 0 ↔ (full D).Match) :
    let G := es.toFinset
    let ok (D : Finset (Fin n × Fin n)) := decide ((full D).det v ≠ 0)
    let out := recover ok es
    (out.1 = none ↔ ¬ (full G).Match) ∧
    (∀ H, out.1 = some H → H ⊆ G ∧ ∃ σ : Equiv.Perm (Fin n), H = univ.image (fun j ↦ (σ j, j))) ∧
    out.2.length = if ok G then es.length + 1 else 1 := by
  intro G ok out
  have hv (D) (hd : D ⊆ G) : ok D = true ↔ (full D).Match := by simpa [ok] using valid D hd
  by_cases hy : ok G = true
  · have hg := (hv G Subset.rfl).mp hy
    obtain ⟨hs, hm, hl, hmin⟩ := sweep_spec hv es G Subset.rfl hg
    simp only [out, recover, G, hy, ite_true] at *
    refine ⟨by simp [hg], ?_, congrArg Nat.succ hl⟩
    rintro H hH; cases Option.some.inj hH
    obtain ⟨σ, hσ⟩ := hm
    refine ⟨hs, σ, Subset.antisymm (fun e he ↦ ?_) ?_⟩
    · by_contra hn
      apply hmin e (List.mem_toFinset.mp (hs he)) he
      refine ⟨σ, fun j ↦ mem_erase.mpr ⟨?_, hσ j⟩⟩
      intro hj; exact hn (mem_image.mpr ⟨j, mem_univ _, hj⟩)
    · intro e he; obtain ⟨j, _, rfl⟩ := mem_image.mp he; exact hσ j
  · have hn := (hv G Subset.rfl).not.mp hy
    simp [out, recover, G, hy, hn]

end Cslib.SimultaneousMatchingValuation
