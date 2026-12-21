/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.CutRank
import all MathlibExt.Combinatorics.SimpleGraph.CutRank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SymmDiff

/-!
# Minimal local sets in finite graphs

A generator marks two kinds of vertices: its own members and the vertices with an odd
number of marked neighbors. The union is its local support. The empty generator is useful
for counting kernels but does not generate a local set. Inclusion-minimal supports cover
every vertex. The rank-oracle construction first finds a full-rank set which loses fullness
when the specified vertex is added. It then removes vertices while preserving deficiency.

The number of generators with a given exact support is also determined by the cut-rank
function. Minimal supports have either one generator or three; the latter have even size.
-/

namespace SimpleGraph.LocalSets

open Finset Matrix
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Odd neighborhood of a vertex set.** A vertex belongs to this set if an odd number of
its neighbors belong to $D$. Vertices in $D$ are tested by the same rule as other vertices.

Source: N. Claudet and S. Perdrix, [*Covering a Graph with Minimal Local Sets*, §2.1, p. 3](https://arxiv.org/pdf/2402.10678v1#page=3),
using the local sets of Høyer, Mhalla and Perdrix. -/
@[expose] public def oddNbr (D : Finset V) : Finset V :=
  univ.filter fun v => Odd (D.filter (G.Adj v)).card

/-- **Support of a local-set generator.** The vertices marked by $D$ are its members
together with its odd neighborhood. Different generators can have exactly the same support.

Source: Claudet and Perdrix, [Definition 1, p. 3](https://arxiv.org/pdf/2402.10678v1#page=3),
following Høyer, Mhalla and Perdrix, with the empty input allowed to have empty support. -/
@[expose] public def localSupport (D : Finset V) := D ∪ oddNbr G D

/-- **Inclusion-minimal local set.** The set is the support of some nonempty generator.
No nonempty generator has support strictly contained in it. Minimality is by inclusion,
not by cardinality among all local sets.

Source: Claudet and Perdrix, [Definitions 1–2, p. 3](https://arxiv.org/pdf/2402.10678v1#page=3). -/
@[expose] public def IsMinimalLocalSet (L : Finset V) : Prop :=
  (∃ D : Finset V, D.Nonempty ∧ localSupport G D = L) ∧
    ∀ D : Finset V, D.Nonempty → ¬localSupport G D ⊂ L

private noncomputable abbrev ρ (S : Finset V) := G.cutRank (S : Set V)
private abbrev K := ZMod 2
private lemma sup_empty : localSupport G ∅ = ∅ := by ext; simp [localSupport, oddNbr]
private lemma gen_sub (D : Finset V) : D ⊆ localSupport G D := subset_union_left
open scoped Matrix symmDiff
private def mark (D : Finset V) (v : V) : K := if v ∈ D then 1 else 0
private abbrev parityVec (D : Finset V) := (G.adjMatrix K) *ᵥ mark D

private lemma symbol_mem (D : Finset V) (v : V) : v ∈ localSupport G D ↔
    mark D v ≠ 0 ∨ parityVec G D v ≠ 0 := by
  classical
  have eq : parityVec G D v = ((D.filter (G.Adj v)).card : K) := by
    change (∑ i, G.adjMatrix K v i * mark D i) = _
    calc
      _ = ∑ i : V, if i ∈ D ∧ G.Adj v i then (1 : K) else 0 := by
        apply sum_congr rfl; intro i _
        by_cases e : i ∈ D <;> by_cases a : G.Adj v i <;> simp [mark, e, a, adjMatrix_apply]
      _ = _ := by rw [sum_boole]; congr 1; congr 1; ext; simp
  rw [eq, ZMod.natCast_ne_zero_iff_odd]; simp [localSupport, oddNbr, mark]

private abbrev kept (S : Finset V) := {D : Finset V // localSupport G D ⊆ S}

-- An ambient binary vector is the indicator of its support. Main's cut kernel
-- requires that it and its adjacency image both vanish off the cut.
private noncomputable def kernelEquiv (S : Finset V) :
    kept G S ≃ cutKernel (G.adjMatrix K) (S : Set V) := by
  classical
  have row (D : Finset V) : (G.adjMatrix K).vecMulLinear (mark D) = parityVec G D := by
    rw [Matrix.vecMulLinear_apply, ← Matrix.mulVec_transpose, transpose_adjMatrix]
  have iff (D : Finset V) : localSupport G D ⊆ S ↔
      mark D ∈ cutKernel (G.adjMatrix K) (S : Set V) := by
    rw [mem_cutKernel, row]
    constructor
    · intro h
      have z i (hi : i ∉ S) := mt (symbol_mem G D i).mpr (fun hl ↦ hi (h hl))
      simp only [not_or, not_not] at z
      exact ⟨fun i hi ↦ (z i hi).1, fun i hi ↦ (z i hi).2⟩
    · rintro ⟨hz, hp⟩ i hi; by_contra hn
      exact ((symbol_mem G D i).mp hi).elim (fun h ↦ h (hz i hn)) (fun h ↦ h (hp i hn))
  let f (D : kept G S) : cutKernel (G.adjMatrix K) (S : Set V) := ⟨mark D.val, (iff _).mp D.prop⟩
  apply Equiv.ofBijective f; constructor
  · intro D E eq; apply Subtype.ext; ext i
    have h := congrArg (fun z : cutKernel (G.adjMatrix K) (S : Set V) ↦ z.val i) eq
    change mark D.val i = mark E.val i at h
    by_cases hD : i ∈ D.val <;> by_cases hE : i ∈ E.val <;> simp_all [mark]
  · intro x; let D := univ.filter (fun i ↦ x.val i ≠ 0)
    have eq : mark D = x.val := by
      funext i
      rcases (by decide : ∀ a : K, a = 0 ∨ a = 1) (x.val i) with h | h <;> simp [D, mark, h]
    exact ⟨⟨D, (iff D).mpr (eq ▸ x.prop)⟩, Subtype.ext eq⟩

/-- **Generator count inside a cut.** The number of generators $D$ whose support is
contained in $S$ is $2^{|S|-\rho_G(S)}$, where $\rho_G$ is binary cut-rank. The empty
generator counts once. This counts generators, not just their distinct supports.

Source: Claudet and Perdrix, [§2.2, counting identity in the proof of Proposition 2, p. 4](https://arxiv.org/pdf/2402.10678v1#page=4). -/
public theorem card_generators_within (S : Finset V) :
    Nat.card {D : Finset V // localSupport G D ⊆ S} = 2 ^ (S.card - G.cutRank (S : Set V)) := by
  classical
  have dim : G.cutRank (S : Set V) + Module.finrank K (cutKernel (G.adjMatrix K) (S : Set V)) =
      (S : Set V).ncard := by
    convert rank_cut_add_finrank_cutKernel (G.adjMatrix K) (S : Set V) using 2
    unfold cutRank; congr!
  rw [Set.ncard_coe_finset] at dim
  rw [Nat.card_congr (kernelEquiv G S), Module.natCard_eq_pow_finrank (K := K), Nat.card_zmod]
  congr 1; omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma bounded (S : Finset V) : ρ G S ≤ S.card := by
  classical
  have dim := rank_cut_add_finrank_cutKernel (G.adjMatrix K) (S : Set V)
  change ρ G S + _ = _ at dim
  rw [Set.ncard_coe_finset] at dim; omega

private lemma full_iff (S : Finset V) :
    ρ G S = S.card ↔ ∀ D : Finset V, localSupport G D ⊆ S → D = ∅ := by
  classical
  let zero : kept G S := ⟨∅, by simp [sup_empty]⟩
  have eq : Nat.card (kept G S) = 2 ^ (S.card - ρ G S) := card_generators_within G S
  constructor
  · intro h D sub; rw [h, Nat.sub_self, pow_zero] at eq
    have one : Fintype.card (kept G S) = 1 := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨u, all⟩ := Fintype.card_eq_one_iff.mp one
    exact congrArg Subtype.val ((all ⟨D, sub⟩).trans (all zero).symm)
  · intro h
    have one : Fintype.card (kept G S) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨zero, fun d => Subtype.ext (h _ d.prop)⟩
    rw [Nat.card_eq_fintype_card, one] at eq
    have := bounded G S; by_contra ne; have pos : S.card - ρ G S ≠ 0 := by omega
    exact (Nat.one_lt_two_pow pos).ne eq

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma full_mono {S T : Finset V} (h : S ⊆ T) (full : ρ G T = T.card) : ρ G S = S.card := by
  classical exact (full_iff G S).mpr (fun D sub => (full_iff G T).mp full D (sub.trans h))

private lemma deficient (S : Finset V) : ρ G S < S.card ↔
    ∃ D : Finset V, D.Nonempty ∧ localSupport G D ⊆ S := by
  constructor
  · intro lt; by_contra! none
    exact lt.ne ((full_iff G S).mpr fun D sub => by
      by_contra ne; exact none D (nonempty_iff_ne_empty.mpr ne) sub)
  · rintro ⟨D, ne, sub⟩; exact lt_of_le_of_ne (bounded G _) (fun full =>
      ne.ne_empty ((full_iff G S).mp full D sub))

/-- **Cut-rank test for inclusion-minimal local sets.** A vertex set is a minimal local set
if and only if its binary cut-rank is strictly below its size while every proper subset
has full cut-rank. The deficient set itself must be the support of some nonempty generator.

Source: Claudet and Perdrix, [Proposition 2, second assertion, p. 4](https://arxiv.org/pdf/2402.10678v1#page=4). -/
public theorem minimal_iff_cutRank (L : Finset V) : IsMinimalLocalSet G L ↔
    G.cutRank (L : Set V) < L.card ∧ ∀ S ⊂ L, G.cutRank (S : Set V) = S.card := by
  constructor
  · rintro ⟨⟨D, ne, rfl⟩, min⟩; refine ⟨(deficient G _).mpr ⟨D, ne, Subset.rfl⟩, ?_⟩
    intro S sub; apply (full_iff G S).mpr; intro E he; by_contra hn
    exact min E (nonempty_iff_ne_empty.mpr hn) (he.trans_ssubset sub)
  · rintro ⟨low, hi⟩; obtain ⟨D, ne, sub⟩ := (deficient G _).mp low
    have minimal (E : Finset V) (hne : E.Nonempty) (hlt : localSupport G E ⊂ L) : False :=
      hne.ne_empty ((full_iff G _).mp (hi _ hlt) E Subset.rfl)
    exact ⟨⟨D, ne, sub.eq_of_not_ssubset (minimal D ne)⟩, minimal⟩

/-- **A cut-rank witness for covering a prescribed vertex.** A vertex lies in a minimal
local set if and only if it can be added to a full-cut-rank set to produce a deficient set.
The full set need not be a neighborhood or have minimum cardinality.

Source: Claudet and Perdrix, [Proposition 8, p. 8](https://arxiv.org/pdf/2402.10678v1#page=8). -/
public theorem exists_minimal_mem_iff (v : V) : (∃ L, IsMinimalLocalSet G L ∧ v ∈ L) ↔
    ∃ A : Finset V, G.cutRank (A : Set V) = A.card ∧
      G.cutRank (insert v A : Finset V) < (insert v A).card := by
  classical
  constructor
  · rintro ⟨L, h, hv⟩; obtain ⟨low, proper⟩ := (minimal_iff_cutRank G L).mp h
    exact ⟨L.erase v, proper _ (erase_ssubset hv), by rwa [insert_erase hv]⟩
  · rintro ⟨A, full, low⟩
    let F := (insert v A).powerset.filter (fun S => ρ G S < S.card)
    have mem (S : Finset V) : S ∈ F ↔ S ⊆ insert v A ∧ ρ G S < S.card := by simp [F]
    obtain ⟨L, hL, min⟩ := F.exists_min_image card ⟨insert v A, (mem _).mpr ⟨Subset.rfl, low⟩⟩
    obtain ⟨sub, lt⟩ := (mem _).mp hL
    refine ⟨L, (minimal_iff_cutRank G L).mpr ⟨lt, ?_⟩, ?_⟩
    · intro S h; by_contra ne
      have bad := lt_of_le_of_ne (bounded G S) ne
      exact (card_lt_card h).not_ge (min S ((mem _).mpr ⟨h.le.trans sub, bad⟩))
    · by_contra hv
      have s : L ⊆ A := fun i hi => (mem_insert.mp (sub hi)).resolve_left (fun eq => hv (eq ▸ hi))
      exact lt.ne (full_mono G s full)

omit [DecidableRel G.Adj] in
private lemma submod (A B : Finset V) : ρ G (A ∩ B) + ρ G (A ∪ B) ≤ ρ G A + ρ G B := by
  simpa only [ρ, coe_inter, coe_union] using G.cutRank_inter_add_cutRank_union_le (A : Set V) B

omit [DecidableRel G.Adj] in
private lemma marginal {B A : Finset V} (sub : B ⊆ A) {v : V} (hv : v ∈ B) :
    ρ G (B.erase v) + ρ G A ≤ ρ G B + ρ G (A.erase v) := by
  have hi : B ∩ A.erase v = B.erase v := by ext i; simp [and_left_comm]; aesop
  have hu : B ∪ A.erase v = A := by ext i; by_cases eq : i = v <;> simp [eq, hv, sub hv]; aesop
  simpa [hi, hu] using submod G B (A.erase v)

omit [DecidableRel G.Adj] in
private lemma full_erase_iff (A : Finset V) :
    ρ G A = A.card ↔ ∀ v ∈ A, ρ G (A.erase v) < ρ G A := by
  constructor
  · intro h v hv; rw [full_mono G (erase_subset ..) h, h]; exact card_erase_lt_of_mem hv
  · intro drops
    induction A using Finset.induction_on with
    | empty => exact Nat.eq_zero_of_le_zero (bounded G ∅)
    | @insert u S hu ih =>
      have smaller : ρ G S < ρ G (insert u S) := by simpa [hu] using drops u (mem_insert_self u S)
      have full := ih (fun v hv => by
        have m := marginal G (subset_insert u S) hv
        have d := drops v (mem_insert_of_mem hv); omega)
      have cap := bounded G (insert u S); rw [card_insert_of_notMem hu] at cap ⊢; omega

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma thin {A : Finset V} (k : ℕ) (above : k ≤ ρ G A) :
    ∃ B ⊆ A, B.card = k ∧ ρ G B = k := by
  classical
  let F := A.powerset.filter (fun S => k ≤ ρ G S)
  have mem (S : Finset V) : S ∈ F ↔ S ⊆ A ∧ k ≤ ρ G S := by simp [F]
  obtain ⟨B, hB, min⟩ := F.exists_min_image card ⟨A, (mem _).mpr ⟨Subset.rfl, above⟩⟩
  obtain ⟨sub, le⟩ := (mem _).mp hB
  have below (v : V) (hv : v ∈ B) : ρ G (B.erase v) < k := by
    by_contra! h
    exact (card_erase_lt_of_mem hv).not_ge (min _ ((mem _).mpr ⟨(erase_subset ..).trans sub, h⟩))
  have full := (full_erase_iff G B).mpr fun v hv => (below v hv).trans_le le
  have sz : B.card = k := by
    by_cases empty : B = ∅
    · subst B; simp at full ⊢; omega
    · obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr empty
      have h := below v hv; rw [full_mono G (erase_subset ..) full] at h
      have step := card_erase_add_one hv; omega
  exact ⟨B, sub, sz, full.trans sz⟩

omit [DecidableRel G.Adj] in
/-- **Full-cut-rank subsets on opposite sides of a cut.** If $k\le\rho_G(A)$, then each
side of the cut contains a $k$-vertex set having cut-rank exactly $k$ in the original
graph. The two selected sets are disjoint, including when $k=0$.

Source: Claudet and Perdrix, [Proposition 10, p. 8 and Corollary 1, p. 9](https://arxiv.org/pdf/2402.10678v1#page=9),
for extraction of a full-rank subset and the opposite-side witness. -/
public theorem full_sets_on_both_sides (A : Finset V) (k : ℕ) (hk : k ≤ G.cutRank (A : Set V)) :
    ∃ B ⊆ A, ∃ C ⊆ Aᶜ, B.card = k ∧ C.card = k ∧
      G.cutRank (B : Set V) = k ∧ G.cutRank (C : Set V) = k := by
  obtain ⟨B, sub, sz, rb⟩ := thin G k hk
  have le : k ≤ ρ G Aᶜ := by simpa [ρ, coe_compl, G.cutRank_compl] using hk
  obtain ⟨C, sc, cz, rc⟩ := thin G k le; exact ⟨B, sub, C, sc, sz, cz, rb, rc⟩

/-- **Every vertex belongs to a minimal local set.** In a finite simple graph and for any
specified vertex $v$, there exists a nonempty generator whose support contains $v$ and
is inclusion-minimal among all nonempty local supports. This is global minimality, not
minimality only among local supports that contain $v$.

Source: N. Claudet and S. Perdrix, [*Covering a Graph with Minimal Local Sets*, Theorem 1, §§3–3.1, pp. 8–9](https://arxiv.org/pdf/2402.10678v1#page=8). -/
public theorem exists_minimal_local_set (v : V) : ∃ L, IsMinimalLocalSet G L ∧ v ∈ L := by
  classical
  let F := univ.filter (fun S : Finset V => ρ G S = S.card)
  have mem (S : Finset V) : S ∈ F ↔ ρ G S = S.card := by simp [F]
  obtain ⟨A, ha, maximal⟩ := F.exists_max_image card
    ⟨∅, (mem _).mpr (Nat.eq_zero_of_le_zero (bounded G ∅))⟩
  have full := (mem _).mp ha
  have cover (B : Finset V) (eq : B.card = A.card) (f : ρ G B = B.card) (out : v ∉ B) :
      ∃ L, IsMinimalLocalSet G L ∧ v ∈ L := by
    apply (exists_minimal_mem_iff G v).mpr; refine ⟨B, f, ?_⟩
    apply lt_of_le_of_ne (bounded G _); intro bad
    have le := maximal _ ((mem _).mpr bad); rw [card_insert_of_notMem out, eq] at le; omega
  by_cases hv : v ∈ A
  · obtain ⟨_, _, C, sub, _, sz, _, rc⟩ := full_sets_on_both_sides G A A.card full.ge
    exact cover C sz (rc.trans sz.symm) (fun h => (mem_compl.mp (sub h)) hv)
  · exact cover A rfl full hv

/-- **Generators with a specified exact support.** This is the finite set of all subsets $D$
whose support $D\cup\operatorname{Odd}(D)$ equals $L$, with vertex labels fixed. The empty
support has the single generator $\varnothing$, which does not define a local set.

Source: Claudet and Perdrix, [Proposition 3, p. 5](https://arxiv.org/pdf/2402.10678v1#page=5),
with the empty generator included in the counting function. -/
@[expose] public def generators (L : Finset V) : Finset (Finset V) :=
  univ.filter (fun D => localSupport G D = L)

private lemma cumulative (L : Finset V) :
    ∑ S ∈ L.powerset, (generators G S).card = 2 ^ (L.card - ρ G L) := by
  classical
  rw [← card_generators_within G L, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa [generators] using
    sum_card_fiberwise_eq_card_filter (univ : Finset (Finset V)) L.powerset (localSupport G)

/-- **Cut-rank and generator multiplicities determine one another.** Two graphs on the
same labeled finite vertex type have equal cut-rank on every subset exactly when every
subset has the same number of generators with that exact support in both graphs. Equality
of these data does not assert local equivalence of the graphs.

Source: Claudet and Perdrix, [Proposition 3, p. 5](https://arxiv.org/pdf/2402.10678v1#page=5). -/
public theorem cutRank_eq_iff_generator_counts (H : SimpleGraph V) [DecidableRel H.Adj] :
    (∀ S : Finset V, G.cutRank (S : Set V) = H.cutRank (S : Set V)) ↔
      ∀ S, (generators G S).card = (generators H S).card := by
  classical
  constructor
  · intro rank L
    induction n : L.card using Nat.strong_induction_on generalizing L with
    | ind n ih =>
      have eq : ∑ S ∈ L.powerset, (generators G S).card =
          ∑ S ∈ L.powerset, (generators H S).card := by
        rw [cumulative, cumulative, show ρ G L = ρ H L from rank L]
      have self : L ∈ L.powerset := mem_powerset.mpr Subset.rfl
      have rest : ∑ S ∈ L.powerset.erase L, (generators G S).card =
          ∑ S ∈ L.powerset.erase L, (generators H S).card := by
        apply sum_congr rfl; intro S hs
        have sub := mem_powerset.mp (mem_of_mem_erase hs)
        have strict := Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne_of_mem_erase hs⟩
        exact ih S.card (n ▸ card_lt_card strict) S rfl
      rw [← add_sum_erase _ _ self,
        ← add_sum_erase _ (fun S => (generators H S).card) self, rest] at eq
      omega
  · intro counts L
    have eq : 2 ^ (L.card - ρ G L) = 2 ^ (L.card - ρ H L) := by
      rw [← cumulative, ← cumulative]; exact sum_congr rfl (fun S _ => counts S)
    have h := Nat.pow_right_injective (by decide : 2 ≤ 2) eq
    have g := bounded G L; have h' := bounded H L; change ρ G L = ρ H L; omega

/-- **Local equivalence preserves generator counts and minimal supports.** For each vertex
subset, locally equivalent graphs have the same number of exact-support generators. A
subset is a minimal local set in one graph exactly when it is one in the other. Individual
generators need not remain the same.

Sources:
- N. Claudet and S. Perdrix, [Propositions 2–3, pp. 4–5](https://arxiv.org/pdf/2402.10678v1#page=4), for the characterization by cut-rank and the generator counts.
- S. Oum, [*Rank-width and vertex-minors*, Proposition 2.6, PDF p. 8](https://sangil.dimag.kr/pdf/vertexminor-revision.pdf#page=8), for invariance of cut-rank under local complementation. -/
public theorem locallyEquivalent_preserves {H : SimpleGraph V} [DecidableRel H.Adj]
    (e : G.LocallyEquivalent H) (L : Finset V) : (generators G L).card = (generators H L).card ∧
      (IsMinimalLocalSet G L ↔ IsMinimalLocalSet H L) := by
  refine ⟨((cutRank_eq_iff_generator_counts G H).mp (fun S => (e.cutRank_eq S).symm)) L, ?_⟩
  simp only [minimal_iff_cutRank, e.cutRank_eq]

private lemma notEmpty {L : Finset V} (h : IsMinimalLocalSet G L) : L.Nonempty := by
  obtain ⟨D, ne, rfl⟩ := h.1; exact ne.mono (gen_sub G _)

private lemma split_count {L : Finset V} (h : IsMinimalLocalSet G L) :
    (generators G L).card + 1 = 2 ^ (L.card - ρ G L) := by
  classical
  have ne := (notEmpty G h).ne_empty
  have setEq : univ.filter (fun D => localSupport G D ⊆ L) = insert ∅ (generators G L) := by
    ext D; simp only [mem_filter, mem_univ, true_and, mem_insert, generators]
    constructor
    · intro sub; by_cases e : D = ∅
      · exact Or.inl e
      · exact Or.inr (sub.eq_of_not_ssubset (h.2 D (nonempty_iff_ne_empty.mpr e)))
    · rintro (rfl | e)
      · simp [sup_empty]
      · rw [e]
  have z : ∅ ∉ generators G L := by simp [generators, sup_empty, ne.symm]
  have eq := card_generators_within G L
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, setEq, card_insert_of_notMem z] at eq
  exact eq

omit [DecidableRel G.Adj] in
private lemma changes_one (T : Finset V) (a : V) : ρ G (insert a T) ≤ ρ G T + 1 := by
  have h := submod G T {a}; have b := bounded G {a}
  rw [card_singleton] at b; rw [union_singleton] at h; omega

/-- **A minimal local set has one or three generators.** Its cut-rank deficiency is one
or two, respectively. These counts distinguish generators with the same support and do
not count the empty generator.

Source: Claudet and Perdrix, [Appendix F, Proposition 11, pp. 20–21](https://arxiv.org/pdf/2402.10678v1#page=20),
crediting Van den Nest, Dehaene and De Moor for the stabilizer-formalism result. -/
public theorem minimal_generator_cases {L : Finset V} (h : IsMinimalLocalSet G L) :
    (L.card - G.cutRank (L : Set V) = 1 ∧ (generators G L).card = 1) ∨
    (L.card - G.cutRank (L : Set V) = 2 ∧ (generators G L).card = 3) := by
  classical
  obtain ⟨v, hv⟩ := notEmpty G h
  obtain ⟨lo, proper⟩ := (minimal_iff_cutRank G L).mp h
  have er := proper _ (erase_ssubset hv)
  have marginal := changes_one G Lᶜ v
  have co : insert v Lᶜ = (L.erase v)ᶜ := by ext i; simp
  rw [co] at marginal
  simp only [ρ, coe_compl, G.cutRank_compl] at marginal
  have sz := card_erase_add_one hv
  have count := split_count G h; change _ = 2 ^ (L.card - G.cutRank (L : Set V)) at count
  have cases : L.card - G.cutRank (L : Set V) = 1 ∨ L.card - G.cutRank (L : Set V) = 2 := by omega
  rcases cases with eq | eq <;> rw [eq] at count <;> simp_all

/-- **A cover with at most one minimal local set per vertex.** There is a finite family of
at most $|V|$ inclusion-minimal local sets whose union is the entire vertex set. The
empty graph is covered by the empty family. The sets need not be disjoint.

Source: Claudet and Perdrix, [Theorem 1, pp. 7–9](https://arxiv.org/pdf/2402.10678v1#page=8),
including the linear cover-size observation on p. 7. -/
public theorem exists_minimal_cover : ∃ C : Finset (Finset V), C.card ≤ Fintype.card V ∧
    (∀ L ∈ C, IsMinimalLocalSet G L) ∧ C.biUnion id = univ := by
  classical
  choose L min mem using exists_minimal_local_set G
  refine ⟨univ.image L, card_image_le.trans (by simp), ?_, ?_⟩
  · intro S h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact min i
  · apply eq_univ_of_forall; intro i
    exact mem_biUnion.mpr ⟨L i, mem_image_of_mem _ (mem_univ i), mem i⟩

omit [Fintype V] in
private lemma mark_add (D E : Finset V) : mark (D ∆ E) = mark D + mark E := by
  funext i; by_cases d : i ∈ D <;> by_cases e : i ∈ E <;> simp [mark, mem_symmDiff, d, e]; rfl

/-- **Three generators require an even number of vertices.** If a minimal local set has
two distinct generators $D, E$, their symmetric difference is also a generator, these
three are its entire generator family, and the support has even cardinality.

Sources:
- M. Van den Nest, J. Dehaene and B. De Moor, [*On local unitary versus local Clifford equivalence of stabilizer states*, Lemma 1, p. 3](https://arxiv.org/pdf/quant-ph/0411115v2#page=3), for minimal stabilizer supports.
- N. Claudet and S. Perdrix, [Appendix F, Proposition 11, pp. 20–21](https://arxiv.org/pdf/2402.10678v1#page=20), for the graph formulation and symmetric-difference description. -/
public theorem minimal_distinct_generators {L D E : Finset V} (h : IsMinimalLocalSet G L)
    (hd : localSupport G D = L) (he : localSupport G E = L) (ne : D ≠ E) :
    generators G L = {D, E, D ∆ E} ∧ Even L.card := by
  classical
  let x := mark D; let y := mark E; let u := parityVec G D; let v := parityVec G E
  have add (i : V) : i ∈ localSupport G (D ∆ E) ↔ x i + y i ≠ 0 ∨ u i + v i ≠ 0 := by
    rw [symbol_mem, mark_add]; simp only [parityVec, mark_add, Matrix.mulVec_add, Pi.add_apply]; rfl
  have out {i : V} (hi : i ∉ L) : x i = 0 ∧ u i = 0 ∧ y i = 0 ∧ v i = 0 := by
    have p := mt (symbol_mem G D i).mpr (hd ▸ hi)
    have q := mt (symbol_mem G E i).mpr (he ▸ hi)
    simp only [not_or, not_not] at p q; exact ⟨p.1, p.2, q⟩
  have sub : localSupport G (D ∆ E) ⊆ L := by
    intro i hi; by_contra away; obtain ⟨a, b, c, d⟩ := out away; simp [add, a, b, c, d] at hi
  have hz : localSupport G (D ∆ E) = L := sub.eq_of_not_ssubset (h.2 _ (by simpa using ne))
  have symp := dotProduct_transpose_mulVec (G.adjMatrix K) x y
  rw [transpose_adjMatrix] at symp; change x ⬝ᵥ v = y ⬝ᵥ u at symp
  have bit (i : V) : x i * v i + y i * u i = if i ∈ L then 1 else 0 := by
    by_cases hi : i ∈ L
    · rw [ite_eq_left hi]; have p := (symbol_mem G D i).mp (hd ▸ hi)
      have q := (symbol_mem G E i).mp (he ▸ hi); have r := (add i).mp (hz ▸ hi)
      exact (by decide +kernel : ∀ x u y v : K, (x ≠ 0 ∨ u ≠ 0) → (y ≠ 0 ∨ v ≠ 0) →
        (x + y ≠ 0 ∨ u + v ≠ 0) → x * v + y * u = 1) _ _ _ _ p q r
    · obtain ⟨a, b, c, d⟩ := out hi; simp [a, b, c, d, hi]
  have even : Even L.card := by
    apply ZMod.natCast_eq_zero_iff_even.mp
    calc
      (L.card : K) = ∑ i, (if i ∈ L then (1 : K) else 0) := by simp
      _ = ∑ i, (x i * v i + y i * u i) := sum_congr rfl (fun i _ => (bit i).symm)
      _ = x ⬝ᵥ v + y ⬝ᵥ u := sum_add_distrib
      _ = 0 := by rw [symp, ← two_mul, show (2 : K) = 0 from rfl, zero_mul]
  have hn := (notEmpty G h).ne_empty
  have nd : D ≠ ∅ := fun a => hn (hd ▸ (a ▸ sup_empty G))
  have nE : E ≠ ∅ := fun a => hn (he ▸ (a ▸ sup_empty G))
  have rhs : ({D, E, D ∆ E} : Finset (Finset V)).card = 3 := by
    have a : D ∆ E ≠ D := by simpa [symmDiff_eq_left] using nE
    have b : D ∆ E ≠ E := by simpa [symmDiff_eq_right] using nd
    simp [ne, a.symm, b.symm]
  have incl : ({D, E, D ∆ E} : Finset (Finset V)) ⊆ generators G L := by
    intro F mem; simp only [mem_insert, mem_singleton] at mem
    rcases mem with rfl | rfl | rfl <;> simp [generators, *]
  have upper := minimal_generator_cases G h
  exact ⟨(eq_of_subset_of_card_le incl (by rw [rhs]; omega)).symm, even⟩

/-- **Size bound for every minimal local set.** In a graph on $n$ vertices every minimal
local set has at most $\lfloor n/2\rfloor+1$ vertices. When $4$ divides $n$ the stronger
bound $n/2$ holds. The conclusion concerns each inclusion-minimal set, not just a smallest one.

Source: Claudet and Perdrix, [Proposition 6, p. 6 and Appendix A, p. 16](https://arxiv.org/pdf/2402.10678v1#page=6),
for the upper bounds; existence of extremal examples at all orders is not asserted here. -/
public theorem minimal_size_bound {L : Finset V} (h : IsMinimalLocalSet G L) :
    L.card ≤ Fintype.card V / 2 + 1 ∧ (4 ∣ Fintype.card V → L.card ≤ Fintype.card V / 2) := by
  classical
  have c := bounded G Lᶜ; simp only [ρ, coe_compl, cutRank_compl] at c
  have tot := card_add_card_compl L
  have cases := minimal_generator_cases G h; have high := bounded G L
  change G.cutRank (L : Set V) ≤ L.card at high
  constructor
  · omega
  · intro hd; rcases cases with r | ⟨r, count⟩
    · omega
    · obtain ⟨D, hd', E, he', ne⟩ := Finset.one_lt_card.mp (show 1 < (generators G L).card by omega)
      obtain ⟨_, t, eq⟩ := minimal_distinct_generators G h
        (mem_filter.mp hd').2 (mem_filter.mp he').2 ne
      omega

-- One deterministic search primitive: delete the least vertex whose removal is allowed.
private def prune [LinearOrder V] (allow : Finset V → V → Bool) : ℕ → Finset V → Finset V
  | 0, A => A
  | n + 1, A =>
    let C := A.filter (fun i => allow A i)
    if h : C.Nonempty then prune allow n (A.erase (C.min' h)) else A

omit [Fintype V] in
private lemma prune_spec [LinearOrder V] (allow : Finset V → V → Bool) (good : Finset V → Prop)
    (step : ∀ A, good A → ∀ i ∈ A, allow A i = true → good (A.erase i))
    (n : ℕ) (A : Finset V) (ok : good A) (sz : A.card ≤ n) :
    let B := prune allow n A
    B ⊆ A ∧ good B ∧ ∀ i ∈ B, allow B i = false := by
  induction n generalizing A with
  | zero =>
    have eq : A = ∅ := card_eq_zero.mp (by omega); subst A; simpa [prune] using ok
  | succ n ih =>
    simp only [prune]; split
    next hn =>
      let i := (A.filter fun v => allow A v).min' hn
      have mem := mem_filter.mp ((A.filter fun v => allow A v).min'_mem hn)
      have small : (A.erase i).card < A.card := card_erase_lt_of_mem mem.1
      obtain ⟨sub, g, last⟩ := ih (A.erase i) (step A ok i mem.1 mem.2) (by omega)
      exact ⟨sub.trans (erase_subset ..), g, last⟩
    next hn =>
      refine ⟨Subset.rfl, ok, ?_⟩; intro i hi; by_contra! a
      exact hn ⟨i, mem_filter.mpr ⟨hi, Bool.eq_true_of_not_eq_false a⟩⟩

private def extract [LinearOrder V] (r : Finset V → ℕ) (k : ℕ) (A : Finset V) :=
  prune (fun B i => decide (k < B.card ∧ k ≤ r (B.erase i))) A.card A

omit [DecidableRel G.Adj] in
private lemma extract_spec [LinearOrder V] (k : ℕ) (A : Finset V) (hk : k ≤ ρ G A) :
    let B := extract (ρ G) k A
    B ⊆ A ∧ B.card = k ∧ ρ G B = k := by
  let allow (B : Finset V) (i : V) := decide (k < B.card ∧ k ≤ ρ G (B.erase i))
  let B := extract (ρ G) k A
  obtain ⟨sub, le, stop⟩ := prune_spec allow (fun S => k ≤ ρ G S)
    (fun _ _ _ _ yes => (of_decide_eq_true yes).2) A.card A hk le_rfl
  change k ≤ ρ G B at le; change ∀ i ∈ B, allow B i = false at stop
  have size : B.card = k := by
    have cap := bounded G B; by_contra ne
    have big : k < B.card := by omega
    have below (i : V) (hi : i ∈ B) : ρ G (B.erase i) < k := by
      simpa [allow, big] using stop i hi
    have full := (full_erase_iff G B).mpr fun i hi => (below i hi).trans_le le
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < B.card)
    have d := below i hi; rw [full_mono G (erase_subset ..) full] at d
    have step := card_erase_add_one hi; omega
  exact ⟨sub, size, le.antisymm' ((bounded G B).trans size.le)⟩

private def shrink [LinearOrder V] (r : Finset V → ℕ) (A : Finset V) :=
  prune (fun B i => decide (r (B.erase i) < (B.erase i).card)) A.card A

private lemma shrink_spec [LinearOrder V] {v : V} {A : Finset V} (full : ρ G A = A.card)
    (low : ρ G (insert v A) < (insert v A).card) :
    let L := shrink (ρ G) (insert v A); IsMinimalLocalSet G L ∧ v ∈ L := by
  let T := insert v A
  let allow (S : Finset V) (i : V) := decide (ρ G (S.erase i) < (S.erase i).card)
  let L := shrink (ρ G) T
  obtain ⟨sub, lt, stop⟩ := prune_spec allow (fun S => ρ G S < S.card)
    (fun _ _ _ _ ok => of_decide_eq_true ok) T.card T low le_rfl
  change L ⊆ T at sub; change ρ G L < L.card at lt; change ∀ i ∈ L, allow L i = false at stop
  refine ⟨(minimal_iff_cutRank G L).mpr ⟨lt, ?_⟩, ?_⟩
  · intro S strict; obtain ⟨i, hi, hout⟩ := exists_of_ssubset strict
    have no : (L.erase i).card ≤ ρ G (L.erase i) := by simpa [allow] using stop i hi
    exact full_mono G (subset_erase.mpr ⟨strict.le, hout⟩) ((bounded G _).antisymm no)
  · change v ∈ L; by_contra out
    exact lt.ne (full_mono G (show L ⊆ A from fun i hi => (mem_insert.mp (sub hi)).resolve_left
      (fun e => out (show v ∈ L by rw [← e]; exact hi))) full)

private def grow [LinearOrder V] (r : Finset V → ℕ) (v : V) : ℕ → Finset V → Finset V
  | 0, A => insert v A
  | n + 1, A =>
    let T := insert v A
    if r T = T.card then grow r v n (extract r T.card Tᶜ) else shrink r T

private lemma grow_spec [LinearOrder V] (v : V) (n : ℕ) (A : Finset V) (hv : v ∉ A)
    (full : ρ G A = A.card) (room : Fintype.card V < A.card + n) :
    IsMinimalLocalSet G (grow (ρ G) v n A) ∧ v ∈ grow (ρ G) v n A := by
  induction n generalizing A with
  | zero => have bound := A.card_le_univ; omega
  | succ n ih =>
    simp only [grow]; split
    next yes =>
      let T := insert v A
      have opp : T.card ≤ ρ G Tᶜ := by
        change T.card ≤ G.cutRank (Tᶜ : Finset V); rw [coe_compl, cutRank_compl]; exact yes.ge
      obtain ⟨sub, sz, rank⟩ := extract_spec G T.card Tᶜ opp
      apply ih _ (fun h => mem_compl.mp (sub h) (mem_insert_self ..)) (rank.trans sz.symm)
      rw [sz]; change _ < (insert v A).card + n; rw [card_insert_of_notMem hv]; omega
    next no => exact shrink_spec G full (lt_of_le_of_ne (bounded G _) no)

/-- **Finding a minimal local set through one vertex with a cut-rank oracle.** On an ordered
finite vertex set this returns a candidate using only evaluations of the supplied function
on cuts, full-rank tests, and single-vertex deletions. With the binary cut-rank as oracle,
the returned set is inclusion-minimal and contains the requested vertex.

Source: Claudet and Perdrix, [§3.2, pp. 9–10 and Appendix E, Algorithm 1, p. 20](https://arxiv.org/pdf/2402.10678v1#page=9),
for the two stages of the cover algorithm. The order resolves the choices of vertices. -/
public def through [LinearOrder V] (rankOracle : Finset V → ℕ) (v : V) : Finset V :=
  grow rankOracle v (Fintype.card V + 1) ∅

/-- **Correctness of the cut-rank cover algorithm.** For any oracle agreeing with cut-rank,
the set found through $v$ has a nonempty generator, contains $v$, and contains no smaller
nonempty local support. The guarantee requires equality of the oracle with binary cut-rank.

Source: Claudet and Perdrix, [Theorem 1 and §3.2, pp. 8–10](https://arxiv.org/pdf/2402.10678v1#page=9). -/
public theorem through_spec [LinearOrder V] (rankOracle : Finset V → ℕ)
    (correct : ∀ A, rankOracle A = G.cutRank (A : Set V)) (v : V) :
    IsMinimalLocalSet G (through rankOracle v) ∧ v ∈ through rankOracle v := by
  rw [show rankOracle = ρ G from funext correct]; apply grow_spec G
  · simp
  · exact Nat.eq_zero_of_le_zero (bounded G ∅)
  · simp

end SimpleGraph.LocalSets
