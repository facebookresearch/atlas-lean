/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShellabilityDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.Preorder.Finite

/-!
# SAT reduces to SHELLABILITY

For every fixed `d ≥ 2`, SAT has a polynomial-time many-one reduction to SHELLABILITY of pure
`d`-dimensional complexes (`satDec_polyManyOneRed_shellability`).

Source: X. Goaoc, P. Paták, Z. Patáková, M. Tancer and U. Wagner, "Shellability is NP-complete",
Theorem 1 and Corollary 3, arXiv:1711.08436 (v2, p. 2); Journal of the ACM 66 (2019), Article 21,
doi:10.1145/3314024 (conference version: SoCG 2018).

The complex for `d = 2`, built from 3-COLOR, is derived here. The step to `d > 2`, which adds the
same `d - 2` extra vertices to every facet (a join with a simplex), is from the same paper (v2,
p. 2, cone remark; p. 4, Sec. 2).
-/

namespace MetaMathlibExt.Complexity.NPComplete.Shellability

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-! ### Attaching a facet -/

section Attach

variable {V : Type*} [DecidableEq V] {d : ℕ}

/-- The simplex `σ` meets the union of the simplices in `E` in a nonempty union of simplices with
`d` vertices. -/
private def Attach (d : ℕ) (σ : Finset V) (E : Finset (Finset V)) : Prop :=
  (∃ G ∈ E, (σ ∩ G).card = d) ∧ ∀ G ∈ E, ∃ G' ∈ E, σ ∩ G ⊆ G' ∧ (σ ∩ G').card = d

/-- Families of facets obtained by attaching facets one at a time. -/
private inductive Built (d : ℕ) : Finset (Finset V) → Prop
  | one (σ : Finset V) : Built d {σ}
  | add {σ : Finset V} {E : Finset (Finset V)} :
      Built d E → σ ∉ E → Attach d σ E → Built d (insert σ E)

private theorem Built.exists_list {K : Finset (Finset V)} (h : Built d K) :
    ∃ l : List (Finset V), l.Nodup ∧ l.toFinset = K ∧
      ∀ j : Fin l.length, 0 < j.val → Attach d l[j] (l.take j).toFinset := by
  induction h with
  | one σ =>
    refine ⟨[σ], by simp, by simp, fun j hj => ?_⟩
    have := j.isLt
    simp only [List.length_singleton] at this
    omega
  | @add σ E _ hσ ha ih =>
    obtain ⟨l, hn, rfl, hl⟩ := ih
    refine ⟨l ++ [σ], ?_, by ext; simp, fun j hj => ?_⟩
    · exact List.nodup_append_comm.1 (List.nodup_cons.2 ⟨by simpa using hσ, hn⟩)
    · rcases Nat.lt_or_ge j.val l.length with h | h
      · have := hl ⟨j, h⟩ hj
        simp only [Fin.getElem_fin] at this ⊢
        rwa [List.getElem_append_left h, List.take_append_of_le_length h.le]
      · have hj' : j.val = l.length := by have := j.isLt; simp at this; omega
        have h1 : (l ++ [σ])[j] = σ := by simp [Fin.getElem_fin, hj']
        have h2 : (l ++ [σ]).take j = l := by rw [hj']; simp
        rw [h1, h2]
        exact ha

/-- A ranking of the facets in which every facet but the first is attached to the earlier ones. -/
private def Ranked (d : ℕ) (K : Finset (Finset V)) (r : Finset V → ℕ) : Prop :=
  Set.InjOn r K ∧ ∀ σ ∈ K, (∃ G ∈ K, r G < r σ) → Attach d σ (K.filter fun G => r G < r σ)

private theorem ranked_of_list {l : List (Finset V)}
    (h : ∀ j : Fin l.length, 0 < j.val → Attach d l[j] (l.take j).toFinset) :
    Ranked d l.toFinset fun σ => l.idxOf σ := by
  refine ⟨fun a ha b _ hab => (List.idxOf_inj (by simpa using ha)).1 hab,
    fun σ hσ ⟨G, _, hG⟩ => ?_⟩
  have := h ⟨l.idxOf σ, List.idxOf_lt_length_of_mem (by simpa using hσ)⟩ (Nat.zero_lt_of_lt hG)
  simp only [Fin.getElem_fin, List.getElem_idxOf] at this
  convert this using 1
  ext G'
  simp only [Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun ⟨h1, h2⟩ => (List.mem_take_iff_idxOf_lt h1).2 h2, fun h1 =>
    have h2 := List.mem_of_mem_take h1
    ⟨h2, (List.mem_take_iff_idxOf_lt h2).1 h1⟩⟩

end Attach

/-! ### Enlarging every facet by the same new vertices -/

section Lift

variable {V : Type*} {f : V → ℕ} {X : Finset ℕ} {k : ℕ}

/-- The vertices of `σ`, renamed by `f`, together with the vertices in `X`. -/
private def lift (f : V → ℕ) (X : Finset ℕ) (σ : Finset V) : Finset ℕ := σ.image f ∪ X

private theorem lift_subset (hf : Function.Injective f) (hX : ∀ v, f v ∉ X) {σ τ : Finset V} :
    lift f X σ ⊆ lift f X τ ↔ σ ⊆ τ := by
  refine ⟨fun h v hv => ?_, fun h => Finset.union_subset_union_left (Finset.image_subset_image h)⟩
  have := h (Finset.mem_union_left X (Finset.mem_image_of_mem f hv))
  rcases Finset.mem_union.1 this with h' | h'
  · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h'
    rwa [← hf hwv]
  · exact (hX v h').elim

private theorem lift_injective (hf : Function.Injective f) (hX : ∀ v, f v ∉ X) :
    Function.Injective (lift f X) := fun _ _ h =>
  Finset.Subset.antisymm ((lift_subset hf hX).1 h.subset) ((lift_subset hf hX).1 h.superset)

private theorem card_lift (hf : Function.Injective f) (hX : ∀ v, f v ∉ X) (σ : Finset V) :
    (lift f X σ).card = σ.card + X.card := by
  rw [lift, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hf]
  rw [Finset.disjoint_left]
  rintro _ hv
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hv
  exact hX v

variable [DecidableEq V]

private theorem lift_inter (hf : Function.Injective f) (σ τ : Finset V) :
    lift f X σ ∩ lift f X τ = lift f X (σ ∩ τ) := by
  rw [lift, lift, lift, Finset.image_inter _ _ hf, ← Finset.inter_union_distrib_right]

private theorem attach_lift (hf : Function.Injective f) (hX : ∀ v, f v ∉ X) {σ : Finset V}
    {E : Finset (Finset V)} :
    Attach (k + X.card) (lift f X σ) (E.image (lift f X)) ↔ Attach k σ E := by
  have hc (G : Finset V) :
      (lift f X σ ∩ lift f X G).card = k + X.card ↔ (σ ∩ G).card = k := by
    rw [lift_inter hf, card_lift hf hX, Nat.add_right_cancel_iff]
  simp only [Attach, Finset.exists_mem_image, Finset.forall_mem_image, hc]
  simp only [lift_inter hf, lift_subset hf hX]

private theorem Built.lift (hf : Function.Injective f) (hX : ∀ v, f v ∉ X)
    {K : Finset (Finset V)} (h : Built k K) : Built (k + X.card) (K.image (lift f X)) := by
  induction h with
  | one σ => rw [Finset.image_singleton]; exact .one _
  | add _ hσ ha ih =>
    rw [Finset.image_insert]
    exact .add ih (by rwa [(lift_injective hf hX).mem_finset_image]) ((attach_lift hf hX).2 ha)

private theorem ranked_of_lift (hf : Function.Injective f) (hX : ∀ v, f v ∉ X)
    {K : Finset (Finset V)} {r : Finset ℕ → ℕ}
    (h : Ranked (k + X.card) (K.image (Shellability.lift f X)) r) :
    Ranked k K (r ∘ Shellability.lift f X) := by
  have hm {G : Finset V} (hG : G ∈ K) := Finset.mem_image_of_mem (Shellability.lift f X) hG
  refine ⟨fun a ha b hb hab => lift_injective hf hX (h.1 (hm ha) (hm hb) hab),
    fun σ hσ ⟨G, hG, hlt⟩ => ?_⟩
  have := h.2 _ (hm hσ) ⟨_, hm hG, hlt⟩
  rwa [Finset.filter_image, attach_lift hf hX] at this

end Lift

/-! ### The facets of an instance -/

section Facets

variable {d : ℕ} {i : ShellabilityInstance}

/-- The listed facets, as sets of vertices. -/
private def facetSets (i : ShellabilityInstance) : Finset (Finset ℕ) :=
  (i.map List.toFinset).toFinset

private theorem isPureOfCard_iff_attach (hd : 0 < d) {σ : Finset ℕ} {E : List (Finset ℕ)}
    (hσ : σ.card = d + 1) (hE : ∀ G ∈ E, G.card = d + 1) (hσE : σ ∉ E) :
    IsPureOfCard (intersectionComplex σ E) d ↔ Attach d σ E.toFinset := by
  have hle : ∀ G ∈ E, (σ ∩ G).card ≤ d := by
    intro G hG
    by_contra hlt
    have h1 : σ ∩ G = σ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h2 : σ = G := Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h1)
      (by rw [hσ, hE G hG])
    exact hσE (h2 ▸ hG)
  have hmem (τ) : τ ∈ intersectionComplex σ E ↔ ∃ G ∈ E, τ ⊆ σ ∩ G := by
    simp only [mem_intersectionComplex, Finset.subset_inter_iff]
    tauto
  simp only [isPureOfCard_iff, Attach, List.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    have key : ∀ τ ∈ intersectionComplex σ E, ∃ G' ∈ E, τ ⊆ σ ∩ G' ∧ (σ ∩ G').card = d := by
      intro τ hτ
      obtain ⟨F, hτF, hF⟩ := Finset.exists_le_maximal (intersectionComplex σ E) hτ
      have hc := h2 F hF.1 ⟨hF.1, fun G hG hFG => Finset.Subset.antisymm (hF.2 hG hFG) hFG⟩
      obtain ⟨G', hG', hFG'⟩ := (hmem F).1 hF.1
      exact ⟨G', hG', hτF.trans hFG', le_antisymm (hle G' hG') (hc ▸ Finset.card_le_card hFG')⟩
    refine ⟨?_, fun G hG => ?_⟩
    · obtain ⟨τ, hτ⟩ : (intersectionComplex σ E).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp only [hne, show topCard ∅ = 0 from rfl] at h1
        omega
      obtain ⟨G', hG', -, hc⟩ := key τ hτ
      exact ⟨G', hG', hc⟩
    · obtain ⟨G', hG', h3, hc⟩ := key (σ ∩ G) ((hmem _).2 ⟨G, hG, subset_rfl⟩)
      exact ⟨G', hG', h3.trans Finset.inter_subset_right, hc⟩
  · rintro ⟨⟨G, hG, hc⟩, h2⟩
    refine ⟨le_antisymm (Finset.sup_le fun τ hτ => ?_) ?_, fun F hF hfac => ?_⟩
    · obtain ⟨H, hH, hτH⟩ := (hmem τ).1 hτ
      exact (Finset.card_le_card hτH).trans (hle H hH)
    · rw [← hc]
      exact Finset.le_sup (f := Finset.card) ((hmem _).2 ⟨G, hG, subset_rfl⟩)
    · obtain ⟨H, hH, hFH⟩ := (hmem F).1 hF
      obtain ⟨H', hH', h3, h4⟩ := h2 H hH
      have : σ ∩ H' = F := hfac.2 _ ((hmem _).2 ⟨H', hH', subset_rfl⟩)
        (Finset.subset_inter (hFH.trans Finset.inter_subset_left) (hFH.trans h3))
      rw [← this, h4]

/-- Shellability of a well-formed instance, in terms of `Attach`. -/
private theorem shellabilityFeasible_iff_attach (hd : 0 < d) (hw : WellFormed d i) :
    ShellabilityFeasible d i ↔ ∃ l : List (Finset ℕ), l.Nodup ∧ l.toFinset = facetSets i ∧
      ∀ j : Fin l.length, 0 < j.val → Attach d l[j] (l.take j).toFinset := by
  rw [shellabilityFeasible_iff]
  refine exists_congr fun l => and_congr_right fun hn => ?_
  rw [← and_assoc]
  have hK : ((∀ F ∈ l, IsFacet (complex i) F) ∧ ∀ F ∈ complex i, IsFacet (complex i) F → F ∈ l) ↔
      l.toFinset = facetSets i := by
    simp only [facet_iff hw, facetSets, Finset.ext_iff, List.mem_toFinset]
    exact ⟨fun h F => ⟨h.1 F, fun hF => h.2 F ((facet_iff hw F).2 hF).1 hF⟩,
      fun h => ⟨fun F => (h F).1, fun F _ => (h F).2⟩⟩
  rw [hK]
  refine and_congr_right fun h => forall₂_congr fun j _ => ?_
  have hcard : ∀ F ∈ l, F.card = d + 1 := fun F hF =>
    listed_card hw ((facet_iff hw F).1 ((hK.2 h).1 F hF))
  refine isPureOfCard_iff_attach hd (hcard _ (List.getElem_mem _))
    (fun G hG => hcard G (List.mem_of_mem_take hG)) fun hm => ?_
  have h1 := (List.mem_take_iff_idxOf_lt (List.getElem_mem j.isLt)).1 hm
  rw [List.Nodup.idxOf_getElem hn] at h1
  exact lt_irrefl _ h1

end Facets

/-! ### The complex -/

/-- The vertices of the complex: the poles `x s`, the ends `y u` of the paths, the inner vertices
`c j` of the cap, the vertices `p k a` for the edge at position `k` and the color `a`, and the inner
vertices `w u a k` of the disc of the vertex `u` and the color `a`. -/
private inductive Vertex
  | x (s : Bool)
  | y (u : ℕ)
  | c (j : Fin 5)
  | p (k : ℕ) (a : Fin 3)
  | w (u : ℕ) (a : Fin 3) (k : ℕ)
  deriving DecidableEq

open Vertex

private abbrev Family := Finset (Finset Vertex)

/-- The part of a disc at the pole `x s` between `w u a k` and `w u a (k + 1)`: one triangle,
subdivided by `p k a` when `u` is the endpoint `ep k s` of the edge at position `k`. -/
private def side (ep : ℕ → Bool → ℕ) (u : ℕ) (a : Fin 3) (k : ℕ) (s : Bool) : Family :=
  if ep k s = u then
    {{x s, w u a k, p k a}, {w u a k, p k a, w u a (k + 1)}, {p k a, x s, w u a (k + 1)}}
  else {{w u a k, x s, w u a (k + 1)}}

/-- The part of a disc between `y u` and `w u a j`. -/
private def discTo (ep : ℕ → Bool → ℕ) (u : ℕ) (a : Fin 3) : ℕ → Family
  | 0 => {{y u, x false, w u a 0}, {y u, x true, w u a 0}}
  | j + 1 => discTo ep u a j ∪ side ep u a j false ∪ side ep u a j true

/-- The disc of the vertex `u` and the color `a`, for a graph with `N` edges. -/
private def disc (ep : ℕ → Bool → ℕ) (N u : ℕ) (a : Fin 3) : Family :=
  discTo ep u a N ∪ {{x false, w u a N, y (u + 1)}, {x true, w u a N, y (u + 1)}}

/-- The cap. Its triangles are listed from the last one of a shelling to the first. -/
private def cap : Family :=
  {{c 3, x true, y 0}, {c 0, y 0, c 3}, {c 4, x true, c 3}, {c 1, c 3, c 4}, {c 0, c 1, c 3},
   {x true, c 0, c 1}, {c 2, x true, c 1}, {c 4, x true, c 0}, {c 2, c 4, x true},
   {y 0, c 0, c 4}, {x false, c 2, c 4}, {c 1, x false, c 4}, {y 0, c 1, c 4},
   {c 2, x false, c 1}, {y 0, c 2, c 1}, {c 0, x false, c 2}, {y 0, c 0, c 2},
   {x false, y 0, c 0}}

/-- The complex for a graph with vertices below `n` and `N` edges, where `ep k false` and
`ep k true` are the endpoints of the edge at position `k`. -/
private def triangles (ep : ℕ → Bool → ℕ) (n N : ℕ) : Family :=
  cap ∪ ((Finset.range n ×ˢ Finset.univ).biUnion fun q => disc ep N q.1 q.2) ∪
    {{y n, x false, x true}} ∪
    ((Finset.range N ×ˢ Finset.univ).biUnion fun q => {{x false, x true, p q.1 q.2}})

variable {ep : ℕ → Bool → ℕ} {n N u k : ℕ} {a : Fin 3} {s : Bool} {E E' : Family}
  {T : Finset Vertex} {v v' : Vertex}

private theorem mem_triangles : T ∈ triangles ep n N ↔
    T ∈ cap ∨ (∃ u < n, ∃ a, T ∈ disc ep N u a) ∨ T = {y n, x false, x true} ∨
      ∃ k < N, ∃ a, T = {x false, x true, p k a} := by
  simp only [triangles, Finset.mem_union, Finset.mem_biUnion, Finset.mem_product,
    Finset.mem_range, Finset.mem_univ, and_true, Finset.mem_singleton, Prod.exists, or_assoc,
    exists_and_left]

/-! ### The triangles of a disc -/

private theorem side_subset_disc (hk : k < N) (s : Bool) :
    side ep u a k s ⊆ disc ep N u a := by
  refine subset_trans ?_ (Finset.subset_union_left (s₁ := discTo ep u a N))
  induction N with
  | zero => omega
  | succ N ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
    · exact (ih h).trans (Finset.subset_union_left.trans Finset.subset_union_left)
    · cases s
      · exact Finset.subset_union_right.trans Finset.subset_union_left
      · exact Finset.subset_union_right

private theorem mem_disc_of_side (hk : k < N) (hT : T ∈ side ep u a k s) : T ∈ disc ep N u a :=
  side_subset_disc hk s hT

private theorem first_mem_disc (ep : ℕ → Bool → ℕ) (N u : ℕ) (a : Fin 3) (s : Bool) :
    {y u, x s, w u a 0} ∈ disc ep N u a := by
  refine Finset.mem_union_left _ ?_
  induction N with
  | zero => cases s <;> simp [discTo]
  | succ N ih => exact Finset.mem_union_left _ (Finset.mem_union_left _ ih)

private theorem last_mem_disc (ep : ℕ → Bool → ℕ) (N u : ℕ) (a : Fin 3) (s : Bool) :
    {x s, w u a N, y (u + 1)} ∈ disc ep N u a := by
  refine Finset.mem_union_right _ ?_
  cases s <;> simp

private theorem mem_discTo_iff {j : ℕ} : T ∈ discTo ep u a j ↔
    (∃ s, T = {y u, x s, w u a 0}) ∨ ∃ k < j, ∃ s, T ∈ side ep u a k s := by
  induction j with
  | zero => simp [discTo]
  | succ j ih =>
    simp only [discTo, Finset.mem_union, ih, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or,
      exists_eq_left, Bool.exists_bool, or_assoc]

private theorem mem_disc_iff : T ∈ disc ep N u a ↔ (∃ s, T = {y u, x s, w u a 0}) ∨
    (∃ k < N, ∃ s, T ∈ side ep u a k s) ∨ ∃ s, T = {x s, w u a N, y (u + 1)} := by
  simp only [disc, Finset.mem_union, mem_discTo_iff, Finset.mem_insert, Finset.mem_singleton,
    Bool.exists_bool, or_assoc]

private theorem mem_side (hT : T ∈ side ep u a k s) (hv : v ∈ T) :
    v = x s ∨ v = w u a k ∨ v = w u a (k + 1) ∨ (ep k s = u ∧ v = p k a) := by
  unfold side at hT
  split_ifs at hT with hs <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hT
  · rcases hT with rfl | rfl | rfl <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;> tauto
  · subst hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    tauto

private theorem mem_discTo {j : ℕ} (hT : T ∈ discTo ep u a j) (hv : v ∈ T) :
    (∃ s, v = x s) ∨ v = y u ∨ (∃ k ≤ j, v = w u a k) ∨ ∃ k < j, ∃ s, ep k s = u ∧ v = p k a := by
  rcases mem_discTo_iff.1 hT with ⟨s, rfl⟩ | ⟨k, hk, s, hT⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp
  · rcases mem_side hT hv with h | h | h | h
    · exact .inl ⟨s, h⟩
    · exact .inr (.inr (.inl ⟨k, hk.le, h⟩))
    · exact .inr (.inr (.inl ⟨k + 1, hk, h⟩))
    · exact .inr (.inr (.inr ⟨k, hk, s, h⟩))

private theorem mem_disc (hT : T ∈ disc ep N u a) (hv : v ∈ T) :
    (∃ s, v = x s) ∨ v = y u ∨ v = y (u + 1) ∨ (∃ k ≤ N, v = w u a k) ∨
      ∃ k < N, ∃ s, ep k s = u ∧ v = p k a := by
  simp only [disc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with hT | rfl | rfl
  · rcases mem_discTo hT hv with h | h | h | h <;> simp only [h, true_or, or_true]
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp

private theorem exists_w_mem (hT : T ∈ disc ep N u a) : ∃ k, w u a k ∈ T := by
  rcases mem_disc_iff.1 hT with ⟨s, rfl⟩ | ⟨k, -, s, hT⟩ | ⟨s, rfl⟩
  · exact ⟨0, by simp⟩
  · unfold side at hT
    split_ifs at hT <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    · rcases hT with rfl | rfl | rfl
      exacts [⟨k, by simp⟩, ⟨k, by simp⟩, ⟨k + 1, by simp⟩]
    · exact ⟨k, by simp [hT]⟩
  · exact ⟨N, by simp⟩

private theorem eq_of_w_mem {u' : ℕ} {a' : Fin 3} (hT : T ∈ disc ep N u a)
    (hm : w u' a' k ∈ T) : u' = u ∧ a' = a := by
  have := mem_disc hT hm
  simp only [reduceCtorEq, exists_false, w.injEq, false_or, and_false, or_false] at this
  obtain ⟨_, _, h, h', _⟩ := this
  exact ⟨h, h'⟩

private theorem eq_of_mem_disc {u' : ℕ} {a' : Fin 3} (hT : T ∈ disc ep N u a)
    (hT' : T ∈ disc ep N u' a') : u = u' ∧ a = a' :=
  let ⟨_, hk⟩ := exists_w_mem hT
  eq_of_w_mem hT' hk

private theorem mem_cap (hT : T ∈ cap) (hv : v ∈ T) :
    (∃ s, v = x s) ∨ v = y 0 ∨ ∃ j, v = c j :=
  (by decide : ∀ T ∈ cap, ∀ v ∈ T, (∃ s, v = x s) ∨ v = y 0 ∨ ∃ j, v = c j) T hT v hv

/-! ### Attaching triangles -/

/-- The vertices `v` and `v'` lie in a common member of `E`. -/
private def Joined (E : Family) (v v' : Vertex) : Prop := ∃ T ∈ E, v ∈ T ∧ v' ∈ T

/-- The vertex `v` lies in no member of `E`. -/
private def Absent (E : Family) (v : Vertex) : Prop := ∀ T ∈ E, v ∉ T

/-- A family of triangles built by attaching them one at a time. -/
private def Shelled (E : Family) : Prop := Built 2 E ∧ ∀ T ∈ E, T.card = 3

private instance instDecidableJoined : Decidable (Joined E v v') :=
  inferInstanceAs (Decidable (∃ T ∈ E, v ∈ T ∧ v' ∈ T))

private instance instDecidableAbsent : Decidable (Absent E v) :=
  inferInstanceAs (Decidable (∀ T ∈ E, v ∉ T))

private theorem Joined.of (hT : T ∈ E) (h : v ∈ T ∧ v' ∈ T) : Joined E v v' := ⟨T, hT, h⟩

private theorem Joined.symm (h : Joined E v v') : Joined E v' v :=
  let ⟨T, h1, h2, h3⟩ := h; ⟨T, h1, h3, h2⟩

private theorem Joined.mono (h : Joined E v v') (hE : E ⊆ E') : Joined E' v v' :=
  let ⟨T, h1, h2⟩ := h; ⟨T, hE h1, h2⟩

private theorem absent_union : Absent (E ∪ E') v ↔ Absent E v ∧ Absent E' v := by
  simp only [Absent, Finset.mem_union, or_imp, forall_and]

private theorem absent_insert : Absent (insert T E) v ↔ v ∉ T ∧ Absent E v := by
  simp only [Absent, Finset.mem_insert, or_imp, forall_and, forall_eq]

/-- The triangle `v, b₁, b₂` can be attached when the edge `v, b₁` is present and `b₂` is either
absent or joined to `v` by an edge that is present. -/
private theorem Shelled.grow (h : Shelled E) {b₁ b₂ : Vertex} (hv₁ : v ≠ b₁) (hv₂ : v ≠ b₂)
    (hb : b₁ ≠ b₂) (h1 : Joined E v b₁) (h2 : Absent E b₂ ∨ Joined E v b₂) :
    Shelled (insert {v, b₁, b₂} E) := by
  obtain ⟨T, hT⟩ : ∃ T, T = ({v, b₁, b₂} : Finset Vertex) := ⟨_, rfl⟩
  rw [← hT]
  have hmem (z) : z ∈ T ↔ z = v ∨ z = b₁ ∨ z = b₂ := by simp [hT]
  have hc : T.card = 3 := hT ▸ Finset.card_eq_three.2 ⟨v, b₁, b₂, hv₁, hv₂, hb, rfl⟩
  by_cases hTE : T ∈ E
  · rwa [Finset.insert_eq_of_mem hTE]
  have hle : ∀ G ∈ E, (T ∩ G).card ≤ 2 := by
    intro G hG
    by_contra hlt
    have h3 : T ∩ G = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have h4 : T = G := Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h3)
      (by rw [hc, h.2 G hG])
    exact hTE (h4 ▸ hG)
  have two : ∀ G ∈ E, ∀ z, v ≠ z → z ∈ T → v ∈ G → z ∈ G → (T ∩ G).card = 2 := by
    intro G hG z hz h3 h4 h5
    refine le_antisymm (hle G hG) ?_
    rw [← Finset.card_pair hz]
    exact Finset.card_le_card (Finset.insert_subset (Finset.mem_inter.2 ⟨by simp [hmem], h4⟩)
      (Finset.singleton_subset_iff.2 (Finset.mem_inter.2 ⟨h3, h5⟩)))
  obtain ⟨G₁, hG₁, hv, hb₁⟩ := h1
  have hc₁ := two G₁ hG₁ b₁ hv₁ (by simp [hmem]) hv hb₁
  refine ⟨.add h.1 hTE ⟨⟨G₁, hG₁, hc₁⟩, fun G hG => ?_⟩, by simpa [hc] using h.2⟩
  by_cases hbG : b₂ ∈ G
  · by_cases h3 : (T ∩ G).card = 2
    · exact ⟨G, hG, Finset.inter_subset_right, h3⟩
    · obtain ⟨G₂, hG₂, hv', hb₂⟩ := h2.resolve_left fun h => h G hG hbG
      refine ⟨G₂, hG₂, fun z hz => ?_, two G₂ hG₂ b₂ hv₂ (by simp [hmem]) hv' hb₂⟩
      have h4 : (T ∩ G).card ≤ 1 := by have := hle G hG; omega
      rwa [Finset.card_le_one.1 h4 z hz b₂ (by simp [hmem, hbG])]
  · refine ⟨G₁, hG₁, fun z hz => ?_, hc₁⟩
    rw [Finset.mem_inter, hmem] at hz
    rcases hz with ⟨rfl | rfl | rfl, hz⟩
    exacts [hv, hb₁, (hbG hz).elim]

private theorem shelled_cap : Shelled cap := by
  unfold cap
  iterate 17 refine Shelled.grow ?_ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨.one _, by decide⟩

private theorem Shelled.side (h : Shelled E) (h1 : Joined E (x s) (w u a k))
    (hw : Absent E (w u a (k + 1)) ∨ Joined E (w u a k) (w u a (k + 1)))
    (hp : ep k s = u → Absent E (p k a) ∨ Joined E (x s) (p k a)) :
    Shelled (E ∪ side ep u a k s) ∧ Joined (E ∪ side ep u a k s) (x s) (w u a (k + 1)) ∧
      Joined (E ∪ side ep u a k s) (w u a k) (w u a (k + 1)) := by
  unfold Shellability.side
  split_ifs with hs
  · have h2 := h.grow (b₂ := p k a) (by simp) (by simp) (by simp) h1 (hp hs)
    have h3 := h2.grow (v := w u a k) (b₁ := p k a) (b₂ := w u a (k + 1)) (by simp) (by simp)
      (by simp) (.of (Finset.mem_insert_self _ _) (by simp))
      (hw.imp (fun h => absent_insert.2 ⟨by simp, h⟩) fun h => h.mono (Finset.subset_insert _ _))
    have h4 := h3.grow (v := p k a) (b₁ := x s) (b₂ := w u a (k + 1)) (by simp) (by simp)
      (by simp) (.of (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (by simp))
      (.inr (.of (Finset.mem_insert_self _ _) (by simp)))
    have he : E ∪ {{x s, w u a k, p k a}, {w u a k, p k a, w u a (k + 1)},
        {p k a, x s, w u a (k + 1)}} = insert {p k a, x s, w u a (k + 1)}
        (insert {w u a k, p k a, w u a (k + 1)} (insert {x s, w u a k, p k a} E)) := by
      ext T; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [he]
    exact ⟨h4, .of (Finset.mem_insert_self _ _) (by simp),
      .of (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (by simp)⟩
  · rw [Finset.union_comm, ← Finset.insert_eq]
    exact ⟨h.grow (by simp) (by simp) (by simp) h1.symm hw,
      .of (Finset.mem_insert_self _ _) (by simp), .of (Finset.mem_insert_self _ _) (by simp)⟩

/-- A disc can be attached when its boundary edges at `y u` are present, those at `y (u + 1)` are
present or `y (u + 1)` is absent, its inner path is absent, and each of its vertices `p k a` is
absent or joined to the pole of its disc. -/
private theorem Shelled.disc (h : Shelled E) (hep : ∀ k < N, ep k false ≠ ep k true)
    (hy : ∀ s, Joined E (x s) (y u))
    (hy' : Absent E (y (u + 1)) ∨ ∀ s, Joined E (x s) (y (u + 1)))
    (hw : ∀ k, Absent E (w u a k))
    (hp : ∀ k < N, ∀ s, ep k s = u → Absent E (p k a) ∨ Joined E (x s) (p k a)) :
    Shelled (E ∪ disc ep N u a) := by
  have hsub (j) : E ⊆ E ∪ discTo ep u a j := Finset.subset_union_left
  have main : ∀ j ≤ N, Shelled (E ∪ discTo ep u a j) ∧
      ∀ s, Joined (E ∪ discTo ep u a j) (x s) (w u a j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h1 := h.grow (b₁ := x false) (b₂ := w u a 0) (by simp) (by simp) (by simp) (hy _).symm
        (.inl (hw 0))
      have h2 := h1.grow (v := y u) (b₁ := x true) (b₂ := w u a 0) (by simp) (by simp) (by simp)
        ((hy _).symm.mono (Finset.subset_insert _ _))
        (.inr (.of (Finset.mem_insert_self _ _) (by simp)))
      have he : E ∪ discTo ep u a 0 = insert {y u, x true, w u a 0}
          (insert {y u, x false, w u a 0} E) := by
        ext T; simp only [discTo, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [he]
      refine ⟨h2, fun s => ?_⟩
      cases s
      · exact .of (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (by simp)
      · exact .of (Finset.mem_insert_self _ _) (by simp)
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hp' (hn : Absent E (p j a)) : Absent (E ∪ discTo ep u a j) (p j a) :=
        absent_union.2 ⟨hn, fun G hG hm => by have := mem_discTo hG hm; simp at this⟩
      have h3 := h1.side (ep := ep) (h2 false) (.inl (absent_union.2 ⟨hw (j + 1),
        fun G hG hm => by have := mem_discTo hG hm; simp at this⟩))
        fun hs => (hp j (by omega) _ hs).imp hp' fun h => h.mono (hsub j)
      have h4 := h3.1.side (ep := ep) (s := true) ((h2 true).mono Finset.subset_union_left)
        (.inr h3.2.2) fun hs => (hp j (by omega) _ hs).imp (fun hn => absent_union.2 ⟨hp' hn,
          fun G hG hm => by
            have := mem_side hG hm
            simp only [reduceCtorEq, false_or, and_true] at this
            exact hep j (by omega) (this.trans hs.symm)⟩)
          fun h => h.mono ((hsub j).trans Finset.subset_union_left)
      have he : E ∪ discTo ep u a (j + 1) = E ∪ discTo ep u a j ∪ Shellability.side ep u a j false ∪
          Shellability.side ep u a j true := by
        simp only [discTo, Finset.union_assoc]
      rw [he]
      refine ⟨h4.1, fun s => ?_⟩
      cases s
      · exact h3.2.1.mono Finset.subset_union_left
      · exact h4.2.1
  obtain ⟨h1, h2⟩ := main N le_rfl
  have h3 := h1.grow (v := x false) (b₁ := w u a N) (b₂ := y (u + 1)) (by simp) (by simp) (by simp)
    (h2 _) (hy'.imp (fun hn => absent_union.2 ⟨hn, fun G hG hm => by
      have := mem_discTo hG hm; simp at this⟩) fun h => (h false).mono (hsub N))
  have he : E ∪ Shellability.disc ep N u a = insert {x true, w u a N, y (u + 1)}
      (insert {x false, w u a N, y (u + 1)} (E ∪ discTo ep u a N)) := by
    ext T; simp only [Shellability.disc, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]; tauto
  rw [he, Finset.insert_comm (x true)]
  exact h3.grow (by simp) (by simp) (by simp) ((h2 true).symm.mono (Finset.subset_insert _ _))
    (.inr (.of (Finset.mem_insert_self _ _) (by simp)))

/-! ### A proper coloring gives a shelling -/

/-- The cap and the discs of the vertices `u < m` in the colors `col u`. -/
private def chainTo (ep : ℕ → Bool → ℕ) (N : ℕ) (col : ℕ → Fin 3) (m : ℕ) : Family :=
  cap ∪ (Finset.range m).biUnion fun u => disc ep N u (col u)

/-- The cap, the disc of every vertex `u` in the color `col u`, and the triangle at `y n`. -/
private def chain (ep : ℕ → Bool → ℕ) (n N : ℕ) (col : ℕ → Fin 3) : Family :=
  insert {y n, x false, x true} (chainTo ep N col n)

variable {col : ℕ → Fin 3} {m : ℕ}

private theorem mem_chainTo :
    T ∈ chainTo ep N col m ↔ T ∈ cap ∨ ∃ u < m, T ∈ disc ep N u (col u) := by
  simp only [chainTo, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]

private theorem mem_chain : T ∈ chain ep n N col ↔
    T = {y n, x false, x true} ∨ T ∈ cap ∨ ∃ u < n, T ∈ disc ep N u (col u) := by
  rw [chain, Finset.mem_insert, mem_chainTo]

private theorem chain_subset : chain ep n N col ⊆ triangles ep n N := by
  intro T hT
  rcases mem_chain.1 hT with h | h | ⟨u, hu, h⟩
  · exact mem_triangles.2 (.inr (.inr (.inl h)))
  · exact mem_triangles.2 (.inl h)
  · exact mem_triangles.2 (.inr (.inl ⟨u, hu, _, h⟩))

private theorem shelled_chainTo (hcol : ∀ k < N, col (ep k false) ≠ col (ep k true)) (m : ℕ) :
    Shelled (chainTo ep N col m) ∧ ∀ s, Joined (chainTo ep N col m) (x s) (y m) := by
  induction m with
  | zero =>
    have : chainTo ep N col 0 = cap := by simp [chainTo]
    rw [this]
    exact ⟨shelled_cap, by decide⟩
  | succ m ih =>
    have hsucc : chainTo ep N col (m + 1) = chainTo ep N col m ∪ disc ep N m (col m) := by
      ext T
      simp only [mem_chainTo, Finset.mem_union, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or,
        exists_eq_left, or_assoc]
    rw [hsucc]
    refine ⟨ih.1.disc (fun k hk h => hcol k hk (by rw [h])) ih.2 (.inl fun T hT hm => ?_)
      (fun k T hT hm => ?_) (fun k hk s hs => .inl fun T hT hm => ?_),
      fun s => .of (Finset.mem_union_right _ (last_mem_disc ep N m (col m) s)) (by simp)⟩ <;>
      rcases mem_chainTo.1 hT with hT | ⟨u, hu, hT⟩
    · have := mem_cap hT hm; simp at this
    · have := mem_disc hT hm
      simp only [reduceCtorEq, exists_false, y.injEq, false_or, and_false, or_false] at this
      omega
    · have := mem_cap hT hm; simp at this
    · exact hu.ne (eq_of_w_mem hT hm).1.symm
    · have := mem_cap hT hm; simp at this
    · have := mem_disc hT hm
      simp only [reduceCtorEq, exists_false, p.injEq, false_or, and_false] at this
      obtain ⟨k', _, s', hs', rfl, hc⟩ := this
      have := hcol k hk
      cases s <;> cases s'
      · omega
      · rw [hs, hs'] at this; exact this hc
      · rw [hs, hs'] at this; exact this hc.symm
      · omega

/-- If the coloring is proper, the complex has a shelling. -/
private theorem shelled_triangles (hcol : ∀ k < N, col (ep k false) ≠ col (ep k true)) :
    Shelled (triangles ep n N) := by
  -- First the cap, the discs of the chosen colors and the triangle at `y n`.
  obtain ⟨h₁, h₁'⟩ := shelled_chainTo hcol n
  have h₂ : Shelled (chain ep n N col) := h₁.grow (by simp) (by simp) (by simp) (h₁' false).symm
    (.inr (h₁' true).symm)
  -- Then the triangles that contain both poles.
  let E₃ (S : Finset (ℕ × Fin 3)) : Family :=
    chain ep n N col ∪ S.biUnion fun q => {{x false, x true, p q.1 q.2}}
  have mem₃ {S T} : T ∈ E₃ S ↔
      T ∈ chain ep n N col ∨ ∃ q ∈ S, T = {x false, x true, p q.1 q.2} := by
    simp only [E₃, Finset.mem_union, Finset.mem_biUnion, Finset.mem_singleton]
  have h₃ (S) : Shelled (E₃ S) := by
    induction S using Finset.induction_on with
    | empty => simpa [E₃] using h₂
    | @insert q S _ ih =>
      have he : E₃ (insert q S) = insert {x false, x true, p q.1 q.2} (E₃ S) := by
        ext T; simp only [mem₃, Finset.mem_insert, exists_eq_or_imp]; tauto
      have h0 : Joined (E₃ S) (x false) (x true) :=
        .of (mem₃.2 (.inl (Finset.mem_insert_self _ _))) (by simp)
      have key : Absent (E₃ S) (p q.1 q.2) ∨ ∃ s, Joined (E₃ S) (x s) (p q.1 q.2) := by
        refine or_iff_not_imp_left.2 fun hn => ?_
        simp only [Absent, not_forall, not_not] at hn
        obtain ⟨T, hT, hm⟩ := hn
        rcases mem₃.1 hT with hT' | ⟨q', -, rfl⟩
        · rcases mem_chain.1 hT' with rfl | hT' | ⟨u, hu, hT'⟩
          · simp at hm
          · have := mem_cap hT' hm; simp at this
          · have := mem_disc hT' hm
            simp only [reduceCtorEq, exists_false, p.injEq, false_or, and_false] at this
            obtain ⟨k, hk, s, hs, h5, h6⟩ := this
            refine ⟨s, .of (T := {x s, w u (col u) k, p k (col u)}) (mem₃.2 (.inl (mem_chain.2
              (.inr (.inr ⟨u, hu, mem_disc_of_side (s := s) hk (by simp [side, hs])⟩)))))
              (by simp [h5, h6])⟩
        · exact ⟨false, .of hT ⟨by simp, hm⟩⟩
      rw [he]
      rcases key with hn | ⟨_ | _, hs⟩
      · exact ih.grow (by simp) (by simp) (by simp) h0 (.inl hn)
      · exact ih.grow (by simp) (by simp) (by simp) h0 (.inr hs)
      · rw [Finset.insert_comm (x false)]
        exact ih.grow (by simp) (by simp) (by simp) h0.symm (.inr hs)
  -- Finally the other discs.
  let D := Finset.range N ×ˢ (Finset.univ : Finset (Fin 3))
  have hD : ∀ k < N, ∀ s a, Joined (E₃ D) (x s) (p k a) := fun k hk s a =>
    .of (T := {x false, x true, p k a}) (mem₃.2 (.inr ⟨(k, a), by simp [D, hk], rfl⟩))
      (by cases s <;> simp)
  let E₄ (S : Finset (ℕ × Fin 3)) : Family := E₃ D ∪ S.biUnion fun q => disc ep N q.1 q.2
  have mem₄ {S T} : T ∈ E₄ S ↔ T ∈ E₃ D ∨ ∃ q ∈ S, T ∈ disc ep N q.1 q.2 := by
    simp only [E₄, Finset.mem_union, Finset.mem_biUnion]
  have h₄ (S : Finset (ℕ × Fin 3)) : (∀ q ∈ S, q.1 < n ∧ q.2 ≠ col q.1) → Shelled (E₄ S) := by
    induction S using Finset.induction_on with
    | empty => intro _; simpa [E₄] using h₃ D
    | @insert q S hq ih =>
      intro hS
      obtain ⟨hqn, hqc⟩ := hS q (Finset.mem_insert_self _ _)
      have ih := ih fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have he : E₄ (insert q S) = E₄ S ∪ disc ep N q.1 q.2 := by
        ext T
        simp only [mem₄, Finset.mem_insert, Finset.mem_union, exists_eq_or_imp, or_assoc]
        rw [or_comm (a := T ∈ disc ep N q.1 q.2)]
      have hsub : E₃ D ⊆ E₄ S := Finset.subset_union_left
      have h1 : ∀ T ∈ disc ep N q.1 (col q.1), T ∈ E₄ S := fun T hT =>
        hsub (mem₃.2 (.inl (mem_chain.2 (.inr (.inr ⟨_, hqn, hT⟩)))))
      rw [he]
      refine ih.disc (fun k hk h => hcol k hk (by rw [h]))
        (fun s => .of (h1 _ (first_mem_disc ep N _ _ s)) (by simp))
        (.inr fun s => .of (h1 _ (last_mem_disc ep N _ _ s)) (by simp)) (fun k T hT hm => ?_)
        fun k hk s _ => .inr ((hD k hk s _).mono hsub)
      rcases mem₄.1 hT with hT | ⟨q', hq', hT⟩
      · rcases mem₃.1 hT with hT | ⟨q', -, rfl⟩
        · rcases mem_chain.1 hT with rfl | hT | ⟨u, hu, hT⟩
          · simp at hm
          · have := mem_cap hT hm; simp at this
          · obtain ⟨h, h'⟩ := eq_of_w_mem hT hm
            exact hqc (by rw [h', h])
        · simp at hm
      · obtain ⟨h, h'⟩ := eq_of_w_mem hT hm
        exact hq (by rwa [Prod.ext h h'])
  have he : triangles ep n N =
      E₄ ((Finset.range n ×ˢ Finset.univ).filter fun q => q.2 ≠ col q.1) := by
    ext T
    simp only [mem_triangles, mem₄, mem₃, mem_chain, D, Finset.mem_product, Finset.mem_range,
      Finset.mem_univ, and_true, Finset.mem_filter, Prod.exists]
    constructor
    · rintro (h | ⟨u, hu, a, h⟩ | h | ⟨k, hk, a, h⟩)
      · exact .inl (.inl (.inr (.inl h)))
      · by_cases hc : a = col u
        · exact .inl (.inl (.inr (.inr ⟨u, hu, hc ▸ h⟩)))
        · exact .inr ⟨u, a, ⟨hu, hc⟩, h⟩
      · exact .inl (.inl (.inl h))
      · exact .inl (.inr ⟨k, a, hk, h⟩)
    · rintro (((h | h | ⟨u, hu, h⟩) | ⟨k, a, hk, h⟩) | ⟨u, a, ⟨hu, -⟩, h⟩)
      · exact .inr (.inr (.inl h))
      · exact .inl h
      · exact .inr (.inl ⟨u, hu, _, h⟩)
      · exact .inr (.inr (.inr ⟨k, hk, a, h⟩))
      · exact .inr (.inl ⟨u, hu, a, h⟩)
  rw [he]
  exact h₄ _ fun q hq => by simpa using hq

/-! ### Shared edges -/

/-- The edge of `T` opposite to `v` lies in another member of `S`. -/
private def Shared (S : Family) (T : Finset Vertex) (v : Vertex) : Prop :=
  ∃ T' ∈ S, T' ≠ T ∧ ∀ z ∈ T, z ≠ v → z ∈ T'

private instance instDecidableShared {S : Family} : Decidable (Shared S T v) :=
  inferInstanceAs (Decidable (∃ T' ∈ S, T' ≠ T ∧ ∀ z ∈ T, z ≠ v → z ∈ T'))

private theorem Shared.mono {S S' : Family} (h : S ⊆ S') (hT : Shared S T v) : Shared S' T v :=
  let ⟨T', h1, h2⟩ := hT; ⟨T', h h1, h2⟩

private theorem Shared.of {S : Family} {T' : Finset Vertex} (hT' : T' ∈ S) {z : Vertex}
    (hz : z ∈ T') (hz' : z ∉ T) (h : ∀ z ∈ T, z ≠ v → z ∈ T') : Shared S T v :=
  ⟨T', hT', fun he => hz' (he ▸ hz), h⟩

/-- The edge from the pole `x s` to `w u a j` lies in a triangle of the disc whose third vertex
comes after `w u a j`. -/
private theorem exists_after {j : ℕ} (ep : ℕ → Bool → ℕ) (u : ℕ) (a : Fin 3) (hj : j ≤ N)
    (s : Bool) : ∃ T ∈ disc ep N u a, x s ∈ T ∧ w u a j ∈ T ∧
      ∃ z ∈ T, z = y (u + 1) ∨ (∃ k ≥ j, z = p k a) ∨ ∃ k > j, z = w u a k := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hj
  · exact ⟨_, last_mem_disc ep j u a s, by simp, by simp, y (u + 1), by simp, by simp⟩
  · by_cases h : ep j s = u
    · exact ⟨{x s, w u a j, p j a}, mem_disc_of_side (s := s) hj (by simp [side, h]), by simp,
        by simp, p j a, by simp, by simp⟩
    · exact ⟨{w u a j, x s, w u a (j + 1)}, mem_disc_of_side (s := s) hj (by simp [side, h]),
        by simp, by simp, w u a (j + 1), by simp, by simp⟩

/-- The edge from the pole `x s` to `w u a j` lies in a triangle of the disc whose third vertex
comes before `w u a j`. -/
private theorem exists_before {j : ℕ} (ep : ℕ → Bool → ℕ) (u : ℕ) (a : Fin 3) (hj : j ≤ N)
    (s : Bool) : ∃ T ∈ disc ep N u a, x s ∈ T ∧ w u a j ∈ T ∧
      ∃ z ∈ T, z = y u ∨ (∃ k < j, z = p k a) ∨ ∃ k < j, z = w u a k := by
  cases j with
  | zero => exact ⟨_, first_mem_disc ep N u a s, by simp, by simp, y u, by simp, by simp⟩
  | succ j =>
    by_cases h : ep j s = u
    · exact ⟨{p j a, x s, w u a (j + 1)}, mem_disc_of_side (s := s) hj (by simp [side, h]),
        by simp, by simp, p j a, by simp, by simp⟩
    · exact ⟨{w u a j, x s, w u a (j + 1)}, mem_disc_of_side (s := s) hj (by simp [side, h]),
        by simp, by simp, w u a j, by simp, by simp⟩

/-- Every edge of a triangle of a disc lies in another triangle of the disc, except the four edges
from a pole to `y u` or `y (u + 1)`. -/
private theorem disc_shared (hep : ∀ k < N, ep k false ≠ ep k true) (hT : T ∈ disc ep N u a)
    (hv : v ∈ T) : Shared (disc ep N u a) T v ∨ (∃ s, ∀ z ∈ T, z ≠ v → z = x s ∨ z = y u) ∨
      ∃ s, ∀ z ∈ T, z ≠ v → z = x s ∨ z = y (u + 1) := by
  -- The edge from `x s` to `w u a j`, seen from a triangle with only later or earlier vertices.
  have before {j s} (hj : j ≤ N) (hv : ∀ z ∈ T, z ≠ v → z = x s ∨ z = w u a j)
      (hy : y u ∉ T) (hp : ∀ k < j, p k a ∉ T) (hw : ∀ k < j, w u a k ∉ T) :
      Shared (disc ep N u a) T v := by
    obtain ⟨T', hT', h1, h2, z, hz, hz'⟩ := exists_before ep u a hj s
    refine .of hT' hz ?_ fun z hz hzv => ?_
    · rcases hz' with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      exacts [hy, hp k hk, hw k hk]
    · rcases hv z hz hzv with rfl | rfl <;> assumption
  have after {j s} (hj : j ≤ N) (hv : ∀ z ∈ T, z ≠ v → z = x s ∨ z = w u a j)
      (hy : y (u + 1) ∉ T) (hp : ∀ k ≥ j, p k a ∉ T) (hw : ∀ k > j, w u a k ∉ T) :
      Shared (disc ep N u a) T v := by
    obtain ⟨T', hT', h1, h2, z, hz, hz'⟩ := exists_after ep u a hj s
    refine .of hT' hz ?_ fun z hz hzv => ?_
    · rcases hz' with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
      exacts [hy, hp k hk, hw k hk]
    · rcases hv z hz hzv with rfl | rfl <;> assumption
  rcases mem_disc_iff.1 hT with ⟨s, rfl⟩ | ⟨k, hk, s, hT⟩ | ⟨s, rfl⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact .inl (after (s := s) (Nat.zero_le N) (by simp) (by simp) (by simp)
        (by simp; omega))
    · exact .inl (.of (first_mem_disc ep N u a (!s)) (z := x (!s)) (by simp) (by simp) (by simp))
    · exact .inr (.inl ⟨s, by simp⟩)
  · left
    -- The triangles of the disc that contain the edge from `w u a k` to `w u a (k + 1)`.
    have mid (s') : ∃ T' ∈ disc ep N u a, w u a k ∈ T' ∧ w u a (k + 1) ∈ T' ∧
        if ep k s' = u then p k a ∈ T' else x s' ∈ T' := by
      by_cases h : ep k s' = u
      · exact ⟨{w u a k, p k a, w u a (k + 1)}, mem_disc_of_side (s := s') hk (by simp [side, h]),
          by simp, by simp, by simp [h]⟩
      · exact ⟨{w u a k, x s', w u a (k + 1)}, mem_disc_of_side (s := s') hk (by simp [side, h]),
          by simp, by simp, by simp [h]⟩
    obtain ⟨T', hT', h1, h2, h3⟩ := mid (!s)
    unfold side at hT
    split_ifs at hT with hs <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hT
    · have hs' : ep k (!s) ≠ u := fun h => by
        have := hep k hk
        cases s
        · exact this (hs.trans h.symm)
        · exact this (h.trans hs.symm)
      rw [ite_eq_right hs'] at h3
      have m1 : {x s, w u a k, p k a} ∈ disc ep N u a :=
        mem_disc_of_side (s := s) hk (by simp [side, hs])
      have m2 : {w u a k, p k a, w u a (k + 1)} ∈ disc ep N u a :=
        mem_disc_of_side (s := s) hk (by simp [side, hs])
      have m3 : {p k a, x s, w u a (k + 1)} ∈ disc ep N u a :=
        mem_disc_of_side (s := s) hk (by simp [side, hs])
      rcases hT with rfl | rfl | rfl <;>
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv <;> rcases hv with rfl | rfl | rfl
      · exact .of m2 (z := w u a (k + 1)) (by simp) (by simp) (by simp)
      · exact .of m3 (z := w u a (k + 1)) (by simp) (by simp) (by simp)
      · exact before (s := s) hk.le (by simp) (by simp) (by simp; omega) (by simp; omega)
      · exact .of m3 (z := x s) (by simp) (by simp) (by simp)
      · exact .of hT' h3 (by simp) (by simp [h1, h2])
      · exact .of m1 (z := x s) (by simp) (by simp) (by simp)
      · exact after (s := s) hk (by simp) (by simp) (by simp; omega) (by simp; omega)
      · exact .of m2 (z := w u a k) (by simp) (by simp) (by simp)
      · exact .of m1 (z := w u a k) (by simp) (by simp) (by simp)
    · subst hT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact after (s := s) hk (by simp) (by simp) (by simp) (by simp; omega)
      · split_ifs at h3
        · exact .of hT' h3 (by simp) (by simp [h1, h2])
        · exact .of hT' h3 (by simp) (by simp [h1, h2])
      · exact before (s := s) hk.le (by simp) (by simp) (by simp) (by simp; omega)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact .inl (.of (last_mem_disc ep N u a (!s)) (z := x (!s)) (by simp) (by simp) (by simp))
    · exact .inr (.inr ⟨s, by simp⟩)
    · exact .inl (before (s := s) le_rfl (by simp) (by simp) (by simp) (by simp; omega))

private theorem cap_shared (hT : T ∈ cap) (hv : v ∈ T) :
    Shared cap T v ∨ ∃ s, ∀ z ∈ T, z ≠ v → z = x s ∨ z = y 0 :=
  (by decide : ∀ T ∈ cap, ∀ v ∈ T, Shared cap T v ∨ ∃ s, ∀ z ∈ T, z ≠ v → z = x s ∨ z = y 0)
    T hT v hv

/-- Every edge of a triangle in the union of two discs of a vertex lies in another one. -/
private theorem two_discs_shared {b : Fin 3} (hab : a ≠ b)
    (hep : ∀ k < N, ep k false ≠ ep k true) (hT : T ∈ disc ep N u a) (hv : v ∈ T) :
    Shared (disc ep N u a ∪ disc ep N u b) T v := by
  have hne (k) : w u b k ∉ T := fun hm => hab (eq_of_w_mem hT hm).2.symm
  rcases disc_shared hep hT hv with h | ⟨s, h⟩ | ⟨s, h⟩
  · exact h.mono Finset.subset_union_left
  · refine .of (Finset.mem_union_right _ (first_mem_disc ep N u b s)) (by simp) (hne 0)
      fun z hz hzv => ?_
    rcases h z hz hzv with rfl | rfl <;> simp
  · refine .of (Finset.mem_union_right _ (last_mem_disc ep N u b s)) (by simp) (hne N)
      fun z hz hzv => ?_
    rcases h z hz hzv with rfl | rfl <;> simp

/-- The edge from a pole to `y m` lies in two triangles of `chain`. -/
private theorem chain_shared_of_boundary (hm : m ≤ n) (s : Bool)
    (hv : ∀ z ∈ T, z ≠ v → z = x s ∨ z = y m) : Shared (chain ep n N col) T v := by
  obtain ⟨T₁, h₁, h₁s, h₁m, hT₁⟩ : ∃ T₁ ∈ chain ep n N col, x s ∈ T₁ ∧ y m ∈ T₁ ∧
      (T₁ ∈ cap ∨ ∃ u < m, T₁ ∈ disc ep N u (col u)) := by
    cases m with
    | zero =>
      obtain ⟨T₁, h, h'⟩ := (by decide : ∀ s, ∃ T₁ ∈ cap, x s ∈ T₁ ∧ y 0 ∈ T₁) s
      exact ⟨T₁, mem_chain.2 (.inr (.inl h)), h'.1, h'.2, .inl h⟩
    | succ m =>
      have h := last_mem_disc ep N m (col m) s
      exact ⟨_, mem_chain.2 (.inr (.inr ⟨m, hm, h⟩)), by simp, by simp, .inr ⟨m, by omega, h⟩⟩
  obtain ⟨T₂, h₂, h₂s, h₂m, hT₂⟩ : ∃ T₂ ∈ chain ep n N col, x s ∈ T₂ ∧ y m ∈ T₂ ∧
      (T₂ ∈ disc ep N m (col m) ∨ T₂ = {y n, x false, x true}) := by
    rcases Nat.eq_or_lt_of_le hm with rfl | hm
    · exact ⟨_, mem_chain.2 (.inl rfl), by cases s <;> simp, by simp, .inr rfl⟩
    · have h := first_mem_disc ep N m (col m) s
      exact ⟨_, mem_chain.2 (.inr (.inr ⟨m, hm, h⟩)), by simp, by simp, .inl h⟩
  have hne : T₁ ≠ T₂ := by
    rintro rfl
    rcases hT₂ with h' | rfl
    · obtain ⟨k, hk⟩ := exists_w_mem h'
      rcases hT₁ with h | ⟨u, hu, h⟩
      · have := mem_cap h hk; simp at this
      · exact hu.ne (eq_of_mem_disc h h').1
    · rcases hT₁ with h | ⟨u, hu, h⟩
      · have h3 := mem_cap h (v := y n) (by simp)
        simp only [reduceCtorEq, exists_false, y.injEq, false_or, or_false] at h3
        subst h3
        revert h
        decide
      · obtain ⟨k, hk⟩ := exists_w_mem h
        simp at hk
  by_cases h : T₁ = T
  · refine ⟨T₂, h₂, fun h' => hne (h.trans h'.symm), fun z hz hzv => ?_⟩
    rcases hv z hz hzv with rfl | rfl <;> assumption
  · refine ⟨T₁, h₁, h, fun z hz hzv => ?_⟩
    rcases hv z hz hzv with rfl | rfl <;> assumption

/-- Every edge of a triangle of `chain` lies in another one, except the edge between the poles. -/
private theorem chain_shared (hep : ∀ k < N, ep k false ≠ ep k true)
    (hT : T ∈ chain ep n N col) (hv : v ∈ T) :
    Shared (chain ep n N col) T v ∨ (T = {y n, x false, x true} ∧ v = y n) := by
  rcases mem_chain.1 hT with rfl | h | ⟨u, hu, h⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact .inr ⟨rfl, rfl⟩
    · exact .inl (chain_shared_of_boundary le_rfl true (by simp))
    · exact .inl (chain_shared_of_boundary le_rfl false (by simp))
  · rcases cap_shared h hv with h' | ⟨s, h'⟩
    · exact .inl (h'.mono fun G hG => mem_chain.2 (.inr (.inl hG)))
    · exact .inl (chain_shared_of_boundary (Nat.zero_le n) s h')
  · rcases disc_shared hep h hv with h' | ⟨s, h'⟩ | ⟨s, h'⟩
    · exact .inl (h'.mono fun G hG => mem_chain.2 (.inr (.inr ⟨u, hu, hG⟩)))
    · exact .inl (chain_shared_of_boundary hu.le s h')
    · exact .inl (chain_shared_of_boundary hu s h')

/-! ### Critical triangles -/

section Critical

variable {V : Type*}

/-- Every edge of `T` lies in an earlier member of `K`. -/
private def Critical (K : Finset (Finset V)) (r : Finset V → ℕ) (T : Finset V) : Prop :=
  ∀ v ∈ T, ∃ G ∈ K, r G < r T ∧ ∀ z ∈ T, z ≠ v → z ∈ G

private theorem exists_of_not_critical {K : Finset (Finset V)} {r : Finset V → ℕ} {T : Finset V}
    (h : ¬ Critical K r T) : ∃ v ∈ T, ∀ G ∈ K, r G < r T → ¬ ∀ z ∈ T, z ≠ v → z ∈ G := by
  by_contra hn
  refine h fun v hv => ?_
  by_contra hn'
  exact hn ⟨v, hv, fun G hG hlt hz => hn' ⟨G, hG, hlt, hz⟩⟩

variable [DecidableEq V]

/-- The edges of a family of triangles. -/
private def edges (S : Finset (Finset V)) : Finset (Finset V) := S.biUnion (Finset.powersetCard 2)

/-- The vertices of a family of triangles. -/
private def vertices (S : Finset (Finset V)) : Finset V := S.biUnion id

private theorem card_edges_insert (T : Finset V) (S : Finset (Finset V)) :
    (edges (insert T S)).card = (edges S).card + (T.powersetCard 2 \ edges S).card := by
  rw [edges, Finset.biUnion_insert, ← edges, ← Finset.sdiff_union_self_eq_union,
    Finset.card_union_of_disjoint Finset.sdiff_disjoint, add_comm]

private theorem card_vertices_insert (T : Finset V) (S : Finset (Finset V)) :
    (vertices (insert T S)).card = (vertices S).card + (T \ vertices S).card := by
  rw [vertices, Finset.biUnion_insert, ← vertices, id, ← Finset.sdiff_union_self_eq_union,
    Finset.card_union_of_disjoint Finset.sdiff_disjoint, add_comm]

/-- Attaching a triangle adds at most one edge more than it adds vertices. -/
private theorem card_new_edges_le {T : Finset V} {S : Finset (Finset V)} (hT : T.card = 3)
    (h : Attach 2 T S) : (T.powersetCard 2 \ edges S).card ≤ 1 + (T \ vertices S).card := by
  have hP : (T.powersetCard 2).card = 3 := by rw [Finset.card_powersetCard, hT]; rfl
  have hin : ∀ G ∈ S, (T ∩ G).card = 2 → T ∩ G ∈ T.powersetCard 2 ∩ edges S := fun G hG hc =>
    Finset.mem_inter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.inter_subset_left, hc⟩,
      Finset.mem_biUnion.2 ⟨G, hG, Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, hc⟩⟩⟩
  have hadd := Finset.card_sdiff_add_card_inter (T.powersetCard 2) (edges S)
  obtain ⟨⟨G, hG, hc⟩, h2⟩ := h
  rcases (T \ vertices S).eq_empty_or_nonempty with hv | hv
  · obtain ⟨c, hcT, hcG⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show (T ∩ G).card < T.card by omega)
    obtain ⟨G', hG', hcG'⟩ := Finset.mem_biUnion.1 (Finset.sdiff_eq_empty_iff_subset.1 hv hcT)
    obtain ⟨G₂, hG₂, hsub, hc₂⟩ := h2 G' hG'
    have hne : T ∩ G ≠ T ∩ G₂ := fun he => hcG (he ▸ Finset.mem_inter.2 ⟨hcT,
      hsub (Finset.mem_inter.2 ⟨hcT, hcG'⟩)⟩)
    have h1 := Finset.card_pair hne
    have h2 := Finset.card_le_card (Finset.insert_subset (hin G hG hc)
      (Finset.singleton_subset_iff.2 (hin G₂ hG₂ hc₂)))
    omega
  · have h1 := Finset.card_pos.2 hv
    have h2 := Finset.card_pos.2 ⟨_, hin G hG hc⟩
    omega

open Classical in
/-- In a shelling, the number of critical triangles is at most the Euler characteristic minus
one. -/
private theorem card_critical_le {K : Finset (Finset V)} {r : Finset V → ℕ} (h : Ranked 2 K r)
    (hK : K.Nonempty) (h3 : ∀ T ∈ K, T.card = 3) :
    (K.filter (Critical K r)).card + (edges K).card + 1 ≤ K.card + (vertices K).card := by
  let K' (m : ℕ) := K.filter fun G => r G < m
  have main (m : ℕ) : (K' m).Nonempty →
      ((K' m).filter (Critical K r)).card + (edges (K' m)).card + 1 ≤
        (K' m).card + (vertices (K' m)).card := by
    induction m with
    | zero => rintro ⟨T, hT⟩; simp [K'] at hT
    | succ m ih =>
      intro hne
      by_cases hm : ∃ T ∈ K, r T = m
      · obtain ⟨T, hT, rfl⟩ := hm
        have hins : K' (r T + 1) = insert T (K' (r T)) := by
          ext G
          simp only [K', Finset.mem_filter, Finset.mem_insert, Nat.lt_succ_iff_lt_or_eq]
          refine ⟨fun ⟨h1, h2⟩ => h2.elim (fun h2 => .inr ⟨h1, h2⟩) fun h2 => .inl (h.1 h1 hT h2),
            ?_⟩
          rintro (rfl | ⟨h1, h2⟩)
          exacts [⟨hT, .inr rfl⟩, ⟨h1, .inl h2⟩]
        have hnot : T ∉ K' (r T) := by simp [K']
        rw [hins]
        rcases (K' (r T)).eq_empty_or_nonempty with he | hne'
        · have hcr : ¬ Critical K r T := fun hcr => by
            obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [h3 T hT]; omega : 0 < T.card)
            obtain ⟨G, hG, hlt, -⟩ := hcr v hv
            have : G ∈ K' (r T) := Finset.mem_filter.2 ⟨hG, hlt⟩
            simp [he] at this
          rw [he]
          simp [Finset.filter_singleton, hcr, edges, vertices, h3 T hT, Finset.card_powersetCard]
        · have hat : Attach 2 T (K' (r T)) := h.2 T hT <| by
            obtain ⟨G, hG⟩ := hne'
            exact ⟨G, Finset.mem_filter.1 hG⟩
          have ih := ih hne'
          rw [card_edges_insert, card_vertices_insert, Finset.card_insert_of_notMem hnot,
            Finset.filter_insert]
          split_ifs with hcr
          · have h0 : T.powersetCard 2 \ edges (K' (r T)) = ∅ := by
              rw [Finset.sdiff_eq_empty_iff_subset]
              intro e he
              obtain ⟨h1, h2⟩ := Finset.mem_powersetCard.1 he
              obtain ⟨v, hv, hve⟩ := Finset.exists_mem_notMem_of_card_lt_card
                (show e.card < T.card by rw [h2, h3 T hT]; omega)
              obtain ⟨G, hG, hlt, hz⟩ := hcr v hv
              exact Finset.mem_biUnion.2 ⟨G, Finset.mem_filter.2 ⟨hG, hlt⟩,
                Finset.mem_powersetCard.2 ⟨fun z hz' => hz z (h1 hz') fun h => hve (h ▸ hz'), h2⟩⟩
            rw [h0, Finset.card_empty, Finset.card_insert_of_notMem fun hm =>
              hnot (Finset.mem_filter.1 hm).1]
            omega
          · have := card_new_edges_le (h3 T hT) hat
            omega
      · have : K' (m + 1) = K' m := Finset.filter_congr fun G hG => by
          have : r G ≠ m := fun h => hm ⟨G, hG, h⟩
          omega
        rw [this] at hne ⊢
        exact ih hne
  have hall : K' (K.sup r + 1) = K :=
    Finset.filter_true_of_mem fun G hG => Nat.lt_succ_of_le (Finset.le_sup hG)
  have := main (K.sup r + 1) (by rwa [hall])
  rwa [hall] at this

end Critical

/-! ### Counting vertices, edges and triangles -/

private theorem pair_eq_iff {z z' : Vertex} : ({v, v'} : Finset Vertex) = {z, z'} ↔
    v = z ∧ v' = z' ∨ v = z' ∧ v' = z := by
  rw [← Finset.coe_inj]
  push_cast
  exact Set.pair_eq_pair_iff

/-- The vertices of the cap. -/
private def inner : Finset Vertex := {x false, x true, y 0, c 0, c 1, c 2, c 3, c 4}

/-- The vertices outside the cap. -/
private def outer (n N : ℕ) : Finset Vertex :=
  (Finset.range n).image (fun m => y (m + 1)) ∪
    ((Finset.range n ×ˢ (Finset.univ : Finset (Fin 3))) ×ˢ Finset.range (N + 1)).image
      (fun q => w q.1.1 q.1.2 q.2) ∪
    (Finset.range N ×ˢ (Finset.univ : Finset (Fin 3))).image fun q => p q.1 q.2

private theorem mem_outer : v ∈ outer n N ↔ (∃ m < n, v = y (m + 1)) ∨
    (∃ u < n, ∃ a, ∃ k ≤ N, v = w u a k) ∨ ∃ k < N, ∃ a, v = p k a := by
  simp only [outer, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_product,
    Finset.mem_univ, and_true, Prod.exists, or_assoc, Nat.lt_succ_iff, eq_comm (a := v), and_assoc,
    exists_and_left]

private theorem card_outer (n N : ℕ) : (outer n N).card = n + n * 3 * (N + 1) + N * 3 := by
  rw [outer, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective, Finset.card_image_of_injective, Finset.card_image_of_injective]
  · simp
  · rintro ⟨_, _⟩ ⟨_, _⟩ h; simpa using h
  · rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h; simpa [and_assoc] using h
  · intro _ _ h; simpa using h
  all_goals
    rw [Finset.disjoint_left]
    simp only [Finset.mem_image, Finset.mem_union]
  · rintro _ ⟨_, -, rfl⟩ h
    simp at h
  · rintro _ h ⟨_, -, rfl⟩
    simp at h

private theorem vertices_subset : vertices (triangles ep n N) ⊆ inner ∪ outer n N := by
  intro v hv
  obtain ⟨T, hT, hv⟩ := Finset.mem_biUnion.1 hv
  rw [id] at hv
  have hx (s) : x s ∈ inner ∪ outer n N := Finset.mem_union_left _ (by revert s; decide)
  have hc (j) : c j ∈ inner ∪ outer n N := Finset.mem_union_left _ (by revert j; decide)
  have hp {k} (hk : k < N) (a) : p k a ∈ inner ∪ outer n N :=
    Finset.mem_union_right _ (mem_outer.2 (.inr (.inr ⟨k, hk, a, rfl⟩)))
  have hy {m} (hm : m ≤ n) : y m ∈ inner ∪ outer n N := by
    cases m with
    | zero => exact Finset.mem_union_left _ (by decide)
    | succ m => exact Finset.mem_union_right _ (mem_outer.2 (.inl ⟨m, hm, rfl⟩))
  rcases mem_triangles.1 hT with h | ⟨u, hu, a, h⟩ | rfl | ⟨k, hk, a, rfl⟩
  · rcases mem_cap h hv with ⟨s, rfl⟩ | rfl | ⟨j, rfl⟩
    exacts [hx s, hy (Nat.zero_le n), hc j]
  · rcases mem_disc h hv with ⟨s, rfl⟩ | rfl | rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, s, hs, rfl⟩
    exacts [hx s, hy hu.le, hy hu,
      Finset.mem_union_right _ (mem_outer.2 (.inr (.inl ⟨u, hu, a, k, hk, rfl⟩))), hp hk a]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [hy le_rfl, hx _, hx _]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [hx _, hx _, hp hk a]

private theorem card_triangles_le (ep : ℕ → Bool → ℕ) (n N : ℕ) : (triangles ep n N).card ≤
    18 + 1 + N * 3 + n * 3 * 2 + n * 3 * 2 + n * 3 * 2 * N + N * 3 * 2 + N * 3 * 2 := by
  let I₁ : Finset (ℕ × Fin 3) := Finset.range N ×ˢ Finset.univ
  let I₂ : Finset ((ℕ × Fin 3) × Bool) := (Finset.range n ×ˢ Finset.univ) ×ˢ Finset.univ
  let I₃ : Finset (((ℕ × Fin 3) × Bool) × ℕ) := I₂ ×ˢ Finset.range N
  let I₄ : Finset ((ℕ × Fin 3) × Bool) := I₁ ×ˢ Finset.univ
  have hsub : triangles ep n N ⊆ cap ∪ {{y n, x false, x true}} ∪
      I₁.image (fun q => {x false, x true, p q.1 q.2}) ∪
      I₂.image (fun q => {y q.1.1, x q.2, w q.1.1 q.1.2 0}) ∪
      I₂.image (fun q => {x q.2, w q.1.1 q.1.2 N, y (q.1.1 + 1)}) ∪
      I₃.image (fun q => if ep q.2 q.1.2 = q.1.1.1 then
        {w q.1.1.1 q.1.1.2 q.2, p q.2 q.1.1.2, w q.1.1.1 q.1.1.2 (q.2 + 1)}
        else {w q.1.1.1 q.1.1.2 q.2, x q.1.2, w q.1.1.1 q.1.1.2 (q.2 + 1)}) ∪
      I₄.image (fun q => {x q.2, w (ep q.1.1 q.2) q.1.2 q.1.1, p q.1.1 q.1.2}) ∪
      I₄.image (fun q => {p q.1.1 q.1.2, x q.2, w (ep q.1.1 q.2) q.1.2 (q.1.1 + 1)}) := by
    intro T hT
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, I₁, I₂, I₃, I₄,
      Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    rcases mem_triangles.1 hT with h | ⟨u, hu, a, h⟩ | rfl | ⟨k, hk, a, rfl⟩
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl h))))))
    · rcases mem_disc_iff.1 h with ⟨s, rfl⟩ | ⟨k, hk, s, h⟩ | ⟨s, rfl⟩
      · exact .inl (.inl (.inl (.inl (.inr ⟨((u, a), s), hu, rfl⟩))))
      · unfold side at h
        split_ifs at h with hs <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h
        · rcases h with rfl | rfl | rfl
          · exact .inl (.inr ⟨((k, a), s), hk, by simp only [hs]⟩)
          · exact .inl (.inl (.inr ⟨(((u, a), s), k), ⟨hu, hk⟩, by simp only [hs, ite_true]⟩))
          · exact .inr ⟨((k, a), s), hk, by simp only [hs]⟩
        · exact .inl (.inl (.inr ⟨(((u, a), s), k), ⟨hu, hk⟩, by simp only [h, hs, ite_false]⟩))
      · exact .inl (.inl (.inl (.inr ⟨((u, a), s), hu, rfl⟩)))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr rfl))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr ⟨(k, a), hk, rfl⟩)))))
  have hU {A B : Family} {m m' : ℕ} (hA : A.card ≤ m) (hB : B.card ≤ m') :
      (A ∪ B).card ≤ m + m' := (Finset.card_union_le _ _).trans (Nat.add_le_add hA hB)
  refine (Finset.card_le_card hsub).trans ?_
  repeat' refine hU ?_ ?_
  · decide
  · simp
  all_goals exact Finset.card_image_le.trans (by simp [I₁, I₂, I₃, I₄])

private theorem pair_mem_edges {S : Family} (hT : T ∈ S) (hv : v ∈ T) (hv' : v' ∈ T)
    (hne : v ≠ v') : {v, v'} ∈ edges S :=
  Finset.mem_biUnion.2 ⟨T, hT, Finset.mem_powersetCard.2
    ⟨Finset.insert_subset hv (Finset.singleton_subset_iff.2 hv'), Finset.card_pair hne⟩⟩

private theorem le_card_edges (hlt : ∀ k < N, ∀ s, ep k s < n)
    (hep : ∀ k < N, ep k false ≠ ep k true) :
    26 + 2 * (outer n N).card + (n * 3 + n * 3 * N + n * 3) + (N * 3 * 2 + N * 3 * 2) ≤
      (edges (triangles ep n N)).card := by
  let I₁ : Finset (ℕ × Fin 3) := Finset.range n ×ˢ Finset.univ
  let I₂ : Finset ((ℕ × Fin 3) × ℕ) := I₁ ×ˢ Finset.range N
  let I₃ : Finset ((ℕ × Fin 3) × Bool) := (Finset.range N ×ˢ Finset.univ) ×ˢ Finset.univ
  -- The edges of the cap and the edge between the poles, and the edges from the poles.
  let G₀ : Family := edges cap ∪ {{x false, x true}}
  let G₁ : Family := ((Finset.univ : Finset Bool) ×ˢ outer n N).image fun q => {x q.1, q.2}
  -- The edges of the paths.
  let A₁ : Family := I₁.image fun q => {y q.1, w q.1 q.2 0}
  let A₂ : Family := I₂.image fun q => {w q.1.1 q.1.2 q.2, w q.1.1 q.1.2 (q.2 + 1)}
  let A₃ : Family := I₁.image fun q => {w q.1 q.2 N, y (q.1 + 1)}
  -- The edges from the vertices `p k a` to the paths.
  let B₁ : Family := I₃.image fun q => {p q.1.1 q.1.2, w (ep q.1.1 q.2) q.1.2 q.1.1}
  let B₂ : Family := I₃.image fun q => {p q.1.1 q.1.2, w (ep q.1.1 q.2) q.1.2 (q.1.1 + 1)}
  have ho : ∀ v ∈ outer n N, v ∉ inner := by
    intro v hv
    rcases mem_outer.1 hv with ⟨m, _, rfl⟩ | ⟨u, _, a, k, _, rfl⟩ | ⟨k, _, a, rfl⟩ <;> simp [inner]
  have hx (s) : x s ∈ inner := by revert s; decide
  have hs : ∀ k < N, ∀ s s', ep k s = ep k s' → s = s' := by
    intro k hk s s' h
    have := hep k hk
    cases s <;> cases s' <;> first | rfl | exact (this h).elim | exact (this h.symm).elim
  -- The numbers of these edges.
  have c₀ : G₀.card = 26 := by decide
  have c₁ : G₁.card = 2 * (outer n N).card := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_univ, Fintype.card_bool]
    rintro ⟨s, v⟩ hq ⟨s', v'⟩ hq' h
    simp only [Finset.coe_product, Finset.coe_univ, Set.mem_prod, Set.mem_univ, true_and,
      Finset.mem_coe] at hq hq'
    rcases pair_eq_iff.1 h with ⟨h1, h2⟩ | ⟨rfl, -⟩
    · simp only [x.injEq] at h1
      exact Prod.ext h1 h2
    · exact (ho _ hq' (hx s)).elim
  have a₁ : A₁.card = n * 3 := by
    rw [Finset.card_image_of_injective]
    · simp [I₁]
    · rintro ⟨u, a⟩ ⟨u', a'⟩ h
      simpa [pair_eq_iff] using h
  have a₂ : A₂.card = n * 3 * N := by
    rw [Finset.card_image_of_injective]
    · simp [I₁, I₂]
    · rintro ⟨⟨u, a⟩, k⟩ ⟨⟨u', a'⟩, k'⟩ h
      simp only [pair_eq_iff, w.injEq, Nat.add_right_cancel_iff] at h
      rcases h with ⟨⟨rfl, rfl, rfl⟩, -⟩ | ⟨⟨-, -, h⟩, -, -, h'⟩
      · rfl
      · omega
  have a₃ : A₃.card = n * 3 := by
    rw [Finset.card_image_of_injective]
    · simp [I₁]
    · rintro ⟨u, a⟩ ⟨u', a'⟩ h
      simp only [pair_eq_iff, w.injEq, reduceCtorEq, false_and, or_false] at h
      obtain ⟨⟨rfl, rfl, -⟩, -⟩ := h
      rfl
  have b (i : ℕ) : (I₃.image fun q =>
      ({p q.1.1 q.1.2, w (ep q.1.1 q.2) q.1.2 (q.1.1 + i)} : Finset Vertex)).card = N * 3 * 2 := by
    rw [Finset.card_image_of_injOn]
    · simp [I₃]
    · rintro ⟨⟨k, a⟩, s⟩ hq ⟨⟨k', a'⟩, s'⟩ - h
      simp only [I₃, Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod,
        Set.mem_Iio, Set.mem_univ, and_true] at hq
      simp only [pair_eq_iff, p.injEq, w.injEq, reduceCtorEq, false_and, or_false] at h
      obtain ⟨⟨rfl, rfl⟩, h, -⟩ := h
      rw [hs k hq _ _ h]
  -- The types of their vertices.
  have t₀ : ∀ e ∈ G₀, ∀ v ∈ e, v ∈ inner := by decide
  have t₁ : ∀ e ∈ G₁, ∃ s, ∃ v ∈ outer n N, e = {x s, v} := by
    intro e he
    obtain ⟨⟨s, v⟩, hq, rfl⟩ := Finset.mem_image.1 he
    exact ⟨s, v, (Finset.mem_product.1 hq).2, rfl⟩
  have tA : ∀ e ∈ A₁ ∪ A₂ ∪ A₃, (∀ s, x s ∉ e) ∧ (∀ k a, p k a ∉ e) ∧ ∃ u a k, w u a k ∈ e := by
    intro e he
    simp only [Finset.mem_union, A₁, A₂, A₃, Finset.mem_image] at he
    rcases he with (⟨q, -, rfl⟩ | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩
    · exact ⟨by simp, by simp, q.1, q.2, 0, by simp⟩
    · exact ⟨by simp, by simp, q.1.1, q.1.2, q.2, by simp⟩
    · exact ⟨by simp, by simp, q.1, q.2, N, by simp⟩
  have tB : ∀ e ∈ B₁ ∪ B₂, (∀ s, x s ∉ e) ∧ ∃ k a, p k a ∈ e := by
    intro e he
    simp only [Finset.mem_union, B₁, B₂, Finset.mem_image] at he
    rcases he with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩ <;> exact ⟨by simp, q.1.1, q.1.2, by simp⟩
  -- No edge is counted twice.
  have dA₁ : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨q', -, h⟩ := Finset.mem_image.1 he'
    simp [pair_eq_iff] at h
  have dA₂ : Disjoint (A₁ ∪ A₂) A₃ := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨q', -, rfl⟩ := Finset.mem_image.1 he'
    rcases Finset.mem_union.1 he with he | he <;> obtain ⟨q, -, h⟩ := Finset.mem_image.1 he
    · simp only [pair_eq_iff, reduceCtorEq, false_and, y.injEq, w.injEq, false_or] at h
      omega
    · simp [pair_eq_iff] at h
  have dB : Disjoint B₁ B₂ := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨q', -, h⟩ := Finset.mem_image.1 he'
    simp only [pair_eq_iff, p.injEq, w.injEq, reduceCtorEq, false_and, or_false] at h
    omega
  have d₁ : Disjoint G₀ G₁ := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨s, v, hv, rfl⟩ := t₁ e he'
    exact ho v hv (t₀ _ he v (by simp))
  have d₂ : Disjoint (G₀ ∪ G₁) (A₁ ∪ A₂ ∪ A₃) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨h1, -, u, a, k, h2⟩ := tA e he'
    rcases Finset.mem_union.1 he with he | he
    · have := t₀ _ he _ h2
      simp [inner] at this
    · obtain ⟨s, v, hv, rfl⟩ := t₁ e he
      exact h1 s (by simp)
  have d₃ : Disjoint (G₀ ∪ G₁ ∪ (A₁ ∪ A₂ ∪ A₃)) (B₁ ∪ B₂) := by
    rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨h1, k, a, h2⟩ := tB e he'
    rcases Finset.mem_union.1 he with he | he
    · rcases Finset.mem_union.1 he with he | he
      · have := t₀ _ he _ h2
        simp [inner] at this
      · obtain ⟨s, v, hv, rfl⟩ := t₁ e he
        exact h1 s (by simp)
    · exact (tA e he).2.1 k a h2
  -- All of them belong to the complex.
  have hsub : G₀ ∪ G₁ ∪ (A₁ ∪ A₂ ∪ A₃) ∪ (B₁ ∪ B₂) ⊆ edges (triangles ep n N) := by
    have hdisc {u} (hu : u < n) {a T} (h : T ∈ disc ep N u a) : T ∈ triangles ep n N :=
      mem_triangles.2 (.inr (.inl ⟨u, hu, a, h⟩))
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
    · refine Finset.union_subset (Finset.biUnion_subset_biUnion_of_subset_left _
        fun T hT => mem_triangles.2 (.inl hT)) (Finset.singleton_subset_iff.2 ?_)
      exact pair_mem_edges (mem_triangles.2 (.inr (.inr (.inl rfl)))) (by simp) (by simp) (by simp)
    · intro e he
      obtain ⟨s, v, hv, rfl⟩ := t₁ e he
      have hne : x s ≠ v := fun h => ho v hv (h ▸ hx s)
      rcases mem_outer.1 hv with ⟨m, hm, rfl⟩ | ⟨u, hu, a, k, hk, rfl⟩ | ⟨k, hk, a, rfl⟩
      · exact pair_mem_edges (hdisc hm (last_mem_disc ep N m 0 s)) (by simp) (by simp) hne
      · obtain ⟨T, hT, h1, h2, -⟩ := exists_after ep u a hk s
        exact pair_mem_edges (hdisc hu hT) h1 h2 hne
      · exact pair_mem_edges (mem_triangles.2 (.inr (.inr (.inr ⟨k, hk, a, rfl⟩))))
          (by cases s <;> simp) (by simp) hne
    · intro e he
      simp only [Finset.mem_union, A₁, A₂, A₃, Finset.mem_image, I₁, I₂, Finset.mem_product,
        Finset.mem_range, Finset.mem_univ, and_true] at he
      rcases he with (⟨q, hq, rfl⟩ | ⟨q, ⟨hq, hk⟩, rfl⟩) | ⟨q, hq, rfl⟩
      · exact pair_mem_edges (hdisc hq (first_mem_disc ep N q.1 q.2 false)) (by simp) (by simp)
          (by simp)
      · by_cases h : ep q.2 false = q.1.1
        · exact pair_mem_edges (T := {w q.1.1 q.1.2 q.2, p q.2 q.1.2, w q.1.1 q.1.2 (q.2 + 1)})
            (hdisc hq (mem_disc_of_side (a := q.1.2) (s := false) hk (by simp [side, h])))
            (by simp) (by simp) (by simp)
        · exact pair_mem_edges (T := {w q.1.1 q.1.2 q.2, x false, w q.1.1 q.1.2 (q.2 + 1)})
            (hdisc hq (mem_disc_of_side (a := q.1.2) (s := false) hk (by simp [side, h])))
            (by simp) (by simp) (by simp)
      · exact pair_mem_edges (hdisc hq (last_mem_disc ep N q.1 q.2 false)) (by simp) (by simp)
          (by simp)
    · intro e he
      simp only [Finset.mem_union, B₁, B₂, Finset.mem_image, I₃, Finset.mem_product,
        Finset.mem_range, Finset.mem_univ, and_true] at he
      rcases he with ⟨⟨⟨k, a⟩, s⟩, hk, rfl⟩ | ⟨⟨⟨k, a⟩, s⟩, hk, rfl⟩
      · exact pair_mem_edges (T := {x s, w (ep k s) a k, p k a})
          (hdisc (hlt k hk s) (mem_disc_of_side (a := a) (s := s) hk (by simp [side]))) (by simp)
          (by simp) (by simp)
      · exact pair_mem_edges (T := {p k a, x s, w (ep k s) a (k + 1)})
          (hdisc (hlt k hk s) (mem_disc_of_side (a := a) (s := s) hk (by simp [side]))) (by simp)
          (by simp) (by simp)
  have := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint d₃, Finset.card_union_of_disjoint d₂,
    Finset.card_union_of_disjoint d₁, Finset.card_union_of_disjoint dA₂,
    Finset.card_union_of_disjoint dA₁, Finset.card_union_of_disjoint dB, c₀, c₁, a₁, a₂, a₃,
    show B₁.card = N * 3 * 2 from b 0, show B₂.card = N * 3 * 2 from b 1] at this

private theorem card_of_mem_triangles (hT : T ∈ triangles ep n N) : T.card = 3 := by
  have h3 {v₁ v₂ v₃ : Vertex} (h₁ : v₁ ≠ v₂) (h₂ : v₁ ≠ v₃) (h₃ : v₂ ≠ v₃) :
      ({v₁, v₂, v₃} : Finset Vertex).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, h₁, h₂, h₃, rfl⟩
  rcases mem_triangles.1 hT with h | ⟨u, hu, a, h⟩ | rfl | ⟨k, hk, a, rfl⟩
  · exact shelled_cap.2 T h
  · rcases mem_disc_iff.1 h with ⟨s, rfl⟩ | ⟨k, hk, s, h⟩ | ⟨s, rfl⟩
    · exact h3 (by simp) (by simp) (by simp)
    · unfold side at h
      split_ifs at h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h
      · rcases h with rfl | rfl | rfl <;> exact h3 (by simp) (by simp) (by simp)
      · subst h
        exact h3 (by simp) (by simp) (by simp)
    · exact h3 (by simp) (by simp) (by simp)
  all_goals exact h3 (by simp) (by simp) (by simp)

open Classical in
/-- A shelling of the complex has at most `2 n` critical triangles. -/
private theorem card_critical_triangles_le (hlt : ∀ k < N, ∀ s, ep k s < n)
    (hep : ∀ k < N, ep k false ≠ ep k true) {r : Finset Vertex → ℕ}
    (hr : Ranked 2 (triangles ep n N) r) :
    ((triangles ep n N).filter (Critical (triangles ep n N) r)).card ≤ 2 * n := by
  have h1 := card_critical_le hr ⟨_, mem_triangles.2 (.inr (.inr (.inl rfl)))⟩
    fun T hT => card_of_mem_triangles hT
  have h2 := card_triangles_le ep n N
  have h3 := (Finset.card_le_card (vertices_subset (ep := ep) (n := n) (N := N))).trans
    (Finset.card_union_le _ _)
  have h4 := le_card_edges hlt hep
  have h5 := card_outer n N
  have h6 : n * 3 * (N + 1) = n * 3 * N + n * 3 := by ring
  have h7 : n * 3 * 2 * N = 2 * (n * 3 * N) := by ring
  have h8 : inner.card = 8 := by decide
  omega

/-! ### A shelling gives a proper coloring -/

section Coloring

variable {r : Finset Vertex → ℕ}

/-- The last triangle in two discs of a vertex is critical. -/
private theorem exists_critical {b : Fin 3} (hab : a ≠ b) (hu : u < n)
    (hep : ∀ k < N, ep k false ≠ ep k true) (hr : Set.InjOn r (triangles ep n N)) :
    ∃ T, (T ∈ disc ep N u a ∨ T ∈ disc ep N u b) ∧ Critical (triangles ep n N) r T := by
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image (disc ep N u a ∪ disc ep N u b) r
    ⟨_, Finset.mem_union_left _ (first_mem_disc ep N u a false)⟩
  have hsub : ∀ T ∈ disc ep N u a ∪ disc ep N u b, T ∈ triangles ep n N := fun T hT =>
    mem_triangles.2 (.inr (.inl ⟨u, hu, by
      rcases Finset.mem_union.1 hT with h | h
      exacts [⟨a, h⟩, ⟨b, h⟩]⟩))
  refine ⟨T, Finset.mem_union.1 hT, fun v hv => ?_⟩
  obtain ⟨T', hT', hne, h⟩ : Shared (disc ep N u a ∪ disc ep N u b) T v := by
    rcases Finset.mem_union.1 hT with h | h
    · exact two_discs_shared hab hep h hv
    · rw [Finset.union_comm]; exact two_discs_shared hab.symm hep h hv
  exact ⟨T', hsub T' hT',
    lt_of_le_of_ne (hmax T' hT') fun he => hne (hr (hsub T' hT') (hsub T hT) he), h⟩

open Classical in
/-- If at most `2 n` triangles are critical, one color of each vertex has no critical triangle in
its disc, and no triangle outside the discs is critical. -/
private theorem exists_color_not_critical (hep : ∀ k < N, ep k false ≠ ep k true)
    (hr : Set.InjOn r (triangles ep n N))
    (hc : ((triangles ep n N).filter (Critical (triangles ep n N) r)).card ≤ 2 * n) :
    ∃ col : ℕ → Fin 3, ∀ T ∈ triangles ep n N, (∀ u a, T ∈ disc ep N u a → a = col u) →
      ¬ Critical (triangles ep n N) r T := by
  -- For each vertex, critical triangles in discs of two colors.
  have h2 : ∀ u < n, ∃ (κ : Bool → Fin 3) (F : Bool → Finset Vertex), κ false ≠ κ true ∧
      ∀ b, F b ∈ disc ep N u (κ b) ∧ Critical (triangles ep n N) r (F b) := by
    intro u hu
    have one (a b : Fin 3) (hab : a ≠ b) : ∃ c T, (c = a ∨ c = b) ∧ T ∈ disc ep N u c ∧
        Critical (triangles ep n N) r T := by
      obtain ⟨T, hT | hT, h⟩ := exists_critical hab hu hep hr
      exacts [⟨a, T, .inl rfl, hT, h⟩, ⟨b, T, .inr rfl, hT, h⟩]
    obtain ⟨c₁, T₁, -, h₁⟩ := one 0 1 (by decide)
    obtain ⟨c₂, T₂, hc₂, h₂⟩ := one (c₁ + 1) (c₁ + 2)
      ((by decide : ∀ c : Fin 3, c + 1 ≠ c + 2) c₁)
    refine ⟨fun b => cond b c₂ c₁, fun b => cond b T₂ T₁, ?_, Bool.forall_bool.2 ⟨h₁, h₂⟩⟩
    exact (by decide : ∀ c₁ c₂ : Fin 3, c₂ = c₁ + 1 ∨ c₂ = c₁ + 2 → c₁ ≠ c₂) _ _ hc₂
  choose! κ F hκ hF using h2
  -- There are no others.
  have hinj : Set.InjOn (fun q : ℕ × Bool => F q.1 q.2)
      (Finset.range n ×ˢ (Finset.univ : Finset Bool) : Finset (ℕ × Bool)) := by
    rintro ⟨u, b⟩ hq ⟨u', b'⟩ hq' he
    simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
      Set.mem_univ, and_true] at hq hq'
    dsimp only at he
    obtain ⟨rfl, h⟩ := eq_of_mem_disc (hF u hq b).1 (he ▸ (hF u' hq' b').1)
    have := hκ u hq
    cases b <;> cases b' <;> first | rfl | exact (this h).elim | exact (this h.symm).elim
  have heq := Finset.eq_of_subset_of_card_le
    (s := (Finset.range n ×ˢ (Finset.univ : Finset Bool)).image fun q => F q.1 q.2)
    (t := (triangles ep n N).filter (Critical (triangles ep n N) r)) (fun T hT => by
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
        and_true] at hT
      obtain ⟨q, hq, rfl⟩ := hT
      exact Finset.mem_filter.2 ⟨mem_triangles.2 (.inr (.inl ⟨_, hq, _, (hF _ hq _).1⟩)),
        (hF _ hq _).2⟩)
    (by rw [Finset.card_image_of_injOn hinj]; simpa [mul_comm] using hc)
  choose col hcol using fun u =>
    (by decide : ∀ a b : Fin 3, ∃ c, c ≠ a ∧ c ≠ b) (κ u false) (κ u true)
  refine ⟨col, fun T hT hd h => ?_⟩
  have := heq.symm ▸ Finset.mem_filter.2 ⟨hT, h⟩
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    and_true] at this
  obtain ⟨⟨u, b⟩, hq, rfl⟩ := this
  have h' := hd u _ (hF u hq b).1
  cases b
  exacts [(hcol u).1 h'.symm, (hcol u).2 h'.symm]

/-- If the complex has a shelling, the graph has a proper coloring. -/
private theorem coloring_of_ranked (hlt : ∀ k < N, ∀ s, ep k s < n)
    (hep : ∀ k < N, ep k false ≠ ep k true) (hr : Ranked 2 (triangles ep n N) r) :
    ∃ col : ℕ → Fin 3, ∀ k < N, col (ep k false) ≠ col (ep k true) := by
  classical
  obtain ⟨col, hcol⟩ := exists_color_not_critical hep hr.1 (card_critical_triangles_le hlt hep hr)
  have hbase : {y n, x false, x true} ∈ chain ep n N col := mem_chain.2 (.inl rfl)
  -- The last triangle of `chain` is not critical, so it is the one at `y n`: every other edge of
  -- a triangle of `chain` lies in an earlier one.
  obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image (chain ep n N col) r ⟨_, hbase⟩
  obtain ⟨v, hv, h0⟩ := exists_of_not_critical (hcol T₀ (chain_subset hT₀) fun u a h => by
    obtain ⟨k, hk⟩ := exists_w_mem h
    rcases mem_chain.1 hT₀ with rfl | h' | ⟨u', hu', h'⟩
    · simp at hk
    · have := mem_cap h' hk; simp at this
    · obtain ⟨rfl, h2⟩ := eq_of_mem_disc h h'; exact h2)
  obtain ⟨rfl, rfl⟩ : T₀ = {y n, x false, x true} ∧ v = y n := by
    refine (chain_shared hep hT₀ hv).resolve_left ?_
    rintro ⟨T', hT', hne, h⟩
    exact h0 T' (chain_subset hT') (lt_of_le_of_ne (hmax T' hT')
      fun he => hne (hr.1 (chain_subset hT') (chain_subset hT₀) he)) h
  refine ⟨col, fun k hk he => ?_⟩
  -- So all of `chain` comes before the triangle that joins `p k a` to the poles. If both endpoints
  -- had the color `a`, every edge of that triangle would lie in an earlier one.
  have hD : {x false, x true, p k (col (ep k false))} ∈ triangles ep n N :=
    mem_triangles.2 (.inr (.inr (.inr ⟨k, hk, _, rfl⟩)))
  have hlast : r {y n, x false, x true} < r {x false, x true, p k (col (ep k false))} := by
    by_contra hge
    refine h0 _ hD (lt_of_le_of_ne (not_lt.1 hge) fun h => ?_) (by simp)
    have := Finset.ext_iff.1 (hr.1 hD (chain_subset hbase) h) (y n)
    simp at this
  have hside (s) : {x s, w (ep k s) (col (ep k s)) k, p k (col (ep k s))} ∈ chain ep n N col :=
    mem_chain.2 (.inr (.inr ⟨ep k s, hlt k hk s, mem_disc_of_side (s := s) hk (by simp [side])⟩))
  have hside' (s) := lt_of_le_of_lt (hmax _ (hside s)) hlast
  obtain ⟨v, hv, h1⟩ := exists_of_not_critical (hcol _ hD fun u a h => by
    obtain ⟨k, hk⟩ := exists_w_mem h
    simp at hk)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact h1 _ (chain_subset (hside true)) (hside' true) (by simp [he])
  · exact h1 _ (chain_subset (hside false)) (hside' false) (by simp)
  · exact h1 _ (chain_subset hbase) hlast (by simp)

end Coloring

/-! ### The list of facets -/

/-- The number of a vertex. The numbers below `m` are left free. -/
private def code (m : ℕ) : Vertex → ℕ
  | x s => 5 * s.toNat + m
  | y u => 5 * u + (m + 1)
  | c j => 5 * j.val + (m + 2)
  | p k a => 5 * Nat.pair k a.val + (m + 3)
  | w u a k => 5 * Nat.pair u (Nat.pair a.val k) + (m + 4)

private theorem code_injective (m : ℕ) : Function.Injective (code m) := by
  intro v v' h
  cases v <;> cases v' <;> simp only [code] at h <;> try omega
  · rename_i s s'
    cases s <;> cases s' <;> simp at h ⊢
  · congr 1; omega
  · congr 1; ext; omega
  · rename_i k a k' a'
    have := Nat.pair_eq_pair.1 (show Nat.pair k a.val = Nat.pair k' a'.val by omega)
    rw [this.1, Fin.ext this.2]
  · rename_i u a k u' a' k'
    have h1 := Nat.pair_eq_pair.1
      (show Nat.pair u (Nat.pair a.val k) = Nat.pair u' (Nat.pair a'.val k') by omega)
    have h2 := Nat.pair_eq_pair.1 h1.2
    rw [h1.1, Fin.ext h2.1, h2.2]

private theorem le_code (m : ℕ) (v : Vertex) : m ≤ code m v := by
  cases v <;> simp only [code] <;> omega

/-- A listed facet: a triangle together with the numbers below `m`. -/
private def facet (m : ℕ) (v₁ v₂ v₃ : Vertex) : List ℕ :=
  code m v₁ :: code m v₂ :: code m v₃ :: List.range m

/-- The triangles of `side`, for an edge with its position. -/
private def sideList (m u : ℕ) (a : Fin 3) (q : (ℕ × ℕ) × ℕ) (s : Bool) : List (List ℕ) :=
  if cond s q.1.2 q.1.1 = u then
    [facet m (x s) (w u a q.2) (p q.2 a), facet m (w u a q.2) (p q.2 a) (w u a (q.2 + 1)),
      facet m (p q.2 a) (x s) (w u a (q.2 + 1))]
  else [facet m (w u a q.2) (x s) (w u a (q.2 + 1))]

/-- The triangles of `disc`. -/
private def discList (m : ℕ) (es : List (ℕ × ℕ)) (u : ℕ) (a : Fin 3) : List (List ℕ) :=
  facet m (y u) (x false) (w u a 0) :: facet m (y u) (x true) (w u a 0) ::
    facet m (x false) (w u a es.length) (y (u + 1)) ::
    facet m (x true) (w u a es.length) (y (u + 1)) ::
    es.zipIdx.flatMap fun q => sideList m u a q false ++ sideList m u a q true

/-- The triangles of `cap`. -/
private def capList : List (Vertex × Vertex × Vertex) :=
  [(c 3, x true, y 0), (c 0, y 0, c 3), (c 4, x true, c 3), (c 1, c 3, c 4), (c 0, c 1, c 3),
   (x true, c 0, c 1), (c 2, x true, c 1), (c 4, x true, c 0), (c 2, c 4, x true),
   (y 0, c 0, c 4), (x false, c 2, c 4), (c 1, x false, c 4), (y 0, c 1, c 4),
   (c 2, x false, c 1), (y 0, c 2, c 1), (c 0, x false, c 2), (y 0, c 0, c 2),
   (x false, y 0, c 0)]

/-- The instance of SHELLABILITY in dimension `m + 2` for the graph with vertices below `n` and
edge list `es`. -/
private def facetList (m n : ℕ) (es : List (ℕ × ℕ)) : ShellabilityInstance :=
  facet m (y n) (x false) (x true) :: capList.map (fun t => facet m t.1 t.2.1 t.2.2) ++
    ((List.range n).flatMap fun u => discList m es u 0 ++ discList m es u 1 ++ discList m es u 2) ++
    es.zipIdx.flatMap fun q => [facet m (x false) (x true) (p q.2 0),
      facet m (x false) (x true) (p q.2 1), facet m (x false) (x true) (p q.2 2)]

/-- The endpoints of the edge at position `k`. -/
private def ends (es : List (ℕ × ℕ)) (k : ℕ) (s : Bool) : ℕ :=
  cond s (es.getD k (0, 0)).2 (es.getD k (0, 0)).1

section FacetList

variable {es : List (ℕ × ℕ)} {F : Finset ℕ}

private theorem mem_facetSets_cons {t : List ℕ} {L : List (List ℕ)} :
    F ∈ facetSets (t :: L) ↔ F = t.toFinset ∨ F ∈ facetSets L := by simp [facetSets]

private theorem mem_facetSets_append {L L' : List (List ℕ)} :
    F ∈ facetSets (L ++ L') ↔ F ∈ facetSets L ∨ F ∈ facetSets L' := by simp [facetSets]

private theorem mem_facetSets_flatMap {ι : Type*} {I : List ι} {g : ι → List (List ℕ)} :
    F ∈ facetSets (I.flatMap g) ↔ ∃ i ∈ I, F ∈ facetSets (g i) := by
  simp only [facetSets, List.mem_toFinset, List.mem_map, List.mem_flatMap]
  exact ⟨fun ⟨t, ⟨i, hi, ht⟩, h⟩ => ⟨i, hi, t, ht, h⟩, fun ⟨i, hi, t, ht, h⟩ => ⟨t, ⟨i, hi, ht⟩, h⟩⟩

private theorem toFinset_facet (m : ℕ) (v₁ v₂ v₃ : Vertex) :
    (facet m v₁ v₂ v₃).toFinset = lift (code m) (Finset.range m) {v₁, v₂, v₃} := by
  simp [facet, lift, List.toFinset_range, Finset.image_insert, Finset.insert_union]

private theorem mem_facetSets_sideList {q : (ℕ × ℕ) × ℕ} (hq : q ∈ es.zipIdx) :
    F ∈ facetSets (sideList m u a q s) ↔
      ∃ T ∈ side (ends es) u a q.2 s, F = lift (code m) (Finset.range m) T := by
  have hs : ends es q.2 s = cond s q.1.2 q.1.1 := by
    rw [ends, List.getD_eq_getElem?_getD, List.mem_zipIdx_iff_getElem?.1 hq]
    rfl
  unfold sideList side
  rw [hs]
  split_ifs <;> simp [facetSets, toFinset_facet]

private theorem mem_zipIdx {k : ℕ} (hk : k < es.length) : (es[k], k) ∈ es.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 (by simp [hk])

private theorem mem_facetSets_discList : F ∈ facetSets (discList m es u a) ↔
    ∃ T ∈ disc (ends es) es.length u a, F = lift (code m) (Finset.range m) T := by
  simp only [discList, mem_facetSets_cons, mem_facetSets_flatMap, mem_facetSets_append,
    toFinset_facet]
  constructor
  · rintro (rfl | rfl | rfl | rfl | ⟨q, hq, h⟩)
    · exact ⟨_, first_mem_disc _ _ u a _, rfl⟩
    · exact ⟨_, first_mem_disc _ _ u a _, rfl⟩
    · exact ⟨_, last_mem_disc _ _ u a _, rfl⟩
    · exact ⟨_, last_mem_disc _ _ u a _, rfl⟩
    · rcases h with h | h
      all_goals
        obtain ⟨T, hT, rfl⟩ := (mem_facetSets_sideList hq).1 h
        exact ⟨T, mem_disc_of_side (List.snd_lt_of_mem_zipIdx hq) hT, rfl⟩
  · rintro ⟨T, hT, rfl⟩
    rcases mem_disc_iff.1 hT with ⟨_ | _, rfl⟩ | ⟨k, hk, s, h⟩ | ⟨_ | _, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · refine .inr (.inr (.inr (.inr ⟨_, mem_zipIdx hk, ?_⟩)))
      cases s
      · exact .inl ((mem_facetSets_sideList (mem_zipIdx hk)).2 ⟨T, h, rfl⟩)
      · exact .inr ((mem_facetSets_sideList (mem_zipIdx hk)).2 ⟨T, h, rfl⟩)
    · exact .inr (.inr (.inl rfl))
    · exact .inr (.inr (.inr (.inl rfl)))

private theorem mem_facetSets_capList :
    F ∈ facetSets (capList.map fun t => facet m t.1 t.2.1 t.2.2) ↔
      ∃ T ∈ cap, F = lift (code m) (Finset.range m) T := by
  have : cap = (capList.map fun t => ({t.1, t.2.1, t.2.2} : Finset Vertex)).toFinset := by decide
  rw [this]
  simp only [facetSets, List.map_map, List.mem_toFinset, List.mem_map, Function.comp_apply,
    toFinset_facet, eq_comm]
  exact ⟨fun ⟨t, ht, h⟩ => ⟨_, ⟨t, ht, rfl⟩, h⟩, fun ⟨_, ⟨t, ht, h'⟩, h⟩ => ⟨t, ht, h' ▸ h⟩⟩

/-- The listed facets are the triangles of the complex, each with the numbers below `m`. -/
private theorem facetSets_facetList (m n : ℕ) (es : List (ℕ × ℕ)) : facetSets (facetList m n es) =
    (triangles (ends es) n es.length).image (lift (code m) (Finset.range m)) := by
  ext F
  have h3 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  simp only [facetList, List.cons_append, mem_facetSets_append, mem_facetSets_cons,
    mem_facetSets_flatMap, toFinset_facet, mem_facetSets_discList, mem_facetSets_capList,
    Finset.mem_image, mem_triangles, List.mem_range, eq_comm (b := F)]
  constructor
  · rintro (rfl | (⟨T, h, rfl⟩ | ⟨u, hu, h⟩) | ⟨q, hq, h⟩)
    · exact ⟨_, .inr (.inr (.inl rfl)), rfl⟩
    · exact ⟨T, .inl h, rfl⟩
    · rcases h with (⟨T, hT, rfl⟩ | ⟨T, hT, rfl⟩) | ⟨T, hT, rfl⟩ <;>
        exact ⟨T, .inr (.inl ⟨u, hu, _, hT⟩), rfl⟩
    · have hk := List.snd_lt_of_mem_zipIdx hq
      rcases h with rfl | rfl | rfl | h
      · exact ⟨_, .inr (.inr (.inr ⟨_, hk, _, rfl⟩)), rfl⟩
      · exact ⟨_, .inr (.inr (.inr ⟨_, hk, _, rfl⟩)), rfl⟩
      · exact ⟨_, .inr (.inr (.inr ⟨_, hk, _, rfl⟩)), rfl⟩
      · simp [facetSets] at h
  · rintro ⟨T, h | ⟨u, hu, a, hT⟩ | rfl | ⟨k, hk, a, rfl⟩, rfl⟩
    · exact .inr (.inl (.inl ⟨T, h, rfl⟩))
    · refine .inr (.inl (.inr ⟨u, hu, ?_⟩))
      rcases h3 a with rfl | rfl | rfl
      · exact .inl (.inl ⟨T, hT, rfl⟩)
      · exact .inl (.inr ⟨T, hT, rfl⟩)
      · exact .inr ⟨T, hT, rfl⟩
    · exact .inl rfl
    · refine .inr (.inr ⟨_, mem_zipIdx hk, ?_⟩)
      rcases h3 a with rfl | rfl | rfl <;> simp

private theorem facet_ok {v₁ v₂ v₃ : Vertex} (h₁ : v₁ ≠ v₂) (h₂ : v₁ ≠ v₃) (h₃ : v₂ ≠ v₃) :
    (facet m v₁ v₂ v₃).Nodup ∧ (facet m v₁ v₂ v₃).length = m + 2 + 1 := by
  have hi := code_injective m
  refine ⟨?_, by simp [facet]⟩
  simp only [facet, List.nodup_cons, List.mem_cons, List.mem_range, not_or, not_lt, le_code,
    and_true, List.nodup_range]
  exact ⟨⟨hi.ne h₁, hi.ne h₂⟩, hi.ne h₃⟩

private theorem wellFormed_facetList (m n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (m + 2) (facetList m n es) := by
  refine (wellFormed_iff _ _).2 ⟨by simp [facetList], ?_⟩
  have hd {u a} : ∀ σ ∈ discList m es u a, σ.Nodup ∧ σ.length = m + 2 + 1 := by
    simp only [discList, sideList, List.mem_cons, List.mem_flatMap, List.mem_append]
    rintro σ (rfl | rfl | rfl | rfl | ⟨q, -, h | h⟩)
    iterate 4 exact facet_ok (by simp) (by simp) (by simp)
    all_goals
      split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      · rcases h with rfl | rfl | rfl <;> exact facet_ok (by simp) (by simp) (by simp)
      · subst h
        exact facet_ok (by simp) (by simp) (by simp)
  have hc : ∀ t ∈ capList, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by decide
  simp only [facetList, List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap,
    List.not_mem_nil, or_false]
  rintro σ (((rfl | ⟨t, ht, rfl⟩) | ⟨u, -, (h | h) | h⟩) | ⟨q, -, rfl | rfl | rfl⟩)
  · exact facet_ok (by simp) (by simp) (by simp)
  · exact facet_ok (hc t ht).1 (hc t ht).2.1 (hc t ht).2.2
  iterate 3 exact hd σ h
  all_goals exact facet_ok (by simp) (by simp) (by simp)

open Cslib.Complexity.Karp in
/-- The instance is feasible exactly when the graph has a proper coloring with three colors. -/
private theorem feasible_facetList_iff (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ShellabilityFeasible (m + 2) (facetList m n es) ↔ ∃ col, ColProper col es := by
  have hf := code_injective m
  have hX (v) : code m v ∉ Finset.range m := by simpa using le_code m v
  have hget (k) (hk : k < es.length) (s) : ends es k s = cond s es[k].2 es[k].1 := by
    simp [ends, List.getD_eq_getElem?_getD, hk]
  have hlt : ∀ k < es.length, ∀ s, ends es k s < n := by
    intro k hk s
    rw [hget k hk]
    cases s
    exacts [(hb _ (List.getElem_mem hk)).1, (hb _ (List.getElem_mem hk)).2.1]
  have hep : ∀ k < es.length, ends es k false ≠ ends es k true := by
    intro k hk
    rw [hget k hk, hget k hk]
    exact (hb _ (List.getElem_mem hk)).2.2
  have hcard : 2 + (Finset.range m).card = m + 2 := by rw [Finset.card_range, add_comm]
  rw [shellabilityFeasible_iff_attach (by omega) (wellFormed_facetList m n es), facetSets_facetList]
  constructor
  · rintro ⟨l, -, hl, h⟩
    have h1 := ranked_of_list h
    rw [hl, ← hcard] at h1
    obtain ⟨col, hcol⟩ := coloring_of_ranked hlt hep (ranked_of_lift hf hX h1)
    refine ⟨col, fun e he => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have := hcol k hk
    rwa [hget k hk, hget k hk] at this
  · rintro ⟨col, hcol⟩
    have h1 := (shelled_triangles (ep := ends es) (n := n) (N := es.length) (col := col)
      fun k hk => by rw [hget k hk, hget k hk]; exact hcol _ (List.getElem_mem hk)).1.lift hf hX
    rw [hcard] at h1
    exact h1.exists_list

end FacetList

/-! ### Polynomial time -/

section Poly

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

variable {α : Type} [BitstringEncoding α]

private theorem poly_y {u : α → ℕ} (hu : PolyRaw u) : PolyRaw fun z => code m (y (u z)) :=
  ((PolyRaw.const 5).natMul hu).natAdd (PolyRaw.const (m + 1))

private theorem poly_p {k : α → ℕ} (hk : PolyRaw k) (a : Fin 3) :
    PolyRaw fun z => code m (p (k z) a) := by
  simp only [code, Nat.pair]
  fun_prop

private theorem poly_w {u k : α → ℕ} (hu : PolyRaw u) (a : Fin 3) (hk : PolyRaw k) :
    PolyRaw fun z => code m (w (u z) a (k z)) := by
  simp only [code, Nat.pair]
  fun_prop

private theorem poly_facet {v₁ v₂ v₃ : α → Vertex} (h₁ : PolyRaw fun z => code m (v₁ z))
    (h₂ : PolyRaw fun z => code m (v₂ z)) (h₃ : PolyRaw fun z => code m (v₃ z)) :
    PolyRaw fun z => facet m (v₁ z) (v₂ z) (v₃ z) :=
  h₁.cons (h₂.cons (h₃.cons (PolyRaw.const _)))

private theorem poly_sideList {u : α → ℕ} {q : α → (ℕ × ℕ) × ℕ} (hu : PolyRaw u)
    (hq : PolyRaw q) (a : Fin 3) (s : Bool) : PolyRaw fun z => sideList m (u z) a (q z) s := by
  have hk : PolyRaw fun z => (q z).2 := hq.comp PolyRaw.snd
  have hx : PolyRaw fun _ : α => code m (x s) := PolyRaw.const _
  have hw := poly_w (m := m) hu a hk
  have hw' := poly_w (m := m) hu a (hk.comp PolyRaw.succ)
  have hp := poly_p (m := m) hk a
  have he : PolyRaw fun z => cond s (q z).1.2 (q z).1.1 := by
    cases s
    exacts [(hq.comp PolyRaw.fst).comp PolyRaw.fst, (hq.comp PolyRaw.fst).comp PolyRaw.snd]
  refine (PolyRaw.ite ((he.pair hu).comp PolyRaw.natEq) ((poly_facet hx hw hp).cons
    ((poly_facet hw hp hw').cons (PolyRaw.singleton (poly_facet hp hx hw'))))
    (PolyRaw.singleton (poly_facet hw hx hw'))).congr fun z => ?_
  simp only [sideList, decide_eq_true_eq]

private theorem poly_discList {u : α → ℕ} {es : α → List (ℕ × ℕ)} (hu : PolyRaw u)
    (hes : PolyRaw es) (a : Fin 3) : PolyRaw fun z => discList m (es z) (u z) a := by
  have h0 := poly_w (m := m) hu a (PolyRaw.const (α := α) 0)
  have h1 := poly_w (m := m) hu a (hes.comp PolyRaw.length)
  have hy := poly_y (m := m) hu
  have hy' := poly_y (m := m) (hu.comp PolyRaw.succ)
  have hx (s) : PolyRaw fun _ : α => code m (x s) := PolyRaw.const _
  refine (poly_facet hy (hx false) h0).cons ((poly_facet hy (hx true) h0).cons
    ((poly_facet (hx false) h1 hy').cons ((poly_facet (hx true) h1 hy').cons ?_)))
  exact PolyRaw.listFlatMapIdx
    (f := fun z q => sideList m (u z) a q false ++ sideList m (u z) a q true) hes
    ((poly_sideList (PolyRaw.fst.comp hu) PolyRaw.snd a false).append
      (poly_sideList (PolyRaw.fst.comp hu) PolyRaw.snd a true))

private theorem poly_facetList {n : α → ℕ} {es : α → List (ℕ × ℕ)} (hn : PolyRaw n)
    (hr : PolyRaw fun z => List.range (n z)) (hes : PolyRaw es) :
    PolyRaw fun z => facetList m (n z) (es z) := by
  have hx (s) : PolyRaw fun _ : α => code m (x s) := PolyRaw.const _
  have hx' (s) : PolyRaw fun _ : α × ((ℕ × ℕ) × ℕ) => code m (x s) := PolyRaw.const _
  have hk : PolyRaw fun q : α × ((ℕ × ℕ) × ℕ) => q.2.2 := PolyRaw.snd.comp PolyRaw.snd
  have hd (a) := poly_discList (m := m) (PolyRaw.snd (α := α) (β := ℕ)) (PolyRaw.fst.comp hes) a
  exact (((poly_facet (poly_y hn) (hx false) (hx true)).cons (PolyRaw.const _)).append
    (PolyRaw.listFlatMap (f := fun z u => discList m (es z) u 0 ++ discList m (es z) u 1 ++
      discList m (es z) u 2) hr (((hd 0).append (hd 1)).append (hd 2)))).append
    (PolyRaw.listFlatMapIdx (f := fun _ q => [facet m (x false) (x true) (p q.2 0),
      facet m (x false) (x true) (p q.2 1), facet m (x false) (x true) (p q.2 2)]) hes
      ((poly_facet (hx' false) (hx' true) (poly_p hk 0)).cons
        ((poly_facet (hx' false) (hx' true) (poly_p hk 1)).cons
          (PolyRaw.singleton (poly_facet (hx' false) (hx' true) (poly_p hk 2))))))

/-- The number of vertices of a graph given with a bit string, replaced by `0` when it exceeds twice
the length of the bit string. -/
private def size (z : List Bool × ℕ × List (ℕ × ℕ) × ℕ) : ℕ :=
  if z.2.1 < (z.1 ++ z.1).length + 1 then z.2.1 else 0

private theorem poly_size : PolyRaw size := by
  have h1 : PolyRaw fun z : List Bool × ℕ × List (ℕ × ℕ) × ℕ => z.2.1 :=
    PolyRaw.snd.comp PolyRaw.fst
  have h2 : PolyRaw fun z : List Bool × ℕ × List (ℕ × ℕ) × ℕ => (z.1 ++ z.1).length + 1 :=
    ((PolyRaw.fst.append PolyRaw.fst).comp PolyRaw.length).comp PolyRaw.succ
  exact (PolyRaw.ite ((h1.pair h2).comp PolyRaw.natLt) h1 (PolyRaw.const 0)).congr fun z => by
    simp only [size, decide_eq_true_eq]

private theorem poly_range_size : PolyRaw fun z => List.range (size z) := by
  refine PolyRaw.range poly_size (Polynomial.C 2 * Polynomial.X) fun z => ?_
  have h := PolyRaw.length_le_encode_list z.1
  simp only [size, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    PolyRaw.encode_prod z, List.length_append, length_delimit]
  split <;> omega

open Cslib.Complexity.Karp GraphColoring in
/-- **SAT reduces to SHELLABILITY for pure `d`-dimensional complexes, for every fixed `d ≥ 2`.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Goaoc, Paták, Patáková, Tancer and Wagner (2019). -/
public theorem satDec_polyManyOneRed_shellability (d : ℕ) (hd : 2 ≤ d) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (shellabilityDec d) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  obtain ⟨G, hG, hGe⟩ : PolyRaw fun z : List Bool × ℕ × List (ℕ × ℕ) × ℕ =>
      facetList m (size z) z.2.2.1 :=
    poly_facetList poly_size poly_range_size ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst)
  refine ⟨fun x => G (delimit (bitEncode (reduceCol x)) ++ Transducer.convF (reduceCol x)),
    (FrameLoop.polyPack (isPolyTime_reduceCol.comp KeyTheorems.PHCollapse.polyEncode)
      (isPolyTime_reduceCol.comp Transducer.isPolyTime_convF)).comp hG, fun x => ?_⟩
  -- The source graph, and the graph with edge gadgets on `n + 3 * es.length` vertices.
  obtain ⟨n, es, he, hb⟩ := Hardness.reduceCol_range x
  have hb' : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  obtain ⟨-, hm⟩ := Hardness.gad_good n es n le_rfl hb'
  have ht : ∀ e ∈ Hardness.gad n es, e.1 < n + 3 * es.length ∧ e.2 < n + 3 * es.length ∧
      e.1 ≠ e.2 := fun e he => ⟨(hm e he).2.1, (hm e he).2.2.1, (hm e he).2.2.2.1⟩
  have hsize : size (encodeE n es, Hardness.target n es) = n + 3 * es.length := by
    have hl : 2 * es.length ≤ (es.flatMap fun e =>
        List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length := by
      clear he hb hb' hm ht
      induction es with
      | nil => simp
      | cons e es ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        omega
    simp only [size, Hardness.target, encodeE, List.length_append, List.length_cons,
      List.length_replicate]
    rw [ite_eq_left (by omega)]
  change Cslib.CookLevin.satDec x = shellabilityDec (m + 2)
    (G (delimit (bitEncode (reduceCol x)) ++ Transducer.convF (reduceCol x)))
  rw [satDec_eq_col3Dec_reduceCol, he, Hardness.convF_encodeE, ← PolyRaw.encode_pair, hGe]
  beta_reduce
  rw [hsize]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true, and_iff_right hb', ← Hardness.colorable_target_iff hb]
  simp only [shellabilityDec_eq_true, bitDecode_bitEncode, Option.some.injEq, exists_eq_left']
  rw [and_iff_right (wellFormed_facetList _ _ _)]
  exact (colorable_iff_exists_colProper ht).trans (feasible_facetList_iff ht).symm

end Poly

end MetaMathlibExt.Complexity.NPComplete.Shellability
