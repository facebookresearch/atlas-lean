/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThreeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSetPlanarMaxDegreeThreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to MIN-MAX MULTICENTER with unit weights and lengths on planar graphs of maximum
degree 3

This module proves `satDec_polyManyOneRed_minMaxMulticenterUnitPlanarDegreeThree` by a reduction
from DOMINATING SET on planar graphs of maximum degree 3. The new instance has unit weights and
lengths, `B = 1`, and the same graph up to isolated vertices: the number of vertices of a DOMINATING
SET instance is written in binary, so the map keeps only the vertices with neighbours, relabels them
and adds a polynomial number of isolated vertices. The proof is derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThree

open MinMaxMulticenter (MinMaxMulticenterInstance MinMaxMulticenterFeasible edgeLength walkLength
  weight)
open DominatingSet (DominatingSetInstance DominatingSetFeasible Graph)
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding

/-! ### Graphs that agree up to isolated vertices -/

section Hom

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

-- Some dominating set of `G` omits at least `k` vertices.
private def Omits (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ U : Finset V, k ≤ U.card ∧ ∀ v ∈ U, ∃ u ∉ U, G.Adj u v

private theorem Omits.lt_card [Fintype V] [Nonempty V] {k : ℕ} (h : Omits G k) :
    k < Fintype.card V := by
  obtain ⟨U, hk, hU⟩ := h
  obtain ⟨u, hu⟩ : ∃ u, u ∉ U := by
    by_contra! h
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨u, hu, -⟩ := hU v (h v)
    exact hu (h u)
  exact hk.trans_lt (Finset.card_lt_univ_of_notMem hu)

private theorem Omits.map (φ : G →g H) (hφ : Set.InjOn φ G.support) {k : ℕ} (h : Omits G k) :
    Omits H k := by
  classical
  obtain ⟨U, hk, hU⟩ := h
  have hsub : ∀ v ∈ U, v ∈ G.support := fun v hv =>
    let ⟨_, _, huv⟩ := hU v hv
    huv.right_mem_support
  refine ⟨U.image φ, by rwa [Finset.card_image_of_injOn (hφ.mono hsub)],
    Finset.forall_mem_image.2 fun v hv => ?_⟩
  obtain ⟨u, hu, huv⟩ := hU v hv
  refine ⟨φ u, fun h => ?_, φ.map_adj huv⟩
  obtain ⟨w, hw, h⟩ := Finset.mem_image.1 h
  exact hu (hφ (hsub w hw) huv.left_mem_support h ▸ hw)

private theorem degree_le (φ : G →g H) (hφ : Set.InjOn φ G.support) (v : V)
    [Fintype (G.neighborSet v)] [Fintype (H.neighborSet (φ v))] : G.degree v ≤ H.degree (φ v) := by
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet]
  exact Set.ncard_le_ncard_of_injOn φ (fun _ h => φ.map_adj h)
    (hφ.mono (G.neighborSet_subset_support v))

-- Draw the vertices with neighbours as in `H`, and put the others at unused points.
private theorem isPlanar_of_hom [Finite V] (φ : G →g H) (hφ : Set.InjOn φ G.support)
    (hH : H.IsPlanar) : G.IsPlanar := by
  classical
  rcases hH with hW | ⟨f, hf, -, hcross⟩
  · exact Or.inl fun ⟨v⟩ => hW ⟨φ v⟩
  obtain ⟨e, he⟩ := exists_injective_nat V
  let g := (Set.finite_range (f ∘ φ)).infinite_compl.to_subtype.natEmbedding
  let d : V → ℝ × ℝ := fun v => if v ∈ G.support then f (φ v) else g (e v)
  have hd : ∀ {v}, v ∈ G.support → d v = f (φ v) := fun hv => ite_eq_left hv
  have hinj : Function.Injective d := by
    have hg : ∀ v w, f (φ v) ≠ g (e w) := fun v w h => (g (e w)).2 ⟨v, h⟩
    intro v w h
    by_cases hv : v ∈ G.support <;> by_cases hw : w ∈ G.support <;>
      simp only [d, hv, hw, ↓reduceIte] at h
    · exact hφ hv hw (hf h)
    · exact absurd h (hg v w)
    · exact absurd h.symm (hg w v)
    · exact he (g.injective (Subtype.ext h))
  refine Or.inr ⟨d, hinj, fun v w h => hinj.ne h.ne, fun v w x y hvw hxy hne => ?_⟩
  rw [hd hvw.left_mem_support, hd hvw.right_mem_support, hd hxy.left_mem_support,
    hd hxy.right_mem_support]
  refine hcross (φ.map_adj hvw) (φ.map_adj hxy) fun h => hne ?_
  rw [← Set.image_pair, ← Set.image_pair] at h
  exact (hφ.image_eq_image_iff (Set.pair_subset hvw.left_mem_support hvw.right_mem_support)
    (Set.pair_subset hxy.left_mem_support hxy.right_mem_support)).1 h

private theorem exists_inverse_hom [Nonempty V] (φ : G →g H) (hφ : Set.InjOn φ G.support)
    (h : ∀ {a b}, H.Adj a b → ∃ u v, G.Adj u v ∧ φ u = a ∧ φ v = b) :
    ∃ ψ : H →g G, Set.InjOn ψ H.support := by
  have hinv := hφ.leftInvOn_invFunOn
  refine ⟨⟨Function.invFunOn φ G.support, fun {a b} hab => ?_⟩,
    (Function.invFunOn_injOn_image φ G.support).mono ?_⟩
  · obtain ⟨u, v, huv, rfl, rfl⟩ := h hab
    rwa [hinv huv.left_mem_support, hinv huv.right_mem_support]
  · rintro a ⟨b, hab⟩
    obtain ⟨u, v, huv, hu, -⟩ := h hab
    exact ⟨u, huv.left_mem_support, hu⟩

-- The end of a walk of length at most `1 - s` is its start or, if `s = 0`, a neighbour of it.
private theorem eq_or_adj_of_walk {v x : V} (p : G.Walk v x) {s : ℝ} (hs : 0 ≤ s)
    (h : (p.length : ℝ) + s ≤ 1) : (v = x ∨ G.Adj x v) ∧ (0 < s → v = x) := by
  cases p with
  | nil => exact ⟨Or.inl rfl, fun _ => rfl⟩
  | cons hadj p =>
    rw [SimpleGraph.Walk.length_cons, Nat.cast_add_one] at h
    have hp : (p.length : ℝ) = 0 := le_antisymm (by linarith) (Nat.cast_nonneg _)
    obtain rfl := p.eq_of_length_eq_zero (Nat.cast_eq_zero.1 hp)
    exact ⟨Or.inr hadj.symm, fun hs => by linarith⟩

end Hom

variable {i : DominatingSetInstance}

/-! ### Keeping only the vertices with neighbours -/

-- The endpoints of the edges of `i`, with repetitions.
private def ends (i : DominatingSetInstance) : List ℕ := i.2.1.flatMap fun e => [e.1, e.2]

-- The new label of an endpoint: the number of smaller endpoints, counted with repetitions. An
-- endpoint that is not a vertex of `i` gets a label that is not a vertex of `compress i`.
private def label (i : DominatingSetInstance) (v : ℕ) : ℕ :=
  if v < i.1 then (ends i).countP (· < v) else (ends i).length + 1

-- The instance on the relabelled edges with one vertex more than `ends i` has entries. The bound
-- changes by as much as the number of vertices, but it stays `0` if it is `0`.
private abbrev compress (i : DominatingSetInstance) : DominatingSetInstance :=
  ((ends i).length + 1, i.2.1.map fun e => (label i e.1, label i e.2),
    if i.2.2 = 0 then 0 else i.2.2 + ((ends i).length + 1) - i.1)

private theorem mem_ends {e : ℕ × ℕ} (he : e ∈ i.2.1) : e.1 ∈ ends i ∧ e.2 ∈ ends i :=
  ⟨List.mem_flatMap.2 ⟨e, he, by simp⟩, List.mem_flatMap.2 ⟨e, he, by simp⟩⟩

private theorem label_lt {v : ℕ} : label i v < (ends i).length + 1 ↔ v < i.1 := by
  unfold label
  split_ifs with h
  · exact iff_of_true (Nat.lt_succ_of_le List.countP_le_length) h
  · exact iff_of_false (lt_irrefl _) h

private theorem countP_lt {l : List ℕ} {u v : ℕ} (hu : u ∈ l) (h : u < v) :
    l.countP (· < u) < l.countP (· < v) := by
  induction l with
  | nil => simp at hu
  | cons x l ih =>
    have := l.countP_mono_left (p := (· < u)) (q := (· < v)) (by grind)
    grind

private theorem label_inj (h : DominatingSet.WellFormed i) {u v : ℕ} (hu : u ∈ ends i)
    (hv : v ∈ ends i) (huv : label i u = label i v) : u = v := by
  have hlt : ∀ {v}, v ∈ ends i → v < i.1 := fun hv => by
    obtain ⟨e, he, hv⟩ := List.mem_flatMap.1 hv
    obtain ⟨h₁, h₂, -⟩ := h.2 e he
    rcases List.mem_pair.1 hv with rfl | rfl <;> assumption
  simp only [label, hlt hu, hlt hv, ↓reduceIte] at huv
  rcases lt_trichotomy u v with h | h | h
  · exact absurd huv (countP_lt hu h).ne
  · exact h
  · exact absurd huv (countP_lt hv h).ne'

private theorem mem_compress {u v : ℕ} (h : (u, v) ∈ i.2.1) :
    (label i u, label i v) ∈ (compress i).2.1 :=
  List.mem_map_of_mem (f := fun e : ℕ × ℕ => (label i e.1, label i e.2)) h

private theorem wellFormed_compress_iff :
    DominatingSet.WellFormed (compress i) ↔ DominatingSet.WellFormed i := by
  constructor
  · rintro ⟨hnd, h⟩
    refine ⟨hnd.of_map, fun e he => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := List.forall_mem_map.1 h e he
    exact ⟨label_lt.1 h₁, label_lt.1 h₂, fun h => h₃ (congrArg (label i) h),
      fun h => h₄ (mem_compress h)⟩
  · intro h
    refine ⟨h.1.map_on fun e he f hf hef => ?_, List.forall_mem_map.2 fun e he => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj hef
      exact Prod.ext (label_inj h (mem_ends he).1 (mem_ends hf).1 h₁)
        (label_inj h (mem_ends he).2 (mem_ends hf).2 h₂)
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2 e he
      refine ⟨label_lt.2 h₁, label_lt.2 h₂,
        fun h' => h₃ (label_inj h (mem_ends he).1 (mem_ends he).2 h'), fun hmem => h₄ ?_⟩
      obtain ⟨f, hf, hfe⟩ := List.mem_map.1 hmem
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hfe
      rwa [← label_inj h (mem_ends hf).1 (mem_ends he).2 h₁,
        ← label_inj h (mem_ends hf).2 (mem_ends he).1 h₂]

private theorem adj_iff {u v : Fin i.1} : (Graph i).Adj u v ↔
    u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private theorem exists_homs (h : DominatingSet.WellFormed i) (hn : 0 < i.1) :
    ∃ (φ : Graph i →g Graph (compress i)) (ψ : Graph (compress i) →g Graph i),
      Set.InjOn φ (Graph i).support ∧ Set.InjOn ψ (Graph (compress i)).support := by
  have hends : ∀ {u v : Fin i.1}, (Graph i).Adj u v → (u : ℕ) ∈ ends i := fun huv =>
    (adj_iff.1 huv).2.elim (fun h => (mem_ends h).1) fun h => (mem_ends h).2
  let φ : Graph i →g Graph (compress i) :=
    ⟨fun v => ⟨label i v, label_lt.2 v.2⟩, fun {u v} huv => adj_iff.2
      ⟨fun he => huv.ne (Fin.ext (label_inj h (hends huv) (hends huv.symm) (Fin.ext_iff.1 he))),
        (adj_iff.1 huv).2.imp mem_compress mem_compress⟩⟩
  have hφ : Set.InjOn φ (Graph i).support := fun u ⟨_, hu⟩ v ⟨_, hv⟩ he =>
    Fin.ext (label_inj h (hends hu) (hends hv) (Fin.ext_iff.1 he))
  have key : ∀ {a b : Fin (compress i).1}, ((a : ℕ), (b : ℕ)) ∈ (compress i).2.1 →
      ∃ u v, (Graph i).Adj u v ∧ φ u = a ∧ φ v = b := by
    intro a b hab
    obtain ⟨e, he, heq⟩ := List.mem_map.1 hab
    obtain ⟨h₁, h₂, h₃, -⟩ := h.2 e he
    obtain ⟨ha, hb⟩ := Prod.mk.inj heq
    exact ⟨⟨e.1, h₁⟩, ⟨e.2, h₂⟩, adj_iff.2 ⟨fun h => h₃ (Fin.ext_iff.1 h), Or.inl he⟩,
      Fin.ext ha, Fin.ext hb⟩
  have : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
  obtain ⟨ψ, hψ⟩ := exists_inverse_hom φ hφ fun {a b} hab => by
    rcases (adj_iff.1 hab).2 with hab | hab
    · exact key hab
    · obtain ⟨u, v, huv, hu, hv⟩ := key hab
      exact ⟨v, u, huv.symm, hv, hu⟩
  exact ⟨φ, ψ, hφ, hψ⟩

private theorem feasible_iff_omits : DominatingSetFeasible i ↔ Omits (Graph i) (i.1 - i.2.2) := by
  classical
  constructor
  · rintro ⟨S, hS, h⟩
    refine ⟨Sᶜ, by rw [Finset.card_compl, Fintype.card_fin]; omega, fun v hv => ?_⟩
    obtain ⟨u, hu, huv⟩ := (h v).resolve_left (Finset.mem_compl.1 hv)
    exact ⟨u, by simpa using hu, huv⟩
  · rintro ⟨U, hU, h⟩
    refine ⟨Uᶜ, by rw [Finset.card_compl, Fintype.card_fin]; omega, fun v => ?_⟩
    by_cases hv : v ∈ U
    · obtain ⟨u, hu, huv⟩ := h v hv
      exact Or.inr ⟨u, by simpa using hu, huv⟩
    · exact Or.inl (by simpa using hv)

-- `i` is a yes-instance of DOMINATING SET on planar graphs of maximum degree 3.
private def Yes (i : DominatingSetInstance) : Prop :=
  DominatingSetPlanarMaxDegreeThree.WellFormed i ∧ DominatingSetFeasible i

private theorem Yes.map {j : DominatingSetInstance} (h : Yes i) (φ : Graph j →g Graph i)
    (hφ : Set.InjOn φ (Graph j).support) (ψ : Graph i →g Graph j)
    (hψ : Set.InjOn ψ (Graph i).support) (hj : DominatingSet.WellFormed j)
    (hK : 0 < j.2.2 ∧ j.2.2 ≤ j.1 ∧ j.1 - j.2.2 = i.1 - i.2.2) : Yes j := by
  classical
  obtain ⟨⟨-, -, -, hplanar, hdeg⟩, hf⟩ := h
  refine ⟨⟨hj, hK.1, hK.2.1, isPlanar_of_hom φ hφ hplanar,
    fun v => (degree_le φ hφ v).trans (hdeg _)⟩, ?_⟩
  rw [feasible_iff_omits, hK.2.2]
  exact (feasible_iff_omits.1 hf).map ψ hψ

private theorem yes_compress_iff : Yes (compress i) ↔ Yes i := by
  constructor
  · intro h
    have hw := wellFormed_compress_iff.1 h.1.1
    have h₁ := h.1.2.1
    have h₂ := h.1.2.2.1
    dsimp only at h₁ h₂
    split_ifs at h₁ h₂ with hK
    · omega
    obtain ⟨φ, ψ, hφ, hψ⟩ := exists_homs hw (by omega)
    exact h.map φ hφ ψ hψ hw (by dsimp only; rw [ite_eq_right hK]; omega)
  · intro h
    obtain ⟨⟨hw, h₁, h₂, -⟩, hf⟩ := id h
    obtain ⟨φ, ψ, hφ, hψ⟩ := exists_homs hw (by omega)
    have : i.1 - i.2.2 < (ends i).length + 1 := by
      simpa using ((feasible_iff_omits.1 hf).map φ hφ).lt_card
    exact h.map ψ hψ φ hφ (wellFormed_compress_iff.2 hw)
      (by dsimp only; rw [ite_eq_right (by omega)]; omega)

/-! ### Unit weights and lengths -/

-- The instance with the graph and the bound of `i`, unit weights and lengths, and `B = 1`.
private abbrev unit (i : DominatingSetInstance) : MinMaxMulticenterInstance :=
  (i.1, i.2.1.map fun e => (e.1, e.2, 1), List.replicate i.1 1, i.2.2, 1, 1)

private theorem graph_unit : MinMaxMulticenter.Graph (unit i) = Graph i := by
  simp [MinMaxMulticenter.Graph, Graph, Function.comp_def]

private theorem edgeLength_unit {a b : Fin i.1} (h : (Graph i).Adj a b) :
    edgeLength (unit i) s(a, b) = 1 := by
  have hsome : ((unit i).2.1.find? fun e => s(a, b).map Fin.val = s(e.1, e.2.1)).isSome := by
    rw [List.find?_isSome]
    rcases (adj_iff.1 h).2 with h | h
    · exact ⟨_, List.mem_map_of_mem h, by simp⟩
    · exact ⟨_, List.mem_map_of_mem h, by simp [Sym2.eq_swap]⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some he)
  rw [edgeLength, he]
  rfl

private theorem walkLength_unit {a b : Fin i.1} (p : (MinMaxMulticenter.Graph (unit i)).Walk a b) :
    walkLength (unit i) p = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [walkLength] at ih ⊢
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons, ih,
      edgeLength_unit (graph_unit ▸ h), SimpleGraph.Walk.length_cons, add_comm]

private theorem feasible_unit_iff :
    MinMaxMulticenterFeasible (unit i) ↔ DominatingSetFeasible i := by
  classical
  have hw : ∀ v : Fin i.1, weight (unit i) v = 1 := fun v => by simp [weight]
  constructor
  · rintro ⟨P, hcard, hon, hP⟩
    -- Move every point to an end of its edge at distance less than `1`.
    let c : Fin i.1 × Fin i.1 × ℝ → Fin i.1 := fun p => if p.2.2 < 1 then p.1 else p.2.1
    refine ⟨P.image c, Finset.card_image_le.trans hcard, fun v => ?_⟩
    obtain ⟨⟨a, b, t⟩, hp, r, hd, hr⟩ := hP v
    simp only [hw, Nat.cast_one, one_mul, div_one] at hr
    simp only [MinMaxMulticenter.DistLE, walkLength_unit] at hd
    have hc := Finset.mem_image_of_mem c hp
    suffices h : v = c (a, b, t) ∨ (MinMaxMulticenter.Graph (unit i)).Adj (c (a, b, t)) v by
      rw [graph_unit] at h
      exact h.imp (fun h => by rwa [h]) fun h => ⟨_, hc, h⟩
    rcases hon _ hp with ⟨hab, ht⟩ | ⟨hab, h₀, h₁⟩
    · obtain rfl : a = b := hab
      obtain rfl : t = 0 := ht
      rw [show c (a, a, 0) = a from ite_eq_left one_pos]
      rcases hd with ⟨p, h⟩ | ⟨p, h⟩
      · exact (eq_or_adj_of_walk p le_rfl (h.trans hr)).1
      · exact (eq_or_adj_of_walk p (by simp) (h.trans hr)).1
    · dsimp only at hab h₀ h₁
      rw [edgeLength_unit (graph_unit ▸ hab), Nat.cast_one] at h₁ hd
      by_cases ht : t < 1
      · rw [show c (a, b, t) = a from ite_eq_left ht]
        rcases hd with ⟨p, h⟩ | ⟨p, h⟩
        · exact (eq_or_adj_of_walk p h₀ (h.trans hr)).1
        · exact Or.inr ((eq_or_adj_of_walk p (by linarith) (h.trans hr)).2 (by linarith) ▸ hab)
      · rw [show c (a, b, t) = b from ite_eq_right ht]
        rcases hd with ⟨p, h⟩ | ⟨p, h⟩
        · exact Or.inr ((eq_or_adj_of_walk p h₀ (h.trans hr)).2 (by linarith) ▸ hab.symm)
        · exact (eq_or_adj_of_walk p (by linarith) (h.trans hr)).1
  · rintro ⟨S, hcard, hS⟩
    refine ⟨S.image fun v => (v, v, 0), Finset.card_image_le.trans hcard,
      Finset.forall_mem_image.2 fun v _ => Or.inl ⟨rfl, rfl⟩, fun v => ?_⟩
    obtain ⟨u, hu, p, hp⟩ :
        ∃ u ∈ S, ∃ p : (MinMaxMulticenter.Graph (unit i)).Walk v u, p.length ≤ 1 := by
      rcases hS v with hv | ⟨u, hu, huv⟩
      · exact ⟨v, hv, .nil, by simp⟩
      · exact ⟨u, hu, .cons (graph_unit ▸ huv.symm) .nil, by simp⟩
    exact ⟨_, Finset.mem_image_of_mem _ hu, 1,
      Or.inl ⟨p, by simpa [walkLength_unit] using hp⟩, by simp [hw]⟩

private theorem wellFormed_unit_iff :
    WellFormed (unit i) ↔ DominatingSetPlanarMaxDegreeThree.WellFormed i := by
  classical
  simp only [WellFormed, MinMaxMulticenter.WellFormed, DominatingSetPlanarMaxDegreeThree.WellFormed,
    DominatingSet.WellFormed, graph_unit, SimpleGraph.ncard_neighborSet, List.forall_mem_map,
    List.map_map, Function.comp_def, List.map_id']
  simp [and_assoc]

/-! ### The reduction -/

private theorem raw_ends : PolyRaw ends := by
  unfold ends
  fun_prop

private theorem raw_label : PolyRaw fun p : DominatingSetInstance × ℕ => label p.1 p.2 := by
  have hends := raw_ends
  simp only [label, List.countP_eq_length_filter]
  fun_prop

private theorem raw_unit_compress : PolyRaw fun i => unit (compress i) := by
  have hends := raw_ends
  have hlabel := raw_label
  have hW : PolyRaw fun i => List.replicate ((ends i).length + 1) 1 :=
    (PolyRaw.cons (.const 1) (.listMap hends (.const 1))).congr fun i => by
      rw [List.map_const', List.replicate_succ]
  unfold unit compress
  fun_prop

private theorem dominatingSet_polyManyOneRed :
    PolyManyOneRed DominatingSetPlanarMaxDegreeThree.dominatingSetPlanarMaxDegreeThreeDec
      minMaxMulticenterUnitPlanarDegreeThreeDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := DominatingSetInstance) x).elim (0, [], [], 0, 0, 0)
    fun i => unit (compress i)), (PolyRaw.decodeElim
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
        (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
        polyCanonical_nat))
      (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
        (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
          FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat))
      raw_unit_compress _).comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [DominatingSetPlanarMaxDegreeThree.dominatingSetPlanarMaxDegreeThreeDec,
    minMaxMulticenterUnitPlanarDegreeThreeDec, bitDecode_bitEncode]
  cases bitDecode (α := DominatingSetInstance) x with
  | none => simp [WellFormed, MinMaxMulticenter.WellFormed]
  | some i =>
    exact decide_eq_decide.2 ((and_congr wellFormed_unit_iff feasible_unit_iff).trans
      yes_compress_iff).symm

/-- **SAT reduces to MIN-MAX MULTICENTER with unit weights and lengths on planar graphs of maximum
degree 3.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [ND50] and [GT2], comments; Kariv
and Hakimi (1979); Kolen (1979), Theorem 1. -/
public theorem satDec_polyManyOneRed_minMaxMulticenterUnitPlanarDegreeThree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minMaxMulticenterUnitPlanarDegreeThreeDec :=
  DominatingSetPlanarMaxDegreeThree.satDec_polyManyOneRed_dominatingSetPlanarMaxDegreeThree.trans
    dominatingSet_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.MinMaxMulticenterUnitPlanarDegreeThree
