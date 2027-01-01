/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Setoid.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZMod

/-!
# Finite covers of graphs in which connectivity respects intersections

A finite graph, with loops and parallel edges allowed, is given by a type `S` of vertices, a type
`F` of edges and the two maps `σ τ : F → S` giving the ends of each edge. For a set `α` of edges
of the graph, the vertices of a cover are related when a path joins them whose edges all lie over
`α`.

## Main definitions

* `MathlibExt.Combinatorics.FiniteGraphCover`: the finite covers of a graph.
* `MathlibExt.Combinatorics.FiniteGraphCover.conn`: connectivity through the edges over a set.

## Main result

* `MathlibExt.Combinatorics.FiniteGraphCover.exists_conn_inter`: every finite graph has a finite
  cover in which connectivity through `α ∩ β` is connectivity through both `α` and `β`.
-/

namespace MathlibExt.Combinatorics

open Relation

universe u

/-- **Finite covers of a graph.** Let `σ τ : F → S` give the two ends of each edge `f : F` of a
graph with vertex type `S`; loops and parallel edges are allowed. A finite cover is a graph with
finitely many vertices `V` and edges `E`, with ends `src` and `tgt`, together with maps
`node : V → S` and `lab : E → F` that respect both ends, where `node` is surjective. For each edge
`f` of the graph, every vertex over `σ f` is the source of exactly one edge over `f`, and every
vertex over `τ f` is the target of exactly one edge over `f`. -/
public structure FiniteGraphCover {S F : Type u} (σ τ : F → S) where
  /-- The vertices of the cover. -/
  V : Type u
  /-- The edges of the cover. -/
  E : Type u
  finite_V : Finite V
  finite_E : Finite E
  /-- The first end of an edge. -/
  src : E → V
  /-- The second end of an edge. -/
  tgt : E → V
  /-- The edge below an edge of the cover. -/
  lab : E → F
  /-- The vertex below a vertex of the cover. -/
  node : V → S
  node_src : ∀ e, node (src e) = σ (lab e)
  node_tgt : ∀ e, node (tgt e) = τ (lab e)
  existsUnique_src : ∀ v f, node v = σ f → ∃! e, src e = v ∧ lab e = f
  existsUnique_tgt : ∀ v f, node v = τ f → ∃! e, tgt e = v ∧ lab e = f
  node_surjective : Function.Surjective node

namespace FiniteGraphCover

variable {S F : Type u} {σ τ : F → S}

public instance instFiniteV (G : FiniteGraphCover σ τ) : Finite G.V := G.finite_V

public instance instFiniteE (G : FiniteGraphCover σ τ) : Finite G.E := G.finite_E

/-- **Connectivity through a set of edges.** For a cover of a graph and a set `α` of edges of the
graph, two vertices of the cover are related when a path joins them whose edges all lie over
edges in `α`. Paths may use an edge in both directions, so this is an equivalence relation. -/
@[expose] public def conn (G : FiniteGraphCover σ τ) (α : Set F) : Setoid G.V :=
  EqvGen.setoid fun u v => ∃ e, G.lab e ∈ α ∧ G.src e = u ∧ G.tgt e = v

public theorem conn_edge (G : FiniteGraphCover σ τ) {α : Set F} {e : G.E} (he : G.lab e ∈ α) :
    G.conn α (G.src e) (G.tgt e) :=
  EqvGen.rel _ _ ⟨e, he, rfl, rfl⟩

public theorem conn_mono (G : FiniteGraphCover σ τ) {α β : Set F} (h : α ⊆ β) :
    G.conn α ≤ G.conn β :=
  Setoid.eqvGen_mono fun _ _ ⟨e, he, h₁, h₂⟩ => ⟨e, h he, h₁, h₂⟩

-- Connectivity through `α` and through `β` gives connectivity through `α ∩ β` whenever that
-- intersection is `γ`.
def Good (G : FiniteGraphCover σ τ) (γ : Set F) : Prop :=
  ∀ α β : Set F, α ∩ β = γ → ∀ u v, G.conn α u v → G.conn β u v → G.conn γ u v

/-! ### The mod-two homology cover relative to a set of edges -/

open Classical in
-- The change of sheet along an edge: none over `γ`, and its own coordinate otherwise.
noncomputable def shift (G : FiniteGraphCover σ τ) (γ : Set F) (e : G.E) : G.E → ZMod 2 :=
  if G.lab e ∈ γ then 0 else Pi.single e 1

-- The sheets are the mod-two vectors indexed by the edges of `G`.
noncomputable def step (G : FiniteGraphCover σ τ) (γ : Set F) : FiniteGraphCover σ τ where
  V := G.V × (G.E → ZMod 2)
  E := G.E × (G.E → ZMod 2)
  finite_V := inferInstance
  finite_E := inferInstance
  src e := (G.src e.1, e.2)
  tgt e := (G.tgt e.1, e.2 + G.shift γ e.1)
  lab e := G.lab e.1
  node v := G.node v.1
  node_src e := G.node_src e.1
  node_tgt e := G.node_tgt e.1
  existsUnique_src := by
    rintro ⟨v, z⟩ f h
    obtain ⟨e, ⟨he, hf⟩, huniq⟩ := G.existsUnique_src v f h
    refine ⟨(e, z), ⟨by simp [he], hf⟩, ?_⟩
    rintro ⟨e', z'⟩ ⟨h₁, h₂⟩
    simp only [Prod.mk.injEq] at h₁
    exact Prod.ext (huniq e' ⟨h₁.1, h₂⟩) h₁.2
  existsUnique_tgt := by
    rintro ⟨v, z⟩ f h
    obtain ⟨e, ⟨he, hf⟩, huniq⟩ := G.existsUnique_tgt v f h
    refine ⟨(e, z - G.shift γ e), ⟨by simp [he], hf⟩, ?_⟩
    rintro ⟨e', z'⟩ ⟨h₁, h₂⟩
    simp only [Prod.mk.injEq] at h₁
    obtain rfl := huniq e' ⟨h₁.1, h₂⟩
    exact Prod.ext rfl (eq_sub_of_add_eq h₁.2)
  node_surjective s := by
    obtain ⟨v, hv⟩ := G.node_surjective s
    exact ⟨(v, 0), hv⟩

section Step

variable (G : FiniteGraphCover σ τ) (γ : Set F)

-- For connected vertices `p`, `q` of the cover, the sheets differ by a vector `w = p.2 + q.2`
-- supported on edges over `α \ γ` near `p`, and `w` has boundary `p.1 + q.1` against every
-- function constant along the edges over `γ`.
theorem step_conn [Fintype G.E] {α : Set F} {p q : G.V × (G.E → ZMod 2)}
    (h : (G.step γ).conn α p q) :
    G.conn α p.1 q.1 ∧
      (∀ e, (p.2 + q.2) e ≠ 0 → G.lab e ∈ α ∧ G.lab e ∉ γ ∧ G.conn α p.1 (G.src e)) ∧
      ∀ (M : Type u) [AddCommGroup M] [Module (ZMod 2) M] (C : G.V → M),
        (∀ e, G.lab e ∈ γ → C (G.src e) = C (G.tgt e)) →
        ∑ e, (p.2 + q.2) e • (C (G.src e) + C (G.tgt e)) = C p.1 + C q.1 := by
  classical
  induction h with
  | rel p q h =>
    obtain ⟨⟨e, z⟩, he, rfl, rfl⟩ := h
    change G.lab e ∈ α at he
    change G.conn α (G.src e) (G.tgt e) ∧
      (∀ e', (z + (z + G.shift γ e)) e' ≠ 0 →
        G.lab e' ∈ α ∧ G.lab e' ∉ γ ∧ G.conn α (G.src e) (G.src e')) ∧
      ∀ (M : Type u) [AddCommGroup M] [Module (ZMod 2) M] (C : G.V → M),
        (∀ e, G.lab e ∈ γ → C (G.src e) = C (G.tgt e)) →
        ∑ e', (z + (z + G.shift γ e)) e' • (C (G.src e') + C (G.tgt e')) =
          C (G.src e) + C (G.tgt e)
    rw [← add_assoc, ZModModule.add_self, zero_add]
    refine ⟨G.conn_edge he, fun e' he' => ?_, fun M _ _ C hC => ?_⟩
    · by_cases hγ : G.lab e ∈ γ
      · simp [shift, hγ] at he'
      · obtain rfl : e' = e := by
          by_contra hne
          simp [shift, hγ, hne] at he'
        exact ⟨he, hγ, (G.conn α).refl _⟩
    · by_cases hγ : G.lab e ∈ γ
      · simp [shift, hγ, hC e hγ, ZModModule.add_self]
      · rw [Finset.sum_eq_single e]
        · simp [shift, hγ]
        · intro e' _ hne
          simp [shift, hγ, hne]
        · simp
  | refl p =>
    refine ⟨(G.conn α).refl _, fun e he => ?_, fun M _ _ C _ => ?_⟩
    · simp [ZModModule.add_self] at he
    · simp [ZModModule.add_self]
  | symm p q _ ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih
    refine ⟨(G.conn α).symm h₁, fun e he => ?_, fun M _ _ C hC => ?_⟩
    · rw [add_comm] at he
      obtain ⟨a, b, c⟩ := h₂ e he
      exact ⟨a, b, (G.conn α).trans ((G.conn α).symm h₁) c⟩
    · rw [add_comm q.2, h₃ M C hC, add_comm]
  | trans p q r _ _ ih₁ ih₂ =>
    obtain ⟨h₁, h₂, h₃⟩ := ih₁
    obtain ⟨k₁, k₂, k₃⟩ := ih₂
    have key : p.2 + r.2 = (p.2 + q.2) + (q.2 + r.2) := by
      rw [add_assoc, ← add_assoc q.2, ZModModule.add_self, zero_add]
    refine ⟨(G.conn α).trans h₁ k₁, fun e he => ?_, fun M _ _ C hC => ?_⟩
    · rw [key] at he
      by_cases h₀ : (p.2 + q.2) e = 0
      · obtain ⟨a, b, c⟩ := k₂ e fun h₀' => he (by rw [Pi.add_apply, h₀, h₀', add_zero])
        exact ⟨a, b, (G.conn α).trans h₁ c⟩
      · exact h₂ e h₀
    · simp only [key, Pi.add_apply (p.2 + q.2), add_smul, Finset.sum_add_distrib]
      rw [h₃ M C hC, k₃ M C hC, add_assoc, ← add_assoc (C q.1), ZModModule.add_self, zero_add]

-- `q` can be reached from `p` through `α` in every sheet, changing the sheet by `c`.
def Reach (α : Set F) (p q : G.V) (c : G.E → ZMod 2) : Prop :=
  ∀ z, (G.step γ).conn α (p, z) (q, z + c)

variable {G γ} {α : Set F} {p q r : G.V} {c d : G.E → ZMod 2}

theorem reach_refl (p : G.V) : G.Reach γ α p p 0 := fun z => by
  rw [add_zero]
  exact ((G.step γ).conn α).refl _

theorem reach_trans (h : G.Reach γ α p q c) (k : G.Reach γ α q r d) :
    G.Reach γ α p r (c + d) := fun z => by
  have := ((G.step γ).conn α).trans (h z) (k (z + c))
  rwa [add_assoc] at this

theorem reach_symm (h : G.Reach γ α p q c) : G.Reach γ α q p c := fun z => by
  have := h (z + c)
  rw [add_assoc, ZModModule.add_self, add_zero] at this
  exact ((G.step γ).conn α).symm this

theorem reach_edge {e : G.E} (he : G.lab e ∈ α) :
    G.Reach γ α (G.src e) (G.tgt e) (G.shift γ e) := fun z =>
  (G.step γ).conn_edge (α := α) (e := (e, z)) he

theorem exists_reach (h : G.conn α p q) : ∃ c, G.Reach γ α p q c := by
  induction h with
  | rel p q h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    exact ⟨_, reach_edge he⟩
  | refl p => exact ⟨0, reach_refl p⟩
  | symm p q _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, reach_symm hc⟩
  | trans p q r _ _ ih₁ ih₂ =>
    obtain ⟨c, hc⟩ := ih₁
    obtain ⟨d, hd⟩ := ih₂
    exact ⟨c + d, reach_trans hc hd⟩

-- Paths over `γ` stay in one sheet.
theorem reach_zero {δ : Set F} (h₁ : δ ⊆ γ) (h₂ : δ ⊆ α) (h : G.conn δ p q) :
    G.Reach γ α p q 0 := by
  induction h with
  | rel p q h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    have := reach_edge (G := G) (γ := γ) (h₂ he)
    rwa [shift, ite_eq_left (h₁ he)] at this
  | refl p => exact reach_refl p
  | symm p q _ ih => exact reach_symm ih
  | trans p q r _ _ ih₁ ih₂ =>
    have := reach_trans ih₁ ih₂
    rwa [add_zero] at this

variable (G γ)

theorem good_step_self : (G.step γ).Good γ := by
  classical
  intro α β hαβ (p : G.V × (G.E → ZMod 2)) (q : G.V × (G.E → ZMod 2)) hp hq
  have := Fintype.ofFinite G.E
  obtain ⟨-, h₂, h₃⟩ := G.step_conn γ hp
  obtain ⟨-, k₂, -⟩ := G.step_conn γ hq
  have hz : p.2 + q.2 = 0 := by
    ext e
    by_contra hne
    exact (h₂ e hne).2.1 (hαβ ▸ ⟨(h₂ e hne).1, (k₂ e hne).1⟩)
  have hpq : p.2 = q.2 := by
    rw [← sub_eq_zero, ZModModule.sub_eq_add, hz]
  have hconn : G.conn γ p.1 q.1 := by
    by_contra hne
    have h := h₃ (G.V → ZMod 2) (fun v w => if G.conn γ w v then 1 else 0) fun e he => by
      ext w
      have : G.conn γ w (G.src e) ↔ G.conn γ w (G.tgt e) :=
        ⟨fun h => (G.conn γ).trans h (G.conn_edge he),
          fun h => (G.conn γ).trans h ((G.conn γ).symm (G.conn_edge he))⟩
      simp only [this]
    rw [hz] at h
    have h := congrFun h p.1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Pi.add_apply,
      ite_eq_left ((G.conn γ).refl p.1), ite_eq_right hne, add_zero] at h
    exact zero_ne_one h
  have h := reach_zero (α := γ) (le_refl γ) (le_refl γ) hconn p.2
  rw [add_zero] at h
  have hq' : q = (q.1, p.2) := Prod.ext rfl hpq.symm
  rw [hq']
  exact h

theorem good_step_of {γ₁ : Set F} (h₁ : G.Good γ₁)
    (h : ∀ u v, G.conn γ u v → G.conn γ₁ u v → G.conn (γ ∩ γ₁) u v) : (G.step γ).Good γ₁ := by
  classical
  intro α β hαβ (p : G.V × (G.E → ZMod 2)) (q : G.V × (G.E → ZMod 2)) hp hq
  have := Fintype.ofFinite G.E
  obtain ⟨hpq₁, h₂, h₃⟩ := G.step_conn γ hp
  obtain ⟨hpq₂, k₂, -⟩ := G.step_conn γ hq
  -- `C v` changes the sheet along a path over `γ₁` from `p.1` to `v`; it depends only on the
  -- class of `v` for `γ`.
  let P : G.V → (G.E → ZMod 2) → Prop := fun v c =>
    ∃ r, G.conn γ r v ∧ G.conn γ₁ p.1 r ∧ G.Reach γ γ₁ p.1 r c
  let C : G.V → (G.E → ZMod 2) := fun v => if hv : ∃ c, P v c then hv.choose else 0
  have hCconst : ∀ e, G.lab e ∈ γ → C (G.src e) = C (G.tgt e) := by
    intro e he
    have : P (G.src e) = P (G.tgt e) := by
      ext c
      exact ⟨fun ⟨r, hr, hr'⟩ => ⟨r, (G.conn γ).trans hr (G.conn_edge he), hr'⟩,
        fun ⟨r, hr, hr'⟩ => ⟨r, (G.conn γ).trans hr ((G.conn γ).symm (G.conn_edge he)), hr'⟩⟩
    simp only [C, this]
  have hC : ∀ v, G.conn γ₁ p.1 v → G.Reach γ γ₁ p.1 v (C v) := by
    intro v hv
    have hex : ∃ c, P v c := by
      obtain ⟨c, hc⟩ := exists_reach (γ := γ) hv
      exact ⟨c, v, (G.conn γ).refl v, hv, hc⟩
    have hCv : C v = hex.choose := by simp only [C, dite_eq_left hex]
    obtain ⟨r, hr, hr', hrc⟩ := hex.choose_spec
    have h₀ := h r v hr ((G.conn γ₁).trans ((G.conn γ₁).symm hr') hv)
    have := reach_trans hrc
      (reach_zero (α := γ₁) Set.inter_subset_left Set.inter_subset_right h₀)
    rwa [add_zero, ← hCv] at this
  have hsupp : ∀ e, (p.2 + q.2) e ≠ 0 →
      G.lab e ∈ γ₁ ∧ G.lab e ∉ γ ∧ G.conn γ₁ p.1 (G.src e) := by
    intro e he
    obtain ⟨a, b, c⟩ := h₂ e he
    obtain ⟨a', -, c'⟩ := k₂ e he
    exact ⟨hαβ ▸ ⟨a, a'⟩, b, h₁ α β hαβ _ _ c c'⟩
  have hpq : G.conn γ₁ p.1 q.1 := h₁ α β hαβ _ _ hpq₁ hpq₂
  -- For each edge in the support, go to it, cross it and come back.
  have hloop : ∀ s : Finset G.E, G.Reach γ γ₁ p.1 p.1
      (∑ e ∈ s, (p.2 + q.2) e • (C (G.src e) + Pi.single e 1 + C (G.tgt e))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using reach_refl p.1
    | insert e s hes ih =>
      rw [Finset.sum_insert hes]
      by_cases he : (p.2 + q.2) e = 0
      · rwa [he, zero_smul, zero_add]
      · have hone : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        obtain ⟨a, b, c⟩ := hsupp e he
        have hedge := reach_edge (G := G) (γ := γ) a
        rw [shift, ite_eq_right b] at hedge
        rw [hone _ he, one_smul]
        exact reach_trans (reach_trans (reach_trans (hC _ c) hedge)
          (reach_symm (hC _ ((G.conn γ₁).trans c (G.conn_edge a))))) ih
  have hsum : ∑ e, (p.2 + q.2) e • (C (G.src e) + Pi.single e 1 + C (G.tgt e)) =
      (p.2 + q.2) + (C p.1 + C q.1) := by
    rw [← h₃ _ C hCconst]
    simp only [add_right_comm _ (Pi.single _ _), smul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hfin := reach_trans (reach_trans (hC _ ((G.conn γ₁).refl p.1)) (hloop Finset.univ))
    (hC _ hpq) p.2
  have hq' : p.2 + (C p.1 + (p.2 + q.2 + (C p.1 + C q.1)) + C q.1) = q.2 := by
    have : p.2 + (C p.1 + (p.2 + q.2 + (C p.1 + C q.1)) + C q.1) =
        (p.2 + p.2) + (C p.1 + C p.1) + (C q.1 + C q.1) + q.2 := by abel
    simp [this, ZModModule.add_self]
  rwa [hsum, hq'] at hfin

end Step

/-! ### Iterating over the sets of edges -/

-- The graph itself.
def self (σ τ : F → S) [Finite S] [Finite F] : FiniteGraphCover σ τ where
  V := S
  E := F
  finite_V := inferInstance
  finite_E := inferInstance
  src := σ
  tgt := τ
  lab := id
  node := id
  node_src _ := rfl
  node_tgt _ := rfl
  existsUnique_src _ f h := ⟨f, ⟨h.symm, rfl⟩, fun _ h' => h'.2⟩
  existsUnique_tgt _ f h := ⟨f, ⟨h.symm, rfl⟩, fun _ h' => h'.2⟩
  node_surjective := Function.surjective_id

theorem exists_good [Finite S] [Finite F] (σ τ : F → S) (n : ℕ) :
    ∀ 𝒮 : Finset (Set F), 𝒮.card = n → IsLowerSet (𝒮 : Set (Set F)) →
      ∃ G : FiniteGraphCover σ τ, ∀ γ ∈ 𝒮, G.Good γ := by
  classical
  induction n with
  | zero =>
    intro 𝒮 h _
    obtain rfl := Finset.card_eq_zero.1 h
    exact ⟨self σ τ, by simp⟩
  | succ n ih =>
    intro 𝒮 hcard hlow
    -- Remove a maximal set `γ`, and take the cover relative to `γ` last.
    obtain ⟨γ, hγ, hmax⟩ := 𝒮.exists_maximal (Finset.card_pos.1 (by omega))
    have hmax' : ∀ δ ∈ 𝒮, γ ⊆ δ → δ = γ := fun δ hδ h => Set.Subset.antisymm (hmax hδ h) h
    obtain ⟨G, hG⟩ := ih (𝒮.erase γ) (by rw [Finset.card_erase_of_mem hγ, hcard]; rfl) <| by
      intro a b hba ha
      simp only [Finset.mem_coe, Finset.mem_erase] at ha ⊢
      exact ⟨fun h => ha.1 (hmax' a ha.2 (h ▸ hba)), hlow hba ha.2⟩
    refine ⟨G.step γ, fun γ₁ hγ₁ => ?_⟩
    by_cases h : γ₁ = γ
    · exact h ▸ G.good_step_self γ
    refine G.good_step_of γ (hG γ₁ (Finset.mem_erase.2 ⟨h, hγ₁⟩)) fun u v hu hv => ?_
    by_cases h' : γ ∩ γ₁ = γ
    · rwa [h']
    · exact hG (γ ∩ γ₁) (Finset.mem_erase.2 ⟨h', hlow Set.inter_subset_left hγ⟩) γ γ₁ rfl u v hu hv

/-- **Finite covers in which connectivity respects intersections.** Every finite graph has a
finite cover with the following property. For all sets `α` and `β` of edges of the graph, two
vertices of the cover are joined by a path over `α ∩ β` if and only if they are joined by a path
over `α` and also by a path over `β`.

Source: proved here. -/
public theorem exists_conn_inter [Finite S] [Finite F] (σ τ : F → S) :
    ∃ G : FiniteGraphCover σ τ, ∀ α β : Set F, G.conn (α ∩ β) = G.conn α ⊓ G.conn β := by
  have := Fintype.ofFinite (Set F)
  obtain ⟨G, hG⟩ := exists_good σ τ _ Finset.univ rfl (by simp [isLowerSet_univ])
  exact ⟨G, fun α β => le_antisymm
    (le_inf (G.conn_mono Set.inter_subset_left) (G.conn_mono Set.inter_subset_right))
    fun u v h => hG _ (Finset.mem_univ _) α β rfl u v h.1 h.2⟩

end FiniteGraphCover

end MathlibExt.Combinatorics
