/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HullNumberBipartiteDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

-- Abstract bipartite hull-number reduction graph, forward soundness, and converse helpers.

public section

namespace MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite.Internal

open SimpleGraph

-- ### Geodetic convexity utilities

private theorem lip_dist_le {α : Type*} {G : SimpleGraph α} (f : α → ℕ)
    (hlip : ∀ u v, G.Adj u v → f u ≤ f v + 1) {u v : α} (p : G.Walk u v) :
    f u ≤ f v + p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have hab := hlip a b h
    rw [Walk.length_cons]
    omega

private theorem dist_ge_of_lip {α : Type*} {G : SimpleGraph α} (f : α → ℕ)
    (hlip : ∀ u v, G.Adj u v → f u ≤ f v + 1) {u v : α} (hr : G.Reachable u v) :
    f u - f v ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have := lip_dist_le f hlip p
  omega

private theorem first_exit {α : Type*} {G : SimpleGraph α} (U : Set α) {a v : α}
    (p : G.Walk a v) (ha : a ∈ U) (hv : v ∉ U) :
    ∃ (y : α) (q : G.Walk a y) (r : G.Walk y v),
      p = q.append r ∧ y ∉ U ∧ ∀ z ∈ q.support, z ≠ y → z ∈ U := by
  induction p with
  | nil => exact (hv ha).elim
  | @cons a b v h p ih =>
    by_cases hb : b ∈ U
    · obtain ⟨y, q, r, hp, hy, hq⟩ := ih hb hv
      refine ⟨y, Walk.cons h q, r, by rw [hp]; rfl, hy, fun z hz hzy => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      · exact hq z hz hzy
    · refine ⟨b, Walk.cons h Walk.nil, p, rfl, hb, fun z hz hzb => ?_⟩
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact (hzb rfl).elim

private theorem extract_excursion {α : Type*} {G : SimpleGraph α} (U : Set α) {u v : α}
    (p : G.Walk u v) (hu : u ∉ U) (hv : v ∉ U) (hU : ∃ w ∈ p.support, w ∈ U) :
    ∃ (x y : α) (q : G.Walk x y), q.IsSubwalk p ∧ x ∉ U ∧ y ∉ U ∧
      (∃ z ∈ q.support, z ∈ U) ∧ ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ U := by
  induction p with
  | nil =>
    obtain ⟨w, hw, hwU⟩ := hU
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    exact (hu (hw ▸ hwU)).elim
  | @cons u a v h p ih =>
    by_cases ha : a ∈ U
    · obtain ⟨y, q, r, hp, hy, hq⟩ := first_exit U p ha hv
      refine ⟨u, y, Walk.cons h q, ?_, hu, hy, ⟨a, by simp, ha⟩, fun z hz hzu hzy => ?_⟩
      · have heq : Walk.cons h p = (Walk.cons h q).append r := by rw [hp]; rfl
        exact Walk.isSubwalk_of_append_left heq
      · simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact (hzu rfl).elim
        · exact hq z hz hzy
    · obtain ⟨w, hw, hwU⟩ := hU
      simp only [Walk.support_cons, List.mem_cons] at hw
      have hwp : w ∈ p.support := hw.resolve_left fun he => hu (he ▸ hwU)
      obtain ⟨x, y, q, hsub, hx, hy, hz, hall⟩ := ih ha hv ⟨w, hwp, hwU⟩
      exact ⟨x, y, q, hsub.cons h, hx, hy, hz, hall⟩

private theorem convex_compl_of_excursion {α : Type*} {G : SimpleGraph α} {U : Set α}
    (hex : ∀ ⦃x y : α⦄ (q : G.Walk x y), x ∉ U → y ∉ U → q.IsPath →
      (∃ z ∈ q.support, z ∈ U) → (∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ U) →
      G.dist x y < q.length) :
    IsGeodeticallyConvex G Uᶜ := by
  intro u hu v hv p hp w hw
  by_contra hwU
  obtain ⟨x, y, q, hsub, hx, hy, hz, hall⟩ := extract_excursion U p hu hv ⟨w, hw, not_not.mp hwU⟩
  have hqd : q.length = G.dist x y := SimpleGraph.length_eq_dist_of_subwalk hp hsub
  have hqp : q.IsPath := q.isPath_of_length_eq_dist hqd
  have hlt := hex q hx hy hqp hz hall
  omega

private theorem mem_hull_of_walk {α : Type*} {G : SimpleGraph α} {C : Set α}
    (hC : IsGeodeticallyConvex G C) {u v : α} (hu : u ∈ C) (hv : v ∈ C)
    (p : G.Walk u v) (hge : p.length ≤ G.dist u v) :
    ∀ w ∈ p.support, w ∈ C :=
  hC u hu v hv p (le_antisymm hge (G.dist_le p))

theorem feasible_of_iso {α : Type*} {n : ℕ} {G₁ : SimpleGraph α}
    {G₂ : SimpleGraph (Fin n)} (e : G₁ ≃g G₂) {K : ℕ} :
    (∃ S : Finset α, S.card ≤ K ∧
      ∀ C : Set α, ↑S ⊆ C → IsGeodeticallyConvex G₁ C → C = Set.univ) ↔
    (∃ S : Finset (Fin n), S.card ≤ K ∧
      ∀ C : Set (Fin n), ↑S ⊆ C → IsGeodeticallyConvex G₂ C → C = Set.univ) := by
  classical
  have hdist : ∀ a b : α, G₂.dist (e a) (e b) = G₁.dist a b := fun a b => e.dist_eq a b
  have hconv_fwd : ∀ C : Set (Fin n), IsGeodeticallyConvex G₂ C →
      IsGeodeticallyConvex G₁ (e ⁻¹' C) := by
    intro C hC u hu v hv p hp w hw
    let q := p.map e.toHom
    have hlen : q.length = G₂.dist (e u) (e v) := by
      simp only [q, Walk.length_map, hdist, hp]
    have hmem : e w ∈ q.support := by
      simp only [q, Walk.support_map]
      exact List.mem_map_of_mem hw
    exact hC (e u) hu (e v) hv q hlen (e w) hmem
  have hconv_bwd : ∀ C : Set α, IsGeodeticallyConvex G₁ C →
      IsGeodeticallyConvex G₂ (e.symm ⁻¹' C) := by
    intro C hC u hu v hv p hp w hw
    let q := p.map e.symm.toHom
    have hlen : q.length = G₁.dist (e.symm u) (e.symm v) := by
      simp only [q, Walk.length_map, ← hdist, e.apply_symm_apply, hp]
    have hmem : e.symm w ∈ q.support := by
      simp only [q, Walk.support_map]
      exact List.mem_map_of_mem hw
    exact hC (e.symm u) hu (e.symm v) hv q hlen (e.symm w) hmem
  constructor
  · rintro ⟨S, hcard, hS⟩
    refine ⟨S.image e, (Finset.card_image_le).trans hcard, fun C hsub hC => ?_⟩
    have hpre : ↑S ⊆ e ⁻¹' C := by
      intro x hx
      exact hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hx))
    have huniv := hS (e ⁻¹' C) hpre (hconv_fwd C hC)
    ext y
    simp only [Set.mem_univ, iff_true]
    have : e.symm y ∈ e ⁻¹' C := by rw [huniv]; trivial
    simpa using this
  · rintro ⟨S, hcard, hS⟩
    refine ⟨S.image e.symm, (Finset.card_image_le).trans hcard, fun C hsub hC => ?_⟩
    have hpre : ↑S ⊆ e.symm ⁻¹' C := by
      intro x hx
      exact hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem e.symm hx))
    have huniv := hS (e.symm ⁻¹' C) hpre (hconv_bwd C hC)
    ext y
    simp only [Set.mem_univ, iff_true]
    have : e y ∈ e.symm ⁻¹' C := by rw [huniv]; trivial
    simpa using this

-- ### Abstract bipartite hull-number graph for uniform 3-CNF

inductive VarPart
  | a1 | a2 | a3 | a4 | a5
  | b1 | b2 | b3 | b4 | b5
  | v1 | v2 | v3
  deriving DecidableEq

def VarPart.toNat : VarPart → ℕ
  | .a1 => 0  | .a2 => 1  | .a3 => 2  | .a4 => 3  | .a5 => 4
  | .b1 => 5  | .b2 => 6  | .b3 => 7  | .b4 => 8  | .b5 => 9
  | .v1 => 10 | .v2 => 11 | .v3 => 12

def VarPart.fromNat : ℕ → VarPart
  | 0 => .a1  | 1 => .a2  | 2 => .a3  | 3 => .a4  | 4 => .a5
  | 5 => .b1  | 6 => .b2  | 7 => .b3  | 8 => .b4  | 9 => .b5
  | 10 => .v1 | 11 => .v2 | _ => .v3

theorem VarPart.toNat_lt (x : VarPart) : x.toNat < 13 := by
  cases x <;> decide

theorem VarPart.fromNat_toNat (x : VarPart) : VarPart.fromNat x.toNat = x := by
  cases x <;> rfl

theorem VarPart.toNat_fromNat {k : ℕ} (hk : k < 13) : (VarPart.fromNat k).toNat = k := by
  interval_cases k <;> rfl

def VarPart.pole (pos : Bool) : VarPart :=
  if pos then .a5 else .b5

def VarPart.adj : VarPart → VarPart → Prop
  | .a1, .a2 | .a2, .a1 => True
  | .a1, .a3 | .a3, .a1 => True
  | .a2, .v1 | .v1, .a2 => True
  | .a3, .a4 | .a4, .a3 => True
  | .a3, .a5 | .a5, .a3 => True
  | .a4, .v2 | .v2, .a4 => True
  | .b1, .b2 | .b2, .b1 => True
  | .b1, .b3 | .b3, .b1 => True
  | .b2, .v1 | .v1, .b2 => True
  | .b3, .b4 | .b4, .b3 => True
  | .b3, .b5 | .b5, .b3 => True
  | .b4, .v2 | .v2, .b4 => True
  | .v1, .v2 | .v2, .v1 => True
  | .v2, .v3 | .v3, .v2 => True
  | _, _ => False

private theorem VarPart.adj_symm {p1 p2 : VarPart} (h : p1.adj p2) : p2.adj p1 := by
  cases p1 <;> cases p2 <;> simp [VarPart.adj] at h ⊢

inductive V (N p : ℕ)
  | u
  | u'
  | r
  | tree (h : Fin p) (t : Fin (2 ^ p))
  | var (i : Fin N) (part : VarPart)
  | pathD (i : Fin N) (pos : Bool) (k : Fin (2 ^ p - 4))
  | y (j : Fin (2 ^ p)) (s : Fin 3)
  deriving DecidableEq

private def treeDepth {p : ℕ} (h : Fin p) (t : Fin (2 ^ p)) : ℕ :=
  2 ^ h.val - 1 + t.val % 2 ^ h.val

theorem tree_step_lt {p : ℕ} (h : Fin p) (t : Fin (2 ^ p))
    (hs : t.val % 2 ^ h.val + 1 < 2 ^ h.val) : t.val + 1 < 2 ^ p := by
  have hdvd : 2 ^ h.val ∣ 2 ^ p := Nat.pow_dvd_pow 2 h.isLt.le
  obtain ⟨c, hc⟩ := hdvd
  have hq : t.val / 2 ^ h.val < c := by
    by_contra hge
    push Not at hge
    have h1 : c * 2 ^ h.val ≤ (t.val / 2 ^ h.val) * 2 ^ h.val := Nat.mul_le_mul_right _ hge
    have h2 := Nat.div_mul_le_self t.val (2 ^ h.val)
    have h3 : c * 2 ^ h.val = 2 ^ p := by rw [Nat.mul_comm, ← hc]
    omega
  have hdm := Nat.div_add_mod t.val (2 ^ h.val)
  have h4 : (t.val / 2 ^ h.val + 1) * 2 ^ h.val ≤ c * 2 ^ h.val :=
    Nat.mul_le_mul_right _ hq
  rw [Nat.add_mul, one_mul, Nat.mul_comm c, ← hc] at h4
  rw [Nat.mul_comm] at hdm
  omega

def treeParent {N p : ℕ} (h : Fin p) (t : Fin (2 ^ p)) : V N p :=
  if hs : t.val % 2 ^ h.val + 1 < 2 ^ h.val then
    V.tree h ⟨t.val + 1, tree_step_lt h t hs⟩
  else if hh : h.val + 1 < p then
    V.tree ⟨h.val + 1, hh⟩
      ⟨(t.val / 2 ^ (h.val + 1)) * 2 ^ (h.val + 1),
        lt_of_le_of_lt (Nat.div_mul_le_self _ _) t.isLt⟩
  else
    V.r

private theorem treeDepth_parent {N p : ℕ} (h : Fin p) (t : Fin (2 ^ p)) :
    match treeParent (N := N) h t with
    | .tree h' t' => treeDepth h' t' = treeDepth h t + 1
    | .r => treeDepth h t + 1 = 2 ^ p - 1
    | _ => False := by
  have hpos := Nat.two_pow_pos h.val
  have hmod := Nat.mod_lt t.val hpos
  unfold treeParent
  split_ifs with hs hh
  · dsimp only
    unfold treeDepth
    have hadd : (t.val + 1) % 2 ^ h.val = t.val % 2 ^ h.val + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 ^ h.val by omega), Nat.mod_eq_of_lt hs]
    rw [hadd]
    omega
  · dsimp only
    unfold treeDepth
    dsimp only
    rw [Nat.mul_mod_left]
    have hpow : 2 ^ (h.val + 1) = 2 ^ h.val + 2 ^ h.val := by
      rw [pow_succ, mul_two]
    omega
  · dsimp only
    unfold treeDepth
    have hp : h.val + 1 = p := by omega
    have hpow : 2 ^ p = 2 ^ h.val + 2 ^ h.val := by
      have : 2 ^ (h.val + 1) = 2 ^ h.val + 2 ^ h.val := by rw [pow_succ, mul_two]
      rwa [hp] at this
    omega

def leaf {N p : ℕ} (hp : 4 ≤ p) (j : Fin (2 ^ p)) : V N p :=
  V.tree ⟨0, by omega⟩ j

def HAdj {N p : ℕ} (hp : 4 ≤ p) (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool)
    (a b : V N p) : Prop :=
  (a = .u ∧ b = .u') ∨
  (∃ j : Fin (2 ^ p), a = .u ∧ b = leaf hp j) ∨
  (∃ (h : Fin p) (t : Fin (2 ^ p)), a = .tree h t ∧ b = treeParent h t) ∨
  (∃ (i : Fin N) (p1 p2 : VarPart), a = .var i p1 ∧ b = .var i p2 ∧ p1.adj p2) ∨
  (∃ i : Fin N, a = .u ∧ b = .var i .v3) ∨
  (∃ (i : Fin N) (pos : Bool), a = .var i (VarPart.pole pos) ∧
    b = .pathD i pos ⟨0, by have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp; omega⟩) ∨
  (∃ (i : Fin N) (pos : Bool) (k k' : Fin (2 ^ p - 4)),
    a = .pathD i pos k ∧ b = .pathD i pos k' ∧ k'.val = k.val + 1) ∨
  (∃ (i : Fin N) (pos : Bool) (k : Fin (2 ^ p - 4)),
    a = .r ∧ b = .pathD i pos k ∧ k.val + 1 = 2 ^ p - 4) ∨
  (∃ (j : Fin (2 ^ p)) (s : Fin 3), a = leaf hp j ∧ b = .y j s) ∨
  (∃ (j : Fin (2 ^ p)) (s : Fin 3),
    a = .var (lit j s).1 (VarPart.pole (lit j s).2) ∧ b = .y j s)

def HGraph {N p : ℕ} (hp : 4 ≤ p) (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) :
    SimpleGraph (V N p) :=
  SimpleGraph.fromRel (HAdj hp lit)

-- ### Bipartiteness via explicit 2-coloring

private def vColor {N p : ℕ} : V N p → Bool
  | .u => true
  | .u' => false
  | .r => true
  | .tree h t => decide (treeDepth h t % 2 = 1)
  | .var _ part =>
      match part with
      | .a2 | .a3 | .b2 | .b3 | .v2 => true
      | _ => false
  | .pathD _ _ k => decide (k.val % 2 = 0)
  | .y _ _ => true

private theorem hAdj_color {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) {a b : V N p}
    (h : HAdj hp lit a b) : vColor a ≠ vColor b := by
  have hev : 2 ^ p % 2 = 0 := by
    have : 2 ^ p = 2 ^ (p - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
  rcases h with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨h, t, rfl, rfl⟩ |
      ⟨i, p1, p2, rfl, rfl, hadj⟩ | ⟨i, rfl, rfl⟩ | ⟨i, pos, rfl, rfl⟩ |
      ⟨i, pos, k, k', rfl, rfl, hk⟩ | ⟨i, pos, k, rfl, rfl, hk⟩ |
      ⟨j, s, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
  · simp [vColor]
  · simp [vColor, leaf, treeDepth, Nat.mod_one]
  · have hd := treeDepth_parent (N := N) h t
    cases hpar : treeParent (N := N) h t <;> rw [hpar] at hd
    · exact hd.elim
    · exact hd.elim
    · simp only [vColor]
      intro hc
      have : treeDepth h t % 2 = 0 := by omega
      simp [this] at hc
    · rename_i h' t'
      simp only [vColor]
      intro hc
      have : treeDepth h' t' % 2 ≠ treeDepth h t % 2 := by omega
      have hiff : (treeDepth h t % 2 = 1) ↔ (treeDepth h' t' % 2 = 1) := by
        simpa using congrArg (· = true) hc
      omega
    all_goals exact hd.elim
  · cases p1 <;> cases p2 <;> simp [VarPart.adj, vColor] at hadj ⊢
  · simp [vColor]
  · cases pos <;> simp [VarPart.pole, vColor]
  · simp only [vColor]
    intro hc
    have hiff : (k.val % 2 = 0) ↔ (k'.val % 2 = 0) := by
      simpa using congrArg (· = true) hc
    omega
  · simp only [vColor]
    intro hc
    have : k.val % 2 = 1 := by omega
    simp [this] at hc
  · simp [vColor, leaf, treeDepth, Nat.mod_one]
  · cases (lit j s).2 <;> simp [VarPart.pole, vColor]

private theorem hGraph_color {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) {a b : V N p}
    (h : (HGraph hp lit).Adj a b) : vColor a ≠ vColor b := by
  rcases h.2 with h | h
  · exact hAdj_color hp lit h
  · exact (hAdj_color hp lit h).symm

theorem hGraph_bipartite {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) : (HGraph hp lit).IsBipartite :=
  ⟨Coloring.mk (fun v => if vColor v then (1 : Fin 2) else 0) fun {a b} hab => by
    have h := hGraph_color hp lit hab
    cases ha : vColor a <;> cases hb : vColor b <;> simp_all⟩

private theorem hGraph_adj_of_hAdj {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) {a b : V N p}
    (h : HAdj hp lit a b) : (HGraph hp lit).Adj a b :=
  ⟨fun he => hAdj_color hp lit h (congrArg vColor he), Or.inl h⟩

private theorem hGraph_adj_symm_of_hAdj {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) {a b : V N p}
    (h : HAdj hp lit a b) : (HGraph hp lit).Adj b a :=
  (hGraph_adj_of_hAdj hp lit h).symm

-- ### Uniform 3-CNF satisfiability

def FormulaSat (N p : ℕ) (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) : Prop :=
  ∃ A : Fin N → Bool, ∀ j : Fin (2 ^ p), ∃ s : Fin 3, A (lit j s).1 = (lit j s).2

-- ### Forward direction: satisfiability gives a hull set of size `N + 1`

-- Potential 1: lower bound `dist(a1/b1, u') ≥ 6`.
private def potU' {N p : ℕ} : V N p → ℕ
  | .u' => 0
  | .u => 1
  | .r => 6
  | .tree h t => min (2 + treeDepth h t) 6
  | .var _ part =>
      match part with
      | .v3 => 2
      | .v2 => 3
      | .v1 | .a4 | .b4 | .a5 | .b5 => 4
      | .a2 | .b2 | .a3 | .b3 => 5
      | .a1 | .b1 => 6
  | .pathD _ _ k => min (5 + k.val) 6
  | .y _ _ => 3

private theorem potU'_lip {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (a b : V N p)
    (h : (HGraph hp lit).Adj a b) : potU' a ≤ potU' b + 1 := by
  suffices ∀ {x y : V N p}, HAdj hp lit x y → potU' x ≤ potU' y + 1 ∧ potU' y ≤ potU' x + 1 by
    rcases h.2 with h | h
    · exact (this h).1
    · exact (this h).2
  intro x y hxy
  have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
  rcases hxy with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨h, t, rfl, rfl⟩ |
      ⟨i, p1, p2, rfl, rfl, hadj⟩ | ⟨i, rfl, rfl⟩ | ⟨i, pos, rfl, rfl⟩ |
      ⟨i, pos, k, k', rfl, rfl, hk⟩ | ⟨i, pos, k, rfl, rfl, hk⟩ |
      ⟨j, s, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
  · simp [potU']
  · simp [potU', leaf, treeDepth]; omega
  · have hd := treeDepth_parent (N := N) h t
    cases hpar : treeParent (N := N) h t <;> rw [hpar] at hd
    · exact hd.elim
    · exact hd.elim
    · simp only [potU']; omega
    · simp only [potU']; omega
    all_goals exact hd.elim
  · cases p1 <;> cases p2 <;> simp [VarPart.adj, potU'] at hadj ⊢
  · simp [potU']
  · cases pos <;> simp [VarPart.pole, potU']
  · simp only [potU']; omega
  · simp only [potU']; omega
  · simp [potU', leaf, treeDepth]; omega
  · cases (lit j s).2 <;> simp [VarPart.pole, potU']

-- Potential 2: lower bound `dist(sibling_0, sibling_1) ≥ 2^(h+1)`.
private def potSib {N p : ℕ} (h₀ : Fin p) (q₀ : ℕ) : V N p → ℕ
  | .tree h t =>
      if h.val < h₀.val then
        if t.val / 2 ^ h₀.val = 2 * q₀ then 2 ^ h₀.val - 1 - treeDepth h t
        else if t.val / 2 ^ h₀.val = 2 * q₀ + 1 then 2 ^ h₀.val + 1 + treeDepth h t
        else 2 ^ h₀.val
      else if h.val = h₀.val then
        if t.val / 2 ^ h₀.val = 2 * q₀ then t.val % 2 ^ h₀.val
        else if t.val / 2 ^ h₀.val = 2 * q₀ + 1 then 2 ^ (h₀.val + 1) - t.val % 2 ^ h₀.val
        else 2 ^ h₀.val
      else 2 ^ h₀.val
  | _ => 2 ^ h₀.val

private theorem treeDepth_lt_pow {p : ℕ} (h : Fin p) (t : Fin (2 ^ p)) :
    treeDepth h t < 2 ^ (h.val + 1) - 1 := by
  unfold treeDepth
  have hpos := Nat.two_pow_pos h.val
  have hmod := Nat.mod_lt t.val hpos
  rw [pow_succ, mul_two]
  omega

private theorem div_pow_of_lt {a b k : ℕ} (h : a ≤ b) :
    (k / 2 ^ b) = (k / 2 ^ a) / 2 ^ (b - a) := by
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le h]

private theorem potSib_lip {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (h₀ : Fin p) (q₀ : ℕ) (a b : V N p)
    (h : (HGraph hp lit).Adj a b) : potSib h₀ q₀ a ≤ potSib h₀ q₀ b + 1 := by
  suffices ∀ {x y : V N p}, HAdj hp lit x y →
      potSib h₀ q₀ x ≤ potSib h₀ q₀ y + 1 ∧ potSib h₀ q₀ y ≤ potSib h₀ q₀ x + 1 by
    rcases h.2 with h | h
    · exact (this h).1
    · exact (this h).2
  intro x y hxy
  have hpos₀ : 1 ≤ 2 ^ h₀.val := Nat.two_pow_pos h₀.val
  have hpow₀ : 2 ^ (h₀.val + 1) = 2 ^ h₀.val + 2 ^ h₀.val := by rw [pow_succ, mul_two]
  rcases hxy with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨h, t, rfl, rfl⟩ |
      ⟨i, p1, p2, rfl, rfl, hadj⟩ | ⟨i, rfl, rfl⟩ | ⟨i, pos, rfl, rfl⟩ |
      ⟨i, pos, k, k', rfl, rfl, hk⟩ | ⟨i, pos, k, rfl, rfl, hk⟩ |
      ⟨j, s, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
  · simp [potSib]
  · simp only [potSib, leaf, treeDepth, pow_zero, Nat.sub_self, Nat.mod_one, add_zero]
    by_cases h0 : h₀.val = 0
    · simp only [h0, lt_self_iff_false, ite_false, ite_true, pow_zero, Nat.mod_one, zero_add,
        pow_one]
      split_ifs <;> omega
    · simp only [show 0 < h₀.val by omega, ite_true]
      split_ifs <;> omega
  · have hpos := Nat.two_pow_pos h.val
    have hmod := Nat.mod_lt t.val hpos
    unfold treeParent
    split_ifs with hs hh
    · -- Same level `h`, step `t → t + 1`
      have hdiv : ∀ k : ℕ, h.val ≤ k → (t.val + 1) / 2 ^ k = t.val / 2 ^ k := by
        intro k hk
        have hstep : (t.val + 1) / 2 ^ h.val = t.val / 2 ^ h.val := by
          have := Nat.div_add_mod t.val (2 ^ h.val)
          have hlt : t.val + 1 < (t.val / 2 ^ h.val + 1) * 2 ^ h.val := by
            rw [Nat.add_mul, one_mul, Nat.mul_comm]; omega
          have hge : (t.val / 2 ^ h.val) * 2 ^ h.val ≤ t.val + 1 := by
            rw [Nat.mul_comm]; omega
          exact Nat.div_eq_of_lt_le hge hlt
        rw [div_pow_of_lt hk, div_pow_of_lt hk, hstep]
      have hmod1 : (t.val + 1) % 2 ^ h.val = t.val % 2 ^ h.val + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 ^ h.val by omega), Nat.mod_eq_of_lt hs]
      have hd1 : treeDepth h ⟨t.val + 1, tree_step_lt h t hs⟩ = treeDepth h t + 1 := by
        unfold treeDepth; dsimp only; rw [hmod1]; omega
      simp only [potSib]
      by_cases hlt : h.val < h₀.val
      · have htd := treeDepth_lt_pow h t
        have h2le : 2 ^ (h.val + 1) ≤ 2 ^ h₀.val :=
          Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hlt
        rw [ite_eq_left hlt, ite_eq_left hlt, hdiv h₀.val hlt.le, hd1]
        split_ifs <;> omega
      · by_cases heq : h.val = h₀.val
        · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_left heq, ite_eq_left heq,
            hdiv h₀.val heq.le]
          rw [← heq, hmod1]
          split_ifs <;> omega
        · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right heq, ite_eq_right heq]; omega
    · -- Level `h` to level `h + 1`, `s = 2^h - 1`
      let t' : ℕ := (t.val / 2 ^ (h.val + 1)) * 2 ^ (h.val + 1)
      have hmod' : t' % 2 ^ (h.val + 1) = 0 := Nat.mul_mod_left _ _
      have htd : treeDepth h t = 2 ^ (h.val + 1) - 2 := by
        unfold treeDepth
        have : 2 ^ (h.val + 1) = 2 ^ h.val + 2 ^ h.val := by rw [pow_succ, mul_two]
        omega
      have htd' : treeDepth ⟨h.val + 1, hh⟩ ⟨t', lt_of_le_of_lt (Nat.div_mul_le_self _ _) t.isLt⟩ =
          2 ^ (h.val + 1) - 1 := by
        unfold treeDepth; dsimp only; rw [hmod']; omega
      have hdiv' : ∀ k : ℕ, h.val + 1 ≤ k → t' / 2 ^ k = t.val / 2 ^ k := by
        intro k hk
        rw [div_pow_of_lt hk, div_pow_of_lt hk]
        have : t' / 2 ^ (h.val + 1) = t.val / 2 ^ (h.val + 1) :=
          Nat.mul_div_cancel _ (Nat.two_pow_pos _)
        rw [this]
      simp only [potSib]
      by_cases hlt1 : h.val + 1 < h₀.val
      · have hlt : h.val < h₀.val := by omega
        have h2le : 2 ^ (h.val + 1) ≤ 2 ^ h₀.val :=
          Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hlt1.le
        rw [ite_eq_left hlt, ite_eq_left hlt1, hdiv' h₀.val hlt1.le, htd, htd']
        split_ifs <;> omega
      · by_cases heq1 : h.val + 1 = h₀.val
        · have hlt : h.val < h₀.val := by omega
          rw [ite_eq_left hlt, ite_eq_right hlt1, ite_eq_left heq1, hdiv' h₀.val heq1.le,
            htd, ← heq1, hmod']
          split_ifs <;> omega
        · by_cases heq : h.val = h₀.val
          · have hlt : ¬ h.val < h₀.val := by omega
            have hlt' : ¬ h.val + 1 < h₀.val := by omega
            rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_right hlt', ite_eq_right heq1, ← heq]
            split_ifs <;> omega
          · have hlt : ¬ h.val < h₀.val := by omega
            have hlt' : ¬ h.val + 1 < h₀.val := by omega
            rw [ite_eq_right hlt, ite_eq_right heq, ite_eq_right hlt', ite_eq_right heq1]; omega
    · -- Top level `h + 1 = p`, parent is `r`
      simp only [potSib]
      by_cases hlt : h.val < h₀.val
      · omega
      · by_cases heq : h.val = h₀.val
        · rw [ite_eq_right hlt, ite_eq_left heq, ← heq]
          split_ifs <;> omega
        · rw [ite_eq_right hlt, ite_eq_right heq]; omega
  · simp [potSib]
  · simp [potSib]
  · simp [potSib]
  · simp [potSib]
  · simp [potSib]
  · simp only [potSib, leaf, treeDepth, pow_zero, Nat.sub_self, Nat.mod_one, add_zero]
    by_cases h0 : h₀.val = 0
    · simp only [h0, lt_self_iff_false, ite_false, ite_true, pow_zero, Nat.mod_one, zero_add,
        pow_one]
      split_ifs <;> omega
    · simp only [show 0 < h₀.val by omega, ite_true]
      split_ifs <;> omega
  · simp [potSib]

-- Potential 3: lower bound `dist(r, x)` via distance from `r`.
private def potR {N p : ℕ} : V N p → ℕ
  | .r => 0
  | .tree h t => (2 ^ p - 1) - treeDepth h t
  | .u => 2 ^ p
  | .u' => 2 ^ p
  | .y _ _ => 2 ^ p - 2
  | .pathD _ _ k => (2 ^ p - 4) - k.val
  | .var _ part =>
      match part with
      | .a5 | .b5 => 2 ^ p - 3
      | .a3 | .b3 => 2 ^ p - 2
      | .a1 | .b1 | .a4 | .b4 => 2 ^ p - 1
      | .a2 | .b2 | .v2 | .v3 => 2 ^ p
      | .v1 => 2 ^ p + 1

private theorem potR_lip {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (a b : V N p)
    (h : (HGraph hp lit).Adj a b) : potR a ≤ potR b + 1 := by
  suffices ∀ {x y : V N p}, HAdj hp lit x y → potR x ≤ potR y + 1 ∧ potR y ≤ potR x + 1 by
    rcases h.2 with h | h
    · exact (this h).1
    · exact (this h).2
  intro x y hxy
  have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
  rcases hxy with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨h, t, rfl, rfl⟩ |
      ⟨i, p1, p2, rfl, rfl, hadj⟩ | ⟨i, rfl, rfl⟩ | ⟨i, pos, rfl, rfl⟩ |
      ⟨i, pos, k, k', rfl, rfl, hk⟩ | ⟨i, pos, k, rfl, rfl, hk⟩ |
      ⟨j, s, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
  · simp [potR]
  · simp only [potR, leaf, treeDepth, pow_zero, Nat.sub_self, Nat.mod_one, add_zero]; omega
  · have hd := treeDepth_parent (N := N) h t
    have hlt := treeDepth_lt_pow h t
    have hpow : 2 ^ (h.val + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) h.isLt
    cases hpar : treeParent (N := N) h t <;> rw [hpar] at hd
    · exact hd.elim
    · exact hd.elim
    · simp only [potR]; omega
    · simp only [potR]; omega
    all_goals exact hd.elim
  · cases p1 <;> cases p2 <;> simp [VarPart.adj, potR] at hadj ⊢ <;> omega
  · simp [potR]
  · cases pos <;> simp [VarPart.pole, potR] <;> omega
  · simp only [potR]; omega
  · simp only [potR]; omega
  · simp only [potR, leaf, treeDepth, pow_zero, Nat.sub_self, Nat.mod_one, add_zero]; omega
  · cases (lit j s).2 <;> simp [VarPart.pole, potR] <;> omega

-- Helper walk along a subdivided tree edge from `(h, q * 2^h + s)` up to its parent.
private theorem treeUpWalk {N p : ℕ} (hp : 4 ≤ p) (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool)
    (h : Fin p) (q : ℕ) (hq : (q + 1) * 2 ^ h.val ≤ 2 ^ p) :
    ∀ (s : ℕ) (hs : s < 2 ^ h.val),
      let t : Fin (2 ^ p) := ⟨q * 2 ^ h.val + s, by
        have := Nat.mul_le_mul_right (2 ^ h.val) (show q + 1 ≤ q + 1 from le_rfl)
        rw [Nat.add_mul, one_mul] at hq; omega⟩
      let top : Fin (2 ^ p) := ⟨q * 2 ^ h.val + (2 ^ h.val - 1), by
        have := Nat.two_pow_pos h.val; rw [Nat.add_mul, one_mul] at hq; omega⟩
      ∃ w : (HGraph hp lit).Walk (.tree h t) (treeParent h top),
        w.length = 2 ^ h.val - s ∧
        ∀ k (hk : s ≤ k) (hk2 : k < 2 ^ h.val),
          V.tree h ⟨q * 2 ^ h.val + k, by rw [Nat.add_mul, one_mul] at hq; omega⟩ ∈ w.support := by
  intro s hs
  generalize hd : 2 ^ h.val - 1 - s = d
  induction d generalizing s with
  | zero =>
    have hseq : s = 2 ^ h.val - 1 := by omega
    have hteq : (⟨q * 2 ^ h.val + s, by rw [Nat.add_mul, one_mul] at hq; omega⟩ : Fin (2 ^ p)) =
        ⟨q * 2 ^ h.val + (2 ^ h.val - 1), by
          have := Nat.two_pow_pos h.val; rw [Nat.add_mul, one_mul] at hq; omega⟩ := by
      ext; exact congrArg (q * 2 ^ h.val + ·) hseq
    refine ⟨(Walk.cons (hGraph_adj_of_hAdj hp lit
        (Or.inr (Or.inr (Or.inl ⟨h, _, rfl, rfl⟩)))) Walk.nil).copy (by rw [hteq]) rfl, ?_, ?_⟩
    · simp; omega
    · intro k hk hk2
      have hkeq : k = 2 ^ h.val - 1 := by omega
      simp [Walk.support_copy, hkeq]
  | succ d ih =>
    have hlt : s + 1 < 2 ^ h.val := by omega
    obtain ⟨w, hlen, hmem⟩ := ih (s + 1) hlt (by omega)
    let t : Fin (2 ^ p) := ⟨q * 2 ^ h.val + s, by rw [Nat.add_mul, one_mul] at hq; omega⟩
    let t1 : Fin (2 ^ p) := ⟨q * 2 ^ h.val + (s + 1), by rw [Nat.add_mul, one_mul] at hq; omega⟩
    have hmod : t.val % 2 ^ h.val = s := by
      change (q * 2 ^ h.val + s) % 2 ^ h.val = s
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hs]
    have hpar : treeParent (N := N) h t = V.tree h t1 := by
      unfold treeParent
      rw [dite_eq_left (by omega)]
      rfl
    have hadj : (HGraph hp lit).Adj (.tree h t) (.tree h t1) := by
      rw [← hpar]
      exact hGraph_adj_of_hAdj hp lit (Or.inr (Or.inr (Or.inl ⟨h, t, rfl, rfl⟩)))
    refine ⟨Walk.cons hadj w, by rw [Walk.length_cons, hlen]; omega, fun k hk hk2 => ?_⟩
    rw [Walk.support_cons, List.mem_cons]
    by_cases hks : k = s
    · left; subst hks; rfl
    · right; exact hmem k (by omega) hk2

-- Helper walk along `pathD` from `k` to `r`.
private theorem pathDWalk {N p : ℕ} (hp : 4 ≤ p) (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool)
    (i : Fin N) (pos : Bool) :
    ∀ (k : Fin (2 ^ p - 4)),
      ∃ w : (HGraph hp lit).Walk (.pathD i pos k) .r,
        w.length = (2 ^ p - 4) - k.val ∧
        ∀ j : Fin (2 ^ p - 4), k.val ≤ j.val → V.pathD i pos j ∈ w.support := by
  intro k
  generalize hd : (2 ^ p - 4) - 1 - k.val = d
  induction d generalizing k with
  | zero =>
    have hk : k.val + 1 = 2 ^ p - 4 := by omega
    have hadj : (HGraph hp lit).Adj (.pathD i pos k) .r :=
      hGraph_adj_symm_of_hAdj hp lit
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨i, pos, k, rfl, rfl, hk⟩))))))))
    refine ⟨Walk.cons hadj Walk.nil, by simp; omega, fun j hj => ?_⟩
    have hjeq : j = k := Fin.ext (by omega)
    simp [hjeq]
  | succ d ih =>
    let k' : Fin (2 ^ p - 4) := ⟨k.val + 1, by omega⟩
    obtain ⟨w, hlen, hmem⟩ := ih k' (by dsimp [k']; omega)
    have hadj : (HGraph hp lit).Adj (.pathD i pos k) (.pathD i pos k') :=
      hGraph_adj_of_hAdj hp lit
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨i, pos, k, k', rfl, rfl, rfl⟩)))))))
    refine ⟨Walk.cons hadj w, by rw [Walk.length_cons, hlen]; dsimp [k']; omega, fun j hj => ?_⟩
    rw [Walk.support_cons, List.mem_cons]
    by_cases hjk : j.val = k.val
    · left; exact congrArg (V.pathD i pos) (Fin.ext hjk)
    · right; exact hmem j (by dsimp [k']; omega)

private theorem forward_hull {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (hsat : FormulaSat N p lit) :
    ∃ S : Finset (V N p), S.card ≤ N + 1 ∧
      ∀ C : Set (V N p), ↑S ⊆ C → IsGeodeticallyConvex (HGraph hp lit) C → C = Set.univ := by
  classical
  have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
  obtain ⟨A, hA⟩ := hsat
  let seed : Fin N → V N p := fun i => V.var i (if A i then .a1 else .b1)
  let S : Finset (V N p) := insert V.u' (Finset.univ.image seed)
  refine ⟨S, ?_, fun C hSC hC => ?_⟩
  · calc S.card ≤ (Finset.univ.image seed).card + 1 := Finset.card_insert_le _ _
      _ ≤ Finset.univ.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = N + 1 := by simp
  have hu' : V.u' ∈ C := hSC (by simp [S])
  have hseed (i : Fin N) : seed i ∈ C := hSC (by simp [S])
  have adj_uu' : (HGraph hp lit).Adj .u .u' := hGraph_adj_of_hAdj hp lit (Or.inl ⟨rfl, rfl⟩)
  have adj_uv3 (i : Fin N) : (HGraph hp lit).Adj .u (.var i .v3) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))))
  have adj_var (i : Fin N) (p1 p2 : VarPart) (h : p1.adj p2) :
      (HGraph hp lit).Adj (.var i p1) (.var i p2) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p1, p2, rfl, rfl, h⟩))))
  have adj_uc (j : Fin (2 ^ p)) : (HGraph hp lit).Adj .u (leaf hp j) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inl ⟨j, rfl, rfl⟩))
  have adj_cy (j : Fin (2 ^ p)) (s : Fin 3) : (HGraph hp lit).Adj (leaf hp j) (.y j s) :=
    hGraph_adj_of_hAdj hp lit
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨j, s, rfl, rfl⟩)))))))))
  have adj_py (j : Fin (2 ^ p)) (s : Fin 3) :
      (HGraph hp lit).Adj (.var (lit j s).1 (VarPart.pole (lit j s).2)) (.y j s) :=
    hGraph_adj_of_hAdj hp lit
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨j, s, rfl, rfl⟩)))))))))
  have adj_pD (i : Fin N) (pos : Bool) :
      (HGraph hp lit).Adj (.var i (VarPart.pole pos))
        (.pathD i pos ⟨0, by omega⟩) :=
    hGraph_adj_of_hAdj hp lit
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, pos, rfl, rfl⟩))))))
  -- Step 1: from `seed i` to `u'` (length 6) get `u, v1, v2, v3`, and satisfied leaves.
  have hstep1 (i : Fin N) :
      V.u ∈ C ∧ V.var i .v1 ∈ C ∧ V.var i .v2 ∈ C ∧ V.var i .v3 ∈ C := by
    cases hAi : A i with
    | true =>
      have ha1 : V.var i .a1 ∈ C := by simpa [seed, hAi] using hseed i
      let w : (HGraph hp lit).Walk (.var i .a1) .u' :=
        Walk.cons (adj_var i .a1 .a2 trivial)
          (Walk.cons (adj_var i .a2 .v1 trivial)
            (Walk.cons (adj_var i .v1 .v2 trivial)
              (Walk.cons (adj_var i .v2 .v3 trivial)
                (Walk.cons (adj_uv3 i).symm
                  (Walk.cons adj_uu' Walk.nil)))))
      have hge : w.length ≤ (HGraph hp lit).dist (.var i .a1) .u' := by
        have := dist_ge_of_lip potU' (potU'_lip hp lit) w.reachable
        simp only [potU', w, Walk.length_cons, Walk.length_nil] at this ⊢
        omega
      have hm := mem_hull_of_walk hC ha1 hu' w hge
      exact ⟨hm .u (by simp [w]), hm (.var i .v1) (by simp [w]),
        hm (.var i .v2) (by simp [w]), hm (.var i .v3) (by simp [w])⟩
    | false =>
      have hb1 : V.var i .b1 ∈ C := by simpa [seed, hAi] using hseed i
      let w : (HGraph hp lit).Walk (.var i .b1) .u' :=
        Walk.cons (adj_var i .b1 .b2 trivial)
          (Walk.cons (adj_var i .b2 .v1 trivial)
            (Walk.cons (adj_var i .v1 .v2 trivial)
              (Walk.cons (adj_var i .v2 .v3 trivial)
                (Walk.cons (adj_uv3 i).symm
                  (Walk.cons adj_uu' Walk.nil)))))
      have hge : w.length ≤ (HGraph hp lit).dist (.var i .b1) .u' := by
        have := dist_ge_of_lip potU' (potU'_lip hp lit) w.reachable
        simp only [potU', w, Walk.length_cons, Walk.length_nil] at this ⊢
        omega
      have hm := mem_hull_of_walk hC hb1 hu' w hge
      exact ⟨hm .u (by simp [w]), hm (.var i .v1) (by simp [w]),
        hm (.var i .v2) (by simp [w]), hm (.var i .v3) (by simp [w])⟩
  -- Step 2: every leaf `c_j` is in `C`.
  have hleaf (j : Fin (2 ^ p)) : leaf hp j ∈ C := by
    obtain ⟨s, hs⟩ := hA j
    let i := (lit j s).1
    cases hpol : (lit j s).2 with
    | true =>
      have hAi : A i = true := hs.trans hpol
      have ha1 : V.var i .a1 ∈ C := by simpa [seed, i, hAi] using hseed i
      have hpy : (HGraph hp lit).Adj (.var i .a5) (.y j s) := by
        have := adj_py j s; rwa [hpol, VarPart.pole] at this
      let w : (HGraph hp lit).Walk (.var i .a1) .u' :=
        Walk.cons (adj_var i .a1 .a3 trivial)
          (Walk.cons (adj_var i .a3 .a5 trivial)
            (Walk.cons hpy
              (Walk.cons (adj_cy j s).symm
                (Walk.cons (adj_uc j).symm
                  (Walk.cons adj_uu' Walk.nil)))))
      have hge : w.length ≤ (HGraph hp lit).dist (.var i .a1) .u' := by
        have := dist_ge_of_lip potU' (potU'_lip hp lit) w.reachable
        simp only [potU', w, Walk.length_cons, Walk.length_nil] at this ⊢
        omega
      exact mem_hull_of_walk hC ha1 hu' w hge (leaf hp j) (by simp [w])
    | false =>
      have hAi : A i = false := hs.trans hpol
      have hb1 : V.var i .b1 ∈ C := by simpa [seed, i, hAi] using hseed i
      have hpy : (HGraph hp lit).Adj (.var i .b5) (.y j s) := by
        have := adj_py j s; rwa [hpol, VarPart.pole] at this
      let w : (HGraph hp lit).Walk (.var i .b1) .u' :=
        Walk.cons (adj_var i .b1 .b3 trivial)
          (Walk.cons (adj_var i .b3 .b5 trivial)
            (Walk.cons hpy
              (Walk.cons (adj_cy j s).symm
                (Walk.cons (adj_uc j).symm
                  (Walk.cons adj_uu' Walk.nil)))))
      have hge : w.length ≤ (HGraph hp lit).dist (.var i .b1) .u' := by
        have := dist_ge_of_lip potU' (potU'_lip hp lit) w.reachable
        simp only [potU', w, Walk.length_cons, Walk.length_nil] at this ⊢
        omega
      exact mem_hull_of_walk hC hb1 hu' w hge (leaf hp j) (by simp [w])
  -- Step 3: climb the subdivided binary tree to get all tree vertices and `r`.
  have hclimb : ∀ (h : ℕ) (hh : h ≤ p),
      (∀ (h' : Fin p), h'.val < h → ∀ t : Fin (2 ^ p), V.tree h' t ∈ C) ∧
      (∀ (q : ℕ) (hq : q < 2 ^ (p - h)),
        if hlt : h < p then
          V.tree ⟨h, hlt⟩ ⟨q * 2 ^ h, by
            have hmul := Nat.mul_le_mul_right (2 ^ h) (Nat.succ_le_of_lt hq)
            rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hmul
            have hpow : 2 ^ (p - h) * 2 ^ h = 2 ^ p := by rw [← pow_add, Nat.sub_add_cancel hh]
            have hpos := Nat.two_pow_pos h; omega⟩ ∈ C
        else V.r ∈ C) := by
    intro h
    induction h with
    | zero =>
      intro _
      refine ⟨fun h' hh' => by omega, fun q hq => ?_⟩
      rw [dite_eq_left (by omega)]
      simpa [leaf] using hleaf ⟨q, by simpa using hq⟩
    | succ h ih =>
      intro hhp
      obtain ⟨ih_below, ih_nodes⟩ := ih (by omega)
      have hlt : h < p := by omega
      let hf : Fin p := ⟨h, hlt⟩
      have hstep_sib (q₀ : ℕ) (hq₀ : q₀ < 2 ^ (p - (h + 1))) :
          (∀ (b : ℕ) (hb : b < 2) (s : ℕ) (hs : s < 2 ^ h),
            V.tree hf ⟨(2 * q₀ + b) * 2 ^ h + s, by
              have h2p : 2 ^ (p - h) = 2 * 2 ^ (p - (h + 1)) := by
                have heq : p - h = (p - (h + 1)) + 1 := by omega
                rw [heq, pow_succ, mul_comm]
              have h1 : 2 * q₀ + b + 1 ≤ 2 ^ (p - h) := by omega
              have h2 := Nat.mul_le_mul_right (2 ^ h) h1
              rw [Nat.add_mul, one_mul] at h2
              have h3 : 2 ^ (p - h) * 2 ^ h = 2 ^ p := by
                rw [← pow_add, Nat.sub_add_cancel hlt.le]
              omega⟩ ∈ C) ∧
          (if hlt' : h + 1 < p then
            V.tree ⟨h + 1, hlt'⟩ ⟨q₀ * 2 ^ (h + 1), by
              have h1 := Nat.mul_le_mul_right (2 ^ (h + 1)) (Nat.succ_le_of_lt hq₀)
              rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at h1
              have h2 : 2 ^ (p - (h + 1)) * 2 ^ (h + 1) = 2 ^ p := by
                rw [← pow_add, Nat.sub_add_cancel hhp]
              have hpos := Nat.two_pow_pos (h + 1); omega⟩ ∈ C
          else V.r ∈ C) := by
        have h2pow : 2 ^ (p - h) = 2 * 2 ^ (p - (h + 1)) := by
          have heq : p - h = (p - (h + 1)) + 1 := by omega
          rw [heq, pow_succ, mul_comm]
        have h3 : 2 ^ (p - h) * 2 ^ h = 2 ^ p := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
        have hq0_lt : 2 * q₀ < 2 ^ (p - h) := by omega
        have hq1_lt : 2 * q₀ + 1 < 2 ^ (p - h) := by omega
        have hq0_le : (2 * q₀ + 1) * 2 ^ h ≤ 2 ^ p := by
          rw [← h3]; exact Nat.mul_le_mul_right _ (by omega)
        have hq1_le : (2 * q₀ + 1 + 1) * 2 ^ h ≤ 2 ^ p := by
          rw [← h3]; exact Nat.mul_le_mul_right _ (by omega)
        have hpos := Nat.two_pow_pos h
        obtain ⟨w0, hlen0, hmem0⟩ := treeUpWalk hp lit hf (2 * q₀) hq0_le 0 hpos
        obtain ⟨w1, hlen1, hmem1⟩ := treeUpWalk hp lit hf (2 * q₀ + 1) hq1_le 0 hpos
        have hpar_eq :
            treeParent (N := N) hf ⟨2 * q₀ * 2 ^ h + (2 ^ h - 1), by
              rw [Nat.add_mul, one_mul] at hq0_le; omega⟩ =
            treeParent (N := N) hf ⟨(2 * q₀ + 1) * 2 ^ h + (2 ^ h - 1), by
              rw [Nat.add_mul, one_mul] at hq1_le; omega⟩ := by
          unfold treeParent
          have hm0 : (2 * q₀ * 2 ^ h + (2 ^ h - 1)) % 2 ^ h = 2 ^ h - 1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hm1 : ((2 * q₀ + 1) * 2 ^ h + (2 ^ h - 1)) % 2 ^ h = 2 ^ h - 1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          have hn0 : ¬ (2 * q₀ * 2 ^ h + (2 ^ h - 1)) % 2 ^ h + 1 < 2 ^ h := by rw [hm0]; omega
          have hn1 : ¬ ((2 * q₀ + 1) * 2 ^ h + (2 ^ h - 1)) % 2 ^ h + 1 < 2 ^ h := by
            rw [hm1]; omega
          simp only [hf, hn0, hn1, dite_false]
          by_cases hlt' : h + 1 < p
          · simp only [hlt', dite_true]
            congr 1; ext; dsimp only
            have hpow2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, mul_comm]
            have hmul0 : 2 * q₀ * 2 ^ h = q₀ * (2 * 2 ^ h) := by ring
            have hd0 : (2 * q₀ * 2 ^ h + (2 ^ h - 1)) / 2 ^ (h + 1) = q₀ := by
              rw [hpow2, hmul0]
              exact Nat.div_eq_of_lt_le (by omega)
                (by rw [Nat.add_mul, one_mul]; omega)
            have hd1 : ((2 * q₀ + 1) * 2 ^ h + (2 ^ h - 1)) / 2 ^ (h + 1) = q₀ := by
              rw [hpow2, Nat.add_mul, one_mul, hmul0]
              exact Nat.div_eq_of_lt_le (by omega)
                (by rw [Nat.add_mul, one_mul]; omega)
            rw [hd0, hd1]
          · simp only [hlt', dite_false]
        let w : (HGraph hp lit).Walk
            (.tree hf ⟨2 * q₀ * 2 ^ h + 0, by rw [Nat.add_mul, one_mul] at hq0_le; omega⟩)
            (.tree hf ⟨(2 * q₀ + 1) * 2 ^ h + 0, by rw [Nat.add_mul, one_mul] at hq1_le; omega⟩) :=
          w0.append ((w1.copy rfl hpar_eq.symm).reverse)
        have hlen : w.length = 2 ^ (h + 1) := by
          simp only [w, Walk.length_append, Walk.length_reverse, Walk.length_copy, hlen0, hlen1,
            Nat.sub_zero, pow_succ, mul_two]
          rfl
        have hv0 :
            V.tree hf ⟨2 * q₀ * 2 ^ h + 0, by rw [Nat.add_mul, one_mul] at hq0_le; omega⟩ ∈ C := by
          have := ih_nodes (2 * q₀) hq0_lt
          rw [dite_eq_left hlt] at this
          simpa using this
        have hv1 :
            V.tree hf ⟨(2 * q₀ + 1) * 2 ^ h + 0, by
              rw [Nat.add_mul, one_mul] at hq1_le; omega⟩ ∈ C := by
          have := ih_nodes (2 * q₀ + 1) hq1_lt
          rw [dite_eq_left hlt] at this
          simpa using this
        have hge : w.length ≤ (HGraph hp lit).dist
            (.tree hf ⟨2 * q₀ * 2 ^ h + 0, by rw [Nat.add_mul, one_mul] at hq0_le; omega⟩)
            (.tree hf ⟨(2 * q₀ + 1) * 2 ^ h + 0, by
              rw [Nat.add_mul, one_mul] at hq1_le; omega⟩) := by
          have hlip := dist_ge_of_lip (potSib hf q₀) (potSib_lip hp lit hf q₀) w.reverse.reachable
          rw [dist_comm] at hlip
          have hdiv0 : (2 * q₀ * 2 ^ h + 0) / 2 ^ h = 2 * q₀ := by
            rw [add_zero, Nat.mul_div_cancel _ hpos]
          have hdiv1 : ((2 * q₀ + 1) * 2 ^ h + 0) / 2 ^ h = 2 * q₀ + 1 := by
            rw [add_zero, Nat.mul_div_cancel _ hpos]
          have hm0 : (2 * q₀ * 2 ^ h + 0) % 2 ^ h = 0 := by simp
          have hm1 : ((2 * q₀ + 1) * 2 ^ h + 0) % 2 ^ h = 0 := by simp
          have hp0 : potSib (N := N) hf q₀
              (.tree hf ⟨2 * q₀ * 2 ^ h + 0, by
                rw [Nat.add_mul, one_mul] at hq0_le; omega⟩) = 0 := by
            simp [potSib, hf]
          have hp1 : potSib (N := N) hf q₀
              (.tree hf ⟨(2 * q₀ + 1) * 2 ^ h + 0, by rw [Nat.add_mul, one_mul] at hq1_le; omega⟩) =
              2 ^ (h + 1) := by
            simp [potSib, hf]
          rw [hp0, hp1] at hlip
          omega
        have hmem := mem_hull_of_walk hC hv0 hv1 w hge
        refine ⟨fun b hb s hs => ?_, ?_⟩
        · interval_cases b
          · exact hmem _ ((Walk.mem_support_append_iff _ _).mpr
              (Or.inl (hmem0 s (Nat.zero_le _) hs)))
          · refine hmem _ (Walk.mem_support_append_iff _ _ |>.mpr (Or.inr ?_))
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy]
            exact hmem1 s (Nat.zero_le _) hs
        · have hparC : treeParent (N := N) hf ⟨2 * q₀ * 2 ^ h + (2 ^ h - 1), _⟩ ∈ C :=
            hmem _ (Walk.mem_support_append_iff _ _ |>.mpr (Or.inl w0.end_mem_support))
          unfold treeParent at hparC
          have hm0 : (2 * q₀ * 2 ^ h + (2 ^ h - 1)) % 2 ^ h = 2 ^ h - 1 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [dite_eq_right (by dsimp only [hf]; rw [hm0]; omega)] at hparC
          by_cases hlt' : h + 1 < p
          · rw [dite_eq_left hlt'] at hparC ⊢
            have hpow2 : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [pow_succ, mul_comm]
            have hmul0 : 2 * q₀ * 2 ^ h = q₀ * (2 * 2 ^ h) := by ring
            have hd0 : (2 * q₀ * 2 ^ h + (2 ^ h - 1)) / 2 ^ (h + 1) = q₀ := by
              rw [hpow2, hmul0]
              exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul, one_mul]; omega)
            convert hparC using 3
            dsimp only [hf]; rw [hd0]
          · rw [dite_eq_right hlt'] at hparC ⊢
            exact hparC
      refine ⟨fun h' hh' t => ?_, fun q hq => (hstep_sib q hq).2⟩
      by_cases h'eq : h'.val = h
      · have hpos := Nat.two_pow_pos h
        let q₀ := t.val / 2 ^ (h + 1)
        let b := (t.val / 2 ^ h) % 2
        let s := t.val % 2 ^ h
        have hq₀ : q₀ < 2 ^ (p - (h + 1)) := by
          have hpow : 2 ^ (p - (h + 1)) * 2 ^ (h + 1) = 2 ^ p := by
            rw [← pow_add, Nat.sub_add_cancel hhp]
          have hlt' : t.val < 2 ^ (p - (h + 1)) * 2 ^ (h + 1) := by rw [hpow]; exact t.isLt
          exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have ht_eq : (2 * q₀ + b) * 2 ^ h + s = t.val := by
          have h1 : 2 * q₀ + b = t.val / 2 ^ h := by
            dsimp only [q₀, b]
            rw [pow_succ, ← Nat.div_div_eq_div_mul]
            exact Nat.div_add_mod (t.val / 2 ^ h) 2
          rw [h1, mul_comm]
          exact Nat.div_add_mod t.val (2 ^ h)
        have hmem := (hstep_sib q₀ hq₀).1 b (Nat.mod_lt _ (by decide)) s (Nat.mod_lt _ hpos)
        convert hmem using 1
        congr 1
        · exact Fin.ext h'eq
        · exact Fin.ext ht_eq.symm
      · exact ih_below h' (by omega) t
  have htree (h : Fin p) (t : Fin (2 ^ p)) : V.tree h t ∈ C := (hclimb p le_rfl).1 h h.isLt t
  have hr : V.r ∈ C := by
    have := (hclimb p le_rfl).2 0 (by simp)
    rw [dite_eq_right (by omega)] at this
    exact this
  -- Step 4: from `r` to `v2` (length `2^p`), pull in `pathD`, `a5/b5`, `a3/b3`, `a4/b4`.
  have hstep4 (i : Fin N) (pos : Bool) :
      (∀ k : Fin (2 ^ p - 4), V.pathD i pos k ∈ C) ∧
      V.var i (VarPart.pole pos) ∈ C ∧
      V.var i (if pos then .a3 else .b3) ∈ C ∧
      V.var i (if pos then .a4 else .b4) ∈ C := by
    have hv2 : V.var i .v2 ∈ C := (hstep1 i).2.2.1
    cases pos with
    | true =>
      obtain ⟨wD, hlenD, hmemD⟩ := pathDWalk hp lit i true ⟨0, by omega⟩
      let w : (HGraph hp lit).Walk (.var i .v2) .r :=
        Walk.cons (adj_var i .v2 .a4 trivial)
          (Walk.cons (adj_var i .a4 .a3 trivial)
            (Walk.cons (adj_var i .a3 .a5 trivial)
              (Walk.cons (adj_pD i true) wD)))
      have hlen : w.length = 2 ^ p := by
        have h4 : w.length = wD.length + 4 := rfl
        rw [h4, hlenD]; dsimp only; omega
      have hge : w.length ≤ (HGraph hp lit).dist (.var i .v2) .r := by
        have := dist_ge_of_lip potR (potR_lip hp lit) w.reachable
        simp only [potR] at this
        omega
      have hm := mem_hull_of_walk hC hv2 hr w hge
      refine ⟨fun k => hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemD k (Nat.zero_le _)))))),
        hm _ (by simp [w, VarPart.pole]), hm _ (by simp [w]), hm _ (by simp [w])⟩
    | false =>
      obtain ⟨wD, hlenD, hmemD⟩ := pathDWalk hp lit i false ⟨0, by omega⟩
      let w : (HGraph hp lit).Walk (.var i .v2) .r :=
        Walk.cons (adj_var i .v2 .b4 trivial)
          (Walk.cons (adj_var i .b4 .b3 trivial)
            (Walk.cons (adj_var i .b3 .b5 trivial)
              (Walk.cons (adj_pD i false) wD)))
      have hlen : w.length = 2 ^ p := by
        have h4 : w.length = wD.length + 4 := rfl
        rw [h4, hlenD]; dsimp only; omega
      have hge : w.length ≤ (HGraph hp lit).dist (.var i .v2) .r := by
        have := dist_ge_of_lip potR (potR_lip hp lit) w.reachable
        simp only [potR] at this
        omega
      have hm := mem_hull_of_walk hC hv2 hr w hge
      refine ⟨fun k => hm _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemD k (Nat.zero_le _)))))),
        hm _ (by simp [w, VarPart.pole]), hm _ (by simp [w]), hm _ (by simp [w])⟩
  -- Step 5: `a1, a2, b1, b2` via length-3 shortest paths between `a3/b3` and `v1`.
  have hdist3_bip {x y : V N p} (hcol : vColor x ≠ vColor y)
      (hnadj : ¬ (HGraph hp lit).Adj x y) (w : (HGraph hp lit).Walk x y) :
      3 ≤ w.length := by
    cases w with
    | nil => exact (hcol rfl).elim
    | @cons _ b _ h1 w1 =>
      cases w1 with
      | nil => exact (hnadj h1).elim
      | @cons _ c _ h2 w2 =>
        cases w2 with
        | nil =>
          have c1 := hGraph_color hp lit h1
          have c2 := hGraph_color hp lit h2
          cases hx : vColor x <;> cases hb : vColor b <;> cases hy : vColor y <;> simp_all
        | cons _ _ => simp [Walk.length_cons]
  have hstep5 (i : Fin N) :
      V.var i .a1 ∈ C ∧ V.var i .a2 ∈ C ∧ V.var i .b1 ∈ C ∧ V.var i .b2 ∈ C := by
    have hv1 : V.var i .v1 ∈ C := (hstep1 i).2.1
    have ha3 : V.var i .a3 ∈ C := (hstep4 i true).2.2.1
    have hb3 : V.var i .b3 ∈ C := (hstep4 i false).2.2.1
    have hna : ¬ (HGraph hp lit).Adj (.var i .a3) (.var i .v1) := by
      intro h
      rcases h.2 with h | h
      · rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ |
          ⟨_, _, _, h1, h2, hadj⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ |
          ⟨_, _, _, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _⟩ | ⟨j, s, h1, _⟩
        all_goals try cases h1
        all_goals try cases h2
        · simp [VarPart.adj] at hadj
        · cases ‹Bool› <;> simp [VarPart.pole] at h1
        · cases hpol : (lit j s).2 <;> simp [VarPart.pole, hpol] at h1
      · rcases h with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ |
          ⟨_, _, _, h1, h2, hadj⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ |
          ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩
        all_goals try cases h2
        · unfold treeParent at h2; split_ifs at h2
        · cases h1; simp [VarPart.adj] at hadj
    have hnb : ¬ (HGraph hp lit).Adj (.var i .b3) (.var i .v1) := by
      intro h
      rcases h.2 with h | h
      · rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ |
          ⟨_, _, _, h1, h2, hadj⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ |
          ⟨_, _, _, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _⟩ | ⟨j, s, h1, _⟩
        all_goals try cases h1
        all_goals try cases h2
        · simp [VarPart.adj] at hadj
        · cases ‹Bool› <;> simp [VarPart.pole] at h1
        · cases hpol : (lit j s).2 <;> simp [VarPart.pole, hpol] at h1
      · rcases h with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ |
          ⟨_, _, _, h1, h2, hadj⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ |
          ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩
        all_goals try cases h2
        · unfold treeParent at h2; split_ifs at h2
        · cases h1; simp [VarPart.adj] at hadj
    let wa : (HGraph hp lit).Walk (.var i .a3) (.var i .v1) :=
      Walk.cons (adj_var i .a3 .a1 trivial)
        (Walk.cons (adj_var i .a1 .a2 trivial)
          (Walk.cons (adj_var i .a2 .v1 trivial) Walk.nil))
    let wb : (HGraph hp lit).Walk (.var i .b3) (.var i .v1) :=
      Walk.cons (adj_var i .b3 .b1 trivial)
        (Walk.cons (adj_var i .b1 .b2 trivial)
          (Walk.cons (adj_var i .b2 .v1 trivial) Walk.nil))
    have hga : wa.length ≤ (HGraph hp lit).dist (.var i .a3) (.var i .v1) := by
      obtain ⟨q, hq⟩ := wa.reachable.exists_walk_length_eq_dist
      have := hdist3_bip (by simp [vColor]) hna q
      simp [wa] at hq ⊢; omega
    have hgb : wb.length ≤ (HGraph hp lit).dist (.var i .b3) (.var i .v1) := by
      obtain ⟨q, hq⟩ := wb.reachable.exists_walk_length_eq_dist
      have := hdist3_bip (by simp [vColor]) hnb q
      simp [wb] at hq ⊢; omega
    have hma := mem_hull_of_walk hC ha3 hv1 wa hga
    have hmb := mem_hull_of_walk hC hb3 hv1 wb hgb
    exact ⟨hma _ (by simp [wa]), hma _ (by simp [wa]), hmb _ (by simp [wb]), hmb _ (by simp [wb])⟩
  -- Step 6: every `y j s` is on a length-2 shortest path between `leaf j` and its pole.
  have hy_mem (j : Fin (2 ^ p)) (s : Fin 3) : V.y j s ∈ C := by
    let w : (HGraph hp lit).Walk (leaf hp j) (.var (lit j s).1 (VarPart.pole (lit j s).2)) :=
      Walk.cons (adj_cy j s) (Walk.cons (adj_py j s).symm Walk.nil)
    have hge : w.length ≤
        (HGraph hp lit).dist (leaf hp j) (.var (lit j s).1 (VarPart.pole (lit j s).2)) := by
      obtain ⟨q, hq⟩ := w.reachable.exists_walk_length_eq_dist
      cases q with
      | @cons _ b _ h1 q1 =>
        cases q1 with
        | nil =>
          exfalso
          have hc := hGraph_color hp lit h1
          clear w hq
          cases hpol : (lit j s).2 <;>
            simp [vColor, leaf, treeDepth, VarPart.pole, Nat.mod_one, hpol] at hc
        | cons _ _ => simp [w, Walk.length_cons] at hq ⊢; omega
    exact mem_hull_of_walk hC (hleaf j) (hstep4 (lit j s).1 (lit j s).2).2.1 w hge
      (.y j s) (by simp [w])
  -- Conclude `C = Set.univ`.
  apply Set.eq_univ_of_forall
  intro x
  cases x with
  | u =>
    by_cases hN : 0 < N
    · exact (hstep1 ⟨0, hN⟩).1
    · have hN0 : N = 0 := by omega
      subst hN0
      exact Fin.elim0 (lit ⟨0, by omega⟩ 0).1
  | u' => exact hu'
  | r => exact hr
  | tree h t => exact htree h t
  | var i part =>
    cases part
    · exact (hstep5 i).1
    · exact (hstep5 i).2.1
    · exact (hstep4 i true).2.2.1
    · exact (hstep4 i true).2.2.2
    · exact (hstep4 i true).2.1
    · exact (hstep5 i).2.2.1
    · exact (hstep5 i).2.2.2
    · exact (hstep4 i false).2.2.1
    · exact (hstep4 i false).2.2.2
    · exact (hstep4 i false).2.1
    · exact (hstep1 i).2.1
    · exact (hstep1 i).2.2.1
    · exact (hstep1 i).2.2.2
  | pathD i pos k => exact (hstep4 i pos).1 k
  | y j s => exact hy_mem j s

-- ### Converse direction: a hull set of size `≤ N + 1` forces satisfiability

private def WSet {N p : ℕ} (i : Fin N) : Set (V N p) :=
  {V.var i .a1, V.var i .a2, V.var i .v1, V.var i .b1, V.var i .b2}

private theorem adj_u'_eq {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) {x : V N p}
    (h : (HGraph hp lit).Adj .u' x) : x = .u := by
  rcases h.2 with h | h
  · rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, h1, _⟩ |
      ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
    all_goals cases h1
  · rcases h with ⟨h1, _⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨_, _, h2⟩ |
      ⟨_, _, _, h2⟩ | ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩
    · exact h1
    all_goals first | cases h2 | (unfold treeParent at h2; split_ifs at h2)

private theorem u'_mem_hull {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) {S : Finset (V N p)}
    (hS : ∀ C : Set (V N p), ↑S ⊆ C → IsGeodeticallyConvex (HGraph hp lit) C → C = Set.univ) :
    V.u' ∈ S := by
  by_contra hu'
  have hconv : IsGeodeticallyConvex (HGraph hp lit) ({V.u'}ᶜ : Set (V N p)) := by
    apply convex_compl_of_excursion
    intro x y q hx hy hqp hz hall
    obtain ⟨w, hw, hwU⟩ := hz
    have hw_eq : w = .u' := hwU
    subst hw_eq
    cases q with
    | nil =>
      simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
      exact (hx hw.symm).elim
    | @cons x a y h1 q1 =>
      cases q1 with
      | nil =>
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hw
        rcases hw with rfl | rfl
        · exact (hx rfl).elim
        · exact (hy rfl).elim
      | @cons a b y h2 q2 =>
        have haU : a = .u' := by
          have ha_ne_x : a ≠ x := h1.ne.symm
          by_cases hay : a = y
          · subst hay
            have hnd := hqp.support_nodup
            simp only [Walk.support_cons, List.nodup_cons] at hnd
            exact (hnd.2.1 (Walk.end_mem_support q2)).elim
          · exact hall a (by simp) ha_ne_x hay
        subst haU
        have hx_u : x = .u := adj_u'_eq hp lit h1.symm
        have hb_u : b = .u := adj_u'_eq hp lit h2
        subst hx_u; subst hb_u
        have hnd := hqp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact (hnd.1 (List.mem_cons_of_mem _ q2.start_mem_support)).elim
  have hsub : (S : Set (V N p)) ⊆ {V.u'}ᶜ := by
    intro v hv hvu
    exact hu' (hvu ▸ hv)
  have huniv := hS _ hsub hconv
  have : V.u' ∈ ({V.u'}ᶜ : Set (V N p)) := by rw [huniv]; trivial
  exact this rfl

private theorem adj_of_mem_WSet {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) {i : Fin N} {a b : V N p}
    (ha : a ∈ WSet i) (h : (HGraph hp lit).Adj a b) :
    (a = .var i .a1 ∧ (b = .var i .a2 ∨ b = .var i .a3)) ∨
    (a = .var i .a2 ∧ (b = .var i .a1 ∨ b = .var i .v1)) ∨
    (a = .var i .v1 ∧ (b = .var i .a2 ∨ b = .var i .b2 ∨ b = .var i .v2)) ∨
    (a = .var i .b2 ∧ (b = .var i .v1 ∨ b = .var i .b1)) ∨
    (a = .var i .b1 ∧ (b = .var i .b2 ∨ b = .var i .b3)) := by
  have hW : a = .var i .a1 ∨ a = .var i .a2 ∨ a = .var i .v1 ∨
      a = .var i .b1 ∨ a = .var i .b2 := by simpa [WSet] using ha
  have hpart (p1 : VarPart) (hp1 : p1 = .a1 ∨ p1 = .a2 ∨ p1 = .v1 ∨ p1 = .b1 ∨ p1 = .b2)
      (hadj : (HGraph hp lit).Adj (.var i p1) b) :
      ∃ p2, b = .var i p2 ∧ p1.adj p2 := by
    rcases hadj.2 with h | h
    · rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ |
        ⟨i', q1, q2, h1, h2, hq⟩ | ⟨_, h1, _⟩ | ⟨i', pos, h1, _⟩ |
        ⟨_, _, _, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, _, h1, _⟩ | ⟨j, s, h1, _⟩
      all_goals cases h1
      · exact ⟨q2, h2, hq⟩
      · cases pos <;> simp [VarPart.pole] at hp1
      · cases hpol : (lit j s).2 <;> simp [VarPart.pole, hpol] at hp1
    · rcases h with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ |
        ⟨i', q1, q2, h1, h2, hq⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ |
        ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩
      all_goals try cases h2
      · unfold treeParent at h2; split_ifs at h2
      · exact ⟨q1, h1, VarPart.adj_symm hq⟩
      · rcases hp1 with h | h | h | h | h <;> cases h
  rcases hW with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨p2, rfl, hq⟩ := hpart .a1 (Or.inl rfl) h
    left; exact ⟨rfl, by cases p2 <;> simp [VarPart.adj] at hq ⊢⟩
  · obtain ⟨p2, rfl, hq⟩ := hpart .a2 (Or.inr (Or.inl rfl)) h
    right; left; exact ⟨rfl, by cases p2 <;> simp [VarPart.adj] at hq ⊢⟩
  · obtain ⟨p2, rfl, hq⟩ := hpart .v1 (Or.inr (Or.inr (Or.inl rfl))) h
    right; right; left; exact ⟨rfl, by cases p2 <;> simp [VarPart.adj] at hq ⊢⟩
  · obtain ⟨p2, rfl, hq⟩ := hpart .b1 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h
    right; right; right; right; exact ⟨rfl, by cases p2 <;> simp [VarPart.adj] at hq ⊢⟩
  · obtain ⟨p2, rfl, hq⟩ := hpart .b2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) h
    right; right; right; left; exact ⟨rfl, by cases p2 <;> simp [VarPart.adj] at hq ⊢⟩

private theorem wSet_reach {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (i : Fin N) {v0 y : V N p}
    (r : (HGraph hp lit).Walk v0 y) (hy : y ∉ WSet i) (hu : v0 ∈ WSet i)
    (hrp : r.IsPath) (hrin : ∀ z ∈ r.support, z ≠ y → z ∈ WSet i) :
    (y = .var i .a3 ∨ y = .var i .v2 ∨ y = .var i .b3) ∧
    (v0 = .var i .a1 →
      (y = .var i .a3 ∧ 1 ≤ r.length) ∨
      (y = .var i .v2 ∧ 3 ≤ r.length) ∨
      (y = .var i .b3 ∧ 5 ≤ r.length)) ∧
    (v0 = .var i .a2 →
      (y = .var i .a3 ∧ 2 ≤ r.length) ∨
      (y = .var i .v2 ∧ 2 ≤ r.length) ∨
      (y = .var i .b3 ∧ 4 ≤ r.length)) ∧
    (v0 = .var i .v1 →
      (y = .var i .a3 ∧ 3 ≤ r.length) ∨
      (y = .var i .v2 ∧ 1 ≤ r.length) ∨
      (y = .var i .b3 ∧ 3 ≤ r.length)) ∧
    (v0 = .var i .b2 →
      (y = .var i .a3 ∧ 4 ≤ r.length) ∨
      (y = .var i .v2 ∧ 2 ≤ r.length) ∨
      (y = .var i .b3 ∧ 2 ≤ r.length)) ∧
    (v0 = .var i .b1 →
      (y = .var i .a3 ∧ 5 ≤ r.length) ∨
      (y = .var i .v2 ∧ 3 ≤ r.length) ∨
      (y = .var i .b3 ∧ 1 ≤ r.length)) := by
  induction r with
  | nil => exact (hy hu).elim
  | @cons v0 b y hub r' ih =>
    have hnb := adj_of_mem_WSet hp lit hu hub
    by_cases hby : b = y
    · subst hby
      rcases hnb with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exfalso; exact hy (by simp [WSet])
      · exact ⟨Or.inl rfl, (fun _ => Or.inl ⟨rfl, by simp⟩),
          (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h)⟩
      · exfalso; exact hy (by simp [WSet])
      · exfalso; exact hy (by simp [WSet])
      · exfalso; exact hy (by simp [WSet])
      · exfalso; exact hy (by simp [WSet])
      · exact ⟨Or.inr (Or.inl rfl), (fun h => by cases h), (fun h => by cases h),
          (fun _ => Or.inr (Or.inl ⟨rfl, by simp⟩)), (fun h => by cases h),
          (fun h => by cases h)⟩
      · exfalso; exact hy (by simp [WSet])
      · exfalso; exact hy (by simp [WSet])
      · exfalso; exact hy (by simp [WSet])
      · exact ⟨Or.inr (Or.inr rfl), (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h),
          (fun _ => Or.inr (Or.inr ⟨rfl, by simp⟩))⟩
    · have hbW : b ∈ WSet i := hrin b (by simp) hby
      have ⟨hy3, ha1, ha2, hv1, hb2, hb1⟩ :=
        ih hy hbW hrp.of_cons (fun z hz hzy => hrin z (by simp [hz]) hzy)
      have hlen_c : (Walk.cons hub r').length = r'.length + 1 := Walk.length_cons _ _
      rcases hnb with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
        ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
      · refine ⟨hy3, (fun _ => ?_), (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
        rcases ha2 rfl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · left; exact ⟨rfl, by omega⟩
        · right; left; exact ⟨rfl, by omega⟩
        · right; right; exact ⟨rfl, by omega⟩
      · exfalso; exact (by simp [WSet] : ¬ (V.var i .a3 : V N p) ∈ WSet i) hbW
      · refine ⟨hy3, (fun h => by cases h), (fun _ => ?_), (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
        rcases ha1 rfl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · left; exact ⟨rfl, by omega⟩
        · right; left; exact ⟨rfl, by omega⟩
        · right; right; exact ⟨rfl, by omega⟩
      · refine ⟨hy3, (fun h => by cases h), (fun _ => ?_), (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h)⟩
        rcases hv1 rfl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · left; exact ⟨rfl, by omega⟩
        · right; left; exact ⟨rfl, by omega⟩
        · right; right; exact ⟨rfl, by omega⟩
      · refine ⟨hy3, (fun h => by cases h), (fun h => by cases h), (fun _ => ?_),
          (fun h => by cases h), (fun h => by cases h)⟩
        rcases ha2 rfl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · left; exact ⟨rfl, by omega⟩
        · right; left; exact ⟨rfl, by omega⟩
        · right; right; exact ⟨rfl, by omega⟩
      · refine ⟨hy3, (fun h => by cases h), (fun h => by cases h), (fun _ => ?_),
          (fun h => by cases h), (fun h => by cases h)⟩
        rcases hb2 rfl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · left; exact ⟨rfl, by omega⟩
        · right; left; exact ⟨rfl, by omega⟩
        · right; right; exact ⟨rfl, by omega⟩
      · exfalso; exact (by simp [WSet] : ¬ (V.var i .v2 : V N p) ∈ WSet i) hbW
      · refine ⟨hy3, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
          (fun _ => ?_), (fun h => by cases h)⟩
        rcases hv1 rfl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · left; exact ⟨rfl, by omega⟩
        · right; left; exact ⟨rfl, by omega⟩
        · right; right; exact ⟨rfl, by omega⟩
      · refine ⟨hy3, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
          (fun _ => ?_), (fun h => by cases h)⟩
        rcases hb1 rfl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · left; exact ⟨rfl, by omega⟩
        · right; left; exact ⟨rfl, by omega⟩
        · right; right; exact ⟨rfl, by omega⟩
      · refine ⟨hy3, (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), (fun _ => ?_)⟩
        rcases hb2 rfl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · left; exact ⟨rfl, by omega⟩
        · right; left; exact ⟨rfl, by omega⟩
        · right; right; exact ⟨rfl, by omega⟩
      · exfalso; exact (by simp [WSet] : ¬ (V.var i .b3 : V N p) ∈ WSet i) hbW

private theorem wSet_excursion_len {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (i : Fin N) {x y : V N p}
    (q : (HGraph hp lit).Walk x y) (hx : x ∉ WSet i) (hy : y ∉ WSet i)
    (hqp : q.IsPath) (hz : ∃ z ∈ q.support, z ∈ WSet i)
    (hall : ∀ z ∈ q.support, z ≠ x → z ≠ y → z ∈ WSet i) :
    (HGraph hp lit).dist x y < q.length := by
  have adj_var (p1 p2 : VarPart) (h : p1.adj p2) :
      (HGraph hp lit).Adj (.var i p1) (.var i p2) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p1, p2, rfl, rfl, h⟩))))
  cases q with
  | nil =>
    obtain ⟨z, hz, hzW⟩ := hz
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact (hx (hz ▸ hzW)).elim
  | @cons x a y hxa q1 =>
    have hnd := hqp.support_nodup
    have hxy : x ≠ y := by
      intro he; subst he
      cases q1 with
      | nil => exact hxa.ne rfl
      | cons _ _ =>
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_cons_of_mem _ (Walk.end_mem_support _))
    have haW : a ∈ WSet i := by
      by_cases hay : a = y
      · subst hay
        obtain ⟨z, hz, hzW⟩ := hz
        cases q1 with
        | nil =>
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz
          rcases hz with rfl | rfl
          · exact (hx hzW).elim
          · exact (hy hzW).elim
        | cons _ _ =>
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact (hnd.2.1 (Walk.end_mem_support _)).elim
      · exact hall a (by simp) hxa.ne.symm hay
    have hq1_path : q1.IsPath := hqp.of_cons
    have hq1_in : ∀ z ∈ q1.support, z ≠ y → z ∈ WSet i := fun z hz hzy =>
      hall z (by simp [hz]) (fun hzx => by
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hzx ▸ hz)) hzy
    have hnbx := adj_of_mem_WSet hp lit haW hxa.symm
    obtain ⟨_, ha1, _, hv1, _, hb1⟩ := wSet_reach hp lit i q1 hy haW hq1_path hq1_in
    have hlen_c : (Walk.cons hxa q1).length = q1.length + 1 := Walk.length_cons _ _
    have hda3v2 : (HGraph hp lit).dist (.var i .a3) (.var i .v2) ≤ 2 :=
      (HGraph hp lit).dist_le (Walk.cons (adj_var .a3 .a4 trivial)
        (Walk.cons (adj_var .a4 .v2 trivial) Walk.nil))
    have hdb3v2 : (HGraph hp lit).dist (.var i .b3) (.var i .v2) ≤ 2 :=
      (HGraph hp lit).dist_le (Walk.cons (adj_var .b3 .b4 trivial)
        (Walk.cons (adj_var .b4 .v2 trivial) Walk.nil))
    have hda3b3 : (HGraph hp lit).dist (.var i .a3) (.var i .b3) ≤ 4 :=
      (HGraph hp lit).dist_le (Walk.cons (adj_var .a3 .a4 trivial)
        (Walk.cons (adj_var .a4 .v2 trivial)
          (Walk.cons (adj_var .v2 .b4 trivial)
            (Walk.cons (adj_var .b4 .b3 trivial) Walk.nil))))
    rcases hnbx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ |
      ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exfalso; exact hx (by simp [WSet])
    · rcases ha1 rfl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact (hxy rfl).elim
      · omega
      · omega
    · exfalso; exact hx (by simp [WSet])
    · exfalso; exact hx (by simp [WSet])
    · exfalso; exact hx (by simp [WSet])
    · exfalso; exact hx (by simp [WSet])
    · rcases hv1 rfl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [dist_comm]; omega
      · exact (hxy rfl).elim
      · rw [dist_comm]; omega
    · exfalso; exact hx (by simp [WSet])
    · exfalso; exact hx (by simp [WSet])
    · exfalso; exact hx (by simp [WSet])
    · rcases hb1 rfl with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · rw [dist_comm]; omega
      · omega
      · exact (hxy rfl).elim

private theorem wSet_inter_hull {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) {S : Finset (V N p)}
    (hS : ∀ C : Set (V N p), ↑S ⊆ C → IsGeodeticallyConvex (HGraph hp lit) C → C = Set.univ)
    (i : Fin N) : ∃ w ∈ S, w ∈ WSet i := by
  by_contra hnone
  push Not at hnone
  have hconv : IsGeodeticallyConvex (HGraph hp lit) (WSet i)ᶜ :=
    convex_compl_of_excursion fun _ _ q hx hy hqp hz hall =>
      wSet_excursion_len hp lit i q hx hy hqp hz hall
  have hsub : (S : Set (V N p)) ⊆ (WSet i)ᶜ := fun v hv => hnone v hv
  have huniv := hS _ hsub hconv
  have : (V.var i .a1 : V N p) ∈ (WSet (p := p) i)ᶜ := by rw [huniv]; trivial
  exact this (by simp [WSet])

-- The blocking set `U` when `A : Fin N → Bool` leaves at least one clause unsatisfied.
private def inU' {N p : ℕ} (unsat : Fin (2 ^ p) → Prop) : V N p → Prop
  | .r => ∃ j, unsat j
  | .tree h t =>
      if t.val % 2 ^ h.val = 0 then
        ∃ j : Fin (2 ^ p), unsat j ∧ j.val / 2 ^ h.val = t.val / 2 ^ h.val
      else
        ∃ j : Fin (2 ^ p), unsat j ∧ j.val / 2 ^ (h.val + 1) = t.val / 2 ^ (h.val + 1)
  | _ => False

private def inZ {N p : ℕ} (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool)
    (A : Fin N → Bool) (i : Fin N) : V N p → Prop
  | .var i' part =>
      i' = i ∧
        if A i then part = .b1 ∨ part = .b2 ∨ part = .b3 ∨ part = .b4 ∨ part = .b5
        else part = .a1 ∨ part = .a2 ∨ part = .a3 ∨ part = .a4 ∨ part = .a5
  | .y j s => (lit j s).1 = i ∧ (lit j s).2 = !(A i)
  | _ => False

private def inU {N p : ℕ} (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool)
    (A : Fin N → Bool) : V N p → Prop :=
  let unsat : Fin (2 ^ p) → Prop := fun j => ∀ s : Fin 3, A (lit j s).1 ≠ (lit j s).2
  fun v => inU' unsat v ∨ (∃ i pos k, v = .pathD i pos k) ∨ ∃ i, inZ lit A i v

private theorem inU'_leaf {N p : ℕ} (hp : 4 ≤ p) (unsat : Fin (2 ^ p) → Prop)
    (j : Fin (2 ^ p)) : inU' (N := N) unsat (leaf hp j) ↔ unsat j := by
  simp only [inU', leaf, pow_zero, Nat.mod_one, ite_true, Nat.div_one]
  exact ⟨fun ⟨j', hj', heq⟩ => Fin.ext heq ▸ hj', fun hj => ⟨j, hj, rfl⟩⟩

private theorem treeParent_inU'_of_inU' {N p : ℕ} {unsat : Fin (2 ^ p) → Prop}
    {h : Fin p} {t : Fin (2 ^ p)} (hin : inU' (N := N) unsat (.tree h t)) :
    inU' (N := N) unsat (treeParent h t) := by
  have hpos := Nat.two_pow_pos h.val
  have hmod := Nat.mod_lt t.val hpos
  have hdiv_next : ∀ j : ℕ, j / 2 ^ h.val = t.val / 2 ^ h.val →
      j / 2 ^ (h.val + 1) = t.val / 2 ^ (h.val + 1) := by
    intro j hj
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hj]
  have hEx : ∃ j : Fin (2 ^ p), unsat j ∧ j.val / 2 ^ (h.val + 1) = t.val / 2 ^ (h.val + 1) := by
    dsimp only [inU'] at hin
    split_ifs at hin with h0
    · obtain ⟨j, hj, hdiv⟩ := hin
      exact ⟨j, hj, hdiv_next j.val hdiv⟩
    · exact hin
  obtain ⟨j, hj, hdiv⟩ := hEx
  unfold treeParent
  split_ifs with hs hh
  · dsimp only [inU']
    have hmod1 : (t.val + 1) % 2 ^ h.val = t.val % 2 ^ h.val + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 ^ h.val by omega), Nat.mod_eq_of_lt hs]
    rw [ite_eq_right (by omega)]
    have hstep : (t.val + 1) / 2 ^ h.val = t.val / 2 ^ h.val := by
      have := Nat.div_add_mod t.val (2 ^ h.val)
      exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega)
        (by rw [Nat.add_mul, one_mul, mul_comm]; omega)
    refine ⟨j, hj, ?_⟩
    have ht1 : (t.val + 1) / 2 ^ (h.val + 1) = t.val / 2 ^ (h.val + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hstep, Nat.div_div_eq_div_mul, ← pow_succ]
    exact hdiv.trans ht1.symm
  · dsimp only [inU']
    have h0 : ((t.val / 2 ^ (h.val + 1)) * 2 ^ (h.val + 1)) % 2 ^ (h.val + 1) = 0 :=
      Nat.mul_mod_left _ _
    rw [ite_eq_left h0]
    refine ⟨j, hj, ?_⟩
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    exact hdiv
  · exact ⟨j, hj⟩

private theorem boundary_tree_mod_zero {N p : ℕ} {unsat : Fin (2 ^ p) → Prop}
    {h : Fin p} {t : Fin (2 ^ p)} (hout : ¬ inU' (N := N) unsat (.tree h t))
    (hpar : inU' (N := N) unsat (treeParent h t)) : t.val % 2 ^ h.val = 0 := by
  by_contra hne
  apply hout
  dsimp only [inU']
  rw [ite_eq_right hne]
  have hpos := Nat.two_pow_pos h.val
  have hmod := Nat.mod_lt t.val hpos
  unfold treeParent at hpar
  split_ifs at hpar with hs hh
  · dsimp only [inU'] at hpar
    have hmod1 : (t.val + 1) % 2 ^ h.val = t.val % 2 ^ h.val + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 ^ h.val by omega), Nat.mod_eq_of_lt hs]
    rw [ite_eq_right (by omega)] at hpar
    obtain ⟨j, hj, hdiv⟩ := hpar
    have hstep : (t.val + 1) / 2 ^ h.val = t.val / 2 ^ h.val := by
      have := Nat.div_add_mod t.val (2 ^ h.val)
      exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega)
        (by rw [Nat.add_mul, one_mul, mul_comm]; omega)
    refine ⟨j, hj, ?_⟩
    have ht1 : (t.val + 1) / 2 ^ (h.val + 1) = t.val / 2 ^ (h.val + 1) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul, hstep, Nat.div_div_eq_div_mul, ← pow_succ]
    exact hdiv.trans ht1
  · dsimp only [inU'] at hpar
    have h0 : ((t.val / 2 ^ (h.val + 1)) * 2 ^ (h.val + 1)) % 2 ^ (h.val + 1) = 0 :=
      Nat.mul_mod_left _ _
    rw [ite_eq_left h0] at hpar
    obtain ⟨j, hj, hdiv⟩ := hpar
    rw [Nat.mul_div_cancel _ (Nat.two_pow_pos _)] at hdiv
    exact ⟨j, hj, hdiv⟩
  · obtain ⟨j, hj⟩ := hpar
    have hp : h.val + 1 = p := by omega
    refine ⟨j, hj, ?_⟩
    rw [hp, Nat.div_eq_of_lt j.isLt, Nat.div_eq_of_lt t.isLt]

private theorem walk_tree_u {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (h : Fin p) (t : Fin (2 ^ p)) :
    ∃ w : (HGraph hp lit).Walk (.tree h t) .u, w.length ≤ treeDepth h t + 1 := by
  suffices ∀ (d : ℕ) (h : Fin p) (t : Fin (2 ^ p)), treeDepth h t = d →
      ∃ w : (HGraph hp lit).Walk (.tree h t) .u, w.length ≤ d + 1 from
    this (treeDepth h t) h t rfl
  intro d
  induction d with
  | zero =>
    intro h t hd
    have h0 : h.val = 0 := by
      unfold treeDepth at hd
      by_contra hne
      have : 2 ≤ 2 ^ h.val := by
        have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) (show 1 ≤ h.val by omega)
        simpa using this
      omega
    have heq : V.tree h t = leaf (N := N) hp t := by
      unfold leaf; congr 1; exact Fin.ext h0
    rw [heq]
    exact ⟨Walk.cons (hGraph_adj_symm_of_hAdj hp lit (Or.inr (Or.inl ⟨t, rfl, rfl⟩))) Walk.nil,
      le_rfl⟩
  | succ d ih =>
    intro h t hd
    by_cases hs : t.val % 2 ^ h.val = 0
    · have hpos : 1 ≤ h.val := by
        unfold treeDepth at hd
        by_contra h0
        have hzero : h.val = 0 := by omega
        simp [hzero, Nat.mod_one] at hd
      let h' : Fin p := ⟨h.val - 1, by omega⟩
      have hh' : h'.val + 1 = h.val := by dsimp [h']; omega
      have hpow : 2 ^ h.val = 2 ^ h'.val + 2 ^ h'.val := by rw [← hh', pow_succ, mul_two]
      have hpow2 : 2 ^ h.val = 2 * 2 ^ h'.val := by rw [← hh', pow_succ, mul_comm]
      let t' : Fin (2 ^ p) := ⟨t.val + (2 ^ h'.val - 1), by
        have hdvd : 2 ^ h.val ∣ 2 ^ p := Nat.pow_dvd_pow 2 h.isLt.le
        obtain ⟨c, hc⟩ := hdvd
        have hdm := Nat.div_add_mod t.val (2 ^ h.val)
        rw [hs, add_zero] at hdm
        have hq : t.val / 2 ^ h.val < c := by
          by_contra hge; push Not at hge
          have := Nat.mul_le_mul_left (2 ^ h.val) hge
          omega
        have h1 := Nat.mul_le_mul_left (2 ^ h.val) (Nat.succ_le_of_lt hq)
        rw [Nat.succ_eq_add_one, Nat.mul_add, mul_one, hdm, ← hc] at h1
        have := Nat.two_pow_pos h'.val
        omega⟩
      have hpar : treeParent (N := N) h' t' = V.tree h t := by
        unfold treeParent
        have hdiv_t : 2 ^ h'.val ∣ t.val :=
          dvd_trans (⟨2, by rw [hpow2, mul_comm]⟩ : 2 ^ h'.val ∣ 2 ^ h.val)
            (Nat.dvd_of_mod_eq_zero hs)
        obtain ⟨k, hk⟩ := hdiv_t
        have hpos' := Nat.two_pow_pos h'.val
        have hm' : t'.val % 2 ^ h'.val = 2 ^ h'.val - 1 := by
          change (t.val + (2 ^ h'.val - 1)) % 2 ^ h'.val = _
          rw [hk, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [dite_eq_right (by omega), dite_eq_left (show h'.val + 1 < p by omega)]
        congr 1
        · exact Fin.ext hh'
        · ext; dsimp only [t']
          rw [hh']
          have hdm := Nat.div_add_mod t.val (2 ^ h.val)
          rw [hs, add_zero] at hdm
          have hq : (t.val + (2 ^ h'.val - 1)) / 2 ^ h.val = t.val / 2 ^ h.val :=
            Nat.div_eq_of_lt_le (by rw [mul_comm]; omega)
              (by rw [Nat.add_mul, one_mul, mul_comm]; omega)
          rw [hq, mul_comm]
          exact hdm
      have hadj : (HGraph hp lit).Adj (.tree h t) (.tree h' t') := by
        rw [← hpar]
        exact hGraph_adj_symm_of_hAdj hp lit (Or.inr (Or.inr (Or.inl ⟨h', t', rfl, rfl⟩)))
      have hd' : treeDepth h' t' = d := by
        have hdp := treeDepth_parent (N := N) h' t'
        rw [hpar] at hdp
        omega
      obtain ⟨w, hw⟩ := ih h' t' hd'
      exact ⟨Walk.cons hadj w, by rw [Walk.length_cons]; omega⟩
    · have htpos : 0 < t.val := by
        by_contra h0; have : t.val = 0 := by omega
        exact hs (by simp [this])
      let t' : Fin (2 ^ p) := ⟨t.val - 1, by omega⟩
      have hmod' : t'.val % 2 ^ h.val + 1 = t.val % 2 ^ h.val := by
        have hdm := Nat.div_add_mod t.val (2 ^ h.val)
        have hlt : t.val % 2 ^ h.val - 1 < 2 ^ h.val := by
          have := Nat.mod_lt t.val (Nat.two_pow_pos h.val); omega
        have heq : t'.val = 2 ^ h.val * (t.val / 2 ^ h.val) + (t.val % 2 ^ h.val - 1) := by
          dsimp [t']; omega
        have : t'.val % 2 ^ h.val = t.val % 2 ^ h.val - 1 := by
          rw [heq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
        omega
      have hpar : treeParent (N := N) h t' = V.tree h t := by
        unfold treeParent
        have hmlt := Nat.mod_lt t.val (Nat.two_pow_pos h.val)
        rw [dite_eq_left (by omega)]
        congr 1; ext; dsimp [t']; omega
      have hadj : (HGraph hp lit).Adj (.tree h t) (.tree h t') := by
        rw [← hpar]
        exact hGraph_adj_symm_of_hAdj hp lit (Or.inr (Or.inr (Or.inl ⟨h, t', rfl, rfl⟩)))
      have hd' : treeDepth h t' = d := by
        have hdp := treeDepth_parent (N := N) h t'
        rw [hpar] at hdp
        omega
      obtain ⟨w, hw⟩ := ih h t' hd'
      exact ⟨Walk.cons hadj w, by rw [Walk.length_cons]; omega⟩

private theorem dist_tree_u_le {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (h : Fin p) (t : Fin (2 ^ p)) :
    (HGraph hp lit).dist (.tree h t) .u ≤ treeDepth h t + 1 := by
  obtain ⟨w, hw⟩ := walk_tree_u hp lit h t
  exact ((HGraph hp lit).dist_le w).trans hw

-- Potential `toLeaf` for excursions in `U \ ({r} ∪ D)` that visit an unsatisfied leaf.
private def potLeaf {N p : ℕ}
    (unsat : Fin (2 ^ p) → Prop) [DecidablePred unsat] : V N p → ℕ
  | .tree h t => treeDepth h t
  | .y j _ => if unsat j then 1 else 3
  | .var _ part =>
      match part with
      | .a5 | .b5 => 2
      | .a3 | .b3 => 3
      | .a4 | .b4 | .a1 | .b1 => 4
      | .a2 | .b2 => 5
      | _ => 5
  | _ => 0

private theorem potLeaf_lip_on_U {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (A : Fin N → Bool)
    (let_unsat : Fin (2 ^ p) → Prop) [DecidablePred let_unsat]
    (hunsat_eq : let_unsat = fun j => ∀ s : Fin 3, A (lit j s).1 ≠ (lit j s).2)
    {a b : V N p} (ha : inU lit A a) (hb : inU lit A b)
    (har : a ≠ .r) (hbr : b ≠ .r)
    (haD : ∀ i pos k, a ≠ .pathD i pos k) (hbD : ∀ i pos k, b ≠ .pathD i pos k)
    (h : (HGraph hp lit).Adj a b) :
    potLeaf (N := N) let_unsat a ≤ potLeaf (N := N) let_unsat b + 1 := by
  suffices ∀ {x y : V N p}, HAdj hp lit x y →
      inU lit A x → inU lit A y → x ≠ .r → y ≠ .r →
      (∀ i pos k, x ≠ .pathD i pos k) → (∀ i pos k, y ≠ .pathD i pos k) →
      potLeaf (N := N) let_unsat x ≤ potLeaf (N := N) let_unsat y + 1 ∧
      potLeaf (N := N) let_unsat y ≤ potLeaf (N := N) let_unsat x + 1 by
    rcases h.2 with h | h
    · exact (this h ha hb har hbr haD hbD).1
    · exact (this h hb ha hbr har hbD haD).2
  intro x y hxy hx hy hxr hyr hxD hyD
  rcases hxy with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨h, t, rfl, rfl⟩ |
      ⟨i, p1, p2, rfl, rfl, hadj⟩ | ⟨i, rfl, rfl⟩ | ⟨i, pos, rfl, rfl⟩ |
      ⟨i, pos, k, k', rfl, rfl, hk⟩ | ⟨i, pos, k, rfl, rfl, hk⟩ |
      ⟨j, s, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
  · exfalso; rcases hx with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> simp [inU', inZ] at h
  · exfalso; rcases hx with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> simp [inU', inZ] at h
  · have hd := treeDepth_parent (N := N) h t
    cases hpar : treeParent (N := N) h t <;> rw [hpar] at hd hyr
    · exact hd.elim
    · exact hd.elim
    · exact (hyr rfl).elim
    · simp only [potLeaf]; omega
    all_goals exact hd.elim
  · cases p1 <;> cases p2 <;> simp [VarPart.adj, potLeaf] at hadj ⊢
  · exfalso; rcases hx with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> simp [inU', inZ] at h
  · exact (hyD i pos _ rfl).elim
  · exact (hxD i pos k rfl).elim
  · exact (hxr rfl).elim
  · -- `leaf hp j` in `U` and `y j s` in `U`
    have hj : let_unsat j := by
      subst hunsat_eq
      rcases hx with h | ⟨_, _, _, h⟩ | ⟨_, h⟩
      · exact (inU'_leaf hp _ j).mp h
      · cases h
      · cases h
    simp only [potLeaf, leaf, treeDepth, pow_zero, Nat.sub_self, Nat.mod_one, add_zero, hj,
      ite_true]
    omega
  · have hpole : potLeaf (N := N) let_unsat (.var (lit j s).1 (VarPart.pole (lit j s).2)) = 2 := by
      cases (lit j s).2 <;> rfl
    rw [hpole]
    dsimp only [potLeaf]
    split_ifs <;> omega

-- Bound `dist(x, u)` for any boundary vertex `x ∉ U` that has a neighbor `z ∈ U`.
private theorem boundary_step_info {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (A : Fin N → Bool)
    (unsat : Fin (2 ^ p) → Prop) [DecidablePred unsat]
    (hunsat_eq : unsat = fun j => ∀ s : Fin 3, A (lit j s).1 ≠ (lit j s).2)
    (hrU : inU lit A .r)
    {x z : V N p} (hx : ¬ inU lit A x) (hz : inU lit A z) (hxz : (HGraph hp lit).Adj x z) :
    ((HGraph hp lit).dist x .u ≤ potR x ∧
      (potR x = (HGraph hp lit).dist x .u →
        ∃ t : Fin (2 ^ p), x = V.tree ⟨p - 1, by omega⟩ t ∧ t.val % 2 ^ (p - 1) = 0)) ∧
    (z ≠ .r → (∀ i pos k, z ≠ .pathD i pos k) →
      (HGraph hp lit).dist x .u < 1 + potLeaf (N := N) unsat z) := by
  have h16 : 16 ≤ 2 ^ p := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp
  have adj_uv3 (i : Fin N) : (HGraph hp lit).Adj .u (.var i .v3) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))))
  have adj_var (i : Fin N) (p1 p2 : VarPart) (h : p1.adj p2) :
      (HGraph hp lit).Adj (.var i p1) (.var i p2) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p1, p2, rfl, rfl, h⟩))))
  have adj_uc (j : Fin (2 ^ p)) : (HGraph hp lit).Adj .u (leaf hp j) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inl ⟨j, rfl, rfl⟩))
  have hdv2 (i : Fin N) : (HGraph hp lit).dist (.var i .v2) .u ≤ 2 :=
    (HGraph hp lit).dist_le (Walk.cons (adj_var i .v2 .v3 trivial)
      (Walk.cons (adj_uv3 i).symm Walk.nil))
  have hdv1 (i : Fin N) : (HGraph hp lit).dist (.var i .v1) .u ≤ 3 :=
    (HGraph hp lit).dist_le (Walk.cons (adj_var i .v1 .v2 trivial)
      (Walk.cons (adj_var i .v2 .v3 trivial) (Walk.cons (adj_uv3 i).symm Walk.nil)))
  have hda5 (i : Fin N) : (HGraph hp lit).dist (.var i .a5) .u ≤ 5 :=
    (HGraph hp lit).dist_le (Walk.cons (adj_var i .a5 .a3 trivial)
      (Walk.cons (adj_var i .a3 .a4 trivial)
        (Walk.cons (adj_var i .a4 .v2 trivial)
          (Walk.cons (adj_var i .v2 .v3 trivial) (Walk.cons (adj_uv3 i).symm Walk.nil)))))
  have hdb5 (i : Fin N) : (HGraph hp lit).dist (.var i .b5) .u ≤ 5 :=
    (HGraph hp lit).dist_le (Walk.cons (adj_var i .b5 .b3 trivial)
      (Walk.cons (adj_var i .b3 .b4 trivial)
        (Walk.cons (adj_var i .b4 .v2 trivial)
          (Walk.cons (adj_var i .v2 .v3 trivial) (Walk.cons (adj_uv3 i).symm Walk.nil)))))
  -- Case split on the undirected edge `(x, z)`
  have hcases : ∀ {a b : V N p}, HAdj hp lit a b →
      ((¬ inU lit A a ∧ inU lit A b →
          ((HGraph hp lit).dist a .u ≤ potR a ∧
            (potR a = (HGraph hp lit).dist a .u →
              ∃ t : Fin (2 ^ p), a = V.tree ⟨p - 1, by omega⟩ t ∧ t.val % 2 ^ (p - 1) = 0)) ∧
          (b ≠ .r → (∀ i pos k, b ≠ .pathD i pos k) →
            (HGraph hp lit).dist a .u < 1 + potLeaf (N := N) unsat b)) ∧
       (¬ inU lit A b ∧ inU lit A a →
          ((HGraph hp lit).dist b .u ≤ potR b ∧
            (potR b = (HGraph hp lit).dist b .u →
              ∃ t : Fin (2 ^ p), b = V.tree ⟨p - 1, by omega⟩ t ∧ t.val % 2 ^ (p - 1) = 0)) ∧
          (a ≠ .r → (∀ i pos k, a ≠ .pathD i pos k) →
            (HGraph hp lit).dist b .u < 1 + potLeaf (N := N) unsat a))) := by
    intro a b hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨h, t, rfl, rfl⟩ |
        ⟨i, p1, p2, rfl, rfl, hadj⟩ | ⟨i, rfl, rfl⟩ | ⟨i, pos, rfl, rfl⟩ |
        ⟨i, pos, k, k', rfl, rfl, hk⟩ | ⟨i, pos, k, rfl, rfl, hk⟩ |
        ⟨j, s, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
    · -- `(u, u')`: neither is in `U`
      constructor <;> rintro ⟨_, h⟩ <;> rcases h with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;>
        simp [inU', inZ] at h
    · -- `(u, leaf j)`
      constructor
      · rintro ⟨_, _⟩
        refine ⟨⟨by simp [potR], fun h => by simp [potR] at h⟩, fun _ _ => ?_⟩
        simp [potLeaf, leaf, treeDepth]
      · rintro ⟨_, h⟩
        rcases h with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;> simp [inU', inZ] at h
    · -- `(tree h t, treeParent h t)`
      constructor
      · rintro ⟨ha, hb⟩
        have ha' :
            ¬ inU' (N := N) (fun j => ∀ s : Fin 3, A (lit j s).1 ≠ (lit j s).2) (.tree h t) :=
          fun h' => ha (Or.inl h')
        have hb' :
            inU' (N := N) (fun j => ∀ s : Fin 3, A (lit j s).1 ≠ (lit j s).2)
              (treeParent h t) := by
          rcases hb with hb | ⟨_, _, _, hb⟩ | ⟨_, hb⟩
          · exact hb
          · have hdp := treeDepth_parent (N := N) h t
            cases hpar : treeParent (N := N) h t <;> rw [hpar] at hb hdp
            all_goals first | exact hdp.elim | cases hb
          · have hdp := treeDepth_parent (N := N) h t
            cases hpar : treeParent (N := N) h t <;> rw [hpar] at hb hdp
            all_goals first | exact hdp.elim | cases hb
        have h0 := boundary_tree_mod_zero ha' hb'
        have htd : treeDepth h t = 2 ^ h.val - 1 := by unfold treeDepth; rw [h0, add_zero]
        have hdu := dist_tree_u_le hp lit h t
        rw [htd] at hdu
        have hpos := Nat.two_pow_pos h.val
        have h2le : 2 ^ (h.val + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) h.isLt
        have hpow2 : 2 ^ (h.val + 1) = 2 ^ h.val + 2 ^ h.val := by rw [pow_succ, mul_two]
        refine ⟨⟨by simp only [potR, htd]; omega, fun heq => ?_⟩, fun hne _ => ?_⟩
        · simp only [potR, htd] at heq
          have hhh : h.val = p - 1 := by
            by_contra hne'
            have hlt : h.val + 2 ≤ p := by omega
            have hle2 : 2 ^ (h.val + 2) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hlt
            have hpow3 : 2 ^ (h.val + 2) = 2 ^ (h.val + 1) + 2 ^ (h.val + 1) := by
              rw [pow_succ, mul_two]
            omega
          refine ⟨t, by congr 1; exact Fin.ext hhh, hhh ▸ h0⟩
        · have hdp := treeDepth_parent (N := N) h t
          cases hpar : treeParent (N := N) h t <;> rw [hpar] at hdp hne
          · exact hdp.elim
          · exact hdp.elim
          · exact (hne rfl).elim
          · simp only [potLeaf]; omega
          all_goals exact hdp.elim
      · rintro ⟨hb, ha⟩
        have ha' :
            inU' (N := N) (fun j => ∀ s : Fin 3, A (lit j s).1 ≠ (lit j s).2) (.tree h t) := by
          rcases ha with ha | ⟨_, _, _, ha⟩ | ⟨_, ha⟩
          · exact ha
          · cases ha
          · cases ha
        exact (hb (Or.inl (treeParent_inU'_of_inU' ha'))).elim
    · -- `(var i p1, var i p2)`
      have hside : ∀ {q1 q2 : VarPart}, q1.adj q2 →
          ¬ inU lit A (.var i q1) → inU lit A (.var i q2) →
          ((HGraph hp lit).dist (.var i q1) .u ≤ potR (p := p) (.var i q1) ∧
            (potR (p := p) (.var i q1) = (HGraph hp lit).dist (.var i q1) .u →
              ∃ t : Fin (2 ^ p), (V.var i q1 : V N p) = V.tree ⟨p - 1, by omega⟩ t ∧
                t.val % 2 ^ (p - 1) = 0)) ∧
          ((V.var i q2 : V N p) ≠ .r →
            (∀ (i' : Fin N) (pos : Bool) (k : Fin (2 ^ p - 4)),
              (V.var i q2 : V N p) ≠ .pathD i' pos k) →
            (HGraph hp lit).dist (.var i q1) .u < 1 + potLeaf (N := N) unsat (.var i q2)) := by
        intro q1 q2 hq h1 h2
        have hq2 : ∃ i', inZ lit A i' (.var i q2) := by
          rcases h2 with h | ⟨_, _, _, h⟩ | h
          · cases h
          · cases h
          · exact h
        obtain ⟨i', hi'⟩ := hq2
        have hi_eq : i = i' := hi'.1
        subst hi_eq
        have hq1_not : ¬ inZ lit A i (.var i q1) := fun h => h1 (Or.inr (Or.inr ⟨i, h⟩))
        have hq2_in : inZ lit A i (.var i q2) := hi'
        have := hdv1 i; have := hdv2 i
        cases hAi : A i <;> simp only [inZ, hAi] at hq1_not hq2_in <;>
          cases q1 <;> cases q2 <;>
          simp only [VarPart.adj, potR, potLeaf, true_and,
            or_true, true_or] at hq hq1_not hq2_in ⊢ <;>
          (try contradiction) <;>
          exact ⟨⟨by omega, fun h => by omega⟩, fun _ _ => by omega⟩
      exact ⟨fun ⟨h1, h2⟩ => hside hadj h1 h2,
        fun ⟨h1, h2⟩ => hside (by cases p1 <;> cases p2 <;> simp [VarPart.adj] at hadj ⊢) h1 h2⟩
    · -- `(u, var i v3)`: neither is in `U`
      constructor <;> rintro ⟨_, h⟩ <;> rcases h with h | ⟨_, _, _, h⟩ | ⟨_, h⟩ <;>
        simp [inU', inZ] at h
    · -- `(var i (pole pos), pathD i pos 0)`
      constructor
      · rintro ⟨_, _⟩
        have := hda5 i; have := hdb5 i
        cases pos <;>
          exact ⟨⟨by simp [VarPart.pole, potR]; omega,
              fun h => by simp [VarPart.pole, potR] at h; omega⟩,
            fun _ hD => (hD i _ _ rfl).elim⟩
      · rintro ⟨hb, _⟩
        exact (hb (Or.inr (Or.inl ⟨i, pos, _, rfl⟩))).elim
    · -- `(pathD, pathD)`: both in `U`
      constructor <;> rintro ⟨h, _⟩ <;> exact (h (Or.inr (Or.inl ⟨i, pos, _, rfl⟩))).elim
    · -- `(r, pathD)`: both in `U` since `hrU : inU lit A .r`
      constructor
      · rintro ⟨ha, _⟩; exact (ha hrU).elim
      · rintro ⟨hb, _⟩; exact (hb (Or.inr (Or.inl ⟨i, pos, k, rfl⟩))).elim
    · -- `(leaf j, y j s)`
      constructor
      · rintro ⟨ha, hb⟩
        have hj_sat : ¬ unsat j := by
          subst hunsat_eq
          intro hu
          exact ha (Or.inl ((inU'_leaf hp _ j).mpr hu))
        have hdu : (HGraph hp lit).dist (leaf hp j) .u ≤ 1 :=
          (HGraph hp lit).dist_le (Walk.cons (adj_uc j).symm Walk.nil)
        have hpr : potR (N := N) (leaf hp j) = 2 ^ p - 1 := by
          simp [potR, leaf, treeDepth, Nat.mod_one]
        refine ⟨⟨by omega, fun h => by omega⟩, fun _ _ => ?_⟩
        simp only [potLeaf, hj_sat, ite_false]; omega
      · rintro ⟨hb, ha⟩
        -- If `leaf j ∈ U` (unsatisfied!) and `y j s ∉ U` (literal is TRUE), contradiction!
        exfalso
        have hju : ∀ s' : Fin 3, A (lit j s').1 ≠ (lit j s').2 := by
          rcases ha with ha | ⟨_, _, _, ha⟩ | ⟨_, ha⟩
          · exact (inU'_leaf hp _ j).mp ha
          · cases ha
          · cases ha
        have hlit : (lit j s).2 = !(A (lit j s).1) := by
          have := hju s
          cases hAi : A (lit j s).1 <;> cases hpol : (lit j s).2 <;> simp_all
        exact hb (Or.inr (Or.inr ⟨(lit j s).1, rfl, hlit⟩))
    · -- `(var i (pole pos), y j s)`: either both in `Z_i` or neither in `U`!
      constructor
      · rintro ⟨ha, hb⟩
        exfalso
        rcases hb with hb | ⟨_, _, _, hb⟩ | ⟨i', hi'⟩
        · cases hb
        · cases hb
        · obtain ⟨hi_eq, hpol⟩ := hi'
          subst hi_eq
          apply ha
          refine Or.inr (Or.inr ⟨(lit j s).1, rfl, ?_⟩)
          cases hAi : A (lit j s).1 <;> simp_all [VarPart.pole]
      · rintro ⟨hb, ha⟩
        exfalso
        rcases ha with ha | ⟨_, _, _, ha⟩ | ⟨i', hi'⟩
        · cases ha
        · cases ha
        · obtain ⟨hi_eq, hpart⟩ := hi'
          subst hi_eq
          apply hb
          refine Or.inr (Or.inr ⟨(lit j s).1, rfl, ?_⟩)
          cases hAi : A (lit j s).1 <;> cases hpol : (lit j s).2 <;>
            simp_all [VarPart.pole]
  rcases hxz.2 with h | h
  · exact (hcases h).1 ⟨hx, hz⟩
  · exact (hcases h).2 ⟨hx, hz⟩

private theorem path_internal_two_neighbors {α : Type*} {G : SimpleGraph α} {x y z : α}
    (q : G.Walk x y) (hqp : q.IsPath) (hz : z ∈ q.support) (hzx : z ≠ x) (hzy : z ≠ y) :
    ∃ a b, a ∈ q.support ∧ b ∈ q.support ∧ a ≠ b ∧ G.Adj z a ∧ G.Adj z b := by
  induction q with
  | nil =>
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    exact (hzx hz).elim
  | @cons x a y hxa q1 ih =>
    have hnd := hqp.support_nodup
    by_cases hza : z = a
    · subst hza
      cases q1 with
      | nil => exact (hzy rfl).elim
      | @cons _ b _ hab q2 =>
        refine ⟨x, b, by simp, by simp, ?_, hxa.symm, hab⟩
        intro hxb
        subst hxb
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
        exact hnd.1.2 q2.start_mem_support
    · have hz1 : z ∈ q1.support := by
        simp only [Walk.support_cons, List.mem_cons] at hz
        exact hz.resolve_left hzx
      obtain ⟨u1, u2, hu1, hu2, hne, hadj1, hadj2⟩ := ih hqp.of_cons hz1 hza hzy
      exact ⟨u1, u2, by simp [hu1], by simp [hu2], hne, hadj1, hadj2⟩

private theorem adj_pathD {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool)
    {i : Fin N} {pos : Bool} {k : Fin (2 ^ p - 4)} {v : V N p}
    (h : (HGraph hp lit).Adj (.pathD i pos k) v) :
    (k.val = 0 ∧ v = .var i (VarPart.pole pos)) ∨
    (∃ k' : Fin (2 ^ p - 4), k'.val + 1 = k.val ∧ v = .pathD i pos k') ∨
    (∃ k' : Fin (2 ^ p - 4), k'.val = k.val + 1 ∧ v = .pathD i pos k') ∨
    (k.val + 1 = 2 ^ p - 4 ∧ v = .r) := by
  rcases h.2 with h | h
  · rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, h1, _⟩ |
      ⟨_, _, h1, _⟩ | ⟨i', pos', k1, k2, h1, h2, hk⟩ | ⟨_, _, _, h1, _, _⟩ |
      ⟨_, _, h1, _⟩ | ⟨_, _, h1, _⟩
    all_goals cases h1
    exact Or.inr (Or.inr (Or.inl ⟨k2, hk, h2⟩))
  · rcases h with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨_, _, h2⟩ |
      ⟨i', pos', h1, h2⟩ | ⟨i', pos', k1, k2, h1, h2, hk⟩ | ⟨i', pos', k1, h1, h2, hk⟩ |
      ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩
    all_goals first | cases h2 | (unfold treeParent at h2; split_ifs at h2)
    · exact Or.inl ⟨rfl, h1⟩
    · exact Or.inr (Or.inl ⟨k1, hk.symm, h1⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hk, h1⟩))

private theorem no_pathD_without_r {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (A : Fin N → Bool) {x y : V N p}
    (q : (HGraph hp lit).Walk x y) (hx : ¬ inU lit A x) (hy : ¬ inU lit A y)
    (hqp : q.IsPath) (hr : V.r ∉ q.support) :
    ∀ i pos k, V.pathD i pos k ∉ q.support := by
  classical
  intro i pos k hk
  let S : Finset (Fin (2 ^ p - 4)) := Finset.univ.filter fun k' => V.pathD i pos k' ∈ q.support
  have hSne : S.Nonempty := ⟨k, by simp [S, hk]⟩
  let km := S.max' hSne
  have hkm_mem : V.pathD i pos km ∈ q.support := (Finset.mem_filter.mp (S.max'_mem hSne)).2
  have hkm_max : ∀ k' : Fin (2 ^ p - 4), V.pathD i pos k' ∈ q.support → k'.val ≤ km.val :=
    fun k' hk' => Finset.le_max' S k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩)
  have hzx : V.pathD i pos km ≠ x := fun he => hx (he ▸ Or.inr (Or.inl ⟨i, pos, km, rfl⟩))
  have hzy : V.pathD i pos km ≠ y := fun he => hy (he ▸ Or.inr (Or.inl ⟨i, pos, km, rfl⟩))
  obtain ⟨a, b, ha, hb, hne, hadja, hadjb⟩ := path_internal_two_neighbors q hqp hkm_mem hzx hzy
  have hprev : ∀ {v : V N p}, v ∈ q.support → (HGraph hp lit).Adj (.pathD i pos km) v →
      (km.val = 0 ∧ v = .var i (VarPart.pole pos)) ∨
      (∃ k' : Fin (2 ^ p - 4), k'.val + 1 = km.val ∧ v = .pathD i pos k') := by
    intro v hv hadj
    rcases adj_pathD hp lit hadj with h1 | h2 | ⟨k', hk', rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl h1
    · exact Or.inr h2
    · have := hkm_max k' hv; omega
    · exact (hr hv).elim
  rcases hprev ha hadja with ⟨hk0, rfl⟩ | ⟨ka, hka, rfl⟩
  · rcases hprev hb hadjb with ⟨_, rfl⟩ | ⟨kb, hkb, _⟩
    · exact hne rfl
    · omega
  · rcases hprev hb hadjb with ⟨hk0, _⟩ | ⟨kb, hkb, rfl⟩
    · omega
    · exact hne (congrArg (V.pathD i pos) (Fin.ext (by omega)))

-- Potential along a walk whose vertices stay in `P` (1-Lipschitz on edges inside `P`).
private theorem lip_on_walk {α : Type*} {G : SimpleGraph α} (f : α → ℕ) (P : α → Prop)
    (hlip : ∀ u v, P u → P v → G.Adj u v → f u ≤ f v + 1)
    {u v : α} (p : G.Walk u v) (hp : ∀ w ∈ p.support, P w) :
    f u ≤ f v + p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    have hab := hlip a b (hp a (by simp)) (hp b (by simp)) h
    have hih := ih (fun w hw => hp w (by simp [hw]))
    rw [Walk.length_cons]
    omega

private theorem reach_u {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (x : V N p) :
    (HGraph hp lit).Reachable x .u := by
  have adj_uu' : (HGraph hp lit).Adj .u .u' := hGraph_adj_of_hAdj hp lit (Or.inl ⟨rfl, rfl⟩)
  have adj_uv3 (i : Fin N) : (HGraph hp lit).Adj .u (.var i .v3) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))))
  have adj_var (i : Fin N) (p1 p2 : VarPart) (h : p1.adj p2) :
      (HGraph hp lit).Adj (.var i p1) (.var i p2) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p1, p2, rfl, rfl, h⟩))))
  have adj_uc (j : Fin (2 ^ p)) : (HGraph hp lit).Adj .u (leaf hp j) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inl ⟨j, rfl, rfl⟩))
  have adj_cy (j : Fin (2 ^ p)) (s : Fin 3) : (HGraph hp lit).Adj (leaf hp j) (.y j s) :=
    hGraph_adj_of_hAdj hp lit
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨j, s, rfl, rfl⟩)))))))))
  have htree (h : Fin p) (t : Fin (2 ^ p)) : (HGraph hp lit).Reachable (.tree h t) .u :=
    (walk_tree_u hp lit h t).choose.reachable
  have hr_u : (HGraph hp lit).Reachable .r .u := by
    have hpos := Nat.two_pow_pos (p - 1)
    have h2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
      have heq : (p - 1) + 1 = p := by omega
      calc 2 ^ p = 2 ^ ((p - 1) + 1) := by rw [heq]
        _ = 2 * 2 ^ (p - 1) := by rw [pow_succ, mul_comm]
    let top_t : Fin (2 ^ p) := ⟨2 ^ (p - 1) - 1, by omega⟩
    let top_h : Fin p := ⟨p - 1, by omega⟩
    have hpar : treeParent (N := N) top_h top_t = .r := by
      unfold treeParent
      have hm : top_t.val % 2 ^ top_h.val = 2 ^ (p - 1) - 1 := by
        change (2 ^ (p - 1) - 1) % 2 ^ (p - 1) = 2 ^ (p - 1) - 1
        exact Nat.mod_eq_of_lt (by omega)
      have hn1 : ¬ top_t.val % 2 ^ top_h.val + 1 < 2 ^ top_h.val := by
        rw [hm]; change ¬ (2 ^ (p - 1) - 1 + 1 < 2 ^ (p - 1)); omega
      have hn2 : ¬ top_h.val + 1 < p := by change ¬ (p - 1 + 1 < p); omega
      simp only [hn1, hn2, dite_false]
    have hadj : (HGraph hp lit).Adj .r (.tree top_h top_t) := by
      rw [← hpar]
      exact hGraph_adj_symm_of_hAdj hp lit (Or.inr (Or.inr (Or.inl ⟨top_h, top_t, rfl, rfl⟩)))
    exact hadj.reachable.trans (htree top_h top_t)
  cases x with
  | u => exact Reachable.refl _
  | u' => exact adj_uu'.symm.reachable
  | r => exact hr_u
  | tree h t => exact htree h t
  | var i part =>
    have hv3 : (HGraph hp lit).Reachable (.var i .v3) .u := (adj_uv3 i).symm.reachable
    have hv2 : (HGraph hp lit).Reachable (.var i .v2) .u :=
      (adj_var i .v2 .v3 trivial).reachable.trans hv3
    have hv1 : (HGraph hp lit).Reachable (.var i .v1) .u :=
      (adj_var i .v1 .v2 trivial).reachable.trans hv2
    have ha4 : (HGraph hp lit).Reachable (.var i .a4) .u :=
      (adj_var i .a4 .v2 trivial).reachable.trans hv2
    have ha3 : (HGraph hp lit).Reachable (.var i .a3) .u :=
      (adj_var i .a3 .a4 trivial).reachable.trans ha4
    have hb4 : (HGraph hp lit).Reachable (.var i .b4) .u :=
      (adj_var i .b4 .v2 trivial).reachable.trans hv2
    have hb3 : (HGraph hp lit).Reachable (.var i .b3) .u :=
      (adj_var i .b3 .b4 trivial).reachable.trans hb4
    cases part
    · exact (adj_var i .a1 .a3 trivial).reachable.trans ha3
    · exact (adj_var i .a2 .v1 trivial).reachable.trans hv1
    · exact ha3
    · exact ha4
    · exact (adj_var i .a5 .a3 trivial).reachable.trans ha3
    · exact (adj_var i .b1 .b3 trivial).reachable.trans hb3
    · exact (adj_var i .b2 .v1 trivial).reachable.trans hv1
    · exact hb3
    · exact hb4
    · exact (adj_var i .b5 .b3 trivial).reachable.trans hb3
    · exact hv1
    · exact hv2
    · exact hv3
  | pathD i pos k =>
    obtain ⟨w, _, _⟩ := pathDWalk hp lit i pos k
    exact w.reachable.trans hr_u
  | y j s => exact (adj_cy j s).symm.reachable.trans (adj_uc j).symm.reachable

private theorem hGraph_connected {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) :
    (HGraph hp lit).Connected :=
  { preconnected := fun a b => (reach_u hp lit a).trans (reach_u hp lit b).symm
    nonempty := ⟨.u⟩ }



-- Subcase 3a: excursion staying strictly inside `inZ lit A i`.
private theorem zSet_excursion_len {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (A : Fin N → Bool) (i : Fin N)
    {x y : V N p} (q : (HGraph hp lit).Walk x y)
    (hx : ¬ inU lit A x) (hy : ¬ inU lit A y) (hqp : q.IsPath)
    (hall : ∀ z ∈ q.support, z ≠ x → z ≠ y → inZ lit A i z)
    (hz : ∃ z ∈ q.support, inZ lit A i z) :
    (HGraph hp lit).dist x y < q.length := by
  have adj_uv3 : (HGraph hp lit).Adj .u (.var i .v3) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl⟩)))))
  have adj_var (p1 p2 : VarPart) (h : p1.adj p2) :
      (HGraph hp lit).Adj (.var i p1) (.var i p2) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p1, p2, rfl, rfl, h⟩))))
  have adj_uc (j : Fin (2 ^ p)) : (HGraph hp lit).Adj .u (leaf hp j) :=
    hGraph_adj_of_hAdj hp lit (Or.inr (Or.inl ⟨j, rfl, rfl⟩))
  have hxy : x ≠ y := by
    intro he; subst he
    cases q with
    | nil =>
      obtain ⟨z, hz1, hz2⟩ := hz
      simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1
      exact hx (hz1 ▸ Or.inr (Or.inr ⟨i, hz2⟩))
    | cons _ q1 =>
      have hnd := hqp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 q1.end_mem_support
  have hbd : ∀ {v z : V N p}, ¬ inU lit A v → inZ lit A i z → (HGraph hp lit).Adj v z →
      v = .var i .v1 ∨ v = .var i .v2 ∨ ∃ j : Fin (2 ^ p), v = leaf hp j := by
    intro v z hv hz' hadj
    rcases hadj.2 with h | h
    · rcases h with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨i', p1, p2, rfl, rfl, hp12⟩ |
        ⟨i', _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩ |
        ⟨j, s, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
      all_goals try (rw [h2] at hz'; cases hz')
      · unfold treeParent at h2; split_ifs at h2 <;> (rw [h2] at hz'; cases hz')
      · obtain ⟨hi_eq, hpart⟩ := hz'
        subst hi_eq
        have hv' : ¬ inZ lit A i' (.var i' p1) := fun h => hv (Or.inr (Or.inr ⟨i', h⟩))
        cases p1 <;> cases p2 <;> simp only [VarPart.adj] at hp12 <;>
          (cases hAi : A i' <;> simp [inZ, hAi] at hpart hv' ⊢)
      · cases A i <;> simp at *
      · exact Or.inr (Or.inr ⟨j, rfl⟩)
      · exfalso; obtain ⟨hi_eq, hpol⟩ := hz'; subst hi_eq
        apply hv; refine Or.inr (Or.inr ⟨(lit j s).1, rfl, ?_⟩)
        cases hAi : A (lit j s).1 <;> simp_all [VarPart.pole]
    · rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨_, _, h1, _⟩ | ⟨i', p1, p2, rfl, rfl, hp12⟩ |
        ⟨_, h1, _⟩ | ⟨i', pos, rfl, rfl⟩ | ⟨_, _, _, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ |
        ⟨_, _, h1, _⟩ | ⟨j, s, rfl, rfl⟩
      all_goals try (rw [h1] at hz'; cases hz')
      · obtain ⟨hi_eq, hpart⟩ := hz'
        subst hi_eq
        have hv' : ¬ inZ lit A i' (.var i' p2) := fun h => hv (Or.inr (Or.inr ⟨i', h⟩))
        cases p1 <;> cases p2 <;> simp only [VarPart.adj] at hp12 <;>
          (cases hAi : A i' <;> simp [inZ, hAi] at hpart hv' ⊢)
      · exact (hv (Or.inr (Or.inl ⟨i', pos, _, rfl⟩))).elim
      · exfalso; obtain ⟨rfl, hpart⟩ := hz'
        apply hv; refine Or.inr (Or.inr ⟨(lit j s).1, rfl, ?_⟩)
        cases hAi : A (lit j s).1 <;> cases hpol : (lit j s).2 <;> simp_all [VarPart.pole]
  have hend_bd : ∀ {u1 u2 : V N p} (r : (HGraph hp lit).Walk u1 u2),
      ¬ inU lit A u1 → ¬ inU lit A u2 → r.IsPath →
      (∃ z ∈ r.support, inZ lit A i z) → (∀ z ∈ r.support, z ≠ u1 → z ≠ u2 → inZ lit A i z) →
      u1 = .var i .v1 ∨ u1 = .var i .v2 ∨ ∃ j : Fin (2 ^ p), u1 = leaf hp j := by
    intro u1 u2 r hu1 hu2 hrp hrz hrall
    cases r with
    | nil =>
      obtain ⟨z, hz1, hz2⟩ := hrz
      simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1
      exact (hu1 (hz1 ▸ Or.inr (Or.inr ⟨i, hz2⟩))).elim
    | @cons _ a _ hua r1 =>
      have hay : a ≠ u2 := by
        intro he; subst he
        cases r1 with
        | nil =>
          obtain ⟨z, hz1, hz2⟩ := hrz
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz1
          rcases hz1 with rfl | rfl
          · exact hu1 (Or.inr (Or.inr ⟨i, hz2⟩))
          · exact hu2 (Or.inr (Or.inr ⟨i, hz2⟩))
        | cons _ _ =>
          have hnd := hrp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support _)
      exact hbd hu1 (hrall a (by simp) hua.ne.symm hay) hua
  have hx_bd := hend_bd q hx hy hqp hz hall
  have hy_bd := hend_bd q.reverse hy hx hqp.reverse
    (by obtain ⟨z, hz1, hz2⟩ := hz; exact ⟨z, by simpa using hz1, hz2⟩)
    (fun z hz' hzy hzx => hall z (by simpa using hz') hzx hzy)
  have hwalk_lip_gen : ∀ {u1 u2 : V N p} (r : (HGraph hp lit).Walk u1 u2)
      (f : V N p → ℕ),
      ¬ inU lit A u1 → ¬ inU lit A u2 → r.IsPath →
      (∃ z ∈ r.support, inZ lit A i z) → (∀ z ∈ r.support, z ≠ u1 → z ≠ u2 → inZ lit A i z) →
      (∀ a b, (inZ lit A i a ∨ inZ lit A i b) → (HGraph hp lit).Adj a b → f a ≤ f b + 1) →
      f u1 ≤ f u2 + r.length := by
    intro u1 u2 r f hu1 hu2 hrp hrz hrall hlip
    cases r with
    | nil => simp
    | @cons u1 a u2 hua r1 =>
      have hay : a ≠ u2 := by
        intro he; subst he
        cases r1 with
        | nil =>
          obtain ⟨z, hz1, hz2⟩ := hrz
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz1
          rcases hz1 with rfl | rfl
          · exact hu1 (Or.inr (Or.inr ⟨i, hz2⟩))
          · exact hu2 (Or.inr (Or.inr ⟨i, hz2⟩))
        | cons _ _ =>
          have hnd := hrp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support _)
      have haZ : inZ lit A i a := hrall a (by simp) hua.ne.symm hay
      have h1 : f u1 ≤ f a + 1 := hlip u1 a (Or.inr haZ) hua
      have hgen : ∀ {v0 : V N p} (s : (HGraph hp lit).Walk v0 u2),
          (∀ z ∈ s.support, z ≠ u2 → inZ lit A i z) → f v0 ≤ f u2 + s.length := by
        clear hu1 hu2 hrp hrz hrall hua r1 hay haZ h1
        intro v0 s
        induction s with
        | nil => intro _; simp
        | @cons v0 b u2 hvb s' ih =>
          intro hs
          by_cases hv0 : v0 = u2
          · subst hv0; omega
          · have hstep := hlip v0 b (Or.inl (hs v0 (by simp) hv0)) hvb
            have hih := ih (fun z hz' hzu => hs z (by simp [hz']) hzu)
            rw [Walk.length_cons]; omega
      have h2 := hgen r1 fun z hz' hzu => hrall z (by simp [hz']) (fun hze => by
        have hnd := hrp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hze ▸ hz')) hzu
      rw [Walk.length_cons]; omega
  let fv2 : V N p → ℕ := fun v =>
    match v with
    | .var _ part =>
        match part with
        | .v2 => 0 | .a4 | .b4 => 1 | .a3 | .b3 => 2
        | .a1 | .b1 | .a5 | .b5 => 3 | .a2 | .b2 => 4 | _ => 5
    | .y _ _ => 4 | .pathD _ _ _ => 4 | _ => 5
  let fv1 : V N p → ℕ := fun v =>
    match v with
    | .var _ part =>
        match part with
        | .v1 => 0 | .a2 | .b2 => 1 | .a1 | .b1 => 2
        | .a3 | .b3 => 3 | .a4 | .b4 | .a5 | .b5 => 4 | _ => 5
    | .y _ _ => 5 | .pathD _ _ _ => 5 | _ => 6
  let fleaf (j₀ : Fin (2 ^ p)) : V N p → ℕ := fun v =>
    match v with
    | .tree h t => if h.val = 0 ∧ t = j₀ then 0 else 4
    | .y j _ => if j = j₀ then 1 else 3
    | .var _ part => match part with | .a5 | .b5 => 2 | _ => 3
    | _ => 3
  have hlip_v2 : ∀ a b, (inZ lit A i a ∨ inZ lit A i b) → (HGraph hp lit).Adj a b →
      fv2 a ≤ fv2 b + 1 := by
    suffices ∀ a b, HAdj hp lit a b → (inZ lit A i a ∨ inZ lit A i b) →
        fv2 a ≤ fv2 b + 1 ∧ fv2 b ≤ fv2 a + 1 by
      intro a b hab h; rcases h.2 with h | h
      · exact (this a b h hab).1
      · exact (this b a h hab.symm).2
    intro a b hab hZ
    rcases hab with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨h, t, rfl, rfl⟩ |
        ⟨i', p1, p2, rfl, rfl, hp12⟩ | ⟨i', rfl, rfl⟩ | ⟨i', pos, rfl, rfl⟩ |
        ⟨i', pos, k, k', rfl, rfl, _⟩ | ⟨i', pos, k, rfl, rfl, _⟩ |
        ⟨j, s, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
    · rcases hZ with h | h <;> cases h
    · rcases hZ with h | h <;> cases h
    · rcases hZ with h | h
      · cases h
      · unfold treeParent at h; split_ifs at h <;> cases h
    · cases p1 <;> cases p2 <;> simp only [VarPart.adj] at hp12 <;>
        first | (simp [fv2]; done) |
          (rcases hZ with ⟨_, hZ⟩ | ⟨_, hZ⟩ <;> cases A i <;> simp at hZ)
    · rcases hZ with h | h
      · cases h
      · obtain ⟨rfl, hpart⟩ := h; cases A i' <;> simp at hpart
    · cases pos <;> simp [VarPart.pole, fv2]
    · simp [fv2]
    · simp [fv2]
    · simp [fv2, leaf]
    · cases (lit j s).2 <;> simp [VarPart.pole, fv2]
  have hlip_v1 : ∀ a b, (inZ lit A i a ∨ inZ lit A i b) → (HGraph hp lit).Adj a b →
      fv1 a ≤ fv1 b + 1 := by
    suffices ∀ a b, HAdj hp lit a b → (inZ lit A i a ∨ inZ lit A i b) →
        fv1 a ≤ fv1 b + 1 ∧ fv1 b ≤ fv1 a + 1 by
      intro a b hab h; rcases h.2 with h | h
      · exact (this a b h hab).1
      · exact (this b a h hab.symm).2
    intro a b hab hZ
    rcases hab with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨h, t, rfl, rfl⟩ |
        ⟨i', p1, p2, rfl, rfl, hp12⟩ | ⟨i', rfl, rfl⟩ | ⟨i', pos, rfl, rfl⟩ |
        ⟨i', pos, k, k', rfl, rfl, _⟩ | ⟨i', pos, k, rfl, rfl, _⟩ |
        ⟨j, s, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
    · rcases hZ with h | h <;> cases h
    · rcases hZ with h | h <;> cases h
    · rcases hZ with h | h
      · cases h
      · unfold treeParent at h; split_ifs at h <;> cases h
    · cases p1 <;> cases p2 <;> simp only [VarPart.adj] at hp12 <;>
        first | (simp [fv1]; done) |
          (rcases hZ with ⟨_, hZ⟩ | ⟨_, hZ⟩ <;> cases A i <;> simp at hZ)
    · rcases hZ with h | h
      · cases h
      · obtain ⟨rfl, hpart⟩ := h; cases A i' <;> simp at hpart
    · cases pos <;> simp [VarPart.pole, fv1]
    · simp [fv1]
    · simp [fv1]
    · simp [fv1, leaf]
    · cases (lit j s).2 <;> simp [VarPart.pole, fv1]
  have hlip_leaf (j₀ : Fin (2 ^ p)) : ∀ a b, (inZ lit A i a ∨ inZ lit A i b) →
      (HGraph hp lit).Adj a b → fleaf j₀ a ≤ fleaf j₀ b + 1 := by
    suffices ∀ a b, HAdj hp lit a b → (inZ lit A i a ∨ inZ lit A i b) →
        fleaf j₀ a ≤ fleaf j₀ b + 1 ∧ fleaf j₀ b ≤ fleaf j₀ a + 1 by
      intro a b hab h; rcases h.2 with h | h
      · exact (this a b h hab).1
      · exact (this b a h hab.symm).2
    intro a b hab hZ
    rcases hab with ⟨rfl, rfl⟩ | ⟨j, rfl, rfl⟩ | ⟨h, t, rfl, rfl⟩ |
        ⟨i', p1, p2, rfl, rfl, hp12⟩ | ⟨i', rfl, rfl⟩ | ⟨i', pos, rfl, rfl⟩ |
        ⟨i', pos, k, k', rfl, rfl, _⟩ | ⟨i', pos, k, rfl, rfl, _⟩ |
        ⟨j, s, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
    · rcases hZ with h | h <;> cases h
    · rcases hZ with h | h <;> cases h
    · rcases hZ with h | h
      · cases h
      · unfold treeParent at h; split_ifs at h <;> cases h
    · cases p1 <;> cases p2 <;> simp [VarPart.adj, fleaf] at hp12 ⊢
    · simp [fleaf]
    · cases pos <;> simp [VarPart.pole, fleaf]
    · simp [fleaf]
    · simp [fleaf]
    · simp only [fleaf, leaf, true_and]; split_ifs <;> omega
    · have hpole : fleaf j₀ (.var (lit j s).1 (VarPart.pole (lit j s).2)) = 2 := by
        cases (lit j s).2 <;> rfl
      rw [hpole]; dsimp only [fleaf]; split_ifs <;> omega
  have hd_v1v2 : (HGraph hp lit).dist (.var i .v1) (.var i .v2) ≤ 1 :=
    (HGraph hp lit).dist_le (Walk.cons (adj_var .v1 .v2 trivial) Walk.nil)
  have hd_cc (j1 j2 : Fin (2 ^ p)) : (HGraph hp lit).dist (leaf hp j1) (leaf hp j2) ≤ 2 :=
    (HGraph hp lit).dist_le (Walk.cons (adj_uc j1).symm (Walk.cons (adj_uc j2) Walk.nil))
  have hd_cv2 (j : Fin (2 ^ p)) : (HGraph hp lit).dist (leaf hp j) (.var i .v2) ≤ 3 :=
    (HGraph hp lit).dist_le (Walk.cons (adj_uc j).symm
      (Walk.cons adj_uv3 (Walk.cons (adj_var .v3 .v2 trivial) Walk.nil)))
  have hd_cv1 (j : Fin (2 ^ p)) : (HGraph hp lit).dist (leaf hp j) (.var i .v1) ≤ 4 :=
    (HGraph hp lit).dist_le (Walk.cons (adj_uc j).symm
      (Walk.cons adj_uv3 (Walk.cons (adj_var .v3 .v2 trivial)
        (Walk.cons (adj_var .v2 .v1 trivial) Walk.nil))))
  have hfwd (f : V N p → ℕ)
      (hlip : ∀ a b, (inZ lit A i a ∨ inZ lit A i b) → (HGraph hp lit).Adj a b → f a ≤ f b + 1) :
      f x ≤ f y + q.length := hwalk_lip_gen q f hx hy hqp hz hall hlip
  have hbwd (f : V N p → ℕ)
      (hlip : ∀ a b, (inZ lit A i a ∨ inZ lit A i b) → (HGraph hp lit).Adj a b → f a ≤ f b + 1) :
      f y ≤ f x + q.length := by
    have := hwalk_lip_gen q.reverse f hy hx hqp.reverse
      (by obtain ⟨z, hz1, hz2⟩ := hz; exact ⟨z, by simpa using hz1, hz2⟩)
      (fun z hz' hzy hzx => hall z (by simpa using hz') hzx hzy) hlip
    simpa [Walk.length_reverse] using this
  rcases hx_bd with rfl | rfl | ⟨j1, rfl⟩
  · rcases hy_bd with rfl | rfl | ⟨j2, rfl⟩
    · exact (hxy rfl).elim
    · have h1 : 5 ≤ 0 + q.length := hfwd fv2 hlip_v2; omega
    · have h1 : 6 ≤ 0 + q.length := hbwd fv1 hlip_v1
      rw [SimpleGraph.dist_comm]; have := hd_cv1 j2; omega
  · rcases hy_bd with rfl | rfl | ⟨j2, rfl⟩
    · have h1 : 5 ≤ 0 + q.length := hbwd fv2 hlip_v2; rw [SimpleGraph.dist_comm]; omega
    · exact (hxy rfl).elim
    · have h1 : 5 ≤ 0 + q.length := hbwd fv2 hlip_v2
      rw [SimpleGraph.dist_comm]; have := hd_cv2 j2; omega
  · rcases hy_bd with rfl | rfl | ⟨j2, rfl⟩
    · have h1 : 6 ≤ 0 + q.length := hfwd fv1 hlip_v1; have := hd_cv1 j1; omega
    · have h1 : 5 ≤ 0 + q.length := hfwd fv2 hlip_v2; have := hd_cv2 j1; omega
    · have hne : j1 ≠ j2 := fun h => hxy (congrArg (leaf hp) h)
      have h1 := hfwd (fleaf j2) (hlip_leaf j2)
      have hfj1 : fleaf j2 (leaf hp j1) = 4 := by simp [fleaf, leaf, hne]
      have hfj2 : fleaf j2 (leaf hp j2) = 0 := by simp [fleaf, leaf]
      rw [hfj1, hfj2] at h1
      have := hd_cc j1 j2; omega

-- Subcase 3b: excursion staying strictly inside `inU' \ ({r} ∪ leaves)`.
private theorem tree_excursion_len {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (A : Fin N → Bool)
    (hrU : inU lit A .r) {x y : V N p} (q : (HGraph hp lit).Walk x y)
    (hx : ¬ inU lit A x) (hy : ¬ inU lit A y) (hqp : q.IsPath)
    (hall : ∀ z ∈ q.support, z ≠ x → z ≠ y →
      inU' (N := N) (fun j => ∀ s : Fin 3, A (lit j s).1 ≠ (lit j s).2) z ∧ z ≠ .r ∧
      ∀ j, z ≠ leaf hp j)
    (hz : ∃ z ∈ q.support, z ≠ x ∧ z ≠ y) :
    (HGraph hp lit).dist x y < q.length := by
  classical
  let unsat : Fin (2 ^ p) → Prop := fun j => ∀ s : Fin 3, A (lit j s).1 ≠ (lit j s).2
  have hxy : x ≠ y := by
    intro he; subst he
    cases q with
    | nil =>
      obtain ⟨z, hz1, hzx, _⟩ := hz
      simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1
      exact hzx hz1
    | cons _ q1 =>
      have hnd := hqp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 q1.end_mem_support
  have hq_no_r : V.r ∉ q.support := by
    intro hr
    have hrx : V.r ≠ x := fun h => hx (h ▸ hrU)
    have hry : V.r ≠ y := fun h => hy (h ▸ hrU)
    exact (hall V.r hr hrx hry).2.1 rfl
  -- Any neighbor `b ≠ .r` of a non-leaf tree vertex `a = .tree ha ta` is a tree edge.
  have htree_adj : ∀ {a b : V N p},
      (inU' (N := N) unsat a ∧ a ≠ .r ∧ ∀ j, a ≠ leaf hp j) →
      b ≠ .r → (HGraph hp lit).Adj a b →
      ∃ (ha hb : Fin p) (ta tb : Fin (2 ^ p)),
        a = .tree ha ta ∧ b = .tree hb tb ∧
        (V.tree (N := N) hb tb = treeParent ha ta ∨ V.tree (N := N) ha ta = treeParent hb tb) := by
    intro a b ⟨haU, har, hanl⟩ hbr hab
    have ha_tree : ∃ (ha : Fin p) (ta : Fin (2 ^ p)), a = .tree ha ta := by
      cases a with
      | tree ha ta => exact ⟨ha, ta, rfl⟩
      | r => exact (har rfl).elim
      | _ => cases haU
    obtain ⟨ha, ta, rfl⟩ := ha_tree
    rcases hab.2 with h | h
    · rcases h with ⟨h1, _⟩ | ⟨_, h1, _⟩ | ⟨h', t', h1, h2⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨_, h1, _⟩ |
        ⟨_, _, h1, _⟩ | ⟨_, _, _, _, h1, _, _⟩ | ⟨_, _, _, h1, _, _⟩ | ⟨j, _, h1, _⟩ | ⟨_, _, h1, _⟩
      all_goals cases h1
      · cases hpar : treeParent (N := N) ha ta
        all_goals try (have := treeDepth_parent (N := N) ha ta; rw [hpar] at this; exact this.elim)
        · exact (hbr (h2.trans hpar)).elim
        · rename_i hb tb
          exact ⟨ha, hb, ta, tb, rfl, h2.trans hpar, Or.inl hpar.symm⟩
      · exact (hanl _ rfl).elim
    · rcases h with ⟨_, h2⟩ | ⟨j, _, h2⟩ | ⟨h', t', h1, h2⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨_, _, h2⟩ |
        ⟨_, _, _, h2⟩ | ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, _, _, h2, _⟩ | ⟨_, _, _, h2⟩ | ⟨_, _, _, h2⟩
      all_goals try cases h2
      · exact (hanl _ rfl).elim
      · exact ⟨ha, h', ta, t', rfl, h1, Or.inr h2⟩
  -- Every vertex on `q` is a `.tree` vertex, and `x, y` have `t % 2^h = 0`.
  have hend_tree : ∀ {u1 u2 : V N p} (r : (HGraph hp lit).Walk u1 u2),
      ¬ inU lit A u1 → ¬ inU lit A u2 → r.IsPath → V.r ∉ r.support →
      (∃ z ∈ r.support, z ≠ u1 ∧ z ≠ u2) →
      (∀ z ∈ r.support, z ≠ u1 → z ≠ u2 → inU' (N := N) unsat z ∧ z ≠ .r ∧ ∀ j, z ≠ leaf hp j) →
      ∃ (h1 : Fin p) (t1 : Fin (2 ^ p)), u1 = .tree h1 t1 ∧ t1.val % 2 ^ h1.val = 0 ∧
        ∃ a ∈ r.support, a = treeParent h1 t1 := by
    intro u1 u2 r hu1 hu2 hrp hnr hrz hrall
    cases r with
    | nil =>
      obtain ⟨z, hz1, hzu1, _⟩ := hrz
      simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1
      exact (hzu1 hz1).elim
    | @cons u1 a u2 hua r1 =>
      have hay : a ≠ u2 := by
        intro he; subst he
        cases r1 with
        | nil =>
          obtain ⟨z, hz1, hzu1, hzu2⟩ := hrz
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz1
          rcases hz1 with rfl | rfl
          · exact hzu1 rfl
          · exact hzu2 rfl
        | cons _ _ =>
          have hnd := hrp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support _)
      have ha_in := hrall a (by simp) hua.ne.symm hay
      have hu1r : u1 ≠ .r := fun h => hnr (h ▸ by simp)
      obtain ⟨ha, h1, ta, t1, rfl, rfl, hpar | hpar⟩ := htree_adj ha_in hu1r hua.symm
      · exfalso
        have : inU' (N := N) unsat (.tree h1 t1) := hpar ▸ treeParent_inU'_of_inU' ha_in.1
        exact hu1 (Or.inl this)
      · have h0 : t1.val % 2 ^ h1.val = 0 :=
          boundary_tree_mod_zero (fun h => hu1 (Or.inl h)) (hpar ▸ ha_in.1)
        exact ⟨h1, t1, rfl, h0, .tree ha ta, by simp, hpar⟩
  obtain ⟨h1, t1, rfl, ht1_0, a1, ha1_mem, ha1_par⟩ := hend_tree q hx hy hqp hq_no_r hz hall
  obtain ⟨h2, t2, rfl, ht2_0, a2, ha2_mem, ha2_par⟩ := hend_tree q.reverse hy hx hqp.reverse
    (by simpa using hq_no_r)
    (by obtain ⟨z, hz1, hzx, hzy⟩ := hz; exact ⟨z, by simpa using hz1, hzy, hzx⟩)
    (fun z hz' hzy hzx => hall z (by simpa using hz') hzx hzy)
  have ha2_mem' : a2 ∈ q.support := by simpa using ha2_mem
  -- Depth function on `V N p` (valid on tree vertices).
  let vDepth : V N p → ℕ := fun v => match v with | .tree h t => treeDepth h t | _ => 0
  have hq_all_tree : ∀ v ∈ q.support, ∃ (h : Fin p) (t : Fin (2 ^ p)), v = .tree h t := by
    intro v hv
    by_cases hvx : v = .tree h1 t1
    · exact ⟨h1, t1, hvx⟩
    by_cases hvy : v = .tree h2 t2
    · exact ⟨h2, t2, hvy⟩
    have hvU := hall v hv hvx hvy
    cases v with
    | tree h t => exact ⟨h, t, rfl⟩
    | r => exact (hvU.2.1 rfl).elim
    | _ => cases hvU.1
  -- Take a vertex `z ∈ q.support` maximizing `vDepth`.
  let S : Finset (V N p) := q.support.toFinset
  have hSne : S.Nonempty := ⟨.tree h1 t1, List.mem_toFinset.mpr q.start_mem_support⟩
  obtain ⟨z, hzS, hz_max⟩ := S.exists_max_image vDepth hSne
  have hz_mem : z ∈ q.support := List.mem_toFinset.mp hzS
  obtain ⟨hz_h, hz_t, rfl⟩ := hq_all_tree z hz_mem
  have ha1_d : vDepth a1 = treeDepth h1 t1 + 1 := by
    have hdp := treeDepth_parent (N := N) h1 t1
    rw [← ha1_par] at hdp
    obtain ⟨ha', ta', heq⟩ := hq_all_tree a1 ha1_mem
    rw [heq] at hdp ⊢; exact hdp
  have ha2_d : vDepth a2 = treeDepth h2 t2 + 1 := by
    have hdp := treeDepth_parent (N := N) h2 t2
    rw [← ha2_par] at hdp
    obtain ⟨ha', ta', heq⟩ := hq_all_tree a2 ha2_mem'
    rw [heq] at hdp ⊢; exact hdp
  have hzx : V.tree (N := N) hz_h hz_t ≠ .tree h1 t1 := by
    intro he
    have := hz_max a1 (List.mem_toFinset.mpr ha1_mem)
    rw [he, ha1_d] at this; dsimp [vDepth] at this; omega
  have hzy : V.tree (N := N) hz_h hz_t ≠ .tree h2 t2 := by
    intro he
    have := hz_max a2 (List.mem_toFinset.mpr ha2_mem')
    rw [he, ha2_d] at this; dsimp [vDepth] at this; omega
  have hz_in := hall (.tree hz_h hz_t) hz_mem hzx hzy
  -- `z` has two distinct neighbors on `q`, both at smaller `treeDepth`, hence both children.
  obtain ⟨c1, c2, hc1_mem, hc2_mem, hc_ne, hadj1, hadj2⟩ :=
    path_internal_two_neighbors q hqp hz_mem hzx hzy
  have hc1_par : ∃ h' t', c1 = .tree h' t' ∧ treeParent (N := N) h' t' = .tree hz_h hz_t := by
    have hc1r : c1 ≠ .r := fun h => hq_no_r (h ▸ hc1_mem)
    obtain ⟨ha, hb, ta, tb, he1, he2, hpar | hpar⟩ := htree_adj hz_in hc1r hadj1
    · exfalso
      have hdp := treeDepth_parent (N := N) ha ta
      rw [← hpar] at hdp
      have hm := hz_max c1 (List.mem_toFinset.mpr hc1_mem)
      rw [he2] at hm; cases he1; dsimp [vDepth] at hm; omega
    · cases he1; exact ⟨hb, tb, he2, hpar.symm⟩
  have hc2_par : ∃ h' t', c2 = .tree h' t' ∧ treeParent (N := N) h' t' = .tree hz_h hz_t := by
    have hc2r : c2 ≠ .r := fun h => hq_no_r (h ▸ hc2_mem)
    obtain ⟨ha, hb, ta, tb, he1, he2, hpar | hpar⟩ := htree_adj hz_in hc2r hadj2
    · exfalso
      have hdp := treeDepth_parent (N := N) ha ta
      rw [← hpar] at hdp
      have hm := hz_max c2 (List.mem_toFinset.mpr hc2_mem)
      rw [he2] at hm; cases he1; dsimp [vDepth] at hm; omega
    · cases he1; exact ⟨hb, tb, he2, hpar.symm⟩
  obtain ⟨hc1_h, hc1_t, rfl, hpc1⟩ := hc1_par
  obtain ⟨hc2_h, hc2_t, rfl, hpc2⟩ := hc2_par
  -- Deduce `hz_t.val % 2 ^ hz_h.val = 0` and `1 ≤ hz_h.val` from two distinct children!
  have hz_mod0 : hz_t.val % 2 ^ hz_h.val = 0 ∧ 1 ≤ hz_h.val := by
    have hchild : ∀ (h' : Fin p) (t' : Fin (2 ^ p)),
        treeParent (N := N) h' t' = .tree hz_h hz_t →
        (h' = hz_h ∧ t'.val + 1 = hz_t.val ∧ hz_t.val % 2 ^ hz_h.val ≠ 0) ∨
        (h'.val + 1 = hz_h.val ∧ hz_t.val % 2 ^ hz_h.val = 0) := by
      intro h' t' hpar
      unfold treeParent at hpar
      split_ifs at hpar with hs hh
      · injection hpar with hh_eq ht_eq
        subst hh_eq
        have hpos := Nat.two_pow_pos h'.val
        have hmod1 : (t'.val + 1) % 2 ^ h'.val = t'.val % 2 ^ h'.val + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 ^ h'.val by omega), Nat.mod_eq_of_lt hs]
        have hteq : t'.val + 1 = hz_t.val := congrArg Fin.val ht_eq
        left; exact ⟨rfl, hteq, by rw [← hteq, hmod1]; omega⟩
      · injection hpar with hh_eq ht_eq
        have hh' : h'.val + 1 = hz_h.val := congrArg Fin.val hh_eq
        have hteq : (t'.val / 2 ^ (h'.val + 1)) * 2 ^ (h'.val + 1) = hz_t.val :=
          congrArg Fin.val ht_eq
        right; exact ⟨hh', by rw [← hteq, ← hh', Nat.mul_mod_left]⟩
    rcases hchild hc1_h hc1_t hpc1 with ⟨rfl, he1, hne0⟩ | ⟨hh1, hm0⟩
    · rcases hchild hc2_h hc2_t hpc2 with ⟨rfl, he2, _⟩ | ⟨_, hm0⟩
      · exact (hc_ne (congrArg (V.tree _) (Fin.ext (by omega)))).elim
      · exact (hne0 hm0).elim
    · exact ⟨hm0, by omega⟩
  have hzd : treeDepth hz_h hz_t = 2 ^ hz_h.val - 1 := by
    unfold treeDepth; rw [hz_mod0.1, add_zero]
  -- Every vertex on `q` has `t.val / 2 ^ hz_h.val = hz_t.val / 2 ^ hz_h.val`, and `h1, h2 < hz_h`.
  have hstep_div : ∀ {a b : V N p}, a ∈ q.support → b ∈ q.support → (HGraph hp lit).Adj a b →
      ∀ (ha hb : Fin p) (ta tb : Fin (2 ^ p)), a = .tree ha ta → b = .tree hb tb →
      ta.val / 2 ^ hz_h.val = tb.val / 2 ^ hz_h.val := by
    intro a b ha_m hb_m hab ha hb ta tb rfl rfl
    have hda : treeDepth ha ta ≤ 2 ^ hz_h.val - 1 := by
      have := hz_max (.tree ha ta) (List.mem_toFinset.mpr ha_m)
      dsimp [vDepth] at this; omega
    have hdb : treeDepth hb tb ≤ 2 ^ hz_h.val - 1 := by
      have := hz_max (.tree hb tb) (List.mem_toFinset.mpr hb_m)
      dsimp [vDepth] at this; omega
    have hpar_div : ∀ (h' h'' : Fin p) (t' t'' : Fin (2 ^ p)),
        treeParent (N := N) h' t' = .tree h'' t'' →
        treeDepth h'' t'' ≤ 2 ^ hz_h.val - 1 →
        t'.val / 2 ^ hz_h.val = t''.val / 2 ^ hz_h.val := by
      intro h' h'' t' t'' hpar hle
      have hdp := treeDepth_parent (N := N) h' t'
      rw [hpar] at hdp
      have hlt_h : h'.val < hz_h.val := by
        have hlt_td : treeDepth h' t' < 2 ^ hz_h.val - 1 := by omega
        by_contra hge; push Not at hge
        have hpow : 2 ^ hz_h.val ≤ 2 ^ h'.val := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hge
        unfold treeDepth at hlt_td; omega
      unfold treeParent at hpar
      split_ifs at hpar with hs hh
      · injection hpar with hh_eq ht_eq
        have hteq : t''.val = t'.val + 1 := (congrArg Fin.val ht_eq).symm
        rw [hteq, div_pow_of_lt hlt_h.le, div_pow_of_lt hlt_h.le]
        have hstep : (t'.val + 1) / 2 ^ h'.val = t'.val / 2 ^ h'.val := by
          have := Nat.div_add_mod t'.val (2 ^ h'.val)
          exact Nat.div_eq_of_lt_le (by rw [mul_comm]; omega)
            (by rw [Nat.add_mul, one_mul, mul_comm]; omega)
        rw [hstep]
      · injection hpar with hh_eq ht_eq
        have hteq : t''.val = (t'.val / 2 ^ (h'.val + 1)) * 2 ^ (h'.val + 1) :=
          (congrArg Fin.val ht_eq).symm
        rw [hteq, div_pow_of_lt (show h'.val + 1 ≤ hz_h.val by omega),
          div_pow_of_lt (show h'.val + 1 ≤ hz_h.val by omega),
          Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    have hpar_or :
        V.tree (N := N) hb tb = treeParent ha ta ∨ V.tree (N := N) ha ta = treeParent hb tb := by
      rcases hab.2 with h | h
      · rcases h with ⟨e1, _⟩ | ⟨_, e1, _⟩ | ⟨h', t', e1, e2⟩ | ⟨_, _, _, e1, _, _⟩ |
          ⟨_, e1, _⟩ | ⟨_, _, e1, _⟩ | ⟨_, _, _, _, e1, _, _⟩ | ⟨_, _, _, e1, _, _⟩ |
          ⟨_, _, _, e2⟩ | ⟨_, _, e1, _⟩
        all_goals try cases e1
        all_goals try cases e2
        exact Or.inl e2
      · rcases h with ⟨e1, _⟩ | ⟨_, e1, _⟩ | ⟨h', t', e1, e2⟩ | ⟨_, _, _, e1, _, _⟩ |
          ⟨_, e1, _⟩ | ⟨_, _, e1, _⟩ | ⟨_, _, _, _, e1, _, _⟩ | ⟨_, _, _, e1, _, _⟩ |
          ⟨_, _, _, e2⟩ | ⟨_, _, e1, _⟩
        all_goals try cases e1
        all_goals try cases e2
        exact Or.inr e2
    rcases hpar_or with hp1 | hp2
    · exact hpar_div ha hb ta tb hp1.symm hdb
    · exact (hpar_div hb ha tb ta hp2.symm hda).symm
  -- Any edge of `HGraph` between two `.tree` vertices is `treeParent` in one direction.
  have hwalk_div : ∀ {v0 v1 : V N p} (r : (HGraph hp lit).Walk v0 v1),
      (∀ w ∈ r.support, w ∈ q.support) →
      ∀ (ha hb : Fin p) (ta tb : Fin (2 ^ p)), v0 = .tree ha ta → v1 = .tree hb tb →
      ta.val / 2 ^ hz_h.val = tb.val / 2 ^ hz_h.val := by
    intro v0 v1 r
    induction r with
    | nil => intro _ ha hb ta tb e1 e2; rw [e1] at e2; cases e2; rfl
    | @cons v0 b v1 hvb r' ih =>
      intro hr ha hb ta tb rfl rfl
      obtain ⟨h_b, t_b, hb_eq⟩ := hq_all_tree b (hr b (by simp))
      have h1 := hstep_div (hr _ (by simp)) (hr b (by simp)) hvb ha h_b ta t_b rfl hb_eq
      have h2 := ih (fun w hw => hr w (by simp [hw])) h_b hb t_b tb hb_eq rfl
      exact h1.trans h2
  have hdiv1 : t1.val / 2 ^ hz_h.val = hz_t.val / 2 ^ hz_h.val :=
    hwalk_div (q.takeUntil (.tree hz_h hz_t) hz_mem)
      (fun w hw => (q.isSubwalk_takeUntil hz_mem).support_subset hw) h1 hz_h t1 hz_t rfl rfl
  have hdiv2 : t2.val / 2 ^ hz_h.val = hz_t.val / 2 ^ hz_h.val :=
    (hwalk_div (q.dropUntil (.tree hz_h hz_t) hz_mem)
      (fun w hw => (q.isSubwalk_dropUntil hz_mem).support_subset hw) hz_h h2 hz_t t2 rfl rfl).symm
  -- Depth bounds: `h1 < hz_h` and `h2 < hz_h`, and NOT both `= hz_h - 1`.
  have hh1_lt : h1.val < hz_h.val := by
    have hm := hz_max a1 (List.mem_toFinset.mpr ha1_mem)
    rw [ha1_d] at hm; dsimp [vDepth] at hm
    unfold treeDepth at hm; rw [ht1_0, add_zero] at hm
    by_contra hge; push Not at hge
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hge
    omega
  have hh2_lt : h2.val < hz_h.val := by
    have hm := hz_max a2 (List.mem_toFinset.mpr ha2_mem')
    rw [ha2_d] at hm; dsimp [vDepth] at hm
    unfold treeDepth at hm; rw [ht2_0, add_zero] at hm
    by_contra hge; push Not at hge
    have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hge
    omega
  have hnot_both : ¬ (h1.val + 1 = hz_h.val ∧ h2.val + 1 = hz_h.val) := by
    rintro ⟨eh1, eh2⟩
    have hpow : 2 ^ hz_h.val = 2 ^ h1.val * 2 := by rw [← eh1, pow_succ]
    have hheq : h1 = h2 := Fin.ext (by omega)
    subst hheq
    have ht_ne : t1.val ≠ t2.val := fun h => hxy (congrArg (V.tree h1) (Fin.ext h))
    have hq_ne : t1.val / 2 ^ h1.val ≠ t2.val / 2 ^ h1.val := by
      intro hq
      have d1 := Nat.div_add_mod t1.val (2 ^ h1.val)
      have d2 := Nat.div_add_mod t2.val (2 ^ h1.val)
      rw [ht1_0, add_zero, hq] at d1; rw [ht2_0, add_zero] at d2
      exact ht_ne (by omega)
    have hq1 : (t1.val / 2 ^ h1.val) / 2 = hz_t.val / 2 ^ hz_h.val := by
      rw [Nat.div_div_eq_div_mul, ← hpow, hdiv1]
    have hq2 : (t2.val / 2 ^ h1.val) / 2 = hz_t.val / 2 ^ hz_h.val := by
      rw [Nat.div_div_eq_div_mul, ← hpow, hdiv2]
    have hzu := hz_in.1
    dsimp only [inU'] at hzu
    rw [ite_eq_left hz_mod0.1] at hzu
    obtain ⟨j, hj, hjdiv⟩ := hzu
    have hj2 : (j.val / 2 ^ h1.val) / 2 = hz_t.val / 2 ^ hz_h.val := by
      rw [Nat.div_div_eq_div_mul, ← hpow, hjdiv]
    have hor : j.val / 2 ^ h1.val = t1.val / 2 ^ h1.val ∨
        j.val / 2 ^ h1.val = t2.val / 2 ^ h1.val := by omega
    rcases hor with he | he
    · apply hx; left; dsimp only [inU']; rw [ite_eq_left ht1_0]; exact ⟨j, hj, he⟩
    · apply hy; left; dsimp only [inU']; rw [ite_eq_left ht2_0]; exact ⟨j, hj, he⟩
  -- Length lower bound via `vDepth` along `q.takeUntil z` and `q.dropUntil z`!
  have hvDepth_lip : ∀ a b, (∃ h t, a = .tree h t) → (∃ h t, b = .tree h t) →
      (HGraph hp lit).Adj a b → vDepth b ≤ vDepth a + 1 := by
    rintro a b ⟨ha, ta, rfl⟩ ⟨hb, tb, rfl⟩ hab
    rcases hab.2 with h | h
    · rcases h with ⟨e1, _⟩ | ⟨_, e1, _⟩ | ⟨h', t', e1, e2⟩ | ⟨_, _, _, e1, _, _⟩ |
        ⟨_, e1, _⟩ | ⟨_, _, e1, _⟩ | ⟨_, _, _, _, e1, _, _⟩ | ⟨_, _, _, e1, _, _⟩ |
        ⟨_, _, _, e2⟩ | ⟨_, _, e1, _⟩
      all_goals try cases e1
      all_goals try cases e2
      have hdp := treeDepth_parent (N := N) ha ta; rw [← e2] at hdp; dsimp [vDepth]; omega
    · rcases h with ⟨e1, _⟩ | ⟨_, e1, _⟩ | ⟨h', t', e1, e2⟩ | ⟨_, _, _, e1, _, _⟩ |
        ⟨_, e1, _⟩ | ⟨_, _, e1, _⟩ | ⟨_, _, _, _, e1, _, _⟩ | ⟨_, _, _, e1, _, _⟩ |
        ⟨_, _, _, e2⟩ | ⟨_, _, e1, _⟩
      all_goals try cases e1
      all_goals try cases e2
      have hdp := treeDepth_parent (N := N) hb tb; rw [← e2] at hdp; dsimp [vDepth]; omega
  have hlen1 : vDepth (.tree hz_h hz_t) ≤ vDepth (.tree h1 t1) +
      (q.takeUntil (.tree hz_h hz_t) hz_mem).length := by
    have := lip_on_walk vDepth (fun w => ∃ h t, w = .tree h t)
      (fun a b ha hb hab => hvDepth_lip b a hb ha hab.symm)
      (q.takeUntil (.tree hz_h hz_t) hz_mem).reverse
      (fun w hw =>
        hq_all_tree w ((q.isSubwalk_takeUntil hz_mem).support_subset (by simpa using hw)))
    simpa [Walk.length_reverse] using this
  have hlen2 : vDepth (.tree hz_h hz_t) ≤ vDepth (.tree h2 t2) +
      (q.dropUntil (.tree hz_h hz_t) hz_mem).length :=
    lip_on_walk vDepth (fun w => ∃ h t, w = .tree h t)
      (fun a b ha hb hab => hvDepth_lip b a hb ha hab.symm)
      (q.dropUntil (.tree hz_h hz_t) hz_mem)
      (fun w hw => hq_all_tree w ((q.isSubwalk_dropUntil hz_mem).support_subset hw))
  have hsplit : q.length = (q.takeUntil (.tree hz_h hz_t) hz_mem).length +
      (q.dropUntil (.tree hz_h hz_t) hz_mem).length := by
    rw [← Walk.length_append, q.take_spec hz_mem]
  have hdu1 := dist_tree_u_le hp lit h1 t1
  have hdu2 := dist_tree_u_le hp lit h2 t2
  have htri : (HGraph hp lit).dist (.tree h1 t1) (.tree h2 t2) ≤
      (HGraph hp lit).dist (.tree h1 t1) .u + (HGraph hp lit).dist (.tree h2 t2) .u := by
    rw [SimpleGraph.dist_comm (u := V.tree h2 t2) (v := .u)]
    exact (hGraph_connected hp lit).dist_triangle
  have hd1 : treeDepth h1 t1 = 2 ^ h1.val - 1 := by unfold treeDepth; rw [ht1_0, add_zero]
  have hd2 : treeDepth h2 t2 = 2 ^ h2.val - 1 := by unfold treeDepth; rw [ht2_0, add_zero]
  have hpow_sum : 2 ^ h1.val + 2 ^ h2.val < 2 ^ hz_h.val := by
    have hle1 : 2 ^ (h1.val + 1) ≤ 2 ^ hz_h.val :=
      Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hh1_lt
    have hle2 : 2 ^ (h2.val + 1) ≤ 2 ^ hz_h.val :=
      Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hh2_lt
    have hp1 : 2 ^ (h1.val + 1) = 2 ^ h1.val + 2 ^ h1.val := by rw [pow_succ, mul_two]
    have hp2 : 2 ^ (h2.val + 1) = 2 ^ h2.val + 2 ^ h2.val := by rw [pow_succ, mul_two]
    by_cases e1 : h1.val + 1 = hz_h.val
    · have lt2 : h2.val + 2 ≤ hz_h.val := by omega
      have hle2' : 2 ^ (h2.val + 2) ≤ 2 ^ hz_h.val :=
        Nat.pow_le_pow_right (show 1 ≤ 2 by decide) lt2
      have hp2' : 2 ^ (h2.val + 2) = 2 ^ (h2.val + 1) + 2 ^ (h2.val + 1) := by
        rw [pow_succ, mul_two]
      have := Nat.two_pow_pos h2.val
      omega
    · have lt1 : h1.val + 2 ≤ hz_h.val := by omega
      have hle1' : 2 ^ (h1.val + 2) ≤ 2 ^ hz_h.val :=
        Nat.pow_le_pow_right (show 1 ≤ 2 by decide) lt1
      have hp1' : 2 ^ (h1.val + 2) = 2 ^ (h1.val + 1) + 2 ^ (h1.val + 1) := by
        rw [pow_succ, mul_two]
      have := Nat.two_pow_pos h1.val
      omega
  dsimp only [vDepth] at hlen1 hlen2
  rw [hzd, hd1] at hlen1; rw [hzd, hd2] at hlen2
  rw [hd1] at hdu1; rw [hd2] at hdu2
  have := Nat.two_pow_pos h1.val; have := Nat.two_pow_pos h2.val
  omega

private theorem converse_unsat_convex {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (A : Fin N → Bool)
    (hunsat : ∃ j : Fin (2 ^ p), ∀ s : Fin 3, A (lit j s).1 ≠ (lit j s).2) :
    IsGeodeticallyConvex (HGraph hp lit) {v | ¬ inU lit A v} := by
  classical
  let unsat : Fin (2 ^ p) → Prop := fun j => ∀ s : Fin 3, A (lit j s).1 ≠ (lit j s).2
  have hrU : inU lit A .r := Or.inl hunsat
  change IsGeodeticallyConvex (HGraph hp lit) ({v | inU lit A v} : Set (V N p))ᶜ
  apply convex_compl_of_excursion
  intro x y q hx hy hqp hz hall
  have hxy : x ≠ y := by
    intro he; subst he
    cases q with
    | nil =>
      obtain ⟨z, hz1, hz2⟩ := hz
      simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1
      exact hx (hz1 ▸ hz2)
    | cons _ q1 =>
      have hnd := hqp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 q1.end_mem_support
  have hfirst : ∀ {u1 u2 : V N p} (r : (HGraph hp lit).Walk u1 u2),
      ¬ inU lit A u1 → ¬ inU lit A u2 → r.IsPath →
      (∃ z ∈ r.support, inU lit A z) → (∀ z ∈ r.support, z ≠ u1 → z ≠ u2 → inU lit A z) →
      ∃ a ∈ r.support, inU lit A a ∧ (HGraph hp lit).Adj u1 a := by
    intro u1 u2 r hu1 hu2 hrp hrz hrall
    cases r with
    | nil =>
      obtain ⟨z, hz1, hz2⟩ := hrz
      simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1
      exact (hu1 (hz1 ▸ hz2)).elim
    | @cons u1 a u2 hua r1 =>
      have hay : a ≠ u2 := by
        intro he; subst he
        cases r1 with
        | nil =>
          obtain ⟨z, hz1, hz2⟩ := hrz
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hz1
          rcases hz1 with rfl | rfl
          · exact hu1 hz2
          · exact hu2 hz2
        | cons _ _ =>
          have hnd := hrp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.2.1 (Walk.end_mem_support _)
      exact ⟨a, by simp, hrall a (by simp) hua.ne.symm hay, hua⟩
  -- Case 1: `V.r ∈ q.support`.
  by_cases hrmem : V.r ∈ q.support
  · obtain ⟨a, _, haU, hxa⟩ := hfirst q hx hy hqp hz hall
    obtain ⟨b, _, hbU, hyb⟩ := hfirst q.reverse hy hx hqp.reverse
      (by obtain ⟨z, hz1, hz2⟩ := hz; exact ⟨z, by simpa using hz1, hz2⟩)
      (fun z hz' hzy hzx => hall z (by simpa using hz') hzx hzy)
    have hbx := (boundary_step_info hp lit A unsat rfl hrU hx haU hxa).1
    have hby := (boundary_step_info hp lit A unsat rfl hrU hy hbU hyb).1
    have hl1 : potR x ≤ (q.takeUntil .r hrmem).length := by
      have := lip_dist_le potR (potR_lip hp lit) (q.takeUntil .r hrmem)
      simp only [potR, zero_add] at this; exact this
    have hl2 : potR y ≤ (q.dropUntil .r hrmem).length := by
      have := lip_dist_le potR (potR_lip hp lit) (q.dropUntil .r hrmem).reverse
      simp only [potR, zero_add, Walk.length_reverse] at this; exact this
    have hsplit : q.length = (q.takeUntil .r hrmem).length + (q.dropUntil .r hrmem).length := by
      rw [← Walk.length_append, q.take_spec hrmem]
    have htri :
        (HGraph hp lit).dist x y ≤ (HGraph hp lit).dist x .u + (HGraph hp lit).dist y .u := by
      rw [SimpleGraph.dist_comm (u := y) (v := .u)]
      exact (hGraph_connected hp lit).dist_triangle
    have hstrict : (HGraph hp lit).dist x .u < potR x ∨ (HGraph hp lit).dist y .u < potR y := by
      by_contra hboth
      push Not at hboth
      obtain ⟨tx, rfl, htx0⟩ := hbx.2 (le_antisymm hboth.1 hbx.1)
      obtain ⟨ty, rfl, hty0⟩ := hby.2 (le_antisymm hboth.2 hby.1)
      have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
        have heq : (p - 1) + 1 = p := by omega
        calc 2 ^ p = 2 ^ ((p - 1) + 1) := by rw [heq]
          _ = 2 * 2 ^ (p - 1) := by rw [pow_succ, mul_comm]
      have hpos := Nat.two_pow_pos (p - 1)
      have hq_lt : ∀ t : Fin (2 ^ p), t.val / 2 ^ (p - 1) < 2 := fun t =>
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_eq t.isLt h2p)
      have ht_ne : tx.val ≠ ty.val := fun h => hxy (congrArg (V.tree _) (Fin.ext h))
      have hq_ne : tx.val / 2 ^ (p - 1) ≠ ty.val / 2 ^ (p - 1) := by
        intro hq
        have d1 := Nat.div_add_mod tx.val (2 ^ (p - 1))
        have d2 := Nat.div_add_mod ty.val (2 ^ (p - 1))
        rw [htx0, add_zero, hq] at d1; rw [hty0, add_zero] at d2; omega
      obtain ⟨j, hj⟩ := hunsat
      have hjlt := hq_lt j; have hqx := hq_lt tx; have hqy := hq_lt ty
      have hor : j.val / 2 ^ (p - 1) = tx.val / 2 ^ (p - 1) ∨
          j.val / 2 ^ (p - 1) = ty.val / 2 ^ (p - 1) :=
        (by intro a b c ha hb hc hbc; omega :
          ∀ a b c : ℕ, a < 2 → b < 2 → c < 2 → b ≠ c → a = b ∨ a = c)
          _ _ _ hjlt hqx hqy hq_ne
      rcases hor with he | he
      · apply hx; left; dsimp only [inU']; rw [ite_eq_left htx0]; exact ⟨j, hj, he⟩
      · apply hy; left; dsimp only [inU']; rw [ite_eq_left hty0]; exact ⟨j, hj, he⟩
    omega
  -- Now `V.r ∉ q.support`, so no `pathD` vertex lies on `q`.
  have hnoD := no_pathD_without_r hp lit A q hx hy hqp hrmem
  -- Case 2: some unsatisfied leaf `leaf hp j ∈ q.support`.
  by_cases hleaf_mem : ∃ j : Fin (2 ^ p), leaf hp j ∈ q.support ∧ unsat j
  · obtain ⟨j, hj_mem, hj_unsat⟩ := hleaf_mem
    have hjlx : leaf hp j ≠ x := fun h => hx (h ▸ Or.inl ((inU'_leaf hp unsat j).mpr hj_unsat))
    have hjly : leaf hp j ≠ y := fun h => hy (h ▸ Or.inl ((inU'_leaf hp unsat j).mpr hj_unsat))
    have hpart_lt' : ∀ {u0 : V N p} (r : (HGraph hp lit).Walk u0 (leaf hp j)),
        ¬ inU lit A u0 → r.IsPath → (∀ z ∈ r.support, z ∈ q.support) →
        (∀ z ∈ r.support, z ≠ u0 → inU lit A z) →
        (HGraph hp lit).dist u0 .u < r.length := by
      intro u0 r hu0 hrp hrsub hrin
      cases r with
      | nil => exact (hu0 (Or.inl ((inU'_leaf hp unsat j).mpr hj_unsat))).elim
      | @cons u0 a _ hua r1 =>
        have haU : inU lit A a := hrin a (by simp) hua.ne.symm
        have har : a ≠ .r := fun h => hrmem (h ▸ hrsub a (by simp))
        have haD : ∀ i pos k, a ≠ .pathD i pos k := fun i pos k h =>
          hnoD i pos k (h ▸ hrsub a (by simp))
        have hstep := (boundary_step_info hp lit A unsat rfl hrU hu0 haU hua).2 har haD
        have hlip : potLeaf (N := N) unsat a ≤ potLeaf (N := N) unsat (leaf hp j) + r1.length :=
          lip_on_walk (potLeaf (N := N) unsat)
            (fun w => inU lit A w ∧ w ≠ .r ∧ ∀ i pos k, w ≠ .pathD i pos k)
            (fun v1 v2 hv1 hv2 hadj =>
              potLeaf_lip_on_U hp lit A unsat rfl hv1.1 hv2.1 hv1.2.1 hv2.2.1 hv1.2.2 hv2.2.2 hadj)
            r1 fun w hw => by
              have hwm : w ∈ q.support := hrsub w (by simp [hw])
              have hwu : w ≠ u0 := by
                intro he; subst he
                have hnd := hrp.support_nodup
                simp only [Walk.support_cons, List.nodup_cons] at hnd
                exact hnd.1 hw
              exact ⟨hrin w (by simp [hw]) hwu, fun h => hrmem (h ▸ hwm),
                fun i pos k h => hnoD i pos k (h ▸ hwm)⟩
        have hpl : potLeaf (N := N) unsat (leaf hp j) = 0 := by
          simp [potLeaf, leaf, treeDepth, Nat.mod_one]
        rw [Walk.length_cons]; omega
    have hl1 := hpart_lt' (q.takeUntil (leaf hp j) hj_mem) hx
      (hqp.takeUntil hj_mem) (fun w hw => (q.isSubwalk_takeUntil hj_mem).support_subset hw)
      (fun w hw hwx => hall w ((q.isSubwalk_takeUntil hj_mem).support_subset hw) hwx fun hwy => by
        rw [hwy] at hw
        have : ∀ {a b c : V N p} (p1 : (HGraph hp lit).Walk a b) (p2 : (HGraph hp lit).Walk b c),
            (p1.append p2).IsPath → b ≠ c → c ∉ p1.support := by
          intro a b c p1
          induction p1 with
          | nil =>
            intro p2 _ hbc hc
            simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
            exact hbc hc.symm
          | @cons a d b had p1' ih =>
            intro p2 hp12 hbc hc
            simp only [Walk.support_cons, List.mem_cons] at hc
            rcases hc with rfl | hc'
            · have hnd := hp12.support_nodup
              simp only [Walk.cons_append, Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (Walk.end_mem_support _)
            · exact ih p2 (by simpa [Walk.cons_append] using hp12.of_cons) hbc hc'
        exact this (q.takeUntil (leaf hp j) hj_mem) (q.dropUntil (leaf hp j) hj_mem)
          (by rwa [q.take_spec hj_mem]) hjly hw)
    have hl2 := hpart_lt' (q.dropUntil (leaf hp j) hj_mem).reverse hy
      (hqp.dropUntil hj_mem).reverse
      (fun w hw => (q.isSubwalk_dropUntil hj_mem).support_subset (by simpa using hw))
      (fun w hw hwy => hall w ((q.isSubwalk_dropUntil hj_mem).support_subset (by simpa using hw))
        (fun hwx => by
          rw [hwx] at hw
          have : ∀ {a b c : V N p} (p1 : (HGraph hp lit).Walk a b) (p2 : (HGraph hp lit).Walk b c),
              (p1.append p2).IsPath → a ≠ b → a ∉ p2.support := by
            intro a b c p1 p2 hp12 hab ha
            cases p1 with
            | nil => exact hab rfl
            | cons _ p1' =>
              have hnd := hp12.support_nodup
              simp only [Walk.cons_append, Walk.support_cons, List.nodup_cons] at hnd
              exact hnd.1 (by
                rw [Walk.mem_support_append_iff]
                exact Or.inr ha)
          exact this (q.takeUntil (leaf hp j) hj_mem) (q.dropUntil (leaf hp j) hj_mem)
            (by rwa [q.take_spec hj_mem]) hjlx.symm (by simpa using hw)) hwy)
    rw [Walk.length_reverse] at hl2
    have hsplit : q.length = (q.takeUntil (leaf hp j) hj_mem).length +
        (q.dropUntil (leaf hp j) hj_mem).length := by
      rw [← Walk.length_append, q.take_spec hj_mem]
    have htri :
        (HGraph hp lit).dist x y ≤ (HGraph hp lit).dist x .u + (HGraph hp lit).dist y .u := by
      rw [SimpleGraph.dist_comm (u := y) (v := .u)]
      exact (hGraph_connected hp lit).dist_triangle
    omega
  -- Case 3: `V.r ∉ q.support`, no `pathD`, no unsatisfied leaf on `q`.
  push Not at hleaf_mem
  have hno_leaf_int : ∀ z ∈ q.support, z ≠ x → z ≠ y → ∀ j, z ≠ leaf hp j := by
    intro z hzm hzx hzy j hzj
    subst hzj
    rcases hall (leaf hp j) hzm hzx hzy with hU' | ⟨_, _, _, hD⟩ | ⟨_, hZ⟩
    · exact hleaf_mem j hzm ((inU'_leaf hp unsat j).mp hU')
    · cases hD
    · cases hZ
  -- Any two adjacent internal vertices stay in the same component (`inU'` or one `inZ lit A i`).
  have hsame_comp : ∀ {a b : V N p},
      a ∈ q.support → b ∈ q.support → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      (HGraph hp lit).Adj a b →
      (inU' (N := N) unsat a → inU' (N := N) unsat b) ∧
      (∀ i, inZ lit A i a → inZ lit A i b) := by
    intro a b ham hbm hax hay hbx hby hab
    have haU := hall a ham hax hay
    have hbU := hall b hbm hbx hby
    have har : a ≠ .r := fun h => hrmem (h ▸ ham)
    have hbr : b ≠ .r := fun h => hrmem (h ▸ hbm)
    have haD : ∀ i pos k, a ≠ .pathD i pos k := fun i pos k h => hnoD i pos k (h ▸ ham)
    have hbD : ∀ i pos k, b ≠ .pathD i pos k := fun i pos k h => hnoD i pos k (h ▸ hbm)
    have hanl := hno_leaf_int a ham hax hay
    have hbnl := hno_leaf_int b hbm hbx hby
    -- Any internal vertex is either in `inU'` or in `inZ lit A i` for some `i` (never both).
    have hno_cross : ∀ (v1 v2 : V N p), (inU' (N := N) unsat v1 ∧ v1 ≠ .r ∧ ∀ j, v1 ≠ leaf hp j) →
        (∃ i, inZ lit A i v2) → ¬ (HGraph hp lit).Adj v1 v2 := by
      intro v1 v2 ⟨hv1U, hv1r, hv1nl⟩ ⟨i, hv2Z⟩ h
      have hv1t : ∃ h' t', v1 = .tree h' t' := by
        cases v1 with
        | tree h' t' => exact ⟨h', t', rfl⟩
        | r => exact (hv1r rfl).elim
        | _ => cases hv1U
      obtain ⟨h', t', rfl⟩ := hv1t
      rcases h.2 with h | h
      · rcases h with ⟨e1, _⟩ | ⟨_, e1, _⟩ | ⟨_, _, e1, e2⟩ | ⟨_, _, _, e1, _, _⟩ | ⟨_, e1, _⟩ |
          ⟨_, _, e1, _⟩ | ⟨_, _, _, _, e1, _, _⟩ | ⟨_, _, _, e1, _, _⟩ | ⟨j, _, e1, _⟩ |
          ⟨_, _, e1, _⟩
        all_goals cases e1
        · unfold treeParent at e2; split_ifs at e2 <;> (rw [e2] at hv2Z; cases hv2Z)
        · exact hv1nl _ rfl
      · rcases h with ⟨_, e2⟩ | ⟨j, _, e2⟩ | ⟨_, _, e1, _⟩ | ⟨_, _, _, _, e2, _⟩ | ⟨_, _, e2⟩ |
          ⟨_, _, _, e2⟩ | ⟨_, _, _, _, _, e2, _⟩ | ⟨_, _, _, _, e2, _⟩ | ⟨_, _, _, e2⟩ |
          ⟨_, _, _, e2⟩
        all_goals try cases e2
        · exact hv1nl _ rfl
        · rw [e1] at hv2Z; cases hv2Z
    have hsameZ : ∀ (i i' : Fin N) (v1 v2 : V N p),
        inZ lit A i v1 → inZ lit A i' v2 → (HGraph hp lit).Adj v1 v2 → i = i' := by
      intro i i' v1 v2 h1 h2 h
      rcases h.2 with h | h
      · rcases h with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨i0, _, _, rfl, rfl, _⟩ |
          ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, rfl, rfl, _⟩ |
          ⟨_, _, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
        all_goals try exact False.elim h1
        all_goals try exact False.elim h2
        · exact h1.1.symm.trans h2.1
        · exact h1.1.symm.trans h2.1
      · rcases h with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨i0, _, _, rfl, rfl, _⟩ |
          ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, rfl, rfl, _⟩ |
          ⟨_, _, rfl, rfl⟩ | ⟨j, s, rfl, rfl⟩
        all_goals try exact False.elim h1
        all_goals try exact False.elim h2
        · exact h1.1.symm.trans h2.1
        · exact h1.1.symm.trans h2.1
    constructor
    · intro haU'
      rcases hbU with hbU' | ⟨i, pos, k, hb⟩ | ⟨i, hbZ⟩
      · exact hbU'
      · exact (hbD i pos k hb).elim
      · exact (hno_cross a b ⟨haU', har, hanl⟩ ⟨i, hbZ⟩ hab).elim
    · intro i haZ
      rcases hbU with hbU' | ⟨i', pos, k, hb⟩ | ⟨i', hbZ⟩
      · exact (hno_cross b a ⟨hbU', hbr, hbnl⟩ ⟨i, haZ⟩ hab.symm).elim
      · exact (hbD i' pos k hb).elim
      · rwa [hsameZ i i' a b haZ hbZ hab]
  -- Peel first step `x → a` and propagate `inU'` or `inZ lit A i` to all internal vertices.
  cases q with
  | nil =>
    obtain ⟨z, hz1, hz2⟩ := hz
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz1
    exact (hx (hz1 ▸ hz2)).elim
  | @cons x a y hxa q1 =>
    have hay : a ≠ y := by
      intro he; subst he
      cases q1 with
      | nil =>
        obtain ⟨z, hz1, hz2⟩ := hz
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz1
        rcases hz1 with rfl | rfl
        · exact hx hz2
        · exact hy hz2
      | cons _ _ =>
        have hnd := hqp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.2.1 (Walk.end_mem_support _)
    have haU : inU lit A a := hall a (by simp) hxa.ne.symm hay
    have hprop : ∀ (P : V N p → Prop),
        (∀ v1 v2, v1 ∈ (Walk.cons hxa q1).support → v2 ∈ (Walk.cons hxa q1).support →
          v1 ≠ x → v1 ≠ y → v2 ≠ x → v2 ≠ y → (HGraph hp lit).Adj v1 v2 → P v1 → P v2) →
        P a → ∀ z ∈ (Walk.cons hxa q1).support, z ≠ x → z ≠ y → P z := by
      intro P hstep hPa
      have hgen' : ∀ {u0 uend : V N p} (r : (HGraph hp lit).Walk u0 uend) (Sq : List (V N p)),
          (∀ v1 v2, v1 ∈ Sq → v2 ∈ Sq → v1 ≠ x → v1 ≠ uend → v2 ≠ x → v2 ≠ uend →
            (HGraph hp lit).Adj v1 v2 → P v1 → P v2) →
          r.IsPath → (∀ w ∈ r.support, w ∈ Sq) → (∀ w ∈ r.support, w ≠ x) →
          P u0 → u0 ≠ uend → ∀ z ∈ r.support, z ≠ uend → P z := by
        intro u0 uend r
        induction r with
        | nil =>
          intro _ _ _ _ _ _ _ z hz' hzy
          simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz'
          exact (hzy hz').elim
        | @cons u0 b uend hub r' ih =>
          intro Sq hst hrp hrsub hrx hPu hu0y z hz' hzy
          simp only [Walk.support_cons, List.mem_cons] at hz'
          rcases hz' with rfl | hz'
          · exact hPu
          · by_cases hby : b = uend
            · subst hby
              cases r' with
              | nil =>
                simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz'
                exact (hzy hz').elim
              | cons _ _ =>
                have hnd := hrp.support_nodup
                simp only [Walk.support_cons, List.nodup_cons] at hnd
                exact (hnd.2.1 (Walk.end_mem_support _)).elim
            · have hPb : P b := hst u0 b (hrsub u0 (by simp)) (hrsub b (by simp))
                (hrx u0 (by simp)) hu0y (hrx b (by simp)) hby hub hPu
              exact ih Sq hst hrp.of_cons (fun w hw => hrsub w (by simp [hw]))
                (fun w hw => hrx w (by simp [hw])) hPb hby z hz' hzy
      intro z hz' hzx hzy
      simp only [Walk.support_cons, List.mem_cons] at hz'
      exact hgen' q1 (Walk.cons hxa q1).support hstep hqp.of_cons
        (fun w hw => by simp [hw]) (fun w hw hwx => by
          have hnd := hqp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1 (hwx ▸ hw)) hPa hay z (hz'.resolve_left hzx) hzy
    rcases haU with haU' | ⟨i, pos, k, haD⟩ | ⟨i, haZ⟩
    · have hallU' := hprop (inU' (N := N) unsat)
        (fun v1 v2 h1 h2 hx1 hy1 hx2 hy2 hadj => (hsame_comp h1 h2 hx1 hy1 hx2 hy2 hadj).1) haU'
      exact tree_excursion_len hp lit A hrU (Walk.cons hxa q1) hx hy hqp
        (fun z hzm hzx hzy => ⟨hallU' z hzm hzx hzy, fun h => hrmem (h ▸ hzm),
          hno_leaf_int z hzm hzx hzy⟩)
        ⟨a, by simp, hxa.ne.symm, hay⟩
    · exact (hnoD i pos k (haD ▸ by simp)).elim
    · have hallZ := hprop (inZ lit A i)
        (fun v1 v2 h1 h2 hx1 hy1 hx2 hy2 hadj => (hsame_comp h1 h2 hx1 hy1 hx2 hy2 hadj).2 i) haZ
      exact zSet_excursion_len hp lit A i (Walk.cons hxa q1) hx hy hqp hallZ ⟨a, by simp, haZ⟩

private theorem converse_hull {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool)
    (h : ∃ S : Finset (V N p), S.card ≤ N + 1 ∧
      ∀ C : Set (V N p), ↑S ⊆ C → IsGeodeticallyConvex (HGraph hp lit) C → C = Set.univ) :
    FormulaSat N p lit := by
  classical
  obtain ⟨S, hcard, hS⟩ := h
  have hu' : V.u' ∈ S := u'_mem_hull hp lit hS
  have hW : ∀ i : Fin N, ∃ w ∈ S, w ∈ WSet i := fun i => wSet_inter_hull hp lit hS i
  choose w hwS hwW using hW
  -- Show `S = insert V.u' (Finset.univ.image w)` by cardinality!
  have hw_inj : Function.Injective w := by
    intro i j hij
    have hi := hwW i
    have hj := hwW j
    rw [hij] at hi
    simp only [WSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with h | h | h | h | h <;> rw [h] at hj <;>
      rcases hj with h2 | h2 | h2 | h2 | h2 <;> cases h2 <;> rfl
  have hu'_not : V.u' ∉ Finset.univ.image w := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi
    have hwi := hwW i
    rw [hi] at hwi
    simp [WSet] at hwi
  let T : Finset (V N p) := insert V.u' (Finset.univ.image w)
  have hT_sub : T ⊆ S := by
    intro v hv
    simp only [T, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hv
    rcases hv with rfl | ⟨i, rfl⟩
    · exact hu'
    · exact hwS i
  have hT_card : T.card = N + 1 := by
    rw [Finset.card_insert_of_notMem hu'_not, Finset.card_image_of_injective _ hw_inj]
    simp
  have hST : S = T := (Finset.eq_of_subset_of_card_le hT_sub (by omega)).symm
  -- Define truth assignment `A i := decide (w i ∈ {a1, a2, v1})`.
  let A : Fin N → Bool := fun i =>
    decide (w i = .var i .a1 ∨ w i = .var i .a2 ∨ w i = .var i .v1)
  refine ⟨A, ?_⟩
  by_contra hnot
  push Not at hnot
  have hconv := converse_unsat_convex hp lit A hnot
  have hS_sub : (S : Set (V N p)) ⊆ {v | ¬ inU lit A v} := by
    intro v hv
    rw [hST] at hv
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
      true_and] at hv
    rcases hv with rfl | ⟨i, rfl⟩
    · rintro (h | ⟨_, _, _, h⟩ | ⟨_, h⟩) <;> simp [inU', inZ] at h
    · rintro (h | ⟨_, _, _, h⟩ | ⟨i', hi'⟩)
      · have hwi := hwW i
        simp only [WSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
        rcases hwi with he | he | he | he | he <;> rw [he] at h <;> cases h
      · have hwi := hwW i
        simp only [WSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
        rcases hwi with he | he | he | he | he <;> rw [he] at h <;> cases h
      · have hwi := hwW i
        simp only [WSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hwi
        rcases hwi with he | he | he | he | he
        · rw [he] at hi'; obtain ⟨rfl, hp'⟩ := hi'
          have hAi : A i = true := by simp [A, he]
          simp [hAi] at hp'
        · rw [he] at hi'; obtain ⟨rfl, hp'⟩ := hi'
          have hAi : A i = true := by simp [A, he]
          simp [hAi] at hp'
        · rw [he] at hi'; obtain ⟨rfl, hp'⟩ := hi'
          cases A i <;> simp at hp'
        · rw [he] at hi'; obtain ⟨rfl, hp'⟩ := hi'
          have hAi : A i = false := by simp [A, he]
          simp [hAi] at hp'
        · rw [he] at hi'; obtain ⟨rfl, hp'⟩ := hi'
          have hAi : A i = false := by simp [A, he]
          simp [hAi] at hp'
  have huniv := hS _ hS_sub hconv
  have hr_mem : V.r ∈ ({v | ¬ inU lit A v} : Set (V N p)) := by rw [huniv]; trivial
  exact hr_mem (Or.inl hnot)

theorem hull_iff_formulaSat {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) :
    (∃ S : Finset (V N p), S.card ≤ N + 1 ∧
      ∀ C : Set (V N p), ↑S ⊆ C → IsGeodeticallyConvex (HGraph hp lit) C → C = Set.univ) ↔
    FormulaSat N p lit :=
  ⟨converse_hull hp lit, forward_hull hp lit⟩


theorem VarPart.toNat_a5 : VarPart.a5.toNat = 4 := by rfl
theorem VarPart.toNat_b5 : VarPart.b5.toNat = 9 := by rfl
theorem VarPart.toNat_v3 : VarPart.v3.toNat = 12 := by rfl
theorem VarPart.pole_true : VarPart.pole true = .a5 := by rfl
theorem VarPart.pole_false : VarPart.pole false = .b5 := by rfl

theorem varPart_adj_iff_mem (p1 p2 : VarPart) :
    ((p1.toNat, p2.toNat) ∈ [(0, 1), (0, 2), (1, 10), (2, 3), (2, 4), (3, 11),
      (5, 6), (5, 7), (6, 10), (7, 8), (7, 9), (8, 11), (10, 11), (11, 12)] ∨
     (p2.toNat, p1.toNat) ∈ [(0, 1), (0, 2), (1, 10), (2, 3), (2, 4), (3, 11),
      (5, 6), (5, 7), (6, 10), (7, 8), (7, 9), (8, 11), (10, 11), (11, 12)]) ↔ p1.adj p2 := by
  cases p1 <;> cases p2 <;> simp [VarPart.toNat, VarPart.adj]

theorem leaf_eq {N p : ℕ} (hp : 4 ≤ p) (j : Fin (2 ^ p)) :
    leaf (N := N) hp j = V.tree ⟨0, by omega⟩ j := by rfl

theorem treeParent_step {N p : ℕ} (h : Fin p) (t : Fin (2 ^ p))
    (hs : t.val % 2 ^ h.val + 1 < 2 ^ h.val) :
    treeParent (N := N) h t = V.tree h ⟨t.val + 1, tree_step_lt h t hs⟩ := by
  unfold treeParent; exact dite_eq_left hs

theorem treeParent_up {N p : ℕ} (h : Fin p) (t : Fin (2 ^ p))
    (hs : ¬ t.val % 2 ^ h.val + 1 < 2 ^ h.val) (hh : h.val + 1 < p) :
    treeParent (N := N) h t = V.tree ⟨h.val + 1, hh⟩
      ⟨(t.val / 2 ^ (h.val + 1)) * 2 ^ (h.val + 1),
        lt_of_le_of_lt (Nat.div_mul_le_self _ _) t.isLt⟩ := by
  unfold treeParent; rw [dite_eq_right hs, dite_eq_left hh]

theorem treeParent_root {N p : ℕ} (h : Fin p) (t : Fin (2 ^ p))
    (hs : ¬ t.val % 2 ^ h.val + 1 < 2 ^ h.val) (hh : ¬ h.val + 1 < p) :
    treeParent (N := N) h t = V.r := by
  unfold treeParent; rw [dite_eq_right hs, dite_eq_right hh]

theorem hAdj_iff {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (x y : V N p) :
    HAdj hp lit x y ↔
      (x = .u ∧ y = .u') ∨
      (∃ j : Fin (2 ^ p), x = .u ∧ y = leaf hp j) ∨
      (∃ (h : Fin p) (t : Fin (2 ^ p)), x = .tree h t ∧ y = treeParent h t) ∨
      (∃ (i : Fin N) (p1 p2 : VarPart), x = .var i p1 ∧ y = .var i p2 ∧ p1.adj p2) ∨
      (∃ i : Fin N, x = .u ∧ y = .var i .v3) ∨
      (∃ (i : Fin N) (pos : Bool), x = .var i (VarPart.pole pos) ∧
        y = .pathD i pos ⟨0, by have := Nat.pow_le_pow_right (show 1 ≤ 2 by decide) hp; omega⟩) ∨
      (∃ (i : Fin N) (pos : Bool) (k k' : Fin (2 ^ p - 4)),
        x = .pathD i pos k ∧ y = .pathD i pos k' ∧ k'.val = k.val + 1) ∨
      (∃ (i : Fin N) (pos : Bool) (k : Fin (2 ^ p - 4)),
        x = .r ∧ y = .pathD i pos k ∧ k.val + 1 = 2 ^ p - 4) ∨
      (∃ (j : Fin (2 ^ p)) (s : Fin 3), x = leaf hp j ∧ y = .y j s) ∨
      (∃ (j : Fin (2 ^ p)) (s : Fin 3),
        x = .var (lit j s).1 (VarPart.pole (lit j s).2) ∧ y = .y j s) := by
  rfl

theorem hGraph_adj_iff {N p : ℕ} (hp : 4 ≤ p)
    (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) (a b : V N p) :
    (HGraph hp lit).Adj a b ↔ a ≠ b ∧ (HAdj hp lit a b ∨ HAdj hp lit b a) := by
  rfl

theorem formulaSat_iff {N p : ℕ} (lit : Fin (2 ^ p) → Fin 3 → Fin N × Bool) :
    FormulaSat N p lit ↔ ∃ A : Fin N → Bool, ∀ j : Fin (2 ^ p), ∃ s : Fin 3,
      A (lit j s).1 = (lit j s).2 := by
  rfl

end MetaMathlibExt.Complexity.NPComplete.HullNumberBipartite.Internal
