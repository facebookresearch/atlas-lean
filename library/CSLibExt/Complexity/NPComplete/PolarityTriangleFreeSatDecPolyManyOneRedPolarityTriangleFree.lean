/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Complexity.NPComplete.PolarityTriangleFreeDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to polarity on triangle-free graphs

The reduction starts from 3-colorability. A three-vertex path selects a color at each
source vertex. Four-cycles copy these choices to separate ports, and an edge between
ports forbids both endpoints of a source edge from selecting the same color. Two
disjoint paths force the complete multipartite side to be independent. The construction
emits the edge list using polynomial-time operations on encoded lists.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open SimpleGraph

private abbrev Vertex := ℕ × ℕ
private abbrev Edges := List (ℕ × ℕ)
private abbrev Wires := List (Vertex × Vertex)

private def hub (i k : ℕ) : Vertex := (i, k)
private def pad (i k : ℕ) : Vertex := (i, 3 + k)
private def port (j k b : ℕ) : Vertex := (j, 6 + 2 * k + b)
private def joint (j k b t : ℕ) : Vertex := (j, 12 + 4 * k + 2 * b + t)

private def endpoint (e : ℕ × ℕ) (b : ℕ) : ℕ := if b = 0 then e.1 else e.2

private def path (v : ℕ → Vertex) : Wires := [(v 0, v 1), (v 1, v 2)]

private def squareEdges (e : ℕ × ℕ) (j k b : ℕ) : Wires :=
  (List.range 2).flatMap fun t =>
    [(hub (endpoint e b) k, joint j k b t), (port j k b, joint j k b t)]

private def colorEdges (e : ℕ × ℕ) (j k : ℕ) : Wires :=
  (port j k 0, port j k 1) :: (List.range 2).flatMap (squareEdges e j k)

private def edgeCell (r : (ℕ × ℕ) × ℕ) : Wires :=
  (List.range 3).flatMap (colorEdges r.1 r.2)

private def wires (n : ℕ) (es : Edges) : Wires :=
  ((List.range n).flatMap (fun i => path (hub i)) ++
    (List.range 2).flatMap (fun i => path (pad i))) ++ es.zipIdx.flatMap edgeCell

private def code (v : Vertex) : ℕ := 24 * v.1 + v.2
private def decode (x : ℕ) : Vertex := (x / 24, x % 24)

private theorem decode_code {v : Vertex} (h : v.2 < 24) : decode (code v) = v := by
  rcases v with ⟨i, k⟩
  simp only [decode, code, Prod.mk.injEq]
  omega

private theorem code_decode (x : ℕ) : code (decode x) = x := by
  simp only [code, decode]
  omega

private def rows (n : ℕ) (es : Edges) : ℕ := n + es.length + 2

private def instanceOf (n : ℕ) (es : Edges) : PolarityTriangleFreeInstance :=
  (24 * rows n es, (wires n es).map (Prod.map code code))

private inductive Arc (n : ℕ) (es : Edges) : Vertex → Vertex → Prop
  | hubPath {i k : ℕ} (hi : i < n) (hk : k < 2) :
      Arc n es (hub i k) (hub i (k + 1))
  | padPath {i k : ℕ} (hi : i < 2) (hk : k < 2) :
      Arc n es (pad i k) (pad i (k + 1))
  | link {e : ℕ × ℕ} {j k : ℕ} (he : (e, j) ∈ es.zipIdx) (hk : k < 3) :
      Arc n es (port j k 0) (port j k 1)
  | fromHub {e : ℕ × ℕ} {j k b t : ℕ} (he : (e, j) ∈ es.zipIdx)
      (hk : k < 3) (hb : b < 2) (ht : t < 2) :
      Arc n es (hub (endpoint e b) k) (joint j k b t)
  | fromPort {e : ℕ × ℕ} {j k b t : ℕ} (he : (e, j) ∈ es.zipIdx)
      (hk : k < 3) (hb : b < 2) (ht : t < 2) :
      Arc n es (port j k b) (joint j k b t)

private theorem mem_path {v : ℕ → Vertex} {a b : Vertex} :
    (a, b) ∈ path v ↔ ∃ k < 2, a = v k ∧ b = v (k + 1) := by
  simp only [path, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (h | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
  · rintro ⟨k, hk, ha, hb⟩
    have h : k = 0 ∨ k = 1 := by omega
    rcases h with rfl | rfl
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩

private theorem mem_wire {n : ℕ} {es : Edges} {a b : Vertex} :
    (a, b) ∈ wires n es ↔ Arc n es a b := by
  simp only [wires, List.mem_append, List.mem_flatMap, List.mem_range, mem_path]
  constructor
  · rintro ((⟨i, hi, k, hk, rfl, rfl⟩ | ⟨i, hi, k, hk, rfl, rfl⟩) |
      ⟨⟨e, j⟩, he, hc⟩)
    · exact .hubPath hi hk
    · exact .padPath hi hk
    simp only [edgeCell, colorEdges, List.mem_flatMap, List.mem_range, List.mem_cons,
      Prod.mk.injEq, squareEdges, List.not_mem_nil, or_false] at hc
    rcases hc with ⟨k, hk, (⟨rfl, rfl⟩ | ⟨s, hs, t, ht, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)⟩
    · exact .link he hk
    · exact .fromHub he hk hs ht
    · exact .fromPort he hk hs ht
  · intro h
    have inCell {e : ℕ × ℕ} {j k : ℕ} (he : (e, j) ∈ es.zipIdx) (hk : k < 3)
        {a b : Vertex} (h : (a, b) ∈ colorEdges e j k) :
        ∃ r ∈ es.zipIdx, (a, b) ∈ edgeCell r :=
      ⟨(e, j), he, List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, h⟩⟩
    cases h with
    | hubPath hi hk => exact Or.inl (Or.inl ⟨_, hi, _, hk, rfl, rfl⟩)
    | padPath hi hk => exact Or.inl (Or.inr ⟨_, hi, _, hk, rfl, rfl⟩)
    | link he hk => exact Or.inr (inCell he hk (by simp [colorEdges]))
    | fromHub he hk hb ht =>
      exact Or.inr (inCell he hk (by simp only [colorEdges, squareEdges, List.mem_cons,
        List.mem_flatMap, List.mem_range]; exact Or.inr ⟨_, hb, _, ht, Or.inl rfl⟩))
    | fromPort he hk hb ht =>
      exact Or.inr (inCell he hk (by simp only [colorEdges, squareEdges, List.mem_cons,
        List.mem_flatMap, List.mem_range]; exact Or.inr ⟨_, hb, _, ht, Or.inr (Or.inl rfl)⟩))

private theorem Arc.tags {n : ℕ} {es : Edges} {a b : Vertex} (h : Arc n es a b) :
    a.2 < b.2 ∧ b.2 < 24 := by
  cases h <;> simp only [hub, pad, port, joint] <;> omega

private theorem Arc.bounds {n : ℕ} {es : Edges} {a b : Vertex}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (h : Arc n es a b) :
    a.1 < rows n es ∧ b.1 < rows n es := by
  cases h with
  | hubPath hi _ => simp only [hub, rows]; omega
  | padPath hi _ => simp only [pad, rows]; omega
  | link h _ | fromPort h _ _ _ =>
    have hj := List.snd_lt_of_mem_zipIdx h
    simp only [port, joint, rows] at *
    omega
  | fromHub h _ _ _ =>
    have hj := List.snd_lt_of_mem_zipIdx h
    have hv := he _ (List.mem_iff_getElem?.mpr ⟨_, List.mem_zipIdx_iff_getElem?.mp h⟩)
    dsimp only at hv
    simp only [hub, joint, rows, endpoint]
    split <;> omega

private def coord {n : ℕ} {es : Edges} (x : Fin (instanceOf n es).1) : Vertex := decode x.val

private theorem coord_inj {n : ℕ} {es : Edges} :
    Function.Injective (@coord n es) := by
  intro u v h
  exact Fin.ext (by simpa only [coord, code_decode] using congrArg code h)

private abbrev Near (n : ℕ) (es : Edges) (a b : Vertex) : Prop :=
  Arc n es a b ∨ Arc n es b a

private theorem adj_iff {n : ℕ} {es : Edges} {u v : Fin (instanceOf n es).1} :
    (Graph (instanceOf n es)).Adj u v ↔ Near n es (coord u) (coord v) := by
  have member {x y : Fin (instanceOf n es).1} :
      (x.val, y.val) ∈ (instanceOf n es).2 ↔ Arc n es (coord x) (coord y) := by
    change (x.val, y.val) ∈ (wires n es).map (Prod.map code code) ↔ _
    constructor
    · rintro h
      obtain ⟨⟨a, b⟩, h, hab⟩ := List.mem_map.mp h
      have ha := mem_wire.mp h
      have hx := congrArg (fun p : ℕ × ℕ => decode p.1) hab
      have hy := congrArg (fun p : ℕ × ℕ => decode p.2) hab
      simp only [Prod.map_apply, decode_code (ha.tags.1.trans ha.tags.2),
        decode_code ha.tags.2] at hx hy
      simpa only [coord, ← hx, ← hy] using ha
    · intro h
      exact List.mem_map.mpr ⟨_, mem_wire.mpr h, by simp [coord, code_decode]⟩
  change (u ≠ v ∧ ((u.val, v.val) ∈ (instanceOf n es).2 ∨
    (v.val, u.val) ∈ (instanceOf n es).2)) ↔ _
  rw [member, member]
  refine and_iff_right_of_imp ?_
  rintro (h | h) rfl <;> exact (Nat.lt_irrefl _ h.tags.1)

private theorem bounds_code {v : Vertex} {n : ℕ} {es : Edges}
    (hi : v.1 < rows n es) (hk : v.2 < 24) : code v < (instanceOf n es).1 := by
  simp only [code, instanceOf]
  omega

private def vertexAt (n : ℕ) (es : Edges) (v : Vertex) : Fin (instanceOf n es).1 :=
  ⟨code v % (instanceOf n es).1, Nat.mod_lt _ (by simp [instanceOf, rows])⟩

private theorem coord_vertexAt {n : ℕ} {es : Edges} {v : Vertex}
    (hi : v.1 < rows n es) (hk : v.2 < 24) : coord (vertexAt n es v) = v := by
  simp only [coord, vertexAt, Nat.mod_eq_of_lt (bounds_code hi hk), decode_code hk]

private theorem Arc.adj_at {n : ℕ} {es : Edges} {a b : Vertex}
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (h : Arc n es a b) :
    (Graph (instanceOf n es)).Adj (vertexAt n es a) (vertexAt n es b) := by
  rw [adj_iff, coord_vertexAt (h.bounds he).1 (h.tags.1.trans h.tags.2),
    coord_vertexAt (h.bounds he).2 h.tags.2]
  exact Or.inl h

private def tagArc (a b : ℕ) : Bool := decide (
  (a < 2 ∧ b = a + 1) ∨ (3 ≤ a ∧ a < 5 ∧ b = a + 1) ∨
  (6 ≤ a ∧ a < 12 ∧ a % 2 = 0 ∧ b = a + 1) ∨
  (a < 3 ∧ 12 ≤ b ∧ (b - 12) / 4 = a) ∨
  (6 ≤ a ∧ a < 12 ∧ 12 ≤ b ∧ (b - 12) / 2 = a - 6))

private theorem Arc.allowedTags {n : ℕ} {es : Edges} {a b : Vertex} (h : Arc n es a b) :
    tagArc a.2 b.2 = true := by
  rw [tagArc, decide_eq_true_eq]
  cases h with
  | hubPath _ hk => exact Or.inl ⟨hk, rfl⟩
  | padPath _ hk =>
    refine Or.inr (Or.inl ?_)
    dsimp [pad]
    omega
  | link _ hk =>
    refine Or.inr (Or.inr (Or.inl ?_))
    dsimp [port]
    omega
  | fromHub _ hk hb ht =>
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    dsimp [hub, joint]
    omega
  | fromPort _ hk hb ht =>
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    dsimp [port, joint]
    omega

private theorem tags_triangle : ∀ a b : Fin 24, tagArc a.val b.val = true →
    ∀ c : Fin 24, tagArc b.val c.val = true → tagArc a.val c.val = false := by decide

private theorem triangleFree (n : ℕ) (es : Edges) : (Graph (instanceOf n es)).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  have noChain {u v w : Vertex} (huv : Arc n es u v) (hvw : Arc n es v w)
      (huw : Near n es u w) : False := by
    have h := huv.tags.1.trans hvw.tags.1
    rcases huw with huw | hwu
    · exact Bool.noConfusion ((tags_triangle
        ⟨u.2, huv.tags.1.trans huv.tags.2⟩ ⟨v.2, huv.tags.2⟩ huv.allowedTags
        ⟨w.2, hvw.tags.2⟩ hvw.allowedTags).symm.trans huw.allowedTags)
    · exact (Nat.lt_asymm h hwu.tags.1)
  rw [adj_iff] at hab hac hbc
  rcases hab with hab | hba
  · rcases hbc with hbc | hcb
    · exact noChain hab hbc hac
    · rcases hac with hac | hca
      · exact noChain hac hcb (Or.inl hab)
      · exact noChain hca hab (Or.inl hcb)
  · rcases hac with hac | hca
    · exact noChain hba hac hbc
    · rcases hbc with hbc | hcb
      · exact noChain hbc hca (Or.inl hba)
      · exact noChain hcb hba (Or.inl hca)

private theorem edgeCell_info {r : (ℕ × ℕ) × ℕ} {a b : Vertex}
    (h : (a, b) ∈ edgeCell r) : b.1 = r.2 ∧ 6 ≤ b.2 := by
  simp only [edgeCell, colorEdges, squareEdges, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨k, hk, (⟨rfl, rfl⟩ | ⟨s, hs, t, ht, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩)⟩ <;>
    simp [port, joint] <;> omega

private theorem wires_nodup (n : ℕ) (es : Edges) : (wires n es).Nodup := by
  have pathGroup {f : ℕ → ℕ → Vertex} {m : ℕ}
      (hr : ∀ i k, (f i k).1 = i) (hd : ∀ i, f i 0 ≠ f i 1) :
      ((List.range m).flatMap (fun i => path (f i))).Nodup := by
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => by simp [path, hd], ?_⟩
    apply List.nodup_range.pairwise_of_forall_ne
    intro i _ j _ hij x hx hy
    rcases x with ⟨a, b⟩
    obtain ⟨_, _, _, ha⟩ := mem_path.mp hx
    obtain ⟨_, _, _, hb⟩ := mem_path.mp hy
    have ha' : b.1 = i := (congrArg Prod.fst ha).trans (hr _ _)
    have hb' : b.1 = j := (congrArg Prod.fst hb).trans (hr _ _)
    exact hij (ha'.symm.trans hb')
  have infoHub {p : Vertex × Vertex}
      (hp : p ∈ (List.range n).flatMap (fun i => path (hub i))) : p.2.2 < 3 := by
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hp
    obtain ⟨k, hk, -, h⟩ := mem_path.mp hi
    rw [h]
    simp only [hub]
    omega
  have infoPad {p : Vertex × Vertex}
      (hp : p ∈ (List.range 2).flatMap (fun i => path (pad i))) : 3 ≤ p.2.2 ∧ p.2.2 < 6 := by
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hp
    obtain ⟨k, hk, -, h⟩ := mem_path.mp hi
    rw [h]
    simp only [pad]
    omega
  unfold wires
  rw [List.nodup_append, List.nodup_append]
  refine ⟨⟨pathGroup (fun _ _ => rfl) (by simp [hub]),
    pathGroup (fun _ _ => rfl) (by simp [pad]), ?_⟩, ?_, ?_⟩
  · intro p hp q hq h
    subst q
    have := infoHub hp
    have := infoPad hq
    omega
  · apply List.nodup_flatMap.mpr
    refine ⟨fun r _ => ?_, ?_⟩
    · let tags (p : Vertex × Vertex) := (p.1.2, p.2.2)
      apply List.Nodup.of_map tags
      change ((edgeCell ((0, 0), 0)).map tags).Nodup
      decide
    · have hn : es.zipIdx.Nodup := by
        rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
        intro i j _ _ hij heq
        have h := congrArg Prod.snd heq
        simp only [List.getElem_zipIdx] at h
        omega
      apply hn.pairwise_of_forall_ne
      rintro ⟨e, i⟩ hi ⟨f, j⟩ hj hne p hp hq
      have hij := (edgeCell_info hp).1.symm.trans (edgeCell_info hq).1
      dsimp only at hij
      subst j
      have he := List.mem_zipIdx_iff_getElem?.mp hi
      have hf := List.mem_zipIdx_iff_getElem?.mp hj
      exact hne (Prod.ext (Option.some.inj (he.symm.trans hf)) rfl)
  · intro p hp q hq h
    subst q
    obtain ⟨r, -, hq⟩ := List.mem_flatMap.mp hq
    have := (edgeCell_info hq).2
    rcases List.mem_append.mp hp with hp | hp
    · have := infoHub hp
      omega
    · have := infoPad hp
      omega

private theorem wellFormed_instanceOf {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : WellFormed (instanceOf n es) := by
  refine ⟨⟨?_, ?_⟩, triangleFree n es⟩
  · apply (wires_nodup n es).map_on
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
    have ha := (mem_wire.mp ha).tags
    have hc := (mem_wire.mp hc).tags
    have h₁ := congrArg (fun p : ℕ × ℕ => decode p.1) h
    have h₂ := congrArg (fun p : ℕ × ℕ => decode p.2) h
    simp only [Prod.map_apply, decode_code (ha.1.trans ha.2), decode_code (hc.1.trans hc.2),
      decode_code ha.2, decode_code hc.2] at h₁ h₂
    exact Prod.ext h₁ h₂
  · intro e he
    change e ∈ (wires n es).map (Prod.map code code) at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp he
    have ha := mem_wire.mp hab
    have ht := ha.tags
    have hr := ha.bounds hb
    refine ⟨bounds_code hr.1 (ht.1.trans ht.2), bounds_code hr.2 ht.2, ?_, ?_⟩
    · intro h
      have h := congrArg (fun x => (decode x).2) h
      simp only [Prod.map_apply, decode_code (ht.1.trans ht.2), decode_code ht.2] at h
      omega
    · intro h
      change (code b, code a) ∈ (wires n es).map (Prod.map code code) at h
      obtain ⟨⟨c, d⟩, hh, eq⟩ := List.mem_map.mp h
      have hd := (mem_wire.mp hh).tags
      have h₁ := congrArg (fun p : ℕ × ℕ => (decode p.1).2) eq
      have h₂ := congrArg (fun p : ℕ × ℕ => (decode p.2).2) eq
      simp only [Prod.map_apply, decode_code (ht.1.trans ht.2), decode_code ht.2,
        decode_code (hd.1.trans hd.2), decode_code hd.2] at h₁ h₂
      omega

private theorem hits_path {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hc : ClusterDeletion.IsClusterGraph (G.induce Aᶜ)) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c) (hne : a ≠ c) :
    a ∈ A ∨ b ∈ A ∨ c ∈ A := by
  by_contra! h
  let u : ↥(Aᶜ) := ⟨a, h.1⟩
  let v : ↥(Aᶜ) := ⟨b, h.2.1⟩
  let w : ↥(Aᶜ) := ⟨c, h.2.2⟩
  have h₁ : (G.induce Aᶜ).Adj u v := hab
  have h₂ : (G.induce Aᶜ).Adj v w := hbc
  exact hac (hc u w (fun he => hne (congrArg Subtype.val he))
    (h₁.reachable.trans h₂.reachable))

private theorem square_iff {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hi : ∀ ⦃x y⦄, G.Adj x y → x ∈ A → y ∈ A → False)
    (hc : ClusterDeletion.IsClusterGraph (G.induce Aᶜ)) {u v p q : V}
    (hup : G.Adj u p) (huq : G.Adj u q) (hvp : G.Adj v p) (hvq : G.Adj v q)
    (hpq : ¬ G.Adj p q) (hne : p ≠ q) : u ∈ A ↔ v ∈ A := by
  constructor
  · intro hu
    rcases hits_path hc hvp.symm hvq hpq hne with hp | hv | hq
    · exact (hi hup hu hp).elim
    · exact hv
    · exact (hi huq hu hq).elim
  · intro hv
    rcases hits_path hc hup.symm huq hpq hne with hp | hu | hq
    · exact (hi hvp hv hp).elim
    · exact hu
    · exact (hi hvq hv hq).elim

private theorem Near.pad_row {n : ℕ} {es : Edges} {u v : Vertex}
    (h : Near n es u v) (hp : 3 ≤ v.2 ∧ v.2 < 6) :
    u.1 = v.1 ∧ 3 ≤ u.2 ∧ u.2 < 6 := by
  rcases h with h | h <;> cases h <;>
    dsimp [hub, pad, port, joint] at hp ⊢ <;> omega

private theorem noNear {n : ℕ} {es : Edges} {u v : Vertex}
    (huv : tagArc u.2 v.2 = false) (hvu : tagArc v.2 u.2 = false) :
    ¬ Near n es u v := by
  rintro (h | h)
  · exact Bool.noConfusion (huv.symm.trans h.allowedTags)
  · exact Bool.noConfusion (hvu.symm.trans h.allowedTags)

private theorem independent_of_polar {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) {A : Set (Fin (instanceOf n es).1)}
    (hm : ((Graph (instanceOf n es)).induce A).IsCompleteMultipartite)
    (hc : ClusterDeletion.IsClusterGraph ((Graph (instanceOf n es)).induce Aᶜ)) :
    ∀ ⦃u v⦄, (Graph (instanceOf n es)).Adj u v → u ∈ A → v ∈ A → False := by
  intro u v huv hu hv
  let i := if (coord u).1 = 0 then 1 else 0
  have hi : i < 2 := by dsimp [i]; split <;> decide
  have hrow : (coord u).1 ≠ i := by dsimp [i]; split <;> omega
  have hcoord {k : ℕ} (hk : k < 3) : coord (vertexAt n es (pad i k)) = pad i k := by
    apply coord_vertexAt <;> simp only [pad, rows] <;> omega
  have hnon : ¬ (Graph (instanceOf n es)).Adj
      (vertexAt n es (pad i 0)) (vertexAt n es (pad i 2)) := by
    rw [adj_iff, hcoord (k := 0) (by decide), hcoord (k := 2) (by decide)]
    exact noNear rfl rfl
  have hne : vertexAt n es (pad i 0) ≠ vertexAt n es (pad i 2) := by
    intro h
    have hh := congrArg (@coord n es) h
    rw [hcoord (k := 0) (by decide), hcoord (k := 2) (by decide)] at hh
    exact (by decide : (3 : ℕ) ≠ 5) (congrArg Prod.snd hh)
  have hp := hits_path hc ((Arc.padPath hi (k := 0) (by decide)).adj_at hb)
    ((Arc.padPath hi (k := 1) (by decide)).adj_at hb) hnon hne
  have force {k : ℕ} (hk : k < 3) (hw : vertexAt n es (pad i k) ∈ A) : False := by
    let a : A := ⟨u, hu⟩
    let b : A := ⟨v, hv⟩
    let w : A := ⟨vertexAt n es (pad i k), hw⟩
    have hn : ¬ (Graph (instanceOf n es)).Adj u w.val := by
      rw [adj_iff]
      change ¬ Near n es (coord u) (coord (vertexAt n es (pad i k)))
      rw [hcoord hk]
      intro h
      exact hrow (h.pad_row (by simp only [pad]; omega)).1
    have hn' : ¬ (Graph (instanceOf n es)).Adj w.val v := by
      rw [adj_iff]
      change ¬ Near n es (coord (vertexAt n es (pad i k))) (coord v)
      rw [hcoord hk]
      intro h
      have h₁ := (show Near n es (coord v) (pad i k) from h.symm).pad_row
        (by simp only [pad]; omega)
      have h₂ := (adj_iff.mp huv).pad_row h₁.2
      exact hrow (h₂.1.trans h₁.1)
    have h₁ : hm.setoid.r a w := hn
    have h₂ : hm.setoid.r w b := hn'
    exact (hm.setoid.iseqv.trans h₁ h₂) huv
  rcases hp with h | h | h
  · exact force (by decide) h
  · exact force (by decide) h
  · exact force (by decide) h

private theorem proper_of_polar {n : ℕ} {es : Edges}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) (hp : IsPolar (Graph (instanceOf n es))) :
    ∃ c : ℕ → Fin 3, ColProper c es := by
  classical
  obtain ⟨A, hm, hc⟩ := hp
  have hi := independent_of_polar hb hm hc
  let lift := vertexAt n es
  have hcoord {i k : ℕ} (hn : i < n) (hk : k < 3) : coord (lift (hub i k)) = hub i k := by
    apply coord_vertexAt <;> simp only [hub, rows] <;> omega
  have chooseColor (i : ℕ) (hn : i < n) : ∃ k : Fin 3, lift (hub i k.val) ∈ A := by
    have hnon : ¬ (Graph (instanceOf n es)).Adj (lift (hub i 0)) (lift (hub i 2)) := by
      rw [adj_iff, hcoord (k := 0) hn (by decide), hcoord (k := 2) hn (by decide)]
      exact noNear rfl rfl
    have hne : lift (hub i 0) ≠ lift (hub i 2) := by
      intro h
      have hh := congrArg (@coord n es) h
      change coord (vertexAt n es (hub i 0)) = coord (vertexAt n es (hub i 2)) at hh
      rw [hcoord (k := 0) hn (by decide), hcoord (k := 2) hn (by decide)] at hh
      exact (by decide : (0 : ℕ) ≠ 2) (congrArg Prod.snd hh)
    rcases hits_path hc ((Arc.hubPath hn (k := 0) (by decide)).adj_at hb)
        ((Arc.hubPath hn (k := 1) (by decide)).adj_at hb) hnon hne with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let c (i : ℕ) : Fin 3 := if h : i < n then (chooseColor i h).choose else 0
  have hchosen {i : ℕ} (h : i < n) : lift (hub i (c i).val) ∈ A := by
    simpa only [c, dite_eq_left h] using (chooseColor i h).choose_spec
  refine ⟨c, ?_⟩
  intro e he heq
  obtain ⟨j, hget⟩ := List.mem_iff_getElem?.mp he
  have he' : (e, j) ∈ es.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hget
  let k := (c e.1).val
  have hk : k < 3 := (c e.1).isLt
  have transfer {b : ℕ} (hs : b < 2) (h : lift (hub (endpoint e b) k) ∈ A) :
      lift (port j k b) ∈ A := by
    have edge₀ := Arc.fromHub (n := n) he' hk hs (t := 0) (by decide)
    have edge₁ := Arc.fromHub (n := n) he' hk hs (t := 1) (by decide)
    have hcoord' {t : ℕ} (ht : t < 2) :
        coord (lift (joint j k b t)) = joint j k b t := by
      have edge := Arc.fromHub (n := n) he' hk hs ht
      exact coord_vertexAt (edge.bounds hb).2 edge.tags.2
    have hnon : ¬ (Graph (instanceOf n es)).Adj
        (lift (joint j k b 0)) (lift (joint j k b 1)) := by
      rw [adj_iff, hcoord' (t := 0) (by decide), hcoord' (t := 1) (by decide)]
      apply noNear <;> dsimp only [joint, tagArc] <;> rw [decide_eq_false_iff_not] <;> omega
    have hne : lift (joint j k b 0) ≠ lift (joint j k b 1) := by
      intro hh
      have hcoords := congrArg (@coord n es) hh
      change coord (vertexAt n es (joint j k b 0)) =
        coord (vertexAt n es (joint j k b 1)) at hcoords
      rw [hcoord' (t := 0) (by decide), hcoord' (t := 1) (by decide)] at hcoords
      have htags := congrArg Prod.snd hcoords
      dsimp [joint] at htags
      omega
    exact (square_iff hi hc (edge₀.adj_at hb) (edge₁.adj_at hb)
      ((Arc.fromPort he' hk hs (t := 0) (by decide)).adj_at hb)
      ((Arc.fromPort he' hk hs (t := 1) (by decide)).adj_at hb) hnon hne).mp h
  apply hi ((Arc.link he' hk).adj_at hb)
  · exact transfer (b := 0) (by decide) (hchosen (hb e he).1)
  · apply transfer (b := 1) (by decide)
    change lift (hub e.2 (c e.1).val) ∈ A
    rw [heq]
    exact hchosen (hb e he).2

private def selected (c : ℕ → Fin 3) (es : Edges) (u : Vertex) : Prop :=
  if u.2 < 3 then (c u.1).val = u.2
  else if u.2 < 6 then u.2 = 4
  else if u.2 < 12 then
    (c (endpoint (es[u.1]?.getD (0, 0)) ((u.2 - 6) % 2))).val = (u.2 - 6) / 2
  else
    (c (endpoint (es[u.1]?.getD (0, 0)) (((u.2 - 12) / 2) % 2))).val ≠ (u.2 - 12) / 4

private theorem selected_hub {c : ℕ → Fin 3} {es : Edges} {i k : ℕ} (hk : k < 3) :
    selected c es (hub i k) ↔ (c i).val = k := by
  simp [selected, hub, hk]

private theorem selected_pad {c : ℕ → Fin 3} {es : Edges} {i k : ℕ} (hk : k < 3) :
    selected c es (pad i k) ↔ k = 1 := by
  unfold selected pad
  split <;> try omega
  split <;> omega

private theorem selected_port {c : ℕ → Fin 3} {es : Edges} {e : ℕ × ℕ} {j k b : ℕ}
    (he : (e, j) ∈ es.zipIdx) (hk : k < 3) (hb : b < 2) :
    selected c es (port j k b) ↔ (c (endpoint e b)).val = k := by
  have h₁ : (6 + 2 * k + b - 6) % 2 = b := by omega
  have h₂ : (6 + 2 * k + b - 6) / 2 = k := by omega
  simp [selected, port, show ¬ 6 + 2 * k + b < 3 by omega,
    show ¬ 6 + 2 * k + b < 6 by omega, show 6 + 2 * k + b < 12 by omega,
    List.mem_zipIdx_iff_getElem?.mp he, h₁, h₂]

private theorem selected_joint {c : ℕ → Fin 3} {es : Edges} {e : ℕ × ℕ} {j k b t : ℕ}
    (he : (e, j) ∈ es.zipIdx) (hk : k < 3) (hb : b < 2) (ht : t < 2) :
    selected c es (joint j k b t) ↔ (c (endpoint e b)).val ≠ k := by
  have h₁ : ((12 + 4 * k + 2 * b + t - 12) / 2) % 2 = b := by omega
  have h₂ : (12 + 4 * k + 2 * b + t - 12) / 4 = k := by omega
  simp [selected, joint, show ¬ 12 + 4 * k + 2 * b + t < 3 by omega,
    show ¬ 12 + 4 * k + 2 * b + t < 6 by omega,
    show ¬ 12 + 4 * k + 2 * b + t < 12 by omega, List.mem_zipIdx_iff_getElem?.mp he, h₁, h₂]

private theorem selected_independent {n : ℕ} {es : Edges} {c : ℕ → Fin 3}
    (hc : ColProper c es) {u v : Vertex} (h : Arc n es u v)
    (hu : selected c es u) (hv : selected c es v) : False := by
  cases h with
  | hubPath _ hk =>
    have h₁ := (selected_hub (by omega)).mp hu
    have h₂ := (selected_hub (by omega)).mp hv
    omega
  | padPath _ hk =>
    have h₁ := (selected_pad (by omega)).mp hu
    have h₂ := (selected_pad (by omega)).mp hv
    omega
  | link he hk =>
    have h₁ := (selected_port he hk (b := 0) (by decide)).mp hu
    have h₂ := (selected_port he hk (b := 1) (by decide)).mp hv
    have hmem := List.mem_iff_getElem?.mpr ⟨_, List.mem_zipIdx_iff_getElem?.mp he⟩
    exact hc _ hmem (Fin.ext (by simpa [endpoint] using h₁.trans h₂.symm))
  | fromHub he hk hb ht =>
    exact (selected_joint he hk hb ht).mp hv ((selected_hub hk).mp hu)
  | fromPort he hk hb ht =>
    exact (selected_joint he hk hb ht).mp hv ((selected_port he hk hb).mp hu)

private inductive Residual : Vertex → Vertex → Prop
  | path {i k : ℕ} (hk : k < 2) : Residual (hub i k) (hub i (k + 1))
  | pair {j k : ℕ} (hk : k < 3) : Residual (port j k 0) (port j k 1)

private theorem residual_of_arc {n : ℕ} {es : Edges} {c : ℕ → Fin 3} {u v : Vertex}
    (h : Arc n es u v) (hu : ¬ selected c es u) (hv : ¬ selected c es v) : Residual u v := by
  cases h with
  | hubPath _ hk => exact .path hk
  | padPath _ hk =>
    have h₁ := mt (selected_pad (by omega)).mpr hu
    have h₂ := mt (selected_pad (by omega)).mpr hv
    omega
  | link _ hk => exact .pair hk
  | fromHub he hk hb ht =>
    exact (hv ((selected_joint he hk hb ht).mpr (mt (selected_hub hk).mpr hu))).elim
  | fromPort he hk hb ht =>
    exact (hv ((selected_joint he hk hb ht).mpr (mt (selected_port he hk hb).mpr hu))).elim

private theorem residual_unique {es : Edges} {c : ℕ → Fin 3} {x y z : Vertex}
    (hx : ¬ selected c es x) (hy : ¬ selected c es y) (hz : ¬ selected c es z)
    (hxy : Residual x y ∨ Residual y x) (hzy : Residual z y ∨ Residual y z) : x = z := by
  have shape {a b : Vertex} (h : Residual a b) :
      (a.1 = b.1 ∧ a.2 < 2 ∧ b.2 = a.2 + 1) ∨
      (a.1 = b.1 ∧ 6 ≤ a.2 ∧ a.2 < 12 ∧ a.2 % 2 = 0 ∧ b.2 = a.2 + 1) := by
    cases h with
    | path hk => exact Or.inl ⟨rfl, hk, rfl⟩
    | pair hk => right; dsimp [port]; omega
  have omitted (v : Vertex) (hv : ¬ selected c es v) (hk : v.2 < 3) :
      (c v.1).val ≠ v.2 := by
    exact mt (selected_hub hk).mpr hv
  have sameRow {a b : Vertex} (h : Residual a b ∨ Residual b a) : a.1 = b.1 := by
    rcases h with h | h
    · rcases shape h with h | h <;> exact h.1
    · rcases shape h with h | h <;> exact h.1.symm
  have hxrow := sameRow hxy
  have hzrow := sameRow hzy
  have hcolor : (c y.1).val < 3 := (c y.1).isLt
  refine Prod.ext (hxrow.trans hzrow.symm) ?_
  rcases hxy with h | h <;> rcases hzy with h' | h' <;>
    rcases shape h with h | h <;> rcases shape h' with h' | h' <;>
    first
    | omega
    | have ha := omitted x hx (by omega)
      have hb := omitted y hy (by omega)
      have hc := omitted z hz (by omega)
      rw [hxrow] at ha
      rw [hzrow] at hc
      omega

private theorem polar_of_proper {n : ℕ} {es : Edges} {c : ℕ → Fin 3}
    (hc : ColProper c es) : IsPolar (Graph (instanceOf n es)) := by
  let A : Set (Fin (instanceOf n es).1) := {u | selected c es (coord u)}
  refine ⟨A, ?_, ?_⟩
  · have noAdj (u w : ↥A) : ¬ ((Graph (instanceOf n es)).induce A).Adj u w := by
      intro huw
      change (Graph (instanceOf n es)).Adj u.val w.val at huw
      rcases adj_iff.mp huw with h | h
      · exact selected_independent hc h u.property w.property
      · exact selected_independent hc h w.property u.property
    constructor
    intro u _ w _ _
    exact noAdj u w
  · have unique {u v w : ↥(Aᶜ)} (huv : ((Graph (instanceOf n es)).induce Aᶜ).Adj u v)
        (hwv : ((Graph (instanceOf n es)).induce Aᶜ).Adj w v) : u = w := by
      have res {a b : ↥(Aᶜ)} (hab : ((Graph (instanceOf n es)).induce Aᶜ).Adj a b) :
          Residual (coord a.val) (coord b.val) ∨ Residual (coord b.val) (coord a.val) := by
        change (Graph (instanceOf n es)).Adj a.val b.val at hab
        rcases adj_iff.mp hab with h | h
        · exact Or.inl (residual_of_arc h a.property b.property)
        · exact Or.inr (residual_of_arc h b.property a.property)
      exact Subtype.ext (coord_inj
        (residual_unique u.property v.property w.property (res huv) (res hwv)))
    intro u v hne hreach
    rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
    induction hreach with
    | refl => exact (hne rfl).elim
    | @tail a b _ hab ih =>
      by_cases h : u = a
      · exact h.symm ▸ hab
      · exact (hne (unique (ih h) hab.symm)).elim

open PolyRaw
open GraphColoring.Hardness (reduceCol_range convF_encodeE)
open GraphColoring.Transducer (convF isPolyTime_convF)

private theorem polyOver {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {δ : Type}
    (l : List δ) {f : α → δ → List β} (h : ∀ d ∈ l, PolyRaw (fun a => f a d)) :
    PolyRaw (fun a => l.flatMap (f a)) := by
  induction l with
  | nil => exact PolyRaw.nil
  | cons d l ih =>
    exact (h d (by simp)).append (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem polyHub {α : Type} [BitstringEncoding α] {i k : α → ℕ}
    (hi : PolyRaw i) (hk : PolyRaw k) : PolyRaw (fun a => hub (i a) (k a)) :=
  hi.pair hk

private theorem polyPort {α : Type} [BitstringEncoding α] {j k b : α → ℕ}
    (hj : PolyRaw j) (hk : PolyRaw k) (hb : PolyRaw b) :
    PolyRaw (fun a => port (j a) (k a) (b a)) :=
  hj.pair (natAdd (natAdd (const 6) (natMul (const 2) hk)) hb)

private theorem polyJoint {α : Type} [BitstringEncoding α] {j k b t : α → ℕ}
    (hj : PolyRaw j) (hk : PolyRaw k) (hb : PolyRaw b) (ht : PolyRaw t) :
    PolyRaw (fun a => joint (j a) (k a) (b a) (t a)) :=
  hj.pair (natAdd (natAdd (natAdd (const 12) (natMul (const 4) hk)) (natMul (const 2) hb)) ht)

private theorem polyEndpoint {α : Type} [BitstringEncoding α] {e : α → ℕ × ℕ}
    (he : PolyRaw e) (b : ℕ) : PolyRaw (fun a => endpoint (e a) b) := by
  by_cases hb : b = 0
  · simpa only [endpoint, ite_eq_left hb] using he.comp fst
  · simpa only [endpoint, ite_eq_right hb] using he.comp snd

private theorem polyEdgeCell : PolyRaw edgeCell := by
  unfold edgeCell
  apply polyOver
  intro k _
  apply PolyRaw.cons ((polyPort snd (const k) (const 0)).pair (polyPort snd (const k) (const 1)))
  apply polyOver
  intro b _
  apply polyOver
  intro t _
  have hj := polyJoint (α := (ℕ × ℕ) × ℕ) snd (const k) (const b) (const t)
  exact PolyRaw.cons ((polyHub (polyEndpoint fst b) (const k)).pair hj)
    (singleton ((polyPort snd (const k) (const b)).pair hj))

private theorem polyPath {f : ℕ → ℕ → Vertex}
    (hf : ∀ k, PolyRaw (fun i => f i k)) : PolyRaw (fun i => path (f i)) :=
  PolyRaw.cons ((hf 0).pair (hf 1)) (singleton ((hf 1).pair (hf 2)))

private theorem polyCode : PolyRaw code := natAdd (natMul (const 24) fst) snd

private abbrev Source := List Bool × GraphColoring.GraphColoringInstance

private def build (a : Source) : PolarityTriangleFreeInstance :=
  instanceOf (4 * a.1.length) a.2.2.1

private theorem polyBuild : PolyRaw build := by
  have hn : PolyRaw (fun a : Source => 4 * a.1.length) :=
    natMul (const 4) (fst.comp PolyRaw.length)
  have he : PolyRaw (fun a : Source => a.2.2.1) := snd.comp (snd.comp fst)
  have hr := hn.range (Polynomial.C 4 * Polynomial.X) (fun a => by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    apply Nat.mul_le_mul_left
    have h := length_le_encode_list a.1
    rw [encode_prod, List.length_append, length_delimit]
    omega)
  have hubs : PolyRaw (fun a : Source =>
      (List.range (4 * a.1.length)).flatMap (fun i => path (hub i))) :=
    listFlatMap (f := fun _ i => path (hub i)) hr
      (snd.comp (polyPath fun k => polyHub PolyRaw.id (const k)))
  have pads : PolyRaw (fun _ : Source => (List.range 2).flatMap (fun i => path (pad i))) :=
    const _
  have cells : PolyRaw (fun a : Source => a.2.2.1.zipIdx.flatMap edgeCell) :=
    listFlatMap (f := fun _ r => edgeCell r) (he.comp zipIdx) (snd.comp polyEdgeCell)
  have edges := listMap (f := fun _ e => Prod.map code code e) ((hubs.append pads).append cells)
    (snd.comp ((fst.comp polyCode).pair (snd.comp polyCode)))
  have count := natMul (const 24) (natAdd (natAdd hn (he.comp PolyRaw.length)) (const 2))
  refine (count.pair edges).congr fun a => ?_
  rfl

private def translate (x : List Bool) : PolarityTriangleFreeInstance :=
  (bitDecode (α := Source) (delimit (bitEncode x) ++ convF x)).elim (0, []) build

private theorem polyTranslate : IsPolyTime translate := by
  have h := FrameLoop.polyPack
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode (α := List Bool))
    isPolyTime_convF
  open FrameLoop in
  exact h.comp (decodeElim
    (polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod (polyCanonical_list
          (polyCanonical_prod polyCanonical_nat polyCanonical_nat)) polyCanonical_nat)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)))
    polyBuild (0, []))

private theorem translate_encodeE (n : ℕ) (es : Edges) :
    translate (encodeE n es) =
      instanceOf (4 * (encodeE n es).length) (GraphColoring.Hardness.gad n es) := by
  rw [translate, convF_encodeE]
  change (bitDecode (bitEncode ((encodeE n es, GraphColoring.Hardness.target n es) : Source))).elim
    (0, []) build = _
  rw [bitDecode_bitEncode]
  rfl

private theorem source_size (n : ℕ) (es : Edges) :
    n + 3 * es.length ≤ 4 * (encodeE n es).length := by
  have h : es.length ≤ (es.flatMap fun e =>
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_replicate]
      omega
  simp only [encodeE, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- **SAT reduces to POLARITY ON TRIANGLE-FREE GRAPHS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Churchley and Huang (2014); ISGCI, class "triangle-free",
problem Polarity. -/
public theorem satDec_polyManyOneRed_polarityTriangleFree :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec polarityTriangleFreeDec
 := by
  refine ⟨fun x => bitEncode (translate (reduceCol x)),
    (isPolyTime_reduceCol.comp polyTranslate).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  change Cslib.CookLevin.satDec x = polarityTriangleFreeDec (bitEncode (translate (reduceCol x)))
  rw [satDec_eq_col3Dec_reduceCol, he, translate_encodeE]
  apply Bool.eq_iff_iff.mpr
  rw [col3Dec_encodeE_eq_true]
  simp only [polarityTriangleFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  let N := 4 * (encodeE n es).length
  let E := GraphColoring.Hardness.gad n es
  have good := (GraphColoring.Hardness.wellFormed_target
    (fun e h => ⟨(hb e h).1, (hb e h).2.1⟩)).2
  have inRange : ∀ e ∈ E, e.1 < N ∧ e.2 < N := fun e h => by
    have h' := good e h
    exact ⟨h'.1.trans_le (source_size n es), h'.2.1.trans_le (source_size n es)⟩
  change (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧ (edgeGraph n es).Colorable 3 ↔
    WellFormed (instanceOf N E) ∧ IsPolar (Graph (instanceOf N E))
  rw [← GraphColoring.Hardness.colorable_target_iff hb]
  change _ ∧ (edgeGraph (n + 3 * es.length) E).Colorable 3 ↔ _
  have bounds : ∀ e ∈ E, e.1 < n + 3 * es.length ∧
      e.2 < n + 3 * es.length ∧ e.1 ≠ e.2 := fun e h =>
    ⟨(good e h).1, (good e h).2.1, (good e h).2.2.1⟩
  rw [colorable_iff_exists_colProper bounds]
  exact ⟨fun ⟨_, c, hc⟩ => ⟨wellFormed_instanceOf inRange, polar_of_proper hc⟩,
    fun ⟨_, hp⟩ => ⟨fun e h => ⟨(hb e h).1, (hb e h).2.1⟩, proper_of_polar inRange hp⟩⟩

end MetaMathlibExt.Complexity.NPComplete.PolarityTriangleFree
