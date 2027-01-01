/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPiDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Combinatorics.Ramsey
import Mathlib.Order.TeichmullerTukey

/-!
# SAT reduces to INDUCED SUBGRAPH WITH PROPERTY Π

Let `Φ` be a hereditary, nontrivial graph property. The reduction goes from SAT to CLIQUE by the
map that the library already has, and from CLIQUE, read as vertex cover in the complement, to the
largest induced subgraph with `Φ`. The property is fixed, so the reduction may use finite graphs
that depend on `Φ`; the proof only shows that suitable ones exist.

**Choosing the graphs.** By Ramsey's theorem `Φ` holds for all edgeless graphs or for all complete
graphs (`bot_or_top`). In the second case take the complement of every graph below; so let `Φ` hold
for all edgeless graphs.

* Let `M` be a maximal set of finite graphs such that `Φ` holds for every graph that splits into
  parts, with no edge between two parts, each of which *fits* `M`: it is an induced subgraph of a
  member of `M` (`Safe`, `exists_maximal`).
* Take a graph `B` with a root `z` whose other vertices split into *branches*, with no edge between
  two branches, such that `B` does not fit `M`. Choose it so that its largest branch is as small
  as possible and, after that, so that as few vertices as possible lie in branches of that size
  (`exists_extremal`). Let `d` be a vertex of a largest branch, the *arm* of `B`.
* As `M` is maximal, some graph `X` without `Φ` splits into parts each of which fits `M` or is an
  induced subgraph of `B`. The parts that fit `M` are the *padding*.

**The gadget graph** (`net`). Let the source graph have `R` vertices. For `m` the number of
vertices of `X`, take `m * R` copies of the following graph. It has a cell for each ordered pair
`(u, v)` of source vertices. A cell holds the vertices of `B` other than `d` and the padding, with
the edges of `B` and `X`, except that the arm is cut off from the root. The root of the cell
`(u, u)` stands for the vertex `u`. For an edge `u v` of the source graph, the arm of the cell
`(u, v)` is joined to the root of `(u, u)` as it is to `z` in `B`, and to the root of `(v, v)` as it
is to `d` in `B`; these two roots are adjacent if `z` and `d` are.

* Let `C` be a vertex cover. Delete the roots of the vertices of `C` in each copy. Every arm is now
  joined to at most one root, so the rest splits into the padding and graphs like `B` whose arm is
  replaced by smaller branches. By the choice of `B` they fit `M`, so the rest has `Φ`
  (`property_of_cover`).
* Let `k < R` and suppose that no `k` vertices cover all edges. Delete any `m * R * k` vertices.
  In at least `m` copies the deleted vertices lie in cells `(u, v)` with at most `k` different `u`,
  so some edge has no end among these `u`. It gives an induced copy of `B`. Such copies of `B` in
  different copies of the gadget, and the padding of one cell, contain `X`. So the rest does not
  have `Φ` (`cover_of_property`).

The construction and the proofs are derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi

open Cslib.Complexity.Karp (edgeGraph)

/-! ### Edgeless or complete graphs -/

private theorem bot_or_top {Φ : GraphProperty} (hΦ : IsHereditary Φ)
    (hinf : ∀ m, ∃ n, m ≤ n ∧ ∃ G : SimpleGraph (Fin n), Φ n G) :
    (∀ n, Φ n ⊥) ∨ ∀ n, Φ n ⊤ := by
  classical
  by_contra! h
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  obtain ⟨N, hN⟩ := MathlibExt.Combinatorics.Ramsey.ramsey_two_uniform (r := 2) (k := max a b)
    (by decide)
  obtain ⟨n, hn, G, hG⟩ := hinf N
  -- Colour a pair by whether it is an edge.
  obtain ⟨S, hS, i, hi⟩ := hN fun T =>
    if ∃ x ∈ T, ∃ y ∈ T, G.Adj (Fin.castLE hn x) (Fin.castLE hn y) then 1 else 0
  let g : Fin (max a b) ↪ Fin n := (S.orderEmbOfFin hS).toEmbedding.trans (Fin.castLEEmb hn)
  have hg : Φ _ (G.comap g) := hΦ G g hG
  have pair {x y : Fin (max a b)} (hxy : x ≠ y) :
      ({S.orderEmbOfFin hS x, S.orderEmbOfFin hS y} : Finset (Fin N)) ∈ S.powersetCard 2 := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair ((S.orderEmbOfFin hS).injective.ne hxy)⟩
    simp [Finset.insert_subset_iff]
  by_cases h : ∃ x y, (G.comap g).Adj x y
  · obtain ⟨x, y, hxy⟩ := h
    have h₁ := hi _ (pair hxy.ne)
    rw [ite_eq_left ⟨_, by simp, _, by simp, hxy⟩] at h₁
    have htop : G.comap g = ⊤ := by
      ext u v
      refine ⟨fun h => h.ne, fun h => ?_⟩
      have h₂ := hi _ (pair h)
      rw [← h₁] at h₂
      simp only [ite_eq_left_iff, zero_ne_one, imp_false, not_not, Finset.mem_insert,
        Finset.mem_singleton] at h₂
      obtain ⟨x', rfl | rfl, y', rfl | rfl, h'⟩ := h₂
      · exact (h'.ne rfl).elim
      · exact h'
      · exact h'.symm
      · exact (h'.ne rfl).elim
    have := hΦ _ (Fin.castLEEmb (le_max_right a b)) (htop ▸ hg)
    rw [SimpleGraph.comap_top (Fin.castLEEmb _).injective] at this
    exact hb this
  · have hbot : G.comap g = ⊥ := by
      ext u v
      exact ⟨fun h' => h ⟨u, v, h'⟩, fun h => h.elim⟩
    have := hΦ _ (Fin.castLEEmb (le_max_left a b)) (hbot ▸ hg)
    exact ha (by rwa [SimpleGraph.comap_bot] at this)

/-! ### A maximal set of graphs whose disjoint unions have the property -/

private abbrev FinGraph := Σ n : ℕ, SimpleGraph (Fin n)

-- `X` is an induced subgraph of a member of `M`.
private def Fits (M : Set FinGraph) {V : Type} (X : SimpleGraph V) : Prop :=
  ∃ g ∈ M, Nonempty (X ↪g g.2)

private theorem Fits.mono {M : Set FinGraph} {V W : Type} {X : SimpleGraph V} {Y : SimpleGraph W}
    (h : Fits M Y) (e : X ↪g Y) : Fits M X := by
  obtain ⟨g, hg, ⟨f⟩⟩ := h
  exact ⟨g, hg, ⟨f.comp e⟩⟩

-- `Φ` holds for every graph with a labelling `c` that is constant on edges, such that each set of
-- equally labelled vertices induces a graph that fits `M`.
private def Safe (Φ : GraphProperty) (M : Set FinGraph) : Prop :=
  ∀ ⦃m : ℕ⦄ (X : SimpleGraph (Fin m)) (c : Fin m → Fin m), (∀ a b, X.Adj a b → c a = c b) →
    (∀ a, Fits M (X.induce {b | c b = c a})) → Φ m X

-- The labels may be of any type: replace each label by a vertex that carries it.
private theorem Safe.of_labels {Φ : GraphProperty} {M : Set FinGraph} (h : Safe Φ M) {m : ℕ}
    {X : SimpleGraph (Fin m)} {ι : Type} (c : Fin m → ι) (hc : ∀ a b, X.Adj a b → c a = c b)
    (hM : ∀ a, Fits M (X.induce {b | c b = c a})) : Φ m X := by
  classical
  let r (a : Fin m) : Fin m := (⟨a, rfl⟩ : ∃ b, c b = c a).choose
  have hr (a : Fin m) : c (r a) = c a := (⟨a, rfl⟩ : ∃ b, c b = c a).choose_spec
  have key (a b : Fin m) : r a = r b ↔ c a = c b := by
    refine ⟨fun e => by rw [← hr a, e, hr b], fun e => ?_⟩
    simp only [r, e]
  refine h X r (fun a b hab => (key a b).2 (hc a b hab)) fun a => ?_
  rw [show {b | r b = r a} = {b | c b = c a} from Set.ext fun b => key b a]
  exact hM a

private theorem exists_maximal {Φ : GraphProperty} (hbot : ∀ n, Φ n ⊥) :
    ∃ M : Set FinGraph, ⟨1, ⊥⟩ ∈ M ∧ Maximal (Safe Φ) M := by
  have hchar : Order.IsOfFiniteCharacter {M | Safe Φ M} := by
    refine fun M => ⟨fun h N hN _ m X c hc hf => h X c hc fun a => ?_, fun h m X c hc hf => ?_⟩
    · obtain ⟨g, hg, e⟩ := hf a
      exact ⟨g, hN hg, e⟩
    · choose g hg e using hf
      exact h (Set.range g) (Set.range_subset_iff.mpr hg) (Set.finite_range g) X c hc
        fun a => ⟨g a, ⟨a, rfl⟩, e a⟩
  have h₀ : ({⟨1, ⊥⟩} : Set FinGraph) ∈ {M | Safe Φ M} := by
    intro m X c hc hf
    have hX : X = ⊥ := by
      ext a b
      refine ⟨fun hab => ?_, fun h => h.elim⟩
      obtain ⟨g, rfl, ⟨e⟩⟩ := hf a
      exact hab.ne (congrArg Subtype.val (e.injective (Subsingleton.elim (α := Fin 1)
        (e ⟨a, rfl⟩) (e ⟨b, (hc a b hab).symm⟩))))
    exact hX ▸ hbot m
  obtain ⟨M, hM, hmax⟩ := hchar.exists_maximal h₀
  exact ⟨M, hM rfl, hmax⟩

/-! ### An extremal rooted graph that does not fit -/

-- The labelling `c` splits the vertices other than the root `z` into branches.
private def Branched {V ι : Type} (B : SimpleGraph V) (z : V) (c : V → ι) : Prop :=
  ∀ a b, a ≠ z → b ≠ z → B.Adj a b → c a = c b

-- The number of vertices in the branch of `a`.
private noncomputable def size {V ι : Type} (z : V) (c : V → ι) (a : V) : ℕ :=
  Nat.card {b // b ≠ z ∧ c b = c a}

-- `d` lies in a largest branch of `B`, and `B` does not fit `M`. But every rooted graph fits `M`
-- whose branches are no larger than that of `d` and that has fewer vertices in branches of the same
-- size as that of `d`.
private structure Extremal (M : Set FinGraph) {V ι : Type} (B : SimpleGraph V) (z d : V)
    (c : V → ι) : Prop where
  ne : d ≠ z
  branched : Branched B z c
  le : ∀ a, a ≠ z → size z c a ≤ size z c d
  not_fits : ¬ Fits M B
  fits : ∀ (V' ι' : Type) [Finite V'] (B' : SimpleGraph V') (z' : V') (c' : V' → ι'),
    Branched B' z' c' → (∀ a, a ≠ z' → size z' c' a ≤ size z c d) →
    Nat.card {a // a ≠ z' ∧ size z' c' a = size z c d} <
      Nat.card {a // a ≠ z ∧ size z c a = size z c d} → Fits M B'

private theorem exists_extremal {M : Set FinGraph} (hone : (⟨1, ⊥⟩ : FinGraph) ∈ M) {n : ℕ}
    {H : SimpleGraph (Fin n)} (hn : 0 < n) (hH : ¬ Fits M H) :
    ∃ (V ι : Type) (_ : Finite V) (B : SimpleGraph V) (z d : V) (c : V → ι),
      Extremal M B z d c := by
  classical
  let P (s q : ℕ) : Prop := ∃ (V ι : Type) (_ : Finite V) (B : SimpleGraph V) (z : V) (c : V → ι),
    Branched B z c ∧ (∀ a, a ≠ z → size z c a ≤ s) ∧
      Nat.card {a // a ≠ z ∧ size z c a = s} = q ∧ ¬ Fits M B
  have hP : ∃ s, ∃ q, P s q := by
    refine ⟨n, _, Fin n, Unit, inferInstance, H, ⟨0, hn⟩, fun _ => (), fun _ _ _ _ _ => rfl,
      fun a _ => ?_, rfl, hH⟩
    exact (Finite.card_subtype_le _).trans (by simp)
  -- Take the least `s`, and then the least `q`.
  obtain ⟨s, ⟨q, hq, hqmin⟩, hsmin⟩ : ∃ s, (∃ q, P s q ∧ ∀ q' < q, ¬ P s q') ∧
      ∀ s' < s, ∀ q, ¬ P s' q :=
    ⟨Nat.find hP, ⟨Nat.find (Nat.find_spec hP), Nat.find_spec (Nat.find_spec hP),
      fun _ => Nat.find_min (Nat.find_spec hP)⟩, fun _ h q hq => Nat.find_min hP h ⟨q, hq⟩⟩
  obtain ⟨V, ι, hV, B, z, c, hB, hle, hcard, hfit⟩ := hq
  have hd : ∃ d, d ≠ z ∧ size z c d = s := by
    by_contra! hno
    have hlt (a : V) (ha : a ≠ z) : size z c a < s := (hle a ha).lt_of_ne (hno a ha)
    by_cases hz : ∃ a, a ≠ z
    · obtain ⟨a, ha⟩ := hz
      have := hlt a ha
      exact hsmin (s - 1) (by omega) _ ⟨V, ι, hV, B, z, c, hB,
        fun a ha => Nat.le_sub_one_of_lt (hlt a ha), rfl, hfit⟩
    · push Not at hz
      have hsub (a b : V) : a = b := (hz a).trans (hz b).symm
      refine hfit ⟨_, hone, ⟨⟨fun _ => (0 : Fin 1), fun a b _ => hsub a b⟩, fun {a b} => ?_⟩⟩
      simp [hsub a b]
  obtain ⟨d, hdz, rfl⟩ := hd
  refine ⟨V, ι, hV, B, z, d, c, hdz, hB, hle, hfit, fun V' ι' _ B' z' c' hB' hle' hlt => ?_⟩
  by_contra hfit'
  exact hqmin _ (hcard ▸ hlt) ⟨V', ι', inferInstance, B', z', c', hB', hle', rfl, hfit'⟩

/-! ### The gadget graph -/

-- The kinds of edges: inside a cell; from an arm to the root for the first or the second end of
-- its source edge; and between the roots for the ends of a source edge.
private inductive Rule
  | loc
  | near
  | far
  | tie

-- For each kind of edge, the pairs of cell vertices that it joins.
private abbrev Kit (S : Type) := Rule → S → S → Prop

-- A copy `i`, a cell `(u, v)`, and a vertex of the cell.
private abbrev Site (N R : ℕ) (S : Type) := Fin N × Fin R × Fin R × S

private inductive Link {N R : ℕ} {S : Type} (K : Kit S) (E : Fin R → Fin R → Prop) :
    Site N R S → Site N R S → Prop
  | loc {i u v p q} : K .loc p q → Link K E (i, u, v, p) (i, u, v, q)
  | near {i u v p q} : E u v → K .near p q → Link K E (i, u, v, p) (i, u, u, q)
  | far {i u v p q} : E u v → K .far p q → Link K E (i, u, v, p) (i, v, v, q)
  | tie {i u v p q} : E u v → K .tie p q → Link K E (i, u, u, p) (i, v, v, q)

private theorem link_iff {N R : ℕ} {S : Type} {K : Kit S} {E : Fin R → Fin R → Prop}
    {i i' : Fin N} {u v u' v' : Fin R} {p q : S} :
    Link K E (i, u, v, p) (i', u', v', q) ↔ i = i' ∧ ((u = u' ∧ v = v' ∧ K .loc p q) ∨
      (u' = v' ∧ E u v ∧ (u = u' ∧ K .near p q ∨ v = u' ∧ K .far p q)) ∨
        (u = v ∧ u' = v' ∧ E u u' ∧ K .tie p q)) := by
  constructor
  · rintro (h | ⟨hE, h⟩ | ⟨hE, h⟩ | ⟨hE, h⟩) <;> simp [*]
  · rintro ⟨rfl, ⟨rfl, rfl, h⟩ | ⟨rfl, hE, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩ | ⟨rfl, rfl, hE, h⟩⟩
    exacts [.loc h, .near hE h, .far hE h, .tie hE h]

private def net (N : ℕ) {R : ℕ} {S : Type} (K : Kit S) (E : Fin R → Fin R → Prop) :
    SimpleGraph (Site N R S) := SimpleGraph.fromRel (Link K E)

section Gadget

variable {V ι : Type} {B : SimpleGraph V} {z d : V} {c : V → ι} {m : ℕ} {X : SimpleGraph (Fin m)}
  {pad : Fin m → Prop} {N R : ℕ} {E : Fin R → Fin R → Prop}

variable (z d c) in
-- The branch of `d`.
private def Arm (y : V) : Prop := y ≠ z ∧ c y = c d

-- A cell holds the vertices of `B` other than `d`, and the padding.
private abbrev Cell (d : V) (pad : Fin m → Prop) := {y : V // y ≠ d} ⊕ {a : Fin m // pad a}

variable (B z d c X pad) in
private def kit : Kit (Cell d pad)
  | .loc, .inl y, .inl y' => B.Adj y y' ∧ (Arm z d c y ↔ Arm z d c y')
  | .loc, .inr a, .inr a' => X.Adj a a'
  | .near, .inl y, .inl y' => Arm z d c y ∧ y' = z ∧ B.Adj y z
  | .far, .inl y, .inl y' => Arm z d c y ∧ y' = z ∧ B.Adj y d
  | .tie, .inl y, .inl y' => y = z ∧ y' = z ∧ B.Adj z d
  | _, _, _ => False

-- An edge stays in one copy, and joins two vertices of `B` or two vertices of the padding.
private theorem adj_same {x y : Site N R (Cell d pad)}
    (h : (net N (kit B z d c X pad) E).Adj x y) :
    x.1 = y.1 ∧ x.2.2.2.isRight = y.2.2.2.isRight := by
  have aux {x y : Site N R (Cell d pad)} (h : Link (kit B z d c X pad) E x y) :
      x.1 = y.1 ∧ x.2.2.2.isRight = y.2.2.2.isRight := by
    obtain (h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩) := h <;> rename_i p q <;> rcases p with y | a <;>
      rcases q with y' | a' <;> first | exact ⟨rfl, rfl⟩ | exact h.elim
  exact h.2.elim aux fun h => ⟨(aux h).1.symm, (aux h).2.symm⟩

private theorem adj_inr {i : Fin N} {u v : Fin R} {a b : {a : Fin m // pad a}} :
    (net N (kit B z d c X pad) E).Adj (i, u, v, .inr a) (i, u, v, .inr b) ↔ X.Adj a.1 b.1 := by
  refine ⟨fun h => ?_, fun h => ⟨fun he => ?_, .inl (.loc h)⟩⟩
  · rcases h.2 with h | h <;> obtain (h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩) := h <;>
      first | exact h | exact h.symm | exact h.elim
  · simp only [Prod.mk.injEq, Sum.inr.injEq, true_and] at he
    exact h.ne (congrArg Subtype.val he)

/-! ### Deleting a vertex cover -/

variable {C : Finset (Fin R)} {e : Fin m → Fin m}

variable (z d pad C) in
-- The vertices to delete: the roots of the vertices of `C`.
private def Deleted : Site N R (Cell d pad) → Prop
  | (_, u, v, .inl y) => u = v ∧ y = z ∧ u ∈ C
  | (_, _, _, .inr _) => False

variable (z d c pad E C e) in
open Classical in
-- The part to which a vertex belongs after the deletion: that of a cell, or one of the parts of
-- its padding. The arm of an edge belongs to the cell of an end that is kept, if there is one.
private noncomputable def home :
    Site N R (Cell d pad) → (Fin N × Fin R × Fin R) × Option (Fin m)
  | (i, u, v, .inl y) =>
      (if Arm z d c y ∧ E u v then if u ∈ C then (i, v, v) else (i, u, u) else (i, u, v), none)
  | (i, u, v, .inr a) => ((i, u, v), some (e a))

private theorem home_eq_of_link (hX : ∀ a b, X.Adj a b → e a = e b)
    (hC : ∀ u v, E u v → u ∈ C ∨ v ∈ C) {x y : Site N R (Cell d pad)}
    (h : Link (kit B z d c X pad) E x y) (hx : ¬ Deleted z d pad C x)
    (hy : ¬ Deleted z d pad C y) : home z d c pad E C e x = home z d c pad E C e y := by
  classical
  obtain (h | ⟨hE, h⟩ | ⟨hE, h⟩ | ⟨hE, h⟩) := h <;> rename_i i u v p q <;>
    rcases p with y | a <;> rcases q with y' | a' <;> try exact h.elim
  · have h' : Arm z d c y ↔ Arm z d c y' := h.2
    simp only [home, h']
  · simp only [home, hX _ _ h]
  · have hu : u ∉ C := fun hu => hy ⟨rfl, h.2.1, hu⟩
    simp [home, h.1, hE, hu, show ¬ Arm z d c y' from fun h' => h'.1 h.2.1]
  · have hv : v ∉ C := fun hv => hy ⟨rfl, h.2.1, hv⟩
    simp [home, h.1, hE, (hC u v hE).resolve_right hv,
      show ¬ Arm z d c y' from fun h' => h'.1 h.2.1]
  · exact ((hC u v hE).elim (fun h' => hx ⟨rfl, h.1, h'⟩) fun h' => hy ⟨rfl, h.2.1, h'⟩).elim

private theorem card_lt {α β : Type} [Finite β] {f : α → β} (hf : Function.Injective f) {b : β}
    (hb : ∀ a, f a ≠ b) : Nat.card α < Nat.card β := by
  have := Fintype.ofFinite β
  have := Fintype.ofInjective f hf
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_of_notMem f hf (b := b) (by rintro ⟨a, h⟩; exact hb a h)

-- The part of a cell is rooted at the root of the cell. Its branches are those of `B`, without the
-- arm, and arms without the vertex `d`. So it is smaller than `B`.
private theorem fits_home [Finite V] {M : Set FinGraph} (hB : Extremal M B z d c)
    (σ : Fin N × Fin R × Fin R) : Fits M ((net N (kit B z d c X pad) E).induce
      {x | home z d c pad E C e x = (σ, none)}) := by
  let F := {x // home z d c pad E C e x = (σ, none)}
  let root : F := ⟨(σ.1, σ.2.1, σ.2.2, .inl ⟨z, hB.ne.symm⟩), by simp [home, Arm]⟩
  let cell (x : F) : Fin N × Fin R × Fin R := (x.1.1, x.1.2.1, x.1.2.2.1)
  let val (x : F) : V := x.1.2.2.2.elim (·.1) fun _ => z
  have hval (x : F) : val x ≠ d := by
    obtain ⟨⟨i, u, v, y | a⟩, hx⟩ := x
    exacts [y.2, hB.ne.symm]
  have hinj (x y : F) (h₁ : cell x = cell y) (h₂ : val x = val y) : x = y := by
    obtain ⟨⟨i, u, v, p | a⟩, hx⟩ := x <;> obtain ⟨⟨i', u', v', p' | a'⟩, hy⟩ := y <;>
      simp [home] at hx hy
    simp only [cell, Prod.mk.injEq] at h₁
    obtain ⟨rfl, rfl, rfl⟩ := h₁
    obtain rfl : p = p' := Subtype.ext h₂
    rfl
  have hcell (x : F) (h : ¬ Arm z d c (val x)) : cell x = σ := by
    obtain ⟨⟨i, u, v, p | a⟩, hx⟩ := x
    · have h' : ¬ Arm z d c p := h
      simpa [home, h'] using hx
    · simp [home] at hx
  have hroot (x : F) (h : x ≠ root) : val x ≠ z := fun hv =>
    h (hinj x root ((hcell x fun h => h.1 hv).trans rfl) hv)
  let lab (x : F) : (Fin N × Fin R × Fin R) × ι := (cell x, c (val x))
  have hinj' (a : F) {b b' : {b // b ≠ root ∧ lab b = lab a}} (h : val b.1 = val b'.1) : b = b' :=
    Subtype.ext (hinj _ _ ((congrArg Prod.fst b.2.2).trans (congrArg Prod.fst b'.2.2).symm) h)
  have hsize (a : F) : size root lab a ≤ size z c (val a) :=
    Nat.card_le_card_of_injective
      (fun b => ⟨val b.1, hroot b.1 b.2.1, congrArg Prod.snd b.2.2⟩)
      fun b b' h => hinj' a (congrArg Subtype.val h)
  have hsize' (a : F) (h : c (val a) = c d) : size root lab a < size z c d :=
    card_lt (f := fun b => ⟨val b.1, hroot b.1 b.2.1, (congrArg Prod.snd b.2.2).trans h⟩)
      (fun b b' h => hinj' a (congrArg Subtype.val h)) (b := ⟨d, hB.ne, rfl⟩)
      fun b h => hval b.1 (congrArg Subtype.val h)
  refine hB.fits F _ _ root lab ?_ (fun a ha => (hsize a).trans (hB.le _ (hroot a ha))) ?_
  · have aux (a b : F) (ha : a ≠ root) (hb : b ≠ root)
        (h : Link (kit B z d c X pad) E a.1 b.1) : lab a = lab b := by
      have ha' := hroot a ha
      have hb' := hroot b hb
      obtain ⟨x, hx⟩ := a
      obtain ⟨y, hy⟩ := b
      obtain (h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩) := h <;> rename_i i u v p q <;>
        rcases p with y | a <;> rcases q with y' | a' <;>
        try first | exact h.elim | exact (hb' h.2.1).elim
      · exact Prod.ext rfl (hB.branched _ _ ha' hb' h.1)
      · simp [home] at hx
    exact fun a b ha hb hab => hab.2.elim (aux a b ha hb) fun h => (aux b a hb ha h).symm
  · refine card_lt (f := fun x => ⟨val x.1, hroot x.1 x.2.1,
      (hB.le _ (hroot x.1 x.2.1)).antisymm (x.2.2.symm.le.trans (hsize x.1))⟩) (fun x y h => ?_)
      (b := ⟨d, hB.ne, rfl⟩) fun x h => hval x.1 (congrArg Subtype.val h)
    refine Subtype.ext (hinj _ _ ?_ (congrArg Subtype.val h))
    rw [hcell x.1 fun h => (hsize' x.1 h.2).ne x.2.2, hcell y.1 fun h => (hsize' y.1 h.2).ne y.2.2]

private theorem property_of_cover [Finite V] {Φ : GraphProperty} {M : Set FinGraph}
    (hM : Safe Φ M) (hB : Extremal M B z d c) (hX : ∀ a b, X.Adj a b → e a = e b)
    (hpad : ∀ a, pad a → Fits M (X.induce {b | e b = e a})) (hC : ∀ u v, E u v → u ∈ C ∨ v ∈ C)
    {n : ℕ} (f : Fin n ↪ Site N R (Cell d pad)) (hf : ∀ a, ¬ Deleted z d pad C (f a)) :
    Φ n ((net N (kit B z d c X pad) E).comap f) := by
  refine hM.of_labels (fun a => home z d c pad E C e (f a)) (fun a b hab => ?_) fun a => ?_
  · exact hab.2.elim (fun h => home_eq_of_link hX hC h (hf a) (hf b))
      fun h => (home_eq_of_link hX hC h (hf b) (hf a)).symm
  · rcases hx : f a with ⟨i, u, v, y | p⟩
    · obtain ⟨σ, hσ⟩ : ∃ σ, home z d c pad E C e (i, u, v, .inl y) = (σ, none) := ⟨_, rfl⟩
      rw [hσ]
      exact (fits_home hB σ).mono ⟨⟨fun b => ⟨f b.1, b.2⟩, fun b b' h =>
        Subtype.ext (f.injective (congrArg Subtype.val h))⟩, Iff.rfl⟩
    · have hfib (b : {b | home z d c pad E C e (f b) =
          home z d c pad E C e (i, u, v, .inr p)}) :
          ∃ q : {a // pad a}, f b.1 = (i, u, v, .inr q) ∧ e q.1 = e p.1 := by
        obtain ⟨b, hb⟩ := b
        change home z d c pad E C e (f b) = _ at hb
        rcases hy : f b with ⟨i', u', v', y | q⟩
        · simp [hy, home] at hb
        · simp only [hy, home, Prod.mk.injEq, Option.some.injEq] at hb
          obtain ⟨⟨rfl, rfl, rfl⟩, h⟩ := hb
          exact ⟨q, rfl, h⟩
      choose g hg he using hfib
      refine (hpad p.1 p.2).mono ⟨⟨fun b => ⟨(g b).1, he b⟩, fun b b' h => ?_⟩, fun {b b'} => ?_⟩
      · have hgb : g b = g b' := Subtype.ext (congrArg Subtype.val h :)
        exact Subtype.ext (f.injective ((hg b).trans (hgb ▸ (hg b').symm)))
      · change X.Adj (g b).1 (g b').1 ↔ (net N (kit B z d c X pad) E).Adj (f b.1) (f b'.1)
        rw [hg, hg, adj_inr]

private theorem card_deleted_le :
    Nat.card {x : Site N R (Cell d pad) // Deleted z d pad C x} ≤ N * C.card := by
  have key (x : {x : Site N R (Cell d pad) // Deleted z d pad C x}) :
      ∃ (i : Fin N) (u : C) (h : z ≠ d), x.1 = (i, u.1, u.1, .inl ⟨z, h⟩) := by
    obtain ⟨⟨i, u, v, y | a⟩, h⟩ := x
    · obtain ⟨rfl, hz, hu⟩ := h
      obtain ⟨y, hy⟩ := y
      obtain rfl : y = z := hz
      exact ⟨i, ⟨u, hu⟩, hy, rfl⟩
    · exact h.elim
  choose i u h hx using key
  have := Nat.card_le_card_of_injective (fun x => (i x, u x)) fun x y hxy => Subtype.ext <| by
    simp only [Prod.mk.injEq] at hxy
    rw [hx x, hx y, hxy.1, hxy.2]
  simpa using this

/-! ### A large induced subgraph with the property gives a vertex cover -/

variable (c pad) in
open Classical in
-- The copy of `B` at the edge `u v`: `z` goes to the root of `u`, and `d` to the root of `v`.
private noncomputable def place (hd : d ≠ z) (i : Fin N) (u v : Fin R) (y : V) :
    Site N R (Cell d pad) :=
  if h : y = d then (i, v, v, .inl ⟨z, hd.symm⟩)
  else (i, u, if Arm z d c y then v else u, .inl ⟨y, h⟩)

private theorem place_cases (hd : d ≠ z) (i : Fin N) (u v : Fin R) (y : V) :
    ∃ w w' p, (w = u ∨ w = v) ∧ place c pad hd i u v y = (i, w, w', .inl p) := by
  unfold place
  split_ifs
  exacts [⟨_, _, _, .inr rfl, rfl⟩, ⟨_, _, _, .inl rfl, rfl⟩, ⟨_, _, _, .inl rfl, rfl⟩]

private theorem place_injective (hd : d ≠ z) (i : Fin N) {u v : Fin R} (huv : u ≠ v) :
    Function.Injective (place c pad hd i u v) := by
  intro y y' h
  unfold place at h
  split_ifs at h <;> simp_all

private theorem place_adj (hd : d ≠ z) (hB : Branched B z c) (hE : ∀ u, ¬ E u u) (i : Fin N)
    {u v : Fin R} (huv : E u v) (y y' : V) :
    (net N (kit B z d c X pad) E).Adj (place c pad hd i u v y) (place c pad hd i u v y') ↔
      B.Adj y y' := by
  have hne : u ≠ v := fun h => hE v (h ▸ huv)
  have hz : ¬ Arm z d c z := fun h => h.1 rfl
  have hsymm := @SimpleGraph.Adj.symm _ B
  have hirr (a : V) : ¬ B.Adj a a := B.irrefl
  have fwd (y y' : V) (h : Link (kit B z d c X pad) E (place c pad hd i u v y)
      (place c pad hd i u v y')) : B.Adj y y' := by
    unfold place at h
    split_ifs at h <;> simp only [link_iff, kit, true_and] at h <;> grind
  have bwd (y y' : V) (h : B.Adj y y') : Link (kit B z d c X pad) E (place c pad hd i u v y)
      (place c pad hd i u v y') ∨ Link (kit B z d c X pad) E (place c pad hd i u v y')
      (place c pad hd i u v y) := by
    unfold place
    split_ifs <;> simp only [link_iff, kit, true_and] <;> grind [Branched, Arm]
  exact ⟨fun h => h.2.elim (fwd y y') fun h => (fwd y' y h).symm,
    fun h => ⟨(place_injective hd i hne).ne h.ne, bwd y y' h⟩⟩

-- Copies of `B` at edges `u a, v a` in different copies `j a`, and the padding of one cell,
-- contain `X`.
private theorem exists_copy (hd : d ≠ z) (hB : Branched B z c) (hE : ∀ u, ¬ E u u)
    (hX : ∀ a b, X.Adj a b → e a = e b) (hpad : ∀ a b, e a = e b → pad a → pad b)
    (hfit : ∀ a, ¬ pad a → Nonempty (X.induce {b | e b = e a} ↪g B)) (o : Fin m)
    (j : Fin m ↪ Fin N) {u v : Fin m → Fin R} (huv : ∀ a, E (u a) (v a)) :
    ∃ θ : Fin m → Site N R (Cell d pad), Function.Injective θ ∧
      (net N (kit B z d c X pad) E).comap θ = X ∧
      ∀ a, ∃ b w w' p, (w = u b ∨ w = v b) ∧ θ a = (j b, w, w', p) := by
  classical
  -- An embedding into `B` for each part of `X` outside the padding.
  have hpart (l : Fin m) : ∃ g : Fin m → V, ∀ a b, ¬ pad a → e a = l → e b = l →
      (g a = g b → a = b) ∧ (B.Adj (g a) (g b) ↔ X.Adj a b) := by
    by_cases h : ∃ a, ¬ pad a ∧ e a = l
    · obtain ⟨a, ha, rfl⟩ := h
      obtain ⟨φ⟩ := hfit a ha
      refine ⟨fun b => if hb : e b = e a then φ ⟨b, hb⟩ else z, fun b b' _ hb hb' => ?_⟩
      simp only [hb, hb', dite_true]
      exact ⟨fun h => congrArg Subtype.val (φ.injective h), φ.map_adj_iff⟩
    · exact ⟨fun _ => z, fun a _ ha hl => (h ⟨a, ha, hl⟩).elim⟩
  choose g hg using hpart
  let θ (a : Fin m) : Site N R (Cell d pad) :=
    if h : pad a then (j o, u o, v o, .inr ⟨a, h⟩)
    else place c pad hd (j (e a)) (u (e a)) (v (e a)) (g (e a) a)
  have hθpad {a : Fin m} (h : pad a) : θ a = (j o, u o, v o, .inr ⟨a, h⟩) := dite_eq_left h
  have hθout {a : Fin m} (h : ¬ pad a) :
      θ a = place c pad hd (j (e a)) (u (e a)) (v (e a)) (g (e a) a) := dite_eq_right h
  have hθcases {a : Fin m} (h : ¬ pad a) : ∃ w w' p, (w = u (e a) ∨ w = v (e a)) ∧
      θ a = (j (e a), w, w', .inl p) := hθout h ▸ place_cases ..
  have hne (a : Fin m) : u a ≠ v a := fun h => hE _ (h ▸ huv a)
  -- Equal and adjacent vertices come from the padding or from one part outside it.
  have hsplit (a b : Fin m) (h₁ : (θ a).1 = (θ b).1)
      (h₂ : (θ a).2.2.2.isRight = (θ b).2.2.2.isRight) :
      pad a ∧ pad b ∨ ¬ pad a ∧ ¬ pad b ∧ e a = e b := by
    by_cases ha : pad a <;> by_cases hb : pad b
    · exact .inl ⟨ha, hb⟩
    · obtain ⟨_, _, _, -, h⟩ := hθcases hb
      simp [hθpad ha, h] at h₂
    · obtain ⟨_, _, _, -, h⟩ := hθcases ha
      simp [hθpad hb, h] at h₂
    · obtain ⟨_, _, _, -, h⟩ := hθcases ha
      obtain ⟨_, _, _, -, h'⟩ := hθcases hb
      rw [h, h'] at h₁
      exact .inr ⟨ha, hb, j.injective h₁⟩
  refine ⟨θ, fun a b h => ?_, ?_, fun a => ?_⟩
  · rcases hsplit a b (by rw [h]) (by rw [h]) with ⟨ha, hb⟩ | ⟨ha, hb, hab⟩
    · simpa [hθpad ha, hθpad hb] using h
    · rw [hθout ha, hθout hb, hab] at h
      exact (hg (e b) a b ha hab rfl).1 (place_injective hd _ (hne _) h)
  · ext a b
    rw [SimpleGraph.comap_adj]
    by_cases h : pad a ∧ pad b ∨ ¬ pad a ∧ ¬ pad b ∧ e a = e b
    · rcases h with ⟨ha, hb⟩ | ⟨ha, hb, hab⟩
      · rw [hθpad ha, hθpad hb, adj_inr]
      · rw [hθout ha, hθout hb, hab, place_adj hd hB hE _ (huv _)]
        exact (hg (e b) a b ha hab rfl).2
    · refine iff_of_false (fun h' => h (hsplit a b (adj_same h').1 (adj_same h').2)) fun h' => h ?_
      have hab := hX a b h'
      by_cases ha : pad a
      exacts [.inl ⟨ha, hpad a b hab ha⟩, .inr ⟨ha, fun hb => ha (hpad b a hab.symm hb), hab⟩]
  · by_cases h : pad a
    · exact ⟨o, _, _, _, .inl rfl, hθpad h⟩
    · obtain ⟨w, w', p, hw, h⟩ := hθcases h
      exact ⟨_, w, w', _, hw, h⟩

-- If `T` has at most `k` elements per copy on average, then `m` copies have at most `k` each.
private theorem exists_light_copies {k : ℕ} (hm : 0 < m) (hk : k < R)
    (T : Finset (Fin (m * R) × Fin R)) (hT : T.card ≤ m * R * k) :
    ∃ j : Fin m ↪ Fin (m * R), ∀ a, (Finset.univ.filter fun u => (j a, u) ∈ T).card ≤ k := by
  classical
  let hit (i : Fin (m * R)) : Finset (Fin R) := Finset.univ.filter fun u => (i, u) ∈ T
  let good : Finset (Fin (m * R)) := Finset.univ.filter fun i => (hit i).card ≤ k
  have hsum : T.card = ∑ i, (hit i).card := by
    simp only [hit, Finset.card_filter]
    rw [← Fintype.sum_prod_type' (f := fun i u => if (i, u) ∈ T then 1 else 0)]
    simp
  have hbad : goodᶜ.card * (k + 1) ≤ T.card := by
    rw [hsum, ← smul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ (fun i => (hit i).card) _ fun i hi => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
    simpa [good] using hi
  have hgood : m ≤ good.card := by
    by_contra! h
    rw [Finset.card_compl, Fintype.card_fin, Nat.sub_mul] at hbad
    have h₁ : good.card * (k + 1) ≤ (m - 1) * R := Nat.mul_le_mul (by omega) hk
    have h₂ : (m - 1) * R + R = m * R := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    have h₃ : m * R * (k + 1) = m * R * k + m * R := Nat.mul_succ ..
    omega
  refine ⟨(good.orderEmbOfCardLe hgood).toEmbedding, fun a => ?_⟩
  exact (Finset.mem_filter.mp (good.orderEmbOfCardLe_mem hgood a)).2

private theorem cover_of_property [Finite V] {Φ : GraphProperty} (hΦ : IsHereditary Φ)
    (hd : d ≠ z) (hB : Branched B z c) (hE : ∀ u, ¬ E u u) (hX : ∀ a b, X.Adj a b → e a = e b)
    (hpad : ∀ a b, e a = e b → pad a → pad b)
    (hfit : ∀ a, ¬ pad a → Nonempty (X.induce {b | e b = e a} ↪g B)) (hXΦ : ¬ Φ m X)
    (hm : 0 < m) {n k : ℕ} (hk : k < R) (f : Fin n ↪ Site (m * R) R (Cell d pad))
    (hcard : Nat.card (Site (m * R) R (Cell d pad)) ≤ n + m * R * k)
    (hf : Φ n ((net (m * R) (kit B z d c X pad) E).comap f)) :
    ∃ C : Finset (Fin R), C.card ≤ k ∧ ∀ u v, E u v → u ∈ C ∨ v ∈ C := by
  classical
  have := Fintype.ofFinite (Site (m * R) R (Cell d pad))
  by_contra! hno
  -- Record the copy and the first end of the cell of every vertex outside the range of `f`.
  let T : Finset (Fin (m * R) × Fin R) := (Finset.univ.map f)ᶜ.image fun x => (x.1, x.2.1)
  have hT : T.card ≤ m * R * k := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin,
      ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨j, hj⟩ := exists_light_copies hm hk T hT
  choose u v huv hu hv using fun a => hno _ (hj a)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
  obtain ⟨θ, hθinj, hθ, hθf⟩ := exists_copy hd hB hE hX hpad hfit ⟨0, hm⟩ j huv
  have hrange (a : Fin m) : ∃ x, f x = θ a := by
    obtain ⟨b, w, w', p, hw, ha⟩ := hθf a
    by_contra! h
    have hT' : (j b, w) ∈ T :=
      Finset.mem_image.mpr ⟨(j b, w, w', p), by simpa [ha] using h, rfl⟩
    rcases hw with rfl | rfl
    exacts [hu b hT', hv b hT']
  choose x hx using hrange
  have := hΦ _ ⟨x, fun a b h => hθinj (by rw [← hx, ← hx, h])⟩ hf
  rw [SimpleGraph.comap_comap] at this
  exact hXΦ (hθ ▸ (funext hx : f ∘ x = θ) ▸ this)

end Gadget

-- The gadget for a property of all edgeless graphs: covers of at most `k` vertices correspond to
-- subgraphs with the property that miss at most `m * R * k` vertices.
private theorem exists_kit {Φ : GraphProperty} (hΦ : IsHereditary Φ) (hbot : ∀ n, Φ n ⊥)
    (hfail : ∃ n, ∃ G, ¬ Φ n G) :
    ∃ (S : Type) (_ : Finite S) (_ : Nonempty S) (K : Kit S) (m : ℕ), 0 < m ∧
      ∀ (R : ℕ) (E : Fin R → Fin R → Prop) (k : ℕ), (∀ u, ¬ E u u) → k < R →
        ((∃ C : Finset (Fin R), C.card ≤ k ∧ ∀ u v, E u v → u ∈ C ∨ v ∈ C) ↔
          ∃ n, ∃ f : Fin n ↪ Site (m * R) R S, Nat.card (Site (m * R) R S) ≤ n + m * R * k ∧
            Φ n ((net (m * R) K E).comap f)) := by
  classical
  have pos {n : ℕ} {G : SimpleGraph (Fin n)} (h : ¬ Φ n G) : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (h (Subsingleton.elim ⊥ G ▸ hbot 0)).elim
    · exact hn
  obtain ⟨M, hone, hM, hmax⟩ := exists_maximal hbot
  obtain ⟨n₀, H, hH⟩ := hfail
  have hHM : ¬ Fits M H := fun h => hH (hM.of_labels (fun _ => ()) (fun _ _ _ => rfl)
    fun _ => h.mono (SimpleGraph.Embedding.induce _))
  obtain ⟨V, ι, hV, B, z, d, c, hB⟩ := exists_extremal hone (pos hH) hHM
  -- By maximality, adding `B` to `M` gives a graph `X` without the property.
  let w : V ≃ Fin (Nat.card V) := Finite.equivFin V
  let g : FinGraph := ⟨Nat.card V, B.comap w.symm⟩
  have hBg : Nonempty (B ↪g g.2) := ⟨⟨w.toEmbedding, by simp [g]⟩⟩
  have hgB : g.2 ↪g B := SimpleGraph.Embedding.comap w.symm.toEmbedding B
  have hg : ¬ Safe Φ (insert g M) := fun h =>
    hB.not_fits ⟨g, hmax h (Set.subset_insert g M) (Set.mem_insert g M), hBg⟩
  simp only [Safe, not_forall] at hg
  obtain ⟨m, X, e, hX, hXM, hXΦ⟩ := hg
  let pad (a : Fin m) : Prop := Fits M (X.induce {b | e b = e a})
  have hpad (a b : Fin m) (h : e a = e b) (ha : pad a) : pad b := by
    change Fits M (X.induce {b' | e b' = e b})
    rwa [← h]
  have hfit (a : Fin m) (ha : ¬ pad a) : Nonempty (X.induce {b | e b = e a} ↪g B) := by
    obtain ⟨g', hg', ⟨φ⟩⟩ := hXM a
    rcases Set.mem_insert_iff.mp hg' with rfl | hg'
    · exact ⟨hgB.comp φ⟩
    · exact (ha ⟨g', hg', ⟨φ⟩⟩).elim
  refine ⟨Cell d pad, inferInstance, ⟨.inl ⟨z, hB.ne.symm⟩⟩, kit B z d c X pad, m, pos hXΦ,
    fun R E k hE hk => ⟨?_, ?_⟩⟩
  · rintro ⟨C, hCk, hC⟩
    let F := {x : Site (m * R) R (Cell d pad) // ¬ Deleted z d pad C x}
    refine ⟨Nat.card F, (Finite.equivFin F).symm.toEmbedding.trans (Function.Embedding.subtype _),
      ?_, property_of_cover hM hB hX (fun a ha => ha) hC _ fun a =>
        ((Finite.equivFin F).symm a).2⟩
    have := Fintype.ofFinite (Site (m * R) R (Cell d pad))
    have h₁ := card_deleted_le (z := z) (d := d) (pad := pad) (N := m * R) (C := C)
    have h₂ := Nat.mul_le_mul_left (m * R) hCk
    have h₃ := Fintype.card_subtype_compl (fun x : Site (m * R) R (Cell d pad) =>
      Deleted z d pad C x)
    rw [Nat.card_eq_fintype_card] at h₁ ⊢
    simp only [F, Nat.card_eq_fintype_card]
    omega
  · rintro ⟨n, f, hcard, hf⟩
    exact cover_of_property hΦ hB.ne hB.branched hE hX hpad hfit hXΦ (pos hXΦ) hk f hcard hf

/-! ### The instance -/

private abbrev Edges := List (ℕ × ℕ)

private abbrev total (N R s : ℕ) : ℕ := N * (R * (R * s))

-- Number the vertices of the gadget graph, given a numbering `w` of the vertices of a cell.
private def number {N R s : ℕ} {S : Type} (w : S ≃ Fin s) : Site N R S ≃ Fin (total N R s) :=
  ((Equiv.refl _).prodCongr (((Equiv.refl _).prodCongr (((Equiv.refl _).prodCongr w).trans
    finProdFinEquiv)).trans finProdFinEquiv)).trans finProdFinEquiv

-- The four coordinates of the vertex with number `a`.
private def coords (R s a : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (a / (R * (R * s)), a % (R * (R * s)) / (R * s), a % (R * (R * s)) % (R * s) / s,
    a % (R * (R * s)) % (R * s) % s)

private theorem coords_number {N R s : ℕ} {S : Type} (w : S ≃ Fin s) (a : Fin (total N R s)) :
    coords R s a = (((number w).symm a).1.val, ((number w).symm a).2.1.val,
      ((number w).symm a).2.2.1.val, (w ((number w).symm a).2.2.2).val) := by
  simp [coords, number, finProdFinEquiv, Fin.divNat, Fin.modNat]

-- A kit on a finite type is given by four lists of pairs of numbers.
private def Lists {S : Type} {s : ℕ} (w : S ≃ Fin s) (K : Kit S) (T : Rule → Edges) : Prop :=
  ∀ r p q, ((w p).val, (w q).val) ∈ T r ↔ K r p q

private theorem exists_lists {S : Type} {s : ℕ} (w : S ≃ Fin s) (K : Kit S) :
    ∃ T, Lists w K T := by
  classical
  refine ⟨fun r => ((Finset.univ.filter fun x : Fin s × Fin s =>
    K r (w.symm x.1) (w.symm x.2)).image fun x => (x.1.val, x.2.val)).toList, fun r p q => ?_⟩
  simp [Fin.val_inj]

-- The edges of the source graph: pairs of distinct numbers below `n` that `L` lists in neither
-- order.
private def apart (n : ℕ) (L : Edges) (u v : ℕ) : Bool :=
  decide (u < n) && decide (v < n) && !decide (u = v) && !decide ((u, v) ∈ L) &&
    !decide ((v, u) ∈ L)

-- `Link` in coordinates.
private def linkB (T : Rule → Edges) (n : ℕ) (L : Edges) (x y : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let rule (r : Rule) := decide ((x.2.2.2, y.2.2.2) ∈ T r)
  decide (x.1 = y.1) &&
    (decide (x.2.1 = y.2.1) && decide (x.2.2.1 = y.2.2.1) && rule .loc ||
      (decide (y.2.1 = y.2.2.1) && apart n L x.2.1 x.2.2.1 &&
          (decide (x.2.1 = y.2.1) && rule .near || decide (x.2.2.1 = y.2.1) && rule .far) ||
        decide (x.2.1 = x.2.2.1) && decide (y.2.1 = y.2.2.1) && apart n L x.2.1 y.2.1 &&
          rule .tie))

-- Adjacency of the vertices with numbers `a` and `b`, or its negation if `flag` is set.
private def joined (T : Rule → Edges) (flag : Bool) (R s n : ℕ) (L : Edges) (a b : ℕ) : Bool :=
  (linkB T n L (coords R s a) (coords R s b) || linkB T n L (coords R s b) (coords R s a)) ^^ flag

private def links (T : Rule → Edges) (flag : Bool) (R s n : ℕ) (L : Edges) (M : ℕ) : Edges :=
  ((List.range M).product (List.range M)).filter fun e =>
    decide (e.1 < e.2) && joined T flag R s n L e.1 e.2

-- For a clique of size `t` in the graph of `L` on `n` vertices, all but `m * R * (n - t)`
-- vertices of the gadget graph are asked for. For `n < t` the bound exceeds the vertex count.
private def build (T : Rule → Edges) (flag : Bool) (m s R n : ℕ) (L : Edges) (t : ℕ) :
    InducedSubgraphWithPropertyPiInstance :=
  (total (m * R) R s, links T flag R s n L (total (m * R) R s),
    total (m * R) R s + m * R * t - m * R * n)

-- The complement if `flag` is set, and the graph itself otherwise.
private def turn (flag : Bool) {V : Type} (G : SimpleGraph V) : SimpleGraph V :=
  if flag then Gᶜ else G

private theorem turn_comap {flag : Bool} {V W : Type} {f : V → W} (hf : Function.Injective f)
    (G : SimpleGraph W) : (turn flag G).comap f = turn flag (G.comap f) := by
  cases flag
  · rfl
  · ext a b
    simp [turn, hf.ne_iff]

section Correct

variable {T : Rule → Edges} {flag : Bool} {m s R n t : ℕ} {L : Edges} {S : Type} {w : S ≃ Fin s}
  {K : Kit S}

private theorem linkB_iff {N : ℕ} (hT : Lists w K T) (a b : Fin (total N R s)) :
    linkB T n L (coords R s a) (coords R s b) = true ↔
      Link K (fun u v : Fin R => apart n L u v = true) ((number w).symm a)
        ((number w).symm b) := by
  rw [coords_number w, coords_number w]
  obtain ⟨i, u, v, p⟩ := (number w).symm a
  obtain ⟨i', u', v', p'⟩ := (number w).symm b
  simp only [linkB, link_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Fin.val_inj,
    hT _ p p', and_assoc]

private theorem mem_links {M a b : ℕ} : (a, b) ∈ links T flag R s n L M ↔
    (a < M ∧ b < M) ∧ a < b ∧ joined T flag R s n L a b = true := by
  simp [links]

private theorem simple_links (M : ℕ) : SimpleEdgeList M (links T flag R s n L M) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨a, b⟩ h
  obtain ⟨⟨ha, hb⟩, hab, -⟩ := mem_links.mp h
  exact ⟨ha, hb, hab.ne, fun h' => hab.asymm (mem_links.mp h').2.1⟩

private theorem graph_links {N : ℕ} (hT : Lists w K T) :
    edgeGraph (total N R s) (links T flag R s n L (total N R s)) =
      turn flag ((net N K fun u v : Fin R => apart n L u v = true).comap (number w).symm) := by
  ext a b
  have hadj : (edgeGraph (total N R s) (links T flag R s n L (total N R s))).Adj a b ↔
      a ≠ b ∧ joined T flag R s n L a b = true := by
    rw [edgeGraph, SimpleGraph.fromRel_adj, mem_links, mem_links,
      show joined T flag R s n L b a = joined T flag R s n L a b by
        simp only [joined, Bool.or_comm]]
    refine and_congr_right fun hne => ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h <;> simp [h, h.not_gt]
  have hlink : (linkB T n L (coords R s a) (coords R s b) ||
      linkB T n L (coords R s b) (coords R s a)) = true ↔
      Link K (fun u v : Fin R => apart n L u v = true) ((number w).symm a) ((number w).symm b) ∨
        Link K (fun u v : Fin R => apart n L u v = true) ((number w).symm b)
          ((number w).symm a) := by
    rw [Bool.or_eq_true, linkB_iff hT, linkB_iff hT]
  rw [hadj, joined]
  cases flag
  · rw [Bool.xor_false, hlink]
    simp [turn, net, SimpleGraph.fromRel_adj]
  · rw [Bool.xor_true, Bool.not_eq_true', ← Bool.not_eq_true, hlink]
    simp only [turn, ite_true, SimpleGraph.compl_adj, SimpleGraph.comap_adj, net,
      SimpleGraph.fromRel_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    tauto

-- A clique of size `t` is what a vertex cover of the source graph leaves among the numbers
-- below `n`.
private theorem cover_iff_clique (hR : n < R) (htn : t ≤ n)
    (hL : ∀ e ∈ L, e.1 < e.2 ∧ e.2 < n) :
    (∃ C : Finset (Fin R), C.card ≤ n - t ∧ ∀ u v : Fin R, apart n L u v = true → u ∈ C ∨ v ∈ C) ↔
      ∃ A : Finset ℕ, (∀ v ∈ A, v < n) ∧ A.card = t ∧ ∀ u ∈ A, ∀ v ∈ A, u < v → (u, v) ∈ L := by
  classical
  simp only [apart, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨C, hCk, hC⟩
    have hcard : t ≤ (Finset.range n \ C.image Fin.val).card := by
      have h₁ := Finset.le_card_sdiff (C.image Fin.val) (Finset.range n)
      have h₂ := Finset.card_image_le (s := C) (f := Fin.val)
      rw [Finset.card_range] at h₁
      omega
    obtain ⟨A, hA, hAt⟩ := Finset.exists_subset_card_eq hcard
    have hout {v : ℕ} (hv : v ∈ A) : v < n ∧ ∀ h : v < R, (⟨v, h⟩ : Fin R) ∉ C := by
      obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp (hA hv)
      exact ⟨Finset.mem_range.mp h₁, fun h h' => h₂ (Finset.mem_image.mpr ⟨_, h', rfl⟩)⟩
    refine ⟨A, fun v hv => (hout hv).1, hAt, fun u hu v hv huv => ?_⟩
    by_contra h
    obtain ⟨hun, huC⟩ := hout hu
    obtain ⟨hvn, hvC⟩ := hout hv
    refine (hC ⟨u, hun.trans hR⟩ ⟨v, hvn.trans hR⟩ ⟨⟨⟨⟨hun, hvn⟩, huv.ne⟩, h⟩, fun h' => ?_⟩).elim
      (huC _) (hvC _)
    exact huv.asymm (hL _ h').1
  · rintro ⟨A, hAn, rfl, hA⟩
    refine ⟨Finset.univ.filter fun u : Fin R => u.val ∈ Finset.range n \ A, ?_, fun u v h => ?_⟩
    · have hsub : A ⊆ Finset.range n := fun x hx => Finset.mem_range.mpr (hAn x hx)
      rw [← Finset.card_image_of_injective _ Fin.val_injective]
      refine (Finset.card_le_card (t := Finset.range n \ A) fun x hx => ?_).trans
        (by rw [Finset.card_sdiff_of_subset hsub, Finset.card_range])
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hu).2
    · obtain ⟨⟨⟨⟨hu, hv⟩, hne⟩, h₁⟩, h₂⟩ := h
      by_contra! hno
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_range,
        not_and, not_not] at hno
      rcases lt_or_gt_of_ne hne with h | h
      · exact h₁ (hA _ (hno.1 hu) _ (hno.2 hv) h)
      · exact h₂ (hA _ (hno.2 hv) _ (hno.1 hu) h)

private theorem build_correct [Nonempty S] {Φ : GraphProperty} (hT : Lists w K T) (hm : 0 < m)
    (hK : ∀ (R : ℕ) (E : Fin R → Fin R → Prop) (k : ℕ), (∀ u, ¬ E u u) → k < R →
      ((∃ C : Finset (Fin R), C.card ≤ k ∧ ∀ u v, E u v → u ∈ C ∨ v ∈ C) ↔
        ∃ n, ∃ f : Fin n ↪ Site (m * R) R S, Nat.card (Site (m * R) R S) ≤ n + m * R * k ∧
          Φ n (turn flag ((net (m * R) K E).comap f))))
    (hR : n < R) (hL : ∀ e ∈ L, e.1 < e.2 ∧ e.2 < n) :
    (WellFormed (build T flag m s R n L t) ∧
      InducedSubgraphWithPropertyPiFeasible Φ (build T flag m s R n L t)) ↔
      ∃ A : Finset ℕ, (∀ v ∈ A, v < n) ∧ A.card = t ∧ ∀ u ∈ A, ∀ v ∈ A, u < v → (u, v) ∈ L := by
  have hs : 0 < s := (w (Classical.arbitrary S)).pos
  have hcard : Nat.card (Site (m * R) R S) = total (m * R) R s := by
    rw [Nat.card_congr (number w), Nat.card_fin]
  have hbig : m * R * n < total (m * R) R s := by
    refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.mul_pos hm (by omega))
    exact hR.trans_le (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hs))
  change ((SimpleEdgeList (total (m * R) R s) (links T flag R s n L _) ∧
    0 < total (m * R) R s + m * R * t - m * R * n ∧
      total (m * R) R s + m * R * t - m * R * n ≤ total (m * R) R s) ∧
    ∃ n', total (m * R) R s + m * R * t - m * R * n ≤ n' ∧
      ∃ f : Fin n' ↪ Fin (total (m * R) R s),
        Φ n' ((edgeGraph _ (links T flag R s n L _)).comap f)) ↔ _
  by_cases htn : t ≤ n
  · have hsplit : m * R * n = m * R * t + m * R * (n - t) := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' htn]
    rw [← cover_iff_clique hR htn hL, hK R _ (n - t) (by simp [apart]) (by omega), hcard,
      graph_links hT]
    constructor
    · rintro ⟨-, n', hn', f, hΦ⟩
      refine ⟨n', f.trans (number w).symm.toEmbedding, by omega, ?_⟩
      rwa [turn_comap f.injective, SimpleGraph.comap_comap] at hΦ
    · rintro ⟨n', f, hn', hΦ⟩
      refine ⟨⟨simple_links _, by omega, by omega⟩, n', by omega,
        f.trans (number w).toEmbedding, ?_⟩
      rw [turn_comap (f.trans (number w).toEmbedding).injective, SimpleGraph.comap_comap]
      convert hΦ using 3
      ext a : 1
      exact (number w).symm_apply_apply (f a)
  · refine iff_of_false (fun h => ?_) fun ⟨A, hAn, hAt, _⟩ => htn ?_
    · have hle := h.1.2.2
      have : m * R * n < m * R * t :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos hm (by omega))
      omega
    · rw [← hAt, ← Finset.card_range n]
      exact Finset.card_le_card fun v hv => Finset.mem_range.mpr (hAn v hv)

end Correct

/-! ### Polynomial time -/

section Poly

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open PolyRaw (comp pair fst snd const boolOp natEq natLt natMul natAdd natSub natDiv)

variable {α : Type} [BitstringEncoding α]

-- A pair is listed if some entry contributes a mark.
private theorem polyListed {l : α → Edges} {u v : α → ℕ} (hl : PolyRaw l) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw fun a => decide ((u a, v a) ∈ l a) := by
  have hmark : PolyRaw fun q : α × ℕ × ℕ =>
      if decide (q.2.1 = u q.1) && decide (q.2.2 = v q.1) then [true] else [] :=
    PolyRaw.ite (boolOp (· && ·) (comp (pair (comp snd fst) (comp fst hu)) natEq)
      (comp (pair (comp snd snd) (comp fst hv)) natEq)) (const _) (const _)
  refine (comp (pair (const 0) (comp (PolyRaw.listFlatMap (f := fun a (e : ℕ × ℕ) =>
    if decide (e.1 = u a) && decide (e.2 = v a) then [true] else []) hl hmark)
      PolyRaw.length)) natLt).congr fun a => ?_
  rw [decide_eq_decide, List.length_pos_iff_exists_mem]
  simp only [List.mem_flatMap, Prod.exists, ← Bool.decide_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, x, y, h, hm⟩
    split at hm
    · next hxy => exact hxy.1 ▸ hxy.2 ▸ h
    · cases hm
  · exact fun h => ⟨true, _, _, h, by simp⟩

private theorem polyCoords (s : ℕ) {r a : α → ℕ} (hr : PolyRaw r) (ha : PolyRaw a) :
    PolyRaw fun x => coords (r x) s (a x) := by
  have mod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) : PolyRaw fun x => f x % g x :=
    comp (pair hf hg) BinaryNatArith.natMod_raw
  have h₁ := natMul hr (const s)
  have h₂ := natMul hr h₁
  have h₃ := mod ha h₂
  have h₄ := mod h₃ h₁
  exact pair (natDiv ha h₂) (pair (natDiv h₃ h₁) (pair (natDiv h₄ (const s)) (mod h₄ (const s))))

private theorem polyLinkB (T : Rule → Edges) {n : α → ℕ} {L : α → Edges}
    {f g : α → ℕ × ℕ × ℕ × ℕ} (hn : PolyRaw n) (hL : PolyRaw L) (hf : PolyRaw f)
    (hg : PolyRaw g) : PolyRaw fun x => linkB T (n x) (L x) (f x) (g x) := by
  have and {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) := boolOp (· && ·) hp hq
  have or {p q : α → Bool} (hp : PolyRaw p) (hq : PolyRaw q) := boolOp (· || ·) hp hq
  have not {p : α → Bool} (hp : PolyRaw p) := boolOp (fun a _ => !a) hp hp
  have eq {p q : α → ℕ} (hp : PolyRaw p) (hq : PolyRaw q) := comp (pair hp hq) natEq
  have lt {p q : α → ℕ} (hp : PolyRaw p) (hq : PolyRaw q) := comp (pair hp hq) natLt
  have edge {u v : α → ℕ} (hu : PolyRaw u) (hv : PolyRaw v) :
      PolyRaw fun x => apart (n x) (L x) (u x) (v x) :=
    and (and (and (and (lt hu hn) (lt hv hn)) (not (eq hu hv))) (not (polyListed hL hu hv)))
      (not (polyListed hL hv hu))
  have f₁ := comp hf fst
  have f₂ := comp (comp hf snd) fst
  have f₃ := comp (comp (comp hf snd) snd) fst
  have g₁ := comp hg fst
  have g₂ := comp (comp hg snd) fst
  have g₃ := comp (comp (comp hg snd) snd) fst
  have rule (r : Rule) := polyListed (const (T r)) (comp (comp (comp hf snd) snd) snd)
    (comp (comp (comp hg snd) snd) snd)
  exact and (eq f₁ g₁) (or (and (and (eq f₂ g₂) (eq f₃ g₃)) (rule .loc))
    (or (and (and (eq g₂ g₃) (edge f₂ f₃)) (or (and (eq f₂ g₂) (rule .near))
      (and (eq f₃ g₂) (rule .far))))
      (and (and (and (eq f₂ f₃) (eq g₂ g₃)) (edge f₂ g₂)) (rule .tie))))

-- A bit string, whose length bounds the number of vertices of the source graph, and the source
-- instance in the format of `cliqueToDensest`: vertex count, edges, clique size, and a number that
-- is not used here.
private abbrev Source := List Bool × ℕ × Edges × ℕ × ℕ

private abbrev order (m s : ℕ) (x : Source) : ℕ :=
  total (m * (x.1.length + 1)) (x.1.length + 1) s

private def transform (T : Rule → Edges) (flag : Bool) (m s : ℕ) (x : Source) :
    InducedSubgraphWithPropertyPiInstance :=
  build T flag m s (x.1.length + 1) x.2.1 x.2.2.1 x.2.2.2.1

private theorem polyTransform (T : Rule → Edges) (flag : Bool) (m s : ℕ) :
    PolyRaw (transform T flag m s) := by
  have hR : PolyRaw fun x : Source => x.1.length + 1 := comp (comp fst PolyRaw.length) PolyRaw.succ
  have hn : PolyRaw fun x : Source => x.2.1 := comp snd fst
  have hL : PolyRaw fun x : Source => x.2.2.1 := comp (comp snd snd) fst
  have ht : PolyRaw fun x : Source => x.2.2.2.1 := comp (comp (comp snd snd) snd) fst
  have hN := natMul (const m) hR
  have hM : PolyRaw (order m s) := natMul hN (natMul hR (natMul hR (const s)))
  have hrange : PolyRaw fun x => List.range (order m s x) :=
    PolyRaw.range hM (Polynomial.C (m * s) * (Polynomial.X + 1) ^ 3) fun x => by
      have hlen := PolyRaw.length_le_encode_list x.1
      have hle : x.1.length ≤ (bitEncode x).length := by
        rw [PolyRaw.encode_prod, List.length_append, length_delimit]
        omega
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
      calc order m s x = m * s * (x.1.length + 1) ^ 3 := by simp only [order, total]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
  have hrange' := comp (fst (α := Source) (β := ℕ)) hrange
  have hpairs := PolyRaw.listFlatMap (f := fun x a => (List.range (order m s x)).map (Prod.mk a))
    hrange (PolyRaw.listMap (f := fun q b => (q.2, b)) hrange' (pair (comp fst snd) snd))
  have hjoined : PolyRaw fun q : Source × ℕ × ℕ => joined T flag (q.1.1.length + 1) s q.1.2.1
      q.1.2.2.1 q.2.1 q.2.2 := by
    have hx := fst (α := Source) (β := ℕ × ℕ)
    have hn' := comp hx hn
    have hL' := comp hx hL
    have ha := polyCoords s (comp hx hR) (comp snd fst)
    have hb := polyCoords s (comp hx hR) (comp snd snd)
    exact boolOp (fun a b => (a || b) ^^ flag) (polyLinkB T hn' hL' ha hb)
      (polyLinkB T hn' hL' hb ha)
  have hlinks : PolyRaw fun x : Source =>
      links T flag (x.1.length + 1) s x.2.1 x.2.2.1 (order m s x) := by
    refine (PolyRaw.listFlatMap (f := fun (x : Source) (e : ℕ × ℕ) => if decide (e.1 < e.2) &&
      joined T flag (x.1.length + 1) s x.2.1 x.2.2.1 e.1 e.2 then [e] else []) hpairs
        (PolyRaw.ite (boolOp (· && ·) (comp snd natLt) hjoined) (PolyRaw.singleton snd)
          PolyRaw.nil)).congr fun x => ?_
    rw [links, ← List.filterMap_eq_filter, List.filterMap_eq_flatMap_toList]
    refine congrArg₂ _ (funext fun e => ?_) rfl
    simp only [Option.guard]
    split <;> rfl
  exact pair hM (pair hlinks (natSub (natAdd hM (natMul hN ht)) (natMul hN hn)))

end Poly

/-! ### The reduction -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open KeyTheorems.PHCollapse (polyEncode)

-- The reduction from SAT to CLIQUE writes a well-formed instance for every bit string.
private theorem reduceClique_eq (x : List Bool) : ∃ t n bits, bits.length = (pairs n).length ∧
    reduceClique x = encodeKG t n bits := by
  unfold reduceClique
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact ⟨1, 0, [], rfl, rfl⟩
  | some φ => exact ⟨_, _, _, by simp [cliqueBits], rfl⟩

-- The reduction needs no polynomial-time test for `Φ`; only membership in NP does.
private theorem polyManyOneRed_of_hereditary {Φ : GraphProperty} (hHer : IsHereditary Φ)
    (hNontriv : IsNontrivial Φ) : Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (inducedSubgraphWithPropertyPiDec Φ) := by
  classical
  obtain ⟨flag, hbot⟩ : ∃ flag, ∀ n, Φ n (turn flag ⊥) := by
    rcases bot_or_top hHer hNontriv.1 with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, fun n => by simpa [turn] using h n⟩
  obtain ⟨S, _, _, K, m, hm, hK⟩ := exists_kit (Φ := fun n G => Φ n (turn flag G))
    (fun a b G f h => by simpa only [turn_comap f.injective] using hHer _ f h) hbot (by
      obtain ⟨n, -, G, hG⟩ := hNontriv.2 0
      refine ⟨n, turn flag G, ?_⟩
      cases flag <;> simpa [turn] using hG)
  let w : S ≃ Fin (Nat.card S) := Finite.equivFin S
  obtain ⟨T, hT⟩ := exists_lists w K
  obtain ⟨F, hF, hFe⟩ := polyTransform T flag m (Nat.card S)
  refine ⟨fun x => F (delimit (bitEncode (reduceClique x)) ++ cliqueToDensest (reduceClique x)),
    (polyPack (isPolyTime_reduceClique.comp polyEncode)
      (isPolyTime_reduceClique.comp isPolyTime_cliqueToDensest)).comp hF, fun x => ?_⟩
  obtain ⟨t, n, bits, hb, hx⟩ := reduceClique_eq x
  have hsrc : cliqueToDensest (encodeKG t n bits) =
      bitEncode (n, edgesOfBits n bits, t, t.choose 2) := by
    simp [cliqueToDensest, hb]
  beta_reduce
  rw [satDec_eq_cliqueDec_reduceClique, hx, hsrc, ← PolyRaw.encode_pair, hFe, Bool.eq_iff_iff,
    cliqueDec, kgDec_encodeKG_eq_true, and_iff_right hb, exists_natClique_iff]
  simp only [inducedSubgraphWithPropertyPiDec, bitDecode_bitEncode, decide_eq_true_eq]
  rw [transform, build_correct hT hm hK (by simp [encodeKG]; omega) fun e he => edge_increasing he]
  refine exists_congr fun A => and_congr_right fun hA => and_congr_right fun _ =>
    forall₂_congr fun u _ => forall₂_congr fun v hv => forall_congr' fun huv => ?_
  exact (mem_edges hb huv (hA v hv)).symm

/-- **SAT reduces to INDUCED SUBGRAPH WITH PROPERTY Π for every hereditary, nontrivial property
`Π` that can be tested in polynomial time.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [GT21]; Lewis and Yannakakis
(1980). -/
public theorem satDec_polyManyOneRed_inducedSubgraphWithPropertyPi (Φ : GraphProperty)
    (hHer : IsHereditary Φ) (hNontriv : IsNontrivial Φ)
    (hPoly : propertyDec Φ ∈ MetaMathlibExt.ComplexityTheory.P) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (inducedSubgraphWithPropertyPiDec Φ) := by
  have _ := hPoly
  exact polyManyOneRed_of_hereditary hHer hNontriv

end MetaMathlibExt.Complexity.NPComplete.InducedSubgraphWithPropertyPi
