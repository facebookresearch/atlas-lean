/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Nat.Log
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Refutation of the implicit graph conjecture

The theorem `implicitGraphConjecture_refuted` gives a hereditary family of at most factorial
speed for which no logarithmic code bound works, even with a separate decoder at each size.

For each candidate constant we select a tuple of bipartite graphs on `2 * d ^ 10` vertices.
A counting argument shows that the graphs can defeat every shared decoder at the proposed
code length while having fewer than `2 * m` edges on any `m` vertices for `1 ≤ m ≤ d`.
We take the hereditary closure and bound its speed by counting edge lists for `m ≤ d`
and embeddings into the selected graphs for `d < m`.

Problem statement from UnsolvedMath (ulamai/UnsolvedMath v1.8.0, record UM-00001439,
CC BY 4.0). H. Hatami and P. Hatami, The implicit graph conjecture is false,
FOCS 2022, 1134–1137, arXiv:2111.13198, Theorem 1.4.
Definitions follow Hatami and Hatami, Section 1.


## Attribution
Source: UnsolvedMath seed problem GRAPH-052 (Implicit Graph Conjecture); the implicit graph
conjecture of S. Kannan, M. Naor and S. Rudich (1988) and J. P. Spinrad (2003), Conjecture 1.3 in H.
Hatami and P. Hatami, arXiv:2111.13198. UnsolvedMath record UM-00001439 (`GRAPH-052`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.ImplicitGraphConjectureUnsolvedMathGRAPH052Wanted

/-- A family of labeled finite graphs: `F n G` says that the graph `G` on the vertex set `Fin n`
belongs to the family (so `F n` is the set `Fₙ` of its `n`-vertex members). -/
abbrev GraphFamily : Type := ∀ n : ℕ, SimpleGraph (Fin n) → Prop

/-- Hereditary: for every injection `σ : Fin m → Fin n` and every member `G` on `Fin n`, the graph
on `Fin m` with `i ~ j` iff `σ i ~ σ j` in `G` is a member (with `m = n` this includes closure
under isomorphism). -/
def IsHereditary (F : GraphFamily) : Prop :=
  ∀ (m n : ℕ) (σ : Fin m ↪ Fin n) (G : SimpleGraph (Fin n)), F n G → F m (G.comap σ)

/-- At most factorial speed of growth: `|Fₙ| ≤ 2 ^ O(n log n)`, here `|Fₙ| ≤ 2 ^ (c n (k + 1))`
with `k = Nat.log 2 n`, which is `⌊log₂ n⌋` for `n ≥ 1`, and `Nat.log 2 0 = 0`. -/
def HasFactorialSpeed (F : GraphFamily) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, Nat.card {G : SimpleGraph (Fin n) // F n G} ≤ 2 ^ (c * n * (Nat.log 2 n + 1))

/-- An efficient implicit representation: codes of `O(log n)` bits, here exactly
`c (⌊log₂ n⌋ + 1)` bits with `⌊log₂ n⌋` written `Nat.log 2 n` (so `c` bits at `n = 0`, since
`Nat.log 2 0 = 0`), assigned to the vertices of each member, and a decoder that depends on the
family (and on `n`) but not on the graph and decides adjacency of two distinct vertices from their
codes. -/
def HasEfficientImplicitRepresentation (F : GraphFamily) : Prop :=
  ∃ c : ℕ, ∃ decode : ∀ n : ℕ, (Fin (c * (Nat.log 2 n + 1)) → Bool) →
      (Fin (c * (Nat.log 2 n + 1)) → Bool) → Bool,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), F n G →
      ∃ code : Fin n → Fin (c * (Nat.log 2 n + 1)) → Bool,
        ∀ u v : Fin n, u ≠ v → (G.Adj u v ↔ decode n (code u) (code v) = true)

/-- The implicit graph conjecture (Kannan-Naor-Rudich; Spinrad): every hereditary graph family of at
most factorial speed has an efficient implicit representation. -/
def implicitGraphConjecture : Prop :=
  ∀ F : GraphFamily, IsHereditary F → HasFactorialSpeed F → HasEfficientImplicitRepresentation F

private theorem embed {A B : Type} [Finite A] [Finite B]
    (h : Nat.card A ≤ Nat.card B) : Nonempty (A ↪ B) := by
  let instLocalAuto1 := Fintype.ofFinite A
  let instLocalAuto2 := Fintype.ofFinite B
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Nat.card_eq_fintype_card] using h

-- A union bound with a common denominator keeps all counts in the natural numbers.
private theorem cover {A I : Type} [Finite A] [Finite I] (P : A → Prop)
    (Q : I → A → Prop) (h : ∀ a, P a → ∃ i, Q i a)
    {r b : ℕ} (hr : 0 < r) (hq : ∀ i, Nat.card {a // Q i a} * r ≤ b) :
    Nat.card {a // P a} * r ≤ Nat.card I * b := by
  choose f hf using fun a : {a // P a} ↦ h a a.property
  have he (i : I) : Nonempty ({a // Q i a} ↪ Fin (b / r)) := by
    apply embed
    rw [Nat.card_fin]
    exact (Nat.le_div_iff_mul_le hr).mpr (hq i)
  let e (i : I) := Classical.choice (he i)
  let enc (a : {a // P a}) := (f a, e (f a) ⟨a.val, hf a⟩)
  have hi : Function.Injective enc := by
    intro a a' ha
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj ha
    have aux {i j : I} (x : {a // Q i a}) (y : {a // Q j a})
        (hij : i = j) (heq : e i x = e j y) : x.val = y.val := by
      subst j
      exact congrArg Subtype.val ((e _).injective heq)
    exact Subtype.ext (aux _ _ h₁ h₂)
  calc
    _ ≤ Nat.card (I × Fin (b / r)) * r :=
      Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective enc hi)
    _ ≤ _ := by
      rw [Nat.card_prod, Nat.card_fin, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self b r)

-- Each side has d groups of size d^9. A table chooses one neighbor for each left
-- vertex in each group on the right.
private abbrev Row (d : ℕ) := Fin d × Fin (d ^ 9)
private abbrev Vertex (d : ℕ) := Row d ⊕ Row d
private abbrev Table (d : ℕ) := Row d × Fin d → Fin (d ^ 9)

private def edge {d : ℕ} (f : Table d) : Vertex d → Vertex d → Prop
  | .inl x, .inr y => f (x, y.1) = y.2
  | _, _ => False

private def graph {d : ℕ} (f : Table d) : SimpleGraph (Vertex d) where
  Adj x y := edge f x y ∨ edge f y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by intro x; cases x <;> simp [edge]⟩

private theorem vertex_card (d : ℕ) : Nat.card (Vertex d) = 2 * d ^ 10 := by
  simp only [Vertex, Row, Nat.card_sum, Nat.card_prod, Nat.card_fin]
  ring

-- A witness specifies m vertices and 2m distinct ordered pairs among them.
-- Only pairs directed from left to right count as hits.
private abbrev Witness (d m : ℕ) :=
  (Fin m ↪ Vertex d) × (Fin (2 * m) ↪ Fin m × Fin m)

private def hits {d m : ℕ} (w : Witness d m) (f : Table d) : Prop :=
  ∀ j, edge f (w.1 (w.2 j).1) (w.1 (w.2 j).2)

private def bad {d : ℕ} (f : Table d) : Prop :=
  ∃ i : Fin d, ∃ w : Witness d (i.val + 1), hits w f

-- If the witness can occur, its edges fix 2m distinct table entries. Overwriting those
-- entries with arbitrary values encodes the original table together with the new values.
private theorem hits_bound {d m : ℕ} (w : Witness d m) :
    Nat.card {f // hits w f} * (d ^ 9) ^ (2 * m) ≤ Nat.card (Table d) := by
  by_cases h : Nonempty {f // hits w f}
  · obtain ⟨g, hg⟩ := h.some
    have coords (j : Fin (2 * m)) : ∃ x y : Row d,
        w.1 (w.2 j).1 = Sum.inl x ∧ w.1 (w.2 j).2 = Sum.inr y := by
      have hj := hg j
      cases h₁ : w.1 (w.2 j).1 <;> cases h₂ : w.1 (w.2 j).2 <;>
        simp [h₁, h₂, edge] at hj ⊢
    choose x y hx hy using coords
    let s (j : Fin (2 * m)) := (x j, (y j).1)
    have fixed (f : Table d) (hf : hits w f) (j) : f (s j) = (y j).2 := by
      simpa only [hx, hy, edge, s] using hf j
    have hs : Function.Injective s := by
      intro i j hij
      obtain ⟨ha, hb⟩ := Prod.mk.inj hij
      have hc : y i = y j :=
        Prod.ext hb ((fixed g hg i).symm.trans ((congrArg g hij).trans (fixed g hg j)))
      apply w.2.injective
      apply Prod.ext <;> apply w.1.injective
      · rw [hx, hx, ha]
      · rw [hy, hy, hc]
    let enc (a : {f // hits w f} × (Fin (2 * m) → Fin (d ^ 9))) :=
      Function.extend s a.2 a.1.val
    have hi : Function.Injective enc := by
      intro a b hab
      apply Prod.ext
      · apply Subtype.ext
        funext z
        by_cases hz : ∃ j, s j = z
        · obtain ⟨j, rfl⟩ := hz
          exact (fixed _ a.1.property j).trans (fixed _ b.1.property j).symm
        · simpa only [enc, Function.extend_apply' _ _ z hz] using congrFun hab z
      · funext j
        simpa only [enc, hs.extend_apply] using congrFun hab (s j)
    simpa only [Nat.card_prod, Nat.card_fun, Nat.card_fin] using
      Nat.card_le_card_of_injective enc hi
  · have hEmpty := not_nonempty_iff.mp h
    simp

private theorem emb_card (A B : Type) [Finite A] [Finite B] :
    Nat.card (A ↪ B) ≤ Nat.card B ^ Nat.card A := by
  rw [← Nat.card_fun]
  exact Nat.card_le_card_of_injective _ Function.Embedding.coe_injective

private theorem witness_bound {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) (h : m ≤ d) :
    Nat.card (Witness d m) * (2 * d) ≤ (d ^ 9) ^ (2 * m) := by
  have hp : 2 * d ≤ (2 * d) ^ m := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2 * d) hm
  rw [Nat.card_prod]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (emb_card _ _) (emb_card _ _)) hp).trans ?_
  rw [vertex_card, Nat.card_prod, Nat.card_fin, Nat.card_fin, pow_mul, pow_mul,
    ← mul_pow, ← mul_pow]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ (2 * d ^ 10) * (d * d) ^ 2 * (2 * d) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul h h) _))
    _ = 4 * d ^ 15 := by ring
    _ ≤ d ^ 3 * d ^ 15 := Nat.mul_le_mul_right _ (by
      have := Nat.pow_le_pow_left hd 3
      omega)
    _ = _ := by ring

private abbrev Good (d : ℕ) := {f : Table d // ¬bad f}

-- At each of the d possible sizes, at most a fraction 1/(2d) of the tables are bad.
private theorem many_good {d : ℕ} (hd : 2 ≤ d) :
    Nat.card (Table d) ≤ Nat.card (Good d) * 2 := by
  classical
  have aux (i : Fin d) :
      Nat.card {f // ∃ w : Witness d (i.val + 1), hits w f} * (2 * d) ≤
        Nat.card (Table d) := by
    let r := (d ^ 9) ^ (2 * (i.val + 1))
    have hr : 0 < r := by unfold r; positivity
    have hc := cover (fun f ↦ ∃ w : Witness d (i.val + 1), hits w f)
      hits (fun _ h ↦ h) hr hits_bound
    apply Nat.le_of_mul_le_mul_right _ hr
    rw [Nat.mul_right_comm]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [Nat.mul_right_comm, Nat.mul_comm _ (Nat.card (Table d))]
    exact Nat.mul_le_mul_left _ (witness_bound hd (by omega) i.isLt)
  have hc := cover bad (fun i : Fin d ↦ fun f ↦ ∃ w : Witness d (i.val + 1), hits w f)
    (fun _ h ↦ h) (by omega : 0 < 2 * d) aux
  rw [Nat.card_fin, ← Nat.mul_assoc, Nat.mul_comm d] at hc
  have hb := Nat.le_of_mul_le_mul_right hc (by omega)
  have he := Nat.card_congr (Equiv.sumCompl (@bad d))
  rw [Nat.card_sum] at he
  unfold Good
  omega

private abbrev Bits (k : ℕ) := Fin k → Bool
private abbrev Decoder (k : ℕ) := Bits k → Bits k → Bool
private abbrev Batch (d : ℕ) := Fin (2 ^ d) → Good d

private theorem bits_card (k : ℕ) : Nat.card (Bits k) = 2 ^ k := by
  simp [Bits, Nat.card_eq_fintype_card]

private theorem good_lower {d : ℕ} (hd : 2 ≤ d) :
    2 ^ (4 * d ^ 11) ≤ Nat.card (Good d) := by
  apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2)
  refine le_trans ?_ (many_good hd)
  rw [Nat.card_fun, Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin,
    ← pow_succ]
  calc
    _ ≤ 2 ^ (9 * (d * d ^ 9 * d)) := by
      apply Nat.pow_le_pow_right (by decide)
      have hp : 0 < d ^ 11 := by positivity
      rw [show d * d ^ 9 * d = d ^ 11 by ring]
      omega
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hd _) _

-- When 2k ≤ d, the decoder takes at most 2^d bits. Sharing it across a tuple of
-- 2^d graphs costs at most one extra bit per graph.
private theorem too_many {d k : ℕ} (hd : 2 ≤ d) (hk : 2 * k ≤ d) :
    Nat.card (Decoder k × (Fin (2 ^ d) → Vertex d → Bits k)) < Nat.card (Batch d) := by
  have hdec : Nat.card (Decoder k) ≤ 2 ^ (2 ^ d) := by
    have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
    rw [Nat.card_fun, Nat.card_fun, hb, bits_card, ← pow_mul, ← pow_add, ← two_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hk)
  have hcode : Nat.card (Vertex d → Bits k) ≤ 2 ^ (2 * d ^ 11) := by
    rw [Nat.card_fun, bits_card, vertex_card, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ d * (2 * d ^ 10) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  rw [Nat.card_prod]
  conv_lhs => rhs; rw [Nat.card_fun, Nat.card_fin]
  conv_rhs => rw [Nat.card_fun, Nat.card_fin]
  refine lt_of_le_of_lt (Nat.mul_le_mul hdec (Nat.pow_le_pow_left hcode _)) ?_
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left (good_lower hd) _)
  rw [← pow_mul, ← pow_add, ← pow_mul, ← one_add_mul]
  apply Nat.pow_lt_pow_right (by decide)
  have hp : 0 < d ^ 11 := by positivity
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

-- Adjacency across the two sides already determines the entire table.
private def reads {d k : ℕ} (f : Good d) (D : Decoder k) (a : Vertex d → Bits k) : Prop :=
  ∀ x y, edge f.val (.inl x) (.inr y) ↔ D (a (.inl x)) (a (.inr y)) = true

private theorem unique_table {d k : ℕ} {f g : Good d} {D : Decoder k}
    {a : Vertex d → Bits k} (hf : reads f D a) (hg : reads g D a) : f = g := by
  apply Subtype.ext
  funext z
  obtain ⟨x, j⟩ := z
  exact (hf x (j, g.val (x, j))).mpr ((hg x _).mp rfl)

private theorem hard_batch {d k : ℕ} (hd : 2 ≤ d) (hk : 2 * k ≤ d) :
    ∃ F : Batch d, ¬∃ D : Decoder k, ∀ i, ∃ a, reads (F i) D a := by
  by_contra hn
  have all (F : Batch d) : ∃ D : Decoder k, ∀ i, ∃ a, reads (F i) D a := by
    by_contra h
    exact hn ⟨F, h⟩
  choose D hD using all
  choose a ha using hD
  apply (Nat.not_le.mpr (too_many hd hk))
  apply Nat.card_le_card_of_injective (fun F ↦ (D F, a F))
  intro F G h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  funext i
  have he := ha F i
  rw [h₁, h₂] at he
  exact unique_table he (ha G i)

-- For the constant c, choose d large enough that the proposed labels use at most d/2 bits.
private def scale (c : ℕ) := 2 ^ (c + 16)

private theorem scale_ge (c : ℕ) : 2 ≤ scale c := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ c + 16)

private theorem scale_bits (c : ℕ) :
    2 * (c * (Nat.log 2 (2 * scale c ^ 10) + 1)) ≤ scale c := by
  have aux (n : ℕ) (hn : 16 ≤ n) : 32 * n ^ 2 ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2 n]
      nlinarith
  unfold scale
  rw [← pow_mul, ← pow_succ', Nat.log_pow (by decide)]
  exact le_trans (by nlinarith) (aux (c + 16) (by omega))

private noncomputable def chosen (c : ℕ) : Batch (scale c) :=
  Classical.choose (hard_batch (scale_ge c) (scale_bits c))

private def family : GraphFamily := fun m G ↦
  ∃ (c : ℕ) (i : Fin (2 ^ scale c)) (σ : Fin m ↪ Vertex (scale c)),
    G = (graph (chosen c i).val).comap σ

private theorem hereditary : IsHereditary family := by
  rintro m n τ G ⟨c, i, σ, rfl⟩
  exact ⟨c, i, τ.trans σ, rfl⟩

private theorem no_codes : ¬HasEfficientImplicitRepresentation family := by
  rintro ⟨c, D, h⟩
  let n := 2 * scale c ^ 10
  let e : Vertex (scale c) ≃ Fin n := Fintype.equivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card]; exact vertex_card _)
  apply Classical.choose_spec (hard_batch (scale_ge c) (scale_bits c))
  refine ⟨D n, fun i ↦ ?_⟩
  obtain ⟨a, ha⟩ := h n _ ⟨c, i, e.symm.toEmbedding, rfl⟩
  refine ⟨a ∘ e, fun x y ↦ ?_⟩
  have hne : e (.inl x) ≠ e (.inr y) := e.injective.ne (by simp)
  simpa [SimpleGraph.comap_adj, graph, edge, chosen] using ha _ _ hne

private abbrev ListCode (m : ℕ) := Fin (2 * m) → Option (Fin m × Fin m)

private def listed {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  ∃ s : ListCode m, ∀ u v, G.Adj u v ↔
    (∃ j, s j = some (u, v)) ∨ (∃ j, s j = some (v, u))

private theorem list_small {m d : ℕ} (hm : 0 < m) (h : m ≤ d)
    (f : Good d) (σ : Fin m ↪ Vertex d) : listed ((graph f.val).comap σ) := by
  let E (p : Fin m × Fin m) := edge f.val (σ p.1) (σ p.2)
  have hc : Nat.card {p // E p} ≤ Nat.card (Fin (2 * m)) := by
    by_contra! hn
    obtain ⟨e⟩ := embed hn.le
    apply f.property
    cases m with
    | zero => omega
    | succ m =>
      exact ⟨⟨m, h⟩, (σ, e.trans (Function.Embedding.subtype E)), fun j ↦ (e j).property⟩
  obtain ⟨e⟩ := embed hc
  let s : ListCode m := Function.extend e (fun p ↦ some p.val) (fun _ ↦ none)
  have he (p) : E p ↔ ∃ j, s j = some p := by
    constructor
    · intro hp
      exact ⟨e ⟨p, hp⟩, e.injective.extend_apply _ _ _⟩
    · rintro ⟨j, hj⟩
      by_cases hr : ∃ x, e x = j
      · obtain ⟨x, rfl⟩ := hr
        rw [show s (e x) = some x.val from e.injective.extend_apply _ _ _] at hj
        exact (Option.some.inj hj) ▸ x.property
      · simp [s, Function.extend_apply' _ _ j hr] at hj
  exact ⟨s, fun u v ↦ or_congr (he (u, v)) (he (v, u))⟩

private theorem count_listed (m : ℕ) :
    Nat.card {G : SimpleGraph (Fin m) // listed G} ≤ (m * m + 1) ^ (2 * m) := by
  choose s hs using fun G : {G : SimpleGraph (Fin m) // listed G} ↦ G.property
  have hi : Function.Injective s := by
    intro G H h
    apply Subtype.ext
    apply SimpleGraph.ext
    funext u v
    apply propext
    rw [hs G, hs H, h]
  simpa [ListCode, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective s hi

private def fromBatch {m : ℕ} (c : ℕ) (G : SimpleGraph (Fin m)) : Prop :=
  scale c < m ∧ ∃ (i : Fin (2 ^ scale c)) (σ : Fin m ↪ Vertex (scale c)),
    G = (graph (chosen c i).val).comap σ

private theorem count_batch (m c : ℕ) :
    Nat.card {G : SimpleGraph (Fin m) // fromBatch c G} ≤ 2 ^ m * (2 * m ^ 10) ^ m := by
  by_cases h : scale c < m
  · choose i σ he using fun G : {G : SimpleGraph (Fin m) // fromBatch c G} ↦ G.property.2
    have hi : Function.Injective (fun G ↦ (i G, σ G)) := by
      intro G H hGH
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj hGH
      apply Subtype.ext
      rw [he G, he H, h₁, h₂]
    refine (Nat.card_le_card_of_injective _ hi).trans ?_
    rw [Nat.card_prod, Nat.card_fin]
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h.le)
    refine (emb_card _ _).trans ?_
    rw [vertex_card, Nat.card_fin]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _)) _
  · have hEmpty : IsEmpty {G : SimpleGraph (Fin m) // fromBatch c G} :=
      ⟨fun G ↦ h G.property.1⟩
    simp

-- One part collects all graphs with short edge lists, regardless of their source.
-- Each remaining part comes from a single tuple with index c < d < m.
private def part {m : ℕ} : Option (Fin m) → SimpleGraph (Fin m) → Prop
  | none => listed
  | some c => fromBatch c.val

private theorem parts_cover {m : ℕ} (hm : 0 < m) (G : SimpleGraph (Fin m)) (h : family m G) :
    ∃ i, part i G := by
  obtain ⟨c, i, σ, rfl⟩ := h
  by_cases hc : scale c < m
  · have hlt : c < scale c := lt_of_le_of_lt (Nat.le_add_right c 16) Nat.lt_two_pow_self
    exact ⟨some ⟨c, hlt.trans hc⟩, hc, i, σ, rfl⟩
  · exact ⟨none, list_small hm (Nat.le_of_not_gt hc) _ _⟩

private theorem part_bound (m : ℕ) (i : Option (Fin m)) :
    Nat.card {G : SimpleGraph (Fin m) // part i G} ≤
      2 ^ (12 * m * (Nat.log 2 m + 1)) := by
  let l := Nat.log 2 m + 1
  have hm : m < 2 ^ l := Nat.lt_pow_succ_log_self (by decide) m
  have hl : 1 ≤ l := Nat.succ_pos _
  cases i with
  | none =>
    refine (count_listed m).trans ?_
    have hb : m * m + 1 ≤ 2 ^ (l * 2) := by
      rw [pow_mul, pow_two]
      exact Nat.mul_self_lt_mul_self hm
    refine (Nat.pow_le_pow_left hb _).trans ?_
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    change l * 2 * (2 * m) ≤ 12 * m * l
    nlinarith
  | some c =>
    refine (count_batch m c.val).trans ?_
    have hb : 2 * m ^ 10 ≤ 2 ^ (l * 10 + 1) := by
      rw [pow_succ' 2 (l * 10), pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm.le _)
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)).trans ?_
    rw [← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change m + (l * 10 + 1) * m ≤ 12 * m * l
    nlinarith

private theorem speed : HasFactorialSpeed family := by
  refine ⟨13, fun m ↦ ?_⟩
  by_cases hm : 0 < m
  · have hc := cover (family m) part (parts_cover hm) (by decide : 0 < 1)
      (b := 2 ^ (12 * m * (Nat.log 2 m + 1))) (by simpa using part_bound m)
    have hi : Nat.card (Option (Fin m)) ≤ 2 ^ m := by
      simpa [Nat.card_eq_fintype_card] using (Nat.lt_two_pow_self (n := m))
    rw [Nat.mul_one] at hc
    refine hc.trans ((Nat.mul_le_mul_right _ hi).trans ?_)
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith [Nat.zero_le (m * Nat.log 2 m)]
  · have hi : Function.Injective (fun _ : {G // family m G} ↦ ()) := by
      intro G H _
      apply Subtype.ext
      apply SimpleGraph.ext
      funext x
      exact False.elim (hm (Nat.zero_lt_of_lt x.isLt))
    refine (Nat.card_le_card_of_injective _ hi).trans ?_
    simp [show m = 0 by omega]

/--
Resolved false: Hatami and Hatami (Theorem 1.4) construct, for every `δ > 0`, a hereditary graph
family of at most factorial speed every implicit representation of which needs codes of length
`Ω(n^(1/2 - δ))`, so it has no implicit representation with `O(log n)`-bit codes. Source:
UnsolvedMath seed problem GRAPH-052 (Implicit Graph Conjecture); the implicit graph conjecture of S.
Kannan, M. Naor and S. Rudich (1988) and J. P. Spinrad (2003), Conjecture 1.3 in H. Hatami and P.
Hatami, arXiv:2111.13198; resolution: H. Hatami and P. Hatami, The implicit graph conjecture is
false, 2022 IEEE 63rd Annual Symposium on Foundations of Computer Science (FOCS 2022), 1134-1137;
arXiv:2111.13198, Theorem 1.4: for every δ > 0 there is a hereditary graph family of at most
factorial speed every implicit representation of which needs codes of length Ω(n^(1/2 - δ)),
refuting Conjecture 1.3 (the implicit graph conjecture), https://arxiv.org/abs/2111.13198.
-/
public theorem implicitGraphConjecture_refuted : ¬ implicitGraphConjecture
    := fun h ↦ no_codes (h family hereditary speed)

end MathlibExt.GraphTheory.ImplicitGraphConjectureUnsolvedMathGRAPH052Wanted
