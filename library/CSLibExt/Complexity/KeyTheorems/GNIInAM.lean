/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Crypto.Identification.GraphIso
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Size
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.RelIso.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Complexity.SparseHashCoverage
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Graph non-isomorphism is in AM

For two directed edge lists with the same binary-encoded vertex count, non-isomorphism has an
Arthur–Merlin protocol with completeness at least $2/3$ and soundness error at most $1/3$.

## References

* [O. Goldreich, S. Micali and A. Wigderson, *Proofs that yield nothing but their validity or all
  languages in NP have zero-knowledge proof systems*
  (abstract, p. 691)][GoldreichMicaliWigderson1991].
* [O. Goldreich, S. Micali and A. Wigderson, *Proofs that yield nothing but their validity and a
  methodology of cryptographic protocol design*
  (FOCS 1986, pp. 174–187)][GoldreichMicaliWigderson1986]
  (not read; unverified).
* [S. Goldwasser and M. Sipser, *Private coins versus public coins in interactive proof systems*
  (pp. 73–90)][GoldwasserSipser1989] (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.GNIInAM

@[expose] public section

open Classical in
/-- **Directed graph non-isomorphism as a decision problem.** The decision problem accepts a
bitstring $x$ exactly when $x$ decodes, under the canonical bitstring encoding of triples
$(n, E_1, E_2)$ of a natural number and two lists of pairs of natural numbers, to a triple for
which there is no bijection $f$ from $\{0, \ldots, n - 1\}$ to itself such that, for all
$a, b < n$, $(a, b) \in E_1$ if and only if $(f(a), f(b)) \in E_2$. Bitstrings that do not
decode are rejected.

Pairs in $E_1$ or $E_2$ with an entry at least $n$ play no role, so $E_1$ and $E_2$ are read as
directed graphs on the vertex set $\{0, \ldots, n - 1\}$. -/
noncomputable def graphNonIsoDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) x with
  | some i => decide (¬ ∃ f : Fin i.1 → Fin i.1, Function.Bijective f ∧
      ∀ a b : Fin i.1,
        ((a.val, b.val) ∈ i.2.1 ↔ ((f a).val, (f b).val) ∈ i.2.2))
  | none => false

end

private def active {V : Type*} (R : V → V → Prop) (x : V) : Prop :=
  ∃ y, R x y ∨ R y x

-- An isomorphism need not preserve a chosen set of isolated vertices. Restrict it only
-- on the incident vertices; matching the unused vertices then extends it to a permutation.
private theorem iso_iff_core {V : Type*} [Finite V] (R S : V → V → Prop) :
    Nonempty (R ≃r S) ↔ Nonempty (Subrel R (active R) ≃r Subrel S (active S)) := by
  classical
  constructor
  · rintro ⟨e⟩
    have ha (x : V) : active R x ↔ active S (e x) := by
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨e y, hy.imp e.map_rel_iff.mpr e.map_rel_iff.mpr⟩
      · rintro ⟨z, hz⟩
        obtain ⟨y, rfl⟩ := e.surjective z
        exact ⟨y, hz.imp e.map_rel_iff.mp e.map_rel_iff.mp⟩
    exact ⟨{ toEquiv := e.toEquiv.subtypeEquiv ha, map_rel_iff' := e.map_rel_iff }⟩
  · rintro ⟨e⟩
    let p := e.toEquiv.extendSubtype
    have hp {x : V} (h : active R x) : p x = (e ⟨x, h⟩).val :=
      e.toEquiv.extendSubtype_apply_of_mem x h
    have ha (x : V) : active S (p x) → active R x :=
      not_imp_not.mp (e.toEquiv.extendSubtype_not_mem x)
    refine ⟨{ toEquiv := p, map_rel_iff' := ?_ }⟩
    intro x y
    constructor
    · intro h
      have hx := ha x ⟨p y, Or.inl h⟩
      have hy := ha y ⟨p x, Or.inr h⟩
      apply (e.map_rel_iff (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)).mp
      change S (e ⟨x, hx⟩).val (e ⟨y, hy⟩).val
      rwa [← hp, ← hp]
    · intro h
      have hx : active R x := ⟨y, Or.inl h⟩
      have hy : active R y := ⟨x, Or.inr h⟩
      change S (p x) (p y)
      rw [hp hx, hp hy]
      exact e.map_rel_iff.mpr h

private def restrictCore {V : Type*} (R : V → V → Prop) (U : Set V)
    (hu : ∀ x, active R x → x ∈ U) :
    Subrel R (active R) ≃r Subrel (Subrel R (· ∈ U)) (active (Subrel R (· ∈ U))) where
  toFun x := ⟨⟨x.val, hu _ x.property⟩, by
    obtain ⟨y, hy⟩ := x.property
    exact ⟨⟨y, hu y ⟨x.val, hy.symm⟩⟩, hy⟩⟩
  invFun x := ⟨x.val.val, by obtain ⟨y, hy⟩ := x.property; exact ⟨y.val, hy⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem restrict_iso_iff {V : Type*} [Finite V] (R S : V → V → Prop) (U : Set V)
    (hr : ∀ x, active R x → x ∈ U) (hs : ∀ x, active S x → x ∈ U) :
    Nonempty (R ≃r S) ↔ Nonempty (Subrel R (· ∈ U) ≃r Subrel S (· ∈ U)) := by
  rw [iso_iff_core R S, iso_iff_core (Subrel R (· ∈ U)) (Subrel S (· ∈ U))]
  let r := restrictCore R U hr
  let s := restrictCore S U hs
  exact ⟨fun ⟨e⟩ => ⟨r.symm.trans (e.trans s)⟩, fun ⟨e⟩ => ⟨r.trans (e.trans s.symm)⟩⟩

private abbrev Edges := List (ℕ × ℕ)

private abbrev edgeRel (n : ℕ) (E : Edges) (a b : Fin n) := (a.val, b.val) ∈ E

private def labels (E F : Edges) := (E ++ F).map Prod.fst ++ (E ++ F).map Prod.snd

private def vertices (n : ℕ) (E F : Edges) : Finset (Fin n) :=
  (labels E F).toFinset.subtype (· < n) |>.map
    ⟨fun x => ⟨x.val, x.property⟩, fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩

private theorem in_vertices {n : ℕ} {E F : Edges} {a : Fin n} :
    a ∈ vertices n E F ↔ a.val ∈ labels E F := by
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h
    exact List.mem_toFinset.mp (Finset.mem_subtype.mp hb)
  · intro h
    exact Finset.mem_map.mpr ⟨⟨a.val, a.isLt⟩,
      Finset.mem_subtype.mpr (List.mem_toFinset.mpr h), rfl⟩

private theorem restrict_edgeIso {n : ℕ} (E F : Edges) :
    Nonempty (edgeRel n E ≃r edgeRel n F) ↔
      Nonempty (Subrel (edgeRel n E) (· ∈ vertices n E F) ≃r
        Subrel (edgeRel n F) (· ∈ vertices n E F)) := by
  apply restrict_iso_iff (U := (vertices n E F : Set (Fin n)))
  all_goals
    rintro a ⟨b, h | h⟩ <;> apply in_vertices.mpr <;>
      simp only [labels, List.map_append, List.mem_append, List.mem_map] <;>
      first | exact Or.inl (Or.inl ⟨_, h, rfl⟩) | exact Or.inl (Or.inr ⟨_, h, rfl⟩) |
        exact Or.inr (Or.inl ⟨_, h, rfl⟩) | exact Or.inr (Or.inr ⟨_, h, rfl⟩)

open Cslib.Complexity.PolynomialEncoding BitstringEncoding

private theorem vertices_card_le {n : ℕ} {E F : Edges} {x : List Bool}
    (hx : bitDecode x = some (n, E, F)) : (vertices n E F).card ≤ 2 * x.length := by
  obtain ⟨v, rest, rfl, _, hr⟩ := decoded_pair_parts hx
  obtain ⟨e, f, rfl, he, hf⟩ := decoded_pair_parts hr
  have hE := decoded_list_length_le he
  have hF := decoded_list_length_le hf
  calc
    _ ≤ (labels E F).toFinset.card := by
      rw [vertices, Finset.card_map, Finset.card_subtype]; apply Finset.card_filter_le
    _ ≤ (labels E F).length := List.toFinset_card_le _
    _ ≤ _ := by simp only [labels, List.length_append, List.length_map, length_delimit]; omega

open MulAction

private def marked {G X : Type*} [Group G] [MulAction G X] (x : X) : Set (X × G) :=
  {p | p.1 ∈ orbit G x ∧ p.2 • p.1 = p.1}

-- Every labelled copy is counted with its own automorphisms, not with the relabellings
-- of the input as tags: the latter would distinguish two presentations of the same orbit.
private theorem marked_ncard {G X : Type*} [Group G] [MulAction G X] (x : X) :
    (marked (G := G) x).ncard = Nat.card G := by
  let split : marked (G := G) x ≃ (Σ y : orbit G x, stabilizer G y.val) :=
    { toFun := fun ⟨⟨y, g⟩, hy, hg⟩ => ⟨⟨y, hy⟩, ⟨g, hg⟩⟩
      invFun := fun ⟨⟨y, hy⟩, g, hg⟩ => ⟨⟨y, g⟩, hy, hg⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let transport (y : orbit G x) : stabilizer G y.val ≃ stabilizer G x :=
    (stabilizerEquivStabilizer (mem_orbit_iff.mp y.property).choose_spec.symm).symm.toEquiv
  exact Nat.card_congr (split.trans ((Equiv.sigmaCongrRight transport).trans
    ((Equiv.sigmaEquivProd _ _).trans (orbitProdStabilizerEquivGroup G x))))

open Classical in
private theorem marked_union_ncard {G X : Type*} [Group G] [Finite G] [Finite X]
    [MulAction G X] (x y : X) :
    (marked (G := G) x ∪ marked y).ncard =
      if y ∈ orbit G x then Nat.card G else 2 * Nat.card G := by
  split_ifs with h
  · have ho := (orbit_eq_iff.mpr h).symm
    have he : marked (G := G) x = marked (G := G) y := by simp only [marked, ho]
    rw [he, Set.union_self, marked_ncard]
  · have hd := (orbit.eq_or_disjoint (G := G) y x).resolve_left (h ∘ orbit_eq_iff.mp)
    have hd' : Disjoint (marked (G := G) x) (marked (G := G) y) :=
      Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hd hy.1 hx.1
    rw [Set.ncard_union_eq hd', marked_ncard, marked_ncard, two_mul]

open Cslib.Crypto.Identification.GraphIso

private abbrev Digraph (n : ℕ) := Fin n → Fin n → Bool

private local instance permAction (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (Digraph n) where
  smul := graphAct
  one_smul := graphAct_one
  mul_smul g h H := (graphAct_mul g h H).symm

private def adj (n : ℕ) (E : List (ℕ × ℕ)) : Digraph n :=
  fun a b => decide ((a.val, b.val) ∈ E)

private theorem mem_orbit_adj {n : ℕ} (E F : List (ℕ × ℕ)) :
    adj n F ∈ orbit (Equiv.Perm (Fin n)) (adj n E) ↔
      ∃ f : Fin n → Fin n, Function.Bijective f ∧ ∀ a b : Fin n,
        ((a.val, b.val) ∈ E ↔ ((f a).val, (f b).val) ∈ F) := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, p.bijective, fun a b => ?_⟩
    have he := congrFun (congrFun hp (p a)) (p b)
    change graphAct p (adj n E) (p a) (p b) = _ at he
    simpa [graphAct, adj] using he
  · rintro ⟨f, hf, he⟩
    let p := Equiv.ofBijective f hf
    refine ⟨p, funext fun a => funext fun b => ?_⟩
    change graphAct p (adj n E) a b = _
    simpa [graphAct, adj, ← show ⇑p = f from rfl] using he (p.symm a) (p.symm b)

open MathlibExt.Complexity.AffineHash
open Finset Fintype Matrix

private abbrev Hits {d k : ℕ} (S : Finset (Bits d)) :=
  univ.filter fun r : Seed d k => 0 ∈ S.image (eval r)

-- For a fixed matrix there is exactly one shift that sends a particular point to zero.
private theorem hits_upper {d k : ℕ} (S : Finset (Bits d)) :
    (Hits (k := k) S).card * 2 ^ k ≤ S.card * card (Seed d k) := by
  classical
  let M := Matrix (Fin k) (Fin d) (ZMod 2)
  let cell := fun x : Bits d => univ.filter fun s : Seed d k => eval s x = 0
  have hc (x : Bits d) : (cell x).card ≤ card M := by
    refine Finset.card_le_card_of_injOn Prod.fst (t := univ) (fun _ _ => mem_univ _) ?_
    rintro ⟨A,b⟩ hb ⟨C,e⟩ he h
    change A = C at h
    subst C
    have eqb : A *ᵥ x + b = 0 := (mem_filter.mp hb).2
    have eqe : A *ᵥ x + e = 0 := (mem_filter.mp he).2
    exact Prod.ext rfl (add_left_cancel (eqb.trans eqe.symm))
  have h : Hits (k := k) S = S.biUnion cell := by ext; simp [Hits, cell]
  rw [h]
  have hn : (S.biUnion cell).card ≤ S.card * card M := calc
    _ ≤ ∑ x ∈ S, (cell x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, card M := sum_le_sum (fun x _ => hc x)
    _ = _ := by simp
  simpa [M, Seed, Bits, ZMod.card, mul_assoc] using Nat.mul_le_mul_right (2 ^ k) hn

private abbrev accepts {K : Type*} [Fintype K] [DecidableEq K] (H : Finset K) :=
  univ.filter fun r : Fin 8 → K => ∃ i, r i ∈ H

private theorem accepts_count {K : Type*} [Fintype K] [DecidableEq K] (H : Finset K) :
    (accepts H).card + (card K - H.card) ^ 8 = (card K) ^ 8 := by
  classical
  have he : (accepts H)ᶜ = piFinset (fun _ : Fin 8 => Hᶜ) := by
    ext r
    simp [accepts, mem_piFinset]
  have h := Finset.card_add_card_compl (accepts H)
  rw [he, card_piFinset_const, Finset.card_compl] at h
  simpa using h

private theorem accepts_complete {K : Type*} [Fintype K] [DecidableEq K] (H : Finset K)
    (h : 3 * card K ≤ 16 * H.card) : 2 * (card K) ^ 8 ≤ 3 * (accepts H).card := by
  have hh := H.card_le_univ
  have h₁ : 16 * (card K - H.card) ≤ 13 * card K := by omega
  have h₂ := Nat.pow_le_pow_left h₁ 8
  rw [mul_pow, mul_pow] at h₂
  have he := accepts_count H
  norm_num at h₂
  omega

private theorem accepts_sound {K : Type*} [Fintype K] [DecidableEq K] (H : Finset K)
    (h : 32 * H.card ≤ card K) : 3 * (accepts H).card ≤ (card K) ^ 8 := by
  have hh := H.card_le_univ
  have h₁ : 31 * card K ≤ 32 * (card K - H.card) := by omega
  have h₂ := Nat.pow_le_pow_left h₁ 8
  rw [mul_pow, mul_pow] at h₂
  have he := accepts_count H
  norm_num at h₂
  omega

private def width (a : ℕ) := (2 * (2 * a) ^ 4).size

private theorem width_bounds {a : ℕ} (ha : 0 < a) :
    2 * (2 * a) ^ 4 ≤ 2 ^ width a ∧ 2 ^ width a ≤ 4 * (2 * a) ^ 4 := by
  let t := 2 * (2 * a) ^ 4
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨(Nat.lt_size_self t).le, ?_⟩
  have hp := Nat.size_pos.mpr ht
  have h := Nat.lt_size.mp (show t.size - 1 < t.size by omega)
  change 2 ^ t.size ≤ _
  calc
    _ = 2 ^ (t.size - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    _ ≤ t * 2 := Nat.mul_le_mul_right _ h
    _ = _ := by dsimp [t]; omega

private theorem hash_complete {d a : ℕ} [Nonempty (Fin d)] (ha : 0 < a) (S : Finset (Bits d))
    (hs : S.card = (2 * a) ^ 4) :
    2 * (card (Seed d (width a))) ^ 8 ≤ 3 * (accepts (Hits (k := width a) S)).card := by
  let k := width a
  let q := 2 ^ k
  have hq : card (Bits k) = q := by simp [Bits, ZMod.card, q]
  obtain ⟨hl, hu⟩ := width_bounds ha
  have h := sparse_hitProbability eval (isPairwiseIndependent_eval d k) S
    (by simpa only [hs, hq] using hl) 0
  change 3 * (S.card : ℚ) / (4 * card (Bits k)) ≤ ((Hits S).dens : ℚ) at h
  rw [Finset.nnratCast_dens, hq] at h
  have hN : (0 : ℚ) < card (Seed d k) := by exact_mod_cast Fintype.card_pos
  have hQ : (0 : ℚ) < q := by dsimp [q]; positivity
  have h₁ := (div_le_div_iff₀ (by positivity) hN).mp h
  have h₂ : (q : ℚ) ≤ 4 * S.card := by exact_mod_cast (hs ▸ hu : q ≤ 4 * S.card)
  have hS : 0 < (S.card : ℚ) := by rw [hs]; positivity
  apply accepts_complete
  have hh' := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ ((Hits (k := k) S).card : ℚ) by positivity)
  have h₃ : 3 * (card (Seed d k) : ℚ) ≤ 16 * (Hits (k := k) S).card := by
    apply le_of_mul_le_mul_left (a := (S.card : ℚ)) _ hS
    nlinarith only [h₁, hh']
  exact_mod_cast h₃

private theorem hash_sound {d a : ℕ} (ha : 0 < a) (S : Finset (Bits d)) (hs : S.card = a ^ 4) :
    3 * (accepts (Hits (k := width a) S)).card ≤ (card (Seed d (width a))) ^ 8 := by
  have hl := (width_bounds ha).1
  rw [mul_pow] at hl
  norm_num at hl
  have hu := hits_upper (k := width a) S
  rw [hs] at hu
  have hm := (Nat.mul_le_mul_left (Hits (k := width a) S).card hl).trans hu
  apply accepts_sound
  exact Nat.le_of_mul_le_mul_left (le_of_eq_of_le (by ring) hm :
    a ^ 4 * (32 * (Hits (k := width a) S).card) ≤ a ^ 4 * _) (by positivity)

private abbrev dim (m : ℕ) := 4 * (2 * (m * m)) + 1

private def coord (m : ℕ) : Fin 4 × Fin 2 × Fin m × Fin m ≃ Fin (4 * (2 * (m * m))) :=
  ((Equiv.refl _).prodCongr (
    ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv)).trans
    finProdFinEquiv

-- Four adjacency matrices and four permutation matrices. The unused leading coordinate
-- gives a nontrivial hash domain even if there are no vertices.
private def word {m : ℕ} (p : Fin 4 → Digraph m × Equiv.Perm (Fin m)) : Bits (dim m) :=
  Fin.cases 0 fun j =>
    let (i, t, u, v) := (coord m).symm j
    if t = 0 then (if (p i).1 u v then 1 else 0) else (if (p i).2 u = v then 1 else 0)

private theorem word_injective {m : ℕ} : Function.Injective (word (m := m)) := by
  intro p q he
  funext i
  apply Prod.ext
  · funext u v
    have h := congrFun he ((coord m) (i, 0, u, v)).succ
    cases h₁ : (p i).1 u v <;> cases h₂ : (q i).1 u v <;> simp_all [word]
  · apply Equiv.ext
    intro u
    have h := congrFun he ((coord m) (i, 1, u, (p i).2 u)).succ
    simp [word] at h
    exact h.symm

private noncomputable def words {m : ℕ} (G J : Digraph m) : Finset (Bits (dim m)) := by
  classical
  let S := (marked (G := Equiv.Perm (Fin m)) G ∪ marked J).toFinset
  exact (piFinset fun _ : Fin 4 => S).map ⟨word, word_injective⟩

open Classical in
private theorem words_card {m : ℕ} (G J : Digraph m) : (words G J).card =
    if J ∈ orbit (Equiv.Perm (Fin m)) G then m.factorial ^ 4 else (2 * m.factorial) ^ 4 := by
  rw [words, card_map, card_piFinset_const, ← Set.ncard_eq_toFinset_card', marked_union_ncard]
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  split <;> rfl

private abbrev rel {m : ℕ} (G : Digraph m) : Fin m → Fin m → Prop := fun a b => G a b = true

private theorem mem_orbit_iff_iso {m : ℕ} (G J : Digraph m) :
    J ∈ orbit (Equiv.Perm (Fin m)) G ↔ Nonempty (rel G ≃r rel J) := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨{ toEquiv := p, map_rel_iff' := ?_ }⟩
    intro u v
    change graphAct p G (p u) (p v) = true ↔ G u v = true
    simp [graphAct]
  · rintro ⟨e⟩
    refine ⟨e.toEquiv, funext fun u => funext fun v => ?_⟩
    obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    change graphAct e.toEquiv G (e.toEquiv u) (e.toEquiv v) = J (e u) (e v)
    simpa only [graphAct, Equiv.symm_apply_apply] using Bool.eq_iff_iff.mpr
      (e.map_rel_iff (a := u) (b := v)).symm

private def compact {n : ℕ} (U : Finset (Fin n)) (E : Edges) : Digraph U.card :=
  fun a b => adj n E (U.orderEmbOfFin rfl a) (U.orderEmbOfFin rfl b)

private def compactIso {n : ℕ} (U : Finset (Fin n)) (E : Edges) :
    rel (compact U E) ≃r Subrel (edgeRel n E) (· ∈ U) where
  toEquiv := (U.orderIsoOfFin rfl).toEquiv
  map_rel_iff' := by
    intro a b
    change ((U.orderEmbOfFin rfl a).val, (U.orderEmbOfFin rfl b).val) ∈ E ↔ _
    exact (iff_of_eq decide_eq_true_eq).symm

private theorem compact_orbit {n : ℕ} (E F : Edges) (U := vertices n E F)
    (hU : U = vertices n E F := by rfl) :
    compact U F ∈ orbit (Equiv.Perm (Fin U.card)) (compact U E) ↔
      ∃ f : Fin n → Fin n, Function.Bijective f ∧ ∀ a b,
        edgeRel n E a b ↔ edgeRel n F (f a) (f b) := by
  subst U
  rw [mem_orbit_iff_iso, ← mem_orbit_adj, mem_orbit_iff_iso]
  have res := restrict_edgeIso (n := n) E F
  let iso (D : Edges) : rel (adj n D) ≃r edgeRel n D :=
    { toEquiv := Equiv.refl _, map_rel_iff' := (iff_of_eq decide_eq_true_eq).symm }
  let e := compactIso (vertices n E F) E
  let f := compactIso (vertices n E F) F
  constructor
  · rintro ⟨g⟩
    obtain ⟨t⟩ := res.mpr ⟨e.symm.trans (g.trans f)⟩
    exact ⟨(iso E).trans (t.trans (iso F).symm)⟩
  · rintro ⟨g⟩
    obtain ⟨t⟩ := res.mp ⟨(iso E).symm.trans (g.trans (iso F))⟩
    exact ⟨e.trans (t.trans f.symm)⟩

private abbrev Trials (m : ℕ) := Fin 8 → Seed (dim m) (width m.factorial)

private def coinEquiv (m : ℕ) :
    Fin 8 × Fin (width m.factorial) × Fin (dim m + 1) ≃
      Fin (8 * (width m.factorial * (dim m + 1))) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

private def zbit (b : Bool) : ZMod 2 := if b then 1 else 0

private def unpack (m : ℕ) (r : List Bool) : Trials m := fun i =>
  let bit := fun j t => zbit (r.getD ((coinEquiv m (i, j, t)).val) false)
  (Matrix.of fun j t => bit j t.succ, fun j => bit j 0)

private abbrev CoinCount (m : ℕ) := 8 * (width m.factorial * (dim m + 1))

private def trialBits (m : ℕ) : (Fin (CoinCount m) → Bool) ≃ Trials m where
  toFun r i :=
    (Matrix.of fun j t => zbit (r (coinEquiv m (i, j, t.succ))),
      fun j => zbit (r (coinEquiv m (i, j, 0))))
  invFun s t :=
    let (i, j, a) := (coinEquiv m).symm t
    decide (Fin.cases (motive := fun _ => ZMod 2) ((s i).2 j) (fun b => (s i).1 j b) a = 1)
  left_inv r := by
    funext t
    obtain ⟨⟨i, j, a⟩, rfl⟩ := (coinEquiv m).surjective t
    simp only [Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun a => ?_) a <;> simp [zbit]
  right_inv s := by
    have hz : ∀ z : ZMod 2, zbit (decide (z = 1)) = z := by decide
    funext i
    apply Prod.ext
    · ext j b
      simp [hz, Matrix.of_apply]
    · funext j
      simp [hz]

-- The vertex count is encoded in binary. The hash width uses the factorial of the
-- compressed vertex count, but only its bit length contributes to the coin budget.
private def khash (m : ℕ) := width m.factorial

private theorem khash_bound (m : ℕ) : khash m ≤ 4 * (m * m) + 6 := by
  have hfac : m.factorial ≤ 2 ^ (m * m) := calc
    _ ≤ m ^ m := m.factorial_le_pow
    _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = _ := (pow_mul ..).symm
  apply Nat.size_le.mpr
  have h := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hfac) 4
  have h' : 2 * (2 * 2 ^ (m * m)) ^ 4 = 2 ^ (4 * (m * m) + 5) := by
    rw [mul_pow, ← pow_mul, pow_add, Nat.mul_comm 4 (m * m)]; ring
  exact lt_of_le_of_lt ((Nat.mul_le_mul_left 2 h).trans_eq h')
    (Nat.pow_lt_pow_right (by decide) (by omega))

private theorem coinCount_le (m : ℕ) : CoinCount m ≤ 8 * ((4 * (m * m) + 6) * (dim m + 1)) :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (khash_bound m))

private def padded (m e : ℕ) : (Fin (CoinCount m + e) → Bool) ≃ Trials m × (Fin e → Bool) :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl _)).trans ((Equiv.sumArrowEquivProdArrow _ _ _).trans
    ((trialBits m).prodCongr (Equiv.refl _)))

private theorem unpack_ofFn (m e : ℕ) (r : Fin (CoinCount m + e) → Bool) :
    unpack m (List.ofFn r) = (padded m e r).1 := by
  have get (j : Fin (CoinCount m)) : (List.ofFn r).getD j.val false = r (j.castAdd e) := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
    rfl
  funext i
  apply Prod.ext
  · apply Matrix.ext
    intro j t
    exact congrArg zbit (get (coinEquiv m (i, j, t.succ)))
  · funext j
    exact congrArg zbit (get (coinEquiv m (i, j, 0)))

private theorem padded_ncard (m e : ℕ) (W : Finset (Trials m)) :
    {r : Fin (CoinCount m + e) → Bool | unpack m (List.ofFn r) ∈ W}.ncard = W.card * 2 ^ e := by
  classical
  let t := padded m e
  let eqv := t.subtypeEquiv (p := fun r => unpack m (List.ofFn r) ∈ W)
    (q := fun v => v.1 ∈ W) fun r => by rw [unpack_ofFn]
  have eqv' := eqv.trans Equiv.prodSubtypeFstEquivSubtypeProd
  change Nat.card {r : Fin (CoinCount m + e) → Bool // unpack m (List.ofFn r) ∈ W} = _
  rw [Nat.card_congr eqv']
  simp [Nat.card_eq_fintype_card]

private theorem trial_card (m : ℕ) : (card (Seed (dim m) (width m.factorial))) ^ 8 =
    2 ^ CoinCount m := by
  have h := Fintype.card_congr (trialBits m).symm
  simpa [Trials] using h

private abbrev Cert (m : ℕ) := Fin 4 → Bool × Equiv.Perm (Fin m) × Equiv.Perm (Fin m)

private def claimed {m : ℕ} (G J : Digraph m) (c : Cert m) (i : Fin 4) :
    Digraph m × Equiv.Perm (Fin m) :=
  ((c i).2.1 • (if (c i).1 then J else G), (c i).2.2)

private def passes {m : ℕ} (G J : Digraph m) (r : Trials m) (c : Cert m) :=
  (∀ i, (claimed G J c i).2 • (claimed G J c i).1 = (claimed G J c i).1) ∧
    ∃ j, eval (r j) (word (claimed G J c)) = 0

private theorem has_cert {m : ℕ} (G J : Digraph m) (r : Trials m) :
    (∃ c, passes G J r c) ↔ r ∈ accepts (Hits (k := width m.factorial) (words G J)) := by
  classical
  simp only [accepts, mem_filter, mem_univ, true_and, Hits, mem_image, words, mem_map, mem_piFinset]
  constructor
  · rintro ⟨c, ha, j, hj⟩
    refine ⟨j, _, ⟨claimed G J c, fun i => Set.mem_toFinset.mpr ?_, rfl⟩, hj⟩
    by_cases b : (c i).1 = true
    · exact Or.inr ⟨⟨(c i).2.1, by simp [claimed, b]⟩, ha i⟩
    · exact Or.inl ⟨⟨(c i).2.1, by simp [claimed, b]⟩, ha i⟩
  · rintro ⟨j, _, ⟨p, hp, rfl⟩, hj⟩
    have choices (i : Fin 4) : ∃ (b : Bool) (σ : Equiv.Perm (Fin m)),
        σ • (if b then J else G) = (p i).1 ∧ (p i).2 • (p i).1 = (p i).1 := by
      rcases Set.mem_toFinset.mp (hp i) with ⟨⟨σ,h⟩,ha⟩ | ⟨⟨σ,h⟩,ha⟩
      · exact ⟨false, σ, h, ha⟩
      · exact ⟨true, σ, h, ha⟩
    choose b σ he ha using choices
    let c : Cert m := fun i => (b i, σ i, (p i).2)
    have eq : claimed G J c = p := funext fun i => Prod.ext (he i) rfl
    exact ⟨c, by simpa only [passes, eq] using And.intro ha (Exists.intro j hj)⟩

private abbrev CertCount (m : ℕ) := 4 * (2 * (m * m) + 1)

private def certCoord (m : ℕ) : (Fin 2 × Fin m × Fin m) ≃ Fin (2 * (m * m)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

private def encodeCert {m : ℕ} (c : Cert m) : List Bool := List.ofFn fun j : Fin (CertCount m) =>
  let (i, a) := finProdFinEquiv.symm j
  Fin.cases (motive := fun _ => Bool) (c i).1 (fun t =>
    let (b, u, v) := (certCoord m).symm t
    decide ((if b = 0 then (c i).2.1 else (c i).2.2) u = v)) a

open Classical in
private noncomputable def verifier : List Bool × List Bool × List Bool → Bool := fun (x, r, w) =>
  match bitDecode (α := ℕ × Edges × Edges) x with
  | none => false
  | some (n, E, F) =>
    let U := vertices n E F
    decide (∃ c : Cert U.card, w = encodeCert c ∧
      passes (compact U E) (compact U F) (unpack U.card r) c)

open Polynomial in
private noncomputable def coinPoly : Polynomial ℕ :=
  let m := 2 * X
  8 * ((4 * (m * m) + 6) * ((4 * (2 * (m * m)) + 1) + 1))

open Polynomial in
private noncomputable def certPoly : Polynomial ℕ :=
  let m := 2 * X
  4 * (2 * (m * m) + 1)

private theorem coin_bound {x m : ℕ} (hm : m ≤ 2 * x) : CoinCount m ≤ coinPoly.eval x := by
  apply (coinCount_le m).trans
  simp only [coinPoly, dim, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  gcongr

private theorem cert_bound {x m : ℕ} (hm : m ≤ 2 * x) : CertCount m ≤ certPoly.eval x := by
  simp only [certPoly, CertCount, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  gcongr

private noncomputable def good {m : ℕ} (G J : Digraph m) : Finset (Trials m) :=
  accepts (Hits (k := width m.factorial) (words G J))

private theorem verifier_coins {x : List Bool} {n : ℕ} {E F : Edges}
    (hx : bitDecode x = some (n, E, F)) (r : List Bool) :
    (∃ w : List Bool, w.length ≤ certPoly.eval x.length ∧ verifier (x, r, w) = true) ↔
      let U := vertices n E F
      unpack U.card r ∈ good (compact U E) (compact U F) := by
  unfold good
  have hm := vertices_card_le hx
  simp only [verifier, hx, decide_eq_true_eq]
  rw [← has_cert]
  constructor
  · rintro ⟨_, _, c, rfl, hp⟩; exact ⟨c, hp⟩
  · rintro ⟨c, hp⟩
    exact ⟨encodeCert c, by simpa only [encodeCert, List.length_ofFn] using cert_bound hm,
      c, rfl, hp⟩

private theorem verifier_coin_set {x : List Bool} {n : ℕ} {E F : Edges}
    (hx : bitDecode x = some (n, E, F)) (l : ℕ) :
    Set.ofPred (fun r : Fin l → Bool => ∃ w : List Bool, w.length ≤ certPoly.eval x.length ∧
      verifier (x, List.ofFn r, w) = true) = Set.ofPred (fun r : Fin l → Bool =>
        let U := vertices n E F
        unpack U.card (List.ofFn r) ∈ good (compact U E) (compact U F)) := by
  apply Set.ext
  intro r
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  exact verifier_coins (x := x) (n := n) (E := E) (F := F) hx (List.ofFn r)

private theorem mem_am_of_verifier_poly (hv : ComplexityTheory.IsPolyTime verifier) :
    graphNonIsoDec ∈ Cslib.Complexity.Classes.AM := by
  classical
  refine ⟨coinPoly, certPoly, verifier, hv, fun x => ?_⟩
  cases hx : bitDecode (α := ℕ × Edges × Edges) x with
  | none => simp [graphNonIsoDec, verifier, hx]
  | some v =>
    obtain ⟨n, E, F⟩ := v
    let U := vertices n E F
    let m := U.card
    let G := compact U E
    let J := compact U F
    have hset := verifier_coin_set (x := x) (n := n) (E := E) (F := F) hx (coinPoly.eval x.length)
    have hb := coin_bound (vertices_card_le hx)
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hb
    change coinPoly.eval x.length = CoinCount m + e at he
    have hd : graphNonIsoDec x = decide (J ∉ orbit (Equiv.Perm (Fin m)) G) := by
      simp only [graphNonIsoDec, hx]
      congr 1
      exact propext (not_congr (compact_orbit (n := n) E F).symm)
    rw [hset, he, padded_ncard, hd, pow_add]
    by_cases h : J ∈ orbit (Equiv.Perm (Fin m)) G
    · have hcard := words_card G J
      rw [ite_eq_left h] at hcard
      have hno := hash_sound (Nat.factorial_pos m) _ hcard
      rw [trial_card] at hno
      simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, false_implies,
        forall_const, true_and]
      simpa only [good, m, G, J, U, mul_assoc] using Nat.mul_le_mul_right (2 ^ e) hno
    · have hcard := words_card G J
      rw [ite_eq_right h] at hcard
      have hyes := hash_complete (Nat.factorial_pos m) _ hcard
      rw [trial_card] at hyes
      simp only [h, not_false_eq_true, decide_true, Bool.true_eq_false, false_implies,
        forall_const, and_true]
      simpa only [good, m, G, J, U, mul_assoc] using Nat.mul_le_mul_right (2 ^ e) hyes

private def table {m : ℕ} (w : List Bool) (i : Fin 4) (t : Fin 2) (u v : Fin m) : Bool :=
  w.getD (finProdFinEquiv (i, (certCoord m (t,u,v)).succ)).val false

private def pickBit (m : ℕ) (w : List Bool) (i : Fin 4) : Bool :=
  w.getD (finProdFinEquiv (i, (0 : Fin (2 * (m * m) + 1)))).val false

private theorem nth_ofFn {l : ℕ} (f : Fin l → Bool) (i : Fin l) :
    (List.ofFn f).getD i.val false = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]

private theorem table_encode {m : ℕ} (c : Cert m) (i : Fin 4) (t : Fin 2) (u v : Fin m) :
    table (encodeCert c) i t u v = decide ((if t = 0 then (c i).2.1 else (c i).2.2) u = v) := by
  simp only [table, encodeCert, nth_ofFn, Equiv.symm_apply_apply, Fin.cases_succ]

private theorem pickBit_encode {m : ℕ} (c : Cert m) (i : Fin 4) :
    pickBit m (encodeCert c) i = (c i).1 := by
  simp only [pickBit, encodeCert, nth_ofFn, Equiv.symm_apply_apply, Fin.cases_zero]

end MetaMathlibExt.Complexity.KeyTheorems.GNIInAM

namespace MetaMathlibExt.Complexity.KeyTheorems.GNIInAM

open Cslib.Complexity.PolynomialEncoding BitstringEncoding ComplexityTheory

private theorem rawProduct : PolyRaw (fun l : List ℕ => l.prod) := by
  have hbound (c : ℕ) (l : List ℕ) : (l.foldl (· * ·) c).size ≤ c.size + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp [PolyRaw.encode_nil]
    | cons a l ih =>
      have h : (c * a).size ≤ c.size + a.size := by
        rw [Nat.size_le, pow_add]
        exact Nat.mul_lt_mul'' (Nat.lt_size_self c) (Nat.lt_size_self a)
      have hi := ih (c * a)
      simp only [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode]
      omega
  have hf := PolyRaw.foldl (f := fun p : ℕ × ℕ => p.1 * p.2) BinaryNatArith.natMul_raw
    Polynomial.X (fun c l => by
      simp only [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit,
        BinaryNatEncoding.length_bitEncode]
      have := hbound c l
      omega)
  apply ((PolyRaw.pair (PolyRaw.const 1) PolyRaw.id).comp hf).congr
  intro l
  simp [List.prod_eq_foldl]

private theorem rawFactorialLength {α : Type} [BitstringEncoding α] :
    PolyRaw (fun l : List α => l.length.factorial) := by
  have h := PolyRaw.listMap (h := fun l : List α => List.range l.length)
    (f := fun _ a => a + 1) PolyRaw.rangeLength (PolyRaw.snd.comp PolyRaw.succ)
  refine (h.comp rawProduct).congr fun l => ?_
  generalize l.length = n
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, Nat.factorial_succ, ih, Nat.mul_comm]

private theorem rawNatSize : PolyRaw Nat.size := by
  have he : PolyRaw (fun n : ℕ => bitEncode n) :=
    ⟨bitEncode, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  exact (he.comp PolyRaw.length).congr fun n => BinaryNatEncoding.length_bitEncode n

private theorem rawHashWidth {α : Type} [BitstringEncoding α] :
    PolyRaw (fun l : List α => (2 * (2 * l.length.factorial) ^ 4).size) := by
  have twice := (PolyRaw.pair (PolyRaw.const 2) (rawFactorialLength (α := α))).comp
    BinaryNatArith.natMul_raw
  have sq := (PolyRaw.pair twice twice).comp BinaryNatArith.natMul_raw
  have quartic := (PolyRaw.pair sq sq).comp BinaryNatArith.natMul_raw
  refine (((PolyRaw.pair (PolyRaw.const 2) quartic).comp BinaryNatArith.natMul_raw).comp
    rawNatSize).congr fun l => ?_
  apply congrArg Nat.size
  ring

section Raw

variable {A B D : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding D]

private theorem rawHeadD : PolyRaw (fun q : List B × B => q.1.headD q.2) := by
  open FrameLoop in
  refine ⟨_, polyIte (polyFirstFrame.comp polyIsEmpty) polyAfterFrame
      (polyFirstFrame.comp polyFirstFrame), ?_⟩
  rintro ⟨_ | ⟨b,l⟩,d⟩
  · simp [PolyRaw.encode_pair, PolyRaw.encode_nil, FrameLoop.firstFrame_delimit,
      FrameLoop.afterFrame_delimit]
  · simp only [Function.comp_apply, PolyRaw.encode_pair, PolyRaw.encode_cons,
      FrameLoop.firstFrame_delimit,
      List.headD_cons]
    have h := length_delimit (bitEncode b)
    have hne : ¬(delimit (bitEncode b) ++ bitEncode l).isEmpty = true := by
      simp only [List.isEmpty_iff]; intro he
      have := congrArg List.length he
      simp only [List.length_append, List.length_nil] at this
      omega
    rw [ite_eq_right hne]

private theorem rawGet {xs : A → List B} {i : A → ℕ} {d : A → B}
    (hl : PolyRaw xs) (hi : PolyRaw i) (hd : PolyRaw d) :
    PolyRaw (fun a => (xs a).getD (i a) (d a)) := by
  have h := ((hl.pair hi).comp PolyRaw.dropTakeOne).pair hd
  refine (h.comp rawHeadD).congr fun a => ?_
  have h₀ (l : List B) (d : B) : l.headD d = l.getD 0 d := by cases l <;> rfl
  change ((xs a).drop (i a) |>.take 1).headD (d a) = _
  rw [h₀]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, Nat.zero_lt_one,
    ↓reduceIte, Nat.add_zero]

private theorem rawFilter {xs : A → List B} {p : A → B → Bool} (hl : PolyRaw xs)
    (hp : PolyRaw (fun z : A × B => p z.1 z.2)) : PolyRaw (fun a => (xs a).filter (p a)) := by
  refine (PolyRaw.listFlatMap (f := fun a b => if p a b then [b] else []) hl
    (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr fun a => ?_
  generalize xs a = l
  induction l with
  | nil => rfl
  | cons b l ih => cases h : p a b <;> simp [h, ih]

private theorem rawFoldBool (f : Bool → Bool → Bool) :
    PolyRaw (fun p : Bool × List Bool => p.2.foldl f p.1) :=
  PolyRaw.foldl (PolyRaw.boolOp f PolyRaw.fst PolyRaw.snd) 1 (by simp [PolyRaw.encode_bool])

private theorem rawAll {xs : A → List B} {p : A → B → Bool} (hl : PolyRaw xs)
    (hp : PolyRaw (fun z : A × B => p z.1 z.2)) : PolyRaw (fun a => (xs a).all (p a)) := by
  have hn := rawFilter (p := fun a b => !(p a b)) hl
    (PolyRaw.boolOp (fun b _ => !b) hp (PolyRaw.const false))
  refine ((hn.comp PolyRaw.length).pair (PolyRaw.const 0) |>.comp PolyRaw.natEq).congr fun a => ?_
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, List.filter_eq_nil_iff]

private theorem rawAny {xs : A → List B} {p : A → B → Bool} (hl : PolyRaw xs)
    (hp : PolyRaw (fun z : A × B => p z.1 z.2)) : PolyRaw (fun a => (xs a).any (p a)) := by
  have hn := rawAll (p := fun a b => !(p a b)) hl
    (PolyRaw.boolOp (fun b _ => !b) hp (PolyRaw.const false))
  exact (PolyRaw.boolOp (fun b _ => !b) hn (PolyRaw.const false)).congr fun a => by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true]

private theorem prFst {f : A → B × D} (hf : PolyRaw f) :
    PolyRaw (fun a => (f a).1) :=
  hf.comp PolyRaw.fst

private theorem prSnd {f : A → B × D} (hf : PolyRaw f) :
    PolyRaw (fun a => (f a).2) :=
  hf.comp PolyRaw.snd

private theorem prLen {f : A → List B} (hf : PolyRaw f) :
    PolyRaw (fun a => (f a).length) :=
  hf.comp PolyRaw.length

private theorem prRange {f : A → List B} (hf : PolyRaw f) :
    PolyRaw (fun a => List.range (f a).length) :=
  hf.comp PolyRaw.rangeLength

private theorem prZipIdx {f : A → List B} (hf : PolyRaw f) :
    PolyRaw (fun a => (f a).zipIdx) :=
  hf.comp PolyRaw.zipIdx

private theorem prAdd {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a + g a) :=
  (hf.pair hg).comp BinaryNatArith.natAdd_raw

private theorem prMul {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a * g a) :=
  (hf.pair hg).comp BinaryNatArith.natMul_raw

private theorem prEq {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) :=
  (hf.pair hg).comp PolyRaw.natEq

private theorem prLt {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem prHead {f : A → List B} {g : A → B} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => (f a).headD (g a)) :=
  (hf.pair hg).comp rawHeadD

private theorem prAnd {p q : A → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw (fun a => p a && q a) :=
  PolyRaw.boolOp Bool.and hp hq

private theorem prBEq {p q : A → Bool} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw (fun a => p a == q a) :=
  PolyRaw.boolOp (· == ·) hp hq

private theorem prBXor {p : A → List Bool} (hp : PolyRaw p) :
    PolyRaw (fun a => (p a).foldl Bool.xor false) :=
  ((PolyRaw.const false).pair hp).comp (rawFoldBool Bool.xor)

private theorem prUp {f : A → B} (hf : PolyRaw f) :
    PolyRaw (fun z : A × D => f z.1) :=
  PolyRaw.fst.comp hf

private theorem prDiv {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a / g a) :=
  (hf.pair hg).comp BinaryNatArith.natDiv_raw

private theorem prMod {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a % g a) :=
  (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem prSub {f g : A → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => f a - g a) :=
  (hf.pair hg).comp BinaryNatArith.natSub_raw

end Raw

-- Each rule removes the outer operation of a first-order map on encoded data.
local macro "raw_step" : tactic => `(tactic|
  first
    | assumption
    | exact PolyRaw.id
    | exact PolyRaw.fst
    | exact PolyRaw.snd
    | apply PolyRaw.const
    | apply prFst
    | apply prSnd
    | apply prLen
    | apply prZipIdx
    | apply prRange
    | apply prUp
    | apply prDiv
    | apply prMod
    | apply prSub
    | apply prAdd
    | apply prMul
    | apply prEq
    | apply prLt
    | apply prAnd
    | apply prBEq
    | apply prHead
    | apply rawGet
    | apply prBXor
    | apply rawAll
    | apply rawAny
    | apply rawFilter
    | apply PolyRaw.listMap
    | apply PolyRaw.listFlatMap
    | apply PolyRaw.pair
    | apply PolyRaw.ite
    | apply PolyRaw.cons
    | apply PolyRaw.append)
local macro "raw_map" : tactic => `(tactic| repeat' raw_step)

-- One row of an affine hash, with the shift at position zero and default-zero padding.
private def rowMatches (coins v : List Bool) (width trial row : ℕ) : Bool :=
  let base := (v.length + 1) * row + (width * (v.length + 1)) * trial
  let products := v.zipIdx.map fun bi => bi.1 && coins.getD (bi.2 + 1 + base) false
  products.foldl Bool.xor false == coins.getD base false

private theorem prRowMatches {A : Type} [BitstringEncoding A] {r v : A → List Bool}
    {k i j : A → ℕ} (hr : PolyRaw r) (hv : PolyRaw v) (hk : PolyRaw k)
    (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun a => rowMatches (r a) (v a) (k a) (i a) (j a)) := by
  unfold rowMatches
  let b := fun a => ((v a).length + 1) * j a + (k a * ((v a).length + 1)) * i a
  have hb : PolyRaw b := by dsimp [b]; raw_map
  change PolyRaw (fun a => ((v a).zipIdx.map fun bi =>
    bi.1 && (r a).getD (bi.2 + 1 + b a) false).foldl Bool.xor false == (r a).getD (b a) false)
  have h₂ : PolyRaw (fun z : A × (Bool × ℕ) => b z.1) := PolyRaw.fst.comp hb
  have h₃ : PolyRaw (fun z : A × (Bool × ℕ) => r z.1) := PolyRaw.fst.comp hr
  raw_map

private def hashOK (coins v : List Bool) (rows : List ℕ) : Bool :=
  (List.range 8).any fun i => rows.all fun j => rowMatches coins v rows.length i j

private theorem prHashOK {A : Type} [BitstringEncoding A] {r v : A → List Bool} {rows : A → List ℕ}
    (hr : PolyRaw r) (hv : PolyRaw v) (hk : PolyRaw rows) :
    PolyRaw (fun a => hashOK (r a) (v a) (rows a)) := by
  unfold hashOK
  apply rawAny (PolyRaw.const (List.range 8))
  apply rawAll (PolyRaw.fst.comp hk)
  apply prRowMatches
  · exact (PolyRaw.fst.comp (PolyRaw.fst.comp hr))
  · exact (PolyRaw.fst.comp (PolyRaw.fst.comp hv))
  · exact (PolyRaw.fst.comp (PolyRaw.fst.comp hk)).comp PolyRaw.length
  · exact PolyRaw.fst.comp PolyRaw.snd
  · exact PolyRaw.snd

private def insertName (l : List ℕ) (a : ℕ) :=
  l.filter (fun b => decide (b < a)) ++ a :: l.filter (fun b => decide (a < b))

private theorem prInsertName : PolyRaw (fun z : List ℕ × ℕ => insertName z.1 z.2) := by
  unfold insertName
  raw_map

private theorem insertName_bound (l : List ℕ) (a : ℕ) :
    (bitEncode (insertName l a)).length ≤
      (bitEncode l).length + (delimit (bitEncode a)).length := by
  have aux : (bitEncode (l.filter (fun b => decide (b < a)))).length +
      (bitEncode (l.filter (fun b => decide (a < b)))).length ≤ (bitEncode l).length := by
    induction l with
    | nil => simp [PolyRaw.encode_nil]
    | cons b l ih =>
      by_cases h₁ : a < b <;> by_cases h₂ : b < a <;>
        simp only [List.filter_cons, decide_eq_true_eq, h₁, h₂, ↓reduceIte,
          PolyRaw.encode_cons, List.length_append] <;> omega
  simp only [insertName, PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append]
  omega

private def sortedNames (l : List ℕ) := l.foldl insertName []

private theorem prSortedNames : PolyRaw sortedNames := by
  have hb (l acc : List ℕ) : (bitEncode (l.foldl insertName acc)).length ≤
      (bitEncode acc).length + (bitEncode l).length := by
    induction l generalizing acc with
    | nil => simp
    | cons a l ih =>
      have := ih (insertName acc a)
      have := insertName_bound acc a
      simp only [List.foldl_cons, PolyRaw.encode_cons, List.length_append]; omega
  have hf := PolyRaw.foldl prInsertName Polynomial.X (fun acc l => by
    change (bitEncode (l.foldl insertName acc)).length ≤ _
    have h := hb l acc
    simp only [PolyRaw.encode_pair, List.length_append, length_delimit, Polynomial.eval_X]; omega)
  exact (PolyRaw.pair (PolyRaw.const []) PolyRaw.id).comp hf

private theorem sortedNames_eq (l : List ℕ) : sortedNames l = l.toFinset.sort := by
  have hmem {b a : ℕ} {xs : List ℕ} : b ∈ insertName xs a ↔ b = a ∨ b ∈ xs := by
    by_cases hb : b ∈ xs <;> simp [insertName, hb]; omega
  have hs {a : ℕ} {xs : List ℕ} (h : xs.Pairwise (· < ·)) : (insertName xs a).Pairwise (· < ·) := by
    rw [insertName, List.pairwise_append, List.pairwise_cons]
    refine ⟨h.filter _, ⟨fun _ hb => of_decide_eq_true (List.mem_filter.mp hb).2, h.filter _⟩, ?_⟩
    intro b hb c hc
    have hba : b < a := of_decide_eq_true (List.mem_filter.mp hb).2
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hba
    · exact hba.trans (of_decide_eq_true (List.mem_filter.mp hc).2)
  have hf (ys acc : List ℕ) (h : acc.Pairwise (· < ·)) :
      (ys.foldl insertName acc).Pairwise (· < ·) ∧
      ∀ b, b ∈ ys.foldl insertName acc ↔ b ∈ ys ∨ b ∈ acc := by
    induction ys generalizing acc with
    | nil => simp [h]
    | cons y ys ih =>
      obtain ⟨hp, hm⟩ := ih (insertName acc y) (hs h)
      exact ⟨hp, fun b => by rw [List.foldl_cons, hm, hmem, List.mem_cons]; tauto⟩
  obtain ⟨ord, mem⟩ := hf l [] (by simp)
  exact ord.eq_of_mem_iff l.toFinset.sortedLT_sort.pairwise (fun x => by simp [mem])

private def nodeNames (n : ℕ) (E F : Edges) := sortedNames <|
  (((E ++ F).map Prod.fst ++ (E ++ F).map Prod.snd).filter fun a => decide (a < n))

private theorem prNodeNames {A : Type} [BitstringEncoding A] {n : A → ℕ} {e f : A → Edges}
    (hn : PolyRaw n) (he : PolyRaw e) (hf : PolyRaw f) :
    PolyRaw (fun a => nodeNames (n a) (e a) (f a)) := by
  unfold nodeNames
  apply PolyRaw.comp _ prSortedNames
  apply rawFilter
  · raw_map
  · exact (PolyRaw.snd.pair (PolyRaw.fst.comp hn)).comp PolyRaw.natLt

private def atPerm (m : ℕ) (w : List Bool) (i t u v : ℕ) :=
  w.getD (v + m * u + (m * m) * t + 1 + (2 * (m * m) + 1) * i) false

private def originBit (m : ℕ) (w : List Bool) (i : ℕ) := w.getD ((2 * (m * m) + 1) * i) false

private def dest (I : List ℕ) (w : List Bool) (i t : ℕ) (inv : Bool) (u : ℕ) :=
  (I.filter (fun v => if inv then atPerm I.length w i t v u else atPerm I.length w i t u v)).headD u

private def hasEdge (E : Edges) (u v : ℕ) := E.any fun e => decide (u = e.1) && decide (v = e.2)

private def copyBit (V I : List ℕ) (E F : Edges) (w : List Bool) (i u v : ℕ) :=
  hasEdge (if originBit I.length w i then F else E)
    (V.getD (dest I w i 0 true u) 0) (V.getD (dest I w i 0 true v) 0)

-- The certificate's rows must be complete permutation matrices, not just lists of row choices.
private def matricesOK (I : List ℕ) (w : List Bool) : Bool :=
  decide (w.length = 4 * (2 * (I.length * I.length) + 1)) && (List.range 4).all fun i =>
    (List.range 2).all fun t => I.all fun u =>
      decide (dest I w i t true (dest I w i t false u) = u) &&
      decide (dest I w i t false (dest I w i t true u) = u) &&
      I.all fun v => atPerm I.length w i t u v == decide (dest I w i t false u = v)

private def autosOK (V I : List ℕ) (E F : Edges) (w : List Bool) : Bool :=
  (List.range 4).all fun i => I.all fun u => I.all fun v =>
    copyBit V I E F w i (dest I w i 1 true u) (dest I w i 1 true v) == copyBit V I E F w i u v

private def inputBit (V I : List ℕ) (E F : Edges) (w : List Bool) (j : ℕ) :=
  let m := I.length
  let a := j - 1
  let s := a % (2 * (m * m))
  let q := s % (m * m)
  let i := a / (2 * (m * m))
  let u := q / m
  let v := q % m
  if j = 0 then false else if s / (m * m) = 0 then copyBit V I E F w i u v
    else decide (dest I w i 1 false u = v)

section RowMaps

variable {A : Type} [BitstringEncoding A]

private theorem prAtPerm {m i t u v : A → ℕ} {w : A → List Bool} (hm : PolyRaw m) (hw : PolyRaw w)
    (hi : PolyRaw i) (ht : PolyRaw t) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => atPerm (m a) (w a) (i a) (t a) (u a) (v a)) := by unfold atPerm; raw_map

private theorem prOrigin {m i : A → ℕ} {w : A → List Bool} (hm : PolyRaw m) (hw : PolyRaw w)
    (hi : PolyRaw i) :
    PolyRaw (fun a => originBit (m a) (w a) (i a)) := by unfold originBit; raw_map

private theorem prDest {I : A → List ℕ} {w : A → List Bool} {i t u : A → ℕ} {inv : A → Bool}
    (hI : PolyRaw I) (hw : PolyRaw w) (hi : PolyRaw i) (ht : PolyRaw t) (hb : PolyRaw inv)
    (hu : PolyRaw u) :
    PolyRaw (fun a => dest (I a) (w a) (i a) (t a) (inv a) (u a)) := by
  unfold dest
  apply prHead _ hu
  apply rawFilter hI
  apply PolyRaw.ite (prUp hb) <;> apply prAtPerm <;> raw_map

private theorem prHasEdge {E : A → Edges} {u v : A → ℕ} (hE : PolyRaw E) (hu : PolyRaw u)
    (hv : PolyRaw v) : PolyRaw (fun a => hasEdge (E a) (u a) (v a)) := by unfold hasEdge; raw_map

private theorem prCopy {V I : A → List ℕ} {E F : A → Edges} {w : A → List Bool} {i u v : A → ℕ}
    (hV : PolyRaw V) (hI : PolyRaw I) (hE : PolyRaw E) (hF : PolyRaw F) (hw : PolyRaw w)
    (hi : PolyRaw i) (hu : PolyRaw u) (hv : PolyRaw v) :
    PolyRaw (fun a => copyBit (V a) (I a) (E a) (F a) (w a) (i a) (u a) (v a)) := by
  unfold copyBit
  apply prHasEdge
  · apply PolyRaw.ite _ hF hE; apply prOrigin <;> raw_map
  all_goals apply rawGet hV _ (PolyRaw.const 0); apply prDest <;> raw_map

private theorem prMatrices {I : A → List ℕ} {w : A → List Bool} (hI : PolyRaw I) (hw : PolyRaw w) :
    PolyRaw (fun a => matricesOK (I a) (w a)) := by
  unfold matricesOK
  apply prAnd
  · raw_map
  · apply rawAll (PolyRaw.const _)
    apply rawAll (PolyRaw.const _)
    apply rawAll (prUp (prUp hI))
    let hI₃ := prUp (D := ℕ) (prUp (D := ℕ) (prUp (D := ℕ) hI))
    let hw₃ := prUp (D := ℕ) (prUp (D := ℕ) (prUp (D := ℕ) hw))
    have hi : PolyRaw (fun z : ((A × ℕ) × ℕ) × ℕ => z.1.1.2) := prUp (prUp PolyRaw.snd)
    have ht : PolyRaw (fun z : ((A × ℕ) × ℕ) × ℕ => z.1.2) := prUp PolyRaw.snd
    have hu : PolyRaw (fun z : ((A × ℕ) × ℕ) × ℕ => z.2) := PolyRaw.snd
    have f := prDest hI₃ hw₃ hi ht (PolyRaw.const false) hu
    have g := prDest hI₃ hw₃ hi ht (PolyRaw.const true) hu
    refine prAnd (prAnd (prEq (prDest hI₃ hw₃ hi ht (PolyRaw.const true) f) hu)
      (prEq (prDest hI₃ hw₃ hi ht (PolyRaw.const false) g) hu)) ?_
    apply rawAll hI₃
    exact prBEq (prAtPerm (prUp (prLen hI₃)) (prUp hw₃) (prUp hi) (prUp ht) (prUp hu) PolyRaw.snd)
      (prEq (prUp f) PolyRaw.snd)

private theorem prAutos {V I : A → List ℕ} {E F : A → Edges} {w : A → List Bool}
    (hV : PolyRaw V) (hI : PolyRaw I) (hE : PolyRaw E) (hF : PolyRaw F) (hw : PolyRaw w) :
    PolyRaw (fun a => autosOK (V a) (I a) (E a) (F a) (w a)) := by
  unfold autosOK
  apply rawAll (PolyRaw.const _)
  apply rawAll (prUp hI)
  apply rawAll (prUp (prUp hI))
  have hi : PolyRaw (fun z : ((A × ℕ) × ℕ) × ℕ => z.1.1.2) := prUp (prUp PolyRaw.snd)
  have hu : PolyRaw (fun z : ((A × ℕ) × ℕ) × ℕ => z.1.2) := prUp PolyRaw.snd
  have hv : PolyRaw (fun z : ((A × ℕ) × ℕ) × ℕ => z.2) := PolyRaw.snd
  let lift₃ {B : Type} [BitstringEncoding B] {f : A → B} (h : PolyRaw f) :=
    prUp (D := ℕ) (prUp (D := ℕ) (prUp (D := ℕ) h))
  let chk {u v : ((A × ℕ) × ℕ) × ℕ → ℕ} (x : PolyRaw u) (y : PolyRaw v) :=
    prCopy (lift₃ hV) (lift₃ hI) (lift₃ hE) (lift₃ hF) (lift₃ hw) hi x y
  let back {u : ((A × ℕ) × ℕ) × ℕ → ℕ} (x : PolyRaw u) :=
    prDest (lift₃ hI) (lift₃ hw) hi (PolyRaw.const 1) (PolyRaw.const true) x
  exact prBEq (chk (back hu) (back hv)) (chk hu hv)

private theorem prInputBit {V I : A → List ℕ} {E F : A → Edges} {w : A → List Bool} {j : A → ℕ}
    (hV : PolyRaw V) (hI : PolyRaw I) (hE : PolyRaw E) (hF : PolyRaw F) (hw : PolyRaw w)
    (hj : PolyRaw j) :
    PolyRaw (fun a => inputBit (V a) (I a) (E a) (F a) (w a) (j a)) := by
  let m := prLen hI
  let d := prMul m m
  let block := prMul (PolyRaw.const 2) d
  let index := prSub hj (PolyRaw.const 1)
  let s := prMod index block
  let q := prMod s d
  let i := prDiv index block
  let u := prDiv q m
  let v := prMod q m
  have h := PolyRaw.ite (prEq hj (PolyRaw.const 0)) (PolyRaw.const false)
    (PolyRaw.ite (prEq (prDiv s d) (PolyRaw.const 0)) (prCopy hV hI hE hF hw i u v)
      (prEq (prDest hI hw i (PolyRaw.const 1) (PolyRaw.const false) u) v))
  exact h.congr fun a => by simp [inputBit]

end RowMaps

private theorem prDataRange : PolyRaw (fun I : List ℕ => List.range (dim I.length)) := by
  refine PolyRaw.range (g := fun I : List ℕ => dim I.length) ?_ (8 * Polynomial.X ^ 2 + 1) ?_
  · unfold dim; raw_map
  · intro I
    have hl := PolyRaw.length_le_encode_list I
    have h := Nat.mul_le_mul hl hl
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat, sq, dim]; omega

private theorem prRowRange : PolyRaw (fun I : List ℕ => List.range (khash I.length)) := by
  apply PolyRaw.range (g := fun I : List ℕ => khash I.length) rawHashWidth
    (4 * Polynomial.X ^ 2 + 6)
  intro I
  have hl := PolyRaw.length_le_encode_list I
  have h := Nat.mul_le_mul hl hl
  have hk := khash_bound I.length
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat, sq]; omega

private def runOn (V : List ℕ) (E F : Edges) (r w : List Bool) :=
  let I := List.range V.length
  let v := (List.range (dim I.length)).map (inputBit V I E F w)
  matricesOK I w && autosOK V I E F w && hashOK r v (List.range (khash I.length))

private theorem prRunOn {A : Type} [BitstringEncoding A] {V : A → List ℕ} {E F : A → Edges}
    {r w : A → List Bool} (hV : PolyRaw V) (hE : PolyRaw E) (hF : PolyRaw F)
    (hr : PolyRaw r) (hw : PolyRaw w) : PolyRaw (fun a => runOn (V a) (E a) (F a) (r a) (w a)) := by
  let hI := prRange hV
  refine prAnd (prAnd (prMatrices hI hw) (prAutos hV hI hE hF hw))
    (prHashOK hr ?_ (hI.comp prRowRange))
  exact PolyRaw.listMap (hI.comp prDataRange)
    (prInputBit (prUp hV) (prUp hI) (prUp hE) (prUp hF) (prUp hw) PolyRaw.snd)

private abbrev Data := ℕ × Edges × Edges
private def runData (q : Data × List Bool × List Bool) :=
  let (⟨n,E,F⟩,r,w) := q
  runOn (nodeNames n E F) E F r w

private theorem prRunData : PolyRaw runData := by
  change PolyRaw (fun q : Data × List Bool × List Bool => runOn (nodeNames q.1.1 q.1.2.1 q.1.2.2)
    q.1.2.1 q.1.2.2 q.2.1 q.2.2)
  apply prRunOn
  · apply prNodeNames <;> raw_map
  all_goals raw_map

private def checkTriple : List Bool × List Bool × List Bool → Bool := fun (x,r,w) =>
  (bitDecode (α := Data) x).elim false fun D => runData (D,r,w)

private theorem checkTriple_poly : IsPolyTime checkTriple := by
  let A := List Bool × List Bool × List Bool
  let p : A → List Bool := fun z => delimit z.1 ++ bitEncode z.2
  have hb {B : Type} [BitstringEncoding B] : PolyRaw (bitEncode (α := B)) :=
    ⟨bitEncode, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  have hp : PolyRaw p := PolyRaw.append (PolyRaw.fst.comp (PolyRaw.of_bits StreamScan.polyDelimit))
    (PolyRaw.snd.comp hb)
  have hN := polyCanonical_nat
  have hE := polyCanonical_list (polyCanonical_prod hN hN)
  have hD := polyCanonical_prod hN (polyCanonical_prod hE hE)
  let hB := polyCanonical_list polyCanonical_bool
  have dN := FrameLoop.polyDecodable_nat
  have dE := FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod dN dN)
  have dD := FrameLoop.polyDecodable_prod dN (FrameLoop.polyDecodable_prod dE dE)
  have dB := FrameLoop.polyDecodable_list FrameLoop.polyDecodable_bool
  have hr := hp.isPolyTime.comp (PolyRaw.decodeElim
    (polyCanonical_prod hD (polyCanonical_prod hB hB))
    (FrameLoop.polyDecodable_prod dD (FrameLoop.polyDecodable_prod dB dB)) prRunData false)
  convert hr using 1
  funext ⟨x,r,w⟩
  change (bitDecode (α := Data) x).elim false _ =
    (bitDecode (α := Data × List Bool × List Bool) (delimit x ++ bitEncode (r,w))).elim
      false runData
  rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq (α := Data)
    (β := List Bool × List Bool) (delimit x ++ bitEncode (r,w)), undelimit_delimit]
  simp only [Option.bind_some, bitDecode_bitEncode]
  cases bitDecode (α := Data) x <;> rfl

end MetaMathlibExt.Complexity.KeyTheorems.GNIInAM

namespace MetaMathlibExt.Complexity.KeyTheorems.GNIInAM

attribute [local instance] permAction

private theorem allRange {p : ℕ → Bool} {m : ℕ} :
    (List.range m).all p = true ↔ ∀ i : Fin m, p i = true := by
  simp only [List.all_eq_true, List.mem_range, Fin.forall_iff]

private theorem anyRange {p : ℕ → Bool} {m : ℕ} :
    (List.range m).any p = true ↔ ∃ i : Fin m, p i = true := by
  rw [List.any_eq_true]
  exact ⟨fun ⟨a, ha, hp⟩ => ⟨⟨a, List.mem_range.mp ha⟩, hp⟩,
    fun ⟨i, hi⟩ => ⟨i.val, List.mem_range.mpr i.isLt, hi⟩⟩

private theorem bit_at {m : ℕ} (w : List Bool) (i : Fin 4) (t : Fin 2) (u v : Fin m) :
    atPerm m w i t u v = table w i t u v := rfl

private theorem choice_at (m : ℕ) (w : List Bool) (i : Fin 4) :
    originBit m w i = pickBit m w i := by
  change _ = w.getD (0 + (2 * (m * m) + 1) * (i : ℕ)) false
  rw [Nat.zero_add]; rfl

private def permOf {m : ℕ} (c : Cert m) (i : Fin 4) (t : Fin 2) :=
  if t = 0 then (c i).2.1 else (c i).2.2

private theorem dest_lt {m : ℕ} (w : List Bool) (i t : ℕ) (inv : Bool) (u : Fin m) :
    dest (List.range m) w i t inv u < m := by
  unfold dest
  generalize h : (List.range m).filter _ = l
  cases l with
  | nil => exact u.isLt
  | cons v l =>
    have hv : v ∈ (List.range m).filter _ := h ▸ List.mem_cons_self
    exact List.mem_range.mp (List.mem_filter.mp hv).1

private def moveTo {m : ℕ} (w : List Bool) (i : Fin 4) (t : Fin 2) (inv : Bool)
    (u : Fin m) : Fin m :=
  ⟨_, dest_lt w i t inv u⟩

private theorem move_encode {m : ℕ} (c : Cert m) (i : Fin 4) (t : Fin 2) (inv : Bool) (u : Fin m) :
    moveTo (encodeCert c) i t inv u = (if inv then (permOf c i t).symm else permOf c i t) u := by
  let p := permOf c i t
  let a := (if inv then p.symm else p) u
  let pred := fun v : ℕ =>
    if inv then atPerm m (encodeCert c) i t v u else atPerm m (encodeCert c) i t u v
  have h (v : Fin m) : pred v = true ↔ a = v := by
    cases inv
    · simp [pred, a, p, permOf, bit_at, table_encode]
    · simp only [pred, a, p, permOf, ite_true, bit_at, table_encode, decide_eq_true_eq,
        Equiv.symm_apply_eq]
      exact eq_comm
  have hm (v : ℕ) : v ∈ (List.range m).filter pred ↔ (a : ℕ) = v := by
    simp only [List.mem_filter, List.mem_range]
    exact ⟨fun ⟨hv,hp⟩ => congrArg Fin.val ((h ⟨v,hv⟩).mp hp),
      fun he => he ▸ ⟨a.isLt, (h a).mpr rfl⟩⟩
  apply Fin.ext
  change dest (List.range m) _ _ _ _ _ = _
  simp only [dest, List.length_range]
  change ((List.range m).filter pred).headD (u : ℕ) = a
  cases he : (List.range m).filter pred with
  | nil => have hh := (hm a).mpr rfl; rw [he] at hh; exact (List.not_mem_nil hh).elim
  | cons b l => exact ((hm b).mp (he ▸ List.mem_cons_self)).symm

private theorem matrix_spec {m : ℕ} (w : List Bool) : matricesOK (List.range m) w = true ↔
    w.length = CertCount m ∧ ∀ (i : Fin 4) (t : Fin 2) (u : Fin m),
      (moveTo w i t true (moveTo w i t false u) = u ∧
        moveTo w i t false (moveTo w i t true u) = u) ∧
      ∀ v : Fin m, table w i t u v = decide (moveTo w i t false u = v) := by
  simp only [matricesOK, List.length_range, Bool.and_eq_true, decide_eq_true_eq,
    allRange, beq_iff_eq,
    ← bit_at, Fin.ext_iff]
  rfl

private theorem matrix_iff {m : ℕ} (w : List Bool) :
    matricesOK (List.range m) w = true ↔ ∃ c : Cert m, w = encodeCert c := by
  rw [matrix_spec]
  constructor
  · rintro ⟨hl, h⟩
    let p (i : Fin 4) (t : Fin 2) : Equiv.Perm (Fin m) :=
      ⟨moveTo w i t false, moveTo w i t true, fun u => (h i t u).1.1, fun u => (h i t u).1.2⟩
    let c : Cert m := fun i => (pickBit m w i, p i 0, p i 1)
    have hp (i : Fin 4) (t : Fin 2) : permOf c i t = p i t := by fin_cases t <;> rfl
    refine ⟨c, ?_⟩
    apply List.ext_getElem (hl.trans (List.length_ofFn (f := _)).symm)
    intro j jw jc
    let k : Fin (CertCount m) := ⟨j, hl ▸ jw⟩
    obtain ⟨⟨i,b⟩, he⟩ := finProdFinEquiv.surjective k
    have hj := congrArg Fin.val he
    change (finProdFinEquiv (i,b) : Fin (CertCount m)).val = j at hj
    change w[j]'jw = (encodeCert c)[j]'jc
    rw [← List.getD_eq_getElem w false jw, ← List.getD_eq_getElem (encodeCert c) false jc, ← hj]
    refine Fin.cases ?_ (fun b => ?_) b
    · exact (pickBit_encode c i).symm
    · obtain ⟨⟨t,u,v⟩, rfl⟩ := (certCoord m).surjective b
      change table w i t u v = table (encodeCert c) i t u v
      rw [table_encode, (h i t u).2]
      change decide (p i t u = v) = decide (permOf c i t u = v)
      rw [hp]
  · rintro ⟨c,rfl⟩
    refine ⟨List.length_ofFn, fun i t u => ⟨?_, fun v => ?_⟩⟩
    · simp [move_encode]
    · simp [table_encode, move_encode, permOf]

private def fromZ (x : ZMod 2) := decide (x = 1)

private theorem z_from : ∀ x : ZMod 2, zbit (fromZ x) = x := by decide
private theorem z_xor : ∀ b c, zbit (Bool.xor b c) = zbit b + zbit c := by decide
private theorem z_and : ∀ b c, zbit (b && c) = zbit b * zbit c := by decide
private theorem z_eq : ∀ b c, zbit b = zbit c ↔ b = c := by decide

private theorem zfold (l : List Bool) (b : Bool) :
    zbit (l.foldl Bool.xor b) = zbit b + (l.map zbit).sum := by
  induction l generalizing b with
  | nil => simp
  | cons c l ih => simp [ih, z_xor, add_assoc]

private theorem row_spec {m : ℕ} (r : List Bool) (v : MathlibExt.Complexity.AffineHash.Bits (dim m))
    (i : Fin 8) (j : Fin (width m.factorial)) :
    rowMatches r (List.ofFn fun t => fromZ (v t)) (width m.factorial) i j = true ↔
      MathlibExt.Complexity.AffineHash.eval (unpack m r i) v j = 0 := by
  let base := (dim m + 1) * j.val + (width m.factorial * (dim m + 1)) * i.val
  let bits := List.ofFn fun t => fromZ (v t)
  let prods := bits.zipIdx.map fun bt => bt.1 && r.getD (bt.2 + 1 + base) false
  have hprod : prods.map zbit = List.ofFn (fun t : Fin (dim m) => (unpack m r i).1 j t * v t) := by
    apply List.ext_getElem
    · simp [prods, bits]
    · intro k hk hk'
      have klt : k < dim m := by simpa using hk'
      let t : Fin (dim m) := ⟨k, klt⟩
      simp only [prods, bits, List.getElem_map, List.getElem_zipIdx, List.getElem_ofFn,
        Nat.zero_add, z_and, z_from]
      change v t * zbit (r.getD (k + 1 + base) false) = zbit (r.getD _ false) * v t
      rw [mul_comm]
      congr 3
      change k + 1 + base = k + 1 + (dim m + 1) * j.val + _
      exact (Nat.add_assoc ..).symm
  have hsum : zbit (prods.foldl Bool.xor false) = (unpack m r i).1.mulVec v j := by
    rw [zfold,hprod,Fin.sum_ofFn]
    exact zero_add _
  have hshift : zbit (r.getD base false) = (unpack m r i).2 j := by
    change _ = zbit (r.getD (0 + (dim m + 1) * j.val + _) false)
    rw [Nat.zero_add]
    rfl
  unfold rowMatches
  simp only [List.length_ofFn, beq_iff_eq]
  change prods.foldl Bool.xor false = r.getD base false ↔ _
  rw [← z_eq, hsum, hshift]
  exact (by decide : ∀ a b : ZMod 2, a = b ↔ a + b = 0) _ _

private theorem hashes_spec {m : ℕ} (r : List Bool)
    (v : MathlibExt.Complexity.AffineHash.Bits (dim m)) :
    hashOK r (List.ofFn fun z => fromZ (v z)) (List.range (khash m)) = true ↔
      ∃ i, MathlibExt.Complexity.AffineHash.eval (unpack m r i) v = 0 := by
  simp only [hashOK, anyRange, allRange, List.length_range]
  apply exists_congr
  intro i
  exact ⟨fun H => funext fun j => (row_spec r v i j).mp (H j),
    fun H j => (row_spec r v i j).mpr (congrFun H j)⟩

private theorem names_correct (n : ℕ) (E F : Edges) :
    nodeNames n E F = (vertices n E F).sort.map Fin.val := by
  rw [nodeNames, sortedNames_eq]
  apply List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _)
  · apply List.Pairwise.sortedLT
    rw [List.pairwise_map]
    exact (vertices n E F).sortedLT_sort.pairwise
  · intro a
    simp only [List.mem_map, Finset.mem_sort, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    change (a ∈ labels E F ∧ a < n) ↔ ∃ v : Fin n, v ∈ vertices n E F ∧ v.val = a
    exact ⟨fun ⟨hm,hlt⟩ => ⟨⟨a,hlt⟩,in_vertices.mpr hm,rfl⟩,
      fun ⟨v,hv,he⟩ => he ▸ ⟨in_vertices.mp hv,v.isLt⟩⟩

private theorem hasEdge_spec (E : Edges) (u v : ℕ) : hasEdge E u v = decide ((u,v) ∈ E) := by
  apply Bool.eq_iff_iff.mpr
  simp only [hasEdge, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨e, he, hx, hy⟩ => (Prod.ext hx hy : (u,v) = e) ▸ he,
    fun he => ⟨_, he, rfl, rfl⟩⟩

private def consistent {m : ℕ} (V : List ℕ) (E : Edges) (G : Digraph m) :=
  ∀ u v : Fin m, hasEdge E (V.getD u.val 0) (V.getD v.val 0) = G u v

private theorem compact_consistent {n : ℕ} (U : Finset (Fin n)) (E : Edges) :
    consistent (U.sort.map Fin.val) E (compact U E) := by
  intro u v
  have at_ (a : Fin U.card) : (U.sort.map Fin.val).getD a.val 0 = (U.orderEmbOfFin rfl a).val := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, Finset.orderEmbOfFin_apply]
    rfl
  rw [at_, at_, hasEdge_spec]
  rfl

private theorem back_cert {m : ℕ} (c : Cert m) (i : Fin 4) (t : Fin 2) (u : Fin m) :
    dest (List.range m) (encodeCert c) i t true u = ((permOf c i t).symm u).val :=
  congrArg Fin.val (move_encode c i t true u)

private theorem fwd_cert {m : ℕ} (c : Cert m) (i : Fin 4) (t : Fin 2) (u : Fin m) :
    dest (List.range m) (encodeCert c) i t false u = (permOf c i t u).val :=
  congrArg Fin.val (move_encode c i t false u)

private theorem copy_spec {m : ℕ} {G J : Digraph m} {V : List ℕ} {E F : Edges}
    (hE : consistent V E G) (hF : consistent V F J) (c : Cert m) (i : Fin 4) (u v : Fin m) :
    copyBit V (List.range m) E F (encodeCert c) i u v = (claimed G J c i).1 u v := by
  simp only [copyBit, List.length_range, choice_at, pickBit_encode]
  have hb (a : Fin m) : dest (List.range m) (encodeCert c) i 0 true a = ((c i).2.1.symm a).val :=
    back_cert c i (0 : Fin 2) a
  rw [hb, hb]
  change hasEdge (if (c i).1 then F else E) _ _ =
    (if (c i).1 then J else G) ((c i).2.1.symm u) ((c i).2.1.symm v)
  cases h : (c i).1
  · exact hE _ _
  · exact hF _ _

private theorem autos_spec {m : ℕ} {G J : Digraph m} {V : List ℕ} {E F : Edges}
    (hE : consistent V E G) (hF : consistent V F J) (c : Cert m) :
    autosOK V (List.range m) E F (encodeCert c) = true ↔
      ∀ i, (claimed G J c i).2 • (claimed G J c i).1 = (claimed G J c i).1 := by
  simp only [autosOK, allRange, beq_iff_eq]
  apply forall_congr'
  intro i
  rw [funext_iff]
  apply forall_congr'
  intro u
  rw [funext_iff]
  apply forall_congr'
  intro v
  have hb (a : Fin m) : dest (List.range m) (encodeCert c) i 1 true a = ((c i).2.2.symm a).val :=
    back_cert c i (1 : Fin 2) a
  rw [hb, hb, copy_spec hE hF, copy_spec hE hF]
  rfl

private theorem input_spec {m : ℕ} {G J : Digraph m} {V : List ℕ} {E F : Edges}
    (hE : consistent V E G) (hF : consistent V F J) (c : Cert m) (z : Fin (dim m)) :
    inputBit V (List.range m) E F (encodeCert c) z = fromZ (word (claimed G J c) z) := by
  refine Fin.cases ?_ (fun j => ?_) z
  · rfl
  · let d := (coord m).symm j
    let i := d.1
    let t := d.2.1
    let u := d.2.2.1
    let v := d.2.2.2
    simp only [inputBit, List.length_range, Fin.val_succ, Nat.add_one_sub_one,
      Nat.add_one_ne_zero, ite_false, word, Fin.cases_succ]
    change (if t.val = 0 then copyBit V (List.range m) E F (encodeCert c) i u v else
      decide (dest (List.range m) (encodeCert c) i 1 false u = v.val)) =
      fromZ (if t = 0 then (if (claimed G J c i).1 u v then 1 else 0) else
        if (claimed G J c i).2 u = v then 1 else 0)
    have hf : dest (List.range m) (encodeCert c) i 1 false u = ((c i).2.2 u).val :=
      fwd_cert c i (1 : Fin 2) u
    rw [copy_spec hE hF, hf]
    have h₀ := (by decide : ∀ b : Fin 2, b.val = 0 ↔ b = 0) t
    simp only [h₀, Fin.val_inj]
    by_cases ht : t = 0
    · rw [ite_eq_left ht, ite_eq_left ht]
      cases (claimed G J c i).1 u v <;> decide
    · rw [ite_eq_right ht, ite_eq_right ht]
      change decide ((c i).2.2 u = v) = fromZ (if (c i).2.2 u = v then 1 else 0)
      by_cases h : (c i).2.2 u = v <;> simp [h, fromZ]

private theorem input_word {m : ℕ} {G J : Digraph m} {V : List ℕ} {E F : Edges}
    (hE : consistent V E G) (hF : consistent V F J) (c : Cert m) :
    (List.range (dim m)).map (inputBit V (List.range m) E F (encodeCert c)) =
      List.ofFn (fun z => fromZ (word (claimed G J c) z)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hlt : i < dim m := by simpa only [List.length_ofFn] using hj
    simpa only [List.getElem_map, List.getElem_range, List.getElem_ofFn] using
      input_spec hE hF c (⟨i,hlt⟩ : Fin (dim m))

private theorem run_eq {m : ℕ} {G J : Digraph m} {V : List ℕ} {E F : Edges}
    (hl : V.length = m) (hE : consistent V E G) (hF : consistent V F J) (r w : List Bool) :
    runOn V E F r w = true ↔ ∃ c : Cert m, w = encodeCert c ∧ passes G J (unpack m r) c := by
  simp only [runOn, hl, List.length_range, Bool.and_eq_true, matrix_iff]
  constructor
  · rintro ⟨⟨⟨c,rfl⟩,ha⟩,hr⟩
    rw [input_word hE hF, hashes_spec] at hr
    exact ⟨c,rfl,(autos_spec hE hF c).mp ha,hr⟩
  · rintro ⟨c,rfl,ha,hr⟩
    rw [input_word hE hF, hashes_spec]
    exact ⟨⟨⟨c,rfl⟩,(autos_spec hE hF c).mpr ha⟩,hr⟩

private theorem checkTriple_eq_verifier : checkTriple = verifier := by
  classical
  funext ⟨x,r,w⟩
  cases hx : BitstringEncoding.bitDecode (α := Data) x with
  | none => simp [checkTriple, verifier, hx]
  | some D =>
    obtain ⟨n,E,F⟩ := D
    simp only [checkTriple, verifier, hx, Option.elim_some, runData, names_correct]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact run_eq (by simp) (compact_consistent _ E) (compact_consistent _ F) r w

open Cslib.Complexity.Classes in
/-- **Graph non-isomorphism is in AM.** The directed graph non-isomorphism decision problem
belongs to the class $\mathsf{AM}$ of decision problems decided by Arthur–Merlin protocols.

Source: O. Goldreich, S. Micali, and A. Wigderson,
"Proofs that yield nothing but their validity, or all languages in NP have zero-knowledge
proof systems", Journal of the ACM 38 (1991), 691-729 (FOCS 1986); S. Goldwasser and M.
Sipser, "Private coins versus public coins in interactive proof systems", Advances in
Computing Research 5 (1989), 73-90. -/
public theorem graph_noniso_in_am :
    graphNonIsoDec ∈ AM :=
  mem_am_of_verifier_poly (checkTriple_eq_verifier ▸ checkTriple_poly)

end MetaMathlibExt.Complexity.KeyTheorems.GNIInAM
