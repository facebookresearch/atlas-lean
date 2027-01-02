/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FixedSubgroupEachRankBound.Internal.BlowUp
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# The number of orbits of edges of a tree with a free group acting freely on the edges

Let a free group of finite rank `n` act on a tree, freely on the edges and with finitely many orbits
of edges, at least one. The numbers of orbits of edges and of vertices and the ranks of the
stabilisers of the vertices satisfy a linear relation. If at least three edges meet at every vertex
with trivial stabiliser, then there are at most `3 * n` orbits of edges. If the tree is thick, then
the stabilisers of the vertices have smaller rank than the group.
-/

namespace MetaMathlibExt.FreeSplitting.Internal

open FreeGroup

namespace Tree

variable {G V J : Type} [Group G] [MulAction G V] (T : Tree G V J)

-- The sum of a function modulo two over the edges of a path.
private noncomputable def par (θ : J → ZMod 2) (x y : V) : ZMod 2 :=
  ∑ e ∈ (T.sep_finite x y).toFinset, θ e.2

private theorem par_self (θ : J → ZMod 2) (x : V) : T.par θ x x = 0 := by
  unfold par
  rw [Finset.sum_eq_zero]
  intro e he
  simp [sep_self] at he

private theorem par_step {x x' : V} {a : G × J} (θ : J → ZMod 2) (h : T.Joins a x x') (y : V) :
    T.par θ x y = θ a.2 + T.par θ x' y := by
  classical
  by_cases ha : a ∈ T.sep x y
  · have h1 : (T.sep_finite x' y).toFinset = (T.sep_finite x y).toFinset.erase a := by
      ext e; simp [h.sep_eq ha, and_comm]
    unfold par
    rw [h1, Finset.add_sum_erase _ (fun e : G × J => θ e.2) (by simpa using ha)]
  · have ha' : a ∈ T.sep x' y := by
      rw [mem_sep, not_not] at ha
      rw [mem_sep, ← ha]
      have h2 : ¬ (T.sd a x = T.sd a x') := fun h2 => (h.sd.1 h2) rfl
      exact Ne.symm h2
    have h1 : (T.sep_finite x y).toFinset = (T.sep_finite x' y).toFinset.erase a := by
      ext e; simp [h.symm.sep_eq ha', and_comm]
    have h2 := Finset.add_sum_erase (T.sep_finite x' y).toFinset (fun e : G × J => θ e.2)
      (by simpa using ha')
    unfold par
    rw [h1, ← h2, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

-- If `θ` gives the changes of `φ` along the edges, then the sum of `θ` along a path is the sum of
-- the values of `φ` at its ends.
private theorem par_eq {θ : J → ZMod 2} {φ : V → ZMod 2}
    (h : ∀ e : G × J, φ (T.src e) + φ (T.tgt e) = θ e.2) (x y : V) :
    T.par θ x y = φ x + φ y := by
  refine T.conn' (fun z => T.par θ z y = φ z + φ y) (fun e => ?_) (x := y)
    (by rw [par_self, CharTwo.add_self_eq_zero])
  have hj : T.Joins e (T.src e) (T.tgt e) := Or.inl ⟨rfl, rfl⟩
  rw [T.par_step θ hj y, ← h e]
  constructor
  · intro h1
    have h2 : φ (T.src e) + (φ (T.tgt e) + T.par θ (T.tgt e) y) = φ (T.src e) + φ y := by
      rw [← add_assoc]; exact h1
    have h3 := add_left_cancel h2
    calc T.par θ (T.tgt e) y = φ (T.tgt e) + (φ (T.tgt e) + T.par θ (T.tgt e) y) := by
          rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      _ = _ := by rw [h3]
  · intro h1
    rw [h1, add_assoc, ← add_assoc (φ (T.tgt e)), CharTwo.add_self_eq_zero, zero_add]

private theorem par_smul (θ : J → ZMod 2) (g : G) (x y : V) :
    T.par θ (g • x) (g • y) = T.par θ x y := by
  unfold par
  refine Finset.sum_bij (fun e _ => (g⁻¹ * e.1, e.2)) ?_ ?_ ?_ ?_
  · intro e he
    simpa [mem_sep_smul] using he
  · intro e _ e' _ h
    rw [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel h.1) h.2
  · intro e he
    refine ⟨(g * e.1, e.2), ?_, by simp⟩
    simpa [mem_sep_smul] using he
  · intro e _; rfl

private theorem par_add (θ : J → ZMod 2) (x y z : V) :
    T.par θ x z = T.par θ x y + T.par θ y z := by
  refine T.conn' (fun x => T.par θ x z = T.par θ x y + T.par θ y z) (fun e => ?_) (x := y)
    (by rw [par_self, zero_add])
  have hj : T.Joins e (T.src e) (T.tgt e) := Or.inl ⟨rfl, rfl⟩
  rw [T.par_step θ hj y, T.par_step θ hj z, add_assoc]
  exact ⟨fun h => add_left_cancel h, fun h => by rw [h]⟩

end Tree

-- Euler characteristic. Let the free group of rank `n` act on a tree, freely on the edges, with the
-- set of vertices `Blow (FreeGroup (Fin n)) K` for a finite nonempty `K`, so that the vertices form
-- free orbits indexed by `K`. Then the number `E` of orbits of edges is finite, and
-- `E + 1 = n + Fintype.card K`.
private theorem card_orbits {n : ℕ} {K J : Type} [Fintype K] [Nonempty K]
    (X : Tree (FreeGroup (Fin n)) (Blow (FreeGroup (Fin n)) K) J) :
    Finite J ∧ Nat.card J + 1 = n + Fintype.card K := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let x₀ : Blow (FreeGroup (Fin n)) K := Blow.mk 1 k₀
  let L : (J → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun θ i => X.par θ x₀ (of i • x₀)
      map_add' := fun θ θ' => by funext i; simp [Tree.par, Finset.sum_add_distrib]
      map_smul' := fun c θ => by funext i; simp [Tree.par, Finset.mul_sum] }
  let D : (K → ZMod 2) →ₗ[ZMod 2] (J → ZMod 2) :=
    { toFun := fun ψ j => ψ (X.o j).2 + ψ (X.t j).2
      map_add' := fun ψ ψ' => by funext i; simp; ring
      map_smul' := fun c ψ => by funext i; simp [mul_add] }
  have hsm : ∀ (g : FreeGroup (Fin n)) (y : Blow (FreeGroup (Fin n)) K), (g • y).2 = y.2 :=
    fun g y => rfl
  -- the parity of the path between two vertices of one orbit is a homomorphism
  have hker : ∀ θ, L θ = 0 → ∀ g : FreeGroup (Fin n), X.par θ x₀ (g • x₀) = 0 := by
    intro θ hθ g
    have hof : ∀ i, X.par θ x₀ (of i • x₀) = 0 := fun i => congrFun hθ i
    induction g using FreeGroup.induction_on with
    | one => rw [one_smul, Tree.par_self]
    | of i => exact hof i
    | inv_of i _ =>
      rw [← X.par_smul θ (of i), smul_inv_smul]
      have := X.par_add θ x₀ (of i • x₀) x₀
      rw [Tree.par_self, hof i, zero_add] at this
      exact this.symm
    | mul a b ha hb =>
      rw [X.par_add θ x₀ (a • x₀), ha, mul_smul, X.par_smul, hb, add_zero]
  have hexact : LinearMap.ker L = LinearMap.range D := by
    ext θ
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hθ
      have hinv : ∀ (g : FreeGroup (Fin n)) y, X.par θ x₀ (g • y) = X.par θ x₀ y := by
        intro g y
        rw [X.par_add θ x₀ (g • x₀), hker θ hθ g, zero_add, X.par_smul]
      refine ⟨fun k => X.par θ x₀ (Blow.mk 1 k), ?_⟩
      funext j
      have h1 : ∀ y : Blow (FreeGroup (Fin n)) K,
          X.par θ x₀ (Blow.mk 1 y.2) = X.par θ x₀ y := by
        intro y
        rw [← hinv y.1 (Blow.mk 1 y.2)]
        congr 1
        exact Prod.ext (mul_one _) rfl
      change X.par θ x₀ (Blow.mk 1 (X.o j).2) + X.par θ x₀ (Blow.mk 1 (X.t j).2) = θ j
      rw [h1, h1, X.par_add θ x₀ (X.o j) (X.t j), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      have hj : X.Joins (1, j) (X.o j) (X.t j) :=
        Or.inl ⟨by simp [Tree.src], by simp [Tree.tgt]⟩
      rw [X.par_step θ hj, Tree.par_self, add_zero]
    · rintro ⟨ψ, rfl⟩
      funext i
      have := X.par_eq (θ := D ψ) (φ := fun y => ψ y.2) (fun e => by
        change ψ (e.1 • X.o e.2).2 + ψ (e.1 • X.t e.2).2 = _
        rw [hsm, hsm]; rfl) x₀ (of i • x₀)
      change X.par (D ψ) x₀ (of i • x₀) = 0
      rw [this, hsm, CharTwo.add_self_eq_zero]
  have hsurj : Function.Surjective L := by
    intro a
    let χ : FreeGroup (Fin n) →* Multiplicative (ZMod 2) :=
      FreeGroup.lift fun i => Multiplicative.ofAdd (a i)
    have hχ : ∀ u v, (χ (u * v)).toAdd = (χ u).toAdd + (χ v).toAdd := fun u v => by
      rw [_root_.map_mul χ]; rfl
    refine ⟨fun j => (χ (X.o j).1).toAdd + (χ (X.t j).1).toAdd, ?_⟩
    funext i
    have := X.par_eq (θ := fun j => (χ (X.o j).1).toAdd + (χ (X.t j).1).toAdd)
      (φ := fun y => (χ y.1).toAdd) (fun e => by
        change (χ (e.1 * (X.o e.2).1)).toAdd + (χ (e.1 * (X.t e.2).1)).toAdd = _
        rw [hχ, hχ]
        have h2 := CharTwo.add_self_eq_zero (χ e.1).toAdd
        linear_combination h2) x₀ (of i • x₀)
    refine this.trans ?_
    change (χ 1).toAdd + (χ (of i * 1)).toAdd = a i
    rw [_root_.map_one, mul_one, FreeGroup.lift_apply_of]
    simp
  have hfin : Finite J := by
    choose s hs using hsurj
    have h1 : Function.Surjective fun p : (Fin n → ZMod 2) × (K → ZMod 2) => s p.1 + D p.2 := by
      intro θ
      have h2 : θ - s (L θ) ∈ LinearMap.ker L := by
        rw [LinearMap.mem_ker, map_sub, hs, sub_self]
      rw [hexact] at h2
      obtain ⟨ψ, hψ⟩ := h2
      exact ⟨(L θ, ψ), by simp [hψ]⟩
    have h2 : Finite (J → ZMod 2) := Finite.of_surjective _ h1
    refine Finite.of_injective (fun j => (Pi.single j 1 : J → ZMod 2)) fun i j h => ?_
    by_contra hne
    have := congrFun h i
    simp [hne] at this
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite J
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 := LinearMap.finrank_range_add_finrank_ker D
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, hexact] at h1
  have h3 : Module.finrank (ZMod 2) (LinearMap.ker D) = 1 := by
    have h4 : LinearMap.ker D = Submodule.span (ZMod 2) {fun _ => 1} := by
      ext ψ
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hψ
        refine ⟨ψ k₀, ?_⟩
        funext k
        have h5 := X.par_eq (θ := 0) (φ := fun y => ψ y.2) (fun e => by
          change ψ (e.1 • X.o e.2).2 + ψ (e.1 • X.t e.2).2 = _
          rw [hsm, hsm]; exact congrFun hψ e.2) (Blow.mk 1 k₀) (Blow.mk 1 k)
        have h6 : X.par (0 : J → ZMod 2) (Blow.mk 1 k₀) (Blow.mk 1 k) = 0 := by simp [Tree.par]
        rw [h6] at h5
        have h7 : ψ k₀ + ψ k = 0 := h5.symm
        have h8 : ψ k₀ = ψ k := by
          rw [← sub_eq_zero, CharTwo.sub_eq_add]; exact h7
        simp [h8]
      · rintro ⟨c, rfl⟩
        funext j
        change c * 1 + c * 1 = 0
        exact CharTwo.add_self_eq_zero _
    rw [h4]
    exact finrank_span_singleton fun h => one_ne_zero (congrFun h k₀)
  rw [h3] at h2
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1 h2
  rw [Nat.card_eq_fintype_card]
  omega

section Orbits

variable {n : ℕ} {V J : Type} [MulAction (FreeGroup (Fin n)) V] (T : Tree (FreeGroup (Fin n)) V J)

-- Every vertex of a tree with an edge is an end of an edge.
public theorem Tree.exists_at {G V J : Type} [Group G] [MulAction G V] (T : Tree G V J)
    [Nonempty J] (v : V) : ∃ e, T.At e v := by
  obtain ⟨j⟩ := ‹Nonempty J›
  by_cases h : v = T.o j
  · exact ⟨(1, j), Or.inl (by rw [h]; simp [Tree.src])⟩
  · obtain ⟨a, ha, -⟩ := T.exists_first h
    exact ⟨a, ha⟩

-- If there are finitely many orbits of edges, and at least one, then there are finitely many orbits
-- of vertices, and their stabilisers have finite free bases. The numbers `E` and `V` of orbits of
-- edges and of vertices and the sum `S` of the ranks of the stabilisers of one vertex in each orbit
-- satisfy `E + S + 1 = n + V`.
public theorem exists_data [Fintype J] [Nonempty J] :
    ∃ (K : Type) (_ : Fintype K) (_ : Nonempty K) (B : K → Type) (_ : ∀ k, Fintype (B k))
      (D : Data T K B) (e : ∀ k, MulAction.stabilizer (FreeGroup (Fin n)) (D.x k) ≃* FreeGroup
          (B k)),
      Fintype.card J + ∑ k, Fintype.card (B k) + 1 = n + Fintype.card K ∧
      ∀ k b, (D.C k).o b = 1 ∧ (D.C k).t b = (e k).symm (of b) := by
  classical
  let K := MulAction.orbitRel.Quotient (FreeGroup (Fin n)) V
  let x : K → V := fun k => k.out
  have hx : ∀ v, ∃ (g : FreeGroup (Fin n)) (k : K), v = g • x k := by
    intro v
    have h1 : (Quotient.mk (MulAction.orbitRel (FreeGroup (Fin n)) V) v).out ∈
        MulAction.orbit (FreeGroup (Fin n)) v :=
      Quotient.mk_out (s := MulAction.orbitRel (FreeGroup (Fin n)) V) v
    obtain ⟨g, hg⟩ := h1
    exact ⟨g⁻¹, _, eq_inv_smul_iff.2 hg⟩
  have hx' : ∀ (g : FreeGroup (Fin n)) k k', g • x k = x k' → k = k' := by
    intro g k k' h
    have h1 : (MulAction.orbitRel (FreeGroup (Fin n)) V).r (x k') (x k) := ⟨g, h⟩
    have h2 := Quotient.sound (s := MulAction.orbitRel (FreeGroup (Fin n)) V) h1
    rw [show x k' = k'.out from rfl, show x k = k.out from rfl, Quotient.out_eq,
      Quotient.out_eq] at h2
    exact h2.symm
  choose γ κ hγ using hx
  have hKfin : Finite K := by
    refine Finite.of_surjective (fun p : J ⊕ J => (Sum.elim (fun j => κ (T.o j))
      (fun j => κ (T.t j)) p : K)) fun k => ?_
    obtain ⟨⟨g, j⟩, h | h⟩ := T.exists_at (x k)
    · refine ⟨Sum.inl j, hx' (g * γ (T.o j)) _ _ ?_⟩
      rw [mul_smul]
      exact (congrArg (g • ·) (hγ (T.o j)).symm).trans h
    · refine ⟨Sum.inr j, hx' (g * γ (T.t j)) _ _ ?_⟩
      rw [mul_smul]
      exact (congrArg (g • ·) (hγ (T.t j)).symm).trans h
  have : Fintype K := Fintype.ofFinite K
  have : Nonempty K := by
    obtain ⟨j⟩ := ‹Nonempty J›
    exact ⟨κ (T.o j)⟩
  let B : K → Type := fun k => IsFreeGroup.Generators (MulAction.stabilizer (FreeGroup (Fin n))
      (x k))
  let e : ∀ k, MulAction.stabilizer (FreeGroup (Fin n)) (x k) ≃* FreeGroup (B k) := fun k =>
    IsFreeGroup.toFreeGroup _
  let D : Data T K B :=
    { x := x
      ko := fun j => κ (T.o j)
      lo := fun j => γ (T.o j)
      kt := fun j => κ (T.t j)
      lt := fun j => γ (T.t j)
      C := fun k => cayleyOf (e k)
      x_surj := fun v => ⟨γ v, κ v, hγ v⟩
      x_inj := hx'
      o_eq := fun j => hγ (T.o j)
      t_eq := fun j => hγ (T.t j) }
  obtain ⟨X, -, -⟩ := D.exists_blowUp
  obtain ⟨hfin, hcard⟩ := card_orbits X
  have hB : ∀ k, Finite (B k) := fun k =>
    Finite.of_injective (fun b => (Sum.inr ⟨k, b⟩ : J ⊕ Σ k, B k)) fun b b' h => by
      simpa using h
  have : ∀ k, Fintype (B k) := fun k => Fintype.ofFinite _
  refine ⟨K, inferInstance, inferInstance, B, inferInstance, D, e, ?_, fun k b => ⟨rfl, rfl⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sigma] at hcard
  exact hcard

-- If there are finitely many orbits of edges, and at least one, and if at least three edges meet at
-- every vertex with trivial stabiliser, then there are at most `3 * n` orbits of edges.
public theorem card_le_of_natural [Fintype J] [Nonempty J]
    (h : ∀ v : V, (∀ g : FreeGroup (Fin n), g • v = v → g = 1) →
      ∃ e : Fin 3 → FreeGroup (Fin n) × J, Function.Injective e ∧ ∀ i, T.At (e i) v) :
    Fintype.card J ≤ 3 * n := by
  classical
  obtain ⟨K, _, _, B, _, D, e, hcard, -⟩ := exists_data T
  let P : K → Prop := fun k => ∀ g : FreeGroup (Fin n), g • D.x k = D.x k → g = 1
  -- the vertices with trivial stabiliser
  have h1 : Fintype.card K ≤ (Finset.univ.filter P).card + ∑ k, Fintype.card (B k) := by
    have h2 : ∑ k ∈ Finset.univ.filter (fun k => ¬ P k), 1 ≤
        ∑ k ∈ Finset.univ.filter (fun k => ¬ P k), Fintype.card (B k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hk := (Finset.mem_filter.1 hk).2
      refine Fintype.card_pos_iff.2 ?_
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      refine hk fun g hg => ?_
      have h3 : (⟨g, hg⟩ : MulAction.stabilizer (FreeGroup (Fin n)) (D.x k)) = 1 :=
        (e k).injective (Subsingleton.elim _ _)
      exact congrArg Subtype.val h3
    have h3 : ∑ k ∈ Finset.univ.filter (fun k => ¬ P k), Fintype.card (B k) ≤
        ∑ k, Fintype.card (B k) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h4 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K)) P
    rw [Finset.card_univ] at h4
    rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
    omega
  -- count the ends of edges
  have h2 : (Finset.univ.filter P).card * 3 ≤ Fintype.card J * 2 := by
    choose! E hE1 hE2 using h
    have h3 : ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin 3))).card ≤
        (Finset.univ : Finset (J × Bool)).card := by
      refine Finset.card_le_card_of_injOn (fun p => ((E (D.x p.1) p.2).2,
        decide (T.src (E (D.x p.1) p.2) = D.x p.1))) (fun _ _ => Finset.mem_coe.2
            (Finset.mem_univ _)) ?_
      rintro ⟨k, i⟩ hk ⟨k', i'⟩ hk' heq
      have hk : P k := by simpa using hk
      have hk' : P k' := by simpa using hk'
      simp only [Prod.mk.injEq, decide_eq_decide] at heq
      obtain ⟨h4, h5⟩ := heq
      have main : ∀ y : V, (E (D.x k) i).1 • y = D.x k → (E (D.x k') i').1 • y = D.x k' →
          k = k' ∧ (E (D.x k) i).1 = (E (D.x k') i').1 := by
        intro y h6 h7
        have h8 : ((E (D.x k') i').1 * (E (D.x k) i).1⁻¹) • D.x k = D.x k' := by
          rw [mul_smul, inv_smul_eq_iff.2 h6.symm, h7]
        obtain rfl := D.x_inj _ _ _ h8
        exact ⟨rfl, (mul_inv_eq_one.1 (hk _ h8)).symm⟩
      have h6 : k = k' ∧ (E (D.x k) i).1 = (E (D.x k') i').1 := by
        by_cases h7 : T.src (E (D.x k) i) = D.x k
        · refine main (T.o (E (D.x k) i).2) h7 ?_
          rw [h4]; exact h5.1 h7
        · refine main (T.t (E (D.x k) i).2) ((hE2 _ hk i).resolve_left h7) ?_
          rw [h4]; exact (hE2 _ hk' i').resolve_left fun h8 => h7 (h5.2 h8)
      obtain ⟨rfl, h7⟩ := h6
      rw [Prod.mk.injEq]
      exact ⟨rfl, hE1 _ hk (Prod.ext h7 h4)⟩
    simpa [Finset.card_product] using h3
  omega

variable {T} in
-- The stabilisers of the vertices of a thick tree with finitely many orbits of edges, and at least
-- one, have smaller rank than the group.
public theorem rank_stabilizer_lt [Finite J] [Nonempty J] (hT : T.Thick) (v : V) {k : ℕ}
    (i : MulAction.stabilizer (FreeGroup (Fin n)) v ≃* FreeGroup (Fin k)) : k < n := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨K, _, _, B, _, D, e, hcard, -⟩ := exists_data T
  let κ : J × Bool → K := fun τ => if τ.2 then D.kt τ.1 else D.ko τ.1
  let deg : K → ℕ := fun k => (Finset.univ.filter fun τ => κ τ = k).card
  have hsum : ∑ k, deg k = Fintype.card J * 2 := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := κ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at h1
    exact h1.symm
  -- the type of an edge at a vertex
  have htype : ∀ k a, T.At a (D.x k) → ∃ b : Bool, κ (a.2, b) = k ∧
      a.1 • (if b then T.t a.2 else T.o a.2) = D.x k := by
    intro k a ha
    rcases ha with ha | ha
    · refine ⟨false, D.x_inj (a.1 * D.lo a.2) _ _ ?_, by simpa [Tree.src] using ha⟩
      rw [mul_smul]
      simp only [Bool.false_eq_true, ite_false, κ]
      rw [← D.o_eq]; exact ha
    · refine ⟨true, D.x_inj (a.1 * D.lt a.2) _ _ ?_, by simpa [Tree.tgt] using ha⟩
      rw [mul_smul]
      simp only [ite_true, κ]
      rw [← D.t_eq]; exact ha
  have hdeg1 : ∀ k, 1 ≤ deg k := by
    intro k
    obtain ⟨a, ha⟩ := T.exists_at (D.x k)
    obtain ⟨b, hb, -⟩ := htype k a ha
    exact Finset.card_pos.2 ⟨(a.2, b), by simpa using hb⟩
  have hdeg2 : ∀ k, 2 ≤ deg k + Fintype.card (B k) := by
    intro k
    rcases isEmpty_or_nonempty (B k) with hemp | hne
    · obtain ⟨a, ha⟩ := T.exists_at (D.x k)
      obtain ⟨a', ha', hne⟩ := hT.exists_other ha
      obtain ⟨b, hb, hb2⟩ := htype k a ha
      obtain ⟨b', hb', hb2'⟩ := htype k a' ha'
      have h1 : (a.2, b) ≠ (a'.2, b') := by
        intro h
        rw [Prod.mk.injEq] at h
        obtain ⟨h2, rfl⟩ := h
        rw [← h2] at hb2'
        have h3 : (a'.1 * a.1⁻¹) • D.x k = D.x k := by
          rw [mul_smul, inv_smul_eq_iff.2 hb2.symm, hb2']
        have h4 : (⟨a'.1 * a.1⁻¹, h3⟩ : MulAction.stabilizer (FreeGroup (Fin n)) (D.x k)) = 1 :=
          (e k).injective (Subsingleton.elim _ _)
        have h5 := mul_inv_eq_one.1 (congrArg Subtype.val h4)
        exact hne (Prod.ext h5 h2.symm)
      have h2 : ({(a.2, b), (a'.2, b')} : Finset (J × Bool)).card ≤ deg k := by
        refine Finset.card_le_card ?_
        intro τ hτ
        rcases Finset.mem_insert.1 hτ with rfl | hτ
        · simpa using hb
        · rw [Finset.mem_singleton.1 hτ]; simpa using hb'
      rw [Finset.card_pair h1] at h2
      omega
    · have := hdeg1 k
      have := Fintype.card_pos_iff.2 hne
      omega
  -- the orbit of `v`
  obtain ⟨g, k₀, rfl⟩ := D.x_surj v
  have hk : k = Fintype.card (B k₀) := by
    have h1 := (MulAction.stabilizerEquivStabilizerOfOrbitRel
      (G := FreeGroup (Fin n)) (a := g • D.x k₀) (b := D.x k₀) ⟨g, rfl⟩)
    have h2 := Equiv.ofFreeGroupEquiv ((i.symm.trans h1).trans (e k₀))
    simpa using Fintype.card_congr h2
  have h3 : 2 * Fintype.card K ≤ ∑ k, (deg k + Fintype.card (B k)) := by
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hdeg2 k
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    omega
  have h4 : 2 * (Fintype.card K - 1) ≤
      ∑ k ∈ Finset.univ.erase k₀, (deg k + Fintype.card (B k)) := by
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ.erase k₀) => hdeg2 k
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      smul_eq_mul] at this
    omega
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k₀)] at h3
  have h5 := Finset.sum_erase_add Finset.univ (fun k => deg k + Fintype.card (B k))
    (Finset.mem_univ k₀)
  have h5' : ∑ k, (deg k + Fintype.card (B k)) = Fintype.card J * 2 + ∑ k, Fintype.card (B k) := by
    rw [Finset.sum_add_distrib, hsum]
  have h6 : Fintype.card (B k₀) ≤ ∑ k, Fintype.card (B k) :=
    Finset.single_le_sum (f := fun k => Fintype.card (B k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ k₀)
  have h7 := hdeg1 k₀
  have h8 : 0 < Fintype.card K := Fintype.card_pos_iff.2 ⟨k₀⟩
  omega

end Orbits

end MetaMathlibExt.FreeSplitting.Internal
