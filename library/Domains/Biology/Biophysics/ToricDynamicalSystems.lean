/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.ToricIdeal
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Logic.Function.Iterate
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Height
public import Domains.Biology.Biophysics.ToricDynamicalSystemsModuliIdealEqToricIdeal

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# Codimension of the moduli ideal

`height_toricIdeal_cayley` identifies the height of the Cayley toric ideal with the
deficiency of the mass-action graph, as in Craciun–Dickenstein–Shiu–Sturmfels,
*Toric dynamical systems*, Theorem 9 (second part).
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.ToricDynamicalSystemsWanted

open MvPolynomial

namespace MassActionGraph

variable {V Sp : Type*} (G : MassActionGraph V Sp)

/-- For a finite vertex set `V` (`[Fintype V]`), the deficiency `δ = n - σ - l`: the number of
nodes `|V|`, minus the `ℚ`-dimension of the span of the edge vectors `y_j - y_i`, minus the number
of connected components. -/
noncomputable def deficiency [Fintype V] : ℤ :=
  (Fintype.card V : ℤ) -
    Module.finrank ℚ (Submodule.span ℚ
      ((fun e : V × V => fun s => (G.Y e.2 s : ℚ) - G.Y e.1 s) '' G.E)) -
    Nat.card G.undirected.ConnectedComponent

end MassActionGraph

open MassActionGraph MathlibExt.RingTheory.ToricIdeal

private def rationalColumn {d : Type*} (a : d →₀ ℕ) : d → ℚ :=
  fun j => (a j : ℚ)

private noncomputable def edgeSpan {V Sp : Type*} (G : MassActionGraph V Sp) :
    Submodule ℚ (Sp → ℚ) :=
  Submodule.span ℚ ((fun e : V × V => fun s => (G.Y e.2 s : ℚ) - G.Y e.1 s) '' G.E)

private theorem complex_sub_mem_edgeSpan {V Sp : Type*} (G : MassActionGraph V Sp)
    {i j : V} (h : Relation.ReflTransGen (fun a b => (a, b) ∈ G.E) i j) :
    (fun s => (G.Y j s : ℚ) - G.Y i s) ∈ edgeSpan G := by
  induction h with
  | refl =>
    simp only [sub_self]
    exact (edgeSpan G).zero_mem
  | @tail j k _ hjk ih =>
    have hstep : (fun s => (G.Y k s : ℚ) - G.Y j s) ∈ edgeSpan G :=
      Submodule.subset_span ⟨(j, k), hjk, rfl⟩
    have heq : (fun s => (G.Y k s : ℚ) - G.Y i s) =
        (fun s => (G.Y k s : ℚ) - G.Y j s) + (fun s => (G.Y j s : ℚ) - G.Y i s) := by
      ext s
      exact (sub_add_sub_cancel _ _ _).symm
    rw [heq]
    exact add_mem hstep ih

private theorem cayley_inl {V Sp : Type*} [Fintype Sp] (G : MassActionGraph V Sp)
    (v : V) (s : Sp) : rationalColumn (G.cayley v) (Sum.inl s) = G.Y v s := by
  classical
  simp [rationalColumn, MassActionGraph.cayley,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective]

private theorem cayley_inr {V Sp : Type*} [Fintype Sp] (G : MassActionGraph V Sp)
    (v : V) (c : G.undirected.ConnectedComponent) [DecidableEq G.undirected.ConnectedComponent] :
    rationalColumn (G.cayley v) (Sum.inr c) =
      Pi.single (M := fun _ => ℚ) (G.undirected.connectedComponentMk v) 1 c := by
  have hz : ((Finsupp.equivFunOnFinite.symm (G.Y v)).mapDomain Sum.inl)
      (Sum.inr c : Sp ⊕ G.undirected.ConnectedComponent) = 0 :=
    Finsupp.mapDomain_of_notMem_range _ _
      (fun ⟨_, he⟩ => Sum.inl_ne_inr he)
  simp only [rationalColumn, MassActionGraph.cayley, Finsupp.add_apply, hz, zero_add]
  by_cases h : c = G.undirected.connectedComponentMk v
  · rw [h, Finsupp.single_eq_same, Pi.single_eq_same]
    exact Nat.cast_one
  · rw [Finsupp.single_eq_of_ne (Sum.inr_injective.ne h), Pi.single_eq_of_ne h,
      Nat.cast_zero]

/-- Projection onto the component coordinates has kernel identified with the edge span. -/
private theorem finrank_cayley {V Sp : Type*} [Finite V] [Fintype Sp]
    (G : MassActionGraph V Sp) (hG : G.ComponentsStronglyConnected) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (rationalColumn ∘ G.cayley))) =
      Module.finrank ℚ (edgeSpan G) + Nat.card G.undirected.ConnectedComponent := by
  classical
  let C := G.undirected.ConnectedComponent
  let mk : V → C := G.undirected.connectedComponentMk
  let _ : Fintype C := Fintype.ofFinite C
  let rep : C → V := fun c => (Quot.exists_rep c).choose
  have hrep (c : C) : mk (rep c) = c := (Quot.exists_rep c).choose_spec
  let S := Submodule.span ℚ (Set.range (rationalColumn ∘ G.cayley))
  let p : S →ₗ[ℚ] (C → ℚ) := (LinearMap.funLeft ℚ ℚ Sum.inr).comp S.subtype
  have hp (w : S) : p w = w.val ∘ Sum.inr := rfl
  have hcol (v : V) : rationalColumn (G.cayley v) ∈ S :=
    Submodule.subset_span (Set.mem_range_self v)
  have hsurj : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℚ C).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    refine ⟨⟨_, hcol (rep c)⟩, ?_⟩
    funext k
    rw [hp]
    change rationalColumn (G.cayley (rep c)) (Sum.inr k) = (Pi.basisFun ℚ C) c k
    rw [cayley_inr]
    change Pi.single (mk (rep c)) (M := fun _ : C => ℚ) 1 k = _
    rw [hrep, Pi.basisFun_apply]
  let q : ((Sp ⊕ C) → ℚ) →ₗ[ℚ] (Sp → ℚ) :=
    LinearMap.funLeft ℚ ℚ Sum.inl -
      (Fintype.linearCombination ℚ (fun c s => (G.Y (rep c) s : ℚ))).comp
        (LinearMap.funLeft ℚ ℚ Sum.inr)
  have hq (w : S) : q w.val ∈ edgeSpan G := by
    suffices S ≤ (edgeSpan G).comap q from this w.property
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    have hc : (rationalColumn (G.cayley v) ∘ Sum.inr) = Pi.single (mk v) 1 :=
      funext fun c => cayley_inr G v c
    change (rationalColumn (G.cayley v) ∘ Sum.inl) -
        Fintype.linearCombination ℚ (fun c s => (G.Y (rep c) s : ℚ))
          (rationalColumn (G.cayley v) ∘ Sum.inr) ∈ edgeSpan G
    rw [hc, Fintype.linearCombination_apply_single, one_smul]
    have hl : G.Linked (rep (mk v)) v :=
      SimpleGraph.ConnectedComponent.exact (hrep (mk v))
    simpa only [Pi.sub_def, Function.comp_apply, cayley_inl] using
      complex_sub_mem_edgeSpan G (hG _ _ hl)
  let f : LinearMap.ker p →ₗ[ℚ] (Sp → ℚ) :=
    (LinearMap.funLeft ℚ ℚ Sum.inl).comp (S.subtype.comp (LinearMap.ker p).subtype)
  have hf (w : LinearMap.ker p) : f w = w.val.val ∘ Sum.inl := rfl
  have hw (w : LinearMap.ker p) : w.val.val ∘ Sum.inr = 0 :=
    LinearMap.mem_ker.mp w.property
  have hfinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    funext j
    cases j with
    | inl s => exact congrFun hxy s
    | inr c => exact (congrFun (hw x) c).trans (congrFun (hw y) c).symm
  have hfrange : LinearMap.range f = edgeSpan G := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have h := hq w.val
      change (w.val.val ∘ Sum.inl) -
        Fintype.linearCombination ℚ (fun c s => (G.Y (rep c) s : ℚ))
          (w.val.val ∘ Sum.inr) ∈ edgeSpan G at h
      rwa [hw, map_zero, sub_zero, ← hf] at h
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i, j⟩, hij, rfl⟩
      let w : S := ⟨_, sub_mem (hcol j) (hcol i)⟩
      have hcomp : mk i = mk j := by
        apply SimpleGraph.ConnectedComponent.sound
        apply SimpleGraph.Adj.reachable
        exact ⟨fun h => G.irrefl i (h ▸ hij), Or.inl hij⟩
      have hwker : w ∈ LinearMap.ker p := by
        rw [LinearMap.mem_ker, hp]
        funext c
        change rationalColumn (G.cayley j) (Sum.inr c) -
          rationalColumn (G.cayley i) (Sum.inr c) = 0
        rw [cayley_inr, cayley_inr]
        change Pi.single (mk j) (M := fun _ : C => ℚ) 1 c -
          Pi.single (mk i) (M := fun _ : C => ℚ) 1 c = 0
        rw [hcomp, sub_self]
      refine ⟨⟨w, hwker⟩, ?_⟩
      ext s
      simp [hf, w, cayley_inl]
  have hr := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
    ← LinearMap.finrank_range_of_inj hfinj, hfrange] at hr
  rw [Nat.card_eq_fintype_card, add_comm]
  exact hr.symm

section ToricHeight

variable {ι d : Type*} (T : ι → d →₀ ℕ)

private theorem statistic_apply_sum [Fintype ι] (a : ι →₀ ℕ) (j : d) :
    statistic T a j = ∑ i, a i * T i j := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, nsmul_eq_mul]
  exact Finsupp.sum_fintype a _ (fun _ => zero_mul _)

private theorem statistic_apply_rat [Fintype ι] (a : ι →₀ ℕ) (j : d) :
    (statistic T a j : ℚ) = ∑ i, (a i : ℚ) * rationalColumn (T i) j := by
  rw [statistic_apply_sum]
  push_cast
  rfl

private theorem injective_toricMap [Finite ι]
    (h : LinearIndependent ℚ (rationalColumn ∘ T)) : Function.Injective (toricMap ℚ T) := by
  classical
  let _ := Fintype.ofFinite ι
  have hs : Function.Injective (statistic T) := by
    intro a b hab
    have hc : (fun i => (a i : ℚ)) = (fun i => (b i : ℚ)) := by
      apply h.fintypeLinearCombination_injective
      funext j
      simpa only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Function.comp_apply, ← statistic_apply_rat] using
        congrArg (fun u : d →₀ ℕ => (u j : ℚ)) hab
    ext i
    exact_mod_cast congrFun hc i
  have heq (p : MvPolynomial ι ℚ) :
      toricMap ℚ T p = AddMonoidAlgebra.mapDomain (statistic T) p := by
    induction p using MvPolynomial.induction_on' with
    | monomial a c =>
      rw [toricMap_monomial]
      exact AddMonoidAlgebra.mapDomain_single.symm
    | add p q hp hq =>
      rw [map_add, AddMonoidAlgebra.mapDomain_add, hp, hq]
  intro p q hpq
  exact AddMonoidAlgebra.mapDomain_injective hs ((heq p).symm.trans (hpq.trans (heq q)))

private theorem toricIdeal_isPrime : (toricIdeal ℚ T).IsPrime :=
  RingHom.ker_isPrime _

/-- Keep an independent variable in the target for every column outside the chosen set. -/
private noncomputable def partialColumns (s : Finset ι) (i : ι) : (d ⊕ ι) →₀ ℕ := by
  classical
  exact (T i).mapDomain Sum.inl + if i ∈ s then 0 else Finsupp.single (Sum.inr i) 1

private theorem statistic_partialColumns [Finite ι] (s : Finset ι) (a b : ι →₀ ℕ) :
    statistic (partialColumns T s) a = statistic (partialColumns T s) b ↔
      statistic T a = statistic T b ∧ ∀ i ∉ s, a i = b i := by
  classical
  let _ := Fintype.ofFinite ι
  have hl (u : ι →₀ ℕ) (j : d) :
      statistic (partialColumns T s) u (Sum.inl j) = statistic T u j := by
    simp only [statistic_apply_sum, partialColumns, Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    congr 1
    funext i
    by_cases hi : i ∈ s <;> simp [hi]
  have hr (u : ι →₀ ℕ) (j : ι) :
      statistic (partialColumns T s) u (Sum.inr j) = if j ∈ s then 0 else u j := by
    have hz (i : ι) : ((T i).mapDomain Sum.inl) (Sum.inr j : d ⊕ ι) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _
        (fun ⟨_, he⟩ => Sum.inl_ne_inr he)
    rw [statistic_apply_sum]
    simp only [partialColumns, Finsupp.add_apply, hz, zero_add]
    rw [Finset.sum_eq_single j]
    · by_cases hj : j ∈ s <;> simp [hj]
    · intro i _ hi
      by_cases hs : i ∈ s <;> simp [hs, Finsupp.single_eq_of_ne (Sum.inr_injective.ne hi.symm)]
    · simp
  constructor
  · intro h
    refine ⟨Finsupp.ext fun j => ?_, fun j hj => ?_⟩
    · simpa only [hl] using congrArg (fun u : (d ⊕ ι) →₀ ℕ => u (Sum.inl j)) h
    · simpa only [hr, hj, ite_false] using congrArg (fun u : (d ⊕ ι) →₀ ℕ => u (Sum.inr j)) h
  · rintro ⟨h, he⟩
    ext j
    cases j with
    | inl j => simp only [hl, h]
    | inr j =>
      by_cases hj : j ∈ s
      · simp [hr, hj]
      · simp [hr, hj, he j hj]

private theorem partialIdeal_mono [Finite ι] {s t : Finset ι} (hst : s ⊆ t) :
    toricIdeal ℚ (partialColumns T s) ≤ toricIdeal ℚ (partialColumns T t) := by
  rw [toricIdeal_eq_span_binomials, Ideal.span_le]
  rintro _ ⟨a, b, hab, rfl⟩
  rw [toricIdeal_eq_span_binomials]
  apply Ideal.subset_span
  obtain ⟨h, he⟩ := (statistic_partialColumns T s a b).mp hab
  exact ⟨a, b, (statistic_partialColumns T t a b).mpr
    ⟨h, fun i hi => he i (fun hmem => hi (hst hmem))⟩, rfl⟩

private theorem partialIdeal_univ [Fintype ι] :
    toricIdeal ℚ (partialColumns T Finset.univ) = toricIdeal ℚ T := by
  rw [toricIdeal_eq_span_binomials, toricIdeal_eq_span_binomials]
  congr 1
  ext p
  simp only [binomials, Set.mem_ofPred_eq, statistic_partialColumns, Finset.mem_univ,
    not_true_eq_false, false_implies, implies_true, and_true]

/-- Clear a common denominator and split the integer coefficients into two natural exponents. -/
private theorem exponent_difference [Finite ι] (w : ι → ℚ) :
    ∃ a b : ι →₀ ℕ, ∃ N : ℕ, N ≠ 0 ∧
      ∀ i, (a i : ℚ) - (b i : ℚ) = (N : ℚ) * w i := by
  let _ := Fintype.ofFinite ι
  let A : Matrix ι Unit ℚ := fun i _ => w i
  let z (i : ι) : ℤ := A.num i ()
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => (z i).toNat),
    Finsupp.equivFunOnFinite.symm (fun i => (-z i).toNat), A.den, A.den_ne_zero, ?_⟩
  intro i
  have hz : (z i : ℚ) = A.den * w i := by
    have h := A.num_div_den i ()
    change (z i : ℚ) / (A.den : ℚ) = w i at h
    rw [mul_comm, ← div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)]
    exact h
  have hsplit : ((z i).toNat : ℤ) - ((-z i).toNat : ℤ) = z i := by omega
  simpa only [Finsupp.equivFunOnFinite_symm_apply_apply] using
    (show ((z i).toNat : ℚ) - ((-z i).toNat : ℚ) = A.den * w i from
      (by exact_mod_cast hsplit : ((z i).toNat : ℚ) - ((-z i).toNat : ℚ) = z i).trans hz)

private theorem partialIdeal_lt_insert [Finite ι] [DecidableEq ι] (s : Finset ι)
    {j : ι} (hj : j ∉ s) (hspan : rationalColumn (T j) ∈
      Submodule.span ℚ (Set.range (fun i : s => rationalColumn (T i)))) :
    toricIdeal ℚ (partialColumns T s) < toricIdeal ℚ (partialColumns T (insert j s)) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  let e : s ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let w : ι →₀ ℚ := Finsupp.single j 1 - c.embDomain e
  have hw : Finsupp.linearCombination ℚ (rationalColumn ∘ T) w = 0 := by
    change Finsupp.linearCombination ℚ (rationalColumn ∘ T)
      (Finsupp.single j 1 - c.embDomain e) = 0
    rw [map_sub, Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_embDomain]
    exact sub_eq_zero.mpr hc.symm
  obtain ⟨a, b, N, hN, hab⟩ := exponent_difference w
  have he (i : ι) (hi : i ∉ s) :
      w i = (Finsupp.single j (1 : ℚ)) i := by
    have hni : i ∉ Set.range e := by simpa [e] using hi
    simp [w, Finsupp.embDomain_of_notMem_range e c i hni]
  have habT : statistic T a = statistic T b := by
    ext k
    apply Nat.cast_injective (R := ℚ)
    rw [statistic_apply_rat, statistic_apply_rat, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul, hab, mul_assoc, ← Finset.mul_sum]
    have hk := congrArg (fun v : d → ℚ => v k) hw
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_fintype w (fun (i : ι) (r : ℚ) => r • (rationalColumn ∘ T) i)
        (fun _ => zero_smul _ _)] at hk
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Pi.zero_apply] at hk
    rw [hk, mul_zero]
  let p := MvPolynomial.monomial a (1 : ℚ) - MvPolynomial.monomial b 1
  have hp : p ∈ toricIdeal ℚ (partialColumns T (insert j s)) := by
    rw [toricIdeal_eq_span_binomials]
    apply Ideal.subset_span
    refine ⟨a, b, (statistic_partialColumns T _ a b).mpr ⟨habT, ?_⟩, rfl⟩
    intro i hi
    simp only [Finset.mem_insert, not_or] at hi
    have h := hab i
    rw [he i hi.2, Finsupp.single_eq_of_ne hi.1, mul_zero, sub_eq_zero] at h
    exact_mod_cast h
  have hnp : p ∉ toricIdeal ℚ (partialColumns T s) := by
    intro h
    change toricMap ℚ (partialColumns T s) p = 0 at h
    simp only [p, map_sub, toricMap_monomial, sub_eq_zero,
      monomial_left_inj (one_ne_zero : (1 : ℚ) ≠ 0)] at h
    have hj' := ((statistic_partialColumns T s a b).mp h).2 j hj
    have h' := hab j
    rw [he j hj, Finsupp.single_eq_same, mul_one, hj', sub_self] at h'
    exact hN (Nat.cast_eq_zero.mp h'.symm)
  exact lt_of_le_not_ge (partialIdeal_mono T (Finset.subset_insert j s))
    (fun h => hnp (h hp))

/-- Removing the extra coordinates of dependent columns one by one gives a chain of primes. -/
private theorem height_lower [Fintype ι] {s : Finset ι}
    (hspan : ∀ j, rationalColumn (T j) ∈
      Submodule.span ℚ (Set.range (fun i : s => rationalColumn (T i)))) :
    ((Fintype.card ι - s.card : ℕ) : ℕ∞) ≤ (toricIdeal ℚ T).height := by
  classical
  have hstep (t : Finset ι) (hd : Disjoint s t) :
      (t.card : ℕ∞) ≤ (toricIdeal ℚ (partialColumns T (s ∪ t))).height := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      rw [Finset.disjoint_insert_right] at hd
      have hj' : j ∉ s ∪ t := by simp [hd.1, hj]
      have hlt := partialIdeal_lt_insert T (s ∪ t) hj'
        (Submodule.span_mono (by
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨i, Finset.mem_union_left _ i.property⟩, rfl⟩) (hspan j))
      have := toricIdeal_isPrime (partialColumns T (s ∪ t))
      have := toricIdeal_isPrime (partialColumns T (insert j (s ∪ t)))
      simpa only [Finset.card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
        Finset.insert_union, Finset.union_comm s] using
        (add_le_add_left (ih hd.2) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  simpa only [Finset.card_compl, Finset.union_compl, partialIdeal_univ] using
    hstep sᶜ disjoint_compl_right

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Localizing at the nonzero polynomials in the independent variables preserves height. -/
private theorem height_upper [Fintype ι] {s : Finset ι}
    (hli : LinearIndependent ℚ (fun i : s => rationalColumn (T i))) :
    (toricIdeal ℚ T).height ≤ ((Fintype.card ι - s.card : ℕ) : ℕ∞) := by
  classical
  let U := {i : ι // i ∉ s}
  let _ : Fintype U := Fintype.ofFinite U
  let A := MvPolynomial s ℚ
  let R := MvPolynomial U A
  let L := MvPolynomial U (FractionRing A)
  let evars : U ⊕ s ≃ ι :=
    (Equiv.sumComm U s).trans (Equiv.sumCompl (fun i : ι => i ∈ s))
  let e : R ≃ₐ[ℚ] MvPolynomial ι ℚ :=
    (sumAlgEquiv ℚ U s).symm.trans (renameEquiv ℚ evars)
  let g : R →ₐ[ℚ] MvPolynomial d ℚ := (toricMap ℚ T).comp e.toAlgHom
  let Q : Ideal R := RingHom.ker g
  have hQ : Q.IsPrime := RingHom.ker_isPrime _
  have hheight : Q.height = (toricIdeal ℚ T).height :=
    e.toRingEquiv.height_comap (toricIdeal ℚ T)
  have heq : g.comp (IsScalarTower.toAlgHom ℚ A R) = toricMap ℚ (fun i : s => T i) := by
    apply MvPolynomial.algHom_ext
    intro i
    change toricMap ℚ T (e (C (X i))) = toricMap ℚ (fun j : s => T j) (X i)
    change toricMap ℚ T (renameEquiv ℚ evars ((sumAlgEquiv ℚ U s).symm (C (X i)))) = _
    rw [sumAlgEquiv_symm_C_X, renameEquiv_apply, rename_X]
    have hi : evars (Sum.inr i) = i := rfl
    rw [hi]
    simp only [toricMap, aeval_X]
  let M : Submonoid R := (nonZeroDivisors A).map C
  let _ : IsLocalization M L := MvPolynomial.isLocalization _ _
  have hdisj : Disjoint (M : Set R) (Q : Set R) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hzero
    have h' : (g.comp (IsScalarTower.toAlgHom ℚ A R)) a = 0 := hzero
    rw [heq, ← map_zero (toricMap ℚ (fun i : s => T i))] at h'
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha)
      (injective_toricMap (fun i : s => T i) hli h')
  let Q' := Q.map (algebraMap R L)
  have hQ' : Q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M L Q hQ hdisj
  have hloc : Q'.height = Q.height := IsLocalization.height_map_of_disjoint M Q hdisj
  have hdim : ringKrullDim L = (((Fintype.card ι - s.card : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    change ringKrullDim (MvPolynomial U (FractionRing A)) = _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
      ENat.card_eq_coe_fintype_card]
    have hcard : Fintype.card U = Fintype.card ι - s.card := by
      rw [Fintype.card_subtype_compl (fun i : ι => i ∈ s), Fintype.card_coe]
    rw [hcard]
  apply WithBot.coe_le_coe.mp
  rw [← hheight, ← hloc, ← hdim]
  exact Q'.height_le_ringKrullDim_of_isPrime

private theorem height_toricIdeal_eq [Fintype ι] :
    (toricIdeal ℚ T).height = ((Fintype.card ι -
      Module.finrank ℚ (Submodule.span ℚ (Set.range (rationalColumn ∘ T))) : ℕ) : ℕ∞) ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range (rationalColumn ∘ T))) ≤ Fintype.card ι := by
  classical
  let v := rationalColumn ∘ T
  obtain ⟨t, -, -, ht, hli⟩ := exists_linearIndepOn_extension
    (linearIndependent_empty_type : LinearIndepOn ℚ v (∅ : Set ι))
    (Set.empty_subset (Set.univ : Set ι))
  let s := t.toFinset
  have ht' : (s : Set ι) = t := Set.coe_toFinset t
  have hli' : LinearIndependent ℚ (fun i : s => rationalColumn (T i)) := by
    change LinearIndepOn ℚ v (s : Set ι)
    rwa [ht']
  have heq : Submodule.span ℚ (Set.range (fun i : s => rationalColumn (T i))) =
      Submodule.span ℚ (Set.range v) := by
    change Submodule.span ℚ (Set.range (v ∘ ((↑) : s → ι))) = _
    rw [Set.range_comp, Subtype.range_coe, ht', ← Set.image_univ]
    exact le_antisymm (Submodule.span_mono (Set.image_mono (Set.subset_univ _)))
      (Submodule.span_le.mpr ht)
  have hcard := finrank_span_eq_card hli'
  rw [heq, Fintype.card_coe] at hcard
  rw [hcard]
  have hspan (j : ι) : rationalColumn (T j) ∈
      Submodule.span ℚ (Set.range (fun i : s => rationalColumn (T i))) := by
    rw [heq]
    exact Submodule.subset_span (Set.mem_range_self j)
  exact ⟨le_antisymm (height_upper T hli') (height_lower T hspan), s.card_le_univ⟩

end ToricHeight

/-- **Codimension of the moduli ideal** (Craciun–Dickenstein–Shiu–Sturmfels 2009, Theorem 9,
second part). For a mass-action graph whose connected components are strongly connected, with
finitely many nodes (`[Fintype V]`) and species (`[Fintype Sp]`), the codimension (height) of the
toric ideal of the Cayley matrix in `ℚ[K_1, …, K_n]` equals the deficiency `δ`.

Source: G. Craciun, A. Dickenstein, A. Shiu, B. Sturmfels, J. Symbolic Comput. 44 (2009)
1551–1565, Theorem 9. -/
public theorem height_toricIdeal_cayley {V Sp : Type*} [Fintype V] [Fintype Sp]
    (G : MassActionGraph V Sp) (hG : G.ComponentsStronglyConnected) :
    ((toricIdeal ℚ G.cayley).height : ℕ∞) = (G.deficiency.toNat : ℕ∞) ∧ 0 ≤ G.deficiency
    := by
  obtain ⟨hh, hle⟩ := height_toricIdeal_eq G.cayley
  rw [finrank_cayley G hG] at hh hle
  change _ = (((Fintype.card V : ℤ) - Module.finrank ℚ (edgeSpan G) -
    Nat.card G.undirected.ConnectedComponent).toNat : ℕ∞) ∧
    0 ≤ (Fintype.card V : ℤ) - Module.finrank ℚ (edgeSpan G) -
      Nat.card G.undirected.ConnectedComponent
  rw [hh]
  constructor
  · congr 1
    omega
  · omega

end WantedExt.Biology.Biophysics.ToricDynamicalSystemsWanted
