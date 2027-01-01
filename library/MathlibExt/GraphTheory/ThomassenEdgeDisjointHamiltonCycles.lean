/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Edge-disjoint Hamilton cycles in highly connected tournaments (Open Problem Garden 47031)

Open Problem Garden, Edge-disjoint Hamilton cycles in highly strongly connected tournaments (C.
Thomassen): for every `k ≥ 2` there is an integer `f(k)` such that every strongly `f(k)`-connected
tournament has `k` edge-disjoint Hamilton cycles.
-/

module

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
public import MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCycles.Assembly
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.CompletePartialOrder
public import MathlibExt.Combinatorics.Digraph.TransitiveSubtournament
public import MathlibExt.GraphTheory.TournamentStrongConnectivityShared

@[expose] public section

namespace MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCyclesOpenGardenProblem47031Wanted

/-!
Source: Open Problem Garden, Edge-disjoint Hamilton cycles in highly strongly connected tournaments
(node 47031; C. Thomassen), http://www.openproblemgarden.org/op/edge_disjoint_hamilton_cycles.
UnsolvedMath record UM-00003278 (`OPG-47031`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A tournament on `Fin n` is an arc relation as in `IsTournament` (irreflexive, exactly one arc
between distinct vertices). Strongly `k`-connected means more than `k` vertices and strongly
connected after deleting any fewer than `k` vertices (Kühn-Lapinskas-Osthus-Patel, Section 2). A
Hamilton cycle is a cyclic ordering `c` of all vertices with arcs `c i → c (i + 1)`; edge-disjoint
means no common arc. The target is stated for every `k`: `k = 0` is vacuous and `k = 1` is Camion's
theorem (`f(1) = 1`, Kühn-Lapinskas-Osthus-Patel, abstract).
-/

open MathlibExt.Combinatorics.TransitiveSubtournamentLogErdosProblem1216Wanted
open MathlibExt.GraphTheory.TournamentStrongConnectivityShared

/-- The cyclic ordering `c` of the vertices of `Fin n` is a Hamilton cycle of the arc relation `T`:
`c i → c (i + 1)` is an arc for every `i`, indices taken modulo `n`. -/
def IsHamiltonCycle {n : ℕ} (T : Fin n → Fin n → Prop) (c : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, T (c i) (c (finRotate n i))

/-- The arcs `c i → c (i + 1)` (indices modulo `n`) of the cyclic ordering `c`. -/
def cycleArcs {n : ℕ} (c : Equiv.Perm (Fin n)) : Set (Fin n × Fin n) :=
  Set.range fun i => (c i, c (finRotate n i))

/-- Thomassen's conjecture: for every `k` there is `f(k)` such that every strongly
`f(k)`-connected tournament has `k` edge-disjoint Hamilton cycles. -/
def thomassenHamiltonCycles : Prop :=
  ∀ k : ℕ, ∃ f : ℕ, ∀ (n : ℕ) (T : Fin n → Fin n → Prop), IsTournament T →
    IsStronglyKConnectedOn T Finset.univ f →
      ∃ c : Fin k → Equiv.Perm (Fin n), (∀ j, IsHamiltonCycle T (c j)) ∧
        ∀ j j', j ≠ j' → Disjoint (cycleArcs (c j)) (cycleArcs (c j'))

/-!
The proof below derives the existential statement. It does not give the sharper
quantitative bound in the source credit. We reserve one family of paths per round
before choosing any cycles. While constructing a cycle we avoid all earlier cycles
and all still unused reservations. Thus the connectivity hypothesis is used on the
original tournament, not after deleting a Hamilton cycle.
-/

open MathlibExt.GraphTheory.TournamentPaths

variable {n k r d H : ℕ} {T : Fin n → Fin n → Prop}

private theorem cyclic_order {R : Fin n → Fin n → Prop} {l : List (Fin n)}
    (h : CyclicChain R l) (hn : l.Nodup) (hm : ∀ v, v ∈ l) :
    ∃ c : Equiv.Perm (Fin n), IsHamiltonCycle R c := by
  have hl : l.length = n := by
    have e : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr
      (fun v => List.mem_toFinset.mpr (hm v))
    rw [← List.toFinset_card_of_nodup hn, e, Finset.card_fin]
  have bij := (Fintype.bijective_iff_injective_and_card l.get).mpr
    ⟨List.nodup_iff_injective_get.mp hn, by simp [hl]⟩
  have cyc : ∀ i, R (l.get i) (l.get (finRotate l.length i)) := by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil h.1
    have path := h.2.1.append (List.IsChain.singleton a) h.2.2
    rintro ⟨i, hi⟩
    have step := List.isChain_iff_getElem.mp path i (by simp; omega)
    rw [List.getElem_append_left hi] at step
    by_cases hlt : i < t.length
    · rw [List.getElem_append_left (by simp; omega)] at step
      simpa only [List.length_cons, finRotate_of_lt hlt, List.get_eq_getElem] using step
    · have heq : i = t.length := by simp only [List.length_cons] at hi; omega
      subst i
      rw [List.getElem_append_right (by simp)] at step
      simpa only [List.length_cons, Nat.sub_self, List.getElem_cons_zero, finRotate_last',
        List.get_eq_getElem] using step
  have aux (m : ℕ) (he : l.length = m) :
      ∃ c : Fin m ≃ Fin n, ∀ i, R (c i) (c (finRotate m i)) := by
    subst m
    exact ⟨Equiv.ofBijective _ bij, cyc⟩
  exact aux n hl

private theorem cycle_incidence (c : Equiv.Perm (Fin n)) :
    Sparse (fun u v => (u, v) ∈ cycleArcs c) 8 := by
  intro x
  let f := finRotate n
  refine ⟨{c (f (c.symm x)), c (f.symm (c.symm x))}, ?_, ?_⟩
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · rintro y (⟨i, e⟩ | ⟨i, e⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact Finset.mem_insert.mpr (Or.inl (by rw [c.symm_apply_apply]))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
        (by rw [c.symm_apply_apply, f.symm_apply_apply])))

private theorem budget (k D : ℕ) :
    ∃ r d H : ℕ, 0 < r ∧ 0 < d ∧ d ≤ H ∧ 2 * r ≤ H ∧ k * (2 * r) * (d + 1) ≤ H ∧
      k * r ≤ H ∧ 32 * (k * r) ≤ 2 ^ d ∧ 4 * (D + 1) + 4 * (D * (d + 1)) + D + 1 < r := by
  let d := 1000 * (k + 1) * (D + 1)
  let r := 10 * (D + 1) * (d + 1)
  let H := d + 2 * r + k * (2 * r) * (d + 1) + k * r
  have hd : 0 < d := by unfold d; positivity
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, d, H, hr, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold H; omega
  · unfold H; omega
  · unfold H; omega
  · unfold H; omega
  · apply le_trans _ (Nat.choose_succ_le_two_pow d 2)
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    have he : 640 * k * (D + 1) ≤ d := by unfold d; nlinarith
    unfold r
    nlinarith only [Nat.mul_le_mul_right (d + 1) he]
  · unfold r
    nlinarith

variable {A : Fans T k r d H} (B : Reservations A)

private def forbidden (c : Fin k → Equiv.Perm (Fin n)) (S : Finset (Fin k))
    (j : Fin k) (x y : Fin n) : Prop :=
  ∃ i, (i ∈ S ∧ (x, y) ∈ cycleArcs (c i)) ∨ (i ∉ S ∧ i ≠ j ∧ B.needs i x y)

private theorem incidence (c : Fin k → Equiv.Perm (Fin n)) (S : Finset (Fin k)) (j : Fin k) :
    Sparse (forbidden B c S j) (k * 8) := by
  intro x
  let G (i : Fin k) (u v : Fin n) := (i ∈ S ∧ (u, v) ∈ cycleArcs (c i)) ∨
    (i ∉ S ∧ i ≠ j ∧ B.needs i u v)
  have small (i) : Sparse (G i) 8 := by
    by_cases hi : i ∈ S
    · simpa [G, hi] using cycle_incidence (c i)
    · intro u
      obtain ⟨N, hN, he⟩ := B.sparse_needs i u
      refine ⟨N, hN, ?_⟩
      rintro v ((h | h) | (h | h))
      · exact (hi h.1).elim
      · exact he _ (Or.inl h.2.2)
      · exact (hi h.1).elim
      · exact he _ (Or.inr h.2.2)
  choose N hn he using fun i => small i x
  refine ⟨Finset.univ.biUnion N, ?_, ?_⟩
  · exact (Finset.card_biUnion_le_card_mul _ _ 8 (fun i _ => hn i)).trans (by simp)
  · rintro y (⟨i, h⟩ | ⟨i, h⟩)
    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he i _ (Or.inl h)⟩
    · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he i _ (Or.inr h)⟩

private theorem schedule (ht : IsTournament T) (hs : k * (2 * r) * (d + 1) ≤ H)
    (hr : 2 * r ≤ H) (hD : 4 * (k * 8 + 1) + 4 * (k * 8 * (d + 1)) + k * 8 + 1 < r)
    (S : Finset (Fin k)) :
    ∃ c : Fin k → Equiv.Perm (Fin n), (∀ i ∈ S, IsHamiltonCycle T (c i)) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (cycleArcs (c i)) (cycleArcs (c j))) ∧
      ∀ i ∈ S, ∀ j ∉ S, ∀ x y, (x, y) ∈ cycleArcs (c i) → ¬ B.needs j x y := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Equiv.refl _, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨c, hc, hd, keep⟩ := ih
    have save (x y) (h : B.needs j x y) : ¬ forbidden B c S j x y := by
      rintro ⟨i, ⟨hi, e⟩ | ⟨_, ne, e⟩⟩
      · exact keep i hi j hj x y e h
      · exact B.separate ne e h
    obtain ⟨l, h, hn, hm⟩ := B.round_cycle j ht (incidence B c S j) save hs hr hD
    obtain ⟨p, hp⟩ := cyclic_order h hn hm
    have avoid {x y} (he : (x, y) ∈ cycleArcs p) : ¬ forbidden B c S j x y := by
      obtain ⟨a, e⟩ := he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact (hp a).2
    have sep {i} (hi : i ∈ S) : Disjoint (cycleArcs p) (cycleArcs (c i)) := by
      apply Set.disjoint_left.mpr
      rintro ⟨x, y⟩ h h'
      exact avoid h ⟨i, Or.inl ⟨hi, h'⟩⟩
    have ne {i} (hi : i ∈ S) : i ≠ j := fun e => hj (e ▸ hi)
    refine ⟨Function.update c j p, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Function.update_self]
        exact fun a => (hp a).1
      · rw [Function.update_of_ne (ne hi)]
        exact hc _ hi
    · intro i hi i' hi' hii'
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · rw [Function.update_self, Function.update_of_ne hii'.symm]
        exact sep ((Finset.mem_insert.mp hi').resolve_left hii'.symm)
      rw [Function.update_of_ne (ne hiS)]
      rcases Finset.mem_insert.mp hi' with rfl | hi'S
      · rw [Function.update_self]
        exact (sep hiS).symm
      · rw [Function.update_of_ne (ne hi'S)]
        exact hd _ hiS _ hi'S hii'
    · intro i hi b hb x y
      have hbS : b ∉ S := fun e => hb (Finset.mem_insert_of_mem e)
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Function.update_self]
        exact fun he h => avoid he ⟨b, Or.inr ⟨hbS,
          fun e => hb (Finset.mem_insert.mpr (Or.inl e)), h⟩⟩
      · rw [Function.update_of_ne (ne hi)]
        exact keep _ hi _ hbS x y

/--
Resolved true: Kühn, Lapinskas, Osthus and Patel proved Thomassen's conjecture with `f(k) = O(k²
log² k)`: every strongly `C k² log² k`-connected tournament has `k` edge-disjoint Hamilton cycles
(for `k = 1` this is Camion's theorem). Source: Open Problem Garden, Edge-disjoint Hamilton cycles
in highly strongly connected tournaments (node 47031; C. Thomassen),
http://www.openproblemgarden.org/op/edge_disjoint_hamilton_cycles; resolution: D. Kühn, J.
Lapinskas, D. Osthus and V. Patel, Proof of a conjecture of Thomassen on Hamilton cycles in highly
connected tournaments, Proc. Lond. Math. Soc. (3) 109 (2014), 733-762, doi:10.1112/plms/pdu019;
arXiv:1303.4213, Theorem 1.1: there is C > 0 such that for all k ≥ 2 every strongly C k^2 log^2
k-connected tournament contains k edge-disjoint Hamilton cycles; abstract: this proves Thomassen's
1982 conjecture, and Camion's theorem gives f(1) = 1, https://doi.org/10.1112/plms/pdu019.
-/
public theorem thomassenHamiltonCycles_holds : thomassenHamiltonCycles := by
  intro k
  obtain ⟨r, d, H, hr, hd, hs, h₁, h₂, hkr, hb, hD⟩ := budget k (k * 8)
  refine ⟨10000 * (H + 1) ^ 2, ?_⟩
  intro n T ht hc
  have h₂' := (Nat.mul_le_mul_left (k * (2 * r)) (Nat.le_succ d)).trans h₂
  obtain ⟨A⟩ := fans_exist ht hc le_rfl hr hd hs h₁ h₂' hkr hb
  obtain ⟨B⟩ := reserve A ht hc le_rfl hr h₁ h₂
  obtain ⟨c, h, hdis, _⟩ := schedule B ht h₂ h₁ hD Finset.univ
  exact ⟨c, fun i => h i (Finset.mem_univ _),
    fun i j => hdis i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

end MathlibExt.GraphTheory.ThomassenEdgeDisjointHamiltonCyclesOpenGardenProblem47031Wanted
