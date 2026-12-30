/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DCJMedian.Canonicality
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Switches and polygons

Here the singular genome joins the two ends of each gene, so family `q` is one switch: its four
duplicated extremities `4 q, 4 q + 1, 4 q + 2, 4 q + 3` are two even and two odd ports, and a
resolution joins each even port of the switch to one of its odd ports. Let the duplicated genome
have no telomeres, and let each of its adjacencies join an odd port to an even one. Then following
the resolution from even to odd ports and the duplicated genome from odd to even ports permutes the
ports.

Let a potential on switches change by `1 - N * k x` along the duplicated adjacency of each odd port
`x`, for natural numbers `N` and `k x`. Then the number of odd ports of each component is `N` times
the sum of `k` over them.

A polygon visits `m + 1` switches in order and names the odd port by which it leaves each one. It is
valid if it follows the duplicated genome, visits different switches, and has `k = 1` at its last
port, whose adjacency is the wrap, and `k = 0` at its other ports. Let the potential be as above
with `N = m + 1`. Then a component with at most `2 (m + 1)` ports has exactly one odd port with
`k = 1`. If that port is the last port of a valid polygon that is determined by `k`, backward, or
forward with `m > 0`, then the component consists of the ports that this polygon uses. Conversely,
valid polygons that share no odd port are components of one common resolution.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal

open SimpleGraph Finset

variable {n : ℕ}

/-- The switch of a duplicated extremity: its family. -/
def sq (x : Fin (2 * (2 * n))) : Fin n := ⟨x.val / 4, by have := x.isLt; omega⟩

/-- The resolution of the genome of one-gene circles for the states `σ` of the switches: in each
switch, each even port is joined to the odd port of the same copy, or of the other copy when the
switch is set. -/
abbrev loopRes (σ : Fin n → Bool) : SimpleGraph (Fin (2 * (2 * n))) :=
  MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.canonGraph σ

/-- The copy of the partner of a port in its switch. -/
def cbit (σ : Fin n → Bool) (x : Fin (2 * (2 * n))) : ℕ := (x.val / 2 % 2 + (σ (sq x)).toNat) % 2

private theorem cbit_lt (σ : Fin n → Bool) (x : Fin (2 * (2 * n))) : cbit σ x < 2 :=
  Nat.mod_lt _ (by omega)

/-- The partner of a port in its switch. -/
def rp (σ : Fin n → Bool) (x : Fin (2 * (2 * n))) : Fin (2 * (2 * n)) :=
  ⟨4 * (x.val / 4) + 2 * cbit σ x + (1 - x.val % 2), by
    have := x.isLt; have := cbit_lt σ x; omega⟩

private theorem rp_val (σ : Fin n → Bool) (x : Fin (2 * (2 * n))) :
    (rp σ x).val = 4 * (x.val / 4) + 2 * cbit σ x + (1 - x.val % 2) := rfl

private theorem sq_rp (σ : Fin n → Bool) (x : Fin (2 * (2 * n))) : sq (rp σ x) = sq x :=
  Fin.ext (by have := cbit_lt σ x; simp only [sq, rp_val]; omega)

private theorem rp_side (σ : Fin n → Bool) (x : Fin (2 * (2 * n))) :
    (rp σ x).val % 2 = 1 - x.val % 2 := by
  simp only [rp_val]
  omega

/-- The copy label of an extremity as a test on its number. -/
theorem copyLabel_eq (x : Fin (2 * (2 * n))) : copyLabel x = decide (x.val / 2 % 2 = 1) := by
  unfold copyLabel
  cases h : decide (x.val / 2 % 2 = 1) <;> simp_all

/-- The resolution for the states `σ` joins two ports of one switch exactly when their parities
differ and their copies differ just when the switch is set. -/
theorem loopRes_adj (σ : Fin n → Bool) (u v : Fin (2 * (2 * n))) :
    (loopRes σ).Adj u v ↔ u.val / 4 = v.val / 4 ∧ u.val % 2 ≠ v.val % 2 ∧
      (copyLabel u != copyLabel v) = σ (sq u) := by
  simp only [loopRes, MetaMathlibExt.Complexity.NPComplete.DCJMedian.Internal.canonGraph,
    copyLabel_eq, sq]
  cases h : σ ⟨u.val / 4, by omega⟩ <;> simp [Fin.ext_iff] <;> omega

private theorem rp_copy (σ : Fin n → Bool) (x : Fin (2 * (2 * n))) :
    (rp σ x).val / 2 % 2 = cbit σ x := by
  have := cbit_lt σ x; rw [rp_val]; omega

/-- Each port is joined to its partner in its switch. -/
theorem loopRes_adj_rp (σ : Fin n → Bool) (x : Fin (2 * (2 * n))) : (loopRes σ).Adj x (rp σ x) := by
  rw [loopRes_adj]
  refine ⟨?_, ?_, ?_⟩
  · simp only [rp_val]
    have := cbit_lt σ x
    omega
  · rw [rp_side]; omega
  · rw [copyLabel_eq, copyLabel_eq, rp_copy]
    unfold cbit
    cases σ (sq x) <;> simp; omega

private theorem loopRes_adj_iff (σ : Fin n → Bool) (x y : Fin (2 * (2 * n))) :
    (loopRes σ).Adj x y ↔ y = rp σ x := by
  constructor
  · rw [loopRes_adj]
    rintro ⟨h₁, h₂, h₃⟩
    apply Fin.ext
    rw [rp_val]
    rw [copyLabel_eq, copyLabel_eq] at h₃
    unfold cbit
    revert h₃
    cases σ (sq x) <;> simp <;> omega
  · rintro rfl
    exact loopRes_adj_rp σ x

private theorem rp_rp (σ : Fin n → Bool) (x : Fin (2 * (2 * n))) : rp σ (rp σ x) = x := by
  have h' := (loopRes_adj_rp σ x).symm
  exact ((loopRes_adj_iff σ _ _).mp h').symm

/-! ### Duplicated genomes without telomeres -/

/-- A duplicated genome with no telomeres, each of whose adjacencies joins an even extremity to an
odd one. -/
structure Alternating (D : SimpleGraph (Fin (2 * (2 * n)))) : Prop where
  /-- Each extremity has at most one partner. -/
  genome : MetaMathlibExt.Complexity.NPComplete.DCJMedian.IsGenome D
  /-- Each extremity has a partner. -/
  cover : ∀ x, ∃ y, D.Adj x y
  /-- Partners have different parities. -/
  sides : ∀ x y, D.Adj x y → x.val % 2 ≠ y.val % 2

variable {D : SimpleGraph (Fin (2 * (2 * n)))}

/-- The partner of a port in the duplicated genome. -/
noncomputable def dp (hD : Alternating D) (x : Fin (2 * (2 * n))) : Fin (2 * (2 * n)) :=
  Classical.choose (hD.cover x)

/-- Each port is joined to its partner in the duplicated genome. -/
theorem dp_adj (hD : Alternating D) (x : Fin (2 * (2 * n))) : D.Adj x (dp hD x) :=
  Classical.choose_spec (hD.cover x)

private theorem dp_eq (hD : Alternating D) {x y : Fin (2 * (2 * n))} (h : D.Adj x y) :
    dp hD x = y :=
  hD.genome _ _ _ (dp_adj hD x) h

private theorem dp_dp (hD : Alternating D) (x : Fin (2 * (2 * n))) : dp hD (dp hD x) = x :=
  dp_eq hD (dp_adj hD x).symm

/-- One step around a cycle: from an even port across its switch, from an odd port along the
duplicated genome. -/
private noncomputable def step (σ : Fin n → Bool) (hD : Alternating D) (x : Fin (2 * (2 * n))) :
    Fin (2 * (2 * n)) :=
  if x.val % 2 = 0 then rp σ x else dp hD x

private theorem step_side (σ : Fin n → Bool) (hD : Alternating D) (x : Fin (2 * (2 * n))) :
    (step σ hD x).val % 2 = 1 - x.val % 2 := by
  unfold step
  split_ifs with h
  · rw [rp_side]
  · have := hD.sides _ _ (dp_adj hD x); omega

private theorem step_injective (σ : Fin n → Bool) (hD : Alternating D) :
    Function.Injective (step σ hD) := by
  intro x y h
  have hs := congrArg (fun z : Fin (2 * (2 * n)) => z.val % 2) h
  simp only [step_side] at hs
  have hxy : x.val % 2 = y.val % 2 := by omega
  unfold step at h
  by_cases hx : x.val % 2 = 0
  · have hy : y.val % 2 = 0 := by omega
    simp only [hx, hy, ↓reduceIte] at h
    rw [← rp_rp σ x, h, rp_rp]
  · have hy : ¬ y.val % 2 = 0 := by omega
    simp only [hx, hy, ↓reduceIte] at h
    rw [← dp_dp hD x, h, dp_dp]

private theorem step_adj (σ : Fin n → Bool) (hD : Alternating D) (x : Fin (2 * (2 * n))) :
    (loopRes σ ⊔ D).Adj x (step σ hD x) := by
  unfold step
  split_ifs
  · exact Or.inl (loopRes_adj_rp σ x)
  · exact Or.inr (dp_adj hD x)

/-! ### Counting along components -/

/-- The ports of a component of the union of the resolution and the duplicated genome. -/
noncomputable def compSet (σ : Fin n → Bool) (D : SimpleGraph (Fin (2 * (2 * n))))
    (C : (loopRes σ ⊔ D).ConnectedComponent) : Finset (Fin (2 * (2 * n))) := by
  classical
  exact univ.filter fun y => (loopRes σ ⊔ D).connectedComponentMk y = C

private theorem mem_compSet {σ : Fin n → Bool} {C : (loopRes σ ⊔ D).ConnectedComponent}
    {y : Fin (2 * (2 * n))} : y ∈ compSet σ D C ↔ (loopRes σ ⊔ D).connectedComponentMk y = C := by
  classical
  simp [compSet]

private theorem adj_mem {σ : Fin n → Bool} {C : (loopRes σ ⊔ D).ConnectedComponent}
    {x y : Fin (2 * (2 * n))} (hx : x ∈ compSet σ D C) (h : (loopRes σ ⊔ D).Adj x y) :
    y ∈ compSet σ D C := by
  rw [mem_compSet] at hx ⊢
  rw [← hx]
  exact (ConnectedComponent.connectedComponentMk_eq_of_adj h).symm

private theorem step_mem {σ : Fin n → Bool} (hD : Alternating D)
    {C : (loopRes σ ⊔ D).ConnectedComponent}
    {x : Fin (2 * (2 * n))} (hx : x ∈ compSet σ D C) : step σ hD x ∈ compSet σ D C :=
  adj_mem hx (step_adj σ hD x)

/-- Any function on the ports has total change `0` along the steps from the ports of a component. -/
private theorem sum_step_sub {σ : Fin n → Bool} (hD : Alternating D)
    (C : (loopRes σ ⊔ D).ConnectedComponent) (Φ : Fin (2 * (2 * n)) → ℤ) :
    ∑ x ∈ compSet σ D C, (Φ (step σ hD x) - Φ x) = 0 := by
  rw [sum_sub_distrib, sub_eq_zero]
  apply sum_nbij (step σ hD) (fun x hx => step_mem hD hx)
    (fun x _ y _ h => step_injective σ hD h)
  · intro y hy
    have hinj : Set.InjOn (step σ hD) (compSet σ D C : Set (Fin (2 * (2 * n)))) :=
      fun x _ z _ h => step_injective σ hD h
    have hmaps : Set.MapsTo (step σ hD) (compSet σ D C : Set (Fin (2 * (2 * n))))
        (compSet σ D C) := fun x hx => step_mem hD hx
    have hsurj := Finset.surj_on_of_inj_on_of_card_le (s := compSet σ D C) (t := compSet σ D C)
      (fun x hx => step σ hD x) (fun x hx => step_mem hD hx)
      (fun x z hx hz h => step_injective σ hD h) le_rfl y hy
    obtain ⟨x, hx, rfl⟩ := hsurj
    exact ⟨x, hx, rfl⟩
  · intro x _
    rfl

/-- The odd ports of a component. -/
private noncomputable def oddSet (σ : Fin n → Bool) (D : SimpleGraph (Fin (2 * (2 * n))))
    (C : (loopRes σ ⊔ D).ConnectedComponent) : Finset (Fin (2 * (2 * n))) :=
  (compSet σ D C).filter fun x => x.val % 2 = 1

/-- A component has twice as many ports as odd ports. -/
private theorem card_compSet {σ : Fin n → Bool} (C : (loopRes σ ⊔ D).ConnectedComponent) :
    (compSet σ D C).card = 2 * (oddSet σ D C).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := compSet σ D C) (fun x : Fin (2 * (2 * n)) => x.val % 2 = 1)
  have heven : ((compSet σ D C).filter fun x : Fin (2 * (2 * n)) => ¬ x.val % 2 = 1).card =
      (oddSet σ D C).card := by
    apply card_nbij (rp σ)
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      simp only [oddSet, coe_filter, Set.mem_ofPred_eq]
      exact ⟨adj_mem hx.1 (Or.inl (loopRes_adj_rp σ x)), by rw [rp_side]; omega⟩
    · intro x _ y _ h
      rw [← rp_rp σ x, h, rp_rp]
    · intro y hy
      simp only [oddSet, coe_filter, Set.mem_ofPred_eq] at hy
      refine ⟨rp σ y, ?_, rp_rp σ y⟩
      simp only [coe_filter, Set.mem_ofPred_eq]
      exact ⟨adj_mem hy.1 (Or.inl (loopRes_adj_rp σ y)), by rw [rp_side]; omega⟩
  unfold oddSet at heven ⊢
  omega

/-- **The counting identity.** Let the duplicated genome have no telomeres and join odd to even
extremities. If a potential on switches changes by `1 - N * k x` along the duplicated adjacency of
each odd port `x`, then the number of odd ports of each component is `N` times the sum of `k` over
them. -/
private theorem card_oddSet_eq {σ : Fin n → Bool} (hD : Alternating D) (N : ℕ) (φ : Fin n → ℤ)
    (k : Fin (2 * (2 * n)) → ℕ)
    (hφ : ∀ x : Fin (2 * (2 * n)), x.val % 2 = 1 → φ (sq (dp hD x)) = φ (sq x) + 1 - N * k x)
    (C : (loopRes σ ⊔ D).ConnectedComponent) :
    ((oddSet σ D C).card : ℤ) = N * ∑ x ∈ oddSet σ D C, (k x : ℤ) := by
  have h := sum_step_sub hD C (fun x => φ (sq x))
  rw [← Finset.sum_filter_add_sum_filter_not (compSet σ D C) (fun x => x.val % 2 = 1)] at h
  have h₁ : ∑ x ∈ (compSet σ D C).filter (fun x : Fin (2 * (2 * n)) => ¬ x.val % 2 = 1),
      (φ (sq (step σ hD x)) - φ (sq x)) = 0 := by
    apply sum_eq_zero
    intro x hx
    simp only [mem_filter] at hx
    simp only [step, show x.val % 2 = 0 by omega, ↓reduceIte, sq_rp, sub_self]
  have h₂ : ∑ x ∈ (compSet σ D C).filter (fun x : Fin (2 * (2 * n)) => x.val % 2 = 1),
      (φ (sq (step σ hD x)) - φ (sq x)) =
        ∑ x ∈ oddSet σ D C, (1 - (N : ℤ) * k x) := by
    apply sum_congr rfl
    intro x hx
    simp only [mem_filter] at hx
    simp only [step, show ¬ x.val % 2 = 0 by omega, ↓reduceIte, hφ x hx.2]
    ring
  rw [h₁, h₂, add_zero, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at h
  linarith

/-! ### Polygons -/

variable {m : ℕ}

/-- The data of a route through `m + 1` switches: the switches in order, and a port for each. See
`Polygon.Valid`. -/
structure Polygon (m n : ℕ) where
  /-- The switches, in order. -/
  sqs : Fin (m + 1) → Fin n
  /-- The port by which the route leaves each switch. -/
  out : Fin (m + 1) → Fin (2 * (2 * n))

/-- The polygon follows the duplicated genome through distinct switches, with `k = 1` on its last
adjacency and `k = 0` on the others. -/
structure Polygon.Valid (P : Polygon m n) (hD : Alternating D) (k : Fin (2 * (2 * n)) → ℕ) :
    Prop where
  /-- The route leaves each switch by an odd port. -/
  odd : ∀ j, (P.out j).val % 2 = 1
  /-- That port belongs to the switch. -/
  sq_out : ∀ j, sq (P.out j) = P.sqs j
  /-- Its partner in the duplicated genome belongs to the next switch. -/
  next : ∀ j, sq (dp hD (P.out j)) = P.sqs (j + 1)
  /-- The switches are distinct. -/
  inj : Function.Injective P.sqs
  /-- `k` is `1` at the last port and `0` at the others. -/
  k_out : ∀ j, k (P.out j) = if j = Fin.last m then 1 else 0

/-- Backward determination: the only odd port with `k = 0` leading into a switch of the polygon
other than the first is the polygon's own. -/
def Polygon.Back (P : Polygon m n) (hD : Alternating D) (k : Fin (2 * (2 * n)) → ℕ) : Prop :=
  ∀ (i : Fin m) (y : Fin (2 * (2 * n))), y.val % 2 = 1 → k y = 0 →
    sq (dp hD y) = P.sqs i.succ → y = P.out i.castSucc

/-- Forward determination: the only odd port with `k = 0` of a switch of the polygon other than the
last is the polygon's own. -/
def Polygon.Fwd (P : Polygon m n) (k : Fin (2 * (2 * n)) → ℕ) : Prop :=
  ∀ (i : Fin m) (y : Fin (2 * (2 * n))), y.val % 2 = 1 → k y = 0 →
    sq y = P.sqs i.castSucc → y = P.out i.castSucc

/-- A component with at most `2 (m + 1)` ports. -/
def Short (σ : Fin n → Bool) (D : SimpleGraph (Fin (2 * (2 * n)))) (m : ℕ)
    (C : (loopRes σ ⊔ D).ConnectedComponent) : Prop :=
  (compSet σ D C).card ≤ 2 * (m + 1)

private theorem compSet_nonempty {σ : Fin n → Bool} (C : (loopRes σ ⊔ D).ConnectedComponent) :
    ∃ x, x ∈ oddSet σ D C := by
  obtain ⟨v, hv⟩ := C.nonempty_supp
  rw [ConnectedComponent.mem_supp_iff] at hv
  have hv' : v ∈ compSet σ D C := mem_compSet.mpr hv
  by_cases h : v.val % 2 = 1
  · exact ⟨v, mem_filter.mpr ⟨hv', h⟩⟩
  · refine ⟨rp σ v, mem_filter.mpr ⟨adj_mem hv' (Or.inl (loopRes_adj_rp σ v)), ?_⟩⟩
    rw [rp_side]; omega

/-- **The odd ports of a short component.** Let the duplicated genome have no telomeres and join odd
to even extremities, and let a potential change by `1 - (m + 1) k` along the duplicated adjacency of
each odd port. Then a component with at most `2 (m + 1)` ports has `m + 1` odd ports, one of them
with `k = 1` and the others with `k = 0`. -/
private theorem short_unique {σ : Fin n → Bool} (hD : Alternating D) (φ : Fin n → ℤ)
    (k : Fin (2 * (2 * n)) → ℕ)
    (hφ : ∀ x : Fin (2 * (2 * n)), x.val % 2 = 1 →
      φ (sq (dp hD x)) = φ (sq x) + 1 - (m + 1 : ℕ) * k x)
    {C : (loopRes σ ⊔ D).ConnectedComponent} (hC : Short σ D m C) :
    (oddSet σ D C).card = m + 1 ∧ ∃ x ∈ oddSet σ D C, k x = 1 ∧
      ∀ y ∈ oddSet σ D C, y ≠ x → k y = 0 := by
  have hcount := card_oddSet_eq hD (m + 1) φ k hφ C
  have hcard := card_compSet (σ := σ) (D := D) C
  unfold Short at hC
  have hle : (oddSet σ D C).card ≤ m + 1 := by omega
  obtain ⟨x₀, hx₀⟩ := compSet_nonempty (σ := σ) (D := D) C
  have hpos : 0 < (oddSet σ D C).card := card_pos.mpr ⟨x₀, hx₀⟩
  set S := ∑ x ∈ oddSet σ D C, k x with hS
  have hcast : (∑ x ∈ oddSet σ D C, (k x : ℤ)) = (S : ℤ) := by rw [hS]; push_cast; rfl
  rw [hcast] at hcount
  have hnat : (oddSet σ D C).card = (m + 1) * S := by exact_mod_cast hcount
  have hS1 : S = 1 := by
    rcases Nat.lt_or_ge S 1 with h | h
    · have : S = 0 := by omega
      rw [this, Nat.mul_zero] at hnat; omega
    · rcases Nat.lt_or_ge S 2 with h' | h'
      · omega
      · have := Nat.mul_le_mul_left (m + 1) h'
        omega
  refine ⟨?_, ?_⟩
  · rw [hnat, hS1, Nat.mul_one]
  · have hex : ∃ x ∈ oddSet σ D C, 0 < k x := by
      by_contra hno
      simp only [not_exists, not_and, not_lt] at hno
      have : S = 0 := sum_eq_zero fun x hx => Nat.le_zero.mp (hno x hx)
      omega
    obtain ⟨x, hx, hkx⟩ := hex
    have hxle : k x ≤ S := single_le_sum (fun _ _ => Nat.zero_le _) hx
    refine ⟨x, hx, by omega, fun y hy hyx => ?_⟩
    have hpair : k x + k y ≤ S := by
      have := sum_le_sum_of_subset_of_nonneg (f := k) (show ({x, y} : Finset _) ⊆ oddSet σ D C by
        intro z hz; rw [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair (Ne.symm hyx)] at this
      exact this
    omega

section Identify

variable {σ : Fin n → Bool} (hD : Alternating D) (φ : Fin n → ℤ) (k : Fin (2 * (2 * n)) → ℕ)
  (hφ : ∀ x : Fin (2 * (2 * n)), x.val % 2 = 1 →
    φ (sq (dp hD x)) = φ (sq x) + 1 - (m + 1 : ℕ) * k x)
  {P : Polygon m n} {C : (loopRes σ ⊔ D).ConnectedComponent}

include hφ in
/-- If the potential changes by `1 - (m + 1) k` along the duplicated adjacency of each odd port,
then in a short component that contains the wrap of a valid polygon every other odd port has
`k = 0`. -/
private theorem short_k_zero (hP : P.Valid hD k) (hC : Short σ D m C)
    (hw : P.out (Fin.last m) ∈ compSet σ D C) :
    ∀ y ∈ oddSet σ D C, k y ≠ 0 → y = P.out (Fin.last m) := by
  obtain ⟨-, x, hx, hkx, hrest⟩ := short_unique hD φ k hφ hC
  have hwodd : P.out (Fin.last m) ∈ oddSet σ D C := mem_filter.mpr ⟨hw, hP.odd _⟩
  have hkw : k (P.out (Fin.last m)) = 1 := by rw [hP.k_out]; simp
  have hxw : x = P.out (Fin.last m) := by
    by_contra h
    have := hrest _ hwodd (Ne.symm h)
    omega
  intro y hy hky
  by_contra h
  exact hky (hrest y hy (by rw [hxw]; exact h))

private theorem rp_out_mem (hP : P.Valid hD k) {j : Fin (m + 1)} (h : P.out j ∈ compSet σ D C) :
    rp σ (P.out j) ∈ compSet σ D C ∧ (rp σ (P.out j)).val % 2 = 0 ∧
      sq (rp σ (P.out j)) = P.sqs j := by
  refine ⟨adj_mem h (Or.inl (loopRes_adj_rp σ _)), ?_, by rw [sq_rp, hP.sq_out]⟩
  rw [rp_side, hP.odd]

include hφ in
/-- **Backward identification.** If the potential changes by `1 - (m + 1) k` along the duplicated
adjacency of each odd port, then a short component that contains the wrap of a valid polygon
determined backward contains all odd ports of the polygon. -/
private theorem identify_back (hP : P.Valid hD k) (hB : P.Back hD k) (hC : Short σ D m C)
    (hw : P.out (Fin.last m) ∈ compSet σ D C) : ∀ j, P.out j ∈ compSet σ D C := by
  have huniq := short_k_zero hD φ k hφ hP hC hw
  intro j
  induction j using Fin.reverseInduction with
  | last => exact hw
  | cast i ih =>
    obtain ⟨ha, haeven, hasq⟩ := rp_out_mem hD k hP ih
    have hy : dp hD (rp σ (P.out i.succ)) ∈ compSet σ D C :=
      adj_mem ha (Or.inr (dp_adj hD _))
    have hyodd : (dp hD (rp σ (P.out i.succ))).val % 2 = 1 := by
      have := hD.sides _ _ (dp_adj hD (rp σ (P.out i.succ))); omega
    have hsq : sq (dp hD (dp hD (rp σ (P.out i.succ)))) = P.sqs i.succ := by
      rw [dp_dp, hasq]
    have hk : k (dp hD (rp σ (P.out i.succ))) = 0 := by
      by_contra hk
      have heq := huniq _ (mem_filter.mpr ⟨hy, hyodd⟩) hk
      rw [heq, hP.next, Fin.last_add_one] at hsq
      exact Fin.succ_ne_zero i (hP.inj hsq).symm
    exact (hB i _ hyodd hk hsq) ▸ hy

include hφ in
/-- **Forward identification.** If `m > 0` and the potential changes by `1 - (m + 1) k` along the
duplicated adjacency of each odd port, then a short component that contains the wrap of a valid
polygon determined forward contains all odd ports of the polygon. -/
private theorem identify_fwd (hm : 0 < m) (hP : P.Valid hD k) (hF : P.Fwd k) (hC : Short σ D m C)
    (hw : P.out (Fin.last m) ∈ compSet σ D C) : ∀ j, P.out j ∈ compSet σ D C := by
  have huniq := short_k_zero hD φ k hφ hP hC hw
  -- the odd port reached at a switch of the polygon other than the last is its own
  have reach : ∀ j : Fin (m + 1), j ≠ Fin.last m → ∀ a ∈ compSet σ D C, a.val % 2 = 0 →
      sq a = P.sqs j → P.out j ∈ compSet σ D C := by
    intro j hj a ha haeven hasq
    have hb : rp σ a ∈ compSet σ D C := adj_mem ha (Or.inl (loopRes_adj_rp σ a))
    have hbodd : (rp σ a).val % 2 = 1 := by rw [rp_side]; omega
    have hbsq : sq (rp σ a) = P.sqs j := by rw [sq_rp, hasq]
    have hk : k (rp σ a) = 0 := by
      by_contra hk
      have heq := huniq _ (mem_filter.mpr ⟨hb, hbodd⟩) hk
      rw [heq, hP.sq_out] at hbsq
      exact hj (hP.inj hbsq).symm
    have hjm : j.val < m := by
      rcases Nat.lt_or_ge j.val m with h | h
      · exact h
      · exact absurd (Fin.ext (by simp; omega)) hj
    have := hF ⟨j.val, hjm⟩ (rp σ a) hbodd hk (by rw [hbsq]; rfl)
    rw [show (⟨j.val, hjm⟩ : Fin m).castSucc = j from Fin.ext rfl] at this
    exact this ▸ hb
  have hwa : dp hD (P.out (Fin.last m)) ∈ compSet σ D C := adj_mem hw (Or.inr (dp_adj hD _))
  have hwaeven : (dp hD (P.out (Fin.last m))).val % 2 = 0 := by
    have := hD.sides _ _ (dp_adj hD (P.out (Fin.last m))); have := hP.odd (Fin.last m); omega
  intro j
  induction j using Fin.induction with
  | zero =>
    refine reach 0 (fun h => ?_) _ hwa hwaeven (by rw [hP.next, Fin.last_add_one])
    have := congrArg Fin.val h
    simp at this
    omega
  | succ i ih =>
    by_cases hl : i.succ = Fin.last m
    · rw [hl]; exact hw
    · have ha : dp hD (P.out i.castSucc) ∈ compSet σ D C := adj_mem ih (Or.inr (dp_adj hD _))
      have haeven : (dp hD (P.out i.castSucc)).val % 2 = 0 := by
        have := hD.sides _ _ (dp_adj hD (P.out i.castSucc)); have := hP.odd i.castSucc; omega
      exact reach i.succ hl _ ha haeven (by rw [hP.next, Fin.coeSucc_eq_succ])

end Identify

section Bounds

variable (hD : Alternating D) (φ : Fin n → ℤ) (k : Fin (2 * (2 * n)) → ℕ)
  (hφ : ∀ x : Fin (2 * (2 * n)), x.val % 2 = 1 →
    φ (sq (dp hD x)) = φ (sq x) + 1 - (m + 1 : ℕ) * k x)
  {ι : Type} (polys : ι → Polygon m n)

/-- No two polygons of `F` leave a switch by the same odd port. -/
def NoSharedPort (F : Finset ι) : Prop :=
  ∀ i ∈ F, ∀ i' ∈ F, i ≠ i' → ∀ j j', (polys i).out j ≠ (polys i').out j'

include hφ in
/-- **Upper bound.** Let the duplicated genome have no telomeres and join odd to even extremities,
and let a potential change by `1 - (m + 1) k` along the duplicated adjacency of each odd port. Take
finitely many valid polygons, each determined backward, or forward with `m > 0`, such that every odd
port with `k = 1` is the wrap of one of them. Then for every resolution some polygons among them
share no odd port and are at least as many as its short components. -/
theorem short_le_packing [Finite ι] (hvalid : ∀ i, (polys i).Valid hD k)
    (hdet : ∀ i, (polys i).Back hD k ∨ (0 < m ∧ (polys i).Fwd k))
    (hwrap : ∀ x : Fin (2 * (2 * n)), x.val % 2 = 1 → k x = 1 →
      ∃ i, (polys i).out (Fin.last m) = x)
    (σ : Fin n → Bool) :
    ∃ F : Finset ι, NoSharedPort polys F ∧
      Nat.card {C : (loopRes σ ⊔ D).ConnectedComponent // Short σ D m C} ≤ F.card := by
  classical
  have hown : ∀ C : {C : (loopRes σ ⊔ D).ConnectedComponent // Short σ D m C},
      ∃ i, (polys i).out (Fin.last m) ∈ compSet σ D C.1 := by
    rintro ⟨C, hC⟩
    obtain ⟨-, x, hx, hkx, -⟩ := short_unique hD φ k hφ hC
    obtain ⟨i, hi⟩ := hwrap x (mem_filter.mp hx).2 hkx
    exact ⟨i, hi ▸ (mem_filter.mp hx).1⟩
  choose own hown using hown
  have hall : ∀ C j, (polys (own C)).out j ∈ compSet σ D C.1 := by
    intro C
    rcases hdet (own C) with hB | ⟨hm, hF⟩
    · exact identify_back hD φ k hφ (hvalid _) hB C.2 (hown C)
    · exact identify_fwd hD φ k hφ hm (hvalid _) hF C.2 (hown C)
  have hinj : Function.Injective own := by
    intro C C' h
    apply Subtype.ext
    have h1 := hown C
    have h2 := hown C'
    rw [h] at h1
    rw [mem_compSet] at h1 h2
    exact h1.symm.trans h2
  let _ : Fintype {C : (loopRes σ ⊔ D).ConnectedComponent // Short σ D m C} :=
    Fintype.ofFinite _
  refine ⟨univ.image own, ?_, ?_⟩
  · intro i hi i' hi' hne j j' heq
    obtain ⟨C, -, rfl⟩ := mem_image.mp hi
    obtain ⟨C', -, rfl⟩ := mem_image.mp hi'
    have hCC : C ≠ C' := fun h => hne (h ▸ rfl)
    have h1 := hall C j
    have h2 := hall C' j'
    rw [heq, mem_compSet] at h1
    rw [mem_compSet] at h2
    exact hCC (Subtype.ext (h1.symm.trans h2))
  · rw [Nat.card_eq_fintype_card, card_image_of_injective _ hinj, card_univ]

/-- The port by which a polygon enters its switch `j`. It is even for a valid polygon. -/
private noncomputable def entry (P : Polygon m n) (j : Fin (m + 1)) : Fin (2 * (2 * n)) :=
  dp hD (P.out (j - 1))

/-- States of the switches for the polygons `F` of a family. When all polygons of the family are
valid and those in `F` share no odd port, each switch that a polygon of `F` visits is set so that
the port by which this polygon enters it is joined to the port by which it leaves it. -/
private noncomputable def realize (F : Finset ι) (q : Fin n) : Bool := by
  classical
  exact if h : ∃ i ∈ F, ∃ j, (polys i).sqs j = q then
    decide ((entry hD (polys (Classical.choose h)) (Classical.choose
      (Classical.choose_spec h).2)).val / 2 % 2 ≠
      ((polys (Classical.choose h)).out (Classical.choose
      (Classical.choose_spec h).2)).val / 2 % 2)
  else false

private theorem entry_even {P : Polygon m n} (hP : P.Valid hD k) (j : Fin (m + 1)) :
    (entry hD P j).val % 2 = 0 := by
  have := hD.sides _ _ (dp_adj hD (P.out (j - 1)))
  have := hP.odd (j - 1)
  unfold entry
  omega

private theorem sq_entry {P : Polygon m n} (hP : P.Valid hD k) (j : Fin (m + 1)) :
    sq (entry hD P j) = P.sqs j := by
  unfold entry
  rw [hP.next, sub_add_cancel]

/-- Two different ports of one switch with the same parity belong to different copies. -/
private theorem copy_ne_of_side {x y : Fin (2 * (2 * n))} (hs : sq x = sq y)
    (hp : x.val % 2 = y.val % 2) (hne : x ≠ y) : x.val / 2 % 2 ≠ y.val / 2 % 2 := by
  intro h
  apply hne
  apply Fin.ext
  have := congrArg Fin.val hs
  simp only [sq] at this
  omega

private theorem flip_consistent (hvalid : ∀ i, (polys i).Valid hD k) {F : Finset ι}
    (hF : NoSharedPort polys F) {i i' : ι} (hi : i ∈ F) (hi' : i' ∈ F) {j j' : Fin (m + 1)}
    (h : (polys i).sqs j = (polys i').sqs j') :
    decide ((entry hD (polys i) j).val / 2 % 2 ≠ ((polys i).out j).val / 2 % 2) =
      decide ((entry hD (polys i') j').val / 2 % 2 ≠ ((polys i').out j').val / 2 % 2) := by
  by_cases hii : i = i'
  · subst hii
    have hjj : j = j' := (hvalid i).inj h
    rw [hjj]
  · have ho : (polys i).out j ≠ (polys i').out j' := hF i hi i' hi' hii j j'
    have he : entry hD (polys i) j ≠ entry hD (polys i') j' := by
      intro h'
      apply hF i hi i' hi' hii (j - 1) (j' - 1)
      unfold entry at h'
      rw [← dp_dp hD ((polys i).out (j - 1)), h', dp_dp]
    have hco := copy_ne_of_side (by rw [(hvalid i).sq_out, (hvalid i').sq_out, h])
      (by rw [(hvalid i).odd, (hvalid i').odd]) ho
    have hce := copy_ne_of_side (by rw [sq_entry hD k (hvalid i), sq_entry hD k (hvalid i'), h])
      (by rw [entry_even hD k (hvalid i), entry_even hD k (hvalid i')]) he
    simp only [decide_eq_decide]
    constructor <;> intro <;> omega

private theorem rp_entry (hvalid : ∀ i, (polys i).Valid hD k) {F : Finset ι}
    (hF : NoSharedPort polys F) {i : ι} (hi : i ∈ F) (j : Fin (m + 1)) :
    rp (realize hD polys F) (entry hD (polys i) j) = (polys i).out j := by
  classical
  have hsq : sq (entry hD (polys i) j) = (polys i).sqs j := sq_entry hD k (hvalid i) j
  have hσ : realize hD polys F (sq (entry hD (polys i) j)) =
      decide ((entry hD (polys i) j).val / 2 % 2 ≠ ((polys i).out j).val / 2 % 2) := by
    rw [hsq]
    have h' : ∃ i' ∈ F, ∃ j', (polys i').sqs j' = (polys i).sqs j := ⟨i, hi, j, rfl⟩
    unfold realize
    rw [dite_eq_left_of_eq_true (eq_true h')]
    exact flip_consistent hD k polys hvalid hF (Classical.choose_spec h').1 hi
      (Classical.choose_spec (Classical.choose_spec h').2)
  apply Fin.ext
  rw [rp_val]
  unfold cbit
  rw [hσ]
  have he := entry_even hD k (hvalid i) j
  have ho := (hvalid i).odd j
  have hs : (entry hD (polys i) j).val / 4 = ((polys i).out j).val / 4 := by
    have h1 := congrArg Fin.val (sq_entry hD k (hvalid i) j)
    have h2 := congrArg Fin.val ((hvalid i).sq_out j)
    simp only [sq] at h1 h2
    omega
  by_cases hc : (entry hD (polys i) j).val / 2 % 2 = ((polys i).out j).val / 2 % 2
  · simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.toNat_false, Nat.add_zero]
    omega
  · simp only [hc, ne_eq, not_false_eq_true, decide_true, Bool.toNat_true]
    omega

private theorem dp_entry (P : Polygon m n) (j : Fin (m + 1)) :
    dp hD (entry hD P j) = P.out (j - 1) := by
  unfold entry; exact dp_dp hD _

/-- **Lower bound.** Let the duplicated genome have no telomeres and join odd to even extremities,
and let every polygon of a family be valid. If the polygons in `F` share no odd port, then some
resolution has at least `|F|` short components. -/
theorem packing_le_short (hvalid : ∀ i, (polys i).Valid hD k) (F : Finset ι)
    (hF : NoSharedPort polys F) :
    ∃ σ, F.card ≤ Nat.card {C : (loopRes σ ⊔ D).ConnectedComponent // Short σ D m C} := by
  classical
  refine ⟨realize hD polys F, ?_⟩
  set σ := realize hD polys F
  -- the vertex set of a realised polygon is closed under adjacency
  let T (i : ι) : Finset (Fin (2 * (2 * n))) := univ.image (polys i).out ∪
    univ.image (entry hD (polys i))
  have hclosed : ∀ i ∈ F, ∀ x ∈ T i, ∀ y, (loopRes σ ⊔ D).Adj x y → y ∈ T i := by
    intro i hi x hx y hxy
    have hR : ∀ z, (loopRes σ).Adj x z → z = rp σ x := fun z h => (loopRes_adj_iff σ x z).mp h
    have hD' : ∀ z, D.Adj x z → z = dp hD x := fun z h => (dp_eq hD h).symm
    rcases mem_union.mp hx with h | h
    · obtain ⟨j, -, rfl⟩ := mem_image.mp h
      rcases hxy with h' | h'
      · rw [hR y h', ← rp_entry hD k polys hvalid hF hi j, rp_rp]
        exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      · rw [hD' y h']
        refine mem_union_right _ (mem_image.mpr ⟨j + 1, mem_univ _, ?_⟩)
        unfold entry; rw [add_sub_cancel_right]
    · obtain ⟨j, -, rfl⟩ := mem_image.mp h
      rcases hxy with h' | h'
      · rw [hR y h', rp_entry hD k polys hvalid hF hi j]
        exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
      · rw [hD' y h', dp_entry]
        exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hsub : ∀ i ∈ F, compSet σ D ((loopRes σ ⊔ D).connectedComponentMk ((polys i).out 0)) ⊆
      T i := by
    intro i hi y hy
    rw [mem_compSet] at hy
    obtain ⟨p⟩ := ConnectedComponent.exact hy.symm
    have : ∀ (a b : Fin (2 * (2 * n))) (w : (loopRes σ ⊔ D).Walk a b), a ∈ T i → b ∈ T i := by
      intro a b w
      induction w with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (hclosed i hi _ ha _ h)
    exact this _ _ p (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have hT : ∀ i, (T i).card ≤ 2 * (m + 1) := by
    intro i
    refine (card_union_le _ _).trans ?_
    have h1 := card_image_le (s := (univ : Finset (Fin (m + 1)))) (f := (polys i).out)
    have h2 := card_image_le (s := (univ : Finset (Fin (m + 1)))) (f := entry hD (polys i))
    simp only [card_univ, Fintype.card_fin] at h1 h2
    omega
  let comp (i : F) : {C : (loopRes σ ⊔ D).ConnectedComponent // Short σ D m C} :=
    ⟨(loopRes σ ⊔ D).connectedComponentMk ((polys i.1).out 0),
      (card_le_card (hsub i.1 i.2)).trans (hT i.1)⟩
  have hinj : Function.Injective comp := by
    rintro ⟨i, hi⟩ ⟨i', hi'⟩ h
    by_contra hne
    have hne' : i ≠ i' := fun h' => hne (Subtype.ext h')
    have hmem : (polys i').out 0 ∈ T i := by
      apply hsub i hi
      rw [mem_compSet]
      exact (congrArg Subtype.val h).symm
    rcases mem_union.mp hmem with h' | h'
    · obtain ⟨j, -, hj⟩ := mem_image.mp h'
      exact hF i hi i' hi' hne' j 0 hj
    · obtain ⟨j, -, hj⟩ := mem_image.mp h'
      have h1 := entry_even hD k (hvalid i) j
      have h2 := (hvalid i').odd 0
      rw [hj] at h1
      omega
  have := Nat.card_le_card_of_injective comp hinj
  simpa [Nat.card_eq_fintype_card] using this

end Bounds

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal
