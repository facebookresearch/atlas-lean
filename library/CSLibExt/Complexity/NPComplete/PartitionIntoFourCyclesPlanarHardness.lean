/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarDefs
import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Internal.Geometry
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Complexity.NPComplete.DominatingSetPartialGrid.PadDense
import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness.Counter
import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness.Diagram
import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness.Encoding
import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness.Mask
import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarHardness.Squares
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Reduction from SAT to partition into four-cycles on planar graphs

Work with a rectangular array of literal occurrences. A local circuit transmits the truth
value of a literal down its column and updates the disjunction across a row. A contact
has four terminals: the four copies allow a four-cycle to act as a switch. The graph
only depends on finitely many cell types, not on their drawings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar

open FlipDistancePointSetTriangulation.Internal.Geometry (segment_eq_segment)
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.DenseSAT
open DominatingSetPartialGrid.Construction DominatingSetPartialGrid.PadDense
open PartitionIntoIsomorphicSubgraphs
  (PartitionIntoIsomorphicSubgraphsInstance Graph PartitionIntoIsomorphicSubgraphsFeasible)

noncomputable section

/-! ### Boolean cells -/

private abbrev Point := ℝ × ℝ
private abbrev Flags := Contact → Bool
private abbrev Instance := PartitionIntoIsomorphicSubgraphsInstance

private def sides (a b c d : Bool) : Flags := fun (s, _) =>
  if s = 0 then a else if s = 1 then b else if s = 2 then c else d

private def transfer (t : Mode) (f : Flags) : Prop :=
  ∃ n w cap : Bool, f = sides (!n) (!w) (n || (t.bottom && cap)) (w || (t.mask && n))

private def mode (m n : ℕ) (bits : List Bool) (i j : ℕ) : Mode where
  mask := bits.getD (i * (2 * n) + j) false
  top := if i = 0 then (if j % 2 = 0 then 1 else 2) else 0
  bottom := decide (i + 1 = m)

private def accepts (m n : ℕ) (bits : List Bool) : Prop :=
  ∃ x : ℕ → ℕ → Flags,
    (∀ i < m, ∀ j < 2 * n, transfer (mode m n bits i j) (x i j)) ∧
    (∀ j < n, ∀ k, x 0 (2 * j) (0, k) ≠ x 0 (2 * j + 1) (0, k)) ∧
    (∀ i, i + 1 < m → ∀ j < 2 * n, ∀ k, x i j (2, k) ≠ x (i + 1) j (0, k)) ∧
    (∀ i < m, ∀ j, j + 1 < 2 * n → ∀ k, x i j (3, k) ≠ x i (j + 1) (1, k)) ∧
    (∀ j < 2 * n, ∀ k, x (m - 1) j (2, k) = true) ∧
    (∀ i < m, ∀ k, x i 0 (1, k) = true ∧ x i (2 * n - 1) (3, k) = true)

private def hit (n : ℕ) (bits : List Bool) (v : ℕ → Bool) (i j : ℕ) : Prop :=
  bits.getD (i * (2 * n) + j) false = true ∧ v j = true

private theorem accepts_grid (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    accepts m n bits ↔ ∃ v : ℕ → Bool, (∀ k < n, v (2 * k) ≠ v (2 * k + 1)) ∧
      ∀ i < m, ∃ j < 2 * n, hit n bits v i j := by
  classical
  constructor
  · rintro ⟨x, hcell, htop, hver, hhor, -, hlr⟩
    have whole (i j : ℕ) : ∃ a w cap : Bool, i < m → j < 2 * n →
        x i j = sides (!a) (!w) (a || ((mode m n bits i j).bottom && cap))
          (w || ((mode m n bits i j).mask && a)) := by
      by_cases h : i < m ∧ j < 2 * n
      · obtain ⟨a, w, c, hc⟩ := hcell i h.1 j h.2
        exact ⟨a, w, c, fun _ _ => hc⟩
      exact ⟨false, false, false, fun hi hj => (h ⟨hi, hj⟩).elim⟩
    choose a w cap he using whole
    have vert (i j : ℕ) (hi : i < m) (hj : j < 2 * n) : a i j = a 0 j := by
      induction i with
      | zero => rfl
      | succ i ih =>
        have h := hver i hi j hj 0
        rw [he i j (by omega) hj, he (i + 1) j hi hj] at h
        have hb : (mode m n bits i j).bottom = false := by simp [mode]; omega
        rw [hb] at h
        have e : a i j = a (i + 1) j := by simpa [sides, Bool.not_eq_not] using h
        exact e.symm.trans (ih (by omega))
    refine ⟨a 0, ?_, ?_⟩
    · intro k hk
      have e := htop k hk 0
      rw [he 0 _ hm (by omega), he 0 _ hm (by omega)] at e
      simpa [sides] using e
    intro i hi
    have adv (j : ℕ) (hj : j < 2 * n) : x i j (3, 0) = true →
        ∃ l < j + 1, hit n bits (a 0) i l := by
      induction j with
      | zero =>
        have e := (hlr i hi 0).1
        rw [he i 0 hi hj] at e
        have e' : w i 0 = false := by simpa [sides] using e
        rw [he i 0 hi hj, e', vert i 0 hi hj]
        intro h
        exact ⟨0, by decide, by simpa [sides, hit, mode] using h⟩
      | succ j ih =>
        rw [he i (j + 1) hi hj, vert i (j + 1) hi hj]
        intro h
        have h' : w i (j + 1) = true ∨ hit n bits (a 0) i (j + 1) := by
          simpa [sides, mode, hit] using h
        rcases h' with hw | hv
        · have e := hhor i hi j hj 0
          rw [he i (j + 1) hi hj, hw] at e
          obtain ⟨l, hl, hu⟩ := ih (by omega) (by simpa [sides] using e)
          exact ⟨l, by omega, hu⟩
        · exact ⟨j + 1, by omega, hv⟩
    obtain ⟨l, hl, hu⟩ := adv (2 * n - 1) (by omega) (hlr i hi 0).2
    exact ⟨l, by omega, hu⟩
  · rintro ⟨v, ht, hv⟩
    let w := fun i j => decide (∃ l < j, hit n bits v i l)
    have hw (i j : ℕ) : w i (j + 1) = (w i j || ((mode m n bits i j).mask && v j)) := by
      rw [Bool.eq_iff_iff]
      simp only [w, decide_eq_true_eq, Nat.exists_lt_succ_right, Bool.or_eq_true, Bool.and_eq_true]
      rfl
    let x := fun i j => sides (!(v j)) (!(w i j))
      (v j || (mode m n bits i j).bottom) (w i (j + 1))
    refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i _ j _
      exact ⟨v j, w i j, true, by simp only [x, Bool.and_true, hw i j]⟩
    · intro j hj k; simpa [x, sides] using ht j hj
    · intro i hi j hj k
      have hne : i + 1 ≠ m := by omega
      simp [x, sides, mode, hne]
    · intro i _ j _ k; simp [x, sides]
    · intro j _ k; simp [x, sides, mode, Nat.sub_add_cancel hm]
    · intro i hi k
      have r : w i (2 * n) = true := decide_eq_true (hv i hi)
      simp [x, sides, Nat.sub_add_cancel (show 1 ≤ 2 * n by omega), r,
        show w i 0 = false by simp [w]]

private theorem accepts_iff (φ : CNF) (n : ℕ) (hm : 0 < φ.length) (hn : 0 < n)
    (hφ : ∀ c ∈ φ, c.length ≤ n) :
    accepts φ.length n (paddedBits n φ) ↔ ∃ a, cnfSat φ a := by
  rw [accepts_grid _ _ hm hn]
  constructor
  · rintro ⟨v, ht, hv⟩
    refine ⟨List.ofFn (fun k : Fin n => v (2 * k.val)), ?_⟩
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨j, hj, hp, hvj⟩ := hv i hi
    have hk : j / 2 < n := by omega
    refine ⟨j / 2, _, (getD_paddedBits hφ hi hj).mp hp, ?_⟩
    rw [List.getElem?_ofFn, dite_eq_left hk]
    by_cases h : j % 2 = 0
    · simp [h, show 2 * (j / 2) = j by omega, hvj]
    · have e := ht _ hk
      rw [show 2 * (j / 2) + 1 = j by omega, hvj] at e
      simp [h, show v (2 * (j / 2)) = false by simpa using e]
  · rintro ⟨a, ha⟩
    let v := fun j => if j % 2 = 0 then a.getD (j / 2) false else !(a.getD (j / 2) false)
    refine ⟨v, ?_, ?_⟩
    · intro k hk
      simp [v, show (2 * k + 1) / 2 = k by omega]
    intro i hi
    obtain ⟨j, b, hj, hb⟩ := ha _ (List.getElem_mem hi)
    have h₁ := (List.getElem?_eq_some_iff.mp hj).choose
    have h₂ := hφ _ (List.getElem_mem hi)
    let k := if b then 2 * j else 2 * j + 1
    have hk : k < 2 * n := by unfold k; split <;> omega
    refine ⟨k, hk, (getD_paddedBits hφ hi hk).mpr ?_, ?_⟩
    · cases b <;> simp [k, show (2 * j + 1) / 2 = j by omega, hj]
    · cases b <;> simp [v, k, show (2 * j + 1) / 2 = j by omega, List.getD_eq_getElem?_getD, hb]

/-! ### Counting and distributing units -/

private def gate (mask n w s e o u v z : Bool) : Prop :=
  n.toNat + w.toNat + o.toNat + 2 * u.toNat = 2 ∧
  w.toNat + o.toNat + s.toNat + 2 * v.toNat = 2 ∧
  n.toNat + o.toNat + (if mask then 2 * (!e).toNat + z.toNat else e.toNat + 2 * z.toNat) = 2

private theorem gate_iff (mask n w s e : Bool) :
    (∃ o u v z, gate mask n w s e o u v z) ↔ s = n ∧ e = (w || (mask && n)) := by
  revert mask n w s e
  unfold gate
  decide +kernel

open MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar.Array (routes routes_iff)

private def Kind.allows (k : Kind) (f : Fin k.ports → Bool) : Prop :=
  match k with
  | .switch => ∃ b, ∀ i, f i = b
  | .two | .three => ∃! i, f i = true

/-- The external demands can be left vacant for the adjoining cell. -/
private structure Net where
  count : ℕ
  privateCount : ℕ
  kind : Fin count → Kind
  dest : (i : Fin count) → Fin (kind i).ports → Fin privateCount ⊕ Contact

private abbrev Net.Wire (N : Net) := (i : Fin N.count) × Fin (N.kind i).ports
private abbrev Net.Demand (N : Net) := Fin N.privateCount ⊕ Contact

private def Net.solves (N : Net) (f : Flags) : Prop :=
  ∃ b : N.Wire → Bool,
    (∀ i, (N.kind i).allows (fun j => b ⟨i, j⟩)) ∧
    ∀ d : N.Demand,
      (∑ w : N.Wire, if N.dest w.1 w.2 = d then (b w).toNat else 0) =
        Sum.elim (fun _ => 1) (fun p => (f p).toNat) d

/-! ### Embedding the incidence network -/

private def terminal (t : Mode) (c : Contact) : Point :=
  let s : ℝ := 2 * (c.2.val : ℝ) - 3
  if c.1 = 0 then
    if t.top = 0 then (s, 800) else (if t.top = 1 then 800 else -800, 600 + s)
  else if c.1 = 1 then (-800, s)
  else if c.1 = 2 then (s, -800)
  else (800, s)

private def inside (t : Mode) (p : Point) : Prop :=
  -800 < p.1 ∧ p.1 < 800 ∧ (if t.bottom then -1000 else -800) < p.2 ∧ p.2 < 800

private abbrev clean := Layout.Clean

/-! ### Square partitions -/

private abbrev Vertex (n : ℕ) := Fin n ⊕ Contact

private structure Patch where
  size : ℕ
  graph : SimpleGraph (Vertex size)

private def Patch.spans (P : Patch) (f : Flags) : Prop :=
  tiled P.graph (Sum.elim (fun _ => True) (fun c => f c = true))

private def Patch.safe (P : Patch) : Prop :=
  (∀ c d, ¬P.graph.Adj (.inr c) (.inr d)) ∧
    ∀ c d v, P.graph.Adj (.inr c) v → P.graph.Adj (.inr d) v → c = d

private def Patch.drawn (P : Patch) (t : Mode) : Prop :=
  ∃ p : Vertex P.size → Point, Function.Injective p ∧
    (∀ c, p (.inr c) = terminal t c) ∧ (∀ i, inside t (p (.inl i))) ∧
    ∀ a b c d, P.graph.Adj a b → P.graph.Adj c d →
      ({a, b} : Set _) ≠ {c, d} → clean (p a) (p b) (p c) (p d)

private abbrev Net.Body (N : Net) := (i : Fin N.count) × Fin (N.kind i).size
private abbrev Net.Inner (N : Net) :=
  N.Body ⊕ (N.Wire × Fin 32 × Fin 3) ⊕ (N.Wire × Fin 31) ⊕ Fin N.privateCount
private abbrev Net.V (N : Net) := N.Inner ⊕ Contact

private def Net.pin (N : Net) (w : N.Wire) (j : Fin 33) : N.V :=
  if h : j.val = 0 then
    .inl (.inl ⟨w.1, ⟨(N.kind w.1).core + w.2.val, by
      have aux (k : Kind) (a : ℕ) (ha : a < k.ports) : k.core + a < k.size := by
        cases k <;> simp only [Kind.ports, Kind.core, Kind.size] at * <;> omega
      exact aux _ _ w.2.isLt⟩⟩)
  else if h' : j.val = 32 then
    Sum.elim (fun i => .inl (.inr (.inr (.inr i)))) Sum.inr (N.dest w.1 w.2)
  else .inl (.inr (.inr (.inl (w, ⟨j.val - 1, by omega⟩))))

private def Net.hidden (N : Net) (w : N.Wire) (j : Fin 32) (k : Fin 3) : N.V :=
  .inl (.inr (.inl (w, j, k)))

private def Net.link (N : Net) (a b : N.V) : Prop :=
  ∃ w : N.Wire, ∃ j : Fin 32,
    (a = N.hidden w j 0 ∨ a = N.hidden w j 1) ∧
    (b = N.hidden w j 2 ∨ b = N.pin w j.castSucc ∨ b = N.pin w j.succ)

private def primitive (k : Kind) (a b : ℕ) : Prop :=
  match k with
  | .two => a < 2 ∧ 2 ≤ b
  | .three => (a < 6 ∧ b = (a + 1) % 6) ∨ (a = 6 ∧ b < 6 ∧ b % 2 = 1) ∨
      (7 ≤ a ∧ (b = 2 * (a - 7) ∨ b = (2 * (a - 7) + 2) % 6))
  | .switch => b = (a + 1) % 4

private abbrev Net.Ordering (N : Net) := (i : Fin N.count) → Equiv.Perm (Fin (N.kind i).size)

private def Net.expand (N : Net) (σ : N.Ordering) : SimpleGraph N.V :=
  SimpleGraph.fromRel fun a b => N.link a b ∨
    ∃ i u v, a = .inl (.inl ⟨i, u⟩) ∧ b = .inl (.inl ⟨i, v⟩) ∧
      primitive (N.kind i) (σ i u).val (σ i v).val

private def Net.reorders (N : Net) (σ : N.Ordering) : Prop :=
  ∀ i, N.kind i ≠ .switch → σ i = Equiv.refl _

private theorem Net.hidden_ne_pin (N : Net) (w : N.Wire) (j : Fin 32) (k : Fin 3)
    (w' : N.Wire) (l : Fin 33) : N.hidden w j k ≠ N.pin w' l := by
  unfold hidden pin
  split
  · simp
  split
  · cases N.dest w'.1 w'.2 <;> simp
  simp

private theorem Net.hidden_adj (N : Net) (σ : N.Ordering) (w : N.Wire) (j : Fin 32)
    (k : Fin 3) {v : N.V} (h : (N.expand σ).Adj (N.hidden w j k) v) :
    if k = 2 then v = N.hidden w j 0 ∨ v = N.hidden w j 1
    else v = N.hidden w j 2 ∨ v = N.pin w j.castSucc ∨ v = N.pin w j.succ := by
  rw [expand, SimpleGraph.fromRel_adj] at h
  rcases h.2 with (⟨w', j', ha, hb⟩ | ⟨i, u, z, ha, -⟩) | (⟨w', j', ha, hb⟩ | ⟨i, u, z, -, hb, -⟩)
  · simp only [hidden, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at ha
    rcases ha with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> exact hb
  · cases ha
  · rcases hb with hb | hb | hb
    · simp only [hidden, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hb
      rcases hb with ⟨rfl, rfl, rfl⟩
      exact ha
    · exact (N.hidden_ne_pin _ _ _ _ _ hb).elim
    · exact (N.hidden_ne_pin _ _ _ _ _ hb).elim
  · cases hb

/-- The two neighbors of the private degree-two vertex lie on its own square. The
opposite corner must therefore be one of the link's endpoints. -/
private theorem link_forced (N : Net) (σ : N.Ordering) (f : Flags) (next : N.V → N.V)
    (h : ∀ v, Sum.elim (fun _ => True) (fun c => f c = true) v →
      Sum.elim (fun _ => True) (fun c => f c = true) (next v) ∧ (N.expand σ).Adj v (next v) ∧
        next (next v) ≠ v ∧ next (next (next (next v))) = v)
    (w : N.Wire) (j : Fin 32) :
    let p := N.hidden w j 2
    (next p = N.hidden w j 0 ∧ next (next (next p)) = N.hidden w j 1 ∨
     next p = N.hidden w j 1 ∧ next (next (next p)) = N.hidden w j 0) ∧
    (next (next p) = N.pin w j.castSucc ∨ next (next p) = N.pin w j.succ) := by
  let p := N.hidden w j 2
  have h₀ := h p trivial
  have h₁ := h _ h₀.1
  have h₂ := h _ h₁.1
  have h₃ := h _ h₂.1
  have ha : next p = N.hidden w j 0 ∨ next p = N.hidden w j 1 :=
    N.hidden_adj σ w j 2 h₀.2.1
  have hb : next (next (next p)) = N.hidden w j 0 ∨ next (next (next p)) = N.hidden w j 1 := by
    have e := h₃.2.1.symm
    rw [h₀.2.2.2] at e
    exact N.hidden_adj σ w j 2 e
  constructor
  · have hne := h₁.2.2.1
    change next (next (next p)) ≠ next p at hne
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> first
      | exact Or.inl ⟨ha, hb⟩
      | exact Or.inr ⟨ha, hb⟩
      | exact (hne (hb.trans ha.symm)).elim
  · have e := h₁.2.1
    change (N.expand σ).Adj (next p) (next (next p)) at e
    rcases ha with ha | ha
    · rw [ha] at e
      have e' := N.hidden_adj σ w j 0 e
      rw [← ha] at e'
      exact Or.resolve_left e' h₀.2.2.1
    · rw [ha] at e
      have e' := N.hidden_adj σ w j 1 e
      rw [← ha] at e'
      exact Or.resolve_left e' h₀.2.2.1

private def Kind.occupied (k : Kind) (b : Fin k.ports → Bool) (x : Fin k.size) : Prop :=
  x.val < k.core ∨ ∃ j : Fin k.ports, x.val = k.core + j.val ∧ b j = true

private instance instDecidableOccupied (k : Kind) (b : Fin k.ports → Bool) (x : Fin k.size) :
    Decidable (k.occupied b x) := by unfold Kind.occupied; infer_instance

private def smallGraph (k : Kind) (π : Equiv.Perm (Fin k.size)) : SimpleGraph (Fin k.size) :=
  SimpleGraph.fromRel fun a b => primitive k (π a).val (π b).val

private def Kind.port (k : Kind) (j : Fin k.ports) : Fin k.size :=
  ⟨k.core + j.val, by
    have e : k.core + k.ports = k.size := by cases k <;> rfl
    have := j.isLt
    omega⟩

private theorem number_allows (k : Kind) (b : Fin k.ports → Bool)
    (h : 4 ∣ (Finset.univ.filter (k.occupied b)).card) : k.allows b := by
  let s := Finset.univ.filter (fun j => b j = true)
  let inner : Fin k.core → Fin k.size := fun j => ⟨j.val, by
    have e : k.core ≤ k.size := by cases k <;> simp [Kind.core, Kind.size]
    exact j.isLt.trans_le e⟩
  have hi : Function.Injective inner := fun _ _ he => Fin.ext (Fin.mk.inj he)
  have hp : Function.Injective k.port := by
    intro i j he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  have dis : Disjoint (Finset.univ.image inner) (s.image k.port) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, he⟩ := Finset.mem_image.mp hy
    have e : k.core + j.val = i.val := congrArg Fin.val he
    omega
  have eq : Finset.univ.filter (k.occupied b) = Finset.univ.image inner ∪ s.image k.port := by
    ext x
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, Finset.mem_filter,
      true_and, Kind.occupied, s]
    constructor
    · rintro (hx | ⟨j, e, hj⟩)
      · exact Or.inl ⟨⟨_, hx⟩, rfl⟩
      · exact Or.inr ⟨j, hj, Fin.ext e.symm⟩
    · rintro (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact Or.inl i.isLt
      · exact Or.inr ⟨j, rfl, hj⟩
  rw [eq, Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ hi,
    Finset.card_image_of_injective _ hp, Finset.card_fin] at h
  have hb : s.card ≤ k.ports := (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
  by_cases hk : k = .switch
  · have e : s.card = 0 ∨ s.card = k.ports := by
      rw [show k.core = 0 by rw [hk]; rfl] at h
      have := show k.ports = 4 by rw [hk]; rfl
      omega
    have he : ∃ v, ∀ j, b j = v := by
      rcases e with e | e
      · refine ⟨false, fun j => ?_⟩
        by_contra! h'
        have hs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using h'⟩
        simp [Finset.card_eq_zero.mp e] at hs
      · have hs := Finset.eq_of_subset_of_card_le (Finset.subset_univ s)
          (by rw [Finset.card_fin, e])
        exact ⟨true, fun j => (Finset.mem_filter.mp (hs.symm ▸ Finset.mem_univ j : j ∈ s)).2⟩
    subst k; exact he
  have hc : s.card = 1 := by
    have hh : k.core = 3 ∧ k.ports = 2 ∨ k.core = 7 ∧ k.ports = 3 := by
      cases k <;> simp_all [Kind.core, Kind.ports]
    omega
  obtain ⟨j, he⟩ := Finset.card_eq_one.mp hc
  have hu : ∃! i, b i = true := by
    have hmem (i) : b i = true ↔ i = j := by
      have : i ∈ s ↔ i = j := by rw [he, Finset.mem_singleton]
      simpa [s] using this
    exact ⟨j, (hmem j).mpr rfl, fun i => (hmem i).mp⟩
  cases k <;> first | exact hu | contradiction

private def twoTurn (p i : Fin 5) : Fin 5 := if i = 0 then 2 else if i = 2 then 1
  else if i = 1 then p else 0

private def triTurn (j : Fin 3) (i : Fin 10) : Fin 10 :=
  let a : List (Fin 10) := if j = 0 then [1, 2, 7, 4, 5, 6, 3, 0, 0, 0]
    else if j = 1 then [1, 6, 3, 4, 8, 0, 5, 0, 2, 0]
    else [9, 2, 3, 6, 5, 0, 1, 0, 0, 4]
  a.getD i.val 0

private theorem one_port (k : Kind) (j : Fin k.ports) (hk : k ≠ .switch) :
    tiled (smallGraph k (Equiv.refl _)) (fun x => x.val < k.core ∨ x.val = k.core + j.val) := by
  cases k
  · refine ⟨twoTurn ⟨3 + j.val, by have := j.isLt; simp [Kind.ports] at this; omega⟩, ?_⟩
    unfold Rotates smallGraph
    revert j
    simp only [Kind.core, Kind.size, Kind.ports, SimpleGraph.fromRel_adj, primitive]
    decide +kernel
  · refine ⟨triTurn j, ?_⟩
    unfold Rotates smallGraph
    revert j
    simp only [Kind.core, Kind.size, Kind.ports, SimpleGraph.fromRel_adj, primitive]
    decide +kernel
  · exact (hk rfl).elim

private theorem small_tiled (k : Kind) (π : Equiv.Perm (Fin k.size))
    (hp : k ≠ .switch → π = Equiv.refl _) (b : Fin k.ports → Bool) :
    tiled (smallGraph k π) (k.occupied b) ↔ k.allows b := by
  refine ⟨fun h => number_allows _ _ h.four_dvd, ?_⟩
  by_cases h : k = .switch
  · subst k
    rintro ⟨c, hc⟩
    change Equiv.Perm (Fin 4) at π
    change Fin 4 → Bool at b
    change ∀ i : Fin 4, b i = c at hc
    have occ (i : Fin 4) : Kind.occupied .switch b i ↔ c = true := by
      simp only [Kind.occupied, Kind.core, Kind.ports, hc, Nat.zero_add, Nat.not_lt_zero, false_or]
      exact ⟨fun ⟨_, _, e⟩ => e, fun e => ⟨i, rfl, e⟩⟩
    refine ⟨fun i => π.symm (π i + 1), ?_⟩
    intro i hi
    change Fin 4 at i
    refine ⟨(occ _).mpr ((occ _).mp hi), ?_, ?_, ?_⟩
    · change (SimpleGraph.fromRel (fun x y : Fin 4 => primitive .switch (π x).val (π y).val)).Adj
        i (π.symm (π i + 1))
      rw [SimpleGraph.fromRel_adj, π.apply_symm_apply]
      constructor
      · intro e
        have he := congrArg π e
        rw [π.apply_symm_apply] at he
        exact (show ∀ x : Fin 4, x ≠ x + 1 by decide) _ he
      · exact Or.inl rfl
    · simp only [π.apply_symm_apply]
      intro e
      exact (show ∀ x : Fin 4, x + 1 + 1 ≠ x by decide) _ ((π.symm_apply_eq).mp e)
    · simp only [π.apply_symm_apply]
      rw [show π i + 1 + 1 + 1 + 1 = π i from (show ∀ x : Fin 4, x + 1 + 1 + 1 + 1 = x by decide) _]
      exact π.symm_apply_apply _
  intro ha
  have one : ∃! j, b j = true := by cases k <;> first | exact ha | contradiction
  obtain ⟨j, hj, hu⟩ := one
  have he : k.occupied b = (fun x => x.val < k.core ∨ x.val = k.core + j.val) := by
    funext x; apply propext
    exact or_congr_right ⟨fun ⟨y, e, hy⟩ => by rwa [← hu y hy], fun e => ⟨j, e, hj⟩⟩
  rw [hp h, he]
  exact one_port k j h

private abbrev Net.LinkId (N : Net) := N.Wire × Fin 32

private def Net.body (N : Net) (i : Fin N.count) (x : Fin (N.kind i).size) : N.V :=
  .inl (.inl ⟨i, x⟩)

private def Net.joint (N : Net) (w : N.Wire) (j : Fin 31) : N.V :=
  .inl (.inr (.inr (.inl (w, j))))

private def Net.demand (N : Net) (d : N.Demand) : N.V :=
  Sum.elim (fun i => .inl (.inr (.inr (.inr i)))) Sum.inr d

private def Net.active (N : Net) (f : Flags) : N.V → Prop :=
  Sum.elim (fun _ => True) (fun c => f c = true)

private def Net.counts (N : Net) (f : Flags) (b : N.Wire → Bool) : Prop :=
  (∀ d, N.active f (N.demand d) ↔ ∃ w : N.Wire, b w = true ∧ N.dest w.1 w.2 = d) ∧
    ∀ u v : N.Wire, b u = true → b v = true → N.dest u.1 u.2 = N.dest v.1 v.2 → u = v

private theorem Net.solution_iff (N : Net) (f : Flags) : N.solves f ↔
    ∃ b : N.Wire → Bool, (∀ i, (N.kind i).allows (fun j => b ⟨i, j⟩)) ∧ N.counts f b := by
  unfold solves
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  let s (d : N.Demand) := Finset.univ.filter (fun w : N.Wire => b w = true ∧ N.dest w.1 w.2 = d)
  have mem (d) (w : N.Wire) : w ∈ s d ↔ b w = true ∧ N.dest w.1 w.2 = d := by simp [s]
  have eq (d : N.Demand) :
      (∑ w : N.Wire, if N.dest w.1 w.2 = d then (b w).toNat else 0) = (s d).card := by
    rw [show (s d).card = ∑ w : N.Wire, if b w = true ∧ N.dest w.1 w.2 = d then 1 else 0 by
      simp [s, Finset.sum_boole]]
    apply Finset.sum_congr rfl
    intro w _; cases e : b w <;> simp
  simp only [eq]
  let want (d : N.Demand) : ℕ := Sum.elim (fun _ => 1) (fun c => (f c).toNat) d
  have req (d : N.Demand) : N.active f (N.demand d) ↔ want d = 1 := by
    cases d <;> simp [active, demand, want]
  have bound (d : N.Demand) : want d ≤ 1 := by
    cases d with
    | inl i => exact le_rfl
    | inr c => change (f c).toNat ≤ 1; cases f c <;> decide
  change (∀ d, (s d).card = want d) ↔ _
  constructor
  · intro h
    constructor
    · intro d
      rw [req, ← h]
      simp only [← mem]
      exact ⟨fun he => Finset.card_pos.mp (by omega), fun he => by
        have := Finset.card_pos.mpr he; have := bound d; have := h d; omega⟩
    · intro u v hu hv he
      have e := Finset.card_le_one.mp ((h _).le.trans (bound (N.dest v.1 v.2)))
      exact e u ((mem _ _).mpr ⟨hu, he⟩) v ((mem _ _).mpr ⟨hv, rfl⟩)
  · rintro ⟨h, h'⟩ d
    have hl : (s d).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      obtain ⟨ha, hd⟩ := (mem _ _).mp hu
      obtain ⟨hb, he⟩ := (mem _ _).mp hv
      exact h' u v ha hb (hd.trans he.symm)
    have hx : 0 < (s d).card ↔ want d = 1 := by
      rw [Finset.card_pos, ← req, h]
      exact exists_congr fun w => mem d w
    have := bound d
    omega

private def Net.pick (N : Net) (b : N.LinkId → Bool) (l : N.LinkId) : N.V :=
  if b l then N.pin l.1 l.2.succ else N.pin l.1 l.2.castSucc

private theorem Net.pick_not_hidden (N : Net) (b : N.LinkId → Bool) (l : N.LinkId)
    (w : N.Wire) (j : Fin 32) (k : Fin 3) : N.pick b l ≠ N.hidden w j k := by
  unfold pick; split <;> exact (N.hidden_ne_pin _ _ _ _ _).symm

private theorem Net.pick_body (N : Net) (b : N.LinkId → Bool) (l : N.LinkId)
    (i : Fin N.count) (x : Fin (N.kind i).size) :
    N.pick b l = N.body i x ↔ ∃ k, l = (⟨i, k⟩, 0) ∧ b l = false ∧ x = (N.kind i).port k := by
  rcases l with ⟨⟨s, y⟩, j⟩
  have hj : j.val ≠ 32 := by omega
  have rs : N.pin ⟨s, y⟩ j.succ ≠ N.body i x := by
    simp only [pin, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
    split
    · cases N.dest s y <;> simp [body]
    · simp [body]
  cases hb : b (⟨s, y⟩, j)
  · simp only [pick, hb, Bool.false_eq_true, ↓reduceIte]
    by_cases h : j = 0
    · subst j
      change N.body s ((N.kind s).port y) = N.body i x ↔ _
      constructor
      · intro he
        simp only [body, Sum.inl.injEq, Sigma.mk.injEq] at he
        obtain ⟨rfl, h'⟩ := he
        exact ⟨y, rfl, trivial, (eq_of_heq h').symm⟩
      · rintro ⟨k, he, _, rfl⟩
        simp only [Prod.mk.injEq, Sigma.mk.injEq] at he
        obtain ⟨⟨rfl, e⟩, _⟩ := he
        obtain rfl := eq_of_heq e
        rfl
    · simp [pin, hj, h, body, show j.val ≠ 0 by omega]
  · simp [pick, hb, rs]

private theorem Net.pick_joint (N : Net) (b : N.LinkId → Bool) (l : N.LinkId)
    (w : N.Wire) (j : Fin 31) : N.pick b l = N.joint w j ↔
      (l = (w, j.castSucc) ∧ b l = true) ∨ (l = (w, j.succ) ∧ b l = false) := by
  rcases l with ⟨v, i⟩
  have hi : i.val ≠ 32 := by omega
  cases hb : b (v, i)
  · by_cases h : i.val = 0
    · simp only [pick, hb, Bool.false_eq_true, ↓reduceIte, pin, Fin.val_castSucc, h, ↓reduceDIte,
        joint, Sum.inl.injEq, reduceCtorEq, Nat.reduceAdd, Prod.mk.injEq, and_false, and_true,
        false_or, false_iff, not_and]
      intro _ e; have := congrArg Fin.val e; simp only [Fin.val_succ] at this; omega
    simp only [pick, hb, Bool.false_eq_true, ↓reduceIte, pin, Fin.val_castSucc, h, ↓reduceDIte,
      hi, joint, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Nat.reduceAdd, and_false, and_true,
      false_or, and_congr_right_iff]
    intro _; rw [Fin.ext_iff, Fin.ext_iff, Fin.val_succ]; dsimp; omega
  · by_cases h : i.val + 1 = 32
    · simp only [pick, hb, ↓reduceIte, pin, Fin.val_succ, Nat.succ_ne_zero, h]
      have he : i ≠ j.castSucc := by
        intro e; have := congrArg Fin.val e; simp only [Fin.val_castSucc] at this; omega
      cases N.dest v.1 v.2 <;> simp [joint, he]
    simp only [pick, hb, ↓reduceIte, pin, Fin.val_succ, Nat.add_eq_zero_iff, Fin.val_eq_zero_iff,
      Fin.isValue, one_ne_zero, and_false, ↓reduceDIte, h, add_tsub_cancel_right, joint,
      Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Nat.reduceAdd, and_true, Bool.true_eq_false,
      or_false, and_congr_right_iff]
    intro _; rw [Fin.ext_iff, Fin.ext_iff, Fin.val_castSucc]

private theorem Net.pick_demand (N : Net) (b : N.LinkId → Bool) (l : N.LinkId)
    (d : N.Demand) : N.pick b l = N.demand d ↔
      l.2 = 31 ∧ b l = true ∧ N.dest l.1.1 l.1.2 = d := by
  rcases l with ⟨w, j⟩
  have hj : j.val ≠ 32 := by omega
  by_cases h : j = 31
  · subst j
    cases hb : b (w, 31)
    · cases d <;> simp [pick, hb, pin, demand]
    · rw [pick, hb, ite_eq_left rfl]
      change N.demand (N.dest w.1 w.2) = N.demand d ↔ _
      cases d <;> cases N.dest w.1 w.2 <;> simp [demand]
  · have hx : j.val + 1 ≠ 32 := by omega
    cases hb : b (w, j) <;> cases d <;> by_cases e : j.val = 0 <;>
      simp [pick, hb, pin, hj, hx, demand, h, e]

private def Net.wired (N : Net) (b : N.Wire → Bool) := fun l : N.LinkId => b l.1

private theorem Net.propagate (N : Net) (b : N.LinkId → Bool) (hi : Function.Injective (N.pick b))
    (hj : ∀ w j, ∃ l, N.pick b l = N.joint w j) : b = N.wired (fun w => b (w, 0)) := by
  funext ⟨w, j⟩
  change b (w, j) = b (w, 0)
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    refine Eq.trans ?_ ih
    have h₁ : b (w, j.castSucc) = true ∨ b (w, j.succ) = false := by
      obtain ⟨l, hl⟩ := hj w j
      rcases (N.pick_joint b l w j).mp hl with ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact Or.inl h
      · exact Or.inr h
    have h₂ (ha : b (w, j.castSucc) = true) (hb : b (w, j.succ) = false) : False := by
      have e := hi (((N.pick_joint b (w, j.castSucc) w j).mpr (Or.inl ⟨rfl, ha⟩)).trans
        ((N.pick_joint b (w, j.succ) w j).mpr (Or.inr ⟨rfl, hb⟩)).symm)
      exact (Fin.castSucc_lt_succ (i := j)).ne (Prod.mk.inj e).2
    cases ha : b (w, j.castSucc) <;> cases hb : b (w, j.succ) <;> simp_all

private theorem Net.occupied_iff (N : Net) (b : N.Wire → Bool) (i : Fin N.count)
    (x : Fin (N.kind i).size) : (N.kind i).occupied (fun j => b ⟨i, j⟩) x ↔
      ∀ l, N.pick (N.wired b) l ≠ N.body i x := by
  constructor
  · intro h l he
    obtain ⟨k, rfl, hb, rfl⟩ := (N.pick_body _ _ _ _).mp he
    change b ⟨i, k⟩ = false at hb
    rcases h with h | ⟨j, e, hj⟩
    · simp [Kind.port] at h
    · have hkj : k = j := Fin.ext (Nat.add_left_cancel e)
      change b ⟨i, j⟩ = true at hj
      rw [← hkj, hb] at hj
      contradiction
  intro h
  by_cases hx : x.val < (N.kind i).core
  · exact Or.inl hx
  have e : (N.kind i).core + (N.kind i).ports = (N.kind i).size := by
    generalize N.kind i = k; cases k <;> rfl
  let k : Fin (N.kind i).ports := ⟨x.val - (N.kind i).core, by omega⟩
  have hk : x.val = (N.kind i).core + k.val := by dsimp [k]; omega
  refine Or.inr ⟨k, hk, ?_⟩
  by_contra! hb
  exact h (⟨i, k⟩, 0) ((N.pick_body _ _ _ _).mpr ⟨k, rfl, by simpa [wired] using hb, Fin.ext hk⟩)

private theorem Net.pick_demand_iff (N : Net) (b : N.Wire → Bool) (d : N.Demand) :
    (∃ l, N.pick (N.wired b) l = N.demand d) ↔
      ∃ w : N.Wire, b w = true ∧ N.dest w.1 w.2 = d := by
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l.1, ((N.pick_demand _ _ _).mp hl).2⟩
  · rintro ⟨w, hb, he⟩
    exact ⟨(w, 31), (N.pick_demand _ _ _).mpr ⟨rfl, hb, he⟩⟩

private theorem Net.pick_injective (N : Net) (b : N.Wire → Bool) (f : Flags) (h : N.counts f b) :
    Function.Injective (N.pick (N.wired b)) := by
  intro u v e
  generalize hu : N.pick (N.wired b) u = x at e
  have hv := e.symm
  rcases x with (⟨i, x⟩ | (⟨w, j, k⟩ | (⟨w, j⟩ | d))) | c
  · obtain ⟨j, rfl, _, rfl⟩ := (N.pick_body _ u i x).mp hu
    obtain ⟨k, rfl, _, eq⟩ := (N.pick_body _ v i _).mp hv
    have hj : j = k := Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
    rw [hj]
  · exact (N.pick_not_hidden _ u w j k hu).elim
  · rcases (N.pick_joint _ u w j).mp hu with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ <;>
      rcases (N.pick_joint _ v w j).mp hv with ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩ <;>
        first | rfl | (simp only [wired] at h₁ h₂; rw [h₁] at h₂; contradiction)
  · obtain ⟨hu', h₁, h₂⟩ := (N.pick_demand _ u (.inl d)).mp hu
    obtain ⟨hv', h₃, h₄⟩ := (N.pick_demand _ v (.inl d)).mp hv
    exact Prod.ext (h.2 _ _ h₁ h₃ (h₂.trans h₄.symm)) (hu'.trans hv'.symm)
  · obtain ⟨hu', h₁, h₂⟩ := (N.pick_demand _ u (.inr c)).mp hu
    obtain ⟨hv', h₃, h₄⟩ := (N.pick_demand _ v (.inr c)).mp hv
    exact Prod.ext (h.2 _ _ h₁ h₃ (h₂.trans h₄.symm)) (hu'.trans hv'.symm)

private def Net.pivot (N : Net) (l : N.LinkId) := N.hidden l.1 l.2 2

private theorem Net.pivots (N : Net) {σ : N.Ordering} {f : Flags} {g : N.V → N.V}
    (h : Rotates (N.expand σ) (N.active f) g) :
    ∃ b : N.LinkId → Bool, ∀ l, N.pick b l = g (g (N.pivot l)) := by
  classical
  let b := fun l : N.LinkId => decide (g (g (N.pivot l)) = N.pin l.1 l.2.succ)
  refine ⟨b, fun l => ?_⟩
  have hp := (link_forced N σ f g h l.1 l.2).2
  unfold pick
  split
  next hx => exact (of_decide_eq_true hx).symm
  next hx => exact (hp.resolve_right (fun e => hx (decide_eq_true e))).symm

private theorem Net.from_pivot (N : Net) {σ : N.Ordering} {f : Flags} {g : N.V → N.V}
    (h : Rotates (N.expand σ) (N.active f) g) (b : N.LinkId → Bool)
    (e : ∀ l, N.pick b l = g (g (N.pivot l))) : Function.Injective (N.pick b) := by
  rintro ⟨w, j⟩ ⟨v, k⟩ he
  rw [e, e] at he
  have ha : N.active f (N.pivot (w, j)) := trivial
  have hc : N.active f (N.pivot (v, k)) := trivial
  have eq := h.inj ha hc (h.inj (h _ ha).1 (h _ hc).1 he)
  simpa [pivot, hidden] using eq

private theorem Net.free_step (N : Net) {σ : N.Ordering} {f : Flags} {g : N.V → N.V}
    (h : Rotates (N.expand σ) (N.active f) g) (b : N.LinkId → Bool)
    (e : ∀ l, N.pick b l = g (g (N.pivot l))) {x : N.V} (ha : N.active f x)
    (ho : ∀ w j k, x ≠ N.hidden w j k) (hf : ∀ l, N.pick b l ≠ x) :
    (∀ l, N.pick b l ≠ g x) ∧
    ∃ i u v, x = N.body i u ∧ g x = N.body i v ∧ (smallGraph (N.kind i) (σ i)).Adj u v := by
  have hub (l : N.LinkId) := (link_forced N σ f g h l.1 l.2).1
  have hh (l : N.LinkId) : N.active f (N.pivot l) := trivial
  have untouched (w : N.Wire) (j : Fin 32) (k : Fin 3) (hk : k = 0 ∨ k = 1) :
      g x ≠ N.hidden w j k := by
    let l : N.LinkId := (w, j)
    have h₁ : g x ≠ g (N.pivot l) := fun he => ho w j 2 (h.inj ha (hh l) he)
    have h₃ : g x ≠ g (g (g (N.pivot l))) := fun he => hf l
      ((e l).trans (h.inj ha (h _ (h _ (hh l)).1).1 he).symm)
    rcases hub l with ⟨a, c⟩ | ⟨a, c⟩ <;> rcases hk with rfl | rfl <;>
      first | exact fun he => h₁ (he.trans a.symm) | exact fun he => h₃ (he.trans c.symm)
  constructor
  · intro l hl
    rw [e] at hl
    have he := h.inj (h _ (hh l)).1 ha hl
    rcases hub l with ⟨a, -⟩ | ⟨a, -⟩
    · exact ho _ _ 0 (he.symm.trans a)
    · exact ho _ _ 1 (he.symm.trans a)
  have hx := (h x ha).2.1
  rw [expand, SimpleGraph.fromRel_adj] at hx
  have aux (i) (u v : Fin (N.kind i).size) (he : x = N.body i u) (he' : g x = N.body i v) :
      u ≠ v := fun hh => hx.1 (he.trans ((congrArg _ hh).trans he'.symm))
  rcases hx.2 with (⟨w, j, h₁, -⟩ | ⟨i, u, v, he, he', had⟩) |
    (⟨w, j, h₁, -⟩ | ⟨i, u, v, he, he', had⟩)
  · exact (h₁.elim (ho _ _ _) (ho _ _ _)).elim
  · refine ⟨i, u, v, he, he', ?_⟩
    rw [smallGraph, SimpleGraph.fromRel_adj]
    exact ⟨aux _ _ _ he he', Or.inl had⟩
  · exact (h₁.elim (untouched _ _ 0 (Or.inl rfl)) (untouched _ _ 1 (Or.inr rfl))).elim
  · refine ⟨i, v, u, he', he, ?_⟩
    rw [smallGraph, SimpleGraph.fromRel_adj]
    exact ⟨aux _ _ _ he' he, Or.inr had⟩

private theorem Net.extract (N : Net) (σ : N.Ordering) (hs : N.reorders σ) (f : Flags)
    (ht : tiled (N.expand σ) (N.active f)) : N.solves f := by
  classical
  obtain ⟨g, h⟩ := ht
  obtain ⟨b, e⟩ := N.pivots h
  have hi := N.from_pivot h b e
  have need (x : N.V) (ha : N.active f x) (hx : ∀ w j k, x ≠ N.hidden w j k)
      (hy : ∀ i u, x ≠ N.body i u) : ∃ l, N.pick b l = x := by
    by_contra! hf
    obtain ⟨_, i, u, _, he, -⟩ := N.free_step h b e ha hx hf
    exact hy _ _ he
  have hj (w : N.Wire) (j : Fin 31) : ∃ l, N.pick b l = N.joint w j :=
    need _ trivial (fun _ _ _ he => by cases he) (fun _ _ he => by cases he)
  obtain ⟨a, ha⟩ : ∃ a, b = N.wired a := ⟨_, N.propagate b hi hj⟩
  subst b
  rw [N.solution_iff]
  refine ⟨a, ?_, ?_, ?_⟩
  · intro i
    apply (small_tiled _ _ (hs i) _).mp
    apply h.pull (N.body i) (by intro u v hh; simpa [body] using hh) _ (fun _ _ => trivial)
    intro x hx
    obtain ⟨hn, j, u, v, eq, he, hu⟩ := N.free_step h (N.wired a) e
      (x := N.body i x) trivial (fun _ _ _ hh => by cases hh) ((N.occupied_iff a i x).mp hx)
    simp only [body, Sum.inl.injEq, Sigma.mk.injEq] at eq
    obtain ⟨rfl, ee⟩ := eq
    obtain rfl := eq_of_heq ee
    exact ⟨v, (N.occupied_iff _ _ _).mpr (he ▸ hn), hu, he.symm⟩
  · intro d
    rw [← N.pick_demand_iff]
    constructor
    · intro hd
      exact need _ hd (by cases d <;> intro w j k he <;> cases he)
        (by cases d <;> intro i u he <;> cases he)
    · rintro ⟨l, hl⟩
      rw [← hl, e]
      exact (h _ (h (N.pivot l) trivial).1).1
  · intro u v hu hv he
    have h₁ := (N.pick_demand (N.wired a) (u, 31) (N.dest v.1 v.2)).mpr ⟨rfl, hu, he⟩
    have h₂ := (N.pick_demand (N.wired a) (v, 31) (N.dest v.1 v.2)).mpr ⟨rfl, hv, rfl⟩
    exact (Prod.mk.inj (hi (h₁.trans h₂.symm))).1

private def Net.linkSet (N : Net) (b : N.LinkId → Bool) (l : N.LinkId) (x : N.V) :=
  (∃ k, x = N.hidden l.1 l.2 k) ∨ x = N.pick b l

private theorem Net.link_tile (N : Net) (σ : N.Ordering) (b : N.LinkId → Bool) (l : N.LinkId) :
    tiled (N.expand σ) (N.linkSet b l) := by
  let e := fun i : Fin 4 => if h : i.val < 3 then N.hidden l.1 l.2 ⟨i.val, h⟩ else N.pick b l
  have inj : Function.Injective e := by
    intro i j he
    unfold e at he
    split at he <;> split at he
    · simp only [hidden, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
      exact Fin.ext he.2.2
    · exact (N.pick_not_hidden _ _ _ _ _ he.symm).elim
    · exact (N.pick_not_hidden _ _ _ _ _ he).elim
    · omega
  have eq : N.linkSet b l = fun x => ∃ i, True ∧ e i = x := by
    funext x; apply propext
    constructor
    · rintro (⟨k, rfl⟩ | rfl)
      · exact ⟨⟨k.val, by omega⟩, trivial, by simp [e, k.isLt]⟩
      · exact ⟨3, trivial, rfl⟩
    · rintro ⟨i, -, rfl⟩
      unfold e; split
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr rfl
  rw [eq]
  let turn (i : Fin 4) : Fin 4 := if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 1 else 0
  have edge (i j : Fin 4) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
      (N.expand σ).Adj (e i) (e j) := by
    rw [expand, SimpleGraph.fromRel_adj]
    refine ⟨inj.ne (by omega), Or.inl (Or.inl ⟨l.1, l.2, ?_, ?_⟩)⟩
    · rcases hi with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases hj with rfl | rfl
      · exact Or.inl rfl
      · right
        change N.pick b l = _ ∨ N.pick b l = _
        unfold pick; split <;> simp
  refine tiled.image e inj turn fun i _ => ⟨trivial, ?_, ?_, ?_⟩
  · rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl | rfl
    · exact edge 0 2 (Or.inl rfl) (Or.inl rfl)
    · exact edge 1 3 (Or.inr rfl) (Or.inr rfl)
    · exact (edge 1 2 (Or.inr rfl) (Or.inl rfl)).symm
    · exact (edge 0 3 (Or.inl rfl) (Or.inr rfl)).symm
  · unfold turn; revert i; decide
  · unfold turn; revert i; decide

private def Net.supplierSet (N : Net) (a : N.Wire → Bool) (i : Fin N.count) (x : N.V) :=
  ∃ u, (N.kind i).occupied (fun k => a ⟨i, k⟩) u ∧ N.body i u = x

private theorem Net.supplier_tile (N : Net) (σ : N.Ordering) (hs : N.reorders σ)
    (a : N.Wire → Bool) (i : Fin N.count) (h : (N.kind i).allows (fun j => a ⟨i, j⟩)) :
    tiled (N.expand σ) (N.supplierSet a i) := by
  obtain ⟨g, hg⟩ := (small_tiled _ _ (hs i) _).mpr h
  have hinj : Function.Injective (N.body i) := by intro u v he; simpa [body] using he
  refine tiled.image _ hinj g (fun x hx => ⟨(hg x hx).1, ?_, (hg x hx).2.2⟩)
  have he := (hg x hx).2.1
  rw [smallGraph, SimpleGraph.fromRel_adj] at he
  rw [expand, SimpleGraph.fromRel_adj]
  refine ⟨hinj.ne he.1, ?_⟩
  rcases he.2 with h₁ | h₁
  · exact Or.inl (Or.inr ⟨i, x, g x, rfl, rfl, h₁⟩)
  · exact Or.inr (Or.inr ⟨i, g x, x, rfl, rfl, h₁⟩)

private theorem Net.no_mixed (N : Net) (a : N.Wire → Bool) (i : Fin N.count) (l : N.LinkId)
    (x : N.V) (hs : N.supplierSet a i x) (hl : N.linkSet (N.wired a) l x) : False := by
  obtain ⟨u, hu, rfl⟩ := hs
  rcases hl with ⟨k, e⟩ | e
  · cases e
  · exact (N.occupied_iff a i u).mp hu l e.symm

private theorem Net.assemble_iff (N : Net) (σ : N.Ordering) (hs : N.reorders σ) (f : Flags)
    (a : N.Wire → Bool) (ha : ∀ i, (N.kind i).allows (fun j => a ⟨i, j⟩)) (h : N.counts f a) :
    tiled (N.expand σ) (N.active f) := by
  classical
  let parts := Sum.elim (N.supplierSet a) (N.linkSet (N.wired a))
  have hdemand (d : N.Demand) : N.active f (N.demand d) ↔ ∃ i, parts i (N.demand d) := by
    rw [h.1, ← N.pick_demand_iff]
    constructor
    · rintro ⟨l, he⟩; exact ⟨.inr l, Or.inr he.symm⟩
    · rintro ⟨i | l, hi⟩
      · obtain ⟨x, _, he⟩ := hi
        cases d <;> cases he
      · rcases hi with ⟨k, he⟩ | he
        · cases d <;> cases he
        · exact ⟨l, he.symm⟩
  refine tiled.glue parts ?_ ?_ ?_
  · rintro (i | l)
    · exact N.supplier_tile σ hs a i (ha i)
    · exact N.link_tile σ _ l
  · rintro ((⟨i, x⟩ | (⟨w, j, k⟩ | (⟨w, j⟩ | d))) | c)
    · refine iff_of_true trivial ?_
      by_cases e : ∃ l, N.pick (N.wired a) l = N.body i x
      · obtain ⟨l, he⟩ := e; exact ⟨.inr l, Or.inr he.symm⟩
      · exact ⟨.inl i, x, (N.occupied_iff _ _ _).mpr (not_exists.mp e), rfl⟩
    · exact iff_of_true trivial ⟨.inr (w, j), Or.inl ⟨k, rfl⟩⟩
    · refine iff_of_true trivial ?_
      cases he : a w
      · exact ⟨.inr (w, j.succ), Or.inr ((N.pick_joint _ _ _ _).mpr (Or.inr ⟨rfl, he⟩)).symm⟩
      · exact ⟨.inr (w, j.castSucc), Or.inr ((N.pick_joint _ _ _ _).mpr (Or.inl ⟨rfl, he⟩)).symm⟩
    · exact hdemand (.inl d)
    · exact hdemand (.inr c)
  · rintro (i | l) (j | r) x hx hy
    · obtain ⟨u, _, rfl⟩ := hx
      obtain ⟨v, _, e⟩ := hy
      simp only [body, Sum.inl.injEq, Sigma.mk.injEq] at e
      exact congrArg Sum.inl e.1.symm
    · exact (N.no_mixed _ _ _ _ hx hy).elim
    · exact (N.no_mixed _ _ _ _ hy hx).elim
    · change N.linkSet _ _ _ at hx hy
      rcases hx with ⟨k, rfl⟩ | rfl <;> rcases hy with ⟨m, he⟩ | he
      · simp only [hidden, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at he
        exact congrArg Sum.inr (Prod.ext he.1 he.2.1)
      · exact (N.pick_not_hidden _ _ _ _ _ he.symm).elim
      · exact (N.pick_not_hidden _ _ _ _ _ he).elim
      · exact congrArg Sum.inr (N.pick_injective _ _ h he)

private theorem expands_iff (N : Net) (σ : N.Ordering) (hs : N.reorders σ) (f : Flags) :
    tiled (N.expand σ) (Sum.elim (fun _ => True) (fun c => f c = true)) ↔ N.solves f := by
  refine ⟨N.extract σ hs f, fun h => ?_⟩
  obtain ⟨a, ha, hc⟩ := (N.solution_iff f).mp h
  exact N.assemble_iff σ hs f a ha hc

/-! ### Integer certificates for the planar charts -/

private def realPt (a : Lattice) : Point := (a.1, a.2)

private def proj (u a : Lattice) : ℤ := u.1 * a.1 + u.2 * a.2

private def sideTest (u a b c d : Lattice) : Bool :=
  let m := min (proj u c) (proj u d)
  let ok := fun p => proj u p < m ∨ (proj u p = m ∧ (p = c ∨ p = d))
  decide (ok a ∧ ok b ∧ (proj u a < m ∨ proj u b < m))

private theorem proj_mem (u : Lattice) (p : Point) (a b : Lattice)
    (h : p ∈ SimpleGraph.Segment (realPt a) (realPt b)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      (u.1 : ℝ) * p.1 + (u.2 : ℝ) * p.2 = (1 - t) * (proj u a : ℝ) + t * (proj u b : ℝ) ∧
      (t = 0 → p = realPt a) ∧ (t = 1 → p = realPt b) := by
  obtain ⟨t, ht, ht', hx, hy⟩ := h
  refine ⟨t, ht, ht', ?_, ?_, ?_⟩
  · rw [hx, hy]
    simp only [proj, realPt, Int.cast_add, Int.cast_mul]
    ring
  · rintro rfl
    exact Prod.ext (by simpa using hx) (by simpa using hy)
  · rintro rfl
    exact Prod.ext (by simpa using hx) (by simpa using hy)

private theorem clean_of_sideTest (u a b c d : Lattice) (h : sideTest u a b c d = true) :
    clean (realPt a) (realPt b) (realPt c) (realPt d) := by
  let m := min (proj u c) (proj u d)
  simp only [sideTest, decide_eq_true_eq] at h
  obtain ⟨ha, hb, hs⟩ := h
  intro p hp
  obtain ⟨t, ht, ht', he, e₀, e₁⟩ := proj_mem u p a b hp.1
  obtain ⟨s, hs₀, hs₁, he', -⟩ := proj_mem u p c d hp.2
  have hc : (m : ℝ) ≤ proj u c := by exact_mod_cast min_le_left _ _
  have hd : (m : ℝ) ≤ proj u d := by exact_mod_cast min_le_right _ _
  have hl : (m : ℝ) ≤ (1 - t) * (proj u a : ℝ) + t * (proj u b : ℝ) := by
    rw [← he, he']
    nlinarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hs₁),
      mul_le_mul_of_nonneg_left hd hs₀]
  have ha' : (proj u a : ℝ) ≤ m := by exact_mod_cast ha.elim le_of_lt (fun h => h.1.le)
  have hb' : (proj u b : ℝ) ≤ m := by exact_mod_cast hb.elim le_of_lt (fun h => h.1.le)
  have left (h : proj u a < m) : t = 1 := by
    by_contra hn
    have hx : (proj u a : ℝ) < m := by exact_mod_cast h
    nlinarith only [hl, mul_lt_mul_of_pos_left hx (sub_pos.mpr (lt_of_le_of_ne ht' hn)),
      mul_le_mul_of_nonneg_left hb' ht]
  have right (h : proj u b < m) : t = 0 := by
    by_contra hn
    have hx : (proj u b : ℝ) < m := by exact_mod_cast h
    nlinarith only [hl, mul_lt_mul_of_pos_left hx (lt_of_le_of_ne ht (Ne.symm hn)),
      mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr ht')]
  rcases hs with h | h
  · have ht1 := left h
    have eq := (hb.resolve_left (fun hb => zero_ne_one ((right hb).symm.trans ht1))).2
    rw [e₁ ht1]
    exact ⟨Or.inr rfl, eq.imp (congrArg realPt) (congrArg realPt)⟩
  · have ht0 := right h
    have eq := (ha.resolve_left (fun ha => zero_ne_one (ht0.symm.trans (left ha)))).2
    rw [e₀ ht0]
    exact ⟨Or.inl rfl, eq.imp (congrArg realPt) (congrArg realPt)⟩

private def sidesTest (a b c d : Lattice) : Bool :=
  [(1, 0), (0, 1), (-1, 0), (0, -1), (c.2 - d.2, d.1 - c.1), (d.2 - c.2, c.1 - d.1)].any
    fun u => sideTest u a b c d

private def pairTest (a b c d : Lattice) : Bool := sidesTest a b c d || sidesTest c d a b

private theorem clean_of_pairTest (a b c d : Lattice) (h : pairTest a b c d = true) :
    clean (realPt a) (realPt b) (realPt c) (realPt d) := by
  simp only [pairTest, Bool.or_eq_true, sidesTest, List.any_eq_true] at h
  rcases h with ⟨u, -, h⟩ | ⟨u, -, h⟩
  · exact clean_of_sideTest u a b c d h
  · intro p hp
    exact And.symm (clean_of_sideTest u c d a b h (And.symm hp))

private def hexEdges : List (Fin 10 × Fin 10) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (6, 1), (6, 3), (6, 5),
    (7, 0), (7, 2), (8, 2), (8, 4), (9, 4), (9, 0)]

private theorem hex_edges (a b : Fin 10) :
    primitive .three a.val b.val ↔ (a, b) ∈ hexEdges := by
  change ((a.val < 6 ∧ b.val = (a.val + 1) % 6) ∨
    (a.val = 6 ∧ b.val < 6 ∧ b.val % 2 = 1) ∨
    (7 ≤ a.val ∧ (b.val = 2 * (a.val - 7) ∨ b.val = (2 * (a.val - 7) + 2) % 6))) ↔ _
  revert a b
  decide +kernel

private theorem hex_inside :
    (∀ i j : Fin 10, hex i = hex j → i = j) ∧
    ∀ i, 0 ≤ (hex i).1 ∧ 0 ≤ (hex i).2 ∧ (hex i).1 + (hex i).2 ≤ 12 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
-- Check all pairs of disjointly indexed selector edges in the integer drawing.
private theorem hex_clean {a b c d : Fin 10} (h : primitive .three a.val b.val)
    (h' : primitive .three c.val d.val) (hne : (a, b) ≠ (c, d)) :
    clean (realPt (hex a)) (realPt (hex b)) (realPt (hex c)) (realPt (hex d)) := by
  have cert : (hexEdges.all fun e => hexEdges.all fun e' =>
      e == e' || pairTest (hex e.1) (hex e.2) (hex e'.1) (hex e'.2)) = true := by decide +kernel
  simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at cert
  exact clean_of_pairTest _ _ _ _ ((cert _ ((hex_edges _ _).mp h) _
    ((hex_edges _ _).mp h')).resolve_left hne)

private def checkedArms : List Arm → Bool
  | [] => true
  | a :: as => a.1 != a.2 && (as.all fun b => pairTest a.1 a.2 b.1 b.2) && checkedArms as

private theorem checkedArms_clean {as : List Arm} (h : checkedArms as = true) :
    as.Pairwise (fun a b => clean (realPt a.1) (realPt a.2) (realPt b.1) (realPt b.2)) := by
  induction as with
  | nil => exact .nil
  | cons a as ih =>
    simp only [checkedArms, Bool.and_eq_true, List.all_eq_true] at h
    exact .cons (fun b hb => clean_of_pairTest _ _ _ _ (h.1.2 b hb)) (ih h.2)

private theorem checkedDrawing {as : List Arm} (h : checkedArms as = true) :
    Layout.Drawing {e | e ∈ as} := by
  induction as with
  | nil => simp [Layout.Drawing]
  | cons a as ih =>
    simp only [checkedArms, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    obtain ⟨⟨ha, hb⟩, hs⟩ := h
    have hd := ih hs
    constructor
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ha
      · exact hd.1 _ he
    · intro e he₀ f hf₀ hn
      rcases List.mem_cons.mp he₀ with rfl | he <;> rcases List.mem_cons.mp hf₀ with rfl | hf
      · exact (hn rfl).elim
      · exact clean_of_pairTest _ _ _ _ (hb _ hf)
      · exact Layout.Clean.exchange (clean_of_pairTest _ _ _ _ (hb _ he))
      · exact hd.2 e he f hf hn

private def chartArms (legs : List Arm) : List Arm :=
  legs.flatMap fun e =>
    let path := turn (rankAt legs e) (ray e)
    path.zip path.tail

private def validRay (e : Arm) : Bool :=
  let d := max |e.2.1 - e.1.1| |e.2.2 - e.1.2|
  decide (2000 < d ∧ radiusUnit % d = 0 ∧
    ((ray e).2 = radiusUnit → (10 * (ray e).1 < radiusUnit ∨ radiusUnit < 5 * (ray e).1)))

private def validRouter (legs : List Arm) : Bool :=
  (legs.all validRay) && ([4, 8, 12, 20].contains legs.length) &&
    ((chartArms legs).all fun e => decide (Layout.InBox (0, 0) (80 * radiusUnit) e ∧
      Layout.Beyond (0, 0) (40 * radiusUnit) e)) && checkedArms (chartArms legs)

/-- A top-row turn changes only the north router. The mask affects the east signal,
the third counter, and its auxiliary bit. -/
private def distinctRouters : List (List Arm) :=
  (List.range 11).map (legsAt (corridors false 0)) ++
    [legsAt (corridors false 1) 0, legsAt (corridors false 2) 0] ++
    [3, 7, 10].map (legsAt (corridors true 0))

set_option maxHeartbeats 5000000 in
-- Enumerate the eleven centers for each of the six configurations.
private theorem router_mem (flag : Bool) (top : Fin 3) (i : Fin 11) :
    legsAt (corridors flag top) i.val ∈ distinctRouters := by
  revert flag top i
  decide +kernel

set_option maxHeartbeats 24000000 in
-- Each router requires pairwise separation tests for the segments of all its turns.
private theorem router_test (flag : Bool) (top : Fin 3) (i : Fin 11) :
    validRouter (legsAt (corridors flag top) i.val) = true := by
  have h : distinctRouters.all validRouter = true := by decide +kernel
  exact List.all_eq_true.mp h _ (router_mem flag top i)

/-! ### One outer chart for each of the six possible modes -/

private def world (i : Fin 11) := stretch unitScale (center i.val)

private def trim (e : Arm) : Arm :=
  (stretch (unitScale / 1000) e.1 + stretch 80 (ray e), stretch (unitScale / 1000) e.2)

private def outer (flag : Bool) (top : Fin 3) := (corridors flag top).map trim

private def collar (b : Bool) (t : Fin 3) (i : Fin 11) : Set Arm :=
  {e | e ∈ chartArms (legsAt (corridors b t) i.val)}

private theorem apart_world (i j : Fin 11) (h : i ≠ j) :
    Layout.Apart (world i) (world j) (80 * radiusUnit) := by
  revert i j
  decide +kernel

set_option maxHeartbeats 20000000 in
-- Test each pair of trimmed arms and their clearance from the eleven boxes.
private theorem outer_test (flag : Bool) (top : Fin 3) :
    checkedArms (outer flag top) = true ∧
    ((outer flag top).all fun e => decide (Layout.InBox (0, 0) (800 * unitScale) e ∧
      ∀ i, Layout.Beyond (world i) (80 * radiusUnit) e)) = true := by
  revert flag top
  decide +kernel

private def pane (insideChart : Fin 11 → Set Arm) (b : Bool) (t : Fin 3) (i : Fin 11) : Set Arm :=
  Layout.put (world i) 1 '' (insideChart i ∪ collar b t i)

private def glued (insideChart : Fin 11 → Set Arm) (b : Bool) (t : Fin 3) : Set Arm :=
  (⋃ i, pane insideChart b t i) ∪ {e | e ∈ outer b t}

private theorem glue_collars (b : Bool) (t : Fin 3) (insideChart : Fin 11 → Set Arm)
    (draw : ∀ i, Layout.Drawing (insideChart i))
    (fits : ∀ i, ∀ e ∈ insideChart i, Layout.InBox (0, 0) unitScale e) :
    Layout.Drawing (glued insideChart b t) := by
  have rt (i : Fin 11) := router_test b t i
  simp only [validRouter, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at rt
  have inbox (i : Fin 11) (e : Arm) (h : e ∈ pane insideChart b t i) :
      Layout.InBox (world i) (80 * radiusUnit) e := by
    obtain ⟨u, hu, rfl⟩ := h
    have he : Layout.InBox (0, 0) (80 * radiusUnit) u := by
      rcases hu with hu | hu
      · intro k
        have hh := fits i u hu k
        have hk : unitScale < 80 * radiusUnit := by decide
        exact ⟨by omega, by omega, Or.inl (by omega)⟩
      · exact ((rt i).1.2 u hu).1
    simpa only [one_mul] using he.put (world i) 1 (by decide)
  refine Layout.glue_boxes world _ _ _ ?_ (checkedDrawing (outer_test b t).1) inbox ?_ ?_
  · intro i
    have c : Layout.Drawing (collar b t i) := checkedDrawing (rt i).2
    exact ((draw i).glue c (fits i) (fun e he => ((rt i).1.2 e he).2)).put _ _ (by decide)
  · intro i j hn e he
    exact (inbox i e he).beyond (apart_world i j hn)
  · intro i e he
    exact (of_decide_eq_true (List.all_eq_true.mp (outer_test b t).2 e he)).2 i

/-! ### The counting array, in units of 1/24000 of a chart radius -/

private def forkShape (last : Bool) : List Arm :=
  let north := [((-12, 12), (-36, 36)), ((12, 12), (36, 36))]
  if last then
    north ++ [(0, 8), (0, 16)].flatMap fun a => [(a, (0, 12)), (a, (-12, 12)), (a, (12, 12))]
  else
    ((-12, -12), (-36, -36)) :: north ++ hexEdges.map fun (a, b) => (threeSite a, threeSite b)

private abbrev SiteIndex := Fin 20 × Fin 8

private def forkCenter (v : SiteIndex) : Lattice :=
  (2676 + 72 * (v.1.val : ℤ), 23928 - 72 * (v.2.val : ℤ))

private def forkAt (v : SiteIndex) : Set Arm :=
  Layout.put (forkCenter v) 1 '' {e | e ∈ forkShape (v.2 == 7)}

private def taps : List Arm := (List.range 20).map fun j =>
  let x := 2640 + 72 * (j : ℤ)
  ((x, 24000), (x, 23964))

private def arrayChart : Set Arm := (⋃ v, forkAt v) ∪ {e | e ∈ taps}

private theorem fork_check (b : Bool) : checkedArms (forkShape b) = true ∧
    ∀ e ∈ forkShape b, Layout.InBox (0, 0) 36 e := by
  revert b
  decide +kernel

private theorem fork_box (v : SiteIndex) (e : Arm) (he : e ∈ forkAt v) :
    Layout.InBox (forkCenter v) 36 e := by
  obtain ⟨p, hp, rfl⟩ := he
  simpa only [one_mul] using ((fork_check _).2 p hp).put (forkCenter v) 1 (by decide)

private theorem array_drawing : Layout.Drawing arrayChart := by
  refine Layout.glue_boxes forkCenter 36 forkAt _ ?_
    (checkedDrawing (as := taps) (by decide +kernel)) fork_box ?_ ?_
  · intro v
    exact (checkedDrawing (fork_check _).1).put _ 1 (by decide)
  · intro v w h e he
    apply (fork_box v e he).beyond
    simp only [Layout.Apart, forkCenter]
    by_contra hh
    apply h
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro v e he
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp he
    refine ⟨2, ?_⟩
    norm_num [forkCenter, Layout.coord]
    omega

private theorem array_box (e : Arm) (he : e ∈ arrayChart) : Layout.InBox (0, 0) 24000 e := by
  rcases he with h | h
  · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp h
    intro k
    have hk := fork_box v e hv k
    have bound : Layout.coord k (forkCenter v) + 36 ≤ Layout.coord k (0, 0) + 24000 := by
      unfold Layout.coord forkCenter
      split_ifs <;> omega
    exact ⟨hk.1.trans bound, hk.2.1.trans bound, hk.2.2.imp (·.trans_le bound) (·.trans_le bound)⟩
  · exact (show ∀ e ∈ taps, Layout.InBox (0, 0) 24000 e by decide +kernel) e h

private def counterChart := Layout.put (0, 0) (unitScale / 24000) '' arrayChart

private theorem counter_chart : Layout.Drawing counterChart ∧
    ∀ e ∈ counterChart, Layout.InBox (0, 0) unitScale e := by
  have hpos : 0 < unitScale / 24000 := by decide
  refine ⟨array_drawing.put _ _ hpos, ?_⟩
  rintro e ⟨u, hu, rfl⟩
  have h := (array_box u hu).put (0, 0) _ hpos
  rwa [show unitScale / 24000 * 24000 = unitScale by decide] at h

/-! ### The signal distributors -/

/-- Truncate a fan at four private ports and join them in cyclic order. -/
private def switchAt (o a b c d : Lattice) (i j k l : ℤ) : List Arm :=
  let x := spoke o a i
  let y := spoke o b j
  let z := spoke o c k
  let w := spoke o d l
  [(x, y), (y, z), (z, w), (w, x), (x, stretch 100 a), (y, stretch 100 b),
    (z, stretch 100 c), (w, stretch 100 d)]

private def prong (x : ℤ) := switchAt (x, -16) (x - 4, -12) (x, -12) (x + 4, -12) (x, -20)
  15 25 15 15

private def sources (r : Fin 3) : List Arm :=
  if r = 0 then switchAt (6, -16) (0, -12) (4, -12) (8, -12) (12, -12) 12 25 25 12
  else if r = 1 then
    prong 4 ++ prong 24 ++
    switchAt (14, -16) (12, -12) (16, -12) (15, -20) (13, -20) 20 20 20 20 ++
    switchAt (14, -28) (4, -20) (13, -20) (15, -20) (24, -20) 8 20 20 8
  else
    prong 4 ++ prong 16 ++ prong 28 ++ prong 40 ++
    switchAt (22, -28) (4, -20) (16, -20) (28, -20) (40, -20) 8 16 16 8

private def pairSign (j : ℕ) (neg : Bool) : List Arm :=
  let x := 8 * (j : ℤ)
  if neg then
    switchAt (x + 2, -8) (x, -12) (x + 4, -12) (x + 4, 0) (x, 0) 20 20 20 20
  else
    [((100 * x, -1200), (100 * x, 0)), ((100 * (x + 4), -1200), (100 * (x + 4), 0))]

private def distributor (r : Fin 3) (signs : ℕ → Bool) : List Arm :=
  let raw := sources r ++ (List.range (2 * (r.val + 1))).flatMap fun j => pairSign j (signs (j / 2))
  raw.map (Layout.put (44000, 400000) 3)

private def branchChart (r : Fin 3) (signs : ℕ → Bool) :=
  Layout.put (0, 0) (unitScale / 400000) '' {e | e ∈ distributor r signs}

set_option maxHeartbeats 12000000 in
-- Check all possible sizes and sign patterns of a distributor.
private theorem branch_check (r : Fin 3) (a b c : Bool) :
    checkedArms (distributor r (bits3 a b c)) = true ∧
    ((distributor r (bits3 a b c)).all fun e => decide (Layout.InBox (0, 0) 400000 e)) = true := by
  revert r a b c
  decide +kernel

private theorem branch_chart (r : Fin 3) (a b c : Bool) :
    Layout.Drawing (branchChart r (bits3 a b c)) ∧
    ∀ e ∈ branchChart r (bits3 a b c), Layout.InBox (0, 0) unitScale e := by
  have hpos : 0 < unitScale / 400000 := by decide
  have h := branch_check r a b c
  refine ⟨(checkedDrawing h.1).put _ _ hpos, ?_⟩
  rintro e ⟨u, hu, rfl⟩
  have he := (of_decide_eq_true (List.all_eq_true.mp h.2 u hu)).put (0, 0) _ hpos
  rwa [show unitScale / 400000 * 400000 = unitScale by decide] at he

private def innerChart (t : Mode) (i : Fin 11) : Set Arm :=
  if i = 0 then branchChart 2 (bits3 (t.top == 1) false (t.top != 1))
  else if i = 1 then branchChart 2 (bits3 false false true)
  else if i = 3 ∧ t.mask then branchChart 2 (bits3 false true true)
  else if i = 4 then branchChart 2 (bits3 false false false)
  else if 5 ≤ i.val ∧ i.val ≤ 7 then counterChart
  else if i = 10 ∧ t.mask then branchChart 0 (bits3 false false false)
  else branchChart 1 (bits3 false false false)

private theorem inner_good (t : Mode) (i : Fin 11) : Layout.Drawing (innerChart t i) ∧
    ∀ e ∈ innerChart t i, Layout.InBox (0, 0) unitScale e := by
  unfold innerChart
  split_ifs <;> first | apply branch_chart | exact counter_chart

private theorem joined_chart (t : Mode) :
    Layout.Drawing (glued (innerChart t) t.mask t.top) :=
  glue_collars _ _ _ (fun i => (inner_good t i).1) (fun i => (inner_good t i).2)

private def cap : List Arm :=
  (switchAt (0, -900) (-3, -800) (-1, -800) (1, -800) (3, -800) 12 25 25 12).map
    (Layout.put (0, 0) (unitScale / 100))

private def picture (t : Mode) : Set Arm :=
  glued (innerChart t) t.mask t.top ∪ {e | t.bottom = true ∧ e ∈ cap}

private theorem picture_drawing (t : Mode) : Layout.Drawing (picture t) := by
  have c : checkedArms cap = true ∧ ∀ e ∈ cap, Layout.Beyond (0, 0) (800 * unitScale) e := by
    decide +kernel
  have hd := checkedDrawing c.1
  refine (joined_chart t).glue ?_ ?_ (fun e he => c.2 e he.2)
  · exact ⟨fun e he => hd.1 e he.2, fun e he f hf => hd.2 e he.2 f hf.2⟩
  intro e he
  rcases he with he | he
  · obtain ⟨i, u, hu, rfl⟩ := Set.mem_iUnion.mp he
    have hh : Layout.InBox (0, 0) (80 * radiusUnit) u := by
      rcases hu with hu | hu
      · intro k
        have hk := (inner_good t i).2 u hu k
        have hx : unitScale < 80 * radiusUnit := by decide
        exact ⟨by omega, by omega, Or.inl (by omega)⟩
      · have rt := router_test t.mask t.top i
        simp only [validRouter, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at rt
        exact (rt.1.2 u hu).1
    intro k
    have hv := hh.put (world i) 1 (by decide) k
    have bound (j : Fin 11) (z : Fin 4) : Layout.coord z (world j) + 1 * (80 * radiusUnit) <
        Layout.coord z (0, 0) + 800 * unitScale := by revert j z; decide +kernel
    have hm := bound i k
    exact ⟨by omega, by omega, Or.inl (by omega)⟩
  · exact (of_decide_eq_true (List.all_eq_true.mp (outer_test t.mask t.top).2 e he)).1

/-! ### From a drawing with sockets to a drawing with the link diamonds -/

private def diamond (k : Fin 5) : Lattice :=
  [(0, 1), (0, -1), (0, 0), (-1, 0), (1, 0)][k.val]

private theorem diamond_clean (k l r s : Fin 5) (h : Layout.Join true k l)
    (h' : Layout.Join true r s) (hn : (k, l) ≠ (r, s)) :
    clean (Layout.reference k) (Layout.reference l) (Layout.reference r) (Layout.reference s) := by
  have eq (i : Fin 5) : Layout.reference i = realPt (diamond i) := by
    rcases show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Layout.reference, realPt, diamond]
  rw [eq, eq, eq, eq]
  apply clean_of_pairTest
  change k.val < 2 ∧ 2 ≤ l.val at h
  change r.val < 2 ∧ 2 ≤ s.val at h'
  revert k l r s
  decide +kernel

private abbrev Net.Bone (N : Net) (σ : N.Ordering) :=
  (N.Wire × Fin 32) ⊕ {e : N.Body × N.Body // ∃ i u v, e.1 = ⟨i, u⟩ ∧ e.2 = ⟨i, v⟩ ∧
    primitive (N.kind i) (σ i u).val (σ i v).val}

private def Net.socket (N : Net) {σ : N.Ordering} (e : N.Bone σ) (k : Fin 5) : N.V :=
  match e with
  | .inl (w, j) =>
    if h : k.val < 3 then N.hidden w j ⟨k.val, h⟩
    else if k = 3 then N.pin w j.castSucc else N.pin w j.succ
  | .inr e => .inl (.inl (if k = 3 then e.val.1 else e.val.2))

private theorem Net.socket_private (N : Net) {σ : N.Ordering} (e : N.Bone σ) (k : Fin 5)
    (w : N.Wire) (j : Fin 32) (l : Fin 3) (h : N.socket e k = N.hidden w j l) :
    e = .inl (w, j) ∧ k.val = l.val := by
  rcases e with ⟨w', j'⟩ | b
  · simp only [socket] at h
    split at h
    · simp only [hidden, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      exact ⟨by rw [h.1, h.2.1], congrArg Fin.val h.2.2⟩
    split at h <;> exact (N.hidden_ne_pin _ _ _ _ _ h.symm).elim
  · cases h

private theorem Net.socket_unique (N : Net) (σ : N.Ordering) (i j : N.Bone σ) (k l : Fin 5)
    (hk : Layout.Present i.isLeft k) (hl : Layout.Present j.isLeft l)
    (he : N.socket i k = N.socket j l) :
    (i = j ∧ k = l) ∨ (3 ≤ k.val ∧ 3 ≤ l.val) := by
  have aux (i j : N.Bone σ) (k l : Fin 5) (hk : Layout.Present i.isLeft k)
      (he : N.socket i k = N.socket j l) (h : k.val < 3) : j = i ∧ l = k := by
    rcases i with ⟨w, t⟩ | e
    · have hp : N.socket j l = N.hidden w t ⟨k.val, h⟩ := by
        rw [← he]; simp [socket, h]
      have hr := N.socket_private _ _ _ _ _ hp
      exact ⟨hr.1, Fin.ext hr.2⟩
    · simp [Layout.Present, h.not_ge] at hk
  by_cases h : k.val < 3
  · obtain ⟨rfl, rfl⟩ := aux i j k l hk he h; exact Or.inl ⟨rfl, rfl⟩
  by_cases h' : l.val < 3
  · exact Or.inl (aux j i l k hl he.symm h')
  exact Or.inr ⟨le_of_not_gt h, le_of_not_gt h'⟩

private def Net.raw (N : Net) (σ : N.Ordering) (a b : N.V) : Prop :=
  N.link a b ∨ ∃ i u v, a = .inl (.inl ⟨i, u⟩) ∧ b = .inl (.inl ⟨i, v⟩) ∧
    primitive (N.kind i) (σ i u).val (σ i v).val

private theorem Net.raw_socket (N : Net) (σ : N.Ordering) (a b : N.V) (h : N.raw σ a b) :
    ∃ (e : N.Bone σ) (k l : Fin 5), Layout.Join e.isLeft k l ∧
      a = N.socket e k ∧ b = N.socket e l := by
  rcases h with ⟨w, j, h, h'⟩ | ⟨i, u, v, rfl, rfl, h⟩
  · refine ⟨.inl (w, j), ?_⟩
    rcases h with rfl | rfl <;> rcases h' with rfl | rfl | rfl
    · exact ⟨0, 2, by simp [Layout.Join, Sum.isLeft], rfl, rfl⟩
    · exact ⟨0, 3, by simp [Layout.Join, Sum.isLeft], rfl, rfl⟩
    · exact ⟨0, 4, by simp [Layout.Join, Sum.isLeft], rfl, rfl⟩
    · exact ⟨1, 2, by simp [Layout.Join, Sum.isLeft], rfl, rfl⟩
    · exact ⟨1, 3, by simp [Layout.Join, Sum.isLeft], rfl, rfl⟩
    · exact ⟨1, 4, by simp [Layout.Join, Sum.isLeft], rfl, rfl⟩
  · exact ⟨.inr ⟨(⟨i, u⟩, ⟨i, v⟩), i, u, v, rfl, rfl, h⟩, 3, 4,
      by simp [Layout.Join, Sum.isLeft], rfl, rfl⟩

private theorem Net.left_internal (N : Net) (w : N.Wire) (j : Fin 32) (c : Contact) :
    N.pin w j.castSucc ≠ .inr c := by
  have h : j.castSucc.val ≠ 32 := by simp; omega
  simp [pin, show j.val ≠ 32 by omega]
  split <;> simp

private theorem Net.at_contact (N : Net) (σ : N.Ordering) (c : Contact) (v : N.V)
    (h : (N.expand σ).Adj (.inr c) v) :
    ∃ w j k, v = N.hidden w j k ∧ N.pin w j.succ = .inr c := by
  rw [expand, SimpleGraph.fromRel_adj] at h
  rcases h.2 with (⟨w, j, h, -⟩ | ⟨i, u, z, he, -⟩) | (⟨w, j, h, hp⟩ | ⟨i, u, z, -, he, -⟩)
  · rcases h with h | h <;> cases h
  · cases he
  · rcases hp with he | he | he
    · cases he
    · exact (N.left_internal _ _ _ he.symm).elim
    · rcases h with h | h
      · exact ⟨w, j, 0, h, he.symm⟩
      · exact ⟨w, j, 1, h, he.symm⟩
  · cases he

/-- A drawing before the 32 links of each wire are thickened. Every supplier already
occupies its own chart. The centerline of each link is a single straight segment. -/
private structure Net.Frame (N : Net) (t : Mode) (σ : N.Ordering) where
  pos : N.V → Point
  cover : ∀ v, ∃ (i : N.Bone σ) (k : Fin 5), Layout.Present i.isLeft k ∧ N.socket i k = v
  ends : ∀ i j : N.Bone σ, ∀ k l : Fin 5, 3 ≤ k.val → 3 ≤ l.val →
    pos (N.socket i k) = pos (N.socket j l) → N.socket i k = N.socket j l
  ne : ∀ i : N.Bone σ, pos (N.socket i 3) ≠ pos (N.socket i 4)
  clear : ∀ i j : N.Bone σ, i ≠ j → clean (pos (N.socket i 3)) (pos (N.socket i 4))
    (pos (N.socket j 3)) (pos (N.socket j 4))
  mid : ∀ i : N.Bone σ, inside t ((1 / 2 : ℝ) • pos (N.socket i 3) +
    (1 / 2 : ℝ) • pos (N.socket i 4))
  boundary : ∀ c, pos (.inr c) = terminal t c
  region : ∀ i : N.Inner, inside t (pos (.inl i))

/-! ### Correspondence between the schematic wires and their 32 links -/

private abbrev Net.front (N : Net) (w : N.Wire) (i : Fin 32) : N.V := N.pin w i.castSucc

private def Net.exitAt (N : Net) (w : N.Wire) (i : Fin 32) (b : ℕ) : N.V :=
  if i.val < b then N.pin w i.succ else N.pin w 32

private theorem Net.front_inj (N : Net) (w v : N.Wire) (i j : Fin 32)
    (h : N.front w i = N.front v j) : w = v ∧ i = j := by
  rcases w with ⟨s, k⟩
  rcases v with ⟨t, l⟩
  have hi : i.val ≠ 32 := by omega
  have hj : j.val ≠ 32 := by omega
  simp only [front, pin, Fin.val_castSucc, hi, hj, ↓reduceDIte] at h
  split at h <;> split at h
  · simp only [Sum.inl.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have he := congrArg Fin.val (eq_of_heq h)
    simp only [Nat.add_right_inj] at he
    exact ⟨by rw [Fin.ext he], Fin.ext (by omega)⟩
  · cases h
  · cases h
  · simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, Fin.ext (by omega)⟩

private theorem Net.exit_ne_body (N : Net) (w : N.Wire) (i : Fin 32) (b : ℕ) (x : N.Body) :
    N.exitAt w i b ≠ .inl (.inl x) := by
  unfold exitAt
  split
  · simp only [pin, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
    split
    · cases N.dest w.1 w.2 <;> simp
    · simp
  · simp only [pin, show (32 : Fin 33).val = 32 by rfl, ↓reduceDIte]
    cases N.dest w.1 w.2 <;> simp

private theorem Net.exit_eq_front (N : Net) (w v : N.Wire) (i j : Fin 32) (b : ℕ) (hb : b < 32)
    (h : N.exitAt w i b = N.front v j) : i.val < j.val := by
  unfold exitAt at h
  split at h
  · let k : Fin 32 := ⟨i.val + 1, by omega⟩
    have eq : i.succ = k.castSucc := Fin.ext rfl
    rw [eq] at h
    have he := (N.front_inj _ _ _ _ h).2
    rw [← he]; exact Nat.lt_succ_self _
  · have hj : j.val ≠ 32 := by omega
    simp only [front, pin, Fin.val_castSucc, hj, show (32 : Fin 33).val = 32 by rfl,
      Nat.succ_ne_zero, ↓reduceDIte] at h
    cases hx : N.dest w.1 w.2 <;> rw [hx] at h <;> split at h <;> cases h

private theorem primitive_asymm (k : Kind) (a b : Fin k.size) :
    primitive k a.val b.val → ¬primitive k b.val a.val := by
  cases k <;> simp only [primitive, Kind.size] at * <;> omega

private structure Net.Plan (N : Net) where
  bend : N.Wire → ℕ
  bound : ∀ w, bend w < 32
  point : N.V → Lattice

private def Net.Plan.route {N : Net} (p : N.Plan) (w : N.Wire) (i : ℕ) :=
  p.point (N.pin w ⟨min i 32, by omega⟩)

private def Net.Plan.vis {N : Net} (p : N.Plan) : N.V → Prop
  | .inl (.inr (.inl _)) => False
  | .inl (.inr (.inr (.inl (w, j)))) => j.val + 1 ≤ p.bend w
  | _ => True

private def Net.Plan.markAt {N : Net} (p : N.Plan) (v : N.V) : Layout.Mark :=
  match v with
  | .inl (.inr (.inr (.inl (w, j)))) => Layout.atKnot (p.route w) (p.bend w) (j.val + 1)
  | x => .site (p.point x)

private def Net.Plan.slice {N : Net} (p : N.Plan) {σ : N.Ordering} (i : N.Bone σ) : Layout.Slice :=
  match i with
  | .inl (w, j) => Layout.sectionAt (p.route w) (p.bend w) j
  | .inr e => ⟨(p.point (.inl (.inl e.val.1)), p.point (.inl (.inl e.val.2))), 1, 0, by decide⟩

private def Net.Plan.lead {N : Net} (p : N.Plan) {σ : N.Ordering} (i : N.Bone σ) : N.V :=
  match i with
  | .inl (w, j) => N.front w ⟨min j.val (p.bend w), by omega⟩
  | .inr e => .inl (.inl e.val.1)

private def Net.Plan.trail {N : Net} (p : N.Plan) {σ : N.Ordering} (i : N.Bone σ) : N.V :=
  match i with
  | .inl (w, j) => N.exitAt w j (p.bend w)
  | .inr e => .inl (.inl e.val.2)

private theorem Net.Plan.route_at {N : Net} (p : N.Plan) (w : N.Wire) (j : Fin 33) :
    p.route w j.val = p.point (N.pin w j) := by
  unfold route
  rw [show (⟨min j.val 32, by omega⟩ : Fin 33) = j from Fin.ext (min_eq_left (by omega))]

private theorem Net.Plan.pin_at {N : Net} (p : N.Plan) (w : N.Wire) (j : Fin 33) :
    p.markAt (N.pin w j) = Layout.atKnot (p.route w) (p.bend w) j.val := by
  by_cases h : j.val = 0
  · rw [Layout.atKnot, ite_eq_left (show j.val ≤ p.bend w by omega), p.route_at]
    simp [pin, h, markAt]
  by_cases he : j.val = 32
  · have e : j = 32 := Fin.ext he
    subst j
    rw [show (32 : Fin 33).val = 32 by rfl, Layout.atKnot_last _ (p.bound w)]
    change _ = Layout.Mark.site (p.route w (32 : Fin 33).val)
    rw [p.route_at]
    simp only [pin, show (32 : Fin 33).val = 32 by rfl, Nat.succ_ne_zero, ↓reduceDIte]
    cases N.dest w.1 w.2 <;> rfl
  simp only [pin, h, he, ↓reduceDIte, markAt]
  rw [Nat.sub_add_cancel (show 1 ≤ j.val by omega)]

private theorem Net.Plan.socket_marks {N : Net} (p : N.Plan) {σ : N.Ordering} (i : N.Bone σ) :
    p.markAt (N.socket i 3) = (p.slice i).start ∧ p.markAt (N.socket i 4) = (p.slice i).stop := by
  rcases i with ⟨w, j⟩ | e
  · change p.markAt (N.pin w j.castSucc) = (Layout.sectionAt (p.route w) (p.bend w) j).start ∧
      p.markAt (N.pin w j.succ) = (Layout.sectionAt (p.route w) (p.bend w) j).stop
    rw [p.pin_at, p.pin_at, Layout.sectionAt_start, Layout.sectionAt_stop]
    exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

namespace Net.Plan

variable {N : Net} {σ : N.Ordering} (p : N.Plan)

private theorem vis_at (w : N.Wire) (j : Fin 33) (h : j.val ≤ p.bend w ∨ j.val = 32) :
    p.vis (N.pin w j) := by
  unfold pin
  split
  · trivial
  split
  · cases N.dest w.1 w.2 <;> trivial
  change j.val - 1 + 1 ≤ p.bend w
  omega

private theorem seen (i : N.Bone σ) : p.vis (p.lead i) ∧ p.vis (p.trail i) := by
  rcases i with ⟨w, j⟩ | e
  · refine ⟨p.vis_at w _ (Or.inl (min_le_right _ _)), ?_⟩
    simp only [trail, exitAt]
    split
    · exact p.vis_at w _ (Or.inl (by simp; omega))
    · exact p.vis_at w _ (Or.inr rfl)
  · exact ⟨trivial, trivial⟩

private theorem slice_edge (i : N.Bone σ) :
    (p.slice i).edge = (p.point (p.lead i), p.point (p.trail i)) := by
  rcases i with ⟨w, j⟩ | e
  · simp only [slice, Layout.sectionAt, lead, trail, exitAt]
    split
    next h =>
      simp only [min_eq_left h.le]
      exact Prod.ext (p.route_at w j.castSucc) (p.route_at w j.succ)
    next h =>
      simp only [min_eq_right (le_of_not_gt h)]
      exact Prod.ext (p.route_at w (⟨p.bend w, p.bound w⟩ : Fin 32).castSucc)
        (p.route_at w 32)
  · rfl

private theorem no_reverse (i j : N.Bone σ) (hl : p.lead i = p.trail j)
    (hr : p.trail i = p.lead j) : False := by
  rcases i with ⟨w, k⟩ | e <;> rcases j with ⟨v, l⟩ | f
  · have h₁ : k.val < min l.val (p.bend v) :=
      N.exit_eq_front w v k _ (p.bend w) (p.bound _) hr
    have h₂ : l.val < min k.val (p.bend w) :=
      N.exit_eq_front v w l _ (p.bend v) (p.bound _) hl.symm
    omega
  · exact N.exit_ne_body _ _ _ _ hr
  · exact N.exit_ne_body _ _ _ _ hl.symm
  · obtain ⟨a, b, c, hx, hy, h⟩ := e.property
    obtain ⟨a', b', c', hx', hy', h'⟩ := f.property
    simp only [lead, trail, Sum.inl.injEq, hx, hy, hx', hy', Sigma.mk.injEq] at hl hr
    obtain ⟨rfl, he⟩ := hl
    obtain rfl := eq_of_heq he
    obtain rfl := eq_of_heq hr.2
    exact primitive_asymm _ _ _ h h'

private theorem same_stroke (i j : N.Bone σ) (hl : p.lead i = p.lead j)
    (hr : p.trail i = p.trail j) :
    (p.slice i).n = (p.slice j).n ∧ ((p.slice i).j = (p.slice j).j → i = j) := by
  rcases i with ⟨w, k⟩ | e <;> rcases j with ⟨v, l⟩ | f
  · obtain ⟨rfl, he⟩ := N.front_inj _ _ _ _ hl
    have he' : min k.val (p.bend w) = min l.val (p.bend w) := congrArg Fin.val he
    simp only [slice, Layout.sectionAt]
    split_ifs <;> simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] <;> omega
  · exact (N.exit_ne_body _ _ _ _ hr).elim
  · exact (N.exit_ne_body _ _ _ _ hr.symm).elim
  · exact ⟨rfl, fun _ => congrArg Sum.inr (Subtype.ext
      (Prod.ext (Sum.inl.inj (Sum.inl.inj hl)) (Sum.inl.inj (Sum.inl.inj hr))))⟩

private theorem distinct (hi : Set.InjOn p.point {v | p.vis v}) (i j : N.Bone σ) :
    (p.slice i).edge ≠ (p.slice j).edge.swap ∧
      ((p.slice i).edge = (p.slice j).edge → (p.slice i).n = (p.slice j).n ∧
        ((p.slice i).j = (p.slice j).j → i = j)) := by
  rw [p.slice_edge, p.slice_edge]
  constructor
  · intro h
    exact p.no_reverse i j (hi (p.seen i).1 (p.seen j).2 (congrArg Prod.fst h))
      (hi (p.seen i).2 (p.seen j).1 (congrArg Prod.snd h))
  · intro h
    exact p.same_stroke i j (hi (p.seen i).1 (p.seen j).1 (congrArg Prod.fst h))
      (hi (p.seen i).2 (p.seen j).2 (congrArg Prod.snd h))

private def Coherent (t : Mode) (p : N.Plan) (σ : N.Ordering) :=
  Set.InjOn p.point {v | p.vis v} ∧
  (∀ i : N.Bone σ, Layout.Uses (picture t) (p.slice i).edge) ∧
  (∀ v, ∃ (i : N.Bone σ) (k : Fin 5), Layout.Present i.isLeft k ∧ N.socket i k = v)

private theorem mark_kind (v : N.V) (ho : ∀ w j k, v ≠ N.hidden w j k) :
    (p.vis v ∧ p.markAt v = Layout.Mark.site (p.point v)) ∨
    ∃ (w : N.Wire) (j : Fin 31), v = .inl (.inr (.inr (.inl (w, j)))) ∧
      p.bend w < j.val + 1 ∧ p.markAt v = .mid
        (p.route w (p.bend w), p.route w 32) (32 - p.bend w) (j.val + 1 - p.bend w) := by
  rcases v with (v | (⟨w, j, k⟩ | (⟨w, j⟩ | d))) | c
  · exact Or.inl ⟨trivial, rfl⟩
  · exact (ho w j k rfl).elim
  · by_cases h : j.val + 1 ≤ p.bend w
    · refine Or.inl ⟨h, ?_⟩
      simp only [markAt, Layout.atKnot, h, ↓reduceIte]
      have eq := p.route_at w (⟨j.val + 1, by omega⟩ : Fin 33)
      simp only [pin, Nat.succ_ne_zero, show j.val + 1 ≠ 32 by omega,
        ↓reduceDIte, Nat.add_sub_cancel] at eq
      exact congrArg _ eq
    · refine Or.inr ⟨w, j, rfl, by omega, ?_⟩
      simp [markAt, Layout.atKnot, h, Layout.mark, show j.val + 1 - p.bend w ≠ 0 by omega,
        show j.val + 1 - p.bend w ≠ 32 - p.bend w by omega]
  · exact Or.inl ⟨trivial, rfl⟩
  · exact Or.inl ⟨trivial, rfl⟩

private theorem marked_eq (hi : Set.InjOn p.point {v | p.vis v}) (i j : N.Bone σ) (k l : Fin 5)
    (hk : 3 ≤ k.val) (hl : 3 ≤ l.val)
    (h : p.markAt (N.socket i k) = p.markAt (N.socket j l)) : N.socket i k = N.socket j l := by
  have aux (e : N.Bone σ) (r : Fin 5) (hr : 3 ≤ r.val) (w : N.Wire) (a : Fin 32) (b : Fin 3)
      (eq : N.socket e r = N.hidden w a b) : False := by
    have := (N.socket_private _ _ _ _ _ eq).2
    omega
  rcases p.mark_kind _ (aux i k hk) with ⟨hv, hm⟩ | ⟨w, a, ev, ha, hm⟩ <;>
    rcases p.mark_kind _ (aux j l hl) with ⟨hu, hn⟩ | ⟨v, b, eu, hb, hn⟩ <;>
      rw [hm, hn] at h
  · exact hi hv hu (Layout.Mark.site.inj h)
  · cases h
  · cases h
  · simp only [Layout.Mark.mid.injEq, Prod.mk.injEq] at h
    let u (w : N.Wire) : Fin 32 := ⟨p.bend w, p.bound w⟩
    have eq (w : N.Wire) : p.route w (p.bend w) = p.point (N.front w (u w)) :=
      p.route_at w (u w).castSucc
    have eq' := h.1.1
    rw [eq, eq] at eq'
    have hv' (w : N.Wire) : p.vis (N.front w (u w)) := p.vis_at _ _ (Or.inl le_rfl)
    obtain rfl := (N.front_inj _ _ _ _ (hi (hv' w) (hv' v) eq')).1
    rw [ev, eu, show a = b from Fin.ext (by omega)]

private theorem endpoint {i : N.Bone σ} (k : Fin 5) (hk : 3 ≤ k.val) :
    ∃ r ≤ (p.slice i).n,
      p.markAt (N.socket i k) = Layout.mark (p.slice i).edge (p.slice i).n r := by
  rcases show k = 3 ∨ k = 4 by omega with rfl | rfl
  · exact ⟨_, (p.slice i).lt.le, (p.socket_marks i).1⟩
  · exact ⟨_, (p.slice i).lt, (p.socket_marks i).2⟩

private theorem seen_inj {t : Mode} (h : Coherent t p σ) (i j : N.Bone σ) (k l : Fin 5)
    (hk : 3 ≤ k.val) (hl : 3 ≤ l.val)
    (he : (p.markAt (N.socket i k)).point = (p.markAt (N.socket j l)).point) :
    N.socket i k = N.socket j l := by
  apply p.marked_eq h.1 i j k l hk hl
  obtain ⟨r, hr, er⟩ := p.endpoint (i := i) k hk
  obtain ⟨s, hs, es⟩ := p.endpoint (i := j) l hl
  rw [er, es] at he ⊢
  have hd := p.distinct h.1 i j
  exact (picture_drawing t).mark_eq (h.2.1 i) (h.2.1 j) (Nat.zero_lt_of_lt (p.slice i).lt)
    (Nat.zero_lt_of_lt (p.slice j).lt) hr hs hd.1 (fun eq => (hd.2 eq).1) he

private theorem clear {t : Mode} (h : Coherent t p σ) (i j : N.Bone σ) (hn : i ≠ j) :
    clean (p.markAt (N.socket i 3)).point (p.markAt (N.socket i 4)).point
      (p.markAt (N.socket j 3)).point (p.markAt (N.socket j 4)).point := by
  have e := p.distinct h.1 i j
  rw [(p.socket_marks i).1, (p.socket_marks i).2, (p.socket_marks j).1, (p.socket_marks j).2]
  simp only [Layout.Slice.start, Layout.Slice.stop,
    Layout.point_mark _ (Nat.zero_lt_of_lt (p.slice i).lt),
    Layout.point_mark _ (Nat.zero_lt_of_lt (p.slice j).lt)]
  exact (picture_drawing t).cut (h.2.1 i) (h.2.1 j) (p.slice i).lt (p.slice j).lt e.1
    (fun he => ⟨(e.2 he).1, fun hh => hn ((e.2 he).2 hh)⟩)

private def scale : Point →ᵃ[ℝ] Point :=
  Layout.chart (0, 0) ((unitScale : ℝ)⁻¹, 0) (0, (unitScale : ℝ)⁻¹)

private theorem scale_inj : Function.Injective scale := by
  have hp : (0 : ℝ) < unitScale := by exact_mod_cast (show (0 : ℤ) < unitScale by decide)
  exact Layout.chart_injective _ _ _ (by simp [hp.ne'])

private def box (t : Mode) (p : Point) : Prop :=
  -800 ≤ p.1 ∧ p.1 ≤ 800 ∧ (if t.bottom then -1000 else -800) ≤ p.2 ∧ p.2 ≤ 800

private theorem box_of_inside {t : Mode} {x : Point} (h : inside t x) : box t x :=
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.le⟩

private theorem box_terminal (t : Mode) (c : Contact) : box t (terminal t c) := by
  have h₁ : (0 : ℝ) ≤ c.2.val := by positivity
  have h₂ : (c.2.val : ℝ) < 4 := by exact_mod_cast c.2.isLt
  unfold box terminal
  split_ifs <;> norm_num <;> constructor <;> linarith

private theorem mix_inside {t : Mode} {x y : Point} (hx : inside t x) (hy : box t y)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) : inside t ((1 - u) • x + u • y) := by
  have lt (a b c : ℝ) (ha : a < c) (hb : b ≤ c) : (1 - u) * a + u * b < c := by
    linarith [mul_lt_mul_of_pos_left ha (sub_pos.mpr hu'), mul_le_mul_of_nonneg_left hb hu]
  have gt (a b c : ℝ) (ha : c < a) (hb : c ≤ b) : c < (1 - u) * a + u * b := by
    linarith [mul_lt_mul_of_pos_left ha (sub_pos.mpr hu'), mul_le_mul_of_nonneg_left hb hu]
  exact ⟨gt _ _ _ hx.1 hy.1, lt _ _ _ hx.2.1 hy.2.1,
    gt _ _ _ hx.2.2.1 hy.2.2.1, lt _ _ _ hx.2.2.2 hy.2.2.2⟩

private def Placed (t : Mode) (p : N.Plan) : Prop :=
  (∀ v, inside t (scale (Layout.castPt (p.point (.inl v))))) ∧
    (∀ c, scale (Layout.castPt (p.point (.inr c))) = terminal t c)

private theorem site_box {t : Mode} (h : Placed t p) (v : N.V) :
    box t (scale (Layout.castPt (p.point v))) := by
  rcases v with v | c
  · exact box_of_inside (h.1 v)
  · rw [h.2]; exact box_terminal _ _

private theorem interior {t : Mode} (h : Placed t p) (v : N.Inner) :
    inside t (scale (p.markAt (.inl v)).point) := by
  rcases v with x | (x | (⟨w, j⟩ | d))
  · exact h.1 (.inl x)
  · exact h.1 (.inr (.inl x))
  · change inside t (scale (Layout.atKnot (p.route w) (p.bend w) (j.val + 1)).point)
    by_cases hj : j.val + 1 ≤ p.bend w
    · rw [Layout.atKnot, ite_eq_left hj, Layout.Mark.point]
      have e := p.route_at w (⟨j.val + 1, by omega⟩ : Fin 33)
      simp only [pin, Nat.succ_ne_zero, show j.val + 1 ≠ 32 by omega,
        ↓reduceDIte, Nat.add_sub_cancel] at e
      rw [e]; exact h.1 _
    · have hb := p.bound w
      have hn : 0 < 32 - p.bend w := by omega
      have hfront : inside t (scale (Layout.castPt (p.route w (p.bend w)))) := by
        rw [show p.route w (p.bend w) = p.point (N.front w ⟨p.bend w, hb⟩) from
          p.route_at w (⟨p.bend w, hb⟩ : Fin 32).castSucc]
        cases e : N.front w ⟨p.bend w, hb⟩ with
        | inl a => exact h.1 a
        | inr c => exact (N.left_internal _ _ _ e).elim
      have hend : box t (scale (Layout.castPt (p.route w 32))) := by
        rw [show p.route w 32 = p.point (N.pin w 32) from p.route_at w 32]
        exact p.site_box h _
      rw [Layout.atKnot, ite_eq_right hj, Layout.point_mark _ hn, Layout.knot,
        AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      apply mix_inside hfront hend (by positivity)
      exact (div_lt_one (by exact_mod_cast hn : (0 : ℝ) < ((32 - p.bend w : ℕ) : ℝ))).mpr
        (by exact_mod_cast (show j.val + 1 - p.bend w < 32 - p.bend w by omega))
  · exact h.1 (.inr (.inr (.inr d)))

private theorem frame {t : Mode} (h : Coherent t p σ) (hc : Placed t p) :
    Nonempty (N.Frame t σ) := by
  let pos := fun v => scale (p.markAt v).point
  have hb (v : N.V) : box t (pos v) := by
    rcases v with v | c
    · exact box_of_inside (p.interior hc v)
    · exact p.site_box hc (.inr c)
  refine ⟨⟨pos, h.2.2, fun i j k l hk hl he => p.seen_inj h i j k l hk hl (scale_inj he),
    ?_, fun i j hn => (p.clear h i j hn).map scale scale_inj, ?_, hc.2, p.interior hc⟩⟩
  · intro i he
    have he' := scale_inj he
    have hn := Nat.zero_lt_of_lt (p.slice i).lt
    rw [(p.socket_marks i).1, (p.socket_marks i).2, Layout.Slice.start, Layout.Slice.stop,
      Layout.point_mark _ hn, Layout.point_mark _ hn] at he'
    exact (Nat.ne_of_lt (Nat.lt_succ_self _))
      (Layout.knot_inj ((picture_drawing t).nonzero (h.2.1 i)) hn he')
  · intro i
    have h₃ : inside t (pos (N.socket i 3)) := by
      rcases i with ⟨w, j⟩ | e
      · change inside t (pos (N.pin w j.castSucc))
        cases he : N.pin w j.castSucc with
        | inl v => exact p.interior hc v
        | inr c => exact (N.left_internal _ _ _ he).elim
      · exact p.interior hc (.inl e.val.1)
    simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using
      mix_inside h₃ (hb (N.socket i 4)) (u := 1 / 2) (by norm_num) (by norm_num)

end Net.Plan

private def Net.routed (N : Net) (t : Mode) : Prop :=
  ∃ σ : N.Ordering, N.reorders σ ∧ Nonempty (N.Frame t σ)

private def UnitShape.arms (s : UnitShape) : List Arm :=
  let pattern := match s.kind with
    | .three => hexEdges.map fun (a, b) => (s.vertex a.val, s.vertex b.val)
    | .two => [0, 1].flatMap fun a => [2, 3, 4].map fun b => (s.vertex a, s.vertex b)
    | .switch => (List.range 4).map fun k => (s.vertex k, s.vertex ((k + 1) % 4))
  pattern ++ (List.range s.kind.ports).flatMap fun j =>
    let p := s.output j
    let v := s.vertex (s.kind.core + j)
    (v :: p.via).zip (p.via ++ [p.goal])

/-! ### Finite certificates for visible sites and directed strokes -/

private def shapeList (i : Fin 11) (t : Mode) : List Arm :=
  let base := if i = 0 then distributor 2 (bits3 (t.top == 1) false (t.top != 1))
    else if i = 1 then distributor 2 (bits3 false false true)
    else if i = 3 ∧ t.mask then distributor 2 (bits3 false true true)
    else if i = 4 then distributor 2 (bits3 false false false)
    else if i = 10 ∧ t.mask then distributor 0 (bits3 false false false)
    else distributor 1 (bits3 false false false)
  let pieces := if 5 ≤ i.val ∧ i.val ≤ 7 then taps.map (Layout.put (0, 0) (unitScale / 24000))
    else base.map (Layout.put (0, 0) (unitScale / 400000))
  (pieces ++ chartArms (legsAt (corridors t.mask t.top) i.val)).map (Layout.put (world i) 1)

private def allStrokes (t : Mode) : List Arm :=
  (List.finRange 11).flatMap (fun i => shapeList i t) ++ outer t.mask t.top ++
    if t.bottom then cap else []

private def armCheck (xs ys : List Arm) : Bool :=
  xs.all fun e => ys.contains e || ys.contains e.swap

private def strokeCheck (t : Mode) :=
  partitionCheck armCheck (fun e => (bucket e.1 + bucket e.2) % 65521) 11
    ((shell t.mask t.top).flatMap UnitShape.arms) (allStrokes t)

private theorem distinctFrom_sound {xs ys : List Lattice} (h : distinctFrom xs ys = true) :
    xs.Nodup ∧ xs.Disjoint ys := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [distinctFrom, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨h₁, h₂⟩ := ih h.2
    exact ⟨List.nodup_cons.mpr ⟨h.1.1, h₁⟩, List.disjoint_left.mpr fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1.2
      · exact List.disjoint_left.mp h₂ hx⟩

private theorem partition_distinct (n : ℕ) {xs ys : List Lattice}
    (h : partitionCheck distinctFrom bucket n xs ys = true) : xs.Nodup ∧ xs.Disjoint ys := by
  induction n generalizing xs ys with
  | zero => exact distinctFrom_sound h
  | succ n ih =>
    let t := fun x => (bucket x / 2 ^ n) % 2 == 0
    simp only [partitionCheck, List.partition_eq_filter_filter, Bool.and_eq_true] at h
    obtain ⟨h₁, d₁⟩ := ih h.1
    obtain ⟨h₂, d₂⟩ := ih h.2
    constructor
    · apply (List.filter_append_perm t xs).nodup_iff.mp
      refine List.nodup_append.mpr ⟨h₁, h₂, ?_⟩
      rintro a ha b hb rfl
      have hz : t a = true := (List.mem_filter.mp ha).2
      have hw : (!t a) = true := (List.mem_filter.mp hb).2
      simp [hz] at hw
    · apply List.disjoint_left.mpr
      intro a hx hy
      by_cases ht : t a = true
      · exact List.disjoint_left.mp d₁ (List.mem_filter.mpr ⟨hx, ht⟩)
          (List.mem_filter.mpr ⟨hy, ht⟩)
      · have h' : (!t a) = true := by simp [ht]
        exact List.disjoint_left.mp d₂ (List.mem_filter.mpr ⟨hx, h'⟩)
          (List.mem_filter.mpr ⟨hy, h'⟩)

private theorem partition_arms (n : ℕ) (tag : Arm → ℕ) {xs ys : List Arm}
    (h : partitionCheck armCheck tag n xs ys = true) : ∀ e ∈ xs, e ∈ ys ∨ e.swap ∈ ys := by
  induction n generalizing xs ys with
  | zero => simpa only [partitionCheck, armCheck, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] using h
  | succ n ih =>
    let t := fun x => (tag x / 2 ^ n) % 2 == 0
    simp only [partitionCheck, Bool.and_eq_true] at h
    intro e he
    rcases (List.mem_partition (p := t)).mp he with hl | hr
    · exact (ih h.1 _ hl).imp (fun hh => List.mem_partition.mpr (Or.inl hh))
        (fun hh => List.mem_partition.mpr (Or.inl hh))
    · exact (ih h.2 _ hr).imp (fun hh => List.mem_partition.mpr (Or.inr hh))
        (fun hh => List.mem_partition.mpr (Or.inr hh))

private theorem shape_inside (t : Mode) (i : Fin 11) (e : Arm) (he : e ∈ shapeList i t) :
    e ∈ pane (innerChart t) t.mask t.top i := by
  unfold shapeList at he
  dsimp only at he
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
  refine ⟨u, ?_, rfl⟩
  rcases List.mem_append.mp hu with h | h
  · apply Or.inl
    clear he hu
    split at h
    next ha =>
      have hc : innerChart t i = counterChart := by
        unfold innerChart; split_ifs <;> first | rfl | omega
      rw [hc]
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact ⟨v, Or.inr hv, rfl⟩
    next ha =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      unfold innerChart
      split_ifs at hv ⊢ <;> exact ⟨v, hv, rfl⟩
  · exact Or.inr h

private theorem stroke_mem (t : Mode) (e : Arm) (h : e ∈ allStrokes t) : e ∈ picture t := by
  rcases List.mem_append.mp h with hall | hc
  · apply Or.inl
    rcases List.mem_append.mp hall with h | h
    · obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
      exact Or.inl (Set.mem_iUnion.mpr ⟨i, shape_inside t i _ h⟩)
    · exact Or.inr h
  · split at hc
    next h => exact Or.inr ⟨h, hc⟩
    · simp at hc

private def proper (t : Mode) (v : Lattice) :=
  decide (-800 * unitScale < v.1 ∧ v.1 < 800 * unitScale ∧
    (if t.bottom then -1000 else -800) * unitScale < v.2 ∧ v.2 < 800 * unitScale)

private def gatesCheck (t : Mode) : Bool :=
  let gs := cellShapes t
  (gs.all fun s => (List.range s.kind.ports).all fun k => decide ((s.output k).via.length < 32)) &&
    ((gs.flatMap UnitShape.priv).all (proper t)) &&
    ((gs.flatMap UnitShape.demands).all fun v => proper t v || (border t).contains v) &&
    ((border t).all fun v => (gs.flatMap UnitShape.demands).contains v)

private theorem contactPt_inj (t : Mode) : Function.Injective (contactPt t) := by
  have h : ∀ top : Fin 3, ∀ a b : Contact,
      contactPt ⟨false, top, false⟩ a = contactPt ⟨false, top, false⟩ b → a = b := by
    decide +kernel
  exact h t.top

private theorem border_iff (t : Mode) (v : Lattice) : v ∈ border t ↔ ∃ c, contactPt t c = v := by
  simp [border, Prod.exists]

private theorem contactPt_scaled (t : Mode) (c : Contact) :
    Net.Plan.scale (Layout.castPt (contactPt t c)) = terminal t c := by
  have hu : (unitScale : ℝ) ≠ 0 := by exact_mod_cast (show unitScale ≠ 0 by decide)
  simp only [contactPt, stretch, terminal, Net.Plan.scale, Layout.chart_apply, Layout.castPt]
  split_ifs <;> ext <;> simp [hu, mul_left_comm, mul_comm]

private theorem proper_inside {t : Mode} {v : Lattice} (h : proper t v = true) :
    inside t (Net.Plan.scale (Layout.castPt v)) := by
  have hu : (0 : ℝ) < unitScale := by exact_mod_cast (show (0 : ℤ) < unitScale by decide)
  simp only [proper, decide_eq_true_eq] at h
  simp only [Net.Plan.scale, Layout.chart_apply, Layout.castPt, inside, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, zero_add, add_zero, ← div_eq_mul_inv,
    lt_div_iff₀ hu, div_lt_iff₀ hu]
  split_ifs at h ⊢ <;> exact_mod_cast h

/- The checks below act on the short lists of bends, not on the graph with all 32 links.
Group the comparisons by their residue before comparing exact coordinates. -/
section Certificates
set_option Elab.async false
set_option maxRecDepth 20000

set_option maxHeartbeats 32000000 in
-- All six boundary configurations require checking the exterior destinations and paths.
private theorem gatesFalse : ∀ i : Fin 3, ∀ c : Bool, gatesCheck ⟨false, i, c⟩ = true := by
  decide +kernel
set_option maxHeartbeats 32000000 in
-- All six boundary configurations require checking the exterior destinations and paths.
private theorem gatesTrue : ∀ i : Fin 3, ∀ c : Bool, gatesCheck ⟨true, i, c⟩ = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
-- The kernel checks all directed switch strokes against the composed chart for this mode.
private theorem strokesFalse0 : strokeCheck ⟨false, 0, false⟩ = true := by decide +kernel
set_option maxHeartbeats 32000000 in
-- The kernel checks all directed switch strokes against the composed chart for this mode.
private theorem strokesFalse1 : strokeCheck ⟨false, 1, false⟩ = true := by decide +kernel
set_option maxHeartbeats 32000000 in
-- The kernel checks all directed switch strokes against the composed chart for this mode.
private theorem strokesFalse2 : strokeCheck ⟨false, 2, false⟩ = true := by decide +kernel
set_option maxHeartbeats 32000000 in
-- The kernel checks all directed switch strokes against the composed chart for this mode.
private theorem strokesTrue0 : strokeCheck ⟨true, 0, false⟩ = true := by decide +kernel
set_option maxHeartbeats 32000000 in
-- The kernel checks all directed switch strokes against the composed chart for this mode.
private theorem strokesTrue1 : strokeCheck ⟨true, 1, false⟩ = true := by decide +kernel
set_option maxHeartbeats 32000000 in
-- The kernel checks all directed switch strokes against the composed chart for this mode.
private theorem strokesTrue2 : strokeCheck ⟨true, 2, false⟩ = true := by decide +kernel

end Certificates

private theorem gates_ok (t : Mode) : gatesCheck t = true := by
  rcases t with ⟨b, i, c⟩
  cases b
  · exact gatesFalse i c
  · exact gatesTrue i c

private theorem strokes_ok (flag : Bool) (i : Fin 3) : strokeCheck ⟨flag, i, false⟩ = true := by
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;> cases flag
  · exact strokesFalse0
  · exact strokesTrue0
  · exact strokesFalse1
  · exact strokesTrue1
  · exact strokesFalse2
  · exact strokesTrue2

private def atFork (i : Fin 11) (j : Fin 20) (r : Fin 8) : List Arm :=
  (((forkShape (r == 7)).map (Layout.put (forkCenter (j, r)) 1)).map
    (Layout.put (0, 0) (unitScale / 24000))).map (Layout.put (world i) 1)

set_option maxHeartbeats 12000000 in
-- Check every supplier position in each of the three counting arrays.
private theorem fork_uses (i : Fin 11) (hi : 5 ≤ i.val ∧ i.val ≤ 7) (j : Fin 20) (r : Fin 8) :
    armCheck (forkShapeAt i.val j.val r.val).arms (atFork i j r) = true := by
  revert i
  revert r j
  decide +kernel

private theorem unit_uses (t : Mode) {s : UnitShape} (hs : s ∈ cellShapes t)
    {a : Arm} (ha : a ∈ s.arms) : Layout.Uses (picture t) a := by
  have core (h : s ∈ coreShapes t.mask t.top) : Layout.Uses (picture t) a := by
    let u : Mode := ⟨t.mask, t.top, false⟩
    rcases List.mem_append.mp h with h | h
    · have he := partition_arms _ _ (strokes_ok t.mask t.top) a (List.mem_flatMap.mpr ⟨s, h, ha⟩)
      have sub (v : Arm) (hv : v ∈ allStrokes u) : v ∈ picture t := by
        rcases stroke_mem u v hv with hv | hv
        · exact Or.inl hv
        · cases hv.1
      exact he.imp (sub _) (sub _)
    obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp h
    have hc' : 5 ≤ c ∧ c ≤ 7 :=
      (show ∀ x ∈ ([5, 6, 7] : List ℕ), 5 ≤ x ∧ x ≤ 7 by decide) c hc
    have hrange : 5 ≤ c ∧ c ≤ 7 := hc'
    simp only [supply, show c ≠ 0 by omega, show c ≠ 1 by omega, show c ≠ 3 by omega,
      show c ≠ 4 by omega, false_and, ↓reduceIte, hrange] at hm
    obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    let i : Fin 11 := ⟨c, by omega⟩
    let v : SiteIndex := (⟨j, List.mem_range.mp hj⟩, ⟨r, List.mem_range.mp hr⟩)
    have hc₁ : innerChart t i = counterChart := by
      have hi : 5 ≤ i.val ∧ i.val ≤ 7 := hc'
      unfold innerChart; split_ifs <;> first | rfl | omega
    have hu := fork_uses i hc' v.1 v.2
    simp only [armCheck, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hu
    have sub (x : Arm) (hx : x ∈ atFork i v.1 v.2) : x ∈ picture t := by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
      refine Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i, _, Or.inl ?_, rfl⟩))
      rw [hc₁]
      exact ⟨_, Or.inl (Set.mem_iUnion.mpr ⟨v, e, he, rfl⟩), rfl⟩
    exact (hu a ha).imp (sub _) (sub _)
  rcases List.mem_append.mp hs with h | h
  · exact core h
  split at h
  next hb =>
    obtain rfl := List.mem_singleton.mp h
    have hc : ∀ e ∈ bottomShape.arms, e ∈ cap := by decide +kernel
    exact Or.inl (Or.inr ⟨hb, hc _ ha⟩)
  · simp at h

private structure Catalog where
  mode : Mode
  items : List UnitShape
  n : ℕ
  size : ((items.flatMap UnitShape.demands).toFinset \ (border mode).toFinset).card = n

private instance instCoeCatalogMode : Coe Catalog Mode := ⟨Catalog.mode⟩

private def labels (t : Catalog) := (t.items.flatMap UnitShape.demands).toFinset \
  (border t).toFinset

private def catalog (t : Mode) : Catalog := ⟨t, cellShapes t, _, rfl⟩

private abbrev Label (t : Catalog) := Fin t.n ⊕ Contact

private def privateEquiv (t : Catalog) : {x // x ∈ labels t} ≃ Fin t.n :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans t.size)

private def encodeSite (t : Catalog) (v : Lattice) : Label t := by
  classical
  exact if h : v ∈ labels t then .inl (privateEquiv t ⟨v, h⟩)
    else if h : ∃ c, contactPt t c = v then .inr h.choose else .inr (0, 0)

private def locate (t : Catalog) : Label t → Lattice :=
  Sum.elim (fun k => ((privateEquiv t).symm k).val) (contactPt t)

private theorem locate_encode (t : Catalog) (v : Lattice)
    (h : v ∈ t.items.flatMap UnitShape.demands) : locate t (encodeSite t v) = v := by
  unfold encodeSite
  split
  · simp [locate]
  next hv =>
    have h' : ∃ c, contactPt t c = v := (border_iff t v).mp (by
      by_contra hn; exact hv (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr h,
        fun hm => hn (List.mem_toFinset.mp hm)⟩))
    rw [dite_eq_left h']
    exact h'.choose_spec

private theorem locate_inj (t : Catalog) : Function.Injective (locate t) := by
  have ne (i : Fin t.n) (c : Contact) :
      ((privateEquiv t).symm i).val ≠ contactPt t c := by
    intro h
    apply (Finset.mem_sdiff.mp ((privateEquiv t).symm i).property).2
    exact List.mem_toFinset.mpr ((border_iff t _).mpr ⟨c, h.symm⟩)
  rintro (i | c) (j | d) e
  · exact congrArg Sum.inl ((privateEquiv t).symm.injective (Subtype.ext e))
  · exact (ne i d e).elim
  · exact (ne j c e.symm).elim
  · exact congrArg Sum.inr (contactPt_inj t e)

private def netOf (t : Catalog) : Net where
  count := t.items.length
  privateCount := t.n
  kind i := (t.items.get i).kind
  dest i j := encodeSite t ((t.items.get i).output j.val).goal

private abbrev shape (t : Catalog) (i : Fin (netOf t).count) := t.items.get i

private def pathOf (t : Catalog) (w : (netOf t).Wire) := (shape t w.1).output w.2.val

private theorem path_goal (t : Catalog) (w : (netOf t).Wire) :
    (pathOf t w).goal ∈ t.items.flatMap UnitShape.demands := by
  exact List.mem_flatMap.mpr ⟨shape t w.1, List.get_mem _ _,
    List.mem_map.mpr ⟨w.2.val, List.mem_range.mpr w.2.isLt, rfl⟩⟩

private def location (t : Catalog) : (netOf t).V → Lattice
  | .inl (.inl ⟨i, j⟩) => (shape t i).vertex j.val
  | .inl (.inr (.inl _)) => (0, 0)
  | .inl (.inr (.inr (.inl (w, j)))) => (pathOf t w).via.getD j.val (0, 0)
  | .inl (.inr (.inr (.inr k))) => locate t (.inl k)
  | .inr c => contactPt t c

private def gateConditions (t : Catalog) : Prop :=
  (∀ w, (pathOf t w).via.length < 32) ∧
  (∀ x ∈ t.items.flatMap UnitShape.priv, proper t x = true) ∧
  (∀ x ∈ t.items.flatMap UnitShape.demands, proper t x = true ∨ x ∈ border t) ∧
  (∀ c, contactPt t c ∈ t.items.flatMap UnitShape.demands)

private theorem gateConditions_of (t : Mode) (h : gatesCheck t = true) :
    gateConditions (catalog t) := by
  simp only [gatesCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, List.contains_iff_mem] at h
  refine ⟨fun w => h.1.1.1 _ (List.get_mem (cellShapes t) w.1) _ (List.mem_range.mpr w.2.isLt),
    h.1.1.2, h.1.2, fun c => h.2 _ ((border_iff t _).mpr ⟨c, rfl⟩)⟩

private def netPlan (t : Catalog) (h : gateConditions t) : (netOf t).Plan where
  bend w := (pathOf t w).via.length
  bound := h.1
  point := location t

private theorem locate_demand (t : Catalog) (h : gateConditions t) (d : Label t) :
    locate t d ∈ t.items.flatMap UnitShape.demands := by
  rcases d with k | c
  · have hp := ((privateEquiv t).symm k).property
    simp only [labels, Finset.mem_sdiff, List.mem_toFinset] at hp
    exact hp.1
  · exact h.2.2.2 c

private theorem goal_of_mem (t : Catalog) {v : Lattice}
    (h : v ∈ t.items.flatMap UnitShape.demands) :
    ∃ w : (netOf t).Wire, (pathOf t w).goal = v := by
  obtain ⟨s, hs, ha⟩ := List.mem_flatMap.mp h
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hs
  subst s
  obtain ⟨j, hj, he⟩ := List.mem_map.mp ha
  exact ⟨⟨i, j, List.mem_range.mp hj⟩, he⟩

private theorem dest_loc (t : Catalog) (w : (netOf t).Wire) :
    locate t ((netOf t).dest w.1 w.2) = (pathOf t w).goal := by
  have hm := path_goal t w
  simp only [netOf, pathOf, shape] at hm ⊢
  exact locate_encode t _ hm

private theorem locate_surj (t : Catalog) (h : gateConditions t) (d : Label t) :
    ∃ w : (netOf t).Wire, (netOf t).dest w.1 w.2 = d := by
  obtain ⟨w, hw⟩ := goal_of_mem t (locate_demand t h d)
  exact ⟨w, locate_inj t ((dest_loc t w).trans hw)⟩

private def identOrder (N : Net) : N.Ordering := fun _ => Equiv.refl _

private theorem vertex_used (k : Kind) (a : Fin k.size) :
    ∃ b : Fin k.size, primitive k a.val b.val ∨ primitive k b.val a.val := by
  cases k <;> revert a <;> simp only [Kind.size, primitive] <;> decide

private def Net.portCover (N : Net) (v : N.V) :=
  ∃ (i : N.Bone (identOrder N)) (k : Fin 5), Layout.Present i.isLeft k ∧ N.socket i k = v

private theorem end_cover (N : Net) (w : N.Wire) : N.portCover (N.pin w 32) :=
  ⟨.inl (w, 31), 4, Or.inr (by decide), rfl⟩

private theorem all_cover (N : Net) (h : ∀ d : N.Demand, ∃ w : N.Wire, N.dest w.1 w.2 = d)
    (v : N.V) : N.portCover v := by
  have aux (d : N.Demand) : N.portCover
      (Sum.elim (fun k => Sum.inl (.inr (.inr (.inr k)))) Sum.inr d) := by
    obtain ⟨w, rfl⟩ := h d
    exact end_cover N w
  rcases v with (⟨i, a⟩ | (⟨w, j, k⟩ | (⟨w, j⟩ | k))) | c
  · obtain ⟨b, he | he⟩ := vertex_used _ a
    · exact ⟨.inr ⟨(⟨i, a⟩, ⟨i, b⟩), i, a, b, rfl, rfl, he⟩, 3, Or.inr (by decide), rfl⟩
    · exact ⟨.inr ⟨(⟨i, b⟩, ⟨i, a⟩), i, b, a, rfl, rfl, he⟩, 4, Or.inr (by decide), rfl⟩
  · refine ⟨.inl (w, j), ⟨k.val, by omega⟩, Or.inl rfl, ?_⟩
    simp only [Net.socket, k.isLt, ↓reduceDIte]
    rfl
  · refine ⟨.inl (w, ⟨j.val, by omega⟩), 4, Or.inr (by decide), ?_⟩
    change N.pin w (⟨j.val, by omega⟩ : Fin 32).succ = _
    simp [Net.pin, show j.val + 1 ≠ 32 by omega]
  · exact aux (.inl k)
  · exact aux (.inr c)

private def Distinct (t : Catalog) :=
  (t.items.flatMap UnitShape.priv).Nodup ∧
    (t.items.flatMap UnitShape.priv).Disjoint (t.items.flatMap UnitShape.demands)

private theorem distinct_of_check (t : Mode)
    (hc : siteCheck (cellShapes ⟨t.mask, t.top, true⟩) = true) :
    Distinct (catalog t) := by
  have h := partition_distinct 10 hc
  rcases t with ⟨b, i, k⟩
  cases k
  · simp only [cellShapes, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.flatMap_append,
      Distinct, catalog] at h ⊢
    exact ⟨(List.nodup_append.mp h.1).1, List.disjoint_left.mpr fun v hv hu =>
      List.disjoint_left.mp h.2 (List.mem_append_left _ hv) (List.mem_append_left _ hu)⟩
  · exact h

private theorem choice_forall {α β : Type} {l : List α} {f : α → List β}
    (h : (l.flatMap f).Nodup) (i j : Fin l.length) {x : β}
    (hi : x ∈ f (l.get i)) (hj : x ∈ f (l.get j)) : i = j := by
  have hp := List.pairwise_iff_get.mp (List.nodup_flatMap.mp h).2
  rcases lt_trichotomy i j with hlt | he | hgt
  · exact (List.disjoint_left.mp (hp i j hlt) hi hj).elim
  · exact he
  · exact (List.disjoint_left.mp (hp j i hgt) hj hi).elim

private abbrev PrivId (t : Catalog) := (netOf t).Body ⊕ ((netOf t).Wire × Fin 31)

private def privSite (t : Catalog) : PrivId t → (netOf t).V
  | .inl u => .inl (.inl u)
  | .inr w => .inl (.inr (.inr (.inl w)))

private def owner (t : Catalog) : PrivId t → Fin t.items.length
  | .inl u => u.1
  | .inr w => w.1.1

private theorem bend_mem (s : UnitShape) (a : ℕ) (ha : a < s.kind.ports) (v : Lattice)
    (hv : v ∈ (s.output a).via) :
    v ∈ (List.range s.kind.ports).flatMap (fun j => (s.output j).via) :=
  List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha, hv⟩

private theorem site_mem (t : Catalog) (h : gateConditions t) (a : PrivId t)
    (ha : (netPlan t h).vis (privSite t a)) :
    location t (privSite t a) ∈ (shape t (owner t a)).priv := by
  rcases a with ⟨i, j⟩ | ⟨⟨i, j⟩, k⟩
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩)
  · have hk : k.val < ((shape t i).output j.val).via.length := ha
    refine List.mem_append_right _ (bend_mem _ j.val j.isLt _ ?_)
    change ((shape t i).output j.val).via.getD k.val _ ∈ _
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

private theorem priv_unique (t : Catalog) (h : gateConditions t) (hD : Distinct t)
    (a b : PrivId t) (ha : (netPlan t h).vis (privSite t a))
    (hb : (netPlan t h).vis (privSite t b))
    (he : location t (privSite t a) = location t (privSite t b)) : a = b := by
  have same := choice_forall hD.1 (owner t a) (owner t b) (site_mem t h a ha)
    (he.symm ▸ site_mem t h b hb)
  have nd := (List.nodup_flatMap.mp hD.1).1 _ (List.get_mem t.items (owner t a))
  have nd' := List.nodup_append.mp nd
  rcases a with ⟨i, j⟩ | ⟨⟨i, j⟩, k⟩ <;> rcases b with ⟨m, n⟩ | ⟨⟨m, n⟩, l⟩ <;>
    change i = m at same <;> subst m
  · have hjn := (List.nodup_map_iff_inj_on List.nodup_range).mp nd'.1 j.val
      (List.mem_range.mpr j.isLt) n.val (List.mem_range.mpr n.isLt) he
    rw [Fin.ext hjn]
  · have hl : l.val < ((shape t i).output n.val).via.length := hb
    exact (nd'.2.2 _ (List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt, rfl⟩) _
      (bend_mem _ n.val n.isLt _ (List.getElem_mem hl)) (by
        change (shape t i).vertex j.val = ((shape t i).output n.val).via.getD l.val _ at he
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some] at he
        exact he)).elim
  · have hk : k.val < ((shape t i).output j.val).via.length := ha
    exact (nd'.2.2 _ (List.mem_map.mpr ⟨n.val, List.mem_range.mpr n.isLt, rfl⟩) _
      (bend_mem _ j.val j.isLt _ (List.getElem_mem hk)) (by
        change ((shape t i).output j.val).via.getD k.val _ = (shape t i).vertex n.val at he
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at he
        exact he.symm)).elim
  · have hk : k.val < ((shape t i).output j.val).via.length := ha
    have hl : l.val < ((shape t i).output n.val).via.length := hb
    change ((shape t i).output j.val).via.getD k.val _ =
      ((shape t i).output n.val).via.getD l.val _ at he
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem hl, Option.getD_some] at he
    have h₁ := (List.nodup_flatMap.mp nd'.2.1).2
    have hr {x y : ℕ} (hx : x < (shape t i).kind.ports) (hy : y < (shape t i).kind.ports)
        (hlt : x < y) : ((shape t i).output x).via.Disjoint ((shape t i).output y).via := by
      have hs := List.pairwise_iff_getElem.mp h₁ x y (by rw [List.length_range]; exact hx)
        (by rw [List.length_range]; exact hy) hlt
      simp only [List.getElem_range] at hs
      exact hs
    have ej : j = n := by
      rcases lt_trichotomy j.val n.val with hlt | hEq | hgt
      · exact (List.disjoint_left.mp (hr j.isLt n.isLt hlt) (List.getElem_mem hk)
          (he.symm ▸ List.getElem_mem hl)).elim
      · exact Fin.ext hEq
      · exact (List.disjoint_left.mp (hr n.isLt j.isLt hgt) (List.getElem_mem hl)
          (he ▸ List.getElem_mem hk)).elim
    subst n
    have hh := (List.nodup_flatMap.mp nd'.2.1).1 j.val (List.mem_range.mpr j.isLt)
    have heq := (List.nodup_iff_injective_get.mp hh) (a₁ := ⟨_, hk⟩) (a₂ := ⟨_, hl⟩) he
    have ekl : k.val = l.val := Fin.mk.inj heq
    rw [show k = l from Fin.ext ekl]

private def demandSite (t : Catalog) (d : Label t) : (netOf t).V :=
  Sum.elim (fun k => .inl (.inr (.inr (.inr k)))) Sum.inr d

private theorem visible_cases (t : Catalog) (h : gateConditions t) (v : (netOf t).V)
    (hv : (netPlan t h).vis v) : (∃ u, v = privSite t u) ∨ ∃ d, v = demandSite t d := by
  rcases v with (b | (a | (q | k))) | c
  · exact Or.inl ⟨.inl b, rfl⟩
  · exact False.elim hv
  · exact Or.inl ⟨.inr q, rfl⟩
  · exact Or.inr ⟨.inl k, rfl⟩
  · exact Or.inr ⟨.inr c, rfl⟩

private theorem loc_demand (t : Catalog) (d : Label t) :
    location t (demandSite t d) = locate t d := by
  cases d <;> rfl

private theorem loc_inj (t : Catalog) (h : gateConditions t) (hD : Distinct t) :
    Set.InjOn (netPlan t h).point {v | (netPlan t h).vis v} := by
  have ne (a : PrivId t) (d : Label t) (ha : (netPlan t h).vis (privSite t a)) :
      location t (privSite t a) ≠ location t (demandSite t d) := by
    rw [loc_demand]
    intro he
    have hm : location t (privSite t a) ∈ t.items.flatMap UnitShape.priv :=
      List.mem_flatMap.mpr ⟨_, List.get_mem t.items (owner t a), site_mem t h a ha⟩
    exact List.disjoint_left.mp hD.2 hm (he.symm ▸ locate_demand t h d)
  intro a ha b hb he
  change location t a = location t b at he
  rcases visible_cases t h a ha with ⟨u, rfl⟩ | ⟨d, rfl⟩ <;>
    rcases visible_cases t h b hb with ⟨v, rfl⟩ | ⟨c, rfl⟩
  · exact congrArg _ (priv_unique t h hD u v ha hb he)
  · exact (ne u c ha he).elim
  · exact (ne v d hb he.symm).elim
  · rw [loc_demand, loc_demand] at he
    exact congrArg _ (locate_inj t he)

private theorem plan_placed (t : Catalog) (h : gateConditions t) : (netPlan t h).Placed t := by
  have orig : inside t (Net.Plan.scale (Layout.castPt (0, 0))) := by
    apply proper_inside
    have h0 (m : Mode) : proper m (0, 0) = true := by
      have hn : 0 < unitScale := by decide
      simp only [proper, decide_eq_true_eq]
      split <;> omega
    exact h0 t
  have hit (a : PrivId t) (ha : (netPlan t h).vis (privSite t a)) :
      inside t (Net.Plan.scale (Layout.castPt (location t (privSite t a)))) :=
    proper_inside (h.2.1 _ (List.mem_flatMap.mpr
      ⟨_, List.get_mem t.items (owner t a), site_mem t h a ha⟩))
  refine ⟨?_, contactPt_scaled t⟩
  rintro (b | (a | (⟨w, j⟩ | k)))
  · exact hit (.inl b) trivial
  · exact orig
  · by_cases hj : j.val < (pathOf t w).via.length
    · exact hit (.inr (w, j)) hj
    · change inside t (Net.Plan.scale (Layout.castPt ((pathOf t w).via.getD j.val (0, 0))))
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hj)]
      exact orig
  · have hs := ((privateEquiv t).symm k).property
    simp only [labels, Finset.mem_sdiff, List.mem_toFinset] at hs
    exact proper_inside ((h.2.2.1 _ hs.1).resolve_right hs.2)

private theorem path_adj (p : Path) (v : Lattice) (j : ℕ) (hj : j ≤ p.via.length) :
    ((v :: p.via).getD j (0, 0), (p.via ++ [p.goal]).getD j (0, 0)) ∈
      (v :: p.via).zip (p.via ++ [p.goal]) := by
  have h₁ : j < (v :: p.via).length := by simp; omega
  have h₂ : j < (p.via ++ [p.goal]).length := by simp; omega
  apply List.mem_iff_getElem.mpr
  refine ⟨j, by simp; omega, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂]

private theorem first_loc (t : Catalog) (w : (netOf t).Wire) (j : Fin 32) :
    location t ((netOf t).front w j) =
      ((shape t w.1).vertex ((shape t w.1).kind.core + w.2.val) ::
        (pathOf t w).via).getD j.val (0, 0) := by
  rcases j with ⟨_ | j, hj⟩
  · rfl
  · simp only [Net.front, Net.pin, Fin.val_castSucc, Nat.succ_ne_zero,
      show j + 1 ≠ 32 by omega, ↓reduceDIte, Nat.add_sub_cancel, location]
    simp [List.getD_eq_getElem?_getD]

private theorem last_loc (t : Catalog) (w : (netOf t).Wire) :
    location t ((netOf t).pin w 32) = (pathOf t w).goal := by
  have hx : (netOf t).pin w 32 = demandSite t ((netOf t).dest w.1 w.2) := rfl
  rw [hx]
  exact (loc_demand t ((netOf t).dest w.1 w.2)).trans (dest_loc t w)

private theorem transits (t : Catalog) (h : gateConditions t) (w : (netOf t).Wire) (j : Fin 32) :
    ((netPlan t h).slice (σ := identOrder _) (.inl (w, j))).edge ∈ (shape t w.1).arms := by
  let l := (pathOf t w).via
  let k : Fin 32 := ⟨min j.val l.length, by omega⟩
  have hk : k.val ≤ l.length := min_le_right ..
  rw [Net.Plan.slice_edge]
  change (location t ((netOf t).front w k), location t ((netOf t).exitAt w j l.length)) ∈ _
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨w.2.val, List.mem_range.mpr w.2.isLt, ?_⟩
  have hx : location t ((netOf t).exitAt w j l.length) =
      (l ++ [(pathOf t w).goal]).getD k.val (0, 0) := by
    unfold Net.exitAt
    split
    next hj =>
      have he : k.val = j.val := min_eq_left hj.le
      simp only [Net.pin, Fin.val_succ, Nat.succ_ne_zero,
        show j.val + 1 ≠ 32 from by have hn := h.1 w; change l.length < 32 at hn; omega,
        ↓reduceDIte, Nat.add_sub_cancel, location]
      rw [he, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    next hj =>
      have he : k.val = l.length := min_eq_right (le_of_not_gt hj)
      rw [last_loc, he, List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
      simp
  rw [hx, first_loc]
  exact path_adj (pathOf t w) _ k.val hk

private theorem body_arm (s : UnitShape) (a b : Fin s.kind.size)
    (h : primitive s.kind a.val b.val) : (s.vertex a.val, s.vertex b.val) ∈ s.arms := by
  apply List.mem_append_left
  generalize hk : s.kind = k at *
  cases k
  · simp only [primitive] at h
    have hb : b.val < 5 := b.isLt
    exact List.mem_flatMap.mpr ⟨a.val, by simp; omega,
      List.mem_map.mpr ⟨b.val, by simp; omega, rfl⟩⟩
  · exact List.mem_map.mpr ⟨(a, b), (hex_edges a b).mp h, rfl⟩
  · exact List.mem_map.mpr ⟨a.val, List.mem_range.mpr a.isLt, by rw [show b.val = _ from h]⟩

private theorem plan_coherent (t : Catalog) (h : gateConditions t) (hd : Distinct t)
    (hu : ∀ s ∈ t.items, ∀ e ∈ s.arms, Layout.Uses (picture t) e) :
    (netPlan t h).Coherent t (identOrder _) := by
  refine ⟨loc_inj t h hd, ?_, all_cover _ (locate_surj t h)⟩
  rintro (⟨w, j⟩ | e)
  · exact hu _ (List.get_mem t.items w.1) _ (transits t h w j)
  · obtain ⟨i, u, v, hx, hy, he⟩ := e.property
    change Layout.Uses (picture t)
      (location t (.inl (.inl e.val.1)), location t (.inl (.inl e.val.2)))
    rw [hx, hy]
    exact hu _ (List.get_mem t.items i) _ (body_arm (shape t i) u v he)

private theorem catalog_coherent (t : Mode) :
    (netPlan (catalog t) (gateConditions_of t (gates_ok t))).Coherent t (identOrder _) := by
  apply plan_coherent _ _ (distinct_of_check t (sites_ok t.mask t.top))
  exact fun _ hs _ he => unit_uses t hs he

private theorem cell_routed (t : Mode) : (netOf (catalog t)).routed t := by
  have h := gateConditions_of t (gates_ok t)
  exact ⟨identOrder _, fun _ _ => rfl, (netPlan (catalog t) h).frame (catalog_coherent t)
    (plan_placed _ h)⟩

/-! ### Logic of a cell, independent of the geometry of its wires -/

open Network (Gives AtSite ArrayFlow Region incoming pulse)
open Switch (Tag Signed tag names value readers output opposing tally)

private def plays (s : UnitShape) (v : Lattice → ℕ) : Prop :=
  ∃ b : Fin s.kind.ports → Bool, s.kind.allows b ∧
    ∀ p, v p = ∑ j, if (s.output j.val).goal = p then (b j).toNat else 0

private def Target (t : Catalog) (f : Flags) (v : Lattice → ℕ) :=
  (∀ c, v (contactPt t c) = (f c).toNat) ∧
    ∀ p ∈ t.items.flatMap UnitShape.demands, p ∉ border t → v p = 1

private theorem total_profile (t : Catalog) (b : (netOf t).Wire → Bool) :
    let g := fun i : Fin t.items.length => fun p : Lattice =>
      ∑ j : Fin (shape t i).kind.ports,
        if ((shape t i).output j.val).goal = p then (b ⟨i, j⟩).toNat else 0
    ∀ d : (netOf t).Demand, (∑ i, g i) (locate t d) =
      ∑ w : (netOf t).Wire, if (netOf t).dest w.1 w.2 = d then (b w).toNat else 0 := by
  intro g d
  rw [Finset.sum_apply, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  apply Finset.sum_congr rfl
  intro j _
  have he : locate t ((netOf t).dest i j) = locate t d ↔ (netOf t).dest i j = d :=
    (locate_inj t).eq_iff
  have hv := dest_loc t ⟨i, j⟩
  change locate t ((netOf t).dest i j) = ((shape t i).output j.val).goal at hv
  simp only [← hv, he]

private theorem play_iff (t : Catalog) (f : Flags) : (netOf t).solves f ↔
    ∃ v, Gives plays t.items v ∧ Target t f v := by
  classical
  constructor
  · rintro ⟨b, hb, hd⟩
    let g := fun i : Fin t.items.length => fun p : Lattice =>
      ∑ j : Fin (shape t i).kind.ports,
        if ((shape t i).output j.val).goal = p then (b ⟨i, j⟩).toNat else 0
    refine ⟨_, ⟨g, fun i => ⟨fun j => b ⟨i, j⟩, hb i, fun _ => rfl⟩, rfl⟩, ?_, ?_⟩
    · exact fun c => (total_profile t b (.inr c)).trans (hd (.inr c))
    · intro p hm hn
      have hp : p ∈ labels t := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hm,
        fun h => hn (List.mem_toFinset.mp h)⟩
      let i := privateEquiv t ⟨p, hp⟩
      have hx : locate t (.inl i) = p := by simp [locate, i]
      exact (congrArg (∑ j, g j) hx.symm).trans ((total_profile t b (.inl i)).trans (hd (.inl i)))
  · rintro ⟨v, ⟨g, hg, rfl⟩, h₁, h₂⟩
    unfold plays at hg
    choose b hb he using hg
    let β : (netOf t).Wire → Bool := fun w => b w.1 w.2
    refine ⟨β, hb, fun d => ?_⟩
    have ht := total_profile t β d
    have hh : (∑ i, g i) (locate t d) =
        ∑ w : (netOf t).Wire, if (netOf t).dest w.1 w.2 = d then (β w).toNat else 0 := by
      refine Eq.trans ?_ ht
      rw [Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => he i _
    refine hh.symm.trans ?_
    rcases d with i | c
    · have hp := ((privateEquiv t).symm i).property
      simp only [labels, Finset.mem_sdiff, List.mem_toFinset] at hp
      exact h₂ _ hp.1 hp.2
    · exact h₁ c

private theorem play_switch (s : UnitShape) (h : s.kind.ports = 4) (v : Lattice → ℕ) :
    plays s v ↔ ∃ b : Bool, v = fun p => if b then s.demands.count p else 0 := by
  have hs : s.kind = .switch := by cases he : s.kind <;> simp_all [Kind.ports]
  rcases s with ⟨k, vert, out⟩
  change k = .switch at hs
  subst k
  let g (j : ℕ) := (out j).goal
  have hx (b : Bool) (p : Lattice) :
      (∑ j : Fin 4, if g j.val = p then b.toNat else 0) =
        if b then ((List.range 4).map g).count p else 0 := by
    cases b
    · simp
    · rw [Fin.sum_univ_eq_sum_range (fun j => if g j = p then true.toNat else 0)]
      have hh (k : ℕ) : (∑ j ∈ Finset.range k, if g j = p then true.toNat else 0) =
          ((List.range k).map g).count p := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.count_append, ih]
          simp only [List.map_singleton, List.count_cons, List.count_nil,
            beq_iff_eq, zero_add, Bool.toNat_true]
      exact hh 4
  constructor
  · rintro ⟨b, ⟨x, hb⟩, he⟩
    refine ⟨x, funext fun p => (he p).trans ?_⟩
    exact (Finset.sum_congr rfl (fun j _ => by rw [hb j])).trans (hx x p)
  · rintro ⟨b, rfl⟩
    exact ⟨fun _ => b, ⟨b, fun _ => rfl⟩, fun p => (hx b p).symm⟩

private theorem one_choice (s : UnitShape) (h : s.kind ≠ .switch) (v : Lattice → ℕ) :
    plays s v ↔ ∃ j < s.kind.ports, v = pulse (s.output j).goal := by
  have one (b : Fin s.kind.ports → Bool) : s.kind.allows b ↔ ∃! i, b i = true := by
    cases s with
    | mk k _ _ => cases k <;> first | rfl | exact (h rfl).elim
  have weight (k : Fin s.kind.ports) (b : Fin s.kind.ports → Bool) (hb : ∀ i, b i = true ↔ i = k)
      (p : Lattice) : (∑ j, if (s.output j.val).goal = p then (b j).toNat else 0) =
        pulse (s.output k.val).goal p := by
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · simp [pulse, (hb k).mpr rfl]
    · intro j _ hj
      have h0 : b j = false := by simpa using mt (hb j).mp hj
      simp [h0]
  constructor
  · rintro ⟨b, hb, he⟩
    obtain ⟨k, hk, hu⟩ := (one b).mp hb
    exact ⟨k.val, k.isLt, funext fun p => (he p).trans (weight k b
      (fun i => ⟨hu i, fun e => e.symm ▸ hk⟩) p)⟩
  · rintro ⟨i, hi, rfl⟩
    let k : Fin s.kind.ports := ⟨i, hi⟩
    let b := fun j => decide (j = k)
    refine ⟨b, (one _).mpr ⟨k, by simp [b], fun _ h => of_decide_eq_true h⟩, fun p => ?_⟩
    exact (weight k b (fun _ => decide_eq_true_iff) p).symm

private theorem fork_options (i j r : ℕ) (hr : r < 8) (v) :
    plays (forkShapeAt i j r) v ↔ AtSite (boxSite i) j r v := by
  have hne : (forkShapeAt i j r).kind ≠ .switch := by simp [forkShapeAt]; split <;> simp
  rw [one_choice _ hne]
  let q := boxSite i
  have e (a : ℕ) : ((forkShapeAt i j r).output a).goal =
      if a = 0 then q j r else if a = 1 then q (j + 1) r else q j (r + 1) := by
    simp only [forkShapeAt, q, boxSite]
    split_ifs <;> congr 1 <;> apply Prod.ext <;> simp <;> ring
  unfold AtSite
  have hport : (forkShapeAt i j r).kind.ports = if r = 7 then 2 else 3 := by
    simp [forkShapeAt]; split <;> rfl
  rw [hport]
  constructor
  · rintro ⟨k, hk, he⟩
    rw [e] at he
    rcases show k = 0 ∨ k = 1 ∨ (k = 2 ∧ r < 7) by split at hk <;> omega with
      rfl | rfl | ⟨rfl, hlt⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr ⟨hlt, he⟩)
  · rintro (he | he | ⟨hlt, he⟩)
    · exact ⟨0, by split <;> omega, by rw [e]; exact he⟩
    · exact ⟨1, by split <;> omega, by rw [e]; exact he⟩
    · exact ⟨2, by split <;> omega, by rw [e]; exact he⟩

private def arrayGroup (c : ℕ) :=
  (List.range 20).flatMap fun j => (List.range 8).map (forkShapeAt c j)

private theorem array_group (c : ℕ) (v) : Gives plays (arrayGroup c) v ↔ ArrayFlow (boxSite c) v :=
  Network.arrayFlow_iff plays (boxSite c) (forkShapeAt c)
    (fun j _ r hr => fork_options c j r hr) v

private theorem groups_eq (t : Mode) : cellShapes t = shell t.mask t.top ++
    (arrayGroup 5 ++ (arrayGroup 6 ++ arrayGroup 7)) ++
      (if t.bottom then [bottomShape] else []) := by
  simp only [cellShapes, coreShapes, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

private theorem gives_groups (t : Mode)
    (hs : ∀ s ∈ switches t, s.kind.ports = 4) (v) : Gives plays (cellShapes t) v ↔
    ∃ z g h i, ArrayFlow (boxSite 5) g ∧ ArrayFlow (boxSite 6) h ∧ ArrayFlow (boxSite 7) i ∧
      v = output (rowsOf t) z + (g + (h + i)) := by
  have hw := Switch.gives_switches plays UnitShape.demands (switches t)
    (fun s h => play_switch _ (hs s h))
  rw [groups_eq]
  simp only [Network.gives_append, array_group]
  constructor
  · rintro ⟨_, y, ⟨x, _, hx, ⟨g, _, hg, ⟨h, i, hh, hi, rfl⟩, rfl⟩, rfl⟩, hy, rfl⟩
    obtain ⟨z, hz⟩ := (hw (x + y)).mp ((Network.gives_append _ _ _ _).mpr ⟨x, y, hx, hy, rfl⟩)
    refine ⟨z, g, h, i, hg, hh, hi, ?_⟩
    unfold rowsOf
    rw [← hz, add_right_comm]
  · rintro ⟨z, g, h, i, hg, hh, hi, rfl⟩
    have hh' := (hw _).mpr ⟨z, rfl⟩
    obtain ⟨x, y, hx, hy, he⟩ := (Network.gives_append _ _ _ _).mp hh'
    refine ⟨_, y, ⟨x, _, hx, ⟨g, _, hg, ⟨h, i, hh, hi, rfl⟩, rfl⟩, rfl⟩, hy, ?_⟩
    unfold rowsOf
    rw [he, add_right_comm]

private theorem box_inj {c d j r k i : ℕ} (hc : 5 ≤ c ∧ c ≤ 7) (hd : 5 ≤ d ∧ d ≤ 7)
    (_hj : j < 21) (_hr : r < 8) (_hk : k < 21) (_hi : i < 8)
    (h : boxSite c j r = boxSite d k i) : c = d ∧ j = k ∧ r = i := by
  rcases show c = 5 ∨ c = 6 ∨ c = 7 by omega with rfl | rfl | rfl <;>
    rcases show d = 5 ∨ d = 6 ∨ d = 7 by omega with rfl | rfl | rfl <;>
    norm_num [boxSite, projectAt, stretch, center, unitScale, radiusUnit, Prod.ext_iff] at h ⊢ <;>
    omega

private theorem box_band {c j r : ℕ} (hc : 5 ≤ c ∧ c ≤ 7) (hr : r < 8) :
    band (boxSite c j r) = true := by
  rcases show c = 5 ∨ c = 6 ∨ c = 7 by omega with rfl | rfl | rfl <;>
    norm_num [band, boxSite, projectAt, stretch, center, unitScale, radiusUnit, abs_eq_max_neg] <;>
    omega

private theorem contact_not_band (t : Mode) (a : Contact) : band (contactPt t a) = false := by
  have h : ∀ u : Fin 3, ∀ c : Contact, band (contactPt ⟨false, u, false⟩ c) = false := by
    decide +kernel
  exact h t.top a

private theorem box_not_border {c j r : ℕ} (hc : 5 ≤ c ∧ c ≤ 7) (hr : r < 8) (t : Mode) :
    boxSite c j r ∉ border t := by
  intro he
  obtain ⟨a, ha⟩ := (border_iff t _).mp he
  have h := contact_not_band t a
  rw [ha, box_band hc hr] at h; contradiction

private theorem top_region {x : Lattice} (h : x ∈ topSites) :
    ∃ c, (5 ≤ c ∧ c ≤ 7) ∧ ∃ j < 20, boxSite c j 0 = x := by
  obtain ⟨c, hc, hj⟩ := List.mem_flatMap.mp h
  obtain ⟨j, hl, rfl⟩ := List.mem_map.mp hj
  exact ⟨c, (show ∀ i ∈ ([5, 6, 7] : List ℕ), 5 ≤ i ∧ i ≤ 7 by decide) c hc,
    j, List.mem_range.mp hl, rfl⟩

private theorem net_goals (t : Mode) (p : Lattice) :
    p ∈ (cellShapes t).flatMap UnitShape.demands ↔
      p ∈ (rowsOf t).flatten ∨ Region (boxSite 5) p ∨
        Region (boxSite 6) p ∨ Region (boxSite 7) p := by
  have arr (c : ℕ) : p ∈ (arrayGroup c).flatMap UnitShape.demands ↔ Region (boxSite c) p := by
    have aux (j r : ℕ) (hr : r < 8) : p ∈ (forkShapeAt c j r).demands ↔
        boxSite c j r = p ∨ boxSite c (j + 1) r = p ∨ r < 7 ∧ boxSite c j (r + 1) = p := by
      have e (a : ℕ) : ((forkShapeAt c j r).output a).goal = if a = 0 then boxSite c j r
          else if a = 1 then boxSite c (j + 1) r else boxSite c j (r + 1) := by
        simp only [forkShapeAt, boxSite]
        split_ifs <;> congr 1 <;> apply Prod.ext <;> simp <;> ring
      have hport : (forkShapeAt c j r).kind.ports = if r = 7 then 2 else 3 := by
        simp [forkShapeAt]; split <;> rfl
      rw [UnitShape.demands, hport, List.mem_map]
      simp only [List.mem_range, e]
      constructor
      · rintro ⟨k, hk, he⟩
        rcases show k = 0 ∨ k = 1 ∨ (k = 2 ∧ r < 7) by split at hk <;> omega with
          rfl | rfl | ⟨rfl, hlt⟩
        · exact Or.inl he
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr ⟨hlt, he⟩)
      · rintro (he | he | ⟨hlt, he⟩)
        · exact ⟨0, by split <;> omega, he⟩
        · exact ⟨1, by split <;> omega, he⟩
        · exact ⟨2, by split <;> omega, he⟩
    simp only [arrayGroup, List.flatMap_assoc, List.flatMap_map, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨j, hj, r, hr, h⟩
      rcases (aux _ _ hr).mp h with h | h | ⟨hl, h⟩
      · exact ⟨_, by omega, _, hr, h⟩
      · exact ⟨_, by omega, _, hr, h⟩
      · exact ⟨j, by omega, r + 1, by omega, h⟩
    · rintro ⟨j, hj, r, hr, h⟩
      by_cases he : j = 20
      · subst j; exact ⟨19, by decide, r, hr, (aux _ _ hr).mpr (Or.inr (Or.inl h))⟩
      · exact ⟨j, by omega, r, hr, (aux _ _ hr).mpr (Or.inl h)⟩
  rw [groups_eq]
  have hrows : (rowsOf t).flatten = (switches t).flatMap UnitShape.demands := by
    simp [rowsOf, List.flatMap_def]
  rw [hrows]
  simp only [switches, List.flatMap_append, List.mem_append, arr]
  tauto

private def ShellCheck (t : Mode) :=
  (∀ s ∈ switches t, s.kind.ports = 4) ∧
  Switch.linked (rowsOf t) (tags t) (roots t) (relay t) = true ∧
  (∀ p ∈ (rowsOf t).flatten, if band p then p ∈ topSites
    else p ∈ border t ∨ opposing (symbols t p) = true) ∧
  (∀ i, 5 ≤ i ∧ i ≤ 7 → ∀ j < 20, symbols t (boxSite i j 0) = [operand t i j]) ∧
  (∀ a, symbols t (contactPt t a) = boundarySigns t a.1)

private theorem shell_checked (t : Mode) (h : interfaceCheck t = true) : ShellCheck t := by
  simp only [interfaceCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, List.mem_finRange] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, ?_, ?_, ?_⟩
  · intro p hp
    have e := h.1.1.2 _ hp
    cases hb : band p <;> simpa [hb] using e
  · intro i hi
    exact h.1.2 i ((show ∀ i : ℕ, 5 ≤ i ∧ i ≤ 7 → i ∈ ([5, 6, 7] : List ℕ) by
      intro i hi; simp; omega) _ hi)
  · rintro ⟨a, k⟩; exact h.2 a trivial k trivial

private theorem off_switch (t : Mode) (z : ℕ → Bool) (x : Lattice)
    (h : x ∉ (rowsOf t).flatten) : output (rowsOf t) z x = 0 := by
  have none (l : List (List Lattice)) (hn : x ∉ l.flatten) : readers x l = [] := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.flatten_cons, List.mem_append, not_or] at hn
      simp [readers, List.count_eq_zero_of_not_mem hn.1, ih hn.2]
  simp [output, none _ h, tally]

private theorem band_at {i : ℕ} (hi : 5 ≤ i ∧ i ≤ 7) {x : Lattice} (h : Region (boxSite i) x) :
    band x = true := by
  obtain ⟨j, _, r, hr, rfl⟩ := h
  exact box_band hi hr

private theorem other_box {i u : ℕ} (hi : 5 ≤ i ∧ i ≤ 7) (hu : 5 ≤ u ∧ u ≤ 7) (hne : i ≠ u)
    {g : Lattice → ℕ} (h : ArrayFlow (boxSite i) g) {j r : ℕ} (hj : j < 21) (hr : r < 8) :
    g (boxSite u j r) = 0 := by
  apply Network.off_array _ h
  rintro ⟨k, hk, s, hs, he⟩
  exact hne (box_inj hi hu hk hs hj hr he).1

private def values (t : Mode) (a : ℕ → Bool) (i : ℕ) (j : Fin 20) :=
  value a (operand t i j.val)

private def Agrees (t : Mode) (z a : ℕ → Bool) :=
  ∀ i < (rowsOf t).length, z i = value a (Switch.literal (tags t) i)

private theorem inlet_value {t : Mode} (hc : ShellCheck t) {z a} (h : Agrees t z a)
    {i j r} (hi : 5 ≤ i ∧ i ≤ 7) (hj : j < 21) (hr : r < 8) :
    output (rowsOf t) z (boxSite i j r) = incoming (values t a i) j r := by
  by_cases h₀ : j < 20 ∧ r = 0
  · obtain ⟨hjl, rfl⟩ := h₀
    rw [Switch.output_congr h]
    have he := hc.2.2.2.1 i hi j hjl
    unfold symbols at he
    simp [he, incoming, hjl, values]
  · have hn : boxSite i j r ∉ (rowsOf t).flatten := by
      intro hm
      have he := hc.2.2.1 _ hm
      rw [box_band hi hr, ite_eq_left rfl] at he
      obtain ⟨c, hcc, k, hk, eq⟩ := top_region he
      have hb := box_inj hcc hi (show k < 21 by omega) (by decide) hj hr eq
      exact h₀ (by omega)
    rw [off_switch t z _ hn]
    unfold incoming; split_ifs <;> first | rfl | omega

private def exterior (t : Mode) (a : ℕ → Bool) (s : Side) :=
  ((boundarySigns t s).map (fun p => (value a p).toNat)).sum

private def Fits (t : Mode) (f : Flags) (a : ℕ → Bool) :=
  (∀ c : Contact, exterior t a c.1 = (f c).toNat) ∧
    ∀ i, 5 ≤ i ∧ i ≤ 7 → ∑ j, (values t a i j).toNat = 8

private theorem remote_zero {g h k : Lattice → ℕ} (hg : ArrayFlow (boxSite 5) g)
    (hh : ArrayFlow (boxSite 6) h) (hk : ArrayFlow (boxSite 7) k)
    (p : Lattice) (hp : band p = false) : (g + (h + k)) p = 0 := by
  have no (i : ℕ) (hi : 5 ≤ i ∧ i ≤ 7) : ¬Region (boxSite i) p :=
    fun he => by rw [band_at hi he] at hp; contradiction
  simp only [Pi.add_apply, Network.off_array _ hg (no 5 (by decide)),
    Network.off_array _ hh (no 6 (by decide)), Network.off_array _ hk (no 7 (by decide)), add_zero]

private def picked (i : ℕ) (g h k : Lattice → ℕ) := if i = 5 then g else if i = 6 then h else k

private theorem at_counter {g h k : Lattice → ℕ} (hg : ArrayFlow (boxSite 5) g)
    (hh : ArrayFlow (boxSite 6) h) (hk : ArrayFlow (boxSite 7) k)
    {i j r : ℕ} (hi : 5 ≤ i ∧ i ≤ 7) (hj : j < 21) (hr : r < 8) :
    (g + (h + k)) (boxSite i j r) = picked i g h k (boxSite i j r) := by
  rcases show i = 5 ∨ i = 6 ∨ i = 7 by omega with rfl | rfl | rfl
  · simp [picked, other_box (i := 6) (u := 5) (by decide) hi (by decide) hh hj hr,
      other_box (i := 7) (u := 5) (by decide) hi (by decide) hk hj hr]
  · simp [picked, other_box (i := 5) (u := 6) (by decide) hi (by decide) hg hj hr,
      other_box (i := 7) (u := 6) (by decide) hi (by decide) hk hj hr]
  · simp [picked, other_box (i := 5) (u := 7) (by decide) hi (by decide) hg hj hr,
      other_box (i := 6) (u := 7) (by decide) hi (by decide) hh hj hr]

private theorem counter_result (t : Mode) (a : ℕ → Bool) (i : ℕ) (hi : 5 ≤ i ∧ i ≤ 7) :
    (∃ g, ArrayFlow (boxSite i) g ∧ ∀ j < 21, ∀ r < 8,
      g (boxSite i j r) + incoming (values t a i) j r = 1) ↔
      ∑ j, (values t a i j).toNat = 8 := by
  apply Network.array_cover
  exact fun _ hj _ hr _ hk _ hs he => (box_inj hi hi hj hr hk hs he).2

private theorem switch_result (t : Mode) (f : Flags) (hc : ShellCheck t) :
    (netOf (catalog t)).solves f ↔ ∃ a, Fits t f a := by
  rw [play_iff]
  constructor
  · rintro ⟨v, hv, hterm, hgoal⟩
    obtain ⟨z, g, h, k, hg, hh, hk, rfl⟩ := (gives_groups t hc.1 v).mp hv
    have hr (p : Lattice) (hp : p ∈ (rowsOf t).flatten) (he : relay t p = true) :
        output (rowsOf t) z p = 1 := by
      simp only [relay, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
        List.contains_iff_mem] at he
      have hv := hgoal p ((net_goals t p).mpr (Or.inl hp)) he.2
      rw [Pi.add_apply, remote_zero hg hh hk _ (by simpa using he.1), add_zero] at hv
      exact hv
    obtain ⟨a, ha⟩ := Switch.recover hc.2.1 z hr
    refine ⟨a, ?_, ?_⟩
    · intro c
      have he := hterm c
      change (output (rowsOf t) z + (g + (h + k))) (contactPt t c) = _ at he
      have hs := hc.2.2.2.2 c
      unfold symbols at hs
      rw [Pi.add_apply, remote_zero hg hh hk _ (contact_not_band _ _), add_zero,
        Switch.output_congr ha, hs] at he
      exact he
    · intro i hi
      apply (counter_result t a i hi).mp
      refine ⟨picked i g h k, ?_, ?_⟩
      · rcases show i = 5 ∨ i = 6 ∨ i = 7 by omega with rfl | rfl | rfl
        · exact hg
        · exact hh
        · exact hk
      · intro j hj r hrow
        have hm : boxSite i j r ∈ (cellShapes t).flatMap UnitShape.demands := by
          rw [net_goals]
          rcases show i = 5 ∨ i = 6 ∨ i = 7 by omega with rfl | rfl | rfl
          · exact Or.inr (Or.inl ⟨j, hj, r, hrow, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨j, hj, r, hrow, rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨j, hj, r, hrow, rfl⟩))
        have he := hgoal _ hm (box_not_border hi hrow t)
        rw [Pi.add_apply, inlet_value hc ha hi hj hrow,
          at_counter hg hh hk hi hj hrow, add_comm] at he
        exact he
  · rintro ⟨a, hterm, hall⟩
    let z := fun i => value a (Switch.literal (tags t) i)
    have ha : Agrees t z a := fun _ _ => rfl
    obtain ⟨g, hg, he⟩ := (counter_result t a 5 (by decide)).mpr (hall 5 (by decide))
    obtain ⟨h, hh, hf⟩ := (counter_result t a 6 (by decide)).mpr (hall 6 (by decide))
    obtain ⟨k, hk, hu⟩ := (counter_result t a 7 (by decide)).mpr (hall 7 (by decide))
    let tot := output (rowsOf t) z + (g + (h + k))
    have at_site (i : ℕ) (hi : 5 ≤ i ∧ i ≤ 7) (j r : ℕ) (hj : j < 21) (hr : r < 8) :
        tot (boxSite i j r) = 1 := by
      unfold tot
      rw [Pi.add_apply, inlet_value hc ha hi hj hr, at_counter hg hh hk hi hj hr, add_comm]
      rcases show i = 5 ∨ i = 6 ∨ i = 7 by omega with rfl | rfl | rfl
      · exact he _ hj _ hr
      · exact hf _ hj _ hr
      · exact hu _ hj _ hr
    refine ⟨tot, (gives_groups t hc.1 _).mpr ⟨z, g, h, k, hg, hh, hk, rfl⟩, ?_, ?_⟩
    · intro c
      have hs := hc.2.2.2.2 c
      unfold symbols at hs
      change (output (rowsOf t) z + (g + (h + k))) (contactPt t c) = _
      rw [Pi.add_apply, remote_zero hg hh hk _ (contact_not_band _ _), add_zero,
        Switch.output_congr ha, hs]
      exact hterm c
    · intro p hp hn
      have region_ok (i) (hi : 5 ≤ i ∧ i ≤ 7) (hr : Region (boxSite i) p) : tot p = 1 := by
        obtain ⟨j, hj, r, hrow, rfl⟩ := hr
        exact at_site i hi j r hj hrow
      rcases (net_goals t p).mp hp with hw | h₁ | h₂ | h₃
      · have hv := hc.2.2.1 p hw
        split at hv
        · obtain ⟨i, hi, j, hj, rfl⟩ := top_region hv
          exact at_site i hi j 0 (by omega) (by decide)
        next hv' =>
          unfold tot
          rw [Pi.add_apply, remote_zero hg hh hk _ (by simpa using hv'), add_zero,
            Switch.output_congr ha]
          exact Switch.complementary (hv.resolve_left hn) a
      · exact region_ok 5 (by decide) h₁
      · exact region_ok 6 (by decide) h₂
      · exact region_ok 7 (by decide) h₃

private theorem by_four (v : ℕ → Bool) :
    (∑ j : Fin 20, (v (j.val / 4)).toNat) = 4 *
      ((v 0).toNat + (v 1).toNat + (v 2).toNat + (v 3).toNat + (v 4).toNat) := by
  let w (j : ℕ) := (v (j / 4)).toNat
  rw [show (∑ j : Fin 20, (v (j.val / 4)).toNat) = ∑ j ∈ Finset.range 20, w j from
    Fin.sum_univ_eq_sum_range w 20]
  norm_num [Finset.sum_range_succ, w]
  ring

private theorem three_gates (t : Mode) (a : ℕ → Bool) :
    (∀ i, 5 ≤ i ∧ i ≤ 7 → ∑ j, (values t a i j).toNat = 8) ↔
    gate t.mask (a 0) (a 1) (a 2) (a 3) (a 4) (a 8) (a 9) (a 10) := by
  have h (i : ℕ) : (∑ j, (values t a i j).toNat) = 4 *
      ((value a (operand t i 0)).toNat + (value a (operand t i 4)).toNat +
        (value a (operand t i 8)).toNat + (value a (operand t i 12)).toNat +
        (value a (operand t i 16)).toNat) :=
    by_four (fun k => value a ((operands t.mask i).getD k (0, false)))
  have aux (p : ℕ → Prop) : (∀ i, 5 ≤ i ∧ i ≤ 7 → p i) ↔ (p 5 ∧ p 6 ∧ p 7) := by
    refine ⟨fun hp => ⟨hp _ (by decide), hp _ (by decide), hp _ (by decide)⟩, ?_⟩
    rintro ⟨a, b, c⟩ i hi
    rcases show i = 5 ∨ i = 6 ∨ i = 7 by omega with rfl | rfl | rfl <;> assumption
  rw [aux, h, h, h]
  cases hm : t.mask <;>
    norm_num [gate, operand, operands, hm, value, List.getD_eq_getElem?_getD] <;> omega

private theorem ports_iff (t : Mode) (a : ℕ → Bool) (f : Flags) :
    (∀ c : Contact, exterior t a c.1 = (f c).toNat) ↔
    f = sides (!(a 0)) (!(a 1)) (a 2 || (t.bottom && a 11)) (a 3) ∧
      (t.bottom = true → a 2 = true → a 11 = false) := by
  constructor
  · intro h
    have val (s : Side) (k : Fin 4) := h (s, k)
    constructor
    · funext ⟨s, k⟩
      specialize val s k
      rcases (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) s with
        rfl | rfl | rfl | rfl
      · apply (show Function.Injective Bool.toNat by decide)
        simpa [exterior, boundarySigns, value, sides] using val.symm
      · apply (show Function.Injective Bool.toNat by decide)
        simpa [exterior, boundarySigns, value, sides] using val.symm
      · cases hb : t.bottom <;> cases hx : a 2 <;> cases hy : a 11 <;>
          cases hf : f (2, k) <;> simp [exterior, boundarySigns, value, sides, hb, hx, hy, hf] at *
      · apply (show Function.Injective Bool.toNat by decide)
        simpa [exterior, boundarySigns, value, sides] using val.symm
    · intro hb hs
      have eq := val 2 0
      cases hy : a 11
      · rfl
      cases hx : f (2, 0) <;> simp [exterior, boundarySigns, value, hb, hs, hy, hx] at eq
  · rintro ⟨rfl, hc⟩ ⟨s, k⟩
    rcases (show ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by decide) s with
      rfl | rfl | rfl | rfl <;> simp [exterior, boundarySigns, value, sides]
    cases hb : t.bottom <;> cases hx : a 2 <;> cases hy : a 11 <;> simp_all

private theorem fits_iff (t : Mode) (f : Flags) : (∃ a, Fits t f a) ↔ transfer t f := by
  simp only [Fits, ports_iff, three_gates]
  constructor
  · rintro ⟨a, ⟨he, _⟩, hg⟩
    have h := (gate_iff t.mask (a 0) (a 1) (a 2) (a 3)).mp ⟨_, _, _, _, hg⟩
    exact ⟨a 0, a 1, a 11, by rw [he, h.1, h.2]⟩
  · rintro ⟨n, w, cap, rfl⟩
    let e := w || (t.mask && n)
    obtain ⟨o, u, v, z, hg⟩ := (gate_iff t.mask n w n e).mpr ⟨rfl, rfl⟩
    let a := fun i => [n, w, n, e, o, false, false, false, u, v, z, cap && !n].getD i false
    refine ⟨a, ⟨?_, ?_⟩, hg⟩
    · change sides (!n) (!w) (n || (t.bottom && cap)) e =
        sides (!n) (!w) (n || (t.bottom && (cap && !n))) e
      cases n <;> simp
    · intro _ hn
      change n = true at hn
      change (cap && !n) = false
      simp [hn]

private theorem cell_netlist (t : Mode) :
    ∀ f, (netOf (catalog t)).solves f ↔ transfer t f := by
  have hc : interfaceCheck t = true := by
    rcases t with ⟨b, i, c⟩
    cases b
    · exact interface_false i c
    · exact interface_true i c
  exact fun f => (switch_result t f (shell_checked t hc)).trans (fits_iff t f)

private theorem Net.Frame.finish {N : Net} {t : Mode} {σ : N.Ordering} (s : N.Frame t σ) :
    ∃ p : N.V → Point, Function.Injective p ∧ (∀ c, p (.inr c) = terminal t c) ∧
      (∀ i, inside t (p (.inl i))) ∧ ∀ a b c d, (N.expand σ).Adj a b → (N.expand σ).Adj c d →
        ({a, b} : Set _) ≠ {c, d} → clean (p a) (p b) (p c) (p d) := by
  classical
  have ho : IsOpen {p | inside t p} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt continuous_snd continuous_const)))
  obtain ⟨p, hpi, hp, hd, he⟩ := Layout.assemble (fun e : N.Bone σ => e.isLeft) N.socket s.pos
    _ ho s.cover (N.socket_unique σ) s.ends s.ne s.clear s.mid diamond_clean
  have move (v : N.V) : p v = s.pos v ∨ (inside t (p v) ∧ ∃ x, v = .inl x) := by
    obtain ⟨i, k, hk, rfl⟩ := s.cover v
    by_cases ha : 3 ≤ k.val
    · exact Or.inl (hp i k ha)
    have hi := hk.resolve_right ha
    refine Or.inr ⟨hd i k hi (by omega), ?_⟩
    rcases i with ⟨w, j⟩ | e
    · simp [Net.socket, show k.val < 3 by omega, Net.hidden]
    · cases hi
  have hh (a b c d) (hab : N.raw σ a b) (hcd : N.raw σ c d)
      (hn : ({a, b} : Set _) ≠ {c, d}) : clean (p a) (p b) (p c) (p d) := by
    obtain ⟨i, k, l, hi, rfl, rfl⟩ := N.raw_socket _ _ _ hab
    obtain ⟨j, r, u, hj, rfl, rfl⟩ := N.raw_socket _ _ _ hcd
    exact he _ _ _ _ _ _ hi hj hn
  refine ⟨p, hpi, ?_, ?_, ?_⟩
  · intro c
    rcases move (.inr c) with h | ⟨-, _, heq⟩
    · exact h.trans (s.boundary c)
    · cases heq
  · intro i
    rcases move (.inl i) with h | h
    · rw [h]; exact s.region i
    · exact h.1
  · intro a b c d hab hcd hn
    rw [expand, SimpleGraph.fromRel_adj] at hab hcd
    rcases hab.2 with h₁ | h₁ <;> rcases hcd.2 with h₂ | h₂
    · exact hh _ _ _ _ h₁ h₂ hn
    · exact (hh _ _ _ _ h₂ h₁ (by rwa [Set.pair_comm d c, ne_comm])).swap.exchange
    · exact (hh _ _ _ _ h₁ h₂ (by rwa [Set.pair_comm b a])).swap
    · exact (hh _ _ _ _ h₁ h₂
      (by rwa [Set.pair_comm b a, Set.pair_comm d c])).swap.exchange.swap.exchange

private theorem tiled_transport {V W : Type} (e : V ≃ W) (G : SimpleGraph V) (H : SimpleGraph W)
    (active : V → Prop) (active' : W → Prop) (ha : ∀ v, active v ↔ active' (e v))
    (he : ∀ v w, G.Adj v w ↔ H.Adj (e v) (e w)) (h : tiled G active) : tiled H active' := by
  obtain ⟨next, hn⟩ := h
  refine ⟨fun v => e (next (e.symm v)), ?_⟩
  intro v
  obtain ⟨x, rfl⟩ := e.surjective v
  simp only [e.symm_apply_apply, ← ha, ← he, ne_eq, e.injective.eq_iff]
  exact hn x

private theorem draw_expansion (N : Net) (t : Mode) (h : N.routed t) :
    ∃ σ : N.Ordering, N.reorders σ ∧ ∃ P : Patch, P.safe ∧ P.drawn t ∧
      ∀ f, P.spans f ↔ tiled (N.expand σ) (Sum.elim (fun _ => True) (fun c => f c = true)) := by
  classical
  obtain ⟨σ, ho, ⟨s⟩⟩ := h
  let e := (Fintype.equivFin N.Inner).symm
  let q := Equiv.sumCongr e (Equiv.refl Contact)
  let P : Patch := ⟨Fintype.card N.Inner, (N.expand σ).comap q⟩
  refine ⟨σ, ho, P, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro c d hcd
    obtain ⟨w, j, k, he, -⟩ := N.at_contact σ c (.inr d) hcd
    cases he
  · intro c d v hv hw
    obtain ⟨w, j, k, he, hl⟩ := N.at_contact σ c (q v) hv
    obtain ⟨w', j', k', he', hr⟩ := N.at_contact σ d (q v) hw
    have hx := he.symm.trans he'
    simp only [Net.hidden, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact Sum.inr.inj (hl.symm.trans hr)
  · obtain ⟨p, hp, hpc, hpi, hc⟩ := s.finish
    refine ⟨p ∘ q, hp.comp q.injective, hpc, fun i => hpi (e i), ?_⟩
    intro a b c d hab hcd hn
    apply hc _ _ _ _ hab hcd
    simpa only [ne_eq, Set.pair_eq_pair_iff, q.injective.eq_iff] using hn
  · intro f
    have ha : ∀ x : Vertex P.size,
        Sum.elim (fun _ => True) (fun c => f c = true) x ↔
          Sum.elim (fun _ => True) (fun c => f c = true) (q x) := by
      rintro (i | c) <;> rfl
    refine ⟨tiled_transport q P.graph (N.expand σ) _ _ ha (fun _ _ => Iff.rfl), ?_⟩
    refine tiled_transport q.symm (N.expand σ) P.graph _ _ ?_ ?_
    · intro x
      simpa using (ha (q.symm x)).symm
    · intro x y
      change _ ↔ (N.expand σ).Adj (q (q.symm x)) (q (q.symm y))
      simp

private theorem cell_drawing (t : Mode) :
    let N := netOf (catalog t)
    ∃ σ : N.Ordering, N.reorders σ ∧ ∃ P : Patch, P.safe ∧ P.drawn t ∧
      ∀ f, P.spans f ↔ tiled (N.expand σ) (Sum.elim (fun _ => True) (fun c => f c = true)) :=
  draw_expansion _ _ (cell_routed t)

private theorem patches : ∃ P : Mode → Patch,
    ∀ t, (P t).safe ∧ (P t).drawn t ∧ ∀ f, (P t).spans f ↔ transfer t f := by
  refine Classical.axiomOfChoice (r := fun (t : Mode) (p : Patch) =>
    p.safe ∧ p.drawn t ∧ ∀ f, p.spans f ↔ transfer t f) ?_
  intro t
  obtain ⟨σ, ho, P, ha, hd, hp⟩ := cell_drawing t
  exact ⟨P, ha, hd, fun f =>
    (hp f).trans ((expands_iff _ σ ho f).trans (cell_netlist t f))⟩

/-! ### Numbering vertices and serializing the edge blocks -/

private def square : Instance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)],
  4, [(0, 1), (1, 2), (2, 3), (3, 0)])

private def good (i : Instance) : Prop := WellFormed i ∧ PartitionIntoIsomorphicSubgraphsFeasible i

private def corners (i : Fin 4) : Lattice := [(0, 0), (1, 0), (1, 1), (0, 1)][i.val]

private theorem square_good : good square := by
  have hinj : Function.Injective (realPt ∘ corners) := by
    intro a b hab
    have hp : corners a = corners b := by
      simpa [Function.comp, realPt, Prod.ext_iff] using hab
    exact (show ∀ i j, corners i = corners j → i = j by decide +kernel) a b hp
  have draw : (Graph square).IsPlanar := by
    refine Or.inr ⟨realPt ∘ corners, hinj, fun _ _ h => hinj.ne h.ne, ?_⟩
    intro a b c d hab hcd hne
    apply clean_of_pairTest
    change (a : Fin 4) ≠ b ∧ _ at hab
    change (c : Fin 4) ≠ d ∧ _ at hcd
    have neq : ¬((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hne rfl
      · exact hne (Set.pair_comm _ _)
    clear hne
    revert a b c d
    decide +kernel
  refine ⟨⟨⟨?_, ?_, ⟨1, by decide, rfl⟩⟩, rfl, draw⟩, 1, by decide, fun _ => 0, ?_⟩
  · decide
  · decide
  intro k
  have hk : (0 : Fin 1) = k := Subsingleton.elim _ _
  refine ⟨⟨fun v => ⟨v, hk⟩, fun h => h⟩, ?_, ?_⟩
  · exact fun _ _ he => congrArg Subtype.val he
  · exact fun v => ⟨v.val, Subtype.ext rfl⟩

private abbrev ring4 := PartitionIntoIsomorphicSubgraphs.Pattern square

private theorem ring4_adj (i j : Fin 4) : ring4.Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  change (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (3, 0)]).Adj i j ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  revert i j; decide +kernel

private def orbit {V : Type} (f : V → V) (v : V) (k : Fin 4) : V :=
  if k = 0 then v else if k = 1 then f v else if k = 2 then f (f v) else f (f (f v))

private theorem turns {V : Type} (G : SimpleGraph V) (h : tiled G (fun _ => True)) :
    ∃ (B : V → Set V), ∀ v, ∃ e : Fin 4 → V, Function.Injective e ∧
      (∀ i, G.Adj (e i) (e (i + 1))) ∧ ∀ w, B w = B v ↔ ∃ i, e i = w := by
  obtain ⟨f, hf⟩ := h
  have step (v : V) (k : Fin 4) : orbit f v (k + 1) = f (orbit f v k) := by
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · rfl
    · exact (hf v trivial).2.2.2.symm
  let B := fun v => Set.range (orbit f v)
  have cycle (v : V) : B (f v) = B v := by
    have rot (k : Fin 4) : orbit f (f v) k = orbit f v (k + 1) := by
      rw [step]
      simp only [orbit]
      split_ifs <;> rfl
    ext x
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k + 1, (rot k).symm⟩
    · rintro ⟨k, rfl⟩; exact ⟨k - 1, by rw [rot, sub_add_cancel]⟩
  refine ⟨B, fun v => ⟨orbit f v, ?_, ?_, ?_⟩⟩
  · intro i j he
    have ha : ∀ k, orbit f v k ≠ orbit f v (k + 1) := by
      intro k; rw [step]; exact (hf _ trivial).2.1.ne
    have hb : ∀ k, orbit f v k ≠ orbit f v (k + 1 + 1) := by
      intro k; rw [step, step]; exact (hf _ trivial).2.2.1.symm
    have cases4 : ∀ i j : Fin 4, i = j ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ i = j + 1 := by decide
    rcases cases4 i j with e | rfl | rfl | rfl
    · exact e
    · exact (ha _ he).elim
    · exact (hb _ he).elim
    · exact (ha _ he.symm).elim
  · intro i; rw [step]; exact (hf _ trivial).2.1
  · intro w
    constructor
    · intro hw
      change w ∈ B v
      rw [← hw]; exact ⟨0, rfl⟩
    · rintro ⟨k, rfl⟩
      unfold orbit
      split_ifs <;> simp only [cycle]

private theorem tiled_pattern (n : ℕ) (edges : List (ℕ × ℕ)) (hn : 0 < n) :
    let i : Instance := (n, edges, square.2.2)
    tiled (Graph i) (fun _ => True) ↔
      (∃ q : ℕ, 0 < q ∧ i.1 = q * 4) ∧ PartitionIntoIsomorphicSubgraphsFeasible i := by
  classical
  intro i
  constructor
  · intro ht
    obtain ⟨B, hB⟩ := turns _ ht
    have : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
    let q := Fintype.card (Set.range B)
    let index := Fintype.equivFin (Set.range B)
    let P : Fin i.1 → Fin q := index ∘ Set.rangeFactorization B
    have hq : 0 < q := Fintype.card_pos
    have fibers (k : Fin q) : ∃ g : ring4 →g (Graph i).induce {v | P v = k},
        Function.Bijective g := by
      obtain ⟨x, rfl⟩ := index.surjective.comp (Set.rangeFactorization_surjective (f := B)) k
      obtain ⟨e, he, hadj, hmem⟩ := hB x
      have hiff (w : Fin i.1) : P w = P x ↔ ∃ j, e j = w := by
        simp only [P, Function.comp_apply, index.injective.eq_iff, Subtype.ext_iff]
        exact hmem w
      let g : Fin 4 → {v | P v = P x} := fun j => ⟨e j, (hiff _).mpr ⟨j, rfl⟩⟩
      refine ⟨⟨g, ?_⟩, ?_, ?_⟩
      · intro a b h
        change (Graph i).Adj (e a) (e b)
        rcases (ring4_adj a b).mp h with rfl | rfl
        · exact hadj _
        · exact (hadj _).symm
      · exact fun a b h => he (congrArg Subtype.val h)
      · intro v
        obtain ⟨j, hj⟩ := (hiff _).mp v.property
        exact ⟨j, Subtype.ext hj⟩
    choose g hg using fibers
    let eqv (k : Fin q) : Fin 4 ≃ {v | P v = k} := Equiv.ofBijective (g k) (hg k)
    let e := (Equiv.sigmaEquivProd (Fin q) (Fin 4)).symm.trans
      ((Equiv.sigmaCongrRight eqv).trans (Equiv.sigmaFiberEquiv P))
    refine ⟨⟨q, hq, ?_⟩, q, hq, P, fun k => ⟨g k, hg k⟩⟩
    simpa only [Fintype.card_prod, Fintype.card_fin] using (Fintype.card_congr e).symm
  · rintro ⟨-, q, -, P, hP⟩
    choose g hg using hP
    let e (k : Fin q) : Fin 4 ≃ {v | P v = k} := Equiv.ofBijective (g k) (hg k)
    let f (v : Fin i.1) := (e (P v) ((e (P v)).symm ⟨v, rfl⟩ + 1)).val
    have rot (k : Fin q) (j : Fin 4) : f (e k j).val = (e k (j + 1)).val := by
      have hh (v : Fin i.1) (hv : P v = k) : f v = (e k ((e k).symm ⟨v, hv⟩ + 1)).val := by
        subst k; rfl
      rw [hh _ (e k j).property]
      simp
    refine ⟨f, fun v _ => ?_⟩
    have cover : ∃ (k : Fin q) (j : Fin 4), (e k j).val = v :=
      ⟨P v, (e (P v)).symm ⟨v, rfl⟩, by simp⟩
    obtain ⟨k, j, he⟩ := cover
    rw [← he]
    simp only [rot]
    refine ⟨trivial, (g k).map_adj ((ring4_adj j _).mpr (Or.inl rfl)), ?_, ?_⟩
    · intro h
      exact (show ∀ j : Fin 4, j + 1 + 1 ≠ j by decide) j ((e k).injective (Subtype.ext h))
    · rw [(show ∀ x : Fin 4, x + 1 + 1 + 1 + 1 = x by decide) j]

private theorem tiles_iff (i : Instance) (hp : i.2.2 = square.2.2) (hn : 0 < i.1) :
    tiled (Graph i) (fun _ => True) ↔
      (∃ q : ℕ, 0 < q ∧ i.1 = q * 4) ∧ PartitionIntoIsomorphicSubgraphsFeasible i := by
  rcases i with ⟨n, es, pat⟩
  change pat = square.2.2 at hp
  subst pat
  exact tiled_pattern n es hn

private def gridSpec (P : Mode → Patch) (m n : ℕ) (bits : List Bool) (i : Instance) : Prop :=
  0 < i.1 ∧ i.2.2 = square.2.2 ∧ i.2.1.Nodup ∧
  (∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
  ∃ loc : (r c : ℕ) → Vertex (P (mode m n bits r c)).size → Fin i.1,
    (∀ x, ∃ r < m, ∃ c < 2 * n, ∃ v, loc r c v = x) ∧
    (∀ r < m, ∀ c < 2 * n, Function.Injective (loc r c)) ∧
    (∀ r < m, ∀ c < 2 * n, ∀ i < m, ∀ j < 2 * n, (r, c) ≠ (i, j) → ∀ v w,
      loc r c v = loc i j w ↔ ∃ a b : Contact, v = .inr a ∧ w = .inr b ∧
        terminal (mode m n bits r c) a + ((1600 * c : ℝ), (-1600 * r : ℝ)) =
          terminal (mode m n bits i j) b + ((1600 * j : ℝ), (-1600 * i : ℝ))) ∧
    ∀ x y, (Graph i).Adj x y ↔ ∃ r < m, ∃ c < 2 * n, ∃ v w,
      loc r c v = x ∧ loc r c w = y ∧ (P (mode m n bits r c)).graph.Adj v w

private def offsetPt (r c : ℕ) : Point := (1600 * c, -1600 * r)

private theorem box_gap {m n r c i j : ℕ} {bits : List Bool} {x y : Point}
    (hr : r < m) (hi : i < m) (hne : (r, c) ≠ (i, j))
    (hx : inside (mode m n bits r c) x) (hy : Net.Plan.box (mode m n bits i j) y) :
    offsetPt r c + x ≠ offsetPt i j + y := by
  intro he
  have hlt {k l : ℕ} (h : k < l) : (k : ℝ) + 1 ≤ l := by exact_mod_cast h
  simp only [offsetPt, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at he
  unfold inside at hx
  unfold Net.Plan.box at hy
  rcases lt_trichotomy c j with h | h | h
  · linarith [hlt h, hx.2.1, hy.1, he.1]
  · subst j
    rcases lt_trichotomy r i with h | h | h
    · have hc : (mode m n bits r c).bottom = false := by simp [mode]; omega
      rw [hc] at hx
      simp only [Bool.false_eq_true, ↓reduceIte] at hx
      linarith [hlt h, hx.2.2.1, hy.2.2.2, he.2]
    · exact hne (by rw [h])
    · have hc : (mode m n bits i c).bottom = false := by simp [mode]; omega
      rw [hc] at hy
      simp only [Bool.false_eq_true, ↓reduceIte] at hy
      linarith [hlt h, hx.2.2.2, hy.2.2.1, he.2]
  · linarith [hlt h, hx.1, hy.2.1, he.1]

private theorem translated_clean {a b c d : Point} (s : Point) (h : clean a b c d) :
    clean (s + a) (s + b) (s + c) (s + d) := by
  intro p hp
  rw [segment_eq_segment, segment_eq_segment, ← segment_translate_image,
    ← segment_translate_image] at hp
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩ := hp
  obtain rfl := add_left_cancel he
  rw [← segment_eq_segment] at hx hy
  have hh := h ⟨hx, hy⟩
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, add_right_inj] at hh ⊢
  exact hh

private theorem patch_segment {t : Mode} {a b p : Point} (ha : Net.Plan.box t a)
    (hb : Net.Plan.box t b) (h : inside t a ∨ inside t b) (hp : p ∈ SimpleGraph.Segment a b) :
    Net.Plan.box t p ∧ (inside t p ∨ p ∈ ({a, b} : Set _)) := by
  have aux {u v : Point} (hu : inside t u) (hv : Net.Plan.box t v)
      (e : p ∈ SimpleGraph.Segment u v) : inside t p ∨ p = v := by
    rw [segment_eq_segment, segment_eq_image] at e
    obtain ⟨θ, ⟨h₀, h₁⟩, rfl⟩ := e
    rcases h₁.eq_or_lt with rfl | ht
    · exact Or.inr (by simp)
    · exact Or.inl (Net.Plan.mix_inside hu hv h₀ ht)
  have hx : inside t p ∨ p ∈ ({a, b} : Set _) := by
    rcases h with h | h
    · exact (aux h hb hp).imp_right Or.inr
    · rw [segment_eq_segment, segment_symm, ← segment_eq_segment] at hp
      exact (aux h ha hp).imp_right Or.inl
  refine ⟨?_, hx⟩
  rcases hx with h | rfl | rfl
  · exact Net.Plan.box_of_inside h
  · exact ha
  · exact hb

private theorem grid_planar (P : Mode → Patch) (h : ∀ t, (P t).safe ∧ (P t).drawn t)
    {m n : ℕ} {bits : List Bool} {i : Instance} (hi : gridSpec P m n bits i) :
    (Graph i).IsPlanar := by
  obtain ⟨_, _, _, _, loc, covers, inj, seam, adj⟩ := hi
  choose pt hp using fun t => (h t).2
  let put := fun r c v => offsetPt r c + pt (mode m n bits r c) v
  have eq (r c j k : ℕ) (hr : r < m) (hc : c < 2 * n) (hj : j < m) (hk : k < 2 * n)
      (v w) : loc r c v = loc j k w ↔ put r c v = put j k w := by
    by_cases he : (r, c) = (j, k)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp only [put, add_right_inj, (hp _).1.eq_iff, (inj _ hr _ hc).eq_iff]
    rw [seam _ hr _ hc _ hj _ hk he]
    constructor
    · rintro ⟨a, b, rfl, rfl, heq⟩
      unfold put
      rw [(hp _).2.1, (hp _).2.1, add_comm (offsetPt r c), add_comm (offsetPt j k)]
      exact heq
    · intro heq
      have hbox (t : Mode) (x : Vertex (P t).size) : Net.Plan.box t (pt t x) := by
        rcases x with a | a
        · exact Net.Plan.box_of_inside ((hp t).2.2.1 a)
        · rw [(hp t).2.1]; exact Net.Plan.box_terminal _ _
      rcases v with a | a
      · exact (box_gap hr hj he ((hp _).2.2.1 a) (hbox _ w) heq).elim
      rcases w with b | b
      · exact (box_gap hj hr (Ne.symm he) ((hp _).2.2.1 b) (hbox _ _) heq.symm).elim
      refine ⟨a, b, rfl, rfl, ?_⟩
      unfold put at heq
      rw [(hp _).2.1, (hp _).2.1, add_comm (offsetPt r c), add_comm (offsetPt j k)] at heq
      exact heq
  choose r hr c hc v hv using covers
  let f := fun x => put (r x) (c x) (v x)
  have hf : Function.Injective f := by
    intro x y hxy
    exact (hv x).symm.trans (((eq _ _ _ _ (hr x) (hc x) (hr y) (hc y) _ _).mpr hxy).trans (hv y))
  have hloc (j k : ℕ) (hj : j < m) (hk : k < 2 * n) (w) : f (loc j k w) = put j k w :=
    (eq _ _ _ _ (hr _) (hc _) hj hk _ _).mp (hv _)
  have seg (j k : ℕ) (u w) (hadj : (P (mode m n bits j k)).graph.Adj u w) {p}
      (hs : p ∈ SimpleGraph.Segment (put j k u) (put j k w)) :
      ∃ q, p = offsetPt j k + q ∧ Net.Plan.box (mode m n bits j k) q ∧
        (inside (mode m n bits j k) q ∨ p ∈ ({put j k u, put j k w} : Set _)) := by
    unfold put at hs
    rw [segment_eq_segment, ← segment_translate_image] at hs
    obtain ⟨q, hq, rfl⟩ := hs
    rw [← segment_eq_segment] at hq
    have hbox (t : Mode) (x : Vertex (P t).size) : Net.Plan.box t (pt t x) := by
      rcases x with a | a
      · exact Net.Plan.box_of_inside ((hp t).2.2.1 a)
      · rw [(hp t).2.1]; exact Net.Plan.box_terminal _ _
    have ha : inside (mode m n bits j k) (pt _ u) ∨ inside (mode m n bits j k) (pt _ w) := by
      rcases u with a | a
      · exact Or.inl ((hp _).2.2.1 _)
      rcases w with b | b
      · exact Or.inr ((hp _).2.2.1 _)
      · exact ((h _).1.1 a b hadj).elim
    obtain ⟨hc', hd⟩ := patch_segment (hbox _ _) (hbox _ _) ha hq
    refine ⟨q, rfl, hc', hd.imp_right ?_⟩
    simp only [put, Set.mem_insert_iff, Set.mem_singleton_iff, add_right_inj, imp_self]
  refine Or.inr ⟨f, hf, fun _ _ hxy => hf.ne hxy.ne, ?_⟩
  intro a b x y hab hxy hn
  obtain ⟨j, hj, k, hk, u, w, rfl, rfl, huv⟩ := (adj _ _).mp hab
  obtain ⟨l, hl, s, hs, z, t, rfl, rfl, hzt⟩ := (adj _ _).mp hxy
  rw [hloc _ _ hj hk, hloc _ _ hj hk, hloc _ _ hl hs, hloc _ _ hl hs]
  by_cases he : (j, k) = (l, s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    apply translated_clean
    apply (hp _).2.2.2 _ _ _ _ huv hzt
    simpa only [ne_eq, Set.pair_eq_pair_iff, (inj _ hj _ hk).eq_iff] using hn
  intro p hmem
  obtain ⟨q, hq, bq, eq₁⟩ := seg j k u w huv hmem.1
  obtain ⟨d, hd, bd, eq₂⟩ := seg l s z t hzt hmem.2
  exact ⟨eq₁.resolve_left fun hq' => box_gap hj hl he hq' bd (hq.symm.trans hd),
    eq₂.resolve_left fun hd' => box_gap hl hj (Ne.symm he) hd' bq (hd.symm.trans hq)⟩

/-! ### Labels for common boundary vertices -/

private abbrev Cell (m n : ℕ) := Fin m × Fin (2 * n)

open Emit (addr)

private def boardPt (m n : ℕ) (bits : List Bool) (r c : ℕ) (a : Contact) :=
  terminal (mode m n bits r c) a + offsetPt r c

private def boardInt (r c : ℕ) (a : Contact) : ℤ × ℤ :=
  let d := 2 * (a.2.val : ℤ) - 3
  let x := 1600 * (c : ℤ)
  let y := -1600 * (r : ℤ)
  if a.1 = 0 then
    if r = 0 then (x + (if c % 2 = 0 then 800 else -800), y + 600 + d)
    else (x + d, y + 800)
  else if a.1 = 1 then (x - 800, y + d)
  else if a.1 = 2 then (x + d, y - 800)
  else (x + 800, y + d)

private theorem boardPt_eq (m n : ℕ) (bits : List Bool) (r c : ℕ) (a : Contact) :
    boardPt m n bits r c a = Layout.castPt (boardInt r c a) := by
  unfold boardPt terminal mode offsetPt Layout.castPt boardInt
  dsimp only
  split_ifs <;> norm_num at *
  all_goals constructor <;> ring

set_option maxHeartbeats 2500000 in
-- Separating the four sides requires all cases of the north boundary direction.
private theorem board_eq (m n : ℕ) (bits : List Bool) (r c i j : ℕ) (a b : Contact) :
    boardPt m n bits r c a = boardPt m n bits i j b ↔ addr r c a = addr i j b := by
  rw [boardPt_eq, boardPt_eq]
  simp only [Layout.castPt, Prod.mk.injEq, Int.cast_inj]
  unfold boardInt addr
  split_ifs <;> simp only [Prod.mk.injEq, Fin.ext_iff, true_and] <;>
    constructor <;> intro h <;> omega

private def connects (r c : ℕ) (a : Contact) (i j : ℕ) (b : Contact) : Prop :=
  a.2 = b.2 ∧ ((r = 0 ∧ i = 0 ∧ c % 2 = 0 ∧ j = c + 1 ∧ a.1 = 0 ∧ b.1 = 0) ∨
    (i = r + 1 ∧ j = c ∧ a.1 = 2 ∧ b.1 = 0) ∨
    (i = r ∧ j = c + 1 ∧ a.1 = 3 ∧ b.1 = 1))

set_option maxHeartbeats 2000000 in
-- Split the two side indices and the parity of the two column indices.
private theorem addr_eq (r c i j : ℕ) (a b : Contact) : addr r c a = addr i j b ↔
    (r = i ∧ c = j ∧ a = b) ∨ connects r c a i j b ∨ connects i j b r c a := by
  rcases a with ⟨s, k⟩
  rcases b with ⟨u, l⟩
  have four : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases four s with rfl | rfl | rfl | rfl <;>
    rcases four u with rfl | rfl | rfl | rfl <;>
    norm_num [addr, connects, Fin.ext_iff] <;> (try split_ifs) <;>
    norm_num [Fin.ext_iff] <;> omega

private def single (m n r c : ℕ) (a : Contact) : Prop :=
  (a.1 = 2 ∧ r + 1 = m) ∨ (a.1 = 1 ∧ c = 0) ∨ (a.1 = 3 ∧ c + 1 = 2 * n)

private def Same {m n} (v : Cell m n) (a : Contact) (w : Cell m n) (b : Contact) :=
  addr v.1 v.2 a = addr w.1 w.2 b

private def paired {m n} (v : Cell m n) (a : Contact) (w : Cell m n) (b : Contact) :=
  connects v.1 v.2 a w.1 w.2 b ∨ connects w.1 w.2 b v.1 v.2 a

private theorem same_cases {m n} (v w : Cell m n) (a b : Contact) :
    Same v a w b ↔ (v = w ∧ a = b) ∨ paired v a w b := by
  rw [Same, addr_eq]
  simp only [paired, Prod.ext_iff, Fin.ext_iff, and_assoc]

private theorem mate_unique {m n} {u v w : Cell m n} {a b d : Contact}
    (h : paired u a v b) (h' : paired u a w d) : v = w ∧ b = d := by
  simp only [paired, connects, Prod.ext_iff, Fin.ext_iff] at *
  omega

private theorem has_mate {m n} (v : Cell m n) (a : Contact) :
    (∃ w : Cell m n, ∃ b, paired v a w b) ↔ ¬single m n v.1 v.2 a := by
  constructor
  · rintro ⟨w, b, h⟩
    simp only [paired, connects, single, Fin.ext_iff] at *
    omega
  intro h
  obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := v
  rcases a with ⟨s, k⟩
  simp only [single] at h
  rcases (show ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by decide) s with
    rfl | rfl | rfl | rfl
  · by_cases e : r = 0
    · by_cases e' : c % 2 = 0
      · exact ⟨(⟨r, hr⟩, ⟨c + 1, by omega⟩), (0, k), Or.inl
          ⟨rfl, Or.inl ⟨e, e, e', rfl, rfl, rfl⟩⟩⟩
      · refine ⟨(⟨r, hr⟩, ⟨c - 1, by omega⟩), (0, k), Or.inr
          ⟨rfl, Or.inl ⟨e, e, ?_, ?_, rfl, rfl⟩⟩⟩ <;> simp <;> omega
    · refine ⟨(⟨r - 1, by omega⟩, ⟨c, hc⟩), (2, k), Or.inr
        ⟨rfl, Or.inr (Or.inl ⟨?_, rfl, rfl, rfl⟩)⟩⟩
      simp; omega
  · norm_num at h
    refine ⟨(⟨r, hr⟩, ⟨c - 1, by omega⟩), (3, k), Or.inr
      ⟨rfl, Or.inr (Or.inr ⟨rfl, ?_, rfl, rfl⟩)⟩⟩
    simp; omega
  · norm_num at h
    exact ⟨(⟨r + 1, by omega⟩, ⟨c, hc⟩), (0, k), Or.inl
      ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩⟩
  · norm_num at h
    exact ⟨(⟨r, hr⟩, ⟨c + 1, by omega⟩), (1, k), Or.inl
      ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩⟩

private def Consistent {m n} (b : Cell m n → Flags) :=
  (∀ v a, single m n v.1 v.2 a → b v a = true) ∧
  ∀ v a w c, connects v.1 v.2 a w.1 w.2 c → b v a ≠ b w c

private theorem consistent_iff {m n} {I : Type} {G : SimpleGraph I} {X : Cell m n → Type}
    (F : Family G (Cell m n) Contact X)
    (hl : ∀ v w a c, F.put v (.inr a) = F.put w (.inr c) ↔ Same v a w c)
    (b : Cell m n → Flags) : F.Matched b ↔ Consistent b := by
  have same v w a c := (hl v w a c).trans (same_cases v w a c)
  constructor
  · rintro ⟨hc, hd⟩
    constructor
    · intro v a hs
      obtain ⟨w, d, he, hb⟩ := hc v a
      rcases (same _ _ _ _).mp he with ⟨rfl, rfl⟩ | hp
      · exact hb
      · exact ((has_mate v a).mp ⟨w, d, hp⟩ hs).elim
    · intro v a w c hp he
      have hvw : v ≠ w := by
        intro hh; subst w; unfold connects at hp; omega
      cases ht : b w c
      · obtain ⟨z, d, hz, hd⟩ := hc v a
        rcases (same _ _ _ _).mp hz with ⟨rfl, rfl⟩ | hmate
        · rw [he, ht] at hd; contradiction
        obtain ⟨rfl, rfl⟩ := mate_unique (Or.inl hp : paired v a w c) hmate
        rw [ht] at hd; contradiction
      · exact hvw (hd v a w c ((same _ _ _ _).mpr (Or.inr (Or.inl hp))) (he.trans ht) ht)
  · rintro ⟨hs, hp⟩
    have diff (v w) (a c) (h : paired v a w c) : b v a ≠ b w c :=
      h.elim (hp _ _ _ _) (fun e => Ne.symm (hp _ _ _ _ e))
    constructor
    · intro v a
      cases h : b v a
      · have hn : ¬single m n v.1 v.2 a := by intro e; rw [hs _ _ e] at h; contradiction
        obtain ⟨w, d, he⟩ := (has_mate v a).mpr hn
        have hg := diff v w a d he
        rw [h] at hg
        exact ⟨w, d, (same _ _ _ _).mpr (Or.inr he), by simpa using Ne.symm hg⟩
      · exact ⟨v, a, rfl, h⟩
    · intro v a w c he ha hb
      rcases (same _ _ _ _).mp he with ⟨rfl, _⟩ | h
      · rfl
      · exact (diff v w a c h (ha.trans hb.symm)).elim

private theorem board_consistent {m n} (hm : 0 < m) (hn : 0 < n) (bits : List Bool) :
    (∃ b : Cell m n → Flags, Consistent b ∧
      ∀ v, transfer (mode m n bits v.1 v.2) (b v)) ↔ accepts m n bits := by
  constructor
  · rintro ⟨b, ⟨hs, hp⟩, ht⟩
    let x (i j : ℕ) := if hi : i < m then
      if hj : j < 2 * n then b (⟨i, hi⟩, ⟨j, hj⟩) else sides false false false false
      else sides false false false false
    have hx (i j) (hi : i < m) (hj : j < 2 * n) : x i j = b (⟨i, hi⟩, ⟨j, hj⟩) := by
      simp [x, hi, hj]
    refine ⟨x, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj; rw [hx i j hi hj]; exact ht _
    · intro j hj k
      rw [hx 0 _ hm (by omega), hx 0 _ hm (by omega)]
      exact hp _ _ _ _ ⟨rfl, Or.inl ⟨rfl, rfl, by simp, rfl, rfl, rfl⟩⟩
    · intro i hi j hj k
      rw [hx i j (by omega) hj, hx _ j hi hj]
      exact hp _ _ _ _ ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
    · intro i hi j hj k
      rw [hx i j hi (by omega), hx i _ hi hj]
      exact hp _ _ _ _ ⟨rfl, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)⟩
    · intro j hj k
      rw [hx _ j (by omega) hj]
      exact hs _ _ (Or.inl ⟨rfl, Nat.sub_add_cancel hm⟩)
    · intro i hi k
      rw [hx i 0 hi (by omega), hx i (2 * n - 1) hi (by omega)]
      exact ⟨hs _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        hs _ _ (Or.inr (Or.inr ⟨rfl, Nat.sub_add_cancel (by omega)⟩))⟩
  · rintro ⟨x, ht, htop, hver, hhor, hs, hlr⟩
    refine ⟨fun v => x v.1 v.2, ⟨?_, ?_⟩, fun v => ht _ v.1.isLt _ v.2.isLt⟩
    · rintro ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ ⟨a, k⟩ (⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩)
      · change r + 1 = m at he
        change x r c _ = true
        rw [show r = m - 1 by omega]; exact hs c hc k
      · change c = 0 at he; subst c; exact (hlr r hr k).1
      · change c + 1 = 2 * n at he
        change x r c _ = true
        rw [show c = 2 * n - 1 by omega]; exact (hlr r hr k).2
    · rintro ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ ⟨a, k⟩ ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ ⟨d, z⟩ h
      simp only [connects] at h
      dsimp only
      rcases h with ⟨rfl, (⟨rfl, rfl, he, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩)⟩
      · have h := htop (c / 2) (by omega) k
        rwa [show 2 * (c / 2) = c by omega] at h
      · exact hver _ hj _ hc k
      · exact hhor _ hr _ hl k

private theorem grid_tiled (P : Mode → Patch)
    (h : ∀ t, (P t).safe ∧ ∀ f, (P t).spans f ↔ transfer t f)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {bits : List Bool} {i : Instance}
    (hi : gridSpec P m n bits i) :
    tiled (Graph i) (fun _ => True) ↔ accepts m n bits := by
  obtain ⟨_, _, _, _, loc, hc, hi, hs, ha⟩ := hi
  let T (v : Cell m n) := mode m n bits v.1 v.2
  let X (v : Cell m n) := Fin (P (T v)).size
  let put : (v : Cell m n) → X v ⊕ Contact → Fin i.1 := fun v => loc v.1 v.2
  have step (v w : Cell m n) (e : v ≠ w) (x y) : put v x = put w y ↔
      ∃ a b, x = .inr a ∧ y = .inr b ∧ Same v a w b := by
    have ne : (v.1.val, v.2.val) ≠ (w.1.val, w.2.val) := by
      simpa only [ne_eq, Prod.ext_iff, Fin.ext_iff] using e
    unfold put
    rw [hs _ v.1.isLt _ v.2.isLt _ w.1.isLt _ w.2.isLt ne]
    exact exists_congr fun a => exists_congr fun b => and_congr_right fun _ =>
      and_congr_right fun _ => board_eq _ _ _ _ _ _ _ _ _
  let F : Family (Graph i) (Cell m n) Contact X := {
    localGraph := fun v => (P (T v)).graph
    put := put
    inj := fun v => hi _ v.1.isLt _ v.2.isLt
    cover := by
      intro x; obtain ⟨r, hr, c, hc, u, he⟩ := hc x
      exact ⟨(⟨r, hr⟩, ⟨c, hc⟩), u, he⟩
    separate := by
      intro v w ne x y e
      obtain ⟨a, b, he, hf, _⟩ := (step _ _ ne x y).mp e
      exact ⟨⟨a, he⟩, b, hf⟩
    edges := by
      intro x y; rw [ha]; constructor
      · rintro ⟨r, hr, c, hc, u, v, he⟩; exact ⟨(⟨r, hr⟩, ⟨c, hc⟩), u, v, he⟩
      · rintro ⟨v, x, y, he⟩; exact ⟨_, v.1.isLt, _, v.2.isLt, x, y, he⟩
    noEdge := fun v => (h (T v)).1.1
    noFork := fun v => (h (T v)).1.2 }
  have hl (v w : Cell m n) (a b : Contact) :
      F.put v (.inr a) = F.put w (.inr b) ↔ Same v a w b := by
    by_cases e : v = w
    · subst w
      rw [(F.inj v).eq_iff, Sum.inr.injEq, same_cases]
      have hn : ¬paired v a v b := by unfold paired connects; omega
      simp [hn]
    · change put _ _ = put _ _ ↔ _
      rw [step _ _ e]
      simp
  rw [F.tiled_iff, ← board_consistent hm hn bits]
  exact exists_congr fun b => and_congr (consistent_iff F hl b)
    (forall_congr' fun v => (h (T v)).2 (b v))

private def header (n m : ℕ) (bits : List Bool) :=
  List.replicate n true ++ false :: (List.replicate m true ++ false :: bits)

private def Patch.rank (p : Patch) := Fintype.equivFin (Vertex p.size)

private def Patch.list (p : Patch) : List (Vertex p.size × Vertex p.size) := by
  classical
  exact (Finset.univ.filter fun e : Vertex p.size × Vertex p.size =>
    p.graph.Adj e.1 e.2 ∧ p.rank e.1 < p.rank e.2).toList

private theorem Patch.mem_list (p : Patch) (x y) :
    (x, y) ∈ p.list ↔ p.graph.Adj x y ∧ p.rank x < p.rank y := by
  classical
  simp [Patch.list]

private def refOf {n : ℕ} : Vertex n → Emit.End := Sum.map Fin.val id

private def table (P : Mode → Patch) : Emit.Table := fun b k d =>
  let p := P ⟨b, k, d⟩
  (p.size, p.list.map (Prod.map refOf refOf))

private def label (P : Mode → Patch) (m n : ℕ) (bits : List Bool) (r c : ℕ)
    (u : Vertex (P (mode m n bits r c)).size) :=
  Emit.number (table P) m n bits r c (refOf u)

private theorem block_eq (P : Mode → Patch) (m n : ℕ) (bits : List Bool) (r c : ℕ) :
    Emit.block (table P) m n bits r c =
      (P (mode m n bits r c)).list.map
        (Prod.map (label P m n bits r c) (label P m n bits r c)) := by
  let q := Emit.number (table P) m n bits r c
  change ((P (mode m n bits r c)).list.map (Prod.map refOf refOf)).map (Prod.map q q) = _
  rw [List.map_map]; rfl

private theorem labeled (P : Mode → Patch) {m n r c : ℕ} (bits : List Bool)
    (hr : r < m) (hc : c < 2 * n) (x) :
    label P m n bits r c x < (Emit.board (table P) m n bits).1 := by
  rcases x with j | p
  · exact (Emit.inner_bounds (table P) bits hr hc j.isLt).2
  · exact lt_of_lt_of_le (Emit.port_lt (table P) bits hr hc p) (Nat.le_add_right _ _)

private theorem label_eq (P : Mode → Patch) {m n r c i j : ℕ} (bits : List Bool)
    (hr : r < m) (hc : c < 2 * n) (hi : i < m) (hj : j < 2 * n) (x y)
    (h : label P m n bits r c x = label P m n bits i j y) :
    ((r, c) = (i, j)) ∨ (∃ a b : Contact, x = .inr a ∧ y = .inr b ∧
      addr r c a = addr i j b) := by
  rcases x with k | a <;> rcases y with l | b
  · obtain ⟨e, f, _⟩ := Emit.inner_eq (table P) bits hc hj k.isLt l.isLt h
    exact Or.inl (Prod.ext e f)
  · have h₁ := (Emit.inner_bounds (table P) bits hr hc k.isLt).1
    exact ((Emit.port_lt (table P) bits hi hj b).not_ge (h₁.trans h.le)).elim
  · have h₁ := (Emit.inner_bounds (table P) bits hi hj l.isLt).1
    exact ((Emit.port_lt (table P) bits hr hc a).not_ge (h₁.trans h.ge)).elim
  · exact Or.inr ⟨a, b, rfl, rfl, (Emit.port_eq (table P) bits hr hc hi hj a b).mp h⟩

private theorem label_inj (P : Mode → Patch) {m n r c : ℕ} (bits : List Bool)
    (hr : r < m) (hc : c < 2 * n) : Function.Injective (label P m n bits r c) := by
  rintro (k | a) (l | b) h
  · have h' := Emit.inner_eq (table P) bits hc hc k.isLt l.isLt h
    exact congrArg Sum.inl (Fin.ext h'.2.2)
  · have e : Emit.shared m n ≤ label P m n bits r c (.inl k) :=
      (Emit.inner_bounds (table P) bits hr hc k.isLt).1
    exact ((Emit.port_lt (table P) bits hr hc b).not_ge (e.trans h.le)).elim
  · have e : Emit.shared m n ≤ label P m n bits r c (.inl l) :=
      (Emit.inner_bounds (table P) bits hr hc l.isLt).1
    exact ((Emit.port_lt (table P) bits hr hc a).not_ge (e.trans h.ge)).elim
  · have e := (Emit.port_eq (table P) bits hr hc hr hc a b).mp h
    rcases (addr_eq _ _ _ _ _ _).mp e with ⟨_, _, e⟩ | h' | h'
    · rw [e]
    · unfold connects at h'; omega
    · unfold connects at h'; omega

private theorem block_mem (P : Mode → Patch) (m n : ℕ) (bits : List Bool) (r c : ℕ) (e) :
    e ∈ Emit.block (table P) m n bits r c ↔ ∃ a b,
      (a, b) ∈ (P (mode m n bits r c)).list ∧ label P m n bits r c a = e.1 ∧
        label P m n bits r c b = e.2 := by
  rw [block_eq, List.mem_map]
  exact ⟨fun ⟨⟨a, b⟩, hg, h⟩ => ⟨a, b, hg, congrArg Prod.fst h, congrArg Prod.snd h⟩,
    fun ⟨a, b, hg, ha, hb⟩ => ⟨(a, b), hg, Prod.ext ha hb⟩⟩

private theorem block_owner (P : Mode → Patch) (hs : ∀ t, (P t).safe)
    {m n r c i j : ℕ} (bits : List Bool) (hr : r < m) (hc : c < 2 * n) (hi : i < m)
    (hj : j < 2 * n) {x y a b} (hxy : (P (mode m n bits r c)).graph.Adj x y)
    (hx : label P m n bits r c x = label P m n bits i j a)
    (hy : label P m n bits r c y = label P m n bits i j b) : (r, c) = (i, j) := by
  by_contra h
  obtain ⟨k, _, rfl, _⟩ := (label_eq P bits hr hc hi hj _ _ hx).resolve_left h
  obtain ⟨l, _, rfl, _⟩ := (label_eq P bits hr hc hi hj _ _ hy).resolve_left h
  exact (hs _).1 k l hxy

private theorem nodup_blocks {α : Type} {m : ℕ} (f : ℕ → List α)
    (hn : ∀ i < m, (f i).Nodup)
    (hd : ∀ i < m, ∀ j < m, ∀ e ∈ f i, e ∈ f j → i = j) : ((List.range m).flatMap f).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i hi => hn i (List.mem_range.mp hi), ?_⟩
  apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
  intro i j hi hj hij
  exact List.disjoint_left.mpr fun a ha hb =>
    hij.ne (hd i (List.mem_range.mp hi) j (List.mem_range.mp hj) a ha hb)

private theorem edges_nodup (P : Mode → Patch) (hs : ∀ t, (P t).safe)
    (m n : ℕ) (bits : List Bool) : (Emit.edges (table P) m n bits).Nodup := by
  have he (r c i j) (hr : r < m) (hc : c < 2 * n) (hi : i < m) (hj : j < 2 * n) (e)
      (ha : e ∈ Emit.block (table P) m n bits r c)
      (hb : e ∈ Emit.block (table P) m n bits i j) : (r, c) = (i, j) := by
    obtain ⟨a, b, hab, xa, xb⟩ := (block_mem _ _ _ _ _ _ _).mp ha
    obtain ⟨x, y, _, hx, hy⟩ := (block_mem _ _ _ _ _ _ _).mp hb
    exact block_owner P hs bits hr hc hi hj ((Patch.mem_list _ _ _).mp hab).1
      (xa.trans hx.symm) (xb.trans hy.symm)
  unfold Emit.edges
  apply nodup_blocks
  · intro r hr
    apply nodup_blocks
    · intro c hc
      rw [block_eq]
      have hu : (P (mode m n bits r c)).list.Nodup := Finset.nodup_toList _
      have hinj := label_inj P bits hr hc
      exact hu.map (fun a b h => Prod.ext (hinj (congrArg Prod.fst h)) (hinj (congrArg Prod.snd h)))
    · intro c hc j hj e hx hy
      exact (Prod.mk.inj (he _ _ _ _ hr hc hr hj e hx hy)).2
  · intro r hr i hi e ha hb
    obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp ha
    obtain ⟨j, hj, hy⟩ := List.mem_flatMap.mp hb
    exact (Prod.mk.inj (he _ _ _ _ hr (List.mem_range.mp hc) hi (List.mem_range.mp hj) e hx hy)).1

private theorem mem_edges (P : Mode → Patch) (m n : ℕ) (bits : List Bool) (e) :
    e ∈ Emit.edges (table P) m n bits ↔ ∃ r < m, ∃ c < 2 * n, ∃ a b,
      (a, b) ∈ (P (mode m n bits r c)).list ∧ label P m n bits r c a = e.1 ∧
        label P m n bits r c b = e.2 := by
  simp only [Emit.edges, List.mem_flatMap, List.mem_range, block_mem]

private theorem edges_simple (P : Mode → Patch) (hs : ∀ t, (P t).safe) (m n : ℕ)
    (bits : List Bool) (e) (he : e ∈ Emit.edges (table P) m n bits) :
    e.1 < (Emit.board (table P) m n bits).1 ∧ e.2 < (Emit.board (table P) m n bits).1 ∧
      e.1 ≠ e.2 ∧ (e.2, e.1) ∉ Emit.edges (table P) m n bits := by
  obtain ⟨r, hr, c, hc, a, b, hab, ha, hb⟩ := (mem_edges _ _ _ _ _).mp he
  obtain ⟨hadj, hlt⟩ := (Patch.mem_list _ _ _).mp hab
  have hinj := label_inj P bits hr hc
  refine ⟨ha ▸ labeled P bits hr hc a, hb ▸ labeled P bits hr hc b,
    fun h => hadj.ne (hinj (ha.trans (h.trans hb.symm))), ?_⟩
  intro h
  obtain ⟨i, hi, j, hj, x, y, hxy, hx, hy⟩ := (mem_edges _ _ _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (block_owner P hs bits hr hc hi hj hadj (ha.trans hy.symm)
    (hb.trans hx.symm))
  obtain rfl := hinj (ha.trans hy.symm)
  obtain rfl := hinj (hb.trans hx.symm)
  exact hlt.not_gt ((Patch.mem_list _ _ _).mp hxy).2

private theorem emit_grid (P : Mode → Patch) (hs : ∀ t, (P t).safe) :
    ∃ emit : List Bool → List Bool, IsPolyTime emit ∧ emit [] = bitEncode square ∧
      ∀ m n, 0 < m → 0 < n → ∀ bits, ∃ i : Instance,
        emit (header n m bits) = bitEncode i ∧ gridSpec P m n bits i := by
  classical
  obtain ⟨emit, hp, he, ht⟩ := Emit.polyBoard (table P) (bitEncode square)
  refine ⟨emit, hp, he, fun m n hm hn bits => ?_⟩
  let B := Emit.board (table P) m n bits
  have hb : 0 < B.1 := by
    simp only [B, Emit.board, Emit.shared, Emit.horizontals]; omega
  let loc (r c : ℕ) (x : Vertex (P (mode m n bits r c)).size) : Fin B.1 :=
    if h : r < m ∧ c < 2 * n then ⟨label P m n bits r c x, labeled P bits h.1 h.2 x⟩ else ⟨0, hb⟩
  have val (r c : ℕ) (hr : r < m) (hc : c < 2 * n) (x) :
      (loc r c x).val = label P m n bits r c x := by simp [loc, hr, hc]
  have hinj (r c) (hr : r < m) (hc : c < 2 * n) : Function.Injective (loc r c) := by
    intro u v h
    apply label_inj P bits hr hc
    rw [← val _ _ hr hc u, ← val _ _ hr hc v, h]
  refine ⟨B, ht _ _ hm hn bits, hb, rfl, edges_nodup P hs _ _ _, edges_simple P hs _ _ _,
    loc, ?_, fun r hr c hc => hinj r c hr hc, ?_, ?_⟩
  · intro x
    by_cases hx : x.val < Emit.shared m n
    · obtain ⟨r, hr, c, hc, a, ha⟩ := Emit.terminal_cover (table P) bits hm hn hx
      exact ⟨r, hr, c, hc, .inr a, Fin.ext ((val _ _ hr hc _).trans ha)⟩
    · obtain ⟨r, hr, c, hc, k, hk, ha⟩ := Emit.inner_cover (table P) bits (le_of_not_gt hx) x.isLt
      exact ⟨r, hr, c, hc, .inl ⟨k, hk⟩, Fin.ext ((val _ _ hr hc _).trans ha)⟩
  · intro r hr c hc i hi j hj hn x y
    rw [Fin.ext_iff, val _ _ hr hc, val _ _ hi hj]
    constructor
    · intro he
      obtain ⟨a, b, rfl, rfl, haddr⟩ := (label_eq P bits hr hc hi hj _ _ he).resolve_left hn
      exact ⟨a, b, rfl, rfl, (board_eq m n bits r c i j a b).mpr haddr⟩
    · rintro ⟨a, b, rfl, rfl, haddr⟩
      exact (Emit.port_eq (table P) bits hr hc hi hj a b).mpr
        ((board_eq m n bits r c i j a b).mp haddr)
  · intro x y
    change (Cslib.Complexity.Karp.edgeGraph B.1 (Emit.edges (table P) m n bits)).Adj x y ↔ _
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, he | he⟩
      · obtain ⟨r, hr, c, hc, a, b, h₁, h₂, h₃⟩ := (mem_edges _ _ _ _ _).mp he
        exact ⟨r, hr, c, hc, a, b, Fin.ext ((val _ _ hr hc _).trans h₂),
          Fin.ext ((val _ _ hr hc _).trans h₃), ((Patch.mem_list _ _ _).mp h₁).1⟩
      · obtain ⟨r, hr, c, hc, a, b, h₁, h₂, h₃⟩ := (mem_edges _ _ _ _ _).mp he
        exact ⟨r, hr, c, hc, b, a, Fin.ext ((val _ _ hr hc _).trans h₃),
          Fin.ext ((val _ _ hr hc _).trans h₂), ((Patch.mem_list _ _ _).mp h₁).1.symm⟩
    · rintro ⟨r, hr, c, hc, a, b, rfl, rfl, he⟩
      refine ⟨(hinj _ _ hr hc).ne he.ne, ?_⟩
      have hh := (P (mode m n bits r c)).rank.injective.ne he.ne
      rcases lt_or_gt_of_ne hh with hlt | hgt
      · exact Or.inl ((mem_edges _ _ _ _ _).mpr ⟨r, hr, c, hc, a, b,
          (Patch.mem_list _ _ _).mpr ⟨he, hlt⟩, (val _ _ hr hc a).symm, (val _ _ hr hc b).symm⟩)
      · exact Or.inr ((mem_edges _ _ _ _ _).mpr ⟨r, hr, c, hc, b, a,
          (Patch.mem_list _ _ _).mpr ⟨he.symm, hgt⟩,
          (val _ _ hr hc b).symm, (val _ _ hr hc a).symm⟩)

private theorem grid_iff (P : Mode → Patch)
    (h : ∀ t, (P t).safe ∧ (P t).drawn t ∧ ∀ f, (P t).spans f ↔ transfer t f)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {bits : List Bool} {i : Instance}
    (hi : gridSpec P m n bits i) : good i ↔ accepts m n bits := by
  rw [← grid_tiled P (fun t => ⟨(h t).1, (h t).2.2⟩) hm hn hi, tiles_iff i hi.2.1 hi.1]
  have hp := grid_planar P (fun t => ⟨(h t).1, (h t).2.1⟩) hi
  have hpat : i.2.2.2.Nodup ∧ ∀ e ∈ i.2.2.2,
      e.1 < i.2.2.1 ∧ e.2 < i.2.2.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.2.2 := by
    rw [hi.2.1]; decide
  unfold good WellFormed PartitionIntoIsomorphicSubgraphs.WellFormed
  rw [hi.2.1]
  exact ⟨fun h => ⟨h.1.1.2.2, h.2⟩, fun h =>
    ⟨⟨⟨⟨hi.2.2.1, hi.2.2.2.1⟩, hi.2.1 ▸ hpat, h.1⟩, rfl, hp⟩, h.2⟩⟩

private theorem decode_iff (i : Instance) :
    partitionIntoFourCyclesPlanarDec (bitEncode i) = true ↔ good i := by
  classical
  simp [partitionIntoFourCyclesPlanarDec, bitDecode_bitEncode, good]

private theorem dense_reduction : PolyManyOneRed denseSatDec partitionIntoFourCyclesPlanarDec := by
  obtain ⟨P, h⟩ := patches
  obtain ⟨emit, ht, he, hb⟩ := emit_grid P (fun t => (h t).1)
  refine ⟨emit ∘ padDense, isPolyTime_padDense.comp ht, fun w => ?_⟩
  classical
  rw [Bool.eq_iff_iff, denseSatDec, decide_eq_true_eq]
  by_cases hφ : (decodeCNF w).isEmpty = true
  · have hw : padDense w = [] := by simp [padDense, hφ]
    rw [Function.comp_apply, hw, he, decode_iff]
    exact iff_of_true ⟨[], by simp [cnfSat, List.isEmpty_iff.mp hφ]⟩ square_good
  · obtain ⟨hm, hn⟩ := decodeCNF_nonempty_length (w := w) (by simpa using hφ)
    obtain ⟨i, hi, hg⟩ := hb _ _ hm hn (paddedBits (w.length / 2) (decodeCNF w))
    have hw : padDense w = header (w.length / 2) (decodeCNF w).length
        (paddedBits (w.length / 2) (decodeCNF w)) := by simp [padDense, header, hφ]
    rw [Function.comp_apply, hw, hi, decode_iff, grid_iff P h hm hn hg]
    exact (accepts_iff _ _ hm hn (decodeCNF_clause_length_le w)).symm

end

/-- **SAT reduces to PARTITION INTO 4-CYCLES on planar graphs.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Berman, Johnson, Leighton, Shor and Snyder (1990); Johnson
(1985). -/
public theorem satDec_polyManyOneRed_partitionIntoFourCyclesPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoFourCyclesPlanarDec :=
  (Cslib.Complexity.CookLevin.Hardness.denseSatDec_npHard _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans dense_reduction

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar
