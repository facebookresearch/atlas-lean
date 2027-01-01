/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.GIInNPCoAM.SparseGraphs
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Perm
public import MathlibExt.Complexity.SparseHashCoverage
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# The public-coin event for non-isomorphism

With unequal active vertex counts every public tape is favorable and the table list must be empty.
With equal counts, a favorable tape has a hash hit on four graph/automorphism pairs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Internal

open MulAction
open scoped Pointwise

/-- An orbit with each element paired with one of its stabilizing group elements. -/
def rigidOrbit (G : Type*) {X : Type*} [Group G] [MulAction G X] (x : X) : Set (X × G) :=
  {p | p.1 ∈ orbit G x ∧ p.2 ∈ stabilizer G p.1}

private theorem rigidOrbit_card (G : Type*) {X : Type*} [Group G] [MulAction G X] (x : X) :
    (rigidOrbit G x).ncard = Nat.card G := by
  let split : rigidOrbit G x ≃ Σ t : orbit G x, stabilizer G t.val :=
    { toFun := fun p => ⟨⟨p.val.1, p.property.1⟩, ⟨p.val.2, p.property.2⟩⟩
      invFun := fun p => ⟨(p.1.val, p.2.val), ⟨p.1.property, p.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  exact split |>.trans (Equiv.sigmaCongrRight fun t =>
    (stabilizerEquivStabilizerOfOrbitRel (orbitRel_apply.mpr t.property)).toEquiv) |>.trans
    (Equiv.sigmaEquivProd _ _) |>.trans (orbitProdStabilizerEquivGroup G x)

private theorem rigidUnion_card (G : Type*) {X : Type*} [Group G] [MulAction G X]
    [Finite G] [Finite X] (x y : X) [Decidable (y ∈ orbit G x)] :
    (rigidOrbit G x ∪ rigidOrbit G y).ncard =
        if y ∈ orbit G x then Nat.card G else 2 * Nat.card G := by
  split
  · rename_i h
    have eq : rigidOrbit G y = rigidOrbit G x := by simp only [rigidOrbit, orbit_eq_iff.mpr h]
    rw [eq, Set.union_self, rigidOrbit_card]
  · rename_i h
    have d : Disjoint (rigidOrbit G x) (rigidOrbit G y) := by
      apply Set.disjoint_left.mpr
      intro p hx hy
      exact h (mem_orbit_trans (mem_orbit_symm.mp hy.1) hx.1)
    rw [Set.ncard_union_eq d, rigidOrbit_card, rigidOrbit_card, two_mul]

/-- A directed graph on a fixed labeled vertex set, with loops allowed. -/
abbrev Digraph (m : ℕ) := Set (Fin m × Fin m)

/-- A labeled graph lies in the relabeling orbit precisely when a permutation transports its
directed edge relation. -/
theorem digraph_orbit_iff {m : ℕ} {A B : Digraph m} :
    B ∈ orbit (Equiv.Perm (Fin m)) A ↔
      ∃ e : Equiv.Perm (Fin m), ∀ a b, (a, b) ∈ A ↔ (e a, e b) ∈ B := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e, fun a b => (Set.smul_mem_smul_set_iff (a := e) (x := (a, b)) (s := A)).symm⟩
  · rintro ⟨e, h⟩
    refine ⟨e, Set.ext fun p => ?_⟩
    obtain ⟨a, b⟩ := p
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    exact (Set.smul_mem_smul_set_iff (a := e) (x := (a, b)) (s := A)).trans (h a b)

/-- One orbit of graph/automorphism pairs has size factorial; two distinct orbits have twice that
size. -/
theorem digraph_rigid_card {m : ℕ} (A B : Digraph m)
    [Decidable (B ∈ orbit (Equiv.Perm (Fin m)) A)] :
    (rigidOrbit (Equiv.Perm (Fin m)) A ∪ rigidOrbit (Equiv.Perm (Fin m)) B).ncard =
      if B ∈ orbit (Equiv.Perm (Fin m)) A then m.factorial else 2 * m.factorial := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] using
    rigidUnion_card (Equiv.Perm (Fin m)) A B


open MathlibExt.Complexity.AffineHash

/-- Seed–target pairs for which the hash image of the set contains the target. -/
def success {K X Y : Type*} [Fintype K] [Fintype Y] [DecidableEq Y]
    (f : K → X → Y) (S : Finset X) := (Finset.univ :
        Finset (K × Y)).filter (fun p => p.2 ∈ S.image (f p.1))

private theorem success_card {K X Y : Type*} [Fintype K] [Fintype Y] [DecidableEq Y]
    (f : K → X → Y) (S : Finset X) : (success f S).card =
      ∑ y : Y, (Finset.univ.filter fun k : K => y ∈ S.image (f k)).card := by
  classical
  simp only [success, Finset.card_filter, Fintype.sum_prod_type_right]

private theorem success_card_le {K X Y : Type*} [Fintype K] [Fintype Y] [DecidableEq Y]
    (f : K → X → Y) (S : Finset X) : (success f S).card ≤ Fintype.card K * S.card := by
  classical
  have h (k : K) : (Finset.univ.filter (fun y => y ∈ S.image (f k))) = S.image (f k) := by ext; simp
  calc
    _ = ∑ k : K, (Finset.univ.filter (fun y => y ∈ S.image (f k))).card := by
      simp only [success, Finset.card_filter, Fintype.sum_prod_type]
    _ ≤ ∑ _ : K, S.card := Finset.sum_le_sum fun k _ => by rw [h k]; exact Finset.card_image_le
    _ = _ := by simp

private theorem success_card_lower {K X Y : Type*} [Fintype K] [Nonempty K] [Nontrivial X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (f : K → X → Y) (hi : IsPairwiseIndependent f)
    (S : Finset X) (hs : 2 * S.card ≤ Fintype.card Y) :
    3 * S.card * Fintype.card K ≤ 4 * (success f S).card := by
  have key (y : Y) := sparse_hitProbability f hi S hs y
  have hc (y : Y) : (3 : ℚ) * S.card * Fintype.card K ≤
      4 * Fintype.card Y * ((Finset.univ.filter fun k => y ∈ S.image (f k)).card : ℚ) := by
    have hy := key y
    simp only [hitProbability, Finset.nnratCast_dens] at hy
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (div_le_div_iff₀ (by positivity) (by positivity)).mp hy
  have hc' (y : Y) : 3 * S.card * Fintype.card K ≤
      Fintype.card Y * (4 * (Finset.univ.filter fun k => y ∈ S.image (f k)).card) := by
    rw [mul_left_comm, ← mul_assoc 4]; exact_mod_cast hc y
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset Y)) (fun y _ => hc' y)
  rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, ← success_card] at hsum
  exact Nat.le_of_mul_le_mul_left hsum Fintype.card_pos

/-- Eight-trial public strings with at least one successful coordinate. -/
def eightTrials {K : Type*} [Fintype K] [DecidableEq K] (s : Finset K) :
    Finset (Fin 8 → K) := (Fintype.piFinset (fun _ : Fin 8 => sᶜ))ᶜ

/-- Eight independent trials accept if and only if one of their coordinates succeeds. -/
theorem mem_eightTrials {K : Type*} [Fintype K] [DecidableEq K]
    {s : Finset K} {r : Fin 8 → K} : r ∈ eightTrials s ↔ ∃ i, r i ∈ s := by
  classical
  simp [eightTrials, Fintype.mem_piFinset]

private theorem eightTrials_card {K : Type*} [Fintype K] [DecidableEq K] (s : Finset K) :
    (eightTrials s).card = Fintype.card K ^ 8 - (Fintype.card K - s.card) ^ 8 := by
  simp [eightTrials, Finset.card_compl]

private theorem eight_large {K : Type*} [Fintype K] [DecidableEq K] (s : Finset K)
    (h : 3 * Fintype.card K ≤ 16 * s.card) : 2 * Fintype.card K ^ 8 ≤ 3 * (eightTrials s).card := by
  rw [eightTrials_card]
  have hs := s.card_le_univ
  have hd : 16 * (Fintype.card K - s.card) ≤ 13 * Fintype.card K := by omega
  have hp := Nat.pow_le_pow_left hd 8
  norm_num only [mul_pow, Nat.reducePow] at hp
  omega

private theorem eight_small {K : Type*} [Fintype K] [DecidableEq K] (s : Finset K)
    (h : 32 * s.card ≤ Fintype.card K) : 3 * (eightTrials s).card ≤ Fintype.card K ^ 8 := by
  rw [eightTrials_card]
  have hd : 31 * Fintype.card K ≤ 32 * (Fintype.card K - s.card) := by omega
  have hp := Nat.pow_le_pow_left hd 8
  norm_num only [mul_pow, Nat.reducePow] at hp
  omega

/-- Output bits for hashing four independent copies of the rigidified set. -/
def outputWidth (a : ℕ) := Nat.clog 2 (2 * (2 * a) ^ 4)

private theorem outputWidth_spec {a : ℕ} (ha : 0 < a) :
    2 * (2 * a) ^ 4 ≤ 2 ^ outputWidth a ∧ 2 ^ outputWidth a ≤ 4 * (2 * a) ^ 4 := by
  have hpos : 0 < (2 * a) ^ 4 := by positivity
  have h₁ : 1 < 2 * (2 * a) ^ 4 := by omega
  have h₂ := Nat.clog_pos (by decide : 1 < 2) h₁
  have hp := Nat.pow_pred_clog_lt_self 2 h₁
  refine ⟨Nat.le_pow_clog (by decide) _, ?_⟩
  unfold outputWidth
  generalize Nat.clog 2 (2 * (2 * a) ^ 4) = w at hp h₂ ⊢
  cases w with
  | zero => omega
  | succ w =>
    change 2 ^ w < 2 * (2 * a) ^ 4 at hp
    rw [pow_succ 2 w]
    omega

/-- After fourfold powering, eight trials separate the two set sizes at the two-thirds and one-
third thresholds. -/
theorem affine_gap {d a : ℕ} [Nontrivial (Bits d)] (ha : 0 < a) (S : Finset (Bits d)) :
    let w := outputWidth a
    let good := success (eval (n := d) (m := w)) S
    (S.card = (2 * a) ^ 4 → 2 * Fintype.card (Fin 8 → Seed d w × Bits w) ≤
        3 * (eightTrials good).card) ∧
    (S.card = a ^ 4 → 3 * (eightTrials good).card ≤ Fintype.card (Fin 8 → Seed d w × Bits w)) := by
  dsimp only
  let w := outputWidth a
  let f := eval (n := d) (m := w)
  have hY : Fintype.card (Bits w) = 2 ^ w := by simp [Bits, ZMod.card]
  obtain ⟨hl, hu⟩ := outputWidth_spec ha
  constructor
  · intro he
    have hs : 2 * S.card ≤ Fintype.card (Bits w) := by rwa [he, hY]
    have hc := success_card_lower f (isPairwiseIndependent_eval d w) S hs
    have hM : Fintype.card (Bits w) ≤ 4 * S.card := hY.trans_le (he.symm ▸ hu)
    have hb := Nat.mul_le_mul_left (3 * Fintype.card (Seed d w)) hM
    apply (show _ ≤ _ from ?_).trans (eight_large (success f S) ?_)
    · simp [w]
    · rw [Fintype.card_prod]
      nlinarith only [hb, hc]
  · intro he
    have hc := success_card_le f S
    have hM : 32 * S.card ≤ Fintype.card (Bits w) := by
      rw [hY, he]; change 32 * a ^ 4 ≤ 2 ^ outputWidth a
      simpa only [mul_pow, ← mul_assoc, Nat.reducePow, Nat.reduceMul] using hl
    have hb := Nat.mul_le_mul_left (Fintype.card (Seed d w)) hM
    apply (eight_small (success f S) ?_).trans
    · simp [w]
    · rw [Fintype.card_prod]
      nlinarith only [hc, hb]


/-- A labeled graph and a permutation of its vertices. -/
abbrev Object (m : ℕ) := Set (Fin m × Fin m) × Equiv.Perm (Fin m)
/-- Input width of the four graph/permutation bitmaps, including a leading zero. -/
abbrev Domain (m : ℕ) := 4 * (2 * (m * m)) + 1

/-- The row-major address of an entry of one of the eight bitmaps. -/
def coords (m : ℕ) : (Fin 4 × Fin 2 × Fin m × Fin m) ≃ Fin (4 * (2 * (m * m))) :=
  ((Equiv.refl _).prodCongr (((Equiv.refl _).prodCongr finProdFinEquiv).trans
      finProdFinEquiv)).trans
    finProdFinEquiv

/-- A bit of the adjacency matrix or the permutation matrix. -/
noncomputable def objectBit {m : ℕ} (p : Object m) (tag : Fin 2) (a b : Fin m) : ZMod 2 :=
  open Classical in
  if tag = 0 then if (a, b) ∈ p.1 then 1 else 0 else if p.2 a = b then 1 else 0

/-- An injective fixed-width binary representation of four graph/permutation pairs. -/
noncomputable def wire {m : ℕ} (z : Fin 4 → Object m) : Fin (Domain m) → ZMod 2 :=
  Fin.cons 0 (fun j => let p := (coords m).symm j; objectBit (z p.1) p.2.1 p.2.2.1 p.2.2.2)

/-- Looking up a tuple, tag and two vertex indices retrieves the corresponding bitmap entry. -/
theorem wire_at {m : ℕ} (z : Fin 4 → Object m) (i : Fin 4) (t : Fin 2) (a b : Fin m) :
    wire z ((coords m) (i, t, a, b)).succ = objectBit (z i) t a b := by simp [wire]

private theorem wire_inj (m : ℕ) : Function.Injective (wire (m := m)) := by
  classical
  intro z w eq
  have same (i : Fin 4) (t : Fin 2) (a b : Fin m) : objectBit (z i) t a b = objectBit (w i) t a b :=
      by
    simpa only [wire_at] using congrFun eq ((coords m) (i, t, a, b)).succ
  funext i
  apply Prod.ext
  · ext ⟨a, b⟩
    have h := same i 0 a b
    by_cases hz : (a, b) ∈ (z i).1 <;> by_cases hw : (a, b) ∈ (w i).1 <;>
      simp [objectBit, hz, hw] at h ⊢
  · apply Equiv.ext
    intro a
    have h := same i 1 a ((w i).2 a)
    by_contra bad
    simp [objectBit, bad] at h

/-- The set of encoded four-tuples with all coordinates in the supplied set. -/
noncomputable def wireSet {m : ℕ} (s : Set (Object m)) :=
  open Classical in (Fintype.piFinset (fun _ : Fin 4 => s.toFinset)).image wire

/-- Injective serialization preserves the fourth power of the set cardinality. -/
theorem wireSet_card {m : ℕ} (s : Set (Object m)) : (wireSet s).card = s.ncard ^ 4 := by
  classical
  rw [wireSet, Finset.card_image_of_injective _ (wire_inj m), Fintype.card_piFinset_const,
    Set.ncard_eq_toFinset_card']


open MulAction
open MathlibExt.Complexity.AffineHash
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open scoped Pointwise

/-- The graph on the increasingly enumerated active vertices. -/
def compGraph {n m : ℕ} (es : Edges) (h : (active n es).card = m) : Digraph m :=
  {p | compressed es h p.1 p.2}

/-- The favorable eight-trial tapes for the two rigidified graph orbits. -/
noncomputable def accepted {m : ℕ} (A B : Digraph m) :=
  let G := Equiv.Perm (Fin m)
  let h := eval (n := Domain m) (m := outputWidth m.factorial)
  eightTrials (success h (wireSet (rigidOrbit G A ∪ rigidOrbit G B)))


/-- Total number of coefficient, shift and target bits used by eight trials. -/
def coinCount (d w : ℕ) := 8 * ((w * d + w) + w)

/-- Split a fixed-length word into a prefix and a suffix. -/
def splitWord (α : Type) (a b : ℕ) : (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Reindex a fixed-length word into consecutive rows. -/
def rowsWord (α : Type) (a b : ℕ) : (Fin (a * b) → α) ≃ (Fin a → Fin b → α) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)

/-- View a packed binary word as eight affine seeds and targets. -/
def coinsEquiv (d w : ℕ) : (Fin (coinCount d w) → Bool) ≃ (Fin 8 → Seed d w × Bits w) :=
  let scalar : Bool ≃ ZMod 2 := finTwoEquiv.symm
  let field := ZMod 2
  let seed : (Fin (w * d + w) → field) ≃ Seed d w :=
    (splitWord field _ _).trans ((rowsWord field _ _).prodCongr (Equiv.refl _))
  let trial := (splitWord field (w * d + w) w).trans (seed.prodCongr (Equiv.refl _))
  ((Equiv.refl _).arrowCongr scalar).trans <|
    (rowsWord field _ _).trans ((Equiv.refl _).arrowCongr trial)

/-- Separate the effective public coins and the unused suffix. -/
def paddedCoins {L d w : ℕ} (h : coinCount d w ≤ L) :
    (Fin L → Bool) ≃ (Fin 8 → Seed d w × Bits w) × (Fin (L - coinCount d w) → Bool) :=
  let e := (finCongr (Nat.add_sub_of_le h).symm).arrowCongr (Equiv.refl Bool)
  (e.trans (splitWord Bool _ _)).trans ((coinsEquiv d w).prodCongr (Equiv.refl _))

private theorem lifted_card {R K J : Type} [Fintype J] (e : R ≃ K × J) (s : Finset K) :
    {r | (e r).1 ∈ s}.ncard = s.card * Fintype.card J := by
  let lift : {r // (e r).1 ∈ s} ≃ ↥s × J :=
    { toFun := fun r => (⟨(e r.val).1, r.property⟩, (e r.val).2)
      invFun := fun p => ⟨e.symm (p.1.val, p.2), by simp⟩
      left_inv := fun r => Subtype.ext (by simp)
      right_inv := fun p => Prod.ext (Subtype.ext (by simp)) (by simp) }
  rw [Set.ncard_ofPred, Nat.card_congr lift, Nat.card_eq_fintype_card, Fintype.card_prod,
      Fintype.card_coe]

private theorem factorial_bound (m : ℕ) : m.factorial ≤ 2 ^ (m * m) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) m)

/-- The hash output width for an active graph is bounded quadratically in its number of vertices.
-/
theorem width_bound (m : ℕ) : outputWidth m.factorial ≤ 5 + 4 * (m * m) := by
  apply Nat.clog_le_of_le_pow
  calc
    2 * (2 * m.factorial) ^ 4 ≤ 2 * (2 * 2 ^ (m * m)) ^ 4 := by gcongr; exact factorial_bound m
    _ = 2 ^ (5 + 4 * (m * m)) := by rw [pow_add, mul_comm 4, pow_mul, mul_pow]; ring

/-- A single polynomial bounding the random tape size for all inputs of each length. -/
noncomputable def coinPoly : Polynomial ℕ :=
  let M := 2 * Polynomial.X
  let D := 4 * (2 * (M * M)) + 1
  let W := 5 + 4 * (M * M)
  8 * (W * D + W + W)

/-- The fixed random-tape polynomial covers every effective tape of admissible active size. -/
theorem coinPoly_le {N m : ℕ} (h : m ≤ 2 * N) :
    coinCount (Domain m) (outputWidth m.factorial) ≤ coinPoly.eval N := by
  simp only [coinPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_X, coinCount, Domain]
  have hW : outputWidth m.factorial ≤ 5 + 4 * (2 * N * (2 * N)) := (width_bound m).trans (by gcongr)
  gcongr

/-- Padded public tapes whose effective trials contain a hit. -/
def paddedSet {L m : ℕ} (A B : Digraph m) (h : coinCount (Domain m) (outputWidth m.factorial) ≤ L) :
    Set (Fin L → Bool) := {r | (paddedCoins h r).1 ∈ accepted A B}

/-- The public tapes on which Merlin can certify non-isomorphism. -/
noncomputable def coinEvent (x : List Bool) : Set (Fin (coinPoly.eval x.length) → Bool) :=
  match bitDecode (α := Instance) x with
  | none => Set.univ
  | some (n, es, fs) =>
    let m := (active n es).card
    if hm : (active n fs).card = m then
      if h : coinCount (Domain m) (outputWidth m.factorial) ≤ coinPoly.eval x.length then
        paddedSet (compGraph (n := n) es rfl) (compGraph fs hm) h
      else ∅
    else Set.univ

/-- Unused suffix bits multiply every accepting trial count by the same power of two. -/
theorem padded_card {L m : ℕ} (A B : Digraph m) (h :
    coinCount (Domain m) (outputWidth m.factorial) ≤ L) :
    (paddedSet A B h).ncard = (accepted A B).card * 2 ^ (L - coinCount (Domain m) (outputWidth
        m.factorial)) := by
  simpa only [paddedSet, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] using lifted_card (paddedCoins h) (accepted A B)

end MetaMathlibExt.Complexity.KeyTheorems.GIInNPCoAM.Internal
