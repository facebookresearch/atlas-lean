/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FragmentedRay.Seam
public import MathlibExt.GroupTheory.GroupGrowthGenerators
public import Mathlib.RingTheory.Multiplicity
public import Mathlib.GroupTheory.Perm.Basic

/-!
# The fragmented ray

Odd bonds carry a single matching. Split the even matching into three overlapping matchings
using the 2-adic orders of its bonds. The layer cycles in the alphabet act either at all sites
or only at sites whose incident even bond has color zero.
-/

@[expose] public section
noncomputable section

namespace FragmentedRay
open Equiv

/-- Color of an even bond, given by the exponent of two modulo four. Zero is missing.
The same formula extends the colors to all signed bond numbers. -/
def dye (z : ℤ) : Option (Fin 4) :=
  if z = 0 then none else some ⟨multiplicity 2 z % 4, Nat.mod_lt _ (by decide)⟩

/-- Reflection preserves the bond color, including the missing bond. -/
@[simp] theorem dye_neg (z : ℤ) : dye (-z) = dye z := by
  simp [dye]

/-- Translating a nonzero offset of magnitude less than `2^k` by a multiple of `2^k`
preserves its color, by `emultiplicity_add_of_gt`. -/
theorem dye_add {k : ℕ} {z x : ℤ} (hz : 2 ^ k ∣ z) (hx : x ≠ 0)
    (lo : -(2 ^ k) < x) (hi : x < 2 ^ k) : dye (z + x) = dye x := by
  have nd : ¬ (2 : ℤ) ^ k ∣ x := by
    intro h
    have d : ((2 : ℕ) ^ k : ℤ) ∣ x := by simpa using h
    have := Nat.le_of_dvd (by omega : 0 < x.natAbs) (Int.natCast_dvd.mp d)
    have c : ((2 ^ k : ℕ) : ℤ) = 2 ^ k := by simp
    omega
  have ne : z + x ≠ 0 := by
    intro h
    exact nd ((dvd_add_right hz).mp (h.symm ▸ dvd_zero _))
  have e := emultiplicity_add_of_gt
    ((emultiplicity_lt_iff_not_dvd.mpr nd).trans_le (le_emultiplicity_of_pow_dvd hz))
  simp only [dye, ite_eq_right ne, ite_eq_right hx, multiplicity_eq_of_emultiplicity_eq e]

/-- On an odd multiple of `2^k` the color is the residue of `k` modulo four. -/
theorem dye_odd (k : ℕ) (a : ℤ) (ha : ¬ 2 ∣ a) :
    dye (2 ^ k * a) = some ⟨k % 4, Nat.mod_lt _ (by decide)⟩ := by
  have nz : (2 : ℤ) ^ k ≠ 0 := by positivity
  have na : a ≠ 0 := by rintro rfl; exact ha (dvd_zero _)
  have h : multiplicity (2 : ℤ) (2 ^ k * a) = k := by
    apply multiplicity_eq_of_dvd_of_not_dvd (dvd_mul_right _ _)
    rwa [pow_succ, mul_dvd_mul_iff_left nz]
  simp only [dye, ite_eq_right (mul_ne_zero nz na), h]

/-- Number of the even bond incident to site `x`, with zero representing the missing bond. -/
def bond (x : ℤ) := x + x % 2

/-- A site is marked if its incident even bond exists and has color zero. -/
def marked : Set ℕ := {x | dye (bond x) = some 0}

/-- Matching one uses colors one and three, matching two uses two and three, and matching
three uses zero. Neither matching zero nor a missing color enables an even step. -/
def enabled (j : Fin 4) (m : Option (Fin 4)) : Bool :=
  match m with
  | none => false
  | some r => if j = 1 then r == 1 || r == 3 else if j = 2 then r == 2 || r == 3
    else j == 3 && r == 0

/-- The signed local rule with incident even color `m`. Matching zero swaps odd bonds.
Other matchings swap their selected even bonds and fix all remaining sites. -/
def advance (j : Fin 4) (m : Option (Fin 4)) (x : ℤ) : ℤ :=
  if j = 0 then if x % 2 = 0 then x + 1 else x - 1
  else if enabled j m then if x % 2 = 1 then x + 1 else x - 1
  else x

private theorem advance_nonneg (j : Fin 4) (x : ℕ) : 0 ≤ advance j (dye (bond x)) x := by
  by_cases hx : x = 0
  · subst x
    simp [advance, dye, bond, enabled]
    split <;> omega
  unfold advance
  split_ifs <;> omega

/-- The nonnegative-site interpretation of the matching rule is involutive. -/
theorem involutive (j : Fin 4) :
    Function.Involutive (fun x : ℕ => (advance j (dye (bond x)) x).toNat) := by
  intro x
  let y := (advance j (dye (bond x)) x).toNat
  have he : (y : ℤ) = advance j (dye (bond x)) x := Int.toNat_of_nonneg (advance_nonneg j x)
  suffices advance j (dye (bond y)) y = x by
    change (advance j (dye (bond y)) y).toNat = x
    rw [this, Int.toNat_natCast]
  by_cases hj : j = 0
  · simp only [advance, ite_eq_left hj] at he ⊢
    split_ifs at he ⊢ <;> omega
  have hb : bond y = bond x := by
    simp only [advance, ite_eq_right hj] at he
    unfold bond
    split_ifs at he <;> omega
  rw [hb]
  simp only [advance, ite_eq_right hj] at he ⊢
  split_ifs at he ⊢ <;> omega

/-- One of the four matching involutions on the ray. -/
def move (j : Fin 4) : Perm ℕ := (involutive j).toPerm _

/-- The signed local rule gives the actual matching, even at the origin. -/
theorem move_eq (j : Fin 4) (x : ℕ) : (move j x : ℤ) = advance j (dye (bond x)) x := by
  exact Int.toNat_of_nonneg (advance_nonneg j x)

/-- Every consecutive pair is exchanged by at least one matching. -/
theorem move_right (x : ℕ) : ∃ j, move j x = x + 1 := by
  by_cases hx : (x : ℤ) % 2 = 0
  · refine ⟨0, Int.ofNat_inj.mp ?_⟩
    simp [move_eq, advance, hx]
  have hh : (x : ℤ) % 2 = 1 := by omega
  have hn : bond x ≠ 0 := by unfold bond; omega
  obtain ⟨r, hr⟩ : ∃ r, dye (bond x) = some r := by simp [dye, hn]
  have e : ∀ r : Fin 4, ∃ j : Fin 4, j ≠ 0 ∧ enabled j (some r) = true := by decide
  obtain ⟨j, hj, h⟩ := e r
  refine ⟨j, Int.ofNat_inj.mp ?_⟩
  simp [move_eq, advance, hj, hr, h, hh]

/-- Run one matching on a single layer, leaving the rest fixed. -/
def transport (j : Fin 4) (a : Fin 5) : Perm Point where
  toFun p := (if p.2 = a then move j p.1 else p.1, p.2)
  invFun p := (if p.2 = a then move j p.1 else p.1, p.2)
  left_inv := by
    rintro ⟨x, i⟩
    have h : move j (move j x) = x := involutive j x
    by_cases e : i = a <;> simp [e, h]
  right_inv := by
    rintro ⟨x, i⟩
    have h : move j (move j x) = x := involutive j x
    by_cases e : i = a <;> simp [e, h]

/-- A layer cycle, with repeated labels interpreted as the identity. -/
def cycle (a b c : Fin 5) : Perm (Fin 5) :=
  if [a, b, c].Nodup then swap a b * swap b c else 1

/-- Inverting a layer cycle reverses its labels. -/
@[simp] theorem cycle_inv (a b c : Fin 5) : (cycle a b c)⁻¹ = cycle c b a := by
  have h : [c, b, a].Nodup ↔ [a, b, c].Nodup := List.nodup_reverse (l := [a, b, c])
  simp only [cycle, h]
  split
  · rw [mul_inv_rev, swap_inv, swap_inv, swap_comm b c, swap_comm a b]
  · exact inv_one

open scoped Classical in
/-- Apply `σ` to the layers over `S` and nowhere else. -/
def gate (S : Set ℕ) (σ : Perm (Fin 5)) : Perm Point where
  toFun p := (p.1, if p.1 ∈ S then σ p.2 else p.2)
  invFun p := (p.1, if p.1 ∈ S then σ⁻¹ p.2 else p.2)
  left_inv := by rintro ⟨x, i⟩; by_cases h : x ∈ S <;> simp [h]
  right_inv := by rintro ⟨x, i⟩; by_cases h : x ∈ S <;> simp [h]

open scoped Classical in
/-- Evaluation of the gate on an arbitrary site and layer. -/
theorem gate_apply (S : Set ℕ) (σ : Perm (Fin 5)) (p : Point) :
    gate S σ p = (p.1, if p.1 ∈ S then σ p.2 else p.2) := rfl

/-- A letter is either a single-layer transport or a cycle on all sites or on the marked sites. -/
def alphabet : Set (Perm Point) :=
  Set.range (fun p : Fin 4 × Fin 5 => transport p.1 p.2) ∪
    Set.range (fun p : Bool × Fin 5 × Fin 5 × Fin 5 =>
      gate (if p.1 then marked else Set.univ) (cycle p.2.1 p.2.2.1 p.2.2.2))

/-- The group generated by the four fragmented moves on individual layers and the layer cycles. -/
def rayGroup : Subgroup (Perm Point) := Subgroup.closure alphabet

/-- The generators with their values restricted to the generated subgroup. -/
def family : Group.Generators rayGroup (rayGroup.subtype ⁻¹' alphabet : Set rayGroup) :=
  Group.Generators.ofSet (Subgroup.closure_preimage_eq_top alphabet)

/-- The index set of the restricted family is finite. -/
instance instFiniteAlphabet : Finite (rayGroup.subtype ⁻¹' alphabet : Set rayGroup) := by
  have h : alphabet.Finite := (Set.finite_range _).union (Set.finite_range _)
  exact (h.preimage rayGroup.subtype_injective.injOn).to_subtype

/-- Repeated labels give an identity letter for padding. -/
theorem one_mem : (1 : Perm Point) ∈ alphabet := by
  refine Or.inr ⟨(false, 0, 0, 0), ?_⟩
  apply Perm.ext
  intro p
  simp [gate_apply, cycle]

/-- An inverse letter is again in the alphabet. -/
theorem inv_mem {g : Perm Point} (hg : g ∈ alphabet) : g⁻¹ ∈ alphabet := by
  rcases hg with ⟨⟨j, i⟩, rfl⟩ | ⟨⟨d, a, b, c⟩, rfl⟩
  · exact Or.inl ⟨(j, i), rfl⟩
  · refine Or.inr ⟨(d, c, b, a), ?_⟩
    change gate _ (cycle c b a) = (gate _ (cycle a b c))⁻¹
    rw [← cycle_inv]
    rfl

/-- A sequence of letters in action order. Only finite prefixes are used. -/
structure Word where
  /-- Letter acting between times `t` and `t+1`. -/
  act : ℕ → Perm Point
  /-- Every letter belongs to the given generating set. -/
  mem : ∀ t, act t ∈ alphabet

/-- The permutation realized after `n` letters. -/
def Word.prefix (w : Word) : ℕ → Perm Point
  | 0 => 1
  | n + 1 => w.act n * w.prefix n

/-- Path through `p` at time zero. -/
def Word.path (w : Word) (p : Point) (t : ℕ) := w.prefix t p

/-- A path advances by applying the current letter. -/
theorem Word.step (w : Word) (p : Point) (t : ℕ) :
    w.path p (t + 1) = w.act t (w.path p t) := rfl

/-- Every path has horizontal speed at most one. -/
theorem Word.speed (w : Word) (p : Point) (t : ℕ) :
    (w.path p (t + 1)).1 ≤ (w.path p t).1 + 1 ∧
    (w.path p t).1 ≤ (w.path p (t + 1)).1 + 1 := by
  rw [w.step]
  generalize w.path p t = x
  have h := w.mem t
  generalize w.act t = g at *
  rcases h with ⟨⟨j, i⟩, rfl⟩ | ⟨⟨d, a, b, c⟩, rfl⟩
  · have e := move_eq j x.1
    unfold advance at e
    change (if x.2 = i then move j x.1 else x.1) ≤ x.1 + 1 ∧
      x.1 ≤ (if x.2 = i then move j x.1 else x.1) + 1
    split_ifs at e ⊢ <;> omega
  · simp [gate_apply]

/-- A single letter has the same relative effect at sites of equal parity with equal
incident colors and the same relative state. -/
theorem letter_congr {g : Perm Point} (hg : g ∈ alphabet) {p q : Point} {z v : ℤ}
    (he : relative z p = relative v q) (hp : (p.1 : ℤ) % 2 = (q.1 : ℤ) % 2)
    (hd : dye (bond p.1) = dye (bond q.1)) : relative z (g p) = relative v (g q) := by
  obtain ⟨x, i⟩ := p
  obtain ⟨y, l⟩ := q
  simp only [relative, Prod.mk.injEq] at he
  obtain ⟨he, rfl⟩ := he
  rcases hg with ⟨⟨j, a⟩, rfl⟩ | ⟨⟨d, a, b, c⟩, rfl⟩
  · change relative z (if i = a then move j x else x, i) =
      relative v (if i = a then move j y else y, i)
    by_cases h : i = a
    · simp only [relative, ite_eq_left h, move_eq, hd, Prod.mk.injEq, and_true]
      unfold advance
      split_ifs <;> omega
    · simp [relative, h, he]
  · change dye (bond x) = dye (bond y) at hd
    cases d <;> simp [relative, gate_apply, marked, he, hd]

/-- Suppose `k > 0`, `-2^k ≤ a`, `b < 2^k`, and the centers `z,v` are multiples of `2^k`
whose colors agree if `a < 0 ≤ b`. Paths of the same word with equal relative states at
`i ≤ n` stop at the same time and in equal relative states on first exit from the translated
open windows `(a,b)` or at `n`. For the port window `(-2^k, 2^k-1)` this requires no color
agreement at the new seams. -/
theorem Word.locality (w : Word) {p q : Point} {z v a b : ℤ} {k i n : ℕ} (hk : 0 < k)
    (hz : 2 ^ k ∣ z) (hv : 2 ^ k ∣ v) (lo : -(2 ^ k) ≤ a) (hi : b < 2 ^ k)
    (hc : a < 0 → 0 ≤ b → dye z = dye v) (hin : i ≤ n)
    (he : relative z (w.path p i) = relative v (w.path q i)) :
    let s := stop (w.path p) z a b i n
    let t := stop (w.path q) v a b i n
    s = t ∧ relative z (w.path p s) = relative v (w.path q t) := by
  apply stop_congr hin he
  intro t _ _ hl hr h
  rw [w.step, w.step]
  have ez : 2 ∣ z := (dvd_pow_self (2 : ℤ) hk.ne').trans hz
  have ev : 2 ∣ v := (dvd_pow_self (2 : ℤ) hk.ne').trans hv
  have heq : (w.path p t).1 - z = (w.path q t).1 - v := congrArg Prod.fst h
  apply letter_congr (w.mem t) h (by omega)
  let x := bond (w.path p t).1 - z
  have p₁ : bond (w.path p t).1 = z + x := by unfold x; omega
  have p₂ : bond (w.path q t).1 = v + x := by unfold x bond; omega
  have lower : a < x := by unfold x bond; omega
  have upper : x ≤ b := by unfold x bond; omega
  rw [p₁, p₂]
  by_cases e : x = 0
  · simpa only [e, add_zero] using hc (by omega) (by omega)
  · rw [dye_add hz e (by omega) (by omega), dye_add hv e (by omega) (by omega)]

/-- An element of the radius `n` ball has a realization in exactly `n` time steps. -/
theorem represent {g : rayGroup} {n : ℕ} (h : family.wordLength g ≤ n) :
    ∃ w : Word, w.prefix n = g.val := by
  obtain ⟨l, hl, rfl⟩ := (family.wordLength_le_iff g).mp h
  clear h
  induction l generalizing n with
  | nil =>
    let w : Word := ⟨fun _ => 1, fun _ => one_mem⟩
    refine ⟨w, ?_⟩
    rw [Group.Generators.wordProd_nil, Subgroup.coe_one]
    induction n with
    | zero => rfl
    | succ n ih => rw [Word.prefix, ih (by simp), mul_one]
  | cons t l ih =>
    obtain ⟨a, b⟩ := t
    cases n with
    | zero => simp at hl
    | succ n =>
      obtain ⟨w, hw⟩ := ih (n := n) (Nat.le_of_succ_le_succ hl)
      let g := (cond b (family.val a) (family.val a)⁻¹).val
      have hg : g ∈ alphabet := by
        cases b
        · exact inv_mem a.property
        · exact a.property
      let w' : Word := ⟨fun t => if t = n then g else w.act t,
        fun t => by split <;> first | exact hg | exact w.mem t⟩
      have agree (k : ℕ) (hk : k ≤ n) : w'.prefix k = w.prefix k := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Word.prefix, Word.prefix, ih (by omega)]
          simp [w', show k ≠ n by omega]
      refine ⟨w', ?_⟩
      rw [Word.prefix, agree n le_rfl, hw, Group.Generators.wordProd_cons, Subgroup.coe_mul]
      simp [w', g]

end FragmentedRay
