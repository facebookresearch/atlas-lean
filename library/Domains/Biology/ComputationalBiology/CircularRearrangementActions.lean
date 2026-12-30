/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CircularRearrangementCuts
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Basic.Complex.Basic

/-!
# Distinct inversion and transposition actions on a circular genome

In the model of `CircularRearrangementCuts`, a signed circular genome with `n` regions is a coset
`𝒟ₙ σ` of signed permutations, and the physical action of a rearrangement `α ∈ Hₙ` is its double
coset `𝒟ₙ α 𝒟ₙ`, encoded in the group algebra `ℂ[Hₙ]` by `z α z` with `z = (2n)⁻¹ ∑_{d ∈ 𝒟ₙ} d`.

* `RearrangementAction`, `symmetrizer`, `RearrangementAction.cutCount`: the actions, `z`, and the
  number of cuts of an action;
* `distinct_inversion_transposition_actions`: `z α z = z β z` exactly when `α` and `β` have the
  same action, the cut sets of two such rearrangements differ by a rotation or a flip of the
  junctions, and there are `⌊n/2⌋` actions with `2` cuts and `⌊n²/3⌋ - ⌊n/2⌋` with `3` cuts.

The counts follow the source's proof sketch, made exact by an invariant of the action. Right
multiplication by a rotation or a flip moves the cut set by a rotation or a flip of the junctions,
and the multiset of the lengths of the arcs between two cuts, each with whether its two end
positions are sent to the same orientation, is the same for every rearrangement of an action.
Every action with two cuts is that of the inversion of `ℓ ≤ n / 2` regions, told apart by the arc
lengths `ℓ` and `n - ℓ`. Over a set of three cuts there are four cosets, told apart by which of
the three segments, if any, is sent to an orientation of its own; rotating and flipping the circle
brings every action with three cuts to the exchange `X Y Q ↦ Y X Q` of two segments, with segment
lengths `x ≤ y ≤ z`, or to `X Y Q ↦ Y X' Q` with `X` inverted and `|Y| ≤ |Q|`, and the arc data
tell these apart. The partitions of `n` into three parts and the triples `(v, u, w)` with `u ≤ w`
then number `⌊n²/3⌋ - ⌊n/2⌋` together.

## References

* J. Stevenson, V. Terauds and J. Sumner, "Rearrangement Events on Circular Genomes",
  *Bulletin of Mathematical Biology* 85 (2023), 107, Sections 2.2 and 4.2 (preprint
  arXiv:2202.01968).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.CircularRearrangementActions

open Equiv (Perm)
open Finset Domains.Biology.ComputationalBiology.CircularRearrangementCuts

variable {n : ℕ}

/-! ### Orientations of the regions and arcs between junctions -/

private lemma bar_eq_nextPos_bar_iff (x y : SignedPos n) :
    bar n x = nextPos n (bar n y) ↔ nextPos n x = y := by
  rcases x with ⟨p, _ | _⟩ <;> rcases y with ⟨q, _ | _⟩ <;>
    simp [eq_sub_iff_add_eq, sub_eq_iff_eq_add]

-- Whether `α` sends position `p` to an inverted position.
private def signAt (α : Perm (SignedPos n)) (p : ZMod n) : Bool := (α (p, false)).2

private lemma signAt_mul_rot (α : Perm (SignedPos n)) (s p : ZMod n) :
    signAt (α * rot s) p = signAt α (p + s) := rfl

private lemma signAt_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n) (j p : ZMod n) :
    signAt (α * CircularRearrangementCuts.refl j) p = !signAt α (-j - p) := by
  have := mem_hyperoctahedral.1 hα (-j - p, false)
  simp only [bar_apply, Bool.not_false] at this
  simp only [signAt, Perm.mul_apply, CircularRearrangementCuts.refl_apply, Bool.not_false, this]

private lemma signAt_dihedral_mul {d α : hyperoctahedral n} (hd : d ∈ dihedral n) :
    ∃ b : Bool, ∀ p, signAt (d * α).1 p = xor b (signAt α.1 p) := by
  obtain ⟨g, rfl⟩ := hd
  cases g with
  | r s => exact ⟨false, fun p => by simp [signAt]⟩
  | sr j => exact ⟨true, fun p => by simp [signAt]⟩

-- For each ordered pair `(i, j)` of distinct junctions of `S`, the length `(j - i).val` of the
-- arc from position `i + 1` to position `j`, with whether its two end positions have
-- different orientations under `σ`.
private noncomputable def pairData (S : Finset (ZMod n)) (σ : ZMod n → Bool) :
    Multiset (ℕ × Bool) :=
  ∑ i ∈ S, ∑ j ∈ S, if i = j then 0 else {((j - i).val, xor (σ (i + 1)) (σ j))}

private lemma pairData_xor (S : Finset (ZMod n)) (σ : ZMod n → Bool) (b : Bool) :
    pairData S (fun p => xor b (σ p)) = pairData S σ := by
  unfold pairData
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases b <;> simp

private lemma pairData_map_subRight (S : Finset (ZMod n)) (σ : ZMod n → Bool) (s : ZMod n) :
    pairData (S.map (Equiv.subRight s).toEmbedding) (fun p => σ (p + s)) = pairData S σ := by
  unfold pairData
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subRight_apply, sub_left_inj, sub_sub_sub_cancel_right,
    sub_add_cancel]
  rw [show i - s + 1 + s = i + 1 by ring]

private lemma pairData_map_subLeft (S : Finset (ZMod n)) (σ : ZMod n → Bool) (c : ZMod n) :
    pairData (S.map (Equiv.subLeft c).toEmbedding) (fun p => !σ (c + 1 - p)) = pairData S σ := by
  unfold pairData
  simp_rw [Finset.sum_map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.subLeft_apply, sub_right_inj, sub_sub_sub_cancel_left]
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij,
      show c + 1 - (c - j + 1) = j by ring, show c + 1 - (c - i) = i + 1 by ring]
    cases σ j <;> cases σ (i + 1) <;> rfl

variable [NeZero n]

/-! ### Right multiplication by the dihedral group moves the cut set -/

-- Right multiplication by the flip `p ↦ -j - p` flips the junctions by `i ↦ -j - 1 - i`.
lemma mem_cuts_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n) (j i : ZMod n) :
    i ∈ cuts (α * CircularRearrangementCuts.refl j) ↔ -j - 1 - i ∈ cuts α := by
  have hb : ∀ x, α (bar n x) = bar n (α x) := mem_hyperoctahedral.1 hα
  rw [mem_cuts, mem_cuts, not_iff_not]
  have e1 : CircularRearrangementCuts.refl j (nextPos n (i, false)) =
      bar n (-j - 1 - i, false) := by
    change ((-j - (i + 1), !false) : SignedPos n) = (-j - 1 - i, !false)
    congr 1; ring
  have e2 : CircularRearrangementCuts.refl j (i, false) =
      bar n (nextPos n (-j - 1 - i, false)) := by
    change ((-j - i, !false) : SignedPos n) = (-j - 1 - i + 1, !false)
    congr 1; ring
  rw [Perm.mul_apply, Perm.mul_apply, e1, e2, hb, hb, bar_eq_nextPos_bar_iff]
  exact eq_comm

lemma cuts_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n) (j : ZMod n) :
    cuts (α * CircularRearrangementCuts.refl j) =
      (cuts α).map (Equiv.subLeft (-j - 1)).toEmbedding := by
  ext i
  rw [mem_cuts_mul_refl hα, Finset.mem_map_equiv, Equiv.subLeft_symm_apply,
    show -i + (-j - 1) = -j - 1 - i by ring]

-- Right multiplication by the rotation by `s` moves the junctions by `i ↦ i - s`.
lemma cuts_mul_rot (α : Perm (SignedPos n)) (s : ZMod n) :
    cuts (α * rot s) = (cuts α).map (Equiv.subRight s).toEmbedding := by
  ext i
  rw [mem_cuts_mul_rot, Finset.mem_map_equiv]
  rfl

-- Cut sets of `d₁ α d₂` are images of that of `α` under a rotation or a flip of the junctions.
theorem cuts_mul_mul {d₁ α d₂ : hyperoctahedral n} (hd₁ : d₁ ∈ dihedral n)
    (hd₂ : d₂ ∈ dihedral n) :
    ∃ c : ZMod n, cuts (d₁ * α * d₂).1 = (cuts α.1).image (· + c) ∨
      cuts (d₁ * α * d₂).1 = (cuts α.1).image (c - ·) := by
  rw [mul_assoc, cuts_dihedral_mul hd₁]
  obtain ⟨g, rfl⟩ := hd₂
  cases g with
  | r s =>
    refine ⟨-s, Or.inl ?_⟩
    change cuts (α.1 * rot s) = _
    rw [cuts_mul_rot, Finset.map_eq_image]
    congr 1
    funext x
    exact sub_eq_add_neg x s
  | sr j =>
    refine ⟨-j - 1, Or.inr ?_⟩
    change cuts (α.1 * CircularRearrangementCuts.refl j) = _
    rw [cuts_mul_refl α.2, Finset.map_eq_image]
    rfl

-- Rearrangements with the same action have the same number of cuts.
lemma card_cuts_mul_mul {d₁ α d₂ : hyperoctahedral n} (hd₁ : d₁ ∈ dihedral n)
    (hd₂ : d₂ ∈ dihedral n) : (cuts (d₁ * α * d₂).1).card = (cuts α.1).card := by
  obtain ⟨c, h | h⟩ := cuts_mul_mul (α := α) hd₁ hd₂ <;> rw [h]
  · exact Finset.card_image_of_injective _ (add_left_injective c)
  · exact Finset.card_image_of_injective _ (sub_right_injective (b := c))

/-! ### An invariant of the double coset -/

-- The arcs between cuts of `α`, with their relative orientation.
private noncomputable def actionData (α : Perm (SignedPos n)) : Multiset (ℕ × Bool) :=
  pairData (cuts α) (signAt α)

private lemma actionData_dihedral_mul {d α : hyperoctahedral n} (hd : d ∈ dihedral n) :
    actionData (d * α).1 = actionData α.1 := by
  obtain ⟨b, hb⟩ := signAt_dihedral_mul (α := α) hd
  unfold actionData
  rw [cuts_dihedral_mul hd, funext hb, pairData_xor]

private lemma actionData_mul_rot (α : Perm (SignedPos n)) (s : ZMod n) :
    actionData (α * rot s) = actionData α := by
  unfold actionData
  rw [cuts_mul_rot, show signAt (α * rot s) = fun p => signAt α (p + s) from
    funext fun p => signAt_mul_rot α s p]
  exact pairData_map_subRight _ _ s

private lemma actionData_mul_refl {α : Perm (SignedPos n)} (hα : α ∈ hyperoctahedral n)
    (j : ZMod n) :
    actionData (α * CircularRearrangementCuts.refl j) = actionData α := by
  unfold actionData
  rw [cuts_mul_refl hα]
  have : signAt (α * CircularRearrangementCuts.refl j) =
      fun p => !signAt α (-j - 1 + 1 - p) := by
    funext p
    rw [signAt_mul_refl hα, show -j - 1 + 1 - p = -j - p by ring]
  rw [this]
  exact pairData_map_subLeft _ _ _

private theorem actionData_mul_mul {d₁ α d₂ : hyperoctahedral n} (hd₁ : d₁ ∈ dihedral n)
    (hd₂ : d₂ ∈ dihedral n) : actionData (d₁ * α * d₂).1 = actionData α.1 := by
  rw [mul_assoc, actionData_dihedral_mul hd₁]
  obtain ⟨g, rfl⟩ := hd₂
  cases g with
  | r s => exact actionData_mul_rot α.1 s
  | sr j => exact actionData_mul_refl α.2 j

/-! ### Rearrangement actions -/

/-- **Rearrangement actions on a circular genome.** The double cosets `𝒟ₙ α 𝒟ₙ` of the signed
permutations `α ∈ Hₙ` by the dihedral subgroup `𝒟ₙ` on both sides, as Mathlib's
`DoubleCoset.Quotient`.

Source: J. Stevenson, V. Terauds and J. Sumner, "Rearrangement Events on Circular Genomes",
*Bull. Math. Biol.* 85 (2023), 107, Section 2.2. -/
abbrev RearrangementAction (n : ℕ) :=
  DoubleCoset.Quotient (dihedral n : Set (hyperoctahedral n)) (dihedral n)

/-- **Rearrangement action of a signed permutation.** For a signed permutation $\alpha$ in the
hyperoctahedral group $H_n$, its rearrangement action is the double coset
$\mathcal D_n \alpha \mathcal D_n$ of $\alpha$ by the dihedral subgroup $\mathcal D_n$ on both
sides.

Source: as defined on the repository page `rearrangement-action.md` in the folder
`rearrangement-actions-on-circular-genomes/` of
`graph/roadmap/Biology/bioinformatics/genome-rearrangements/`, which credits J. Stevenson,
V. Terauds and J. Sumner, "Rearrangement Events on Circular Genomes", *Bull. Math. Biol.* 85
(2023), 107 (Section 2.2), and gives no full reference for it (not read; unverified). -/
abbrev actionOf (α : hyperoctahedral n) : RearrangementAction n :=
  DoubleCoset.mk (dihedral n) (dihedral n) α

omit [NeZero n] in
lemma actionOf_mul_mul {d₁ α d₂ : hyperoctahedral n} (hd₁ : d₁ ∈ dihedral n)
    (hd₂ : d₂ ∈ dihedral n) : actionOf (d₁ * α * d₂) = actionOf α :=
  (DoubleCoset.eq.2 ⟨d₁, hd₁, d₂, hd₂, rfl⟩).symm

omit [NeZero n] in
lemma actionOf_eq_of_genome_eq {α β : hyperoctahedral n}
    (h : (Quotient.mk _ α : Genome n) = Quotient.mk _ β) : actionOf α = actionOf β := by
  have hd : β * α⁻¹ ∈ dihedral n := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  rw [show β = (β * α⁻¹) * α * 1 by rw [mul_one, inv_mul_cancel_right]]
  exact (actionOf_mul_mul hd (one_mem _)).symm

/-- **Number of cuts of a rearrangement action on a circular genome.** The map sending the
action `𝒟ₙ α 𝒟ₙ` to the number `|cuts α|` of junctions that `α` cuts.

Source: J. Stevenson, V. Terauds and J. Sumner, "Rearrangement Events on Circular Genomes",
*Bull. Math. Biol.* 85 (2023), 107, Section 4.2. -/
def RearrangementAction.cutCount : RearrangementAction n → ℕ :=
  Quotient.lift (s := DoubleCoset.setoid _ _) (fun α : hyperoctahedral n => (cuts α.1).card)
    fun α β h => by
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := DoubleCoset.rel_iff.1 h
      exact (card_cuts_mul_mul hd₁ hd₂).symm

@[simp] lemma cutCount_actionOf (α : hyperoctahedral n) :
    (actionOf α).cutCount = (cuts α.1).card := rfl

-- The invariant `actionData` on actions.
private noncomputable def RearrangementAction.data : RearrangementAction n → Multiset (ℕ × Bool) :=
  Quotient.lift (s := DoubleCoset.setoid _ _) (fun α : hyperoctahedral n => actionData α.1)
    fun α β h => by
      obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := DoubleCoset.rel_iff.1 h
      exact (actionData_mul_mul hd₁ hd₂).symm

@[simp] private lemma data_actionOf (α : hyperoctahedral n) :
    (actionOf α).data = actionData α.1 := rfl

/-! ### Rotations, flips and arithmetic of positions -/

omit [NeZero n] in
private lemma rot_zero : rot (0 : ZMod n) = 1 := by
  ext x <;> simp

-- A segment exchange read from position `s` is conjugate, by the rotation by `s`, to the one
-- read from position `0`.
lemma segPerm_eq_conj (s : ZMod n) {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n) :
    segPerm s x p y fx fy h =
      dihedralHom n (.r s) * segPerm 0 x p y fx fy h * dihedralHom n (.r (-s)) := by
  apply Subtype.ext
  change rot s * swapPerm x p y fx fy h * rot (-s) =
    rot s * (rot 0 * swapPerm x p y fx fy h * rot (-0)) * rot (-s)
  rw [neg_zero, rot_zero, one_mul, mul_one]

lemma actionOf_segPerm (s : ZMod n) {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n) :
    actionOf (segPerm s x p y fx fy h) = actionOf (segPerm 0 x p y fx fy h) := by
  rw [segPerm_eq_conj]
  exact actionOf_mul_mul ⟨_, rfl⟩ ⟨_, rfl⟩

omit [NeZero n] in
private lemma natCast_sub_eq_of_add_eq {a b c : ℕ} (h : c + b = a) :
    (a : ZMod n) - (b : ZMod n) = (c : ZMod n) := by
  rw [sub_eq_iff_eq_add, ← Nat.cast_add, h]

omit [NeZero n] in
private lemma natCast_sub_eq_of_add_eq_add {a b c : ℕ} (h : c + b = a + n) :
    (a : ZMod n) - (b : ZMod n) = (c : ZMod n) := by
  rw [sub_eq_iff_eq_add, ← Nat.cast_add, h, Nat.cast_add, ZMod.natCast_self, add_zero]

omit [NeZero n] in
private lemma natCast_sub_eq_of_add_add_eq {a b c : ℕ} (h : c + b + n = a) :
    (a : ZMod n) - (b : ZMod n) = (c : ZMod n) := by
  rw [← h, Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero, add_sub_cancel_right]

omit [NeZero n] in
private lemma natCast_ne_natCast {a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := fun e => h (by
  have := congrArg ZMod.val e
  rwa [ZMod.val_cast_of_lt ha, ZMod.val_cast_of_lt hb] at this)

omit [NeZero n] in
private lemma val_natCast_sub_natCast {a b c : ℕ} (hc : c < n) (h : c + b = a ∨ c + b = a + n) :
    ((a : ZMod n) - (b : ZMod n)).val = c := by
  rcases h with h | h
  · rw [natCast_sub_eq_of_add_eq h, ZMod.val_cast_of_lt hc]
  · rw [natCast_sub_eq_of_add_eq_add h, ZMod.val_cast_of_lt hc]

omit [NeZero n] in
private lemma bSign_ff (x p y v : ℕ) : bSign x p y false false v = false := by
  unfold bSign; split_ifs <;> rfl

-- The flip `p ↦ k - p` of positions, which flips the junctions by `i ↦ k - 1 - i`.
private lemma cuts_mul_flipAt {α : hyperoctahedral n} (k : ℕ) :
    cuts (α * dihedralHom n (.sr (-(k : ZMod n)))).1 =
      (cuts α.1).map (Equiv.subLeft ((k + n - 1 : ℕ) : ZMod n)).toEmbedding := by
  have : -(-(k : ZMod n)) - 1 = ((k + n - 1 : ℕ) : ZMod n) := by
    have := NeZero.pos n
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
  change cuts (α.1 * CircularRearrangementCuts.refl _) = _
  rw [cuts_mul_refl α.2, this]

omit [NeZero n] in
private lemma signAt_mul_flipAt {α : hyperoctahedral n} (k : ℕ) (p : ZMod n) :
    signAt (α * dihedralHom n (.sr (-(k : ZMod n)))).1 p = !signAt α.1 ((k : ZMod n) - p) := by
  change signAt (α.1 * CircularRearrangementCuts.refl _) p = _
  rw [signAt_mul_refl α.2, neg_neg]

/-! ### The arc data of the rearrangements with two and three cuts -/

omit [NeZero n] in
private lemma pairData_pair {a b : ZMod n} (hab : a ≠ b) (σ : ZMod n → Bool) :
    pairData {a, b} σ =
      {((b - a).val, xor (σ (a + 1)) (σ b)), ((a - b).val, xor (σ (b + 1)) (σ a))} := by
  unfold pairData
  rw [Finset.sum_pair hab, Finset.sum_pair hab, Finset.sum_pair hab]
  simp only [ite_true, ite_eq_right hab, ite_eq_right (Ne.symm hab), zero_add, add_zero]
  rfl

omit [NeZero n] in
private lemma pairData_triple {a b c : ZMod n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (σ : ZMod n → Bool) :
    pairData {a, b, c} σ =
      {((b - a).val, xor (σ (a + 1)) (σ b)), ((c - a).val, xor (σ (a + 1)) (σ c)),
        ((a - b).val, xor (σ (b + 1)) (σ a)), ((c - b).val, xor (σ (b + 1)) (σ c)),
        ((a - c).val, xor (σ (c + 1)) (σ a)), ((b - c).val, xor (σ (c + 1)) (σ b))} := by
  unfold pairData
  have h1 : a ∉ ({b, c} : Finset (ZMod n)) := by simp [hab, hac]
  rw [Finset.sum_insert h1, Finset.sum_pair hbc, Finset.sum_insert h1, Finset.sum_pair hbc,
    Finset.sum_insert h1, Finset.sum_pair hbc, Finset.sum_insert h1, Finset.sum_pair hbc]
  simp only [ite_true, ite_eq_right hab, ite_eq_right hac, ite_eq_right hbc,
    ite_eq_right (Ne.symm hab), ite_eq_right (Ne.symm hac), ite_eq_right (Ne.symm hbc),
    zero_add, add_zero, Multiset.insert_eq_cons, ← Multiset.singleton_add, add_assoc]

-- The base-`0` segment exchange `X Y Q ↦ Y' X' Q`, with `|X| = x` and `|Y| = y`.
private def exch (x y : ℕ) (fx fy : Bool) (h : x + y < n) : hyperoctahedral n :=
  segPerm 0 x 0 y fx fy (by omega)

-- The junctions after positions `n - 1`, `x - 1` and `x + y - 1`.
private def cut3 (n x y : ℕ) : Finset (ZMod n) :=
  {((n - 1 : ℕ) : ZMod n), ((x - 1 : ℕ) : ZMod n), ((x + y - 1 : ℕ) : ZMod n)}

private lemma cuts_exch {x y : ℕ} {fx fy : Bool} (h : x + y < n) (hx : 0 < x) (hy : 0 < y)
    (hf : ¬(fx = true ∧ fy = true)) : cuts (exch x y fx fy h).1 = cut3 n x y := by
  rw [exch, cuts_transposition 0 _ hx hy h hf, zero_sub, zero_add, zero_add,
    ← natCast_pred_eq_neg_one]
  rfl

private lemma signAt_exch {x y : ℕ} {fx fy : Bool} (h : x + y < n) {k : ℕ} (hk : k < n) :
    signAt (exch x y fx fy h).1 (k : ZMod n) = bSign x 0 y fx fy k := by
  rw [signAt, exch, sign_segPerm, sub_zero, ZMod.val_cast_of_lt hk]

private lemma actionData_exch {x y : ℕ} {fx fy : Bool} (h : x + y < n) (hx : 0 < x) (hy : 0 < y)
    (hf : ¬(fx = true ∧ fy = true)) :
    actionData (exch x y fx fy h).1 =
      {(x, false), (x + y, xor fx fy), (n - x, fy), (y, false), (n - x - y, false),
        (n - y, fx)} := by
  have hn := NeZero.pos n
  unfold actionData
  rw [cuts_exch h hx hy hf, cut3, pairData_triple
    (natCast_ne_natCast (by omega) (by omega) (by omega))
    (natCast_ne_natCast (by omega) (by omega) (by omega))
    (natCast_ne_natCast (by omega) (by omega) (by omega))]
  have p0 : ((n - 1 : ℕ) : ZMod n) + 1 = ((0 : ℕ) : ZMod n) := by
    rw [natCast_pred_eq_neg_one]; simp
  have px : ((x - 1 : ℕ) : ZMod n) + 1 = ((x : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hx, Nat.cast_one, sub_add_cancel]
  have pxy : ((x + y - 1 : ℕ) : ZMod n) + 1 = ((x + y : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel]
  rw [p0, px, pxy, signAt_exch h hn, signAt_exch h (by omega), signAt_exch h (by omega),
    signAt_exch h (by omega), signAt_exch h (by omega), signAt_exch h h,
    val_natCast_sub_natCast (c := x) (by omega) (by omega),
    val_natCast_sub_natCast (c := x + y) (by omega) (by omega),
    val_natCast_sub_natCast (c := n - x) (by omega) (by omega),
    val_natCast_sub_natCast (c := y) (by omega) (by omega),
    val_natCast_sub_natCast (c := n - x - y) (by omega) (by omega),
    val_natCast_sub_natCast (c := n - y) (by omega) (by omega)]
  simp only [bSign, add_zero, show ¬ (n - 1 < x) by omega, show ¬ (n - 1 < x + y) by omega,
    show x - 1 < x by omega, show ¬ (x + y - 1 < x) by omega, show x + y - 1 < x + y by omega,
    show (0 : ℕ) < x from hx, show ¬ (x < x) from lt_irrefl x, show x < x + y by omega,
    show ¬ (x + y < x) by omega, lt_irrefl, ite_true, ite_false]
  cases fx <;> cases fy <;> rfl

private lemma actionData_inversion {ℓ : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    actionData (inversion 0 ℓ hℓn.le).1 = {(ℓ, false), (n - ℓ, false)} := by
  have hn := NeZero.pos n
  unfold actionData
  rw [cuts_inversion 0 hℓn.le hℓ hℓn, zero_sub, zero_add, ← natCast_pred_eq_neg_one,
    pairData_pair (natCast_ne_natCast (by omega) (by omega) (by omega))]
  have p0 : ((n - 1 : ℕ) : ZMod n) + 1 = ((0 : ℕ) : ZMod n) := by
    rw [natCast_pred_eq_neg_one]; simp
  have pl : ((ℓ - 1 : ℕ) : ZMod n) + 1 = ((ℓ : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hℓ, Nat.cast_one, sub_add_cancel]
  have hs : ∀ k : ℕ, k < n → signAt (inversion 0 ℓ hℓn.le).1 (k : ZMod n) =
      bSign ℓ 0 0 true false k := fun k hk => by
    rw [signAt, inversion, sign_segPerm, sub_zero, ZMod.val_cast_of_lt hk]
  rw [p0, pl, hs 0 hn, hs _ (by omega), hs _ hℓn, hs _ (by omega),
    val_natCast_sub_natCast (c := ℓ) hℓn (by omega),
    val_natCast_sub_natCast (c := n - ℓ) (by omega) (by omega)]
  simp only [bSign, add_zero, hℓ, show ℓ - 1 < ℓ by omega, lt_irrefl, show ¬ (n - 1 < ℓ) by omega,
    ite_true, ite_false]
  rfl

/-! ### The four cosets over three cuts are told apart by orientations -/

private lemma cuts_segPerm_shift {x y : ℕ} {fx fy : Bool} (h : x + y < n) (hx : 0 < x) (hy : 0 < y)
    (hf : ¬(fx = true ∧ fy = true)) (h' : y + 0 + (n - x - y) ≤ n) :
    cuts (segPerm (x : ZMod n) y 0 (n - x - y) fx fy h').1 = cut3 n x y := by
  rw [cuts_transposition _ h' hy (by omega) (by omega) hf, cut3]
  have e1 : (x : ZMod n) - 1 = ((x - 1 : ℕ) : ZMod n) := by rw [Nat.cast_sub hx, Nat.cast_one]
  have e2 : (x : ZMod n) + ((y - 1 : ℕ) : ZMod n) = ((x + y - 1 : ℕ) : ZMod n) := by
    rw [← Nat.cast_add, show x + (y - 1) = x + y - 1 by omega]
  have e3 : (x : ZMod n) + ((y + (n - x - y) - 1 : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [← Nat.cast_add, show x + (y + (n - x - y) - 1) = n - 1 by omega]
  rw [e1, e2, e3]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private lemma card_cut3 {x y : ℕ} (h : x + y < n) (hx : 0 < x) (hy : 0 < y) :
    (cut3 n x y).card = 3 := by
  rw [← cuts_exch (fx := false) (fy := false) h hx hy (by simp)]
  exact card_cuts_transposition 0 _ hx hy h (by simp)

private lemma signAt_segPerm (s : ZMod n) {x p y : ℕ} {fx fy : Bool} (h : x + p + y ≤ n)
    (q : ZMod n) :
    signAt (segPerm s x p y fx fy h).1 q = bSign x p y fx fy (q - s).val :=
  sign_segPerm s h q

-- Over the cut set `cut3 n x y`, a coset is determined by which of the positions `0`, `x`
-- and `x + y`, one in each segment, keep the same orientation.
private lemma genome_eq_of_cut3 {x y : ℕ} (h : x + y < n) (hx : 0 < x) (hy : 0 < y)
    {β γ : hyperoctahedral n} (hβ : cuts β.1 = cut3 n x y) (hγ : cuts γ.1 = cut3 n x y)
    (h1 : signAt β.1 0 = signAt β.1 ((x + y : ℕ) : ZMod n) ↔
      signAt γ.1 0 = signAt γ.1 ((x + y : ℕ) : ZMod n))
    (h2 : signAt β.1 (x : ZMod n) = signAt β.1 ((x + y : ℕ) : ZMod n) ↔
      signAt γ.1 (x : ZMod n) = signAt γ.1 ((x + y : ℕ) : ZMod n)) :
    (Quotient.mk _ β : Genome n) = Quotient.mk _ γ := by
  classical
  have hn := NeZero.pos n
  let fp : Genome n → Bool × Bool := Quotient.lift
    (fun β : hyperoctahedral n =>
      (decide (signAt β.1 0 = signAt β.1 ((x + y : ℕ) : ZMod n)),
        decide (signAt β.1 (x : ZMod n) = signAt β.1 ((x + y : ℕ) : ZMod n))))
    (fun β γ hβγ => by
      have hq : (Quotient.mk _ β : Genome n) = Quotient.mk _ γ := Quotient.sound hβγ
      exact Prod.ext (decide_eq_decide.2 (sign_eq_iff_of_genome_eq hq _ _))
        (decide_eq_decide.2 (sign_eq_iff_of_genome_eq hq _ _)))
  have fp_mk : ∀ β : hyperoctahedral n, fp (Quotient.mk _ β) =
      (decide (signAt β.1 0 = signAt β.1 ((x + y : ℕ) : ZMod n)),
        decide (signAt β.1 (x : ZMod n) = signAt β.1 ((x + y : ℕ) : ZMod n))) := fun _ => rfl
  set XS := univ.filter fun q : Genome n => genomeCuts q = cut3 n x y with hXS
  have hXScard : XS.card = 4 := by
    have := genomeCount_eq_allCut n (cut3 n x y)
    rw [card_cut3 h hx hy, allCut_three, genomeCount, Nat.card_eq_fintype_card,
      Fintype.card_subtype] at this
    exact this
  have mem : ∀ β : hyperoctahedral n, cuts β.1 = cut3 n x y →
      (Quotient.mk _ β : Genome n) ∈ XS := fun β hβ => Finset.mem_filter.2 ⟨mem_univ _, hβ⟩
  have s0 : (0 : ZMod n) = ((0 : ℕ) : ZMod n) := Nat.cast_zero.symm
  have hE : ∀ fx fy : Bool, ¬(fx = true ∧ fy = true) →
      fp (Quotient.mk _ (exch x y fx fy h)) = (decide (fx = false), decide (fy = false)) := by
    intro fx fy _
    rw [fp_mk, s0, signAt_exch h hn, signAt_exch h (by omega : x < n), signAt_exch h h]
    simp only [bSign, add_zero, hx, lt_irrefl, show x < x + y by omega,
      show ¬ (x + y < x) by omega, ite_true, ite_false]
  have himg : XS.image fp = univ := by
    refine Finset.eq_univ_iff_forall.2 ?_
    rintro ⟨_ | _, _ | _⟩
    · have h' : y + 0 + (n - x - y) ≤ n := by omega
      refine Finset.mem_image.2 ⟨_, mem _ (cuts_segPerm_shift h hx hy (fx := false) (fy := true)
        (by simp) h'), ?_⟩
      rw [fp_mk, signAt_segPerm, signAt_segPerm, signAt_segPerm, sub_self, ZMod.val_zero, s0,
        val_natCast_sub_natCast (c := n - x) (by omega) (by omega),
        val_natCast_sub_natCast (c := y) (by omega) (by omega)]
      simp only [bSign, add_zero, hy, lt_irrefl, show ¬ (n - x < y) by omega,
        show ¬ (n - x < y + (n - x - y)) by omega, show y < y + (n - x - y) by omega,
        ite_true, ite_false]
      rfl
    · exact Finset.mem_image.2 ⟨_, mem _ (cuts_exch h hx hy (by simp)), hE true false (by simp)⟩
    · exact Finset.mem_image.2 ⟨_, mem _ (cuts_exch h hx hy (by simp)), hE false true (by simp)⟩
    · exact Finset.mem_image.2 ⟨_, mem _ (cuts_exch h hx hy (by simp)), hE false false (by simp)⟩
  have hinj : Set.InjOn fp XS := Finset.card_image_iff.1 (by rw [himg, hXScard]; rfl)
  refine hinj (mem β hβ) (mem γ hγ) ?_
  rw [fp_mk, fp_mk]
  simp only [h1, h2]

/-! ### Moving between segment exchanges in one action -/

-- The action of the base-`0` segment exchange, and a default when `x + y ≥ n`.
private def exchAct (x y : ℕ) (fx fy : Bool) : RearrangementAction n :=
  if h : x + y < n then actionOf (exch x y fx fy h) else actionOf 1

private lemma exchAct_eq {x y : ℕ} {fx fy : Bool} (h : x + y < n) :
    (exchAct x y fx fy : RearrangementAction n) = actionOf (exch x y fx fy h) := by
  simp [exchAct, h]

private lemma signAt_exch_ff {x y : ℕ} (h : x + y < n) (q : ZMod n) :
    signAt (exch x y false false h).1 q = false := by
  rw [exch, signAt_segPerm, bSign_ff]

omit [NeZero n] in
private lemma actionOf_eq_mul_flipAt (α : hyperoctahedral n) (k : ℕ) :
    actionOf α = actionOf (α * dihedralHom n (.sr (-(k : ZMod n)))) := by
  rw [← actionOf_mul_mul (one_mem _) (⟨_, rfl⟩), one_mul]

-- The flip `p ↦ x + y - 1 - p` exchanges the junction sets `cut3 n x y` and `cut3 n y x`.
omit [NeZero n] in
private lemma map_cut3_swap {x y : ℕ} (h : x + y < n) (hx : 0 < x) (hy : 0 < y) :
    (cut3 n x y).map (Equiv.subLeft ((x + y - 1 + n - 1 : ℕ) : ZMod n)).toEmbedding =
      cut3 n y x := by
  rw [cut3, cut3, Finset.map_insert, Finset.map_insert, Finset.map_singleton]
  simp only [Equiv.coe_toEmbedding, Equiv.subLeft_apply]
  rw [natCast_sub_eq_of_add_eq (b := n - 1) (c := x + y - 1) (by omega),
    natCast_sub_eq_of_add_add_eq (b := x - 1) (c := y - 1) (by omega),
    natCast_sub_eq_of_add_eq (b := x + y - 1) (c := n - 1) (by omega),
    show y + x - 1 = x + y - 1 by omega]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

-- The flip `p ↦ v - 1 - p` keeps the first segment and exchanges the other two.
omit [NeZero n] in
private lemma map_cut3_keep {v u : ℕ} (h : v + u < n) (hv : 0 < v) (hu : 0 < u) :
    (cut3 n v u).map (Equiv.subLeft ((v - 1 + n - 1 : ℕ) : ZMod n)).toEmbedding =
      cut3 n v (n - v - u) := by
  rw [cut3, cut3, Finset.map_insert, Finset.map_insert, Finset.map_singleton]
  simp only [Equiv.coe_toEmbedding, Equiv.subLeft_apply]
  rw [natCast_sub_eq_of_add_eq (b := n - 1) (c := v - 1) (by omega),
    natCast_sub_eq_of_add_eq (b := v - 1) (c := n - 1) (by omega),
    natCast_sub_eq_of_add_eq (b := v + u - 1) (c := v + (n - v - u) - 1) (by omega)]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

-- Rotating the three segments of a pure exchange.
private lemma exchAct_rotate {x y : ℕ} (h : x + y < n) (hx : 0 < x) (hy : 0 < y) :
    (exchAct x y false false : RearrangementAction n) = exchAct y (n - x - y) false false := by
  have h' : y + 0 + (n - x - y) ≤ n := by omega
  rw [exchAct_eq h, exchAct_eq (by omega)]
  rw [show actionOf (exch y (n - x - y) false false (by omega)) =
      actionOf (segPerm (x : ZMod n) y 0 (n - x - y) false false h') from
    (actionOf_segPerm _ h').symm]
  refine actionOf_eq_of_genome_eq (genome_eq_of_cut3 h hx hy (cuts_exch h hx hy (by simp))
    (cuts_segPerm_shift h hx hy (by simp) h') ?_ ?_) <;>
    simp only [signAt_exch_ff, signAt_segPerm, bSign_ff]

-- Exchanging the first two segments of a pure exchange.
private lemma exchAct_swap {x y : ℕ} (h : x + y < n) (hx : 0 < x) (hy : 0 < y) :
    (exchAct x y false false : RearrangementAction n) = exchAct y x false false := by
  have h' : y + x < n := by omega
  rw [exchAct_eq h, exchAct_eq h', actionOf_eq_mul_flipAt _ (x + y - 1)]
  refine actionOf_eq_of_genome_eq (genome_eq_of_cut3 h' hy hx ?_ (cuts_exch h' hy hx (by simp))
    ?_ ?_)
  · rw [cuts_mul_flipAt, cuts_exch h hx hy (by simp), map_cut3_swap h hx hy]
  all_goals simp only [signAt_mul_flipAt, signAt_exch_ff]

-- An exchange inverting its second segment is one inverting its first.
private lemma exchAct_flip {x y : ℕ} (h : x + y < n) (hx : 0 < x) (hy : 0 < y) :
    (exchAct x y false true : RearrangementAction n) = exchAct y x true false := by
  have hn := NeZero.pos n
  have h' : y + x < n := by omega
  rw [exchAct_eq h, exchAct_eq h', actionOf_eq_mul_flipAt _ (x + y - 1)]
  refine actionOf_eq_of_genome_eq (genome_eq_of_cut3 h' hy hx ?_ (cuts_exch h' hy hx (by simp))
    ?_ ?_)
  · rw [cuts_mul_flipAt, cuts_exch h hx hy (by simp), map_cut3_swap h hx hy]
  · rw [signAt_mul_flipAt, signAt_mul_flipAt, sub_zero,
      natCast_sub_eq_of_add_eq_add (a := x + y - 1) (b := y + x) (c := n - 1) (by omega),
      signAt_exch h (k := x + y - 1) (by omega), signAt_exch h (k := n - 1) (by omega),
      show (0 : ZMod n) = ((0 : ℕ) : ZMod n) from Nat.cast_zero.symm, signAt_exch h' hn,
      signAt_exch h' h']
    simp only [bSign, add_zero, hy, lt_irrefl, show ¬ (x + y - 1 < x) by omega,
      show x + y - 1 < x + y by omega, show ¬ (n - 1 < x) by omega,
      show ¬ (n - 1 < x + y) by omega, show ¬ (y + x < y) by omega, ite_true, ite_false]
    decide
  · rw [signAt_mul_flipAt, signAt_mul_flipAt,
      natCast_sub_eq_of_add_eq (a := x + y - 1) (b := y) (c := x - 1) (by omega),
      natCast_sub_eq_of_add_eq_add (a := x + y - 1) (b := y + x) (c := n - 1) (by omega),
      signAt_exch h (k := x - 1) (by omega), signAt_exch h (k := n - 1) (by omega),
      signAt_exch h' (k := y) (by omega), signAt_exch h' h']
    simp only [bSign, add_zero, lt_irrefl, show x - 1 < x by omega,
      show ¬ (n - 1 < x) by omega, show ¬ (n - 1 < x + y) by omega, show y < y + x by omega,
      show ¬ (y + x < y) by omega, ite_true, ite_false]

-- In an exchange inverting its first segment, the other two segments can be exchanged.
private lemma exchAct_keep {v u : ℕ} (h : v + u < n) (hv : 0 < v) (hu : 0 < u) :
    (exchAct v u true false : RearrangementAction n) = exchAct v (n - v - u) true false := by
  have hn := NeZero.pos n
  have h' : v + (n - v - u) < n := by omega
  rw [exchAct_eq h, exchAct_eq h', actionOf_eq_mul_flipAt _ (v - 1)]
  refine actionOf_eq_of_genome_eq (genome_eq_of_cut3 h' hv (by omega) ?_
    (cuts_exch h' hv (by omega) (by simp)) ?_ ?_)
  · rw [cuts_mul_flipAt, cuts_exch h hv hu (by simp), map_cut3_keep h hv hu]
  · rw [signAt_mul_flipAt, signAt_mul_flipAt, sub_zero,
      natCast_sub_eq_of_add_eq_add (a := v - 1) (b := v + (n - v - u)) (c := v + u - 1)
        (by omega),
      signAt_exch h (k := v - 1) (by omega), signAt_exch h (k := v + u - 1) (by omega),
      show (0 : ZMod n) = ((0 : ℕ) : ZMod n) from Nat.cast_zero.symm, signAt_exch h' hn,
      signAt_exch h' h']
    simp only [bSign, add_zero, hv, lt_irrefl, show v - 1 < v by omega,
      show ¬ (v + u - 1 < v) by omega, show v + u - 1 < v + u by omega,
      show ¬ (v + (n - v - u) < v) by omega, ite_true, ite_false]
    decide
  · rw [signAt_mul_flipAt, signAt_mul_flipAt,
      natCast_sub_eq_of_add_eq_add (a := v - 1) (b := v) (c := n - 1) (by omega),
      natCast_sub_eq_of_add_eq_add (a := v - 1) (b := v + (n - v - u)) (c := v + u - 1)
        (by omega),
      signAt_exch h (k := n - 1) (by omega), signAt_exch h (k := v + u - 1) (by omega),
      signAt_exch h' (k := v) (by omega), signAt_exch h' h']
    simp only [bSign, add_zero, lt_irrefl, show ¬ (n - 1 < v) by omega,
      show ¬ (n - 1 < v + u) by omega, show ¬ (v + u - 1 < v) by omega,
      show v + u - 1 < v + u by omega, show v < v + (n - v - u) by omega,
      show ¬ (v + (n - v - u) < v) by omega, ite_true, ite_false]

/-! ### Counting the actions with two cuts -/

omit [NeZero n] in
private lemma eq_of_pair_eq_pair {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ({a, b} : Multiset ℕ) = {c, d}) : a = c ∧ b = d := by
  have h' : (([a, b] : List ℕ) : Multiset ℕ) = (([c, d] : List ℕ) : Multiset ℕ) := h
  have := List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_pair.2 hab)
    (List.pairwise_pair.2 hcd) (Multiset.coe_eq_coe.1 h')
  simpa using this

private lemma actionOf_inversion_compl {ℓ : ℕ} (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    actionOf (inversion 0 ℓ hℓn.le) = actionOf (inversion 0 (n - ℓ) (by omega)) := by
  have h' : n - ℓ ≤ n := by omega
  have e := actionOf_segPerm (ℓ : ZMod n) (x := n - ℓ) (p := 0) (y := 0) (fx := true)
    (fy := false) (by omega)
  refine Eq.trans ?_ e
  apply actionOf_eq_of_genome_eq
  refine genome_eq_of_genomeCuts_eq ?_ ?_
  · change cuts (inversion 0 ℓ hℓn.le).1 = cuts (inversion (ℓ : ZMod n) (n - ℓ) h').1
    rw [cuts_inversion _ _ hℓ hℓn, cuts_inversion _ _ (by omega) (by omega)]
    have e1 : (ℓ : ZMod n) + ((n - ℓ - 1 : ℕ) : ZMod n) = 0 - 1 := by
      rw [← Nat.cast_add, show ℓ + (n - ℓ - 1) = n - 1 by omega, natCast_pred_eq_neg_one,
        zero_sub]
    have e2 : (ℓ : ZMod n) - 1 = 0 + ((ℓ - 1 : ℕ) : ZMod n) := by
      rw [zero_add, Nat.cast_sub hℓ, Nat.cast_one]
    rw [e1, e2, Finset.pair_comm]
  · change allCut (cuts (inversion 0 ℓ hℓn.le).1).card = 1
    rw [card_cuts_inversion _ _ hℓ hℓn, allCut_two]

-- The number of actions with two cuts.
lemma card_cutCount_eq_two : Nat.card {a : RearrangementAction n // a.cutCount = 2} = n / 2 := by
  classical
  have hn := NeZero.pos n
  let f : Finset.Icc 1 (n / 2) → {a : RearrangementAction n // a.cutCount = 2} := fun ℓ =>
    ⟨actionOf (inversion 0 ℓ.1 (by have := Finset.mem_Icc.1 ℓ.2; omega)), by
      have := Finset.mem_Icc.1 ℓ.2
      rw [cutCount_actionOf]
      exact card_cuts_inversion _ _ (by omega) (by omega)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨ℓ, hℓ⟩ ⟨ℓ', hℓ'⟩ he
      have h1 := Finset.mem_Icc.1 hℓ
      have h2 := Finset.mem_Icc.1 hℓ'
      have hd := congrArg
        (fun a : {a : RearrangementAction n // a.cutCount = 2} => a.1.data.map Prod.fst) he
      simp only [f, data_actionOf] at hd
      rw [actionData_inversion (by omega) (by omega),
        actionData_inversion (by omega) (by omega)] at hd
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hd
      exact Subtype.ext (eq_of_pair_eq_pair (by omega) (by omega) hd).1
    · rintro ⟨a, ha⟩
      obtain ⟨α, rfl⟩ : ∃ α, actionOf α = a := ⟨a.out, DoubleCoset.out_eq' a⟩
      rw [cutCount_actionOf] at ha
      obtain ⟨s, ℓ, h, hℓ, hℓn, hq⟩ := (card_cuts_eq_two_iff α).1 ha
      have e : actionOf α = actionOf (inversion 0 ℓ hℓn.le) :=
        (actionOf_eq_of_genome_eq hq).trans (actionOf_segPerm s (by omega))
      by_cases hle : ℓ ≤ n / 2
      · exact ⟨⟨ℓ, Finset.mem_Icc.2 ⟨hℓ, hle⟩⟩, Subtype.ext e.symm⟩
      · refine ⟨⟨n - ℓ, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, Subtype.ext ?_⟩
        exact ((actionOf_inversion_compl hℓ hℓn).symm.trans e.symm)
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_coe,
    Nat.card_Icc, Nat.add_sub_cancel]

/-! ### Counting the actions with three cuts -/

-- The partitions `x ≤ y ≤ z` of `n` into three positive parts, by `(x, y)`.
private def pureParts (n : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).filter fun q => 0 < q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ n - q.1 - q.2

-- The positive parts `v, u, w` of `n` with `u ≤ w`, by `(v, u)`.
private def oddParts (n : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range n).filter fun q => 0 < q.1 ∧ 0 < q.2 ∧ q.2 ≤ n - q.1 - q.2

omit [NeZero n] in
private lemma mem_pureParts {x y : ℕ} :
    (x, y) ∈ pureParts n ↔ 0 < x ∧ x ≤ y ∧ y ≤ n - x - y := by
  simp only [pureParts, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

omit [NeZero n] in
private lemma mem_oddParts {v u : ℕ} :
    (v, u) ∈ oddParts n ↔ 0 < v ∧ 0 < u ∧ u ≤ n - v - u := by
  simp only [oddParts, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨⟨by omega, by omega⟩, h⟩

private lemma cutCount_exchAct {x y : ℕ} {fx fy : Bool} (h : x + y < n) (hx : 0 < x) (hy : 0 < y)
    (hf : ¬(fx = true ∧ fy = true)) : (exchAct x y fx fy : RearrangementAction n).cutCount = 3 := by
  rw [exchAct_eq h, cutCount_actionOf, cuts_exch h hx hy hf, card_cut3 h hx hy]

private lemma exists_pureParts {x y : ℕ} (h : x + y < n) (hx : 0 < x) (hy : 0 < y) :
    ∃ q ∈ pureParts n,
      (exchAct x y false false : RearrangementAction n) = exchAct q.1 q.2 false false := by
  have r1 := exchAct_rotate h hx hy
  have r2 := exchAct_rotate (n := n) (x := y) (y := n - x - y) (by omega) hy (by omega)
  rw [show n - y - (n - x - y) = x by omega] at r2
  have s1 := exchAct_swap h hx hy
  have s2 := exchAct_swap (n := n) (x := y) (y := n - x - y) (by omega) hy (by omega)
  have s3 := exchAct_swap (n := n) (x := n - x - y) (y := x) (by omega) (by omega) hx
  by_cases hxy : x ≤ y <;> by_cases hyz : y ≤ n - x - y <;> by_cases hxz : x ≤ n - x - y
  · exact ⟨(x, y), mem_pureParts.2 ⟨hx, hxy, hyz⟩, rfl⟩
  · omega
  · exact ⟨(x, n - x - y), mem_pureParts.2 ⟨hx, hxz, by omega⟩, r1.trans (r2.trans s3)⟩
  · exact ⟨(n - x - y, x), mem_pureParts.2 ⟨by omega, by omega, by omega⟩, r1.trans r2⟩
  · exact ⟨(y, x), mem_pureParts.2 ⟨hy, by omega, by omega⟩, s1⟩
  · exact ⟨(y, n - x - y), mem_pureParts.2 ⟨hy, hyz, by omega⟩, r1⟩
  · omega
  · exact ⟨(n - x - y, y), mem_pureParts.2 ⟨by omega, by omega, by omega⟩, r1.trans s2⟩

private lemma exists_oddParts {v u : ℕ} (h : v + u < n) (hv : 0 < v) (hu : 0 < u) :
    ∃ q ∈ oddParts n,
      (exchAct v u true false : RearrangementAction n) = exchAct q.1 q.2 true false := by
  by_cases huw : u ≤ n - v - u
  · exact ⟨(v, u), mem_oddParts.2 ⟨hv, hu, huw⟩, rfl⟩
  · exact ⟨(v, n - v - u), mem_oddParts.2 ⟨hv, by omega, by omega⟩, exchAct_keep h hv hu⟩

private lemma data_exchAct {x y : ℕ} {fx fy : Bool} (h : x + y < n) (hx : 0 < x) (hy : 0 < y)
    (hf : ¬(fx = true ∧ fy = true)) :
    (exchAct x y fx fy : RearrangementAction n).data =
      {(x, false), (x + y, xor fx fy), (n - x, fy), (y, false), (n - x - y, false),
        (n - y, fx)} := by
  rw [exchAct_eq h, data_actionOf, actionData_exch h hx hy hf]

omit [NeZero n] in
private lemma pure_lengths_inj {x y x' y' : ℕ} (hP : 0 < x ∧ x ≤ y ∧ y ≤ n - x - y)
    (hP' : 0 < x' ∧ x' ≤ y' ∧ y' ≤ n - x' - y')
    (h : ({x, x + y, n - x, y, n - x - y, n - y} : Multiset ℕ) =
      {x', x' + y', n - x', y', n - x' - y', n - y'}) : x = x' ∧ y = y' := by
  have hx : x = x' := by
    have h1 : x ∈ ({x', x' + y', n - x', y', n - x' - y', n - y'} : Multiset ℕ) := by
      rw [← h]; simp
    have h2 : x' ∈ ({x, x + y, n - x, y, n - x - y, n - y} : Multiset ℕ) := by
      rw [h]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1 h2
    omega
  subst hx
  have h' : ({x + y, n - x, y, n - x - y, n - y} : Multiset ℕ) =
      {x + y', n - x, y', n - x - y', n - y'} := by
    simpa only [Multiset.insert_eq_cons, Multiset.cons_inj_right] using h
  have h1 : y ∈ ({x + y', n - x, y', n - x - y', n - y'} : Multiset ℕ) := by
    rw [← h']; simp
  have h2 : y' ∈ ({x + y, n - x, y, n - x - y, n - y} : Multiset ℕ) := by
    rw [h']; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1 h2
  exact ⟨rfl, by omega⟩

private lemma card_cutCount_eq_three_aux :
    Nat.card {a : RearrangementAction n // a.cutCount = 3} =
      (pureParts n).card + (oddParts n).card := by
  classical
  let f : pureParts n ⊕ oddParts n → {a : RearrangementAction n // a.cutCount = 3} := fun q =>
    match q with
    | .inl ⟨⟨x, y⟩, hq⟩ => ⟨exchAct x y false false, by
        obtain ⟨h1, h2, h3⟩ := mem_pureParts.1 hq
        exact cutCount_exchAct (by omega) h1 (by omega) (by simp)⟩
    | .inr ⟨⟨v, u⟩, hq⟩ => ⟨exchAct v u true false, by
        obtain ⟨h1, h2, h3⟩ := mem_oddParts.1 hq
        exact cutCount_exchAct (by omega) h1 h2 (by simp)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨⟨x, y⟩, hq⟩ | ⟨⟨x, y⟩, hq⟩) (⟨⟨x', y'⟩, hq'⟩ | ⟨⟨x', y'⟩, hq'⟩) he <;>
        have hd := congrArg (fun a : {a : RearrangementAction n // a.cutCount = 3} => a.1.data) he
      · obtain ⟨h1, h2, h3⟩ := mem_pureParts.1 hq
        obtain ⟨h1', h2', h3'⟩ := mem_pureParts.1 hq'
        simp only [f] at hd
        rw [data_exchAct (by omega) h1 (by omega) (by simp),
          data_exchAct (by omega) h1' (by omega) (by simp)] at hd
        have hm := congrArg (Multiset.map Prod.fst) hd
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hm
        obtain ⟨rfl, rfl⟩ := pure_lengths_inj ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ (by
          simpa only [Multiset.insert_eq_cons] using hm)
        rfl
      · obtain ⟨h1, h2, h3⟩ := mem_pureParts.1 hq
        obtain ⟨h1', h2', h3'⟩ := mem_oddParts.1 hq'
        simp only [f] at hd
        rw [data_exchAct (by omega) h1 (by omega) (by simp),
          data_exchAct (by omega) h1' h2' (by simp)] at hd
        have hm := congrArg (fun M : Multiset (ℕ × Bool) =>
          (M.filter fun e => e.2 = true).card) hd
        simp [Multiset.filter_singleton] at hm
      · obtain ⟨h1, h2, h3⟩ := mem_oddParts.1 hq
        obtain ⟨h1', h2', h3'⟩ := mem_pureParts.1 hq'
        simp only [f] at hd
        rw [data_exchAct (by omega) h1 h2 (by simp),
          data_exchAct (by omega) h1' (by omega) (by simp)] at hd
        have hm := congrArg (fun M : Multiset (ℕ × Bool) =>
          (M.filter fun e => e.2 = true).card) hd
        simp [Multiset.filter_singleton] at hm
      · obtain ⟨h1, h2, h3⟩ := mem_oddParts.1 hq
        obtain ⟨h1', h2', h3'⟩ := mem_oddParts.1 hq'
        simp only [f] at hd
        rw [data_exchAct (by omega) h1 h2 (by simp),
          data_exchAct (by omega) h1' h2' (by simp)] at hd
        have hm := congrArg (fun M : Multiset (ℕ × Bool) =>
          (M.filter fun e => e.2 = true).map Prod.fst) hd
        simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton,
          Bool.false_eq_true, Bool.true_xor, Bool.not_false, ite_true, ite_false] at hm
        have := eq_of_pair_eq_pair (a := x + y) (b := n - y) (c := x' + y') (d := n - y')
          (by omega) (by omega) hm
        have hy : y = y' := by omega
        have hx : x = x' := by omega
        subst hx hy
        rfl
    · rintro ⟨a, ha⟩
      obtain ⟨α, rfl⟩ : ∃ α, actionOf α = a := ⟨a.out, DoubleCoset.out_eq' a⟩
      rw [cutCount_actionOf] at ha
      obtain ⟨s, x, y, fx, fy, h, hx, hy, hxy, hf, hq⟩ := (card_cuts_eq_three_iff α).1 ha
      have e : actionOf α = exchAct x y fx fy :=
        ((actionOf_eq_of_genome_eq hq).trans (actionOf_segPerm s h)).trans (exchAct_eq hxy).symm
      cases fx <;> cases fy
      · obtain ⟨⟨a, b⟩, hq, hq'⟩ := exists_pureParts hxy hx hy
        exact ⟨.inl ⟨(a, b), hq⟩, Subtype.ext (hq'.symm.trans e.symm)⟩
      · obtain ⟨⟨a, b⟩, hq, hq'⟩ := exists_oddParts (n := n) (v := y) (u := x) (by omega) hy hx
        exact ⟨.inr ⟨(a, b), hq⟩, Subtype.ext (hq'.symm.trans ((exchAct_flip hxy hx hy).symm.trans
          e.symm))⟩
      · obtain ⟨⟨a, b⟩, hq, hq'⟩ := exists_oddParts hxy hx hy
        exact ⟨.inr ⟨(a, b), hq⟩, Subtype.ext (hq'.symm.trans e.symm)⟩
      · exact absurd ⟨rfl, rfl⟩ hf
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_coe]

/-! ### The closed form -/

omit [NeZero n] in
private lemma card_oddParts_succ (k : ℕ) : (oddParts (k + 1)).card = (oddParts k).card + k / 2 := by
  classical
  have hsplit : oddParts (k + 1) =
      oddParts k ∪ (Finset.Icc 1 (k / 2)).image fun u => (k + 1 - 2 * u, u) := by
    ext ⟨v, u⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
    rw [mem_oddParts, mem_oddParts]
    constructor
    · intro h
      by_cases h' : u ≤ k - v - u
      · exact Or.inl ⟨h.1, h.2.1, h'⟩
      · exact Or.inr ⟨u, ⟨h.2.1, by omega⟩, by omega, rfl⟩
    · rintro (h | ⟨w, ⟨hw1, hw2⟩, rfl, rfl⟩)
      · exact ⟨h.1, h.2.1, by omega⟩
      · exact ⟨by omega, hw1, by omega⟩
  have hdisj :
      Disjoint (oddParts k) ((Finset.Icc 1 (k / 2)).image fun u => (k + 1 - 2 * u, u)) := by
    rw [Finset.disjoint_left]
    rintro ⟨v, u⟩ h h'
    rw [mem_oddParts] at h
    simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq] at h'
    obtain ⟨w, ⟨hw1, hw2⟩, rfl, rfl⟩ := h'
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
    (fun a b hab => (Prod.mk.inj hab).2), Nat.card_Icc, Nat.add_sub_cancel]

omit [NeZero n] in
private lemma card_pureParts_add_three (k : ℕ) :
    (pureParts (k + 3)).card = (pureParts k).card + (k + 2) / 2 := by
  classical
  have hsplit : pureParts (k + 3) =
      (pureParts k).image (fun q => (q.1 + 1, q.2 + 1)) ∪
        (Finset.Icc 1 ((k + 2) / 2)).image fun y => (1, y) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, Prod.exists]
    rw [mem_pureParts]
    constructor
    · intro h
      by_cases hx : x = 1
      · exact Or.inr ⟨y, ⟨by omega, by omega⟩, hx.symm, rfl⟩
      · exact Or.inl ⟨x - 1, y - 1, mem_pureParts.2 ⟨by omega, by omega, by omega⟩, by omega,
          by omega⟩
    · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨w, ⟨hw1, hw2⟩, rfl, rfl⟩)
      · rw [mem_pureParts] at hab
        exact ⟨by omega, by omega, by omega⟩
      · exact ⟨by omega, hw1, by omega⟩
  have hdisj : Disjoint ((pureParts k).image (fun q => (q.1 + 1, q.2 + 1)))
      ((Finset.Icc 1 ((k + 2) / 2)).image fun y => (1, y)) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h h'
    simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq, Prod.exists] at h h'
    obtain ⟨a, b, hab, rfl, rfl⟩ := h
    obtain ⟨w, -, hw, -⟩ := h'
    rw [mem_pureParts] at hab
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b hab => by
      simp only [Prod.mk.injEq] at hab; exact Prod.ext (by omega) (by omega)),
    Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), Nat.card_Icc,
    Nat.add_sub_cancel]

omit [NeZero n] in
private lemma card_parts_add (n : ℕ) :
    (pureParts n).card + (oddParts n).card + n / 2 = n ^ 2 / 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 6 with hn | hn
    · interval_cases n <;> decide
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have h := ih m (by omega)
      have p6 : (pureParts (m + 6)).card = (pureParts m).card + (m + 2) / 2 + (m + 5) / 2 := by
        rw [card_pureParts_add_three (m + 3), card_pureParts_add_three m]
      have o6 : (oddParts (m + 6)).card = (oddParts m).card + m / 2 + (m + 1) / 2 + (m + 2) / 2 +
          (m + 3) / 2 + (m + 4) / 2 + (m + 5) / 2 := by
        simp only [card_oddParts_succ, show m + 6 = m + 5 + 1 by rfl,
          show m + 5 = m + 4 + 1 by rfl, show m + 4 = m + 3 + 1 by rfl,
          show m + 3 = m + 2 + 1 by rfl, show m + 2 = m + 1 + 1 by rfl]
      have sq : (m + 6) ^ 2 = m ^ 2 + 12 * m + 36 := by ring
      rw [p6, o6, sq]
      omega

/-! ### The symmetrizer of the dihedral subgroup -/

/-- **Symmetrizer of the dihedral subgroup of a circular genome.** The element
`(2n)⁻¹ ∑_g dihedralHom n g` of the group algebra `ℂ[Hₙ]` (Mathlib's `MonoidAlgebra ℂ Hₙ`), the
sum running over Mathlib's `DihedralGroup n`, whose image under `dihedralHom n` is `𝒟ₙ`.

Source: J. Stevenson, V. Terauds and J. Sumner, "Rearrangement Events on Circular Genomes",
*Bull. Math. Biol.* 85 (2023), 107, Section 2.2 (the symmetry element `z`). -/
noncomputable def symmetrizer (n : ℕ) [NeZero n] : MonoidAlgebra ℂ (hyperoctahedral n) :=
  ∑ g : DihedralGroup n, MonoidAlgebra.single (dihedralHom n g) ((2 * n : ℂ)⁻¹)

-- `z d = z` and `d z = z` for `d ∈ 𝒟ₙ`.
lemma symmetrizer_mul_of {d : hyperoctahedral n} (hd : d ∈ dihedral n) :
    symmetrizer n * MonoidAlgebra.of ℂ _ d = symmetrizer n := by
  obtain ⟨h, rfl⟩ := hd
  rw [symmetrizer, Finset.sum_mul, MonoidAlgebra.of_apply]
  simp_rw [MonoidAlgebra.single_mul_single, mul_one, ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl

lemma of_mul_symmetrizer {d : hyperoctahedral n} (hd : d ∈ dihedral n) :
    MonoidAlgebra.of ℂ _ d * symmetrizer n = symmetrizer n := by
  obtain ⟨h, rfl⟩ := hd
  rw [symmetrizer, Finset.mul_sum, MonoidAlgebra.of_apply]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul, ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => rfl

private lemma coeff_symmetrizer_mul_mul (γ g : hyperoctahedral n) :
    (symmetrizer n * MonoidAlgebra.of ℂ _ γ * symmetrizer n).coeff g =
      ∑ a : DihedralGroup n, ∑ b : DihedralGroup n,
        if dihedralHom n a * γ * dihedralHom n b = g then (2 * n : ℂ)⁻¹ * (2 * n : ℂ)⁻¹ else 0 := by
  classical
  simp only [symmetrizer, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.of_apply,
    MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    MonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact Finset.sum_comm

-- `z α z = z β z` exactly when `α` and `β` have the same action.
theorem symmetrizer_mul_mul_eq_iff (α β : hyperoctahedral n) :
    symmetrizer n * MonoidAlgebra.of ℂ _ α * symmetrizer n =
        symmetrizer n * MonoidAlgebra.of ℂ _ β * symmetrizer n ↔ actionOf α = actionOf β := by
  classical
  constructor
  · intro h
    have hc : (2 * n : ℂ)⁻¹ * (2 * n : ℂ)⁻¹ ≠ 0 := by
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
      simp [this]
    have hl := coeff_symmetrizer_mul_mul α α
    have hr := coeff_symmetrizer_mul_mul β α
    rw [h, hr] at hl
    by_contra hne
    have h0 : ∀ a b : DihedralGroup n, dihedralHom n a * β * dihedralHom n b ≠ α := by
      intro a b hab
      exact hne (by rw [← hab]; exact actionOf_mul_mul ⟨a, rfl⟩ ⟨b, rfl⟩)
    simp only [h0, ite_false, Finset.sum_const_zero] at hl
    have hpos : ∑ a : DihedralGroup n, ∑ b : DihedralGroup n,
        (if dihedralHom n a * α * dihedralHom n b = α then
          (2 * n : ℂ)⁻¹ * (2 * n : ℂ)⁻¹ else 0) =
        (2 * n : ℂ)⁻¹ * (2 * n : ℂ)⁻¹ *
          ((Finset.univ.filter fun ab : DihedralGroup n × DihedralGroup n =>
            dihedralHom n ab.1 * α * dihedralHom n ab.2 = α).card : ℂ) := by
      rw [← Finset.sum_product' (f := fun a b => if dihedralHom n a * α * dihedralHom n b = α then
        (2 * n : ℂ)⁻¹ * (2 * n : ℂ)⁻¹ else 0), Finset.univ_product_univ, Finset.card_filter,
        Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => ?_
      split_ifs <;> simp
    have hmem : ((1 : DihedralGroup n), (1 : DihedralGroup n)) ∈
        Finset.univ.filter fun ab : DihedralGroup n × DihedralGroup n =>
          dihedralHom n ab.1 * α * dihedralHom n ab.2 = α := by
      simp
    rw [hpos] at hl
    exact mul_ne_zero hc (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hmem)) hl.symm
  · intro h
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := DoubleCoset.eq.1 h
    calc symmetrizer n * MonoidAlgebra.of ℂ _ α * symmetrizer n
        = (symmetrizer n * MonoidAlgebra.of ℂ _ d₁) * MonoidAlgebra.of ℂ _ α *
            (MonoidAlgebra.of ℂ _ d₂ * symmetrizer n) := by
          rw [symmetrizer_mul_of hd₁, of_mul_symmetrizer hd₂]
      _ = symmetrizer n * MonoidAlgebra.of ℂ _ (d₁ * α * d₂) * symmetrizer n := by
          simp only [map_mul, mul_assoc]

/-! ### The statement -/

/-- **Distinct inversion and transposition actions on a circular genome.** For `n ≥ 1` regions,
with `Hₙ` the signed permutations, `𝒟ₙ` the rotations and flips, the action of `α ∈ Hₙ` its double
coset `𝒟ₙ α 𝒟ₙ` (`RearrangementAction n`, Mathlib's `DoubleCoset.Quotient`) and
`z = (2n)⁻¹ ∑_g dihedralHom n g` in `ℂ[Hₙ]` over Mathlib's `DihedralGroup n` (`symmetrizer n`;
`dihedralHom n` is one-to-one onto `𝒟ₙ` by `dihedralHom_injective`, so `z = (2n)⁻¹ ∑_{d ∈ 𝒟ₙ} d`):

* `z α z = z β z` if and only if `α` and `β` have the same action;
* if `z α z = z β z`, then the cut set of `β` is the image of that of `α` under a rotation
  `i ↦ i + c` or a flip `i ↦ c - i` of the junctions; so the number of cuts is a function of the
  action, `RearrangementAction.cutCount`, which sends the action of `α` to `|cuts α|`;
* the action of `α` applies `2` cuts exactly when `α` is a signed inversion, and `3` cuts exactly
  when `α` is a signed transposition;
* the number of actions applying exactly `2` cuts is `n / 2`, and the number applying exactly `3`
  cuts is `n ^ 2 / 3 - n / 2`, where `/` is the division of natural numbers rounding down, so
  these are `⌊n/2⌋` and `⌊n²/3⌋ - ⌊n/2⌋`; the subtraction does not truncate, as
  `n / 2 ≤ n ^ 2 / 3`.

Source: J. Stevenson, V. Terauds and J. Sumner, "Rearrangement Events on Circular Genomes",
*Bull. Math. Biol.* 85 (2023), 107, Section 2.2 and Section 4: Propositions 4.5, 4.8 and 4.11. -/
theorem distinct_inversion_transposition_actions :
    (∀ α β : hyperoctahedral n,
      symmetrizer n * MonoidAlgebra.of ℂ _ α * symmetrizer n =
          symmetrizer n * MonoidAlgebra.of ℂ _ β * symmetrizer n ↔
        DoubleCoset.mk (dihedral n) (dihedral n) α = DoubleCoset.mk (dihedral n) (dihedral n) β) ∧
    (∀ α β : hyperoctahedral n,
      symmetrizer n * MonoidAlgebra.of ℂ _ α * symmetrizer n =
          symmetrizer n * MonoidAlgebra.of ℂ _ β * symmetrizer n →
        ∃ c : ZMod n, cuts β.1 = (cuts α.1).image (· + c) ∨ cuts β.1 = (cuts α.1).image (c - ·)) ∧
    (∀ α : hyperoctahedral n,
      RearrangementAction.cutCount (DoubleCoset.mk (dihedral n) (dihedral n) α) = (cuts α.1).card) ∧
    (∀ α : hyperoctahedral n,
      RearrangementAction.cutCount (DoubleCoset.mk (dihedral n) (dihedral n) α) = 2 ↔
        IsSignedInversion α) ∧
    (∀ α : hyperoctahedral n,
      RearrangementAction.cutCount (DoubleCoset.mk (dihedral n) (dihedral n) α) = 3 ↔
        IsSignedTransposition α) ∧
    Nat.card {a : RearrangementAction n // a.cutCount = 2} = n / 2 ∧
    n / 2 ≤ n ^ 2 / 3 ∧
    Nat.card {a : RearrangementAction n // a.cutCount = 3} = n ^ 2 / 3 - n / 2 := by
  have hk := number_of_kCut_rearrangements (n := n)
  refine ⟨symmetrizer_mul_mul_eq_iff, fun α β h => ?_, cutCount_actionOf, fun α => hk.2.2.2.2.1 α,
    fun α => hk.2.2.2.2.2.1 α, card_cutCount_eq_two, ?_,
    by rw [card_cutCount_eq_three_aux, ← card_parts_add n, Nat.add_sub_cancel]⟩
  · obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ :=
      DoubleCoset.eq.1 ((symmetrizer_mul_mul_eq_iff α β).1 h)
    exact cuts_mul_mul hd₁ hd₂
  · rw [← card_parts_add n]
    omega

end Domains.Biology.ComputationalBiology.CircularRearrangementActions
