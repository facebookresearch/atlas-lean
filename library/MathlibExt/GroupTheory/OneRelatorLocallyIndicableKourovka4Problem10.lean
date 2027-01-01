/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Submonoid.Support
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Zorn
import Mathlib.Tactic.Group

/-!
# Torsion-free one-relator groups are locally indicable (Kourovka Notebook Problem 4.10)

`torsionFreeOneRelatorLocallyIndicable_holds` is Brodskiĭ's theorem: the quotient of a free group of
finite rank by the normal closure of one element is locally indicable as soon as it is torsion-free.

The file works with finite graphs whose edges are labelled by the generators. Its main intermediate
statements are:

* `exists_isStacking`: the positions of a cyclically reduced word that generates its own
  centralizer can be ordered linearly in a way that is compatible with the letters of the word;
* `card_verts_add_card_closedPath_le`: if a nonempty cyclic word has a stacking and the closed paths
  that read it cross every edge of a finite graph at least twice, then the graph has at least as
  many edges as it has vertices and such paths together;
* `isCoboundary_of_rational`: for a nonempty cyclic word with a stacking, if every rational cocycle
  on a finite graph is a coboundary, then so is every cocycle with values in a group.

## References

* L. Louder and H. Wilton, *Stackings and the W-cycles conjecture*, Canad. Math. Bull. 60 (2017),
  604-612 (not read; unverified): the idea of a stacking, used to count the edges of a graph.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorLocallyIndicableKourovka4Problem10Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 4.10 (G. Baumslag) (not read;
unverified). UnsolvedMath record UM-00700221 (`KOU-4.10`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

One-relator groups `⟨x₁, …, xₙ | r⟩ = F_n / ⟨⟨r⟩⟩` have finitely many generators here, a map onto
`ℤ` is a surjective homomorphism to `Multiplicative ℤ`, and torsion-free is written
`∀ g, g ≠ 1 → ¬ IsOfFinOrder g`.
-/

/-- A group $G$ is locally indicable if every nontrivial finitely generated subgroup of $G$ admits
a surjective homomorphism onto $\mathbb{Z}$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 4.10 (G. Baumslag) (not read;
unverified). -/
def IsLocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ → ∃ f : H →* Multiplicative ℤ, Function.Surjective f

/-- Kourovka 4.10 (G. Baumslag): every torsion-free one-relator group
`⟨x₁, …, xₙ | r⟩ = F_n / ⟨⟨r⟩⟩` is locally indicable. -/
def torsionFreeOneRelatorLocallyIndicable : Prop :=
  ∀ (n : ℕ) (r : FreeGroup (Fin n)),
    (∀ g : FreeGroup (Fin n) ⧸ Subgroup.normalClosure {r}, g ≠ 1 → ¬ IsOfFinOrder g) →
    IsLocallyIndicable (FreeGroup (Fin n) ⧸ Subgroup.normalClosure {r})

/-! ### A left-invariant preorder with a given cyclic subgroup as its class of `1` -/

/-- An element of a free group that is not central is killed by a homomorphism to `ℤ` that takes a
negative value. -/
private theorem exists_character {H : Type*} [Group H] [IsFreeGroup H] (w : H)
    (h : ¬ ∀ y : H, Commute y w) :
    ∃ χ : H →* Multiplicative ℤ, χ w = 1 ∧ ∃ y, (χ y).toAdd < 0 := by
  classical
  have hn : Nontrivial (IsFreeGroup.Generators H) := by
    by_contra hs
    rw [not_nontrivial_iff_subsingleton] at hs
    have hc := FreeGroup.center_eq_top_of_subsingleton (α := IsFreeGroup.Generators H)
    refine h fun y ↦ (IsFreeGroup.toFreeGroup H).injective ?_
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp (hc ▸ Subgroup.mem_top _) _
  obtain ⟨a, b, hab⟩ := hn
  let χ (c : IsFreeGroup.Generators H) : H →* Multiplicative ℤ :=
    IsFreeGroup.lift fun i ↦ .ofAdd (if i = c then 1 else 0)
  have hχ (c i : IsFreeGroup.Generators H) :
      χ c (IsFreeGroup.of i) = .ofAdd (if i = c then 1 else 0) := IsFreeGroup.lift_of _ _
  set m : ℤ := (χ a w).toAdd with hm
  set n : ℤ := (χ b w).toAdd with hn
  by_cases h0 : m = 0
  · exact ⟨(χ a)⁻¹, by simpa [hm] using h0, IsFreeGroup.of a, by simp [hχ]⟩
  have hv (y : H) :
      ((χ a ^ n * (χ b ^ m)⁻¹) y).toAdd = n * (χ a y).toAdd - m * (χ b y).toAdd := by
    simp [sub_eq_add_neg, toAdd_zpow]
  refine ⟨χ a ^ n * (χ b ^ m)⁻¹, Multiplicative.toAdd.injective ?_, ?_⟩
  · rw [hv, toAdd_one, ← hm, ← hn, mul_comm, sub_self]
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · refine ⟨(IsFreeGroup.of b)⁻¹, ?_⟩
    rw [map_inv, toAdd_inv, hv, hχ, hχ]
    simpa [hab.symm] using hneg
  · refine ⟨IsFreeGroup.of b, ?_⟩
    rw [hv, hχ, hχ]
    simpa [hab.symm] using hpos

/-- If `w` generates its own centralizer in a free group, then `zpowers w` is the class of `1` of a
total preorder that is invariant under left multiplication. The preorder is given by the submonoid
`M` of the elements that are at least `1`. -/
private theorem exists_isMulSpanning_mulSupport_eq {F : Type*} [Group F] [IsFreeGroup F] (w : F)
    (hw : ∀ y, Commute y w → y ∈ Subgroup.zpowers w) :
    ∃ M : Submonoid F, M.IsMulSpanning ∧ M.mulSupport = Subgroup.zpowers w := by
  obtain ⟨M, ⟨hs, hwM⟩, hmin⟩ :=
    zorn_ge₀ {M : Submonoid F | M.IsMulSpanning ∧ w ∈ M.mulSupport} (by
      intro c hc hchain
      refine ⟨sInf c, ⟨fun x ↦ ?_, ?_⟩, fun N hN ↦ sInf_le hN⟩
      · by_contra hx
        simp only [Submonoid.mem_sInf, not_or, not_forall] at hx
        obtain ⟨⟨N, hN, hxN⟩, K, hK, hxK⟩ := hx
        rcases hchain.total hN hK with h | h
        · exact hxN (h (((hc hK).1 x).resolve_right hxK))
        · exact hxK (h (((hc hN).1 x).resolve_left hxN))
      · simp only [Submonoid.mem_mulSupport, Submonoid.mem_sInf]
        exact ⟨fun N hN ↦ (hc hN).2.1, fun N hN ↦ (hc hN).2.2⟩)
  refine ⟨M, hs, le_antisymm (fun y hy ↦ ?_) (Subgroup.zpowers_le.mpr hwM)⟩
  by_contra hyw
  -- Otherwise a character of the class of `1` refines the preorder.
  obtain ⟨χ, hχw, z, hz⟩ := exists_character (H := M.mulSupport) ⟨w, hwM⟩ fun h ↦
    hyw (hw y (congrArg Subtype.val (h ⟨y, hy⟩)))
  have hinv {x : F} (h : x ∈ M.mulSupport) (h' : x⁻¹ ∈ M.mulSupport) :
      (χ ⟨x⁻¹, h'⟩).toAdd = -(χ ⟨x, h⟩).toAdd := by
    rw [← toAdd_inv, ← map_inv]
    rfl
  let N : Submonoid F :=
    { carrier := {x | x ∈ M ∧ ∀ h : x ∈ M.mulSupport, 0 ≤ (χ ⟨x, h⟩).toAdd}
      one_mem' := ⟨M.one_mem, fun h ↦ (congrArg Multiplicative.toAdd (map_one χ)).ge⟩
      mul_mem' := by
        rintro x y ⟨hx, hxp⟩ ⟨hy, hyp⟩
        refine ⟨M.mul_mem hx hy, fun h ↦ ?_⟩
        have hxi : x⁻¹ ∈ M := by simpa [mul_assoc] using M.mul_mem hy h.2
        have hyi : y⁻¹ ∈ M := by simpa [← mul_assoc] using M.mul_mem h.2 hx
        have := add_nonneg (hxp ⟨hx, hxi⟩) (hyp ⟨hy, hyi⟩)
        rwa [← toAdd_mul, ← map_mul] at this }
  have hN : N.IsMulSpanning := by
    intro x
    by_cases h : x ∈ M.mulSupport
    · rcases le_total 0 (χ ⟨x, h⟩).toAdd with hpos | hneg
      · exact .inl ⟨h.1, fun _ ↦ hpos⟩
      · exact .inr ⟨h.2, fun h' ↦ (hinv h h').symm ▸ neg_nonneg.mpr hneg⟩
    · rcases hs x with hx | hx
      · exact .inl ⟨hx, fun hx' ↦ (h hx').elim⟩
      · exact .inr ⟨hx, fun hx' ↦ (h (by simpa using M.mulSupport.inv_mem hx')).elim⟩
  have hwN : w ∈ N.mulSupport :=
    ⟨⟨hwM.1, fun h ↦ (congrArg Multiplicative.toAdd hχw).ge⟩, hwM.2, fun h ↦ by
      rw [hinv hwM h, hχw, toAdd_one, neg_zero]⟩
  exact absurd hz (not_lt_of_ge (((hmin ⟨hN, hwN⟩ fun x hx ↦ hx.1) z.2.1).2 z.2))

/-! ### Cyclic words

A cyclic word is a map `a : Fin n → α × Bool`, read as in `FreeGroup.mk`. The letter at position
`i` leads from position `finRotate n i` to position `i`. -/

universe u

variable {α : Type u} {n : ℕ}

private theorem finRotate_val (i : Fin n) :
    (finRotate n i : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    simp only [Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]

/-- A nonempty set of positions closed under rotation contains every position. -/
private theorem mem_of_finRotate_mem {A : Set (Fin n)} (hA : A.Nonempty)
    (h : ∀ i ∈ A, finRotate n i ∈ A) (i : Fin n) : i ∈ A := by
  have step (i : Fin n) (hi : i ∈ A) (m : ℕ) (him : (i : ℕ) ≤ m) :
      ∀ hm : m < n, (⟨m, hm⟩ : Fin n) ∈ A := by
    induction m, him using Nat.le_induction with
    | base => exact fun _ ↦ hi
    | succ m him ih =>
      intro hm
      convert h _ (ih (by omega)) using 1
      ext
      rw [finRotate_val, ite_eq_right hm.ne]
  obtain ⟨j, hj⟩ := hA
  have h0 : (⟨0, j.pos⟩ : Fin n) ∈ A := by
    convert h _ (step j hj (n - 1) (Nat.le_sub_one_of_lt j.2) (Nat.sub_lt j.pos one_pos)) using 1
    ext
    rw [finRotate_val, ite_eq_left (Nat.sub_add_cancel j.pos)]
  exact step _ h0 i (Nat.zero_le _) i.2

variable (a : Fin n → α × Bool)

/-- The position at the start of the edge crossed at `i`, for edges directed by the generators. -/
private def src (i : Fin n) : Fin n := if (a i).2 then finRotate n i else i

/-- The position at the end of the edge crossed at `i`, for edges directed by the generators. -/
private def tgt (i : Fin n) : Fin n := if (a i).2 then i else finRotate n i

private theorem src_tgt (i : Fin n) :
    src a i = i ∧ tgt a i = finRotate n i ∨ src a i = finRotate n i ∧ tgt a i = i := by
  unfold src tgt
  split_ifs <;> simp

/-- The map `p` to a set with an action follows the letters of the cyclic word `a`. -/
private def Reads {X : Type*} [MulAction (FreeGroup α) X] (p : Fin n → X) : Prop :=
  ∀ i, p (tgt a i) = FreeGroup.of (a i).1 • p (src a i)

/-- A *stacking* of a cyclic word gives its positions different heights so that crossing an edge
preserves the order of the heights. Two edges of the word with the same generator must also have
different starts and different ends, as in a cyclically reduced word. -/
private structure IsStacking {Λ : Type*} [LinearOrder Λ] (h : Fin n → Λ) : Prop where
  injective : Function.Injective h
  le_iff_le {i j : Fin n} : (a i).1 = (a j).1 →
    (h (src a i) ≤ h (src a j) ↔ h (tgt a i) ≤ h (tgt a j))
  src_inj {i j : Fin n} : (a i).1 = (a j).1 → src a i = src a j → i = j
  tgt_inj {i j : Fin n} : (a i).1 = (a j).1 → tgt a i = tgt a j → i = j

variable {a}

/-- A map that follows a cyclic word is determined by its value at one position. -/
private theorem Reads.eq_of_apply_eq {X : Type*} [MulAction (FreeGroup α) X] {p p' : Fin n → X}
    (hp : Reads a p) (hp' : Reads a p') {j : Fin n} (h : p j = p' j) : p = p' := by
  refine funext (mem_of_finRotate_mem (A := {i | p i = p' i}) ⟨j, h⟩ fun i (hi : p i = p' i) ↦ ?_)
  change p _ = p' _
  have h₁ := hp i
  have h₂ := hp' i
  rcases src_tgt a i with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] at h₁ h₂
  · rw [h₁, h₂, hi]
  · exact MulAction.injective _ (h₁.symm.trans (hi.trans h₂))

/-- A function on the positions that takes equal values at the ends of all edges but one is
constant. -/
private theorem eq_of_forall_ne {T : Type*} (g : Fin n → T) (k : Fin n)
    (h : ∀ i ≠ k, g (tgt a i) = g (src a i)) (i j : Fin n) : g i = g j := by
  have key : ∀ i, g i = g (finRotate n k) := by
    refine mem_of_finRotate_mem (A := {i | g i = g (finRotate n k)}) ⟨_, rfl⟩
      fun i (hi : g i = _) ↦ ?_
    change g _ = _
    by_cases hk : i = k
    · rw [hk]
    · have := h i hk
      rcases src_tgt a i with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rw [hs, ht] at this
      · rw [this, hi]
      · rw [← this, hi]
  rw [key i, key j]

/-- Rational labels on the edges of a cycle whose signed sum is zero are the differences of a
function on the positions. -/
private theorem exists_eq_add_of_sum_eq_zero (d : Fin n → ℚ)
    (hd : ∑ i, (if (a i).2 then -d i else d i) = 0) :
    ∃ q : Fin n → ℚ, ∀ i, q (tgt a i) = q (src a i) + d i := by
  let d' (i : Fin n) : ℚ := if (a i).2 then -d i else d i
  suffices h : ∀ i, ∑ j ∈ Finset.Iio (finRotate n i), d' j = ∑ j ∈ Finset.Iio i, d' j + d' i by
    refine ⟨fun i ↦ ∑ j ∈ Finset.Iio i, d' j, fun i ↦ ?_⟩
    have hi := h i
    simp only [d'] at hi
    unfold src tgt
    split_ifs at hi ⊢ <;> linarith
  intro i
  have hi : ∑ j ∈ Finset.Iio i, d' j + d' i = ∑ j ∈ Finset.Iic i, d' j := by
    rw [← Finset.insert_Iio, Finset.sum_insert (by simp), add_comm]
  have hv := finRotate_val i
  rw [hi]
  by_cases h : (i : ℕ) + 1 = n
  · rw [ite_eq_left h] at hv
    have h₁ : Finset.Iio (finRotate n i) = ∅ := by
      ext j
      simp only [Finset.mem_Iio, Fin.lt_def, hv, Nat.not_lt_zero, Finset.notMem_empty]
    have h₂ : Finset.Iic i = Finset.univ := by
      ext j
      simp only [Finset.mem_Iic, Fin.le_def, Finset.mem_univ, iff_true]
      omega
    rw [h₁, h₂, Finset.sum_empty, hd]
  · rw [ite_eq_right h] at hv
    congr 1
    ext j
    simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, hv]
    omega

/-- Rational labels on all edges of a cycle but one are the differences of a function on the
positions. -/
private theorem exists_eq_add_of_ne (d : Fin n → ℚ) (k : Fin n) :
    ∃ q : Fin n → ℚ, ∀ i ≠ k, q (tgt a i) = q (src a i) + d i := by
  classical
  let s (i : Fin n) : ℚ := if (a i).2 then -1 else 1
  have hs (i : Fin n) (x : ℚ) : (if (a i).2 then -x else x) = s i * x := by
    simp only [s]
    split_ifs <;> simp
  have hss (i : Fin n) : s i * s i = 1 := by
    simp only [s]
    split_ifs <;> simp
  obtain ⟨q, hq⟩ := exists_eq_add_of_sum_eq_zero (a := a)
    (fun i ↦ d i - if i = k then s k * ∑ j, s j * d j else 0) (by
      simp only [hs, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, ← mul_assoc, hss, one_mul, sub_self])
  exact ⟨q, fun i hi ↦ by rw [hq i, ite_eq_right hi, sub_zero]⟩

/-! ### Labellings of a finite graph

When the free group acts on `V`, a finite set `E` of pairs `(v, x)` is a directed graph: the edge
`(v, x)` leads from `v` to `FreeGroup.of x • v`. -/

variable {V : Type*} [MulAction (FreeGroup α) V] {E : Finset (V × α)}

variable (a) in
/-- The edge that the path `p` crosses at position `i`. -/
private def edge (p : Fin n → V) (i : Fin n) : V × α := (p (src a i), (a i).1)

variable (a E) in
/-- The closed paths in the graph `E` that read the cyclic word `a`. -/
private abbrev ClosedPath : Type _ := {p : Fin n → V // Reads a p ∧ ∀ i, edge a p i ∈ E}

variable (a E) in
/-- A labelling of the edges is a *cocycle* if along every closed path that reads `a` it comes from
a labelling of the positions. -/
private def IsCocycle {A : Type*} [Group A] (c : V × α → A) : Prop :=
  ∀ p : ClosedPath a E, ∃ q : Fin n → A, ∀ i, q (tgt a i) = q (src a i) * c (edge a p.1 i)

variable (E) in
/-- A labelling of the edges is a *coboundary* if it comes from a labelling of the vertices. -/
private def IsCoboundary {A : Type*} [Group A] (c : V × α → A) : Prop :=
  ∃ f : V → A, ∀ e ∈ E, f (FreeGroup.of e.2 • e.1) = f e.1 * c e

private theorem ClosedPath.apply_tgt_eq {p p' : ClosedPath a E} {i i' : Fin n}
    (h : edge a p.1 i = edge a p'.1 i') : p.1 (tgt a i) = p'.1 (tgt a i') := by
  rw [p.2.1, p'.2.1, show p.1 (src a i) = p'.1 (src a i') from congrArg Prod.fst h,
    show (a i).1 = (a i').1 from congrArg Prod.snd h]

open scoped Classical in
variable (E) in
/-- The vertices of the graph `E`. -/
private noncomputable def verts : Finset V :=
  E.image Prod.fst ∪ E.image fun e ↦ FreeGroup.of e.2 • e.1

private theorem fst_mem_verts {e : V × α} (he : e ∈ E) : e.1 ∈ verts E := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)

private theorem smul_mem_verts {e : V × α} (he : e ∈ E) : FreeGroup.of e.2 • e.1 ∈ verts E := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun e ↦ FreeGroup.of e.2 • e.1) he)

private theorem ClosedPath.apply_mem_verts (p : ClosedPath a E) (i : Fin n) : p.1 i ∈ verts E := by
  have h₁ := fst_mem_verts (p.2.2 i)
  have h₂ := smul_mem_verts (p.2.2 i)
  rw [edge, ← p.2.1 i] at h₂
  rcases src_tgt a i with ⟨hs, -⟩ | ⟨-, ht⟩
  · rwa [edge, hs] at h₁
  · rwa [ht] at h₂

private instance instFiniteClosedPath : Finite (ClosedPath a E) := by
  refine Finite.of_injective (β := Fin n → verts E)
    (fun p i ↦ ⟨p.1 i, p.apply_mem_verts i⟩) fun p p' h ↦ ?_
  exact Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))

/-- If a nonempty cyclic word has a stacking and the closed paths that read it cross every edge of
a finite graph at least twice, then the graph has at least as many edges as it has vertices and
such closed paths together. -/
private theorem card_verts_add_card_closedPath_le {Λ : Type*} [LinearOrder Λ] {h : Fin n → Λ}
    (hh : IsStacking a h) (hn : 0 < n)
    (h2 : ∀ e ∈ E, ∃ x y : ClosedPath a E × Fin n,
      edge a x.1.1 x.2 = e ∧ edge a y.1.1 y.2 = e ∧ x ≠ y) :
    (verts E).card + Nat.card (ClosedPath a E) ≤ E.card := by
  classical
  have := Fintype.ofFinite (ClosedPath a E)
  have : NeZero n := ⟨hn.ne'⟩
  -- A closed path is highest at a position if no closed path is higher over the same vertex.
  let top (x : ClosedPath a E × Fin n) : Prop :=
    ∀ y : ClosedPath a E × Fin n, y.1.1 y.2 = x.1.1 x.2 → h y.2 ≤ h x.2
  -- Among the crossings of an edge, at most one has an end where its closed path is highest.
  have hle {x y : ClosedPath a E × Fin n} (hx : top (x.1, src a x.2) ∨ top (x.1, tgt a x.2))
      (he : edge a y.1.1 y.2 = edge a x.1.1 x.2) : h (src a y.2) ≤ h (src a x.2) := by
    rcases hx with hx | hx
    · exact hx (y.1, src a y.2) (congrArg Prod.fst he)
    · exact (hh.le_iff_le (congrArg Prod.snd he)).mpr
        (hx (y.1, tgt a y.2) (ClosedPath.apply_tgt_eq he))
  have hinj {x y : ClosedPath a E × Fin n} (hx : top (x.1, src a x.2) ∨ top (x.1, tgt a x.2))
      (hy : top (y.1, src a y.2) ∨ top (y.1, tgt a y.2))
      (he : edge a x.1.1 x.2 = edge a y.1.1 y.2) : x = y := by
    have hs := hh.injective (le_antisymm (hle hy he) (hle hx he.symm))
    refine Prod.ext (Subtype.ext (x.1.2.1.eq_of_apply_eq y.1.2.1 (j := src a x.2) ?_))
      (hh.src_inj (congrArg Prod.snd he) hs)
    exact (congrArg Prod.fst he).trans (congrArg y.1.1 hs.symm)
  have hself {p : ClosedPath a E} {i : Fin n} (hp : top (p, i)) :
      top (p, src a i) ∨ top (p, tgt a i) := by
    rcases src_tgt a i with ⟨hs, -⟩ | ⟨-, ht⟩
    · exact .inl (by rwa [hs])
    · exact .inr (by rwa [ht])
  have hnext {p : ClosedPath a E} {i : Fin n} (hp : top (p, finRotate n i)) :
      top (p, src a i) ∨ top (p, tgt a i) := by
    rcases src_tgt a i with ⟨-, ht⟩ | ⟨hs, -⟩
    · exact .inr (by rwa [ht])
    · exact .inl (by rwa [hs])
  -- Over every vertex some closed path is highest.
  have hv (v : verts E) : ∃ x : ClosedPath a E × Fin n, top x ∧ x.1.1 x.2 = v := by
    have hne : ∃ x : ClosedPath a E × Fin n, x.1.1 x.2 = v := by
      rcases Finset.mem_union.mp v.2 with hv | hv <;>
        obtain ⟨e, he, hev⟩ := Finset.mem_image.mp hv <;> obtain ⟨x, -, hx, -⟩ := h2 e he
      · exact ⟨(x.1, src a x.2), (congrArg Prod.fst hx).trans hev⟩
      · refine ⟨(x.1, tgt a x.2), (x.1.2.1 _).trans ?_⟩
        rw [← hev, ← hx]
        rfl
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image
      (Finset.univ.filter fun x : ClosedPath a E × Fin n ↦ x.1.1 x.2 = v) (fun x ↦ h x.2)
      ⟨x, by simpa using hx⟩
    have hyv : y.1.1 y.2 = v := by simpa using hy
    exact ⟨y, fun z hz ↦ hmax z (by simpa using hz.trans hyv), hyv⟩
  -- Every closed path is highest at some position that follows one where it is not highest.
  have hp (p : ClosedPath a E) : ∃ i, ¬ top (p, i) ∧ top (p, finRotate n i) := by
    by_contra! hp
    obtain ⟨m, hm⟩ := Finite.exists_min h
    obtain ⟨m', hm'⟩ := Finite.exists_max h
    refine mem_of_finRotate_mem (A := {i | ¬ top (p, i)}) ⟨m, fun ht ↦ ?_⟩ hp m' fun y _ ↦ hm' _
    obtain ⟨x, y, hx, hy, hxy⟩ := h2 _ (p.2.2 m)
    have key (z : ClosedPath a E × Fin n) (hz : edge a z.1.1 z.2 = edge a p.1 m) : z = (p, m) := by
      have hl : (a z.2).1 = (a m).1 := congrArg Prod.snd hz
      have hzm : z.2 = m := by
        rcases src_tgt a m with ⟨hs, -⟩ | ⟨-, hs⟩
        · refine hh.src_inj hl ((hh.injective (le_antisymm (ht (z.1, src a z.2) ?_) (hm _))).trans
            hs.symm)
          exact (congrArg Prod.fst hz).trans (congrArg p.1 hs)
        · refine hh.tgt_inj hl ((hh.injective (le_antisymm (ht (z.1, tgt a z.2) ?_) (hm _))).trans
            hs.symm)
          exact (ClosedPath.apply_tgt_eq hz).trans (congrArg p.1 hs)
      refine Prod.ext (Subtype.ext (z.1.2.1.eq_of_apply_eq p.2.1 (j := src a m) ?_)) hzm
      exact hzm ▸ (congrArg Prod.fst hz)
    exact hxy ((key x hx).trans (key y hy).symm)
  choose x hx hxv using hv
  choose j hj hj' using hp
  let Φ : verts E ⊕ ClosedPath a E → E := Sum.elim
    (fun v ↦ ⟨edge a (x v).1.1 (x v).2, (x v).1.2.2 _⟩) fun p ↦ ⟨edge a p.1 (j p), p.2.2 _⟩
  have hΦ : Function.Injective Φ := by
    rintro (v | p) (v' | p') he
    · have := hinj (hself (hx v)) (hself (hx v')) (congrArg Subtype.val he)
      exact congrArg _ (Subtype.ext ((hxv v).symm.trans (this ▸ hxv v')))
    · have := hinj (y := (p', j p')) (hself (hx v)) (hnext (hj' p')) (congrArg Subtype.val he)
      exact absurd (this ▸ hx v) (hj p')
    · have := hinj (x := (p, j p)) (hnext (hj' p)) (hself (hx v')) (congrArg Subtype.val he)
      exact absurd (this ▸ hx v') (hj p)
    · have := hinj (x := (p, j p)) (y := (p', j p')) (hnext (hj' p)) (hnext (hj' p'))
        (congrArg Subtype.val he)
      exact congrArg _ (congrArg Prod.fst this)
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective Φ hΦ

/-- If a nonempty cyclic word has a stacking and the closed paths that read it cross every edge of
a nonempty finite graph at least twice, then some rational cocycle on the graph is not a
coboundary. -/
private theorem exists_isCocycle_not_isCoboundary {Λ : Type*} [LinearOrder Λ] {h : Fin n → Λ}
    (hh : IsStacking a h) (hn : 0 < n) (hE : E.Nonempty)
    (h2 : ∀ e ∈ E, ∃ x y : ClosedPath a E × Fin n,
      edge a x.1.1 x.2 = e ∧ edge a y.1.1 y.2 = e ∧ x ≠ y) :
    ∃ c : V × α → Multiplicative ℚ, IsCocycle a E c ∧ ¬ IsCoboundary E c := by
  classical
  by_contra! h1
  have := Fintype.ofFinite (ClosedPath a E)
  have hcard := card_verts_add_card_closedPath_le hh hn h2
  -- The coboundary map, and the sums of a labelling around the closed paths.
  let δ : (verts E → ℚ) →ₗ[ℚ] (E → ℚ) :=
    LinearMap.funLeft ℚ ℚ (fun e : E ↦ (⟨_, smul_mem_verts e.2⟩ : verts E)) -
      LinearMap.funLeft ℚ ℚ (fun e : E ↦ (⟨_, fst_mem_verts e.2⟩ : verts E))
  let ρ : (E → ℚ) →ₗ[ℚ] (ClosedPath a E → ℚ) := LinearMap.pi fun p ↦
    ∑ i, (if (a i).2 then (-1 : ℚ) else 1) • LinearMap.proj (⟨edge a p.1 i, p.2.2 i⟩ : E)
  have hρ (c : E → ℚ) (p : ClosedPath a E) : ρ c p =
      ∑ i, if (a i).2 then -c ⟨edge a p.1 i, p.2.2 i⟩ else c ⟨edge a p.1 i, p.2.2 i⟩ := by
    simp only [ρ, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, ite_mul, neg_mul, one_mul]
  have hle : LinearMap.ker ρ ≤ LinearMap.range δ := by
    intro c hc
    obtain ⟨f, hf⟩ := h1 (fun e ↦ if he : e ∈ E then .ofAdd (c ⟨e, he⟩) else 1) fun p ↦ by
      obtain ⟨q, hq⟩ := exists_eq_add_of_sum_eq_zero (a := a) _
        ((hρ c p).symm.trans (congrFun (LinearMap.mem_ker.mp hc) p))
      refine ⟨fun i ↦ .ofAdd (q i), fun i ↦ ?_⟩
      beta_reduce
      rw [dite_eq_left (p.2.2 i), ← ofAdd_add, hq i]
    refine ⟨fun v ↦ (f v).toAdd, funext fun e ↦ ?_⟩
    have he := congrArg Multiplicative.toAdd (hf e e.2)
    beta_reduce at he
    rw [dite_eq_left e.2, toAdd_mul, toAdd_ofAdd] at he
    exact sub_eq_of_eq_add' he
  have h₁ := LinearMap.finrank_range_add_finrank_ker ρ
  have h₂ := LinearMap.finrank_range_add_finrank_ker δ
  have h₃ := Submodule.finrank_le (LinearMap.range ρ)
  have h₄ : 1 ≤ Module.finrank ℚ (LinearMap.ker δ) := by
    rw [Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
    obtain ⟨e, he⟩ := hE
    exact ⟨fun _ ↦ 1, LinearMap.mem_ker.mpr (funext fun _ ↦ sub_self _), fun h0 ↦
      one_ne_zero (congrFun h0 ⟨_, fst_mem_verts he⟩)⟩
  have h₅ := Submodule.finrank_mono hle
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h₁ h₂ h₃
  rw [Nat.card_eq_fintype_card] at hcard
  omega

/-- Let a nonempty cyclic word have a stacking. If every rational cocycle on a finite graph is a
coboundary, then so is every cocycle with values in a group. -/
private theorem isCoboundary_of_rational {Λ : Type*} [LinearOrder Λ] {h : Fin n → Λ}
    (hh : IsStacking a h) (hn : 0 < n) (E : Finset (V × α))
    (h1 : ∀ c : V × α → Multiplicative ℚ, IsCocycle a E c → IsCoboundary E c)
    {A : Type*} [Group A] (c : V × α → A) (hc : IsCocycle a E c) : IsCoboundary E c := by
  classical
  induction E using Finset.strongInduction with
  | H E ih =>
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨1, by simp⟩
  by_cases h2 : ∀ e ∈ E, ∃ x y : ClosedPath a E × Fin n,
      edge a x.1.1 x.2 = e ∧ edge a y.1.1 y.2 = e ∧ x ≠ y
  · obtain ⟨c', hc', hn'⟩ := exists_isCocycle_not_isCoboundary hh hn hE h2
    exact absurd (h1 c' hc') hn'
  -- Remove an edge that the closed paths cross at most once.
  push Not at h2
  obtain ⟨e, he, hu⟩ := h2
  have hres : IsCocycle a (E.erase e) c := fun p ↦
    hc ⟨p.1, p.2.1, fun i ↦ Finset.mem_of_mem_erase (p.2.2 i)⟩
  by_cases ht : ∃ x : ClosedPath a E × Fin n, edge a x.1.1 x.2 = e
  · -- The only crossing of the edge determines its label.
    obtain ⟨⟨p₀, k⟩, hk⟩ := ht
    have hne (i : Fin n) (hi : i ≠ k) : edge a p₀.1 i ≠ e := fun h' ↦
      hi (congrArg Prod.snd (hu (p₀, i) (p₀, k) h' hk))
    obtain ⟨f, hf⟩ := ih _ (Finset.erase_ssubset he) (fun c' hc' ↦ by
      obtain ⟨q, hq⟩ := exists_eq_add_of_ne (a := a) (fun i ↦ (c' (edge a p₀.1 i)).toAdd) k
      obtain ⟨f, hf⟩ := h1 (Function.update c' e (.ofAdd (q (tgt a k) - q (src a k)))) fun p ↦ by
        by_cases hp : ∃ i, edge a p.1 i = e
        · obtain ⟨i, hi⟩ := hp
          obtain rfl : p = p₀ := congrArg Prod.fst (hu (p, i) (p₀, k) hi hk)
          refine ⟨fun i ↦ .ofAdd (q i), fun j ↦ ?_⟩
          beta_reduce
          by_cases hj : j = k
          · rw [hj, hk, Function.update_self, ← ofAdd_add, add_sub_cancel]
          · rw [Function.update_of_ne (hne j hj), hq j hj]
            rfl
        · push Not at hp
          obtain ⟨q', hq'⟩ := hc' ⟨p.1, p.2.1, fun i ↦ Finset.mem_erase.mpr ⟨hp i, p.2.2 i⟩⟩
          exact ⟨q', fun i ↦ by rw [Function.update_of_ne (hp i)]; exact hq' i⟩
      refine ⟨f, fun e' he' ↦ ?_⟩
      have := hf e' (Finset.mem_of_mem_erase he')
      rwa [Function.update_of_ne (Finset.ne_of_mem_erase he')] at this) hres
    refine ⟨f, fun e' he' ↦ ?_⟩
    by_cases hee : e' = e
    · obtain ⟨q, hq⟩ := hc p₀
      have h' := eq_of_forall_ne (a := a) (fun i ↦ q i * (f (p₀.1 i))⁻¹) k (fun i hi ↦ by
        have h3 := hf _ (Finset.mem_erase.mpr ⟨hne i hi, p₀.2.2 i⟩)
        change f (FreeGroup.of (a i).1 • p₀.1 (src a i)) = f (p₀.1 (src a i)) * _ at h3
        rw [hq i, p₀.2.1 i, h3, mul_inv_rev, mul_assoc, mul_inv_cancel_left]) (tgt a k) (src a k)
      simp only [hq k, p₀.2.1 k, mul_assoc, mul_right_inj] at h'
      rw [hee, ← hk]
      change f (FreeGroup.of (a k).1 • p₀.1 (src a k)) = f (p₀.1 (src a k)) * _
      rw [mul_inv_eq_iff_eq_mul] at h'
      rw [h', mul_inv_cancel_left]
    · exact hf e' (Finset.mem_erase.mpr ⟨hee, he'⟩)
  · -- An edge that is never crossed separates the graph.
    push Not at ht
    obtain ⟨f, hf⟩ := ih _ (Finset.erase_ssubset he) (fun c' hc' ↦ by
      obtain ⟨f, hf⟩ := h1 c' fun p ↦
        hc' ⟨p.1, p.2.1, fun i ↦ Finset.mem_erase.mpr ⟨ht (p, i), p.2.2 i⟩⟩
      exact ⟨f, fun e' he' ↦ hf e' (Finset.mem_of_mem_erase he')⟩) hres
    obtain ⟨φ, hφ⟩ := h1 (fun e' ↦ if e' = e then .ofAdd 1 else 1) fun p ↦
      ⟨1, fun i ↦ by simp [ht (p, i)]⟩
    refine ⟨fun v ↦ if φ v = φ e.1 then f v else
      f e.1 * c e * (f (FreeGroup.of e.2 • e.1))⁻¹ * f v, fun e' he' ↦ ?_⟩
    have h' := hφ e' he'
    beta_reduce at h' ⊢
    by_cases hee : e' = e
    · subst hee
      have hn : φ (FreeGroup.of e'.2 • e'.1) ≠ φ e'.1 := by
        rw [h', ite_eq_left rfl]
        intro h0
        exact one_ne_zero (congrArg Multiplicative.toAdd (mul_eq_left.mp h0))
      simp [hn]
    · rw [ite_eq_right hee, mul_one] at h'
      have h3 := hf e' (Finset.mem_erase.mpr ⟨hee, he'⟩)
      simp only [h', h3]
      split_ifs <;> simp [mul_assoc]

/-! ### Twisted actions -/

section Twist

variable {A : Type*} [Group A]

/-- The action of the free group on `V × A` that multiplies by the label of every edge crossed. -/
private def twist (c : V × α → A) : FreeGroup α →* Equiv.Perm (V × A) :=
  FreeGroup.lift fun x ↦
    { toFun := fun y ↦ (FreeGroup.of x • y.1, y.2 * c (y.1, x))
      invFun := fun y ↦ ((FreeGroup.of x)⁻¹ • y.1, y.2 * (c ((FreeGroup.of x)⁻¹ • y.1, x))⁻¹)
      left_inv := fun y ↦ by simp
      right_inv := fun y ↦ by simp }

private theorem twist_of (c : V × α → A) (x : α) (v : V) (b : A) :
    twist c (FreeGroup.of x) (v, b) = (FreeGroup.of x • v, b * c (v, x)) := by
  simp [twist]

private theorem twist_of_inv (c : V × α → A) (x : α) (v : V) (b : A) :
    twist c (FreeGroup.of x)⁻¹ (v, b) =
      ((FreeGroup.of x)⁻¹ • v, b * (c ((FreeGroup.of x)⁻¹ • v, x))⁻¹) := by
  rw [map_inv, Equiv.Perm.inv_eq_iff_eq, twist_of]
  simp

private theorem twist_apply (c : V × α → A) (g : FreeGroup α) (v : V) (b : A) :
    twist c g (v, b) = (g • v, b * (twist c g (v, 1)).2) := by
  induction g using FreeGroup.induction_on generalizing v b with
  | one => simp
  | of x => simp [twist_of]
  | inv_of x _ => rw [twist_of_inv, twist_of_inv, one_mul]
  | mul g h hg hh =>
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hh, hh v 1, hg, hg _ (1 * _)]
    simp [mul_smul, mul_assoc]

/-- The twisted action of a group element over a vertex depends on finitely many labels. -/
private theorem exists_finset_twist_eq (g : FreeGroup α) (v : V) :
    ∃ E : Finset (V × α), ∀ c c' : V × α → A, (∀ e ∈ E, c e = c' e) →
      ∀ b, twist c g (v, b) = twist c' g (v, b) := by
  classical
  induction g using FreeGroup.induction_on generalizing v with
  | one => exact ⟨∅, by simp⟩
  | of x => exact ⟨{(v, x)}, fun c c' h b ↦ by rw [twist_of, twist_of, h _ (by simp)]⟩
  | inv_of x _ =>
    exact ⟨{((FreeGroup.of x)⁻¹ • v, x)}, fun c c' h b ↦ by
      rw [twist_of_inv, twist_of_inv, h _ (by simp)]⟩
  | mul g h hg hh =>
    obtain ⟨E₁, h₁⟩ := hh v
    obtain ⟨E₂, h₂⟩ := hg (h • v)
    refine ⟨E₁ ∪ E₂, fun c c' hc b ↦ ?_⟩
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      h₁ c c' fun e he ↦ hc e (Finset.mem_union_left _ he), twist_apply c' h]
    exact h₂ c c' (fun e he ↦ hc e (Finset.mem_union_right _ he)) _

private theorem twist_apply_of_forall_eq (c : V × α → A) (f : V → A)
    (hf : ∀ e : V × α, f (FreeGroup.of e.2 • e.1) = f e.1 * c e) (g : FreeGroup α) (v : V) :
    twist c g (v, f v) = (g • v, f (g • v)) := by
  induction g using FreeGroup.induction_on generalizing v with
  | one => simp
  | of x => rw [twist_of, hf (v, x)]
  | inv_of x _ =>
    have h := hf ((FreeGroup.of x)⁻¹ • v, x)
    rw [smul_inv_smul] at h
    rw [twist_of_inv, h, mul_inv_cancel_right]
  | mul g h hg hh => rw [map_mul, Equiv.Perm.mul_apply, hh, hg, mul_smul]

private theorem twist_inv_map_of (π : FreeGroup α →* A) (g : FreeGroup α) (v : V) (b : A) :
    twist (fun e : V × α ↦ (π (FreeGroup.of e.2))⁻¹) g (v, b) = (g • v, b * (π g)⁻¹) := by
  induction g using FreeGroup.induction_on generalizing v b with
  | one => simp
  | of x => rw [twist_of]
  | inv_of x _ => rw [twist_of_inv, map_inv]
  | mul g h hg hh =>
    rw [map_mul, Equiv.Perm.mul_apply, hh, hg, mul_smul, map_mul, mul_inv_rev, mul_assoc]

end Twist

section Holonomy

variable {A : Type*} [CommGroup A] (H : Subgroup (FreeGroup α)) (c : (FreeGroup α ⧸ H) × α → A)

private theorem smul_one_coset {H : Subgroup (FreeGroup α)} {y : FreeGroup α} (hy : y ∈ H) :
    y • ((1 : FreeGroup α) : FreeGroup α ⧸ H) = ((1 : FreeGroup α) : FreeGroup α ⧸ H) := by
  rw [MulAction.Quotient.smul_coe, QuotientGroup.eq]
  simpa using hy

/-- The product of the labels along the closed path that an element of `H` traces from the trivial
coset. -/
private def holonomy : H →* A :=
  MonoidHom.mk' (fun y ↦ (twist c y.1 (((1 : FreeGroup α) : FreeGroup α ⧸ H), 1)).2) fun y z ↦ by
    rw [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, twist_apply c z.1, smul_one_coset z.2,
      twist_apply c y.1, one_mul, mul_comm]

private theorem twist_eq_holonomy (y : H) :
    twist c y.1 (((1 : FreeGroup α) : FreeGroup α ⧸ H), 1) =
      (((1 : FreeGroup α) : FreeGroup α ⧸ H), holonomy H c y) := by
  rw [twist_apply, smul_one_coset y.2, one_mul]
  rfl

/-- A labelling of the edges of a coset graph with trivial holonomy comes from a labelling of the
vertices. -/
private theorem exists_eq_mul_of_holonomy_eq_one (h : holonomy H c = 1) :
    ∃ f : FreeGroup α ⧸ H → A, ∀ e : (FreeGroup α ⧸ H) × α,
      f (FreeGroup.of e.2 • e.1) = f e.1 * c e := by
  refine ⟨fun v ↦ Quotient.liftOn' v
    (fun g ↦ (twist c g (((1 : FreeGroup α) : FreeGroup α ⧸ H), 1)).2) fun g g' hg ↦ ?_, ?_⟩
  · have h' := twist_eq_holonomy H c ⟨_, QuotientGroup.leftRel_apply.mp hg⟩
    rw [h, MonoidHom.one_apply] at h'
    rw [← mul_inv_cancel_left g g', map_mul (twist c) g, Equiv.Perm.mul_apply, h']
  · rintro ⟨v, x⟩
    induction v using QuotientGroup.induction_on with
    | H g =>
    change (twist c (FreeGroup.of x * g) _).2 = (twist c g _).2 * _
    have hg : g • ((1 : FreeGroup α) : FreeGroup α ⧸ H) = (g : FreeGroup α ⧸ H) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    rw [map_mul, Equiv.Perm.mul_apply, twist_apply c g, hg, twist_of, one_mul]

end Holonomy

/-! ### Cyclically reduced words -/

/-- A map follows the letter at `i` exactly when that letter leads from its value at the next
position to its value at `i`. -/
private theorem apply_tgt_eq_iff {X : Type*} [MulAction (FreeGroup α) X] (p : Fin n → X)
    (i : Fin n) : p (tgt a i) = FreeGroup.of (a i).1 • p (src a i) ↔
      p i = FreeGroup.mk [a i] • p (finRotate n i) := by
  unfold src tgt
  rcases h : a i with ⟨x, _ | _⟩
  · have hm : FreeGroup.mk [(x, false)] = (FreeGroup.of x)⁻¹ := rfl
    rw [hm]
    exact eq_comm.trans eq_inv_smul_iff.symm
  · rfl

section Word

variable (L : List (α × Bool))

/-- The element read from position `i` to the end of the word. -/
private def suffix (i : Fin L.length) : FreeGroup α := FreeGroup.mk (L.drop i)

private theorem suffix_eq_mul {i : Fin L.length} (h : (i : ℕ) + 1 ≠ L.length) :
    suffix L i = FreeGroup.mk [L.get i] * suffix L (finRotate _ i) := by
  rw [suffix, suffix, finRotate_val, ite_eq_right h, FreeGroup.mul_mk, List.singleton_append]
  exact congrArg _ (List.drop_eq_getElem_cons i.2)

private theorem suffix_eq_mk {i : Fin L.length} (h : (i : ℕ) + 1 = L.length) :
    suffix L i = FreeGroup.mk [L.get i] ∧ suffix L (finRotate _ i) = FreeGroup.mk L := by
  constructor
  · rw [suffix, List.drop_eq_getElem_cons i.2, h, List.drop_length]
    rfl
  · rw [suffix, finRotate_val, ite_eq_left h, List.drop_zero]

/-- The cosets of the suffixes follow the letters of the word. -/
private theorem reads_mk_suffix :
    Reads L.get fun i ↦ (suffix L i : FreeGroup α ⧸ Subgroup.zpowers (FreeGroup.mk L)) := by
  intro i
  rw [apply_tgt_eq_iff (a := L.get)
    (fun i ↦ (suffix L i : FreeGroup α ⧸ Subgroup.zpowers (FreeGroup.mk L)))]
  by_cases h : (i : ℕ) + 1 = L.length
  · obtain ⟨h₁, h₂⟩ := suffix_eq_mk L h
    rw [h₁, h₂, MulAction.Quotient.smul_coe, QuotientGroup.eq, smul_eq_mul, inv_mul_cancel_left]
    exact Subgroup.mem_zpowers _
  · rw [suffix_eq_mul L h]
    rfl

/-- The images of a fixed point of the word under the suffixes follow the letters of the word. -/
private theorem reads_suffix_smul {X : Type*} [MulAction (FreeGroup α) X] {x : X}
    (hx : FreeGroup.mk L • x = x) : Reads L.get fun i ↦ suffix L i • x := by
  intro i
  have hs : Subgroup.zpowers (FreeGroup.mk L) ≤ MulAction.stabilizer (FreeGroup α) x :=
    Subgroup.zpowers_le.mpr hx
  have h := MulAction.mem_stabilizer_iff.mp (hs (QuotientGroup.eq.mp (reads_mk_suffix L i)))
  rw [mul_smul, inv_smul_eq_iff] at h
  exact h.symm.trans (mul_smul _ _ _)

/-- A nonempty word fixes the value at the first position of every map that follows its letters. -/
private theorem Reads.mk_smul_eq {X : Type*} [MulAction (FreeGroup α) X] {p : Fin L.length → X}
    (hp : Reads L.get p) (h0 : 0 < L.length) : FreeGroup.mk L • p ⟨0, h0⟩ = p ⟨0, h0⟩ := by
  have key (m : ℕ) : ∀ i : Fin L.length, (i : ℕ) + m + 1 = L.length →
      p i = suffix L i • p ⟨0, h0⟩ := by
    induction m with
    | zero =>
      intro i hi
      have hn : finRotate _ i = ⟨0, h0⟩ := Fin.ext ((finRotate_val i).trans (ite_eq_left hi))
      rw [(apply_tgt_eq_iff p i).mp (hp i), (suffix_eq_mk L hi).1, hn]
    | succ m ih =>
      intro i hi
      have hn := finRotate_val i
      rw [ite_eq_right (by omega)] at hn
      rw [(apply_tgt_eq_iff p i).mp (hp i), suffix_eq_mul L (by omega), mul_smul,
        ← ih _ (by omega)]
  exact (key (L.length - 1) ⟨0, h0⟩ (by simp; omega)).symm

variable {L}

private theorem norm_suffix_mul_pow [DecidableEq α] (hL : FreeGroup.IsCyclicallyReduced L)
    (i : Fin L.length) (k : ℕ) :
    (suffix L i * FreeGroup.mk L ^ k).norm = L.length - i + k * L.length := by
  have h : FreeGroup.IsReduced (L.drop i ++ (List.replicate k L).flatten) := by
    refine (hL.flatten_replicate (k + 1)).isReduced.infix ⟨L.take i, [], ?_⟩
    rw [List.append_nil, ← List.append_assoc, List.take_append_drop, List.replicate_succ,
      List.flatten_cons]
  rw [suffix, FreeGroup.pow_mk, FreeGroup.mul_mk, FreeGroup.norm, FreeGroup.toWord_mk,
    h.reduce_eq]
  simp

/-- The suffixes of a cyclically reduced word lie in different cosets. -/
private theorem eq_of_inv_suffix_mul_mem (hL : FreeGroup.IsCyclicallyReduced L)
    {i j : Fin L.length}
    (h : (suffix L i)⁻¹ * suffix L j ∈ Subgroup.zpowers (FreeGroup.mk L)) : i = j := by
  classical
  have aux {i j : Fin L.length} {k : ℕ} (h : suffix L j = suffix L i * FreeGroup.mk L ^ k) :
      i = j := by
    have h₁ := norm_suffix_mul_pow hL i k
    have h₂ := norm_suffix_mul_pow hL j 0
    rw [pow_zero, mul_one, h, h₁] at h₂
    have hi := i.2
    have hj := j.2
    rcases k with _ | k
    · ext
      omega
    · rw [Nat.succ_mul] at h₂
      omega
  obtain ⟨k, hk⟩ := h
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · refine aux (k := m) ?_
    simp only [zpow_natCast] at hk
    rw [hk, mul_inv_cancel_left]
  · refine (aux (k := m) ?_).symm
    simp only [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv, mul_inv_rev, inv_inv] at hk
    rw [hk, mul_inv_cancel_left]

/-- Consecutive letters of a cyclically reduced word do not cancel. -/
private theorem snd_eq_of_fst_eq (hL : FreeGroup.IsCyclicallyReduced L) {i j : Fin L.length}
    (hij : finRotate _ i = j) (h : (L.get i).1 = (L.get j).1) : (L.get i).2 = (L.get j).2 := by
  have hj := congrArg Fin.val hij
  rw [finRotate_val] at hj
  split_ifs at hj with hi
  · refine hL.2 _ ?_ _ ?_ h
    · simp [List.getLast?_eq_getElem?, ← hi]
    · simp [List.head?_eq_getElem?, ← hj]
  · have hij' : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hj.symm
    rw [hij'] at h ⊢
    exact List.isChain_iff_getElem.mp hL.1 i (by omega) h

/-- A cyclically reduced word that generates its own centralizer has a stacking. -/
private theorem exists_isStacking (hL : FreeGroup.IsCyclicallyReduced L)
    (hw : ∀ y, Commute y (FreeGroup.mk L) → y ∈ Subgroup.zpowers (FreeGroup.mk L)) :
    ∃ (Λ : Type u) (_ : LinearOrder Λ) (h : Fin L.length → Λ), IsStacking L.get h := by
  classical
  obtain ⟨M, hs, hM⟩ := exists_isMulSpanning_mulSupport_eq (FreeGroup.mk L) hw
  let _ : Preorder (FreeGroup α) :=
    { le := fun x y ↦ x⁻¹ * y ∈ M
      le_refl := fun x ↦ by simp
      le_trans := fun x y z hxy hyz ↦ by simpa [mul_assoc] using M.mul_mem hxy hyz }
  have : @Std.Total (FreeGroup α) (· ≤ ·) := ⟨fun x y ↦ (hs (x⁻¹ * y)).imp_right fun h ↦ by
    rwa [mul_inv_rev, inv_inv] at h⟩
  refine ⟨Antisymmetrization (FreeGroup α) (· ≤ ·), inferInstance,
    fun i ↦ toAntisymmetrization _ (suffix L i), fun i j h ↦ ?_, fun {i j} hij ↦ ?_,
    fun {i j} hij h ↦ ?_, fun {i j} hij h ↦ ?_⟩
  · have h' : (suffix L j)⁻¹ * suffix L i ∈ M :=
      toAntisymmetrization_le_toAntisymmetrization_iff.mp h.ge
    refine eq_of_inv_suffix_mul_mem hL (hM ▸ Submonoid.mem_mulSupport.mpr
      ⟨toAntisymmetrization_le_toAntisymmetrization_iff.mp h.le, ?_⟩)
    rwa [mul_inv_rev, inv_inv]
  · change (suffix L _)⁻¹ * suffix L _ ∈ M ↔ (suffix L _)⁻¹ * suffix L _ ∈ M
    have hz {y : FreeGroup α} (hy : y ∈ Subgroup.zpowers (FreeGroup.mk L)) :
        y ∈ M ∧ y⁻¹ ∈ M := by rwa [← hM] at hy
    have hi := hz (QuotientGroup.eq.mp (reads_mk_suffix L i))
    have hj := hz (QuotientGroup.eq.mp (reads_mk_suffix L j))
    rw [← hij] at hj
    simp only [smul_eq_mul] at hi hj
    constructor <;> intro h
    · simpa [mul_assoc] using M.mul_mem (M.mul_mem hi.1 h) hj.2
    · simpa [mul_assoc] using M.mul_mem (M.mul_mem hi.2 h) hj.1
  · unfold src at h
    split_ifs at h with hi hj hj
    · exact (finRotate _).injective h
    · exact absurd ((snd_eq_of_fst_eq hL h hij).symm.trans hi) hj
    · exact absurd ((snd_eq_of_fst_eq hL h.symm hij.symm).symm.trans hj) hi
    · exact h
  · unfold tgt at h
    split_ifs at h with hi hj hj
    · exact h
    · exact absurd ((snd_eq_of_fst_eq hL h.symm hij.symm).trans hi) hj
    · exact absurd ((snd_eq_of_fst_eq hL h hij).trans hj) hi
    · exact (finRotate _).injective h

end Word

/-! ### Finitely generated subgroups of a one-relator group -/

/-- An element of the normal closure of `w` is a product of conjugates of `w` and of its inverse by
finitely many elements. -/
private theorem exists_finset_mem_closure_conj {F : Type*} [Group F] {w g : F}
    (hg : g ∈ Subgroup.normalClosure {w}) :
    ∃ T : Finset F, g ∈ Subgroup.closure ((fun t ↦ t * w * t⁻¹) '' (T : Set F)) := by
  classical
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_, rfl, h⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨t, ht⟩ := isConj_iff.mp h
    exact ⟨{t}, Subgroup.subset_closure ⟨t, by simp, ht⟩⟩
  | one => exact ⟨∅, Subgroup.one_mem _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨T₁, h₁⟩ := hx
    obtain ⟨T₂, h₂⟩ := hy
    exact ⟨T₁ ∪ T₂, Subgroup.mul_mem _
      (Subgroup.closure_mono (Set.image_mono (by simp)) h₁)
      (Subgroup.closure_mono (Set.image_mono (by simp)) h₂)⟩
  | inv x _ hx =>
    obtain ⟨T, h⟩ := hx
    exact ⟨T, Subgroup.inv_mem _ h⟩

/-- A homomorphism from `⟨X ∪ Y⟩` to a torsion-free abelian group that kills `Y` is trivial if every
element of `X` has a nontrivial power that is the product of an element of the commutator subgroup
of `⟨X⟩` and an element of `⟨Y⟩`. -/
private theorem eq_one_of_forall_pow_mem {F A : Type*} [Group F] [CommGroup A] [IsMulTorsionFree A]
    {X Y : Set F} (θ : Subgroup.closure (X ∪ Y) →* A)
    (hY : ∀ y (hy : y ∈ Y), θ ⟨y, Subgroup.subset_closure (.inr hy)⟩ = 1)
    (hX : ∀ x ∈ X, ∃ e : ℕ, e ≠ 0 ∧ ∃ c ∈ ⁅Subgroup.closure X, Subgroup.closure X⁆,
      c⁻¹ * x ^ e ∈ Subgroup.closure Y) : θ = 1 := by
  have hYD : Subgroup.closure Y ≤ θ.ker.map (Subgroup.subtype _) :=
    (Subgroup.closure_le _).mpr fun y hy ↦ ⟨_, hY y hy, rfl⟩
  have hXY : Subgroup.closure (X ∪ Y) ≤ θ.ker.map (Subgroup.subtype _) := by
    refine (Subgroup.closure_le _).mpr (Set.union_subset (fun x hx ↦ ?_)
      (Subgroup.subset_closure.trans hYD))
    obtain ⟨e, he, c, hc, hce⟩ := hX x hx
    have h₁ : c ∈ θ.ker.map (Subgroup.subtype _) := by
      have h := Subgroup.commutator_mono (Subgroup.closure_mono (Set.subset_union_left (t := Y)))
        (Subgroup.closure_mono (Set.subset_union_left (t := Y))) hc
      rw [← Subgroup.map_subtype_commutator] at h
      exact Subgroup.map_mono (Group.Abelianization.commutator_le_ker θ) h
    have h₂ := Subgroup.mul_mem _ h₁ (hYD hce)
    rw [mul_inv_cancel_left] at h₂
    obtain ⟨y, hy, hyx⟩ := h₂
    let x' : Subgroup.closure (X ∪ Y) := ⟨x, Subgroup.subset_closure (.inl hx)⟩
    have hy' : y = x' ^ e := Subtype.ext hyx
    refine ⟨x', ?_, rfl⟩
    rw [hy', SetLike.mem_coe, MonoidHom.mem_ker, map_pow] at hy
    exact (pow_eq_one_iff_left he).mp hy
  ext y
  obtain ⟨z, hz, hzy⟩ := hXY y.2
  rwa [← Subtype.ext hzy]

/-- If the closed path that reads a nonempty word `L` from `v` satisfies the cocycle condition,
then `L` acts trivially over `v` in the twisted action. -/
private theorem twist_mk_eq {A : Type*} [Group A] (L : List (α × Bool)) (c : V × α → A)
    (h0 : 0 < L.length) {v : V} (hv : FreeGroup.mk L • v = v) {q : Fin L.length → A}
    (hq : ∀ i, q (tgt L.get i) =
      q (src L.get i) * c (edge L.get (fun i ↦ suffix L i • v) i)) (b : A) :
    twist c (FreeGroup.mk L) (v, b) = (v, b) := by
  let _ : MulAction (FreeGroup α) (V × A) := MulAction.compHom _ (twist c)
  have hr : Reads L.get fun i ↦ (suffix L i • v, q i) := fun i ↦ by
    change _ = twist c _ (_, _)
    rw [twist_of]
    exact Prod.ext (reads_suffix_smul L hv i) (hq i)
  have h : twist c (FreeGroup.mk L) (suffix L ⟨0, h0⟩ • v, q ⟨0, h0⟩) =
      (suffix L ⟨0, h0⟩ • v, q ⟨0, h0⟩) := hr.mk_smul_eq L h0
  rw [show suffix L ⟨0, h0⟩ • v = v from hv, twist_apply, hv] at h
  rw [twist_apply, mul_eq_left.mp (congrArg Prod.snd h), hv, mul_one]

/-- Let `L` be a nonempty cyclically reduced word that generates its own centralizer. A finitely
generated subgroup of the one-relator group with relator `L` is trivial if each of its elements has
a nontrivial power in its commutator subgroup. -/
private theorem eq_bot_of_forall_pow_mem_commutator {L : List (α × Bool)}
    (hL : FreeGroup.IsCyclicallyReduced L) (h0 : 0 < L.length)
    (hw : ∀ y, Commute y (FreeGroup.mk L) → y ∈ Subgroup.zpowers (FreeGroup.mk L))
    {K : Subgroup (FreeGroup α ⧸ Subgroup.normalClosure {FreeGroup.mk L})} (hK : K.FG)
    (ht : ∀ k ∈ K, ∃ e : ℕ, e ≠ 0 ∧ k ^ e ∈ ⁅K, K⁆) : K = ⊥ := by
  classical
  obtain ⟨Λ, _, h, hh⟩ := exists_isStacking hL hw
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.mp hK
  let π : FreeGroup α →* FreeGroup α ⧸ Subgroup.normalClosure {FreeGroup.mk L} :=
    QuotientGroup.mk' _
  let σ (s : FreeGroup α ⧸ Subgroup.normalClosure {FreeGroup.mk L}) : FreeGroup α := s.out
  have hπ (s) : π (σ s) = s := QuotientGroup.out_eq' s
  have hS' : (Subgroup.closure (σ '' S)).map π = K := by
    rw [MonoidHom.map_closure, ← Set.image_comp, ← hS]
    simp [hπ]
  -- Finitely many conjugates of the relator make the generators torsion modulo commutators.
  have hT (s : S) : ∃ (T : Finset (FreeGroup α)) (e : ℕ), e ≠ 0 ∧
      ∃ c ∈ ⁅Subgroup.closure (σ '' S), Subgroup.closure (σ '' S)⁆,
        c⁻¹ * σ s ^ e ∈ Subgroup.closure ((fun t ↦ t * FreeGroup.mk L * t⁻¹) '' T) := by
    obtain ⟨e, he, hse⟩ := ht s (hS ▸ Subgroup.subset_closure s.2)
    rw [← hS', ← Subgroup.map_commutator] at hse
    obtain ⟨c, hc, hce⟩ := hse
    obtain ⟨T, hT⟩ := exists_finset_mem_closure_conj (QuotientGroup.eq.mp
      (hce.trans ((congrArg (· ^ e) (hπ s)).symm.trans (map_pow π _ _).symm)))
    exact ⟨T, e, he, c, hc, hT⟩
  choose T hT using hT
  let R : Set (FreeGroup α) := (fun t ↦ t * FreeGroup.mk L * t⁻¹) '' (Finset.univ.biUnion T)
  let H : Subgroup (FreeGroup α) := Subgroup.closure (σ '' S ∪ R)
  let v₀ : FreeGroup α ⧸ H := (1 : FreeGroup α)
  -- A finite subgraph of the coset graph of `H` that determines how the generators act and contains
  -- the closed paths of those conjugates.
  choose E₁ hE₁ using fun s : S ↦ exists_finset_twist_eq
    (A := FreeGroup α ⧸ Subgroup.normalClosure {FreeGroup.mk L}) (σ s) v₀
  let p (t : FreeGroup α) (i : Fin L.length) : FreeGroup α ⧸ H := suffix L i • t⁻¹ • v₀
  let E : Finset ((FreeGroup α ⧸ H) × α) := Finset.univ.biUnion E₁ ∪
    (Finset.univ.biUnion T).biUnion fun t ↦ Finset.univ.image (edge L.get (p t))
  have h1 (d : (FreeGroup α ⧸ H) × α → Multiplicative ℚ) (hd : IsCocycle L.get E d) :
      IsCoboundary E d := by
    suffices hθ : holonomy H d = 1 by
      obtain ⟨f, hf⟩ := exists_eq_mul_of_holonomy_eq_one H d hθ
      exact ⟨f, fun e _ ↦ hf e⟩
    refine eq_one_of_forall_pow_mem _ (fun y hy ↦ ?_) fun x hx ↦ ?_
    · have hθ := twist_eq_holonomy H d ⟨y, Subgroup.subset_closure (.inr hy)⟩
      suffices h' : twist d y (v₀, 1) = (v₀, 1) from congrArg Prod.snd (hθ.symm.trans h')
      obtain ⟨t, ht, rfl⟩ := hy
      have hv : FreeGroup.mk L • t⁻¹ • v₀ = t⁻¹ • v₀ := by
        rw [← smul_left_cancel_iff t, smul_inv_smul, ← mul_smul, ← mul_smul]
        exact smul_one_coset (Subgroup.subset_closure (.inr ⟨t, ht, rfl⟩))
      obtain ⟨q, hq⟩ := hd ⟨p t, reads_suffix_smul L hv, fun i ↦ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)⟩
      rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, twist_apply d t⁻¹,
        twist_mk_eq L d h0 hv hq, ← twist_apply, ← Equiv.Perm.mul_apply, ← map_mul,
        mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    · obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨e, he, c, hc, hce⟩ := hT ⟨s, hs⟩
      have hR : (fun t ↦ t * FreeGroup.mk L * t⁻¹) '' (T ⟨s, hs⟩ : Set (FreeGroup α)) ⊆ R :=
        Set.image_mono (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem T (Finset.mem_univ _)))
      exact ⟨e, he, c, hc, Subgroup.closure_mono hR hce⟩
  -- The labelling by the generators themselves is a cocycle, so it is a coboundary.
  obtain ⟨f, hf⟩ := isCoboundary_of_rational hh h0 E h1
    (fun e ↦ (π (FreeGroup.of e.2))⁻¹) fun p ↦ ⟨fun i ↦ (π (suffix L i))⁻¹, fun i ↦ by
      have h' : π (suffix L (tgt L.get i)) =
          π (FreeGroup.of (L.get i).1 * suffix L (src L.get i)) :=
        QuotientGroup.eq.mpr (Subgroup.zpowers_le.mpr (Subgroup.subset_normalClosure rfl)
          (QuotientGroup.eq.mp (reads_mk_suffix L i)))
      beta_reduce
      rw [h', map_mul, mul_inv_rev]
      rfl⟩
  rw [← hS, Subgroup.closure_eq_bot_iff]
  intro s hs
  have h' := hE₁ ⟨s, hs⟩ (fun e ↦ (π (FreeGroup.of e.2))⁻¹)
    (fun e ↦ (f e.1)⁻¹ * f (FreeGroup.of e.2 • e.1)) (fun e he ↦ by
      rw [hf e (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, he⟩)),
        inv_mul_cancel_left]) (f v₀)
  have hv : σ s • v₀ = v₀ := smul_one_coset (Subgroup.subset_closure (.inl ⟨s, hs, rfl⟩))
  rw [twist_inv_map_of, twist_apply_of_forall_eq _ f (by simp), hv] at h'
  simpa [hπ] using congrArg Prod.snd h'

/-! ### Local indicability -/

/-- A finitely generated abelian group without a homomorphism onto `ℤ` is torsion. -/
private theorem exists_nsmul_eq_zero {M : Type*} [AddCommGroup M] [Module.Finite ℤ M]
    (h : ¬ ∃ f : M →+ ℤ, Function.Surjective f) (x : M) : ∃ e : ℕ, e ≠ 0 ∧ e • x = 0 := by
  let b := Module.Free.chooseBasis ℤ (M ⧸ Submodule.torsion ℤ M)
  rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex ℤ (M ⧸ Submodule.torsion ℤ M)) with
    he | ⟨⟨i⟩⟩
  · have : Subsingleton (M ⧸ Submodule.torsion ℤ M) := b.repr.toEquiv.subsingleton
    have hx : x ∈ Submodule.torsion ℤ M :=
      (Submodule.Quotient.mk_eq_zero _).mp (Subsingleton.elim _ _)
    obtain ⟨m, hm⟩ := (Submodule.mem_torsion_iff x).mp hx
    exact ⟨(m : ℤ).natAbs, Int.natAbs_ne_zero.mpr (nonZeroDivisors.ne_zero m.2),
      natAbs_nsmul_eq_zero.mpr hm⟩
  · refine (h ⟨((b.coord i).comp (Submodule.mkQ _)).toAddMonoidHom, fun m ↦ ?_⟩).elim
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective (Submodule.torsion ℤ M) (m • b i)
    exact ⟨y, by simp [hy]⟩

/-- In a finitely generated group without a homomorphism onto `ℤ`, every element has a nontrivial
power in the commutator subgroup. -/
private theorem exists_pow_mem_commutator {K : Type*} [Group K] [Group.FG K]
    (h : ¬ ∃ f : K →* Multiplicative ℤ, Function.Surjective f) (k : K) :
    ∃ e : ℕ, e ≠ 0 ∧ k ^ e ∈ commutator K := by
  have : Group.FG (Group.Abelianization K) :=
    IsMulFG.of_surjective Group.Abelianization.of (QuotientGroup.mk'_surjective _)
  have : Module.Finite ℤ (Additive (Group.Abelianization K)) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  obtain ⟨e, he, hk⟩ := exists_nsmul_eq_zero (M := Additive (Group.Abelianization K))
    (fun ⟨f, hf⟩ ↦ h ⟨(AddMonoidHom.toMultiplicativeRight f).comp Group.Abelianization.of,
      hf.comp (QuotientGroup.mk'_surjective _)⟩) (.ofMul (Group.Abelianization.of k))
  refine ⟨e, he, ?_⟩
  rw [← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_pow]
  exact hk

private theorem isLocallyIndicable_quotient_of_eq {G : Type*} [Group G] {M N : Subgroup G}
    [M.Normal] [N.Normal] (h : M = N) (hN : IsLocallyIndicable (G ⧸ N)) :
    IsLocallyIndicable (G ⧸ M) := by
  subst h
  exact hN

/-- Free groups are locally indicable. -/
private theorem isLocallyIndicable_of_isFreeGroup {G : Type*} [Group G] [IsFreeGroup G] :
    IsLocallyIndicable G := by
  intro H _ hne
  have hg : Nonempty (IsFreeGroup.Generators H) := by
    by_contra he
    rw [not_nonempty_iff] at he
    refine hne ((Subgroup.eq_bot_iff_forall H).mpr fun x hx ↦ ?_)
    exact congrArg Subtype.val
      ((IsFreeGroup.toFreeGroup H).injective (Subsingleton.elim _ _) : (⟨x, hx⟩ : H) = 1)
  obtain ⟨i⟩ := hg
  refine ⟨IsFreeGroup.lift fun _ ↦ .ofAdd 1, fun m ↦ ⟨IsFreeGroup.of i ^ m.toAdd, ?_⟩⟩
  rw [map_zpow, IsFreeGroup.lift_of, ← ofAdd_zsmul]
  simp

/-- A one-relator group is locally indicable if its relator is nontrivial and generates its own
centralizer in the free group. -/
private theorem isLocallyIndicable_of_commute_mem_zpowers {z : FreeGroup α} (hz : z ≠ 1)
    (hc : ∀ y, Commute y z → y ∈ Subgroup.zpowers z) :
    IsLocallyIndicable (FreeGroup α ⧸ Subgroup.normalClosure {z}) := by
  classical
  let L := FreeGroup.reduceCyclically z.toWord
  let g := FreeGroup.mk (FreeGroup.reduceCyclically.conjugator z.toWord)
  have hL : FreeGroup.IsCyclicallyReduced L :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  have hzL : g * FreeGroup.mk L * g⁻¹ = z := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk,
      FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically, FreeGroup.mk_toWord]
  have h0 : 0 < L.length := by
    refine List.length_pos_iff.mpr fun h ↦ hz ?_
    rw [← hzL, h, ← FreeGroup.one_eq_mk, mul_one, mul_inv_cancel]
  have hLz : g⁻¹ * z * g = FreeGroup.mk L := by
    rw [← hzL]
    group
  have hN : Subgroup.normalClosure {z} = Subgroup.normalClosure {FreeGroup.mk L} := by
    refine le_antisymm (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_))
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_))
    · rw [SetLike.mem_coe, ← hzL]
      exact Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure rfl) g
    · rw [SetLike.mem_coe, ← hLz]
      simpa using Subgroup.normalClosure_normal.conj_mem _
        (Subgroup.subset_normalClosure (Set.mem_singleton z)) g⁻¹
  refine isLocallyIndicable_quotient_of_eq hN fun H hH hne ↦ ?_
  by_contra h
  refine hne (eq_bot_of_forall_pow_mem_commutator hL h0 (fun y hy ↦ ?_) hH fun k hk ↦ ?_)
  · obtain ⟨k, hk⟩ := hc (g * y * g⁻¹) (by
      rw [← hzL]
      exact (Commute.conj_iff g).mpr hy)
    refine ⟨k, ?_⟩
    beta_reduce at hk ⊢
    rw [← hLz, ← inv_inv g, inv_inv g⁻¹, conj_zpow, hk]
    group
  · obtain ⟨e, he, hke⟩ := exists_pow_mem_commutator h ⟨k, hk⟩
    exact ⟨e, he, Subgroup.map_subtype_commutator H ▸ ⟨_, hke, rfl⟩⟩

/-- A torsion-free one-relator group, on any set of generators, is locally indicable. -/
private theorem isLocallyIndicable_of_not_isOfFinOrder (r : FreeGroup α)
    (h : ∀ g : FreeGroup α ⧸ Subgroup.normalClosure {r}, g ≠ 1 → ¬ IsOfFinOrder g) :
    IsLocallyIndicable (FreeGroup α ⧸ Subgroup.normalClosure {r}) := by
  by_cases hr : r = 1
  · have : IsFreeGroup (FreeGroup α ⧸ (⊥ : Subgroup (FreeGroup α))) :=
      IsFreeGroup.ofMulEquiv QuotientGroup.quotientBot.symm
    exact isLocallyIndicable_quotient_of_eq
      (Subgroup.normalClosure_eq_bot_iff.mpr (Set.singleton_subset_iff.mpr hr))
      isLocallyIndicable_of_isFreeGroup
  -- The relator is a power of a generator of its centralizer, which lies in the normal closure
  -- since the quotient has no torsion.
  obtain ⟨⟨z, hzr⟩, hz⟩ := IsFreeGroup.isCyclic_centralizer hr
  have hz' (y : FreeGroup α) (hy : Commute y r) : y ∈ Subgroup.zpowers z := by
    obtain ⟨k, hk⟩ := hz ⟨y, Subgroup.mem_centralizer_singleton_iff.mpr hy.eq⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  obtain ⟨k, hk⟩ := hz' r (Commute.refl r)
  beta_reduce at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hr (hk.symm.trans (zpow_zero z))
  have hzN : z ∈ Subgroup.normalClosure {r} := by
    rw [← QuotientGroup.eq_one_iff]
    by_contra hne
    refine h _ hne (isOfFinOrder_iff_zpow_eq_one.mpr ⟨k, hk0, ?_⟩)
    rw [← QuotientGroup.mk_zpow, hk, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure rfl
  have hN : Subgroup.normalClosure {r} = Subgroup.normalClosure {z} := by
    refine le_antisymm (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_))
      (Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr hzN))
    rw [SetLike.mem_coe, ← hk]
    exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure rfl) k
  refine isLocallyIndicable_quotient_of_eq hN
    (isLocallyIndicable_of_commute_mem_zpowers ?_ fun y hy ↦ hz' y (hk ▸ hy.zpow_right k))
  rintro rfl
  exact hr (hk.symm.trans (one_zpow k))

/--
Let $F_n$ be the free group on $n$ generators, where $n$ is a natural number, and let $r \in F_n$.
If the quotient of $F_n$ by the normal closure of $r$ is torsion-free, then each of its nontrivial
finitely generated subgroups admits a surjective homomorphism onto $\mathbb{Z}$.

Resolved true: Brodskiĭ proved that every torsion-free one-relator group is locally indicable; the
Kourovka Archive records 4.10 as answered positively.

Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue (2026), Archive of
Solved Problems, Problem 4.10 (G. Baumslag) (not read; unverified); resolution: S. D. Brodskiĭ, Dep.
no. 2214-80, VINITI, Moscow, 1980 (Russian); S. D. Brodskiĭ, Equations over groups, and groups with
one defining relation, Siberian Math. J. 25 (1984), 235-251, the 1984 paper gives the proofs; its
zbMATH review (Zbl 0579.20020) states that every torsion-free one-relator group is locally
indicable; Kourovka Archive of Solved Problems, Problem 4.10 (answered positively),
https://doi.org/10.1007/BF00971461.
-/
theorem torsionFreeOneRelatorLocallyIndicable_holds :
    torsionFreeOneRelatorLocallyIndicable :=
  fun _ r h ↦ isLocallyIndicable_of_not_isOfFinOrder r h

end MathlibExt.GroupTheory.OneRelatorLocallyIndicableKourovka4Problem10Wanted
