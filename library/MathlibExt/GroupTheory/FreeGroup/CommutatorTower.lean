/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
public import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# The binary commutator tower

Replace each meridian by the commutator of two new meridians. Its image can be read back
faithfully by permutations of two copies of the parent free group, even though the map on
abelianizations is zero.

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.B,
  Example 2B.2, pp. 171–172. Page numbers refer to that edition.
-/

public noncomputable section

open CategoryTheory
open scoped commutatorElement

namespace FreeGroup.CommutatorTower

/-- **Splitting free generators into commutators.** Replace each generator indexed by $a$
with the commutator of the distinct child generators $(a,0)$ and $(a,1)$, in that order.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, pp. 171–172, for the maps between finite free groups.
The construction on an arbitrary set of letters is derived here. -/
@[expose]
def split {α : Type*} : FreeGroup α →* FreeGroup (α × Bool) :=
  FreeGroup.lift (fun a => ⁅FreeGroup.of (a, false), FreeGroup.of (a, true)⁆)

@[simp] lemma split_of {α : Type*} (a : α) : split (FreeGroup.of a) =
    ⁅FreeGroup.of (a, false), FreeGroup.of (a, true)⁆ := FreeGroup.lift_apply_of

private abbrev G (α : Type*) := FreeGroup α
private def reader (α : Type*) : FreeGroup (α × Bool) →* Equiv.Perm (G α ⊕ G α) :=
  FreeGroup.lift (fun (a, b) => if b then Equiv.sumComm _ _ else
    Equiv.sumCongr (Equiv.mulLeft (FreeGroup.of a)) (Equiv.refl _))

private lemma reader_of {α : Type*} (a : α) (y : G α) :
    reader α (split (FreeGroup.of a)) (Sum.inl y) = Sum.inl (FreeGroup.of a * y) := by
  rfl

private lemma read_word {α : Type*} (x : G α) : ∀ y : G α,
    reader α (split x) (Sum.inl y) = Sum.inl (x * y) := by
  induction x using FreeGroup.induction_on with
  | one => intro y; simp
  | of a => exact reader_of a
  | inv_of a ha =>
    intro y
    apply (reader α (split (FreeGroup.of a))).injective
    rw [_root_.map_inv split, _root_.map_inv (reader α), Equiv.Perm.inv_def,
      Equiv.apply_symm_apply, ha, mul_inv_cancel_left]
  | mul a b ha hb =>
    intro y
    rw [_root_.map_mul split, _root_.map_mul (reader α), Equiv.Perm.mul_apply, hb, ha, mul_assoc]

/-- **Commutator substitution is injective.** A free group on any set of letters embeds in
the free group on their two children under simultaneous replacement of each generator by
the commutator of its own two children.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, pp. 171–172, for injectivity at the binary finite
stages. The unrestricted generator set is derived here. -/
theorem split_injective (α : Type*) : Function.Injective (split (α := α)) := by
  intro x y h
  have e := congrArg (fun w => reader α w (Sum.inl 1)) h
  simpa only [read_word, mul_one, Sum.inl.injEq] using e

private lemma kill {α H : Type*} [CommGroup H] (f : FreeGroup (α × Bool) →* H) :
    f.comp split = 1 := by
  apply FreeGroup.ext_hom; intro a
  rw [MonoidHom.comp_apply, split_of, map_commutatorElement]
  exact commutatorElement_eq_one_iff_commute.mpr (.all ..)

lemma child_not_in_range {α : Type*} (a : α) (b : Bool) :
    FreeGroup.of (a, b) ∉ (split (α := α)).range := by
  let f := FreeGroup.lift (fun _ : α × Bool => Multiplicative.ofAdd (1 : ℤ))
  rintro ⟨w, h⟩
  have e := DFunLike.congr_fun (kill f) w
  change f (split w) = 1 at e
  rw [h] at e
  change Multiplicative.ofAdd (1 : ℤ) = 1 at e
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd e)

-- One root, then a left and right child for each label.
abbrev Labels : ℕ → Type
  | 0 => Unit
  | n + 1 => Labels n × Bool

lemma labels_card (n : ℕ) : Nat.card (Labels n) = 2 ^ n := by
  induction n with
  | zero => change Nat.card Unit = 2 ^ 0; simp
  | succ n ih =>
    change Nat.card (Labels n × Bool) = 2 ^ (n + 1)
    rw [Nat.card_prod, ih, pow_succ]; simp

private def leftmost : (n : ℕ) → Labels n
  | 0 => ()
  | n + 1 => (leftmost n, false)

private abbrev stages (n : ℕ) := GrpCat.of (FreeGroup (Labels n))
private abbrev diagram := Functor.ofSequence (X := stages) (fun _ => GrpCat.ofHom split)

def transition (i j : ℕ) (h : i ≤ j) : FreeGroup (Labels i) →* FreeGroup (Labels j) :=
  (diagram.map (homOfLE h)).hom

@[simp] lemma transition_self (i : ℕ) (x : FreeGroup (Labels i)) : transition i i le_rfl x = x :=
  ConcreteCategory.congr_hom (diagram.map_id i) x

lemma transition_trans {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (x : FreeGroup (Labels i)) :
    transition i k (h.trans h') x = transition j k h' (transition i j h x) :=
  ConcreteCategory.congr_hom (diagram.map_comp (homOfLE h) (homOfLE h')) x

@[simp] lemma transition_succ (i : ℕ) (x : FreeGroup (Labels i)) :
    transition i (i + 1) (Nat.le_succ _) x = split x :=
  ConcreteCategory.congr_hom (Functor.ofSequence_map_homOfLE_succ
    (X := stages) (fun _ => GrpCat.ofHom split) i) x

instance system : DirectedSystem (fun n => FreeGroup (Labels n))
    (fun _ _ h => ⇑(transition _ _ h)) where
  map_self i := transition_self i
  map_map _ _ _ h h' x := (transition_trans h h' x).symm

lemma transition_injective (i j : ℕ) (h : i ≤ j) : Function.Injective (transition i j h) := by
  induction j, h using Nat.le_induction with
  | base => intro x y e; simpa using e
  | succ j hj ih =>
    intro x y he
    rw [transition_trans hj (Nat.le_succ j), transition_trans hj (Nat.le_succ j),
      transition_succ, transition_succ] at he
    exact ih (split_injective _ he)

/-- **The binary commutator limit group.** Take the direct limit of the free groups on the
levels of a rooted binary tree, sending each generator to the commutator of its left and
right children. The root level has one generator.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, pp. 171–172, for the group arising from the increasing
sequence of complements. -/
abbrev Limit := DirectLimit (fun n => FreeGroup (Labels n)) transition

@[expose]
def leg (i : ℕ) : FreeGroup (Labels i) →* Limit where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def (f := transition) i x y).symm

lemma leg_injective (i : ℕ) : Function.Injective (leg i) :=
  DirectLimit.mk_injective transition transition_injective i

lemma leg_transition {i j : ℕ} (h : i ≤ j) (x : FreeGroup (Labels i)) :
    leg j (transition i j h x) = leg i x := by
  exact DirectLimit.mk_apply (F := fun n => FreeGroup (Labels n)) (f := transition) i j x h

lemma leg_split (i : ℕ) (x : FreeGroup (Labels i)) : leg (i + 1) (split x) = leg i x := by
  rw [← transition_succ]; exact leg_transition _ _

/-- **The stage meridians inside the commutator limit.** The free group on the $2^n$
labels of each level $n$ embeds by the canonical stage map, and the image of every marked
meridian is exactly the commutator of its two child images at level $n+1$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, pp. 171–172. -/
theorem stage_meridians (n : ℕ) : Nat.card (Labels n) = 2 ^ n ∧ Function.Injective (leg n) ∧
    ∀ a : Labels n, leg n (FreeGroup.of a) =
      ⁅leg (n + 1) (FreeGroup.of (a, false)), leg (n + 1) (FreeGroup.of (a, true))⁆ := by
  refine ⟨labels_card n, leg_injective n, fun a => ?_⟩
  rw [← leg_split n, split_of, map_commutatorElement]

lemma exhausts (z : Limit) : ∃ i, z ∈ (leg i).range := by
  obtain ⟨i, x, rfl⟩ := DirectLimit.exists_eq_mk transition z
  exact ⟨i, x, rfl⟩

instance nontrivial : Nontrivial Limit :=
  (leg_injective 0).nontrivial

instance perfect : Group.IsPerfect Limit := by
  apply Group.subsingleton_abelianization_iff_isPerfect.mp
  suffices h : ∀ g : Limit, Group.Abelianization.of g = 1 by
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := Group.Abelianization.surjective_of _ x
    obtain ⟨b, rfl⟩ := Group.Abelianization.surjective_of _ y
    exact (h a).trans (h b).symm
  intro g; obtain ⟨i, x, rfl⟩ := exhausts g
  rw [← leg_split i x]
  exact DFunLike.congr_fun (kill (Group.Abelianization.of.comp (leg (i + 1)))) x

/-- **A nontrivial perfect group from iterated binary commutators.** The root meridian
remains nonidentity in the direct limit, but the abelianization of the limit is trivial.
In particular this group is not a free group.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, pp. 171–172, for the nontrivial, nonfree union with
trivial abelianization. -/
theorem root_survives_perfect : leg 0 (FreeGroup.of ()) ≠ 1 ∧
    Subsingleton (Group.Abelianization Limit) ∧ ¬ IsFreeGroup Limit := by
  have hroot : leg 0 (FreeGroup.of ()) ≠ 1 := by
    intro h
    exact FreeGroup.of_ne_one () (leg_injective 0 (h.trans (_root_.map_one (leg 0)).symm))
  have ab : Subsingleton (Group.Abelianization Limit) :=
    Group.subsingleton_abelianization_iff_isPerfect.mpr perfect
  refine ⟨hroot, ab, fun hfree => ?_⟩
  let := hfree
  let A := IsFreeGroup.Generators Limit
  let e := IsFreeGroup.toFreeGroup Limit
  cases isEmpty_or_nonempty A with
  | inl empty =>
    let := empty
    exact hroot (e.injective (Subsingleton.elim _ _))
  | inr hA =>
    let a : A := Classical.choice hA
    let f : Limit →* Multiplicative ℤ :=
      IsFreeGroup.lift (fun _ : A => Multiplicative.ofAdd (1 : ℤ))
    have z : Group.Abelianization.of (IsFreeGroup.of a) = (1 : Group.Abelianization Limit) :=
      ab.elim _ _
    have hz := congrArg (Group.Abelianization.lift f) z
    rw [Group.Abelianization.lift_apply_of, _root_.map_one] at hz
    change IsFreeGroup.lift _ (IsFreeGroup.of a) = 1 at hz
    rw [IsFreeGroup.lift_of] at hz
    exact (by decide : (1 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd hz)

lemma range_mono : Monotone (fun n => (leg n).range) := by
  rintro i j hij _ ⟨x, rfl⟩
  exact ⟨transition i j hij x, leg_transition hij x⟩

/-- **Each binary stage is strictly larger than the preceding one in the limit.** Every
new child generator represents a group element outside the image of its parent stage.
The canonical stage images form a strictly increasing sequence.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, pp. 171–172, for the strictly increasing free stages.
The individual child witnesses are derived here. -/
theorem strict_stages : (∀ n (a : Labels n) b,
    leg (n + 1) (FreeGroup.of (a, b)) ∉ (leg n).range) ∧ StrictMono (fun n => (leg n).range) := by
  have h (n : ℕ) (a : Labels n) (b : Bool) : leg (n + 1) (FreeGroup.of (a, b)) ∉ (leg n).range := by
    rintro ⟨x, hx⟩
    rw [← leg_split n x] at hx
    exact child_not_in_range a b ⟨x, leg_injective _ hx⟩
  refine ⟨h, strictMono_nat_of_lt_succ fun n => lt_of_le_not_ge (range_mono (Nat.le_succ n)) ?_⟩
  intro le
  exact h n (leftmost n) false (le ⟨FreeGroup.of (leftmost n, false), rfl⟩)

private lemma fg_in_stage (H : Subgroup Limit) (hH : H.FG) : ∃ n, H ≤ (leg n).range := by
  obtain ⟨s, hs, hfin⟩ := (Subgroup.fg_iff H).mp hH
  have hd : Directed (· ⊆ ·) (fun i => ((leg i).range : Set Limit)) := range_mono.directed_le
  obtain ⟨n, hn⟩ := hd.exists_mem_subset_of_finset_subset_biUnion (s := hfin.toFinset)
    (fun x _ => Set.mem_iUnion.mpr (exhausts x))
  exact ⟨n, hs ▸ (Subgroup.closure_le _).mpr (fun a ha => hn (hfin.mem_toFinset.mpr ha))⟩

/-- **The commutator limit is locally free but not finitely generated.** Each finitely
generated subgroup of the binary commutator limit is a free group, while the limit itself
cannot be generated by a finite set.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, pp. 171–172, for the union of strictly increasing free
groups. The finite-generation and local-freeness assertions are derived here. -/
theorem locally_free_not_fg : (∀ H : Subgroup Limit, H.FG → IsFreeGroup H) ∧ ¬ Group.FG Limit := by
  constructor
  · intro H hH
    obtain ⟨n, hn⟩ := fg_in_stage H hH
    let f := leg n
    let K := H.comap f
    have e : K.map f = H := by rw [Subgroup.map_comap_eq, inf_eq_right.mpr hn]
    exact IsFreeGroup.ofMulEquiv ((K.equivMapOfInjective f (leg_injective n)).trans
      (MulEquiv.subgroupCongr e))
  · intro h
    obtain ⟨i, hi⟩ := fg_in_stage ⊤ (Group.fg_def.mp h)
    exact ((strict_stages.2 (Nat.lt_succ_self i)).not_ge) (le_top.trans hi)

end FreeGroup.CommutatorTower
