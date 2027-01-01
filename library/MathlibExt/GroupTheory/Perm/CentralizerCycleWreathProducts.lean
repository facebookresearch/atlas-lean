/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The structure of permutation centralizers

Choose an origin on each cycle, including the singleton cycles. In these coordinates the
permutation adds one to the last coordinate. The wreath products act faithfully by permuting
cycles of the same length and translating their coordinates. Mathlib's centralizer order
formula shows that this accounts for the entire centralizer.
-/

namespace Equiv.Perm

namespace CycleCoordinates

variable {α : Type*} [Fintype α] [DecidableEq α] {g : Perm α}

/-- The cycles of a given length, with fixed points supplying the cycles of length one. -/
private abbrev Cycles (g : Perm α) (n : ℕ) :=
  {c : g.cycleFactorsFinset // c.val.support.card = n} ⊕ {_x : Function.fixedPoints g // 1 = n}

private theorem card_cycles (g : Perm α) (n : ℕ) :
    Fintype.card (Cycles g n) = g.partition.parts.count n := by
  rw [Fintype.card_sum, parts_partition, Multiset.count_add, CycleType.count_def,
    Multiset.count_replicate]
  by_cases h : 1 = n
  · simp only [h, ↓reduceIte, Fintype.card_subtype_true, card_fixedPoints, sum_cycleType]
  · simp [h]

private def origin (b : Basis g) {n : ℕ} : Cycles g n → α
  | .inl c => b c.val
  | .inr x => x.val.val

private theorem orderOf_origin (b : Basis g) {n : ℕ} (c : Cycles g n) :
    orderOf (g.cycleOf (origin b c)) = n := by
  cases c with
  | inl c =>
    rw [origin, b.cycleOf_eq, (mem_cycleFactorsFinset_iff.mp c.val.property).1.orderOf]
    exact c.property
  | inr x =>
    rw [origin, (cycleOf_eq_one_iff g).mpr x.val.property, orderOf_one]
    exact x.property

private theorem exists_origin (b : Basis g) (x : α) :
    ∃ (n : ℕ) (c : Cycles g n), g.SameCycle (origin b c) x := by
  by_cases h : g x = x
  · exact ⟨1, .inr ⟨⟨x, h⟩, rfl⟩, SameCycle.rfl⟩
  · have hc := cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr h)
    exact ⟨_, .inl ⟨⟨g.cycleOf x, hc⟩, rfl⟩, b.sameCycle hc⟩

private abbrev Space (μ : Multiset ℕ) :=
  Σ j : μ.toFinset, Fin (μ.count j.val) × ZMod j.val

private theorem coordinates (g : Perm α) :
    ∃ e : Space g.partition.parts ≃ α, ∀ j i z, g (e ⟨j, i, z⟩) = e ⟨j, i, z + 1⟩ := by
  let μ := g.partition.parts
  let inst : ∀ j : μ.toFinset, NeZero j.val :=
    fun j => ⟨(g.partition.parts_pos (Multiset.mem_toFinset.mp j.property)).ne'⟩
  obtain ⟨b⟩ := Basis.nonempty g
  let label (n : ℕ) := Fintype.equivFinOfCardEq (card_cycles g n)
  let start (j : μ.toFinset) (i : Fin (μ.count j.val)) := origin b ((label j.val).symm i)
  let f : Space μ → α := fun ⟨j, i, z⟩ => (g ^ z.val) (start j i)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨n, c, hx⟩ := exists_origin b x
    obtain ⟨k, hk⟩ := hx.exists_nat_pow_eq
    have hn : n ∈ μ := Multiset.count_pos.mp (Fin.pos (label n c))
    refine ⟨⟨⟨n, Multiset.mem_toFinset.mpr hn⟩, label n c, k⟩, ?_⟩
    change (g ^ (k : ZMod n).val) (origin b ((label n).symm (label n c))) = x
    rw [symm_apply_apply, ZMod.val_natCast]
    simpa only [orderOf_origin] using (g.pow_mod_orderOf_cycleOf_apply k (origin b c)).trans hk
  have hcard : Fintype.card (Space μ) = Fintype.card α := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    rw [Finset.univ_eq_attach, Finset.sum_attach μ.toFinset (fun n => μ.count n * n)]
    simpa only [Finset.sum_multiset_count, smul_eq_mul] using g.partition.parts_sum
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, hcard⟩), ?_⟩
  intro j i z
  change g ((g ^ z.val) (start j i)) = (g ^ (z + 1).val) (start j i)
  have h : orderOf (g.cycleOf (start j i)) = j.val := orderOf_origin b _
  rw [show z + 1 = ((z.val + 1 : ℕ) : ZMod j.val) by simp, ZMod.val_natCast]
  simpa only [h, pow_succ', mul_apply] using
    (g.pow_mod_orderOf_cycleOf_apply (z.val + 1) (start j i)).symm

private abbrev Wreath (n k : ℕ) :=
  (Fin k → Multiplicative (ZMod n)) ⋊[mulAutArrow] Perm (Fin k)

private abbrev WreathFactors (μ : Multiset ℕ) :=
  (j : μ.toFinset) → Wreath j.val (μ.count j.val)

variable {n k : ℕ} {μ : Multiset ℕ}

/-- Read the rotation at the destination cycle. -/
private def act (w : Wreath n k) : Perm (Fin k × ZMod n) :=
  w.right.prodShear fun i => Equiv.addLeft (w.left (w.right i)).toAdd

private theorem act_mul (u v : Wreath n k) : act (u * v) = act u * act v := by
  apply Perm.ext
  rintro ⟨i, z⟩
  change (u.right (v.right i), ((u.left (u.right (v.right i))).toAdd +
      (v.left (u.right⁻¹ (u.right (v.right i)))).toAdd) + z) =
    (u.right (v.right i), (u.left (u.right (v.right i))).toAdd +
      ((v.left (v.right i)).toAdd + z))
  simp [add_assoc]

private theorem act_injective : Function.Injective (act (n := n) (k := k)) := by
  intro u v h
  have hi (i : Fin k) := DFunLike.congr_fun h (i, 0)
  have hr : u.right = v.right := Perm.ext fun i => congrArg Prod.fst (hi i)
  refine SemidirectProduct.ext (funext fun i => ?_) hr
  obtain ⟨j, rfl⟩ := u.right.surjective i
  apply Multiplicative.toAdd.injective
  have ht := congrArg Prod.snd (hi j)
  change (u.left (u.right j)).toAdd + 0 = (v.left (v.right j)).toAdd + 0 at ht
  simpa only [← hr, add_zero] using ht

private def actionHom (μ : Multiset ℕ) : WreathFactors μ →* Perm (Space μ) :=
  MonoidHom.mk' (fun w => Equiv.sigmaCongrRight fun j => act (w j)) fun u v => by
    apply Perm.ext
    rintro ⟨j, x⟩
    change (⟨j, act (u j * v j) x⟩ : Space μ) = ⟨j, act (u j) (act (v j) x)⟩
    rw [act_mul, mul_apply]

private theorem actionHom_injective (μ : Multiset ℕ) : Function.Injective (actionHom μ) := by
  intro u v h
  funext j
  apply act_injective
  apply Perm.ext
  intro x
  exact eq_of_heq (Sigma.mk.inj (DFunLike.congr_fun h ⟨j, x⟩)).2

private theorem commutes {α : Type*} (g : Perm α) (e : Space μ ≃ α)
    (he : ∀ j i z, g (e ⟨j, i, z⟩) = e ⟨j, i, z + 1⟩) (w : WreathFactors μ) :
    e.permCongrHom (actionHom μ w) ∈ Subgroup.centralizer {g} := by
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
  apply Perm.ext
  intro x
  obtain ⟨⟨j, i, z⟩, rfl⟩ := e.surjective x
  change e.permCongr (actionHom μ w) (g (e ⟨j, i, z⟩)) =
    g (e.permCongr (actionHom μ w) (e ⟨j, i, z⟩))
  rw [he, permCongr_apply, permCongr_apply, symm_apply_apply, symm_apply_apply]
  change e ⟨j, (w j).right i, ((w j).left ((w j).right i)).toAdd + (z + 1)⟩ =
    g (e ⟨j, (w j).right i, ((w j).left ((w j).right i)).toAdd + z⟩)
  rw [he, add_assoc]

private theorem card_wreath (n k : ℕ) [NeZero n] :
    Nat.card (Wreath n k) = n ^ k * k.factorial := by
  rw [SemidirectProduct.card, Nat.card_fun, Nat.card_congr Multiplicative.toAdd,
    Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- Accounting for the fixed points adds a single symmetric group factor. -/
private theorem prod_factorials (m : Multiset ℕ) (hm : 1 ∉ m) (k : ℕ) :
    let p := m + Multiset.replicate k 1
    (∏ n ∈ p.toFinset, (p.count n).factorial) =
      k.factorial * ∏ n ∈ m.toFinset, (m.count n).factorial := by
  intro p
  have hsub : p.toFinset ⊆ insert 1 m.toFinset := by
    intro n hn
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hn) with h | h
    · exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr h)
    · exact Finset.mem_insert.mpr (.inl (Multiset.eq_of_mem_replicate h))
  rw [Finset.prod_subset hsub (by
    intro n _ hn
    simp [Multiset.count_eq_zero_of_notMem (mt Multiset.mem_toFinset.mpr hn)]),
    Finset.prod_insert (by simpa using hm)]
  congr 1
  · simp [p, Multiset.count_eq_zero_of_notMem hm]
  · refine Finset.prod_congr rfl fun n hn => ?_
    have h : 1 ≠ n := fun he => hm (he.symm ▸ Multiset.mem_toFinset.mp hn)
    simp [p, Multiset.count_replicate, h]

private theorem card_wreathFactors (g : Perm α) :
    Nat.card (WreathFactors g.partition.parts) = Nat.card (Subgroup.centralizer {g}) := by
  let μ := g.partition.parts
  have h1 : 1 ∉ g.cycleType := fun h => lt_irrefl _ (one_lt_of_mem_cycleType h)
  have hj (j : μ.toFinset) : NeZero j.val :=
    ⟨(g.partition.parts_pos (Multiset.mem_toFinset.mp j.property)).ne'⟩
  rw [Nat.card_pi]
  simp only [card_wreath, Finset.prod_mul_distrib, Finset.univ_eq_attach]
  rw [Finset.prod_attach μ.toFinset (fun n => n ^ μ.count n),
    Finset.prod_attach μ.toFinset (fun n => (μ.count n).factorial),
    ← Finset.prod_multiset_count, nat_card_centralizer, sum_cycleType]
  dsimp only [μ, parts_partition]
  rw [prod_factorials _ h1, Multiset.prod_add, Multiset.prod_replicate, one_pow, mul_one,
    ← mul_assoc, mul_comm g.cycleType.prod]

end CycleCoordinates

open CycleCoordinates

/-- **Structure of a permutation centralizer by cycle length.** Let $g$ be a permutation of a
finite set $X$ with $n$ elements. If $a_j$ counts its cycles of length $j$, including one
$1$-cycle for each fixed point, then the centralizer of $g$ is isomorphic to
$\prod_{j:\,a_j>0}((\mathbb Z/j\mathbb Z)^{a_j}\rtimes S_{a_j})$.
In the $j$th factor, $\sigma$ acts on a tuple $r$ of rotations by
$(\sigma\cdot r)_i = r_{\sigma^{-1}(i)}$. The outer product has componentwise multiplication;
when $X$ is empty it is the trivial group.

Source: [R. M. Adin, P. Hegedüs and Y. Roichman, *Higher Lie characters and cyclic descent
extension on conjugacy classes* (§1.2.1, Definition 1.6, p. 1559)][adin2023higherlie]. -/
public theorem centralizer_mulEquiv_cycleWreathProducts {α : Type*} [Fintype α]
    [DecidableEq α] (g : Perm α) :
    let μ := g.partition.parts
    Nonempty (Subgroup.centralizer ({g} : Set (Perm α)) ≃*
      ((j : μ.toFinset) →
        (Fin (μ.count j.val) → Multiplicative (ZMod j.val)) ⋊[mulAutArrow]
          Perm (Fin (μ.count j.val)))) := by
  intro μ
  obtain ⟨e, he⟩ := coordinates g
  let f : WreathFactors μ →* Subgroup.centralizer {g} :=
    (e.permCongrHom.toMonoidHom.comp (actionHom μ)).codRestrict _ (commutes g e he)
  have hf : Function.Injective f := fun _ _ h =>
    actionHom_injective μ (e.permCongrHom.injective (congrArg Subtype.val h))
  exact ⟨(MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hf, card_wreathFactors g⟩)).symm⟩

end Equiv.Perm
