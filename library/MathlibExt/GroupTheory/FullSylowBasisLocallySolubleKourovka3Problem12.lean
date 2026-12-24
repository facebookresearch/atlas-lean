/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Locally finite groups with a full Sylow basis (Kourovka Notebook Problem 3.12)

Kourovka Notebook, Problem 3.12 (Yu. M. Gorchakov), marked solved in the 21st issue: (well-known
problem) is a locally finite group with a full Sylow basis locally soluble?
-/

module

import MathlibExt.GroupTheory.FullSylowBasis.AlternatingSeed
import MathlibExt.GroupTheory.FullSylowBasis.SplitTower
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import Mathlib.Order.CompletePartialOrder

/-!
The construction below proves the negation directly. A tower of finite groups separates
old elements from larger prime-power subgroups. Its marks become Sylow in the direct
limit, where the subgroup they generate contains the nonsolvable seed subgroup.
-/

namespace FullSylowBasis

open Nat (Primes)
open Subgroup

private abbrev Pair := {pq : Primes × Primes // pq.1 ≠ pq.2}

private structure Tower where
  obj : ℕ → Stage
  pairs : ℕ → Pair
  step : ∀ i, Step (obj i) (obj (i + 1)) (pairs i).val.1 (pairs i).val.2
  often : ∀ a : Pair, ∀ i : ℕ, ∃ j ≥ i, pairs j = a

private theorem exists_tower :
    ∃ T : Tower, ¬ Group.IsSolvable (⨆ p, (T.obj 0).mark p : Subgroup (T.obj 0).G) := by
  obtain ⟨A, hA⟩ := exists_nonsolvable_seed
  have : Nonempty Pair := ⟨⟨(⟨2, by decide⟩, ⟨3, by decide⟩), by decide⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat Pair
  let pairs (i : ℕ) := e (Nat.unpair i).1
  have step (i : ℕ) (B : Stage) := exists_step B _ _ (pairs i).property
  choose next hnext using step
  let obj : ℕ → Stage := Nat.rec A next
  refine ⟨⟨obj, pairs, fun i => (hnext i (obj i)).some, ?_⟩, hA⟩
  intro a i
  obtain ⟨k, rfl⟩ := he a
  exact ⟨Nat.pair k i, Nat.right_le_pair _ _, by simp [pairs]⟩

namespace Tower

noncomputable section

variable (T : Tower)

private def transition (i j : ℕ) (h : i ≤ j) : (T.obj i).G →* (T.obj j).G :=
  Nat.leRecOn (motive := fun k => (T.obj i).G →* (T.obj k).G) h
    (fun {k} f => (T.step k).emb.comp f) (MonoidHom.id _)

private lemma self (i : ℕ) (x : (T.obj i).G) : T.transition i i le_rfl x = x := by
  rw [transition, Nat.leRecOn_self, MonoidHom.id_apply]

private lemma succ {i j : ℕ} (h : i ≤ j) (x : (T.obj i).G) :
    T.transition i (j + 1) (Nat.le_succ_of_le h) x = (T.step j).emb (T.transition i j h x) := by
  rw [transition, Nat.leRecOn_succ h, MonoidHom.comp_apply]
  rfl

private instance system : DirectedSystem (fun i => (T.obj i).G) (T.transition · · ·) where
  map_self {i} x := T.self i x
  map_map {k j i} hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => rw [self]
    | succ k h ih => rw [succ T h, succ T (hij.trans h), ih]

private lemma faithful (i j : ℕ) (h : i ≤ j) : Function.Injective (T.transition i j h) := by
  induction j, h using Nat.le_induction with
  | base => intro x y he; rwa [self, self] at he
  | succ j h ih =>
    intro x y he
    rw [succ T h, succ T h] at he
    exact ih ((T.step j).inj he)

private lemma reflect {i j : ℕ} (h : i ≤ j) (r : Primes) (x : (T.obj i).G) :
    T.transition i j h x ∈ (T.obj j).avoid r ↔ x ∈ (T.obj i).avoid r := by
  induction j, h using Nat.le_induction with
  | base => rw [self]
  | succ j h ih => rw [succ T h, (T.step j).reflect, ih]

private abbrev Limit := DirectLimit (fun i => (T.obj i).G) T.transition

private def incl (i : ℕ) : (T.obj i).G →* T.Limit where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' x y := (DirectLimit.mul_def (f := T.transition) i x y).symm

private lemma inj (i : ℕ) : Function.Injective (T.incl i) :=
  DirectLimit.mk_injective T.transition T.faithful i

private lemma compat {i j : ℕ} (h : i ≤ j) (x : (T.obj i).G) :
    T.incl j (T.transition i j h x) = T.incl i x :=
  DirectLimit.mk_apply (F := fun i => (T.obj i).G) (f := T.transition) i j x h

private lemma represents (z : T.Limit) : ∃ i x, z = T.incl i x :=
  DirectLimit.exists_eq_mk T.transition z

private lemma local_finite (H : Subgroup T.Limit) (h : H.FG) : Finite H := by
  have hm : Monotone (fun i => ((T.incl i).range : Set T.Limit)) := by
    rintro i j hij _ ⟨x, rfl⟩
    exact ⟨_, T.compat hij x⟩
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff H).mp h
  have hsub : (hs.toFinset : Set T.Limit) ⊆ ⋃ i, ((T.incl i).range : Set T.Limit) := by
    intro z _
    obtain ⟨i, x, rfl⟩ := T.represents z
    exact Set.mem_iUnion.mpr ⟨i, x, rfl⟩
  obtain ⟨i, hi⟩ := hm.directed_le.exists_mem_subset_of_finset_subset_biUnion hsub
  have le : closure s ≤ (T.incl i).range := (closure_le _).mpr (by simpa using hi)
  have : Finite (T.incl i).range := Finite.of_surjective _ (T.incl i).rangeRestrict_surjective
  exact Finite.of_injective _ (inclusion_injective le)

private def avoid (q : Primes) : Subgroup T.Limit :=
  ⨆ i, ((T.obj i).avoid q).map (T.incl i)

private lemma avoids (q : Primes) {z : T.Limit} (hz : z ∈ T.avoid q) : ¬ (q : ℕ) ∣ orderOf z := by
  have hm : Monotone (fun i => ((T.obj i).avoid q).map (T.incl i)) := by
    rintro i j h _ ⟨x, hx, rfl⟩
    exact ⟨_, (T.reflect h q x).mpr hx, T.compat h x⟩
  obtain ⟨i, x, hx, rfl⟩ := (mem_iSup_of_directed hm.directed_le).mp hz
  rw [orderOf_injective _ (T.inj i)]
  intro hd
  have ho := orderOf_pow_orderOf_div (orderOf_pos x).ne' hd
  have he := (T.obj i).free q _ ((T.obj i).avoid q |>.pow_mem hx (orderOf x / q))
    (orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ho))
  exact q.property.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr he))

private def mark (p : Primes) : Subgroup T.Limit := ⨅ (q : Primes) (_ : q ≠ p), T.avoid q

private lemma incl_mark (i : ℕ) (p : Primes) : (T.obj i).mark p ≤ (T.mark p).comap (T.incl i) := by
  intro x hx
  change T.incl i x ∈ T.mark p
  simp only [mark, mem_iInf]
  intro q hq
  exact (le_iSup (fun j => ((T.obj j).avoid q).map (T.incl j)) i)
    ⟨x, Stage.mem_mark.mp hx q hq, rfl⟩

private lemma order_pos (z : T.Limit) : 0 < orderOf z := by
  obtain ⟨i, x, rfl⟩ := T.represents z
  rw [orderOf_injective _ (T.inj i)]
  exact orderOf_pos _

private lemma isP (p : Primes) : IsPGroup p (T.mark p) := by
  have : Fact (Nat.Prime p) := ⟨p.property⟩
  refine IsPGroup.iff_orderOf.mpr fun x => ?_
  rw [← Subgroup.orderOf_coe]
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (T.order_pos x).ne' ?_⟩
  intro q hq hd
  by_contra hn
  have hx := x.property
  simp only [mark, mem_iInf] at hx
  exact T.avoids ⟨q, hq⟩ (hx _ (fun h => hn (congrArg Subtype.val h))) hd

private lemma maximal (p : Primes) (K : Subgroup T.Limit) (hK : IsPGroup p K)
    (hle : T.mark p ≤ K) : K ≤ T.mark p := by
  intro z hz
  obtain ⟨i, x, rfl⟩ := T.represents z
  simp only [mark, mem_iInf]
  intro q hq
  obtain ⟨j, hij, hj⟩ := T.often ⟨(p, q), Ne.symm hq⟩ i
  have hs := (T.step j).separate
  simp only [hj] at hs
  have hk : (T.obj (j + 1)).mark p ≤ K.comap (T.incl (j + 1)) :=
    (T.incl_mark _ p).trans (comap_mono hle)
  have hg : (T.step j).emb (T.transition i j hij x) ∈ K.comap (T.incl (j + 1)) := by
    rw [mem_comap, ← T.succ hij, T.compat]
    exact hz
  have h := hs _ (hK.comap_of_injective _ (T.inj _)) hk _ hg
  exact (le_iSup (fun n => ((T.obj n).avoid q).map (T.incl n)) i)
    ⟨x, (T.reflect hij q x).mp h, rfl⟩

private def sylow (p : Primes) : Sylow p T.Limit :=
  ⟨T.mark p, T.isP p, T.maximal p⟩

end

end Tower

end FullSylowBasis

@[expose] public section

namespace MathlibExt.GroupTheory.FullSylowBasisLocallySolubleKourovka3Problem12Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 3.12 (Yu. M. Gorchakov). UnsolvedMath
record UM-00700166 (`KOU-3.12`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The Notebook does not define a full Sylow basis; the accepted solution uses Golberg's definition
(Mat. Sb. 36 (1955), Definition 1, as reproduced by Starostin and Eidinov): Sylow `p`-subgroups
`P_p` (maximal `p`-subgroups, Mathlib's `Sylow`), one for each prime, such that the subgroup
generated by the `P_p` with `p ∈ J` is a `J`-group for every finite set `J` of primes, and fullness
means that all `P_p` generate `G`. The stronger convention that also asks `P_p P_q = P_q P_p` is not
covered. Locally finite and locally soluble are stated through finitely generated subgroups.
-/

/-- `P` is a full Sylow basis of `G` in Golberg's sense: `P p` is a Sylow `p`-subgroup (a maximal
`p`-subgroup) for each prime `p`, for every finite set `J` of primes the subgroup generated by the
`P p` with `p ∈ J` is a `J`-group (the orders of its elements have all prime divisors in `J`), and
the `P p` generate `G`. -/
def IsFullSylowBasis {G : Type} [Group G] (P : (p : Nat.Primes) → Sylow p G) : Prop :=
  (∀ J : Finset Nat.Primes, ∀ g ∈ ⨆ (p : Nat.Primes) (_ : p ∈ J), (P p).toSubgroup,
    IsOfFinOrder g ∧ ∀ q : ℕ, q.Prime → q ∣ orderOf g → ∃ p ∈ J, (p : ℕ) = q) ∧
  ⨆ p : Nat.Primes, (P p).toSubgroup = ⊤

/-- Kourovka 3.12 (Yu. M. Gorchakov): a locally finite group with a full Sylow basis is locally
soluble (every finitely generated subgroup is soluble). -/
def fullSylowBasisLocallySoluble : Prop :=
  ∀ (G : Type) [Group G], (∀ H : Subgroup G, H.FG → Finite H) →
    (∃ P : (p : Nat.Primes) → Sylow p G, IsFullSylowBasis P) →
    ∀ H : Subgroup G, H.FG → Group.IsSolvable H

/--
Resolved false: Jayadevan (Theorem 1.1) constructs a countable residually finite, locally finite
group containing `Sym(5)` (hence not locally soluble) that is generated by Sylow subgroups `P₂, P₃,
P₅` with `⟨P_p, P_q⟩` a `{p, q}`-group for `p ≠ q`, a full Sylow basis in Golberg's sense. The 21st
issue of the Kourovka Notebook marks 3.12 solved ("No, not always"; AI solution confirmed by A. A.
Buturlakin). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 3.12 (Yu. M. Gorchakov);
resolution: Achyuth Jayadevan, A nonsoluble residually finite, locally finite group with a full
prime-support Sylow basis, preprint, Zenodo (12 September 2026), Theorem 1.1 with the definition
(1.1) of Section 1: a countable residually finite, locally finite group G with a full Sylow basis
(P_p) for p ∈ {2, 3, 5} and an embedding Sym(5) ↪ G, so G is not locally soluble; an AI solution
confirmed by A. A. Buturlakin, Kourovka Notebook (21st issue), Problem 3.12: No, not always,
https://zenodo.org/records/22721349.
-/
public theorem fullSylowBasisLocallySoluble_refuted : ¬ fullSylowBasisLocallySoluble := by
  intro h
  obtain ⟨T, hT⟩ := FullSylowBasis.exists_tower
  let H := ⨆ p, T.mark p
  let P (p : Nat.Primes) : Sylow p H := (T.sylow p).subtype (le_iSup T.mark p)
  have hf (K : Subgroup H) (hk : K.FG) : Finite K := by
    have : Finite (K.map H.subtype) := T.local_finite _ (by infer_instance)
    exact Finite.of_injective _ (K.equivMapOfInjective H.subtype H.subtype_injective).injective
  have hp : IsFullSylowBasis P := by
    constructor
    · intro J x hx
      have hpos : 0 < orderOf x := by rw [← Subgroup.orderOf_coe]; exact T.order_pos _
      refine ⟨isOfFinOrder_iff_pow_eq_one.mpr ⟨_, hpos, pow_orderOf_eq_one _⟩, ?_⟩
      intro q hq hd
      let r : Nat.Primes := ⟨q, hq⟩
      refine ⟨r, ?_, rfl⟩
      by_contra hn
      have le : (⨆ (p : Nat.Primes) (_ : p ∈ J), (P p).toSubgroup) ≤
          (T.avoid r).subgroupOf H := by
        refine iSup_le fun p => iSup_le fun hj => ?_
        intro y hy
        change y.val ∈ T.mark p at hy
        simp only [FullSylowBasis.Tower.mark, Subgroup.mem_iInf] at hy
        exact hy r (fun he => hn (he.symm ▸ hj))
      exact T.avoids r (show x.val ∈ T.avoid r from le hx) ((Subgroup.orderOf_coe x).symm ▸ hd)
    · apply Subgroup.map_subtype_inj.mp
      rw [Subgroup.map_iSup, Subgroup.map_top, Subgroup.range_subtype]
      exact iSup_congr fun p => Subgroup.map_subgroupOf_eq_of_le (le_iSup T.mark p)
  let L := ⨆ p, (T.obj 0).mark p
  have hle : L ≤ H.comap (T.incl 0) :=
    iSup_le fun p => (T.incl_mark 0 p).trans (Subgroup.comap_mono (le_iSup T.mark p))
  let f : L →* H := ((T.incl 0).comp L.subtype).codRestrict H (fun x => hle x.property)
  have : Group.IsSolvable f.range := h H hf ⟨P, hp⟩ f.range (by infer_instance)
  have hi : Function.Injective f.rangeRestrict := fun _ _ he =>
    Subtype.ext (T.inj 0 (congrArg (fun z : f.range => z.val.val) he))
  exact hT (Group.isSolvable_of_isSolvable_injective hi)

end MathlibExt.GroupTheory.FullSylowBasisLocallySolubleKourovka3Problem12Wanted
