/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Source:
P. Brucker, C. Dhaenens-Flipo, S. Knust, S. A. Kravchenko and F. Werner, "Complexity results
for parallel machine problems with a single server", Journal of Scheduling 5 (2002), 429-457,
doi:10.1002/jos.120 (not read; unverified);
N. G. Hall, C. N. Potts and C. Sriskandarajah, "Parallel machine scheduling with a common
server", Discrete Applied Mathematics 102 (2000), 223-243, doi:10.1016/S0166-218X(99)00206-1
(the model) (not read; unverified);
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
class "Parallel machine problems with a single server" (`P;S1|s_i=1|ΣC_i`, minimal NP-hard in
the strong sense, citing Brucker et al. 2002) (not read; unverified).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletionDefs
import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentSatDecPolyManyOneRedThreeDimensionalAssignment
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# SAT reduces to single-server scheduling with unit setups and total completion time

We encode a matching by `m` groups of numbers of sum `b`. Put `n = b * m` and use `n` machines.
After padding with zeros, each number `a` gives a job of duration `n - m + m * a` including
setup. Add `n` terminal jobs, each too long to precede any other setup in a tight schedule.

The first jobs have total duration `n²`. This is also the largest possible difference between
the sums of two sets of `n` distinct slots in `[0, 2n)`. Applying this to the first jobs and
their immediate successors forces the first jobs to occupy `[0, n)` and the successors to
occupy `[n, 2n)`, without idle time between paired jobs. Thus slot `i` corresponds to a slot
`n + j` with `i + m * a = j + m`. Summing within each residue class modulo `m` gives one
group of sum `b`. Conversely, the partial sums of each group specify the occupied slots of
a chain in its residue class, and the zero padding fills the remaining slots.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion

open Finset MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding

private abbrev Bag := Multiset ℕ

private def bag {ι : Type} [Fintype ι] (a : ι → ℕ) : Bag := ∑ i, {a i}

private theorem bag_get (l : List ℕ) : bag l.get = ↑l := by
  rw [bag, ← List.sum_ofFn]
  change (List.ofFn ((fun x => ({x} : Bag)) ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]
  exact Multiset.sum_map_singleton (l : Bag)

private theorem bag_equiv {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → ℕ} {b : κ → ℕ}
    (h : bag a = bag b) : ∃ e : ι ≃ κ, ∀ i, b (e i) = a i := by
  have count {α : Type} [Fintype α] (f : α → ℕ) (x : ℕ) :
      (bag f).count x = Fintype.card {i // f i = x} := by
    rw [Fintype.card_subtype, card_filter]
    change Multiset.count x (Multiset.map (fun i => ({f i} : Bag)) univ.val).sum = _
    rw [Multiset.count_sum]
    change ∑ i, Multiset.count x ({f i} : Bag) = _
    simp only [Multiset.count_singleton, eq_comm]
  let e (x : ℕ) : {i // a i = x} ≃ {i // b i = x} :=
    Fintype.equivOfCardEq (by rw [← count, ← count, h])
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

private abbrev mass : Bag →+ ℕ := Multiset.sumAddMonoidHom

private theorem mass_bag {ι : Type} [Fintype ι] (a : ι → ℕ) : (bag a).sum = ∑ i, a i := by
  change mass (∑ i, ({a i} : Bag)) = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => Multiset.sum_singleton (a i)

private def positive : Bag →+ Bag where
  toFun s := s.filter (· ≠ 0)
  map_zero' := by simp
  map_add' := by simp

private theorem positive_sum (s : Bag) : (positive s).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | @cons a t ih =>
    by_cases h : a = 0 <;> simp [positive, h] at ih ⊢ <;> omega

private def Packed (b m : ℕ) (s : Bag) : Prop :=
  ∃ rows : Fin m → Bag, (∑ r, rows r) = s ∧ ∀ r, (rows r).sum = b

private def Routed {ι : Type} (m n : ℕ) (a : ι → ℕ) : Prop :=
  ∃ f g : ι ≃ Fin n, ∀ i, (f i).val + m * a i = (g i).val + m

/- A part of size `a` skips `a` slots, filling the interior with fixed points. -/
private theorem row_route (s : Bag) (hp : ∀ a ∈ s, a ≠ 0) :
    ∃ w : ℕ → ℕ, (∑ i ∈ range s.sum, ({w i} : Bag)) =
      s + Multiset.replicate (s.sum - s.card) 0 ∧
      (∑ i ∈ range s.sum, ({i + w i} : Bag)) = ∑ i ∈ range s.sum, ({i + 1} : Bag) ∧
      s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @cons a t ih =>
    obtain ⟨w, hw, he, hl⟩ := ih fun x hx => hp x (Multiset.mem_cons_of_mem hx)
    have ha := hp a (by simp)
    obtain _ | k := a
    · contradiction
    let v (i : ℕ) := if i = 0 then k + 1 else if i < k + 1 then 0 else w (i - (k + 1))
    have htail (i : ℕ) : v (k + 1 + i) = w i := by simp [v]; omega
    have hmid (i : ℕ) (hi : i ∈ range k) : v (i + 1) = 0 := by
      simp [v, mem_range.mp hi]
    refine ⟨v, ?_, ?_, by simp; omega⟩
    · rw [Multiset.sum_cons, sum_range_add, sum_range_succ']
      simp only [htail, hw, show v 0 = k + 1 by simp [v]]
      rw [sum_congr rfl (fun i hi => congrArg (fun x => ({x} : Bag)) (hmid i hi)),
        sum_const, card_range, Multiset.card_cons,
        show k + 1 + t.sum - (t.card + 1) = k + (t.sum - t.card) by omega,
        Multiset.replicate_add, Multiset.nsmul_singleton, ← Multiset.singleton_add]
      ac_rfl
    · rw [Multiset.sum_cons, sum_range_add _ (k + 1) t.sum, sum_range_add _ (k + 1) t.sum,
        sum_range_succ', sum_range_succ (fun i => ({i + 1} : Bag))]
      have shift := congrArg (Multiset.map (k + 1 + ·)) he
      have mapSum (f : ℕ → ℕ) :
          (∑ i ∈ range t.sum, ({f i} : Bag)).map (k + 1 + ·) =
            ∑ i ∈ range t.sum, ({k + 1 + f i} : Bag) := by
        let φ : Bag →+ Bag := ⟨⟨Multiset.map (k + 1 + ·), by simp⟩, by simp⟩
        exact (map_sum φ _ _).trans (sum_congr rfl fun i _ => Multiset.map_singleton _ _)
      rw [mapSum, mapSum] at shift
      simp only [htail, show v 0 = k + 1 by simp [v], zero_add]
      refine congrArg₂ (· + ·) (congrArg (· + ({k + 1} : Bag)) ?_) ?_
      · exact sum_congr rfl fun i hi => by rw [hmid i hi, add_zero]
      · simpa only [add_assoc] using shift

private theorem route_of_pack {ι : Type} [Fintype ι] {a : ι → ℕ} {b m : ℕ} {s : Bag}
    (hp : ∀ x ∈ s, x ≠ 0) (ha : bag a = s + Multiset.replicate (b * m - s.card) 0)
    (h : Packed b m s) : Routed m (b * m) a := by
  obtain ⟨rows, rfl, hb⟩ := h
  have per (r : Fin m) : ∃ w : Fin b → ℕ, ∃ e : Equiv.Perm (Fin b),
      bag w = rows r + Multiset.replicate (b - (rows r).card) 0 ∧
      (∀ i, i.val + w i = (e i).val + 1) ∧ (rows r).card ≤ b := by
    obtain ⟨w, hw, he, hl⟩ := row_route (rows r) fun x hx =>
      hp x (Multiset.mem_sum.mpr ⟨r, mem_univ _, hx⟩)
    rw [hb, ← Fin.sum_univ_eq_sum_range] at hw
    rw [hb, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at he
    rw [hb] at hl
    obtain ⟨e, h⟩ := bag_equiv (a := fun i : Fin b => i.val + w i)
      (b := fun i : Fin b => i.val + 1) he
    exact ⟨fun i => w i.val, e, hw, fun i => (h i).symm, hl⟩
  choose w e hw he hl using per
  let v (p : Fin b × Fin m) := w p.2 p.1
  have hbag : bag a = bag v := by
    rw [ha, bag, Fintype.sum_prod_type, sum_comm]
    change _ = ∑ r, bag (w r)
    simp only [hw, sum_add_distrib, Multiset.card_sum, ← Multiset.nsmul_singleton,
      ← sum_smul, sum_tsub_distrib univ (f := fun _ => b) (g := fun i => (rows i).card)
        (fun i _ => hl i), sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm m b]
  obtain ⟨u, hu⟩ := bag_equiv hbag
  let z (p : Fin b × Fin m) := (e p.2 p.1, p.2)
  have hz : Function.Injective z := by
    rintro ⟨i, r⟩ ⟨j, s⟩ h
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
    exact Prod.ext ((e r).injective h₁) rfl
  let d := Equiv.ofBijective z (Finite.injective_iff_bijective.mp hz)
  refine ⟨u.trans finProdFinEquiv, (u.trans d).trans finProdFinEquiv, fun i => ?_⟩
  rw [← hu]
  change (u i).2.val + m * (u i).1.val + m * w (u i).2 (u i).1 =
    (u i).2.val + m * (e (u i).2 (u i).1).val + m
  rw [add_assoc, ← Nat.mul_add, he, Nat.mul_add, mul_one, add_assoc]

private theorem pack_of_route {ι : Type} [Fintype ι] {a : ι → ℕ} {b m : ℕ} (hm : 0 < m)
    (h : Routed m (b * m) a) : Packed b m (positive (bag a)) := by
  obtain ⟨f, g, h⟩ := h
  let u := (finProdFinEquiv (m := b) (n := m)).trans f.symm
  let d := (u.trans g).trans finProdFinEquiv.symm
  let v (p : Fin b × Fin m) := a (u p)
  have step (p : Fin b × Fin m) : (d p).2 = p.2 ∧ p.1.val + v p = (d p).1.val + 1 := by
    have he := h (u p)
    rw [show f (u p) = finProdFinEquiv p from f.apply_symm_apply _,
      show g (u p) = finProdFinEquiv (d p) from (finProdFinEquiv.apply_symm_apply _).symm]
      at he
    change p.2.val + m * p.1.val + m * v p = (d p).2.val + m * (d p).1.val + m at he
    rw [add_assoc, ← Nat.mul_add, add_assoc, ← Nat.mul_succ] at he
    have hr := congrArg (· % m) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt,
      Nat.mod_eq_of_lt (d p).2.isLt] at hr
    rw [hr] at he
    exact ⟨Fin.ext hr.symm, Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he)⟩
  refine ⟨fun r => positive (bag fun i => v (i, r)), ?_, fun r => ?_⟩
  · rw [← map_sum, bag, ← u.sum_comp (fun i => ({a i} : Bag)), Fintype.sum_prod_type,
      sum_comm]
    rfl
  · let z (i : Fin b) := (d (i, r)).1
    have hz : Function.Injective z := by
      intro i j he
      exact (Prod.mk.inj (d.injective (a₁ := (i, r)) (a₂ := (j, r)) (Prod.ext he
        ((step (i, r)).1.trans (step (j, r)).1.symm)))).1
    let e := Equiv.ofBijective z (Finite.injective_iff_bijective.mp hz)
    have ht : ∑ i : Fin b, (i.val + v (i, r)) = ∑ i, ((e i).val + 1) :=
      sum_congr rfl fun i _ => (step (i, r)).2
    rw [sum_add_distrib, sum_add_distrib, e.sum_comp Fin.val] at ht
    rw [positive_sum, mass_bag]
    simpa using Nat.add_left_cancel ht

/-! ### Saturation of the setup slots -/

private theorem slot_bounds {ι : Type} [Fintype ι] {n : ℕ} (hc : Fintype.card ι = n)
    {t : ι → ℕ} (ht : Function.Injective t) :
    (∑ i ∈ range n, i) ≤ ∑ i, t i ∧
    ((∑ i, t i) ≤ ∑ i ∈ range n, i → ∀ i, t i < n) := by
  let s := univ.image t
  have hs : s.card = n := (card_image_of_injective _ ht).trans (card_univ.trans hc)
  let e := s.orderEmbOfFin hs
  have hle (i : Fin n) : i.val ≤ e i := by
    obtain ⟨i, hi⟩ := i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := e.strictMono (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) h)
  have hsum : (∑ i : Fin n, e i) = ∑ i, t i := by
    calc
      _ = ∑ j ∈ s, j := by
        conv_rhs => rw [← s.image_orderEmbOfFin_univ hs, sum_image e.injective.injOn]
      _ = _ := sum_image ht.injOn
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  have h := sum_le_sum (s := univ) fun i _ => hle i
  refine ⟨h, fun h' i => ?_⟩
  have hi : t i ∈ s := mem_image_of_mem t (mem_univ i)
  rw [← s.image_orderEmbOfFin_univ hs, mem_image] at hi
  obtain ⟨j, hj, he⟩ := hi
  rw [← he, ← (sum_eq_sum_iff_of_le (fun i _ => hle i)).mp (h.antisymm h') j hj]
  exact j.isLt

private theorem slot_equiv {ι : Type} [Fintype ι] {n : ℕ} (hc : Fintype.card ι = n)
    {t : ι → ℕ} (ht : Function.Injective t) (hb : ∀ i, t i < n) :
    ∃ e : ι ≃ Fin n, ∀ i, (e i).val = t i := by
  let f (i : ι) : Fin n := ⟨t i, hb i⟩
  have h : Function.Injective f := fun _ _ he => ht (congrArg Fin.val he)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2
    ⟨h, by simp [hc]⟩), fun _ => rfl⟩

private def first (m n x : ℕ) := n - m - 1 + m * x

private def limit (n : ℕ) := n * (2 * n - 1) + n * n + n * (2 * n + 1)

private def jobs (m n : ℕ) (a : List ℕ) : SingleServerUnitSetupTotalCompletionInstance :=
  (n, a.map (first m n) ++ List.replicate n (2 * n), limit n)

private def process {ι : Type} (m n : ℕ) (a : ι → ℕ) : ι ⊕ ι → ℕ :=
  Sum.elim (fun i => first m n (a i)) (fun _ => 2 * n)

private def Runs {ι : Type} [Fintype ι] (m n : ℕ) (a : ι → ℕ) : Prop :=
  ∃ μ : ι ⊕ ι → Fin n, ∃ t : ι ⊕ ι → ℕ, Function.Injective t ∧
    (∀ i j, i ≠ j → μ i = μ j → t i + 1 + process m n a i ≤ t j ∨
      t j + 1 + process m n a j ≤ t i) ∧ ∑ i, t i ≤ n * (2 * n - 1)

private theorem jobs_iff {m n : ℕ} {a : List ℕ} (hm : m < n) (hl : a.length = n)
    (hs : a.sum = n) : SingleServerUnitSetupTotalCompletionFeasible (jobs m n a) ↔
      Runs m n a.get := by
  let p := process m n a.get
  let l := (jobs m n a).2.1
  have he : bag p = bag l.get := by
    rw [bag_get, bag, Fintype.sum_sum_type]
    let φ : Bag →+ Bag := ⟨⟨Multiset.map (first m n), by simp⟩, by simp⟩
    have hmap : bag (first m n ∘ a.get) = ↑(a.map (first m n)) := by
      change _ = φ (a : Bag)
      rw [← bag_get, bag, bag, map_sum]
      exact sum_congr rfl fun i _ => (Multiset.map_singleton _ _).symm
    change bag (first m n ∘ a.get) + (∑ _ : Fin a.length, ({2 * n} : Bag)) =
      ↑(a.map (first m n) ++ List.replicate n (2 * n))
    rw [hmap, sum_const, card_univ, Fintype.card_fin, hl, Multiset.nsmul_singleton,
      ← Multiset.coe_add, Multiset.coe_replicate]
  obtain ⟨e, he⟩ := bag_equiv he
  have htotal : ∑ i, (1 + p i) = n * n + n * (2 * n + 1) := by
    have h : ∑ i, a.get i = n := by rw [← mass_bag, bag_get]; exact hs
    rw [Fintype.sum_sum_type]
    simp only [p, process, Sum.elim_inl, Sum.elim_inr, first, ← add_assoc,
      show 1 + (n - m - 1) = n - m by omega, sum_add_distrib, ← mul_sum, h, sum_const,
      card_univ, Fintype.card_fin, hl, smul_eq_mul]
    rw [mul_comm m, ← mul_add, Nat.sub_add_cancel hm.le]
    ring
  have budget (t : Fin l.length → ℕ) :
      (∑ j, (t j + 1 + l.get j)) ≤ limit n ↔ ∑ i, t (e i) ≤ n * (2 * n - 1) := by
    rw [← e.sum_comp (fun j => t j + 1 + l.get j)]
    simp only [he, add_assoc, sum_add_distrib, limit] at htotal ⊢
    omega
  change (∃ μ : Fin l.length → Fin n, ∃ t : Fin l.length → ℕ,
    (∀ j k, j ≠ k → t j ≠ t k) ∧ (∀ j k, j ≠ k → μ j = μ k →
      t j + 1 + l.get j ≤ t k ∨ t k + 1 + l.get k ≤ t j) ∧
      (∑ j, (t j + 1 + l.get j)) ≤ limit n) ↔ _
  constructor
  · rintro ⟨μ, t, ht, hd, hc⟩
    refine ⟨μ ∘ e, t ∘ e, fun i j h => by_contra fun h' => ht _ _ (e.injective.ne h') h,
      fun i j h hμ => ?_, (budget t).mp hc⟩
    simpa only [he, p, Function.comp_apply] using hd _ _ (e.injective.ne h) hμ
  · rintro ⟨μ, t, ht, hd, hc⟩
    refine ⟨μ ∘ e.symm, t ∘ e.symm, fun i j h => ht.ne (e.symm.injective.ne h), ?_,
      (budget _).mpr (by simpa using hc)⟩
    intro i j h hμ
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply, he] at hμ ⊢
    exact hd i j (fun hij => h (congrArg e hij)) hμ

private theorem slot_sum (n : ℕ) : (∑ i ∈ range (2 * n), i) = n * (2 * n - 1) := by
  have h := sum_range_id_mul_two (2 * n)
  rw [mul_assoc] at h
  omega

private theorem runs_of_route {ι : Type} [Fintype ι] {m n : ℕ} {a : ι → ℕ}
    (hm : m < n) (h : Routed m n a) : Runs m n a := by
  obtain ⟨f, g, h⟩ := h
  let μ : ι ⊕ ι → Fin n := Sum.elim f f
  let t : ι ⊕ ι → ℕ := Sum.elim (fun i => (f i).val) (fun i => n + (g i).val)
  have ht (i : ι) : t (.inl i) + 1 + process m n a (.inl i) = t (.inr i) := by
    simp only [t, process, Sum.elim_inl, Sum.elim_inr, first]
    have := h i
    omega
  refine ⟨μ, t, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j) he <;> simp only [t, Sum.elim_inl, Sum.elim_inr] at he
    · exact congrArg Sum.inl (f.injective (Fin.ext he))
    · omega
    · omega
    · exact congrArg Sum.inr (g.injective (Fin.ext (Nat.add_left_cancel he)))
  · rintro (i | i) (j | j) hn he <;> obtain rfl := f.injective (a₁ := i) (a₂ := j) he
    · exact (hn rfl).elim
    · exact Or.inl (ht i).le
    · exact Or.inr (ht i).le
    · exact (hn rfl).elim
  · rw [Fintype.sum_sum_type, ← slot_sum, two_mul, sum_range_add]
    apply le_of_eq
    exact congrArg₂ (· + ·) ((f.sum_comp Fin.val).trans (Fin.sum_univ_eq_sum_range id n))
      ((g.sum_comp fun i => n + i.val).trans (Fin.sum_univ_eq_sum_range (n + ·) n))

/- Every first job has a successor, since the terminal jobs occupy distinct machines and
cannot precede anything. The earliest successors are distinct, even before proving tightness. -/
private theorem successors {ι : Type} [Fintype ι] {m n : ℕ} {a : ι → ℕ}
    (hc : Fintype.card ι = n) {μ : ι ⊕ ι → Fin n} {t : ι ⊕ ι → ℕ}
    (ht : Function.Injective t) (hb : ∀ j, t j < 2 * n)
    (hd : ∀ i j, i ≠ j → μ i = μ j → t i + 1 + process m n a i ≤ t j ∨
      t j + 1 + process m n a j ≤ t i) :
    ∃ u : ι → ℕ, Function.Injective u ∧ ∀ i, u i < 2 * n ∧
      t (.inl i) + 1 + first m n (a i) ≤ u i := by
  classical
  have last (i j : ι) (he : μ (.inr i) = μ (.inr j)) : i = j := by
    by_contra hn
    have h := hd _ _ (fun h => hn (Sum.inr.inj h)) he
    simp only [process, Sum.elim_inr] at h
    have := hb (.inr i)
    have := hb (.inr j)
    omega
  have hall := ((Fintype.bijective_iff_injective_and_card (fun i => μ (.inr i))).mpr
    ⟨fun {_ _} => last _ _, by simp [hc]⟩).2
  let P (i : ι) (k : ℕ) := ∃ j, μ (.inl i) = μ j ∧ t (.inl i) < t j ∧ k = t j
  have ex (i : ι) : ∃ k, P i k := by
    obtain ⟨j, he⟩ := hall (μ (.inl i))
    refine ⟨_, .inr j, he.symm, ?_, rfl⟩
    have h := hd _ _ (by simp) he.symm
    simp only [process, Sum.elim_inl, Sum.elim_inr] at h
    have := hb (.inl i)
    omega
  let u i := Nat.find (ex i)
  have hmin (i j : ι) (he : μ (.inl i) = μ (.inl j)) (hl : t (.inl i) < t (.inl j)) :
      u i ≤ t (.inl j) := Nat.find_min' (ex i) ⟨_, he, hl, rfl⟩
  refine ⟨u, ?_, fun i => ?_⟩
  · intro i j he
    obtain ⟨x, hx, hl, htx⟩ := Nat.find_spec (ex i)
    obtain ⟨y, hy, hr, hty⟩ := Nat.find_spec (ex j)
    change u i = _ at htx
    change u j = _ at hty
    obtain rfl := ht (htx.symm.trans (he.trans hty))
    rcases lt_trichotomy (t (.inl i)) (t (.inl j)) with h | h | h
    · have := hmin i j (hx.trans hy.symm) h
      omega
    · exact Sum.inl.inj (ht h)
    · have := hmin j i (hy.trans hx.symm) h
      omega
  · obtain ⟨j, he, h, hj⟩ := Nat.find_spec (ex i)
    change u i = _ at hj
    rw [hj]
    refine ⟨hb _, (hd _ _ (fun he => h.ne (congrArg t he)) he).resolve_right ?_⟩
    omega

private theorem route_of_runs {ι : Type} [Fintype ι] {m n : ℕ} {a : ι → ℕ}
    (hc : Fintype.card ι = n) (hm : m < n) (hs : ∑ i, a i = n) (h : Runs m n a) :
    Routed m n a := by
  obtain ⟨μ, t, ht, hd, hsum⟩ := h
  have hb := (slot_bounds (n := 2 * n) (by simp [hc, two_mul]) ht).2 (by rwa [slot_sum])
  obtain ⟨u, hu, hn⟩ := successors hc ht hb hd
  let v i := t (.inl i)
  let w i := 2 * n - 1 - u i
  have hv : Function.Injective v := fun _ _ h => Sum.inl.inj (ht h)
  have hw : Function.Injective w := by
    intro i j h
    have hi := (hn i).1
    have hj := (hn j).1
    exact hu (by unfold w at h; omega)
  have step (i : ι) (_ : i ∈ univ) : v i + m * a i + w i ≤ n - 1 + m := by
    have hi := hn i
    unfold first at hi
    unfold v w
    omega
  have hle := sum_le_sum step
  have h₁ := slot_bounds hc hv
  have h₂ := slot_bounds hc hw
  have hx := sum_range_id_mul_two n
  have hy : n * (n - 1 + m) = n * (n - 1) + m * n := by ring
  have simplify : ∑ i, (v i + m * a i + w i) = (∑ i, v i) + m * n + ∑ i, w i := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hs]
  have c : ∑ _ : ι, (n - 1 + m) = n * (n - 1) + m * n := by simp [hc, hy]
  rw [simplify, c] at hle
  have ve := h₁.2 (by omega)
  have we := h₂.2 (by omega)
  obtain ⟨f, hf⟩ := slot_equiv hc hv ve
  have hg : Function.Injective (fun i => u i - n) := by
    intro i j h
    have hi := we i
    have hj := we j
    unfold w at hi hj
    change u i - n = u j - n at h
    exact hu (by omega)
  obtain ⟨g, hg⟩ := slot_equiv hc hg (fun i => by have := (hn i).1; omega)
  refine ⟨f, g, fun i => ?_⟩
  have he := (sum_eq_sum_iff_of_le step).mp (by rw [simplify, c]; omega) i (mem_univ _)
  have hi := we i
  have hj := (hn i).1
  rw [hf, hg]
  unfold w at he hi
  omega

private def schedule (b m : ℕ) (l : List ℕ) :=
  jobs m (b * m) (l ++ List.replicate (b * m - l.length) 0)

private theorem schedule_iff {b m : ℕ} {l : List ℕ} (hb : 1 < b) (hm : 0 < m)
    (hs : l.sum = b * m) (hp : ∀ x ∈ l, x ≠ 0) :
    WellFormed (schedule b m l) ∧ SingleServerUnitSetupTotalCompletionFeasible (schedule b m l) ↔
      Packed b m ↑l := by
  let a := l ++ List.replicate (b * m - l.length) 0
  have hlen : l.length ≤ b * m := by
    obtain ⟨_, _, _, hc⟩ := row_route (l : Bag) hp
    rw [← hs]
    exact hc
  have hl : a.length = b * m := by simp [a, hlen]
  have ha : a.sum = b * m := by simp [a, hs]
  have hn : m < b * m := by simpa using Nat.mul_lt_mul_of_pos_right hb hm
  have hbag : bag a.get = (l : Bag) + Multiset.replicate (b * m - l.length) 0 := by
    rw [bag_get, ← Multiset.coe_replicate, Multiset.coe_add]
  rw [and_iff_right (show WellFormed (schedule b m l) from hm.trans hn), schedule,
    jobs_iff hn hl ha]
  constructor
  · intro h
    have hr := route_of_runs ((Fintype.card_fin _).trans hl) hn
      (a := a.get) (by rw [← mass_bag, bag_get]; exact ha) h
    have he : positive (bag a.get) = (l : Bag) := by
      rw [hbag, map_add, ← Multiset.nsmul_singleton, map_nsmul,
        show positive {0} = 0 by change Multiset.filter (· ≠ 0) ({0} : Bag) = _; simp,
        smul_zero, add_zero]
      change Multiset.filter (· ≠ 0) (l : Bag) = _
      apply Multiset.filter_eq_self.mpr
      exact hp
    rw [← he]
    exact pack_of_route hm hr
  · exact fun h => runs_of_route hn (route_of_pack hp hbag h)

/-! ### Codes for a matching

Each allowed cell gives a large complement and three ordinary coordinate tokens. For each
index there are also three marked tokens and three complements of ordinary tokens. The marks
change the low digits by `+1, +4, -5`: only a whole marked triple can replace ordinary tokens.
The displaced ordinary tokens pair with the extra complements. This works even for an index
that occurs in no allowed cell.
-/

private abbrev Cell := ℕ × ℕ × ℕ

private def Valid (q : ℕ) (E : List Cell) : Prop :=
  ∀ t ∈ E, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q

private def Matching (q : ℕ) (E : List Cell) : Prop :=
  ∃ f g : Equiv.Perm (Fin q), ∀ i, (i.val, (f i).val, (g i).val) ∈ E

private def unitSize (q : ℕ) := 128 * (q * (q * q) + 1)
private def capacity (q : ℕ) := 80 * unitSize q + 127
private def token (q k d : ℕ) := 10 * unitSize q + 128 * k + d
private def ordinary (q k : ℕ) := token q k 8
private def red (q x : ℕ) := token q x 9
private def green (q y : ℕ) := token q (q * y) 12
private def blue (q z : ℕ) := token q (q * (q * z)) 3

private def demand (q : ℕ) (t : Cell) :=
  ordinary q t.1 + ordinary q (q * t.2.1) + ordinary q (q * (q * t.2.2))

private def block (q : ℕ) (t : Cell) :=
  [capacity q - demand q t, ordinary q t.1, ordinary q (q * t.2.1),
    ordinary q (q * (q * t.2.2))]

private def extra (q i : ℕ) :=
  [red q i, green q i, blue q i, capacity q - ordinary q i,
    capacity q - ordinary q (q * i), capacity q - ordinary q (q * (q * i))]

private def codes (q : ℕ) (E : List Cell) := E.flatMap (block q) ++ (List.range q).flatMap (extra q)

private def bins (q : ℕ) (E : List Cell) := E.length + 3 * q

private theorem bounds {q i : ℕ} (hi : i < q) :
    i < q * (q * q) ∧ q * i < q * (q * q) ∧ q * (q * i) < q * (q * q) := by
  have hq : 0 < q := by omega
  have h : q ≤ q * q := Nat.le_mul_of_pos_left _ hq
  exact ⟨hi.trans_le (h.trans (Nat.le_mul_of_pos_left _ hq)),
    Nat.mul_lt_mul_of_pos_left (hi.trans_le h) hq,
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hi hq) hq⟩

private theorem token_size {q k d : ℕ} (hk : k < q * (q * q)) (hd : d ≤ 12) :
    10 * unitSize q ≤ token q k d ∧ token q k d < 11 * unitSize q ∧ token q k d % 128 = d := by
  unfold token unitSize
  omega

private theorem ordinary_size {q k : ℕ} (hk : k < q * (q * q)) :
    10 * unitSize q ≤ ordinary q k ∧ ordinary q k < 11 * unitSize q ∧ ordinary q k % 128 = 8 :=
  token_size hk (by decide)

private theorem demand_size {q : ℕ} {t : Cell} (ht : t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q) :
    demand q t < 33 * unitSize q ∧ demand q t % 128 = 24 ∧ demand q t ≤ capacity q := by
  have hx := ordinary_size (bounds ht.1).1
  have hy := ordinary_size (bounds ht.2.1).2.1
  have hz := ordinary_size (bounds ht.2.2).2.2
  unfold demand capacity
  omega

private theorem block_sum {q : ℕ} {t : Cell} (ht : t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q) :
    (block q t).sum = capacity q := by
  have := (demand_size ht).2.2
  unfold demand at this
  simp only [block, demand, List.sum_cons, List.sum_nil]
  omega

private theorem extra_sum {q i : ℕ} (hi : i < q) : (extra q i).sum = 3 * capacity q := by
  have hx := ordinary_size (bounds hi).1
  have hy := ordinary_size (bounds hi).2.1
  have hz := ordinary_size (bounds hi).2.2
  have he : red q i + green q i + blue q i = demand q (i, i, i) := by
    simp only [demand, ordinary, token, red, green, blue]
    omega
  simp only [extra, List.sum_cons, List.sum_nil, capacity]
  simp only [demand] at he
  omega

private theorem codes_sum {q : ℕ} {E : List Cell} (hE : Valid q E) :
    (codes q E).sum = capacity q * bins q E := by
  have flat {α : Type} (l : List α) (f : α → List ℕ) (n : ℕ) (h : ∀ i ∈ l, (f i).sum = n) :
      (l.flatMap f).sum = n * l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons, List.sum_append, h i (by simp), ih (fun j hj => h j (by simp [hj])),
        List.length_cons, Nat.mul_succ, add_comm]
  rw [codes, List.sum_append, flat E _ _ (fun i hi => block_sum (hE i hi)),
    flat (List.range q) _ _ (fun i hi => extra_sum (List.mem_range.mp hi)), List.length_range]
  unfold bins
  ring

private theorem Packed.add {b n m : ℕ} {s t : Bag} (hs : Packed b n s) (ht : Packed b m t) :
    Packed b (n + m) (s + t) := by
  obtain ⟨u, rfl, hu⟩ := hs
  obtain ⟨v, rfl, hv⟩ := ht
  let e : Fin n ⊕ Fin m ≃ Fin (n + m) := finSumFinEquiv
  refine ⟨Sum.elim u v ∘ e.symm, ?_, fun i => ?_⟩
  · unfold Function.comp
    rw [e.symm.sum_comp (Sum.elim u v), Fintype.sum_sum_type]
    rfl
  · unfold Function.comp
    cases e.symm i with
    | inl i => exact hu i
    | inr i => exact hv i

private theorem packed_single {b : ℕ} {s : Bag} (hs : s.sum = b) : Packed b 1 s :=
  ⟨fun _ => s, by simp, fun _ => hs⟩

private theorem packed_sum {ι : Type} (s : Finset ι) (f : ι → Bag) {b n : ℕ}
    (h : ∀ i ∈ s, Packed b n (f i)) : Packed b (n * s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Packed]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.mul_succ, add_comm, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private def pairMark (q k d : ℕ) : Bag :=
  {token q k d} + {capacity q - ordinary q k}

private theorem matched_block {q x y z : ℕ} (hx : x < q) (hy : y < q) (hz : z < q) :
    Packed (capacity q) 4 ((block q (x, y, z) : Bag) + pairMark q x 9 +
      pairMark q (q * y) 12 + pairMark q (q * (q * z)) 3) := by
  have pair (k : ℕ) (hk : k < q * (q * q)) :
      Packed (capacity q) 1 (({ordinary q k} : Bag) + {capacity q - ordinary q k}) := by
    apply packed_single
    rw [Multiset.sum_add, Multiset.sum_singleton, Multiset.sum_singleton]
    have := ordinary_size hk
    unfold capacity
    omega
  have one : Packed (capacity q) 1 (({capacity q - demand q (x, y, z)} : Bag) +
      {token q x 9} + {token q (q * y) 12} + {token q (q * (q * z)) 3}) := by
    apply packed_single
    have h := (demand_size (t := (x, y, z)) ⟨hx, hy, hz⟩).2.2
    simp only [Multiset.sum_add, Multiset.sum_singleton, demand, ordinary, token] at h ⊢
    omega
  have all := ((one.add (pair _ (bounds hx).1)).add (pair _ (bounds hy).2.1)).add
    (pair _ (bounds hz).2.2)
  convert all using 1
  simp only [block, pairMark, ← Multiset.cons_coe, ← Multiset.singleton_add,
    Multiset.coe_nil, add_zero]
  ext i
  simp only [Multiset.count_add]
  omega

private theorem flat_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (l : α → List ℕ) :
    ((List.ofFn f).flatMap l : Bag) = ∑ i, (l (f i) : Bag) := by
  rw [← Multiset.coe_bind, Multiset.bind, Multiset.join, Multiset.map_coe,
    List.map_ofFn, ← List.sum_ofFn]
  rfl

private theorem extra_bag (q : ℕ) :
    ((List.range q).flatMap (extra q) : Bag) =
      (∑ i : Fin q, pairMark q i.val 9) + (∑ i : Fin q, pairMark q (q * i.val) 12) +
        ∑ i : Fin q, pairMark q (q * (q * i.val)) 3 := by
  have r : List.range q = List.ofFn (fun i : Fin q => i.val) := by
    apply List.ext_getElem <;> simp
  rw [r, flat_ofFn, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [extra, pairMark, red, green, blue, ← Multiset.cons_coe, ← Multiset.singleton_add,
    Multiset.coe_nil, add_zero]
  ext j
  simp only [Multiset.count_add]
  omega

private theorem pack_of_matching {q : ℕ} {E : List Cell} (hE : Valid q E)
    (h : Matching q E) : Packed (capacity q) (bins q E) (codes q E) := by
  obtain ⟨f, g, hf⟩ := h
  let t (i : Fin q) : Cell := (i.val, (f i).val, (g i).val)
  have sub : (List.ofFn t : Multiset Cell) ≤ ↑E := by
    refine (Multiset.le_iff_subset (Multiset.coe_nodup.mpr (List.nodup_ofFn.mpr ?_))).mpr ?_
    · exact fun i j he => Fin.ext (congrArg Prod.fst he)
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
      exact hf i
  obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp sub
  let u := s.toList
  have hu : (E : Multiset Cell) = (List.ofFn t : Multiset Cell) + ↑u := by
    rw [show (u : Multiset Cell) = s from Multiset.coe_toList _, hs]
  have hlen := congrArg Multiset.card hu
  simp only [Multiset.card_add, Multiset.coe_card, List.length_ofFn] at hlen
  have hm := packed_sum univ (fun i : Fin q => (block q (t i) : Bag) + pairMark q i.val 9 +
    pairMark q (q * (f i).val) 12 + pairMark q (q * (q * (g i).val)) 3)
    (fun i _ => matched_block i.isLt (f i).isLt (g i).isLt)
  simp only [sum_add_distrib, card_univ, Fintype.card_fin] at hm
  rw [Equiv.sum_comp f (fun i => pairMark q (q * i.val) 12),
    Equiv.sum_comp g (fun i => pairMark q (q * (q * i.val)) 3)] at hm
  have hr : Packed (capacity q) (1 * (univ : Finset (Fin u.length)).card)
      (∑ i, (block q (u.get i) : Bag)) := by
    apply packed_sum
    intro i _
    apply packed_single
    apply block_sum
    apply hE
    change _ ∈ (E : Multiset Cell)
    rw [hu]
    exact Multiset.mem_add.mpr (Or.inr (List.get_mem u i))
  rw [card_univ, Fintype.card_fin, one_mul, ← flat_ofFn, List.ofFn_get] at hr
  rw [show bins q E = 4 * q + u.length by unfold bins; omega, codes,
    ← Multiset.coe_add, ← Multiset.coe_bind, hu, Multiset.add_bind, Multiset.coe_bind,
    Multiset.coe_bind, flat_ofFn, extra_bag]
  convert hm.add hr using 1
  ext i
  simp only [Multiset.count_add]
  omega

/-! ### Reading the marked triples -/

private theorem mark_digits (q i : ℕ) :
    red q i % 128 = 9 ∧ green q i % 128 = 12 ∧ blue q i % 128 = 3 := by
  unfold red green blue token unitSize
  omega

private def Small (q a : ℕ) : Prop :=
  10 * unitSize q ≤ a ∧ (a % 128 = 8 ∨ ∃ i : Fin q,
    a = red q i ∨ a = green q i ∨ a = blue q i)

private def Large (q : ℕ) (E : List Cell) (a : ℕ) : Prop :=
  47 * unitSize q ≤ a ∧ (a % 128 = 119 ∨
    (a % 128 = 103 ∧ ∃ t ∈ E, a + demand q t = capacity q))

private theorem block_digits {q : ℕ} {E : List Cell} (hE : Valid q E) {t : Cell} (ht : t ∈ E)
    {a : ℕ} (ha : a ∈ block q t) :
    (10 * unitSize q ≤ a ∧ a % 128 = 8) ∨ Large q E a := by
  obtain ⟨hx, hy, hz⟩ := hE t ht
  have h := demand_size (hE t ht)
  simp only [block, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · right
    refine ⟨?_, Or.inr ⟨?_, t, ht, Nat.sub_add_cancel h.2.2⟩⟩ <;> unfold capacity unitSize <;>
      unfold capacity unitSize at h <;> omega
  · have := ordinary_size (bounds hx).1
    exact Or.inl ⟨this.1, this.2.2⟩
  · have := ordinary_size (bounds hy).2.1
    exact Or.inl ⟨this.1, this.2.2⟩
  · have := ordinary_size (bounds hz).2.2
    exact Or.inl ⟨this.1, this.2.2⟩

private theorem spare_digit {q k : ℕ} (hk : k < q * (q * q)) :
    47 * unitSize q ≤ capacity q - ordinary q k ∧
      (capacity q - ordinary q k) % 128 = 119 := by
  have h := ordinary_size hk
  unfold capacity unitSize
  unfold unitSize at h
  omega

private theorem code_cases {q : ℕ} {E : List Cell} (hE : Valid q E) {a : ℕ}
    (ha : a ∈ codes q E) : Small q a ∨ Large q E a := by
  simp only [codes, List.mem_append, List.mem_flatMap, List.mem_range] at ha
  rcases ha with ⟨t, ht, ha⟩ | ⟨i, hi, ha⟩
  · exact (block_digits hE ht ha).imp_left fun h => ⟨h.1, Or.inl h.2⟩
  · have spare (k : ℕ) (hk : k < q * (q * q)) : Large q E (capacity q - ordinary q k) :=
      ⟨(spare_digit hk).1, Or.inl (spare_digit hk).2⟩
    simp only [extra, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨(token_size (bounds hi).1 (by decide : 9 ≤ 12)).1,
        Or.inr ⟨⟨i, hi⟩, Or.inl rfl⟩⟩
    · exact Or.inl ⟨(token_size (bounds hi).2.1 le_rfl).1,
        Or.inr ⟨⟨i, hi⟩, Or.inr (Or.inl rfl)⟩⟩
    · exact Or.inl ⟨(token_size (bounds hi).2.2 (by decide : 3 ≤ 12)).1,
        Or.inr ⟨⟨i, hi⟩, Or.inr (Or.inr rfl)⟩⟩
    · exact Or.inr (spare _ (bounds hi).1)
    · exact Or.inr (spare _ (bounds hi).2.1)
    · exact Or.inr (spare _ (bounds hi).2.2)

private theorem code_lower {q : ℕ} {E : List Cell} (hE : Valid q E) {a : ℕ}
    (ha : a ∈ codes q E) : 10 * unitSize q ≤ a := by
  rcases code_cases hE ha with h | h
  · exact h.1
  · exact le_trans (by omega : 10 * unitSize q ≤ 47 * unitSize q) h.1

private theorem small_digit {q a : ℕ} (h : Small q a) :
    a % 128 = 8 ∨ a % 128 = 9 ∨ a % 128 = 12 ∨ a % 128 = 3 := by
  rcases h.2 with hd | ⟨i, hi⟩
  · exact Or.inl hd
  · have hd := mark_digits q i
    rcases hi with rfl | rfl | rfl <;> omega

private theorem row_large {q : ℕ} {E : List Cell} (hE : Valid q E) {s : Bag}
    (hs : ∀ a ∈ s, a ∈ codes q E) (he : s.sum = capacity q) : ∃ a ∈ s, Large q E a := by
  by_contra! hn
  have h (t : Bag) (ht : ∀ a ∈ t, Small q a) :
      t.card * (10 * unitSize q) ≤ t.sum ∧ t.sum % 128 ≤ t.card * 12 := by
    induction t using Multiset.induction_on with
    | empty => simp
    | @cons a t ih =>
      have hr := ih fun x hx => ht x (Multiset.mem_cons_of_mem hx)
      have ha := ht a (by simp)
      have hd := small_digit ha
      have hl := ha.1
      rw [Multiset.card_cons, Multiset.sum_cons, Nat.succ_mul]
      omega
  obtain ⟨hl, hd⟩ := h s fun a ha => (code_cases hE (hs a ha)).resolve_right (hn a ha)
  have hu : 128 ≤ unitSize q := by unfold unitSize; omega
  have hc : s.card ≤ 8 := by
    by_contra! hc
    have := Nat.mul_le_mul_right (10 * unitSize q) hc
    unfold capacity at he
    omega
  rw [he] at hd
  unfold capacity unitSize at hd
  omega

private theorem marked_unique {q : ℕ} {E : List Cell} (hE : Valid q E) {a : ℕ}
    (ha : a % 128 = 12 ∨ a % 128 = 3) : Multiset.count a (codes q E : Bag) ≤ 1 := by
  have h0 : a ∉ E.flatMap (block q) := by
    intro h
    obtain ⟨t, ht, ha'⟩ := List.mem_flatMap.mp h
    rcases block_digits hE ht ha' with ⟨_, hd⟩ | ⟨_, hd | ⟨hd, _⟩⟩ <;> omega
  have hq : 0 < q ∨ q = 0 := by omega
  obtain hq | rfl := hq
  case inr => simp [codes, h0]
  have count (f : Fin q → ℕ) (d : ℕ) (hf : ∀ i, f i < q * (q * q)) (hd : d ≤ 12)
      (hinj : Function.Injective f) : Multiset.count a (∑ i, pairMark q (f i) d) ≤
        if a % 128 = d then 1 else 0 := by
    change Multiset.count a (Multiset.map (fun i => pairMark q (f i) d) univ.val).sum ≤ _
    rw [Multiset.count_sum]
    change (∑ i, Multiset.count a (pairMark q (f i) d)) ≤ _
    have eq (i : Fin q) : Multiset.count a (pairMark q (f i) d) =
        if a = token q (f i) d then 1 else 0 := by
      have hne : a ≠ capacity q - ordinary q (f i) := by
        have h := (spare_digit (hf i)).2
        omega
      simp only [pairMark, Multiset.count_add, Multiset.count_singleton, hne, ↓reduceIte, add_zero]
    simp only [eq, ← card_filter]
    split
    · apply card_le_one.mpr
      intro i hi j hj
      have he := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2
      unfold token at he
      exact hinj (by omega)
    · apply le_of_eq
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro i hi
      have := (mem_filter.mp hi).2
      have := (token_size (hf i) hd).2.2
      omega
  have hmul : Function.Injective (fun i : ℕ => q * i) := fun _ _ => Nat.eq_of_mul_eq_mul_left hq
  have hr := count Fin.val 9 (fun i => (bounds i.isLt).1) (by decide) Fin.val_injective
  have hg := count (fun i => q * i.val) 12 (fun i => (bounds i.isLt).2.1) le_rfl
    (hmul.comp Fin.val_injective)
  have hb := count (fun i => q * (q * i.val)) 3 (fun i => (bounds i.isLt).2.2) (by decide)
    (hmul.comp (hmul.comp Fin.val_injective))
  rw [codes, ← Multiset.coe_add, Multiset.count_add, Multiset.count_eq_zero.mpr h0, extra_bag,
    Multiset.count_add, Multiset.count_add]
  split_ifs at hr hg hb <;> omega

private theorem split_digit {q x y u v : ℕ} (hx : x < q) (hu : u < q)
    (he : x + q * y = u + q * v) : x = u ∧ y = v := by
  have h := congrArg (· % q) he
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hu] at h
  rw [h] at he
  exact ⟨h, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel he)⟩

private theorem demand_eq {q x y z : ℕ} {t : Cell} (hx : x < q) (hy : y < q)
    (ht : t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q)
    (he : red q x + green q y + blue q z = demand q t) : (x, y, z) = t := by
  unfold demand red green blue ordinary token at he
  have h : x + q * (y + q * z) = t.1 + q * (t.2.1 + q * t.2.2) := by
    rw [mul_add, mul_add]
    omega
  obtain ⟨h₁, h₂⟩ := split_digit hx ht.1 h
  obtain ⟨h₃, h₄⟩ := split_digit hy ht.2.1 h₂
  exact Prod.ext h₁ (Prod.ext h₃ h₄)

private theorem marked_pair {q : ℕ} {s : Bag} (hs : ∀ a ∈ s, Small q a)
    (hl : s.sum < 30 * unitSize q) (hd : s.sum % 128 = 127 ∨ s.sum % 128 = 15) :
    ∃ y z : Fin q, s = green q y ::ₘ blue q z ::ₘ 0 := by
  have nonempty (u : Bag) (hu : 0 < u.sum) : ∃ a v, u = a ::ₘ v := by
    by_contra! h
    have h0 : u = 0 := Multiset.eq_zero_of_forall_notMem fun a ha =>
      (Multiset.exists_cons_of_mem ha).elim (h a)
    simp [h0] at hu
  obtain ⟨a, r, rfl⟩ := nonempty s (by omega)
  have ha := hs a (by simp)
  have da := small_digit ha
  rw [Multiset.sum_cons] at hd hl
  obtain ⟨b, t, rfl⟩ := nonempty r (by omega)
  have hb := hs b (by simp)
  have db := small_digit hb
  have ht : t = 0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro c hc
    have h := (hs c (by simp [hc])).1
    obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hc
    simp only [Multiset.sum_cons] at hl
    have := ha.1
    have := hb.1
    omega
  subst t
  simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at hd
  have key : a % 128 = 12 ∧ b % 128 = 3 ∨ a % 128 = 3 ∧ b % 128 = 12 := by omega
  have hg (c : ℕ) (h : Small q c) (d : c % 128 = 12) : ∃ y : Fin q, c = green q y := by
    obtain ⟨y, hy⟩ := h.2.resolve_left (by omega)
    have := mark_digits q y
    exact ⟨y, by omega⟩
  have hb' (c : ℕ) (h : Small q c) (d : c % 128 = 3) : ∃ z : Fin q, c = blue q z := by
    obtain ⟨z, hz⟩ := h.2.resolve_left (by omega)
    have := mark_digits q z
    exact ⟨z, by omega⟩
  rcases key with ⟨h, h'⟩ | ⟨h, h'⟩
  · obtain ⟨y, rfl⟩ := hg a ha h
    obtain ⟨z, rfl⟩ := hb' b hb h'
    exact ⟨y, z, rfl⟩
  · obtain ⟨z, rfl⟩ := hb' a ha h
    obtain ⟨y, rfl⟩ := hg b hb h'
    exact ⟨y, z, Multiset.cons_swap _ _ _⟩

private theorem read_red {q : ℕ} {E : List Cell} (hE : Valid q E) {s : Bag}
    (hs : ∀ a ∈ s, a ∈ codes q E) (he : s.sum = capacity q) (x : Fin q)
    (hx : red q x ∈ s) : ∃ y z : Fin q, (x.val, y.val, z.val) ∈ E ∧
      green q y ∈ s ∧ blue q z ∈ s ∧ ∀ i : Fin q, red q i ∈ s → i = x := by
  obtain ⟨a, ha, hL⟩ := row_large hE hs he
  obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem ha
  have hr := token_size (bounds x.isLt).1 (by decide : 9 ≤ 12)
  have hu : 128 ≤ unitSize q := by unfold unitSize; omega
  change 10 * unitSize q ≤ red q x ∧ red q x < 11 * unitSize q ∧ red q x % 128 = 9 at hr
  obtain ⟨hl, hd⟩ := hL
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem
    ((Multiset.mem_cons.mp hx).resolve_left (by omega))
  simp only [Multiset.sum_cons] at he
  have hcap : capacity q % 128 = 127 := by unfold capacity unitSize; omega
  have hlow : r.sum < 30 * unitSize q := by unfold capacity at he; omega
  have hsmall (c : ℕ) (hc : c ∈ r) : Small q c := by
    refine (code_cases hE (hs c (by simp [hc]))).resolve_right ?_
    intro h
    have := h.1
    obtain ⟨v, rfl⟩ := Multiset.exists_cons_of_mem hc
    rw [Multiset.sum_cons] at hlow
    omega
  have hmod : a % 128 = 119 ∨ a % 128 = 103 := hd.imp_right And.left
  obtain ⟨y, z, rfl⟩ := marked_pair hsmall hlow (by omega)
  simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero] at he
  have hy := (mark_digits q y).2.1
  have hz := (mark_digits q z).2.2
  obtain ⟨hd', t, ht, ha⟩ := hd.resolve_left (by omega)
  have eq := demand_eq x.isLt y.isLt (z := z.val) (hE t ht) (by omega)
  refine ⟨y, z, eq.symm ▸ ht, by simp, by simp, fun i hi => ?_⟩
  have hi' := (mark_digits q i).1
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
  have h : red q i = red q x := by omega
  unfold red token at h
  exact Fin.ext (by omega)

private theorem matching_of_pack {q m : ℕ} {E : List Cell} (hE : Valid q E)
    (h : Packed (capacity q) m (codes q E)) : Matching q E := by
  obtain ⟨rows, he, hb⟩ := h
  have exists_row (x : Fin q) : ∃ i, red q x ∈ rows i := by
    have hx : red q x ∈ (codes q E : Bag) := by
      apply Multiset.mem_coe.mpr
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨x.val, List.mem_range.mpr x.isLt, by simp [extra]⟩)
    rw [← he, Multiset.mem_sum] at hx
    exact ⟨hx.choose, hx.choose_spec.2⟩
  choose r hr using exists_row
  have hs (i : Fin m) (a : ℕ) (ha : a ∈ rows i) : a ∈ codes q E := by
    change a ∈ (codes q E : Bag)
    rw [← he]
    exact Multiset.mem_sum.mpr ⟨i, mem_univ _, ha⟩
  choose f g hfg hf hg hred using fun x => read_red hE (hs (r x)) (hb _) x (hr x)
  have inj (u : Fin q → Fin q) (v : ℕ → ℕ)
      (hv : ∀ i, v i % 128 = 12 ∨ v i % 128 = 3)
      (hu : ∀ i, v (u i) ∈ rows (r i)) : Function.Injective u := by
    intro i j h
    by_cases hij : r i = r j
    · exact hred j i (hij ▸ hr i)
    let a := v (u j)
    have hi : a ∈ rows (r i) := by unfold a; rw [← h]; exact hu i
    have hj : a ∈ rows (r j) := hu j
    have hc := marked_unique hE (hv (u j))
    change Multiset.count a _ ≤ 1 at hc
    rw [← he] at hc
    have hc' : ∑ k, Multiset.count a (rows k) ≤ 1 := by
      change Multiset.count a (Multiset.map rows univ.val).sum ≤ 1 at hc
      rw [Multiset.count_sum] at hc
      exact hc
    have hle := sum_le_sum_of_subset (f := fun k => Multiset.count a (rows k))
      (subset_univ ({r i, r j} : Finset (Fin m)))
    rw [sum_pair hij] at hle
    have := Multiset.count_pos.mpr hi
    have := Multiset.count_pos.mpr hj
    omega
  exact ⟨Equiv.ofBijective f (inj f (green q) (fun i => Or.inl (mark_digits q i).2.1)
    hf).bijective_of_finite, Equiv.ofBijective g (inj g (blue q)
      (fun i => Or.inr (mark_digits q i).2.2) hg).bijective_of_finite, hfg⟩

/-! ### Reading the cube and bounding the output -/

private abbrev Table := List (List (List ℕ))
private abbrev Input := Table × List Cell

private def cells (t : Table) : List Cell :=
  t.zipIdx.flatMap fun x => x.1.zipIdx.flatMap fun y => y.1.zipIdx.flatMap fun z =>
    if decide (z.1 = 0) then [(x.2, y.2, z.2)] else []

private theorem mem_cells (t : Table) (x y z : ℕ) : (x, y, z) ∈ cells t ↔
    ∃ r c, t[x]? = some r ∧ r[y]? = some c ∧ c[z]? = some 0 := by
  simp only [cells, List.mem_flatMap, Prod.exists, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨r, i, hr, c, j, hc, d, k, hd, h⟩
    split at h
    · rename_i hzero
      obtain rfl := of_decide_eq_true hzero
      obtain ⟨rfl, rfl, rfl⟩ := show x = i ∧ y = j ∧ z = k by simpa using h
      exact ⟨r, c, hr, hc, hd⟩
    · contradiction
  · rintro ⟨r, c, hr, hc, hd⟩
    exact ⟨r, x, hr, c, y, hc, 0, z, hd, by simp⟩

private theorem valid_cells {q : ℕ} {t : Table}
    (h : ThreeDimensionalAssignment.WellFormed (q, q, q, t, 1)) : Valid q (cells t) := by
  rintro ⟨x, y, z⟩ hx
  obtain ⟨r, c, hr, hc, hd⟩ := (mem_cells _ _ _ _).mp hx
  have hr' := List.mem_of_getElem? hr
  have hc' := List.mem_of_getElem? hc
  have h₁ : t.length = q := h.1
  have h₂ : r.length = q := h.2.1 r hr'
  have h₃ : c.length = q := h.2.2.1 r hr' c hc'
  simp only [List.getElem?_eq_some_iff, h₁, h₂, h₃] at hr hc hd
  exact ⟨hr.choose, hc.choose, hd.choose⟩

private theorem zero_iff {q : ℕ} {t : Table}
    (h : ThreeDimensionalAssignment.WellFormed (q, q, q, t, 1)) (x y z : Fin q) :
    ThreeDimensionalAssignment.cost (q, q, q, t, 1) (x, y, z) = 0 ↔
      (x.val, y.val, z.val) ∈ cells t := by
  have h₁ : t.length = q := h.1
  have hx : x.val < t.length := h₁.symm ▸ x.isLt
  have h₂ : t[x.val].length = q := h.2.1 _ (List.getElem_mem hx)
  have hy : y.val < t[x.val].length := h₂.symm ▸ y.isLt
  have h₃ : t[x.val][y.val].length = q :=
    h.2.2.1 _ (List.getElem_mem hx) _ (List.getElem_mem hy)
  have hz : z.val < t[x.val][y.val].length := h₃.symm ▸ z.isLt
  rw [mem_cells]
  simp [ThreeDimensionalAssignment.cost, List.getD, List.getElem?_eq_getElem hx,
    List.getElem?_eq_getElem hy, List.getElem?_eq_getElem hz]

private def output (p : Input) :=
  schedule (capacity p.1.length) (bins p.1.length p.2) (codes p.1.length p.2)

private theorem output_iff {q : ℕ} {t : Table} (hq : 0 < q)
    (h : ThreeDimensionalAssignment.WellFormed (q, q, q, t, 1)) :
    singleServerUnitSetupTotalCompletionDec (bitEncode (output (t, cells t))) = true ↔
      Matching q (cells t) := by
  classical
  have hv := valid_cells h
  have hm : 0 < bins q (cells t) := by unfold bins; omega
  have hb : 1 < capacity q := by unfold capacity; omega
  have hp (x : ℕ) (hx : x ∈ codes q (cells t)) : x ≠ 0 := by
    have hl := code_lower hv hx
    unfold unitSize at hl
    omega
  simp only [singleServerUnitSetupTotalCompletionDec, bitDecode_bitEncode, decide_eq_true_eq,
    output, show t.length = q from h.1]
  rw [schedule_iff hb hm (codes_sum hv) hp]
  exact ⟨matching_of_pack hv, pack_of_matching hv⟩

open PolyRaw

private theorem poly_cells : PolyRaw cells := by
  unfold cells
  refine listFlatMapIdx (h := fun t : Table => t) (f := fun _ x => x.1.zipIdx.flatMap
    fun y => y.1.zipIdx.flatMap fun z => if decide (z.1 = 0) then [(x.2, y.2, z.2)] else [])
    PolyRaw.id ?_
  refine listFlatMapIdx (h := fun p : Table × (List (List ℕ) × ℕ) => p.2.1)
    (f := fun p y => y.1.zipIdx.flatMap fun z =>
      if decide (z.1 = 0) then [(p.2.2, y.2, z.2)] else []) (snd.comp fst) ?_
  refine listFlatMapIdx (h := fun p : (Table × (List (List ℕ) × ℕ)) × (List ℕ × ℕ) => p.2.1)
    (f := fun p z => if decide (z.1 = 0) then [(p.1.2.2, p.2.2, z.2)] else []) (snd.comp fst) ?_
  exact PolyRaw.ite ((pair (snd.comp fst) (const 0)).comp natEq)
    (singleton (pair (fst.comp (fst.comp (snd.comp snd)))
      (pair (fst.comp (snd.comp snd)) (snd.comp snd)))) nil

private theorem poly_unit : PolyRaw unitSize :=
  natMul (const 128) (natAdd (natMul PolyRaw.id (natMul PolyRaw.id PolyRaw.id)) (const 1))

private theorem poly_capacity : PolyRaw capacity := natAdd (natMul (const 80) poly_unit) (const 127)

private theorem poly_token {α : Type} [BitstringEncoding α] {q k : α → ℕ} (hq : PolyRaw q)
    (hk : PolyRaw k) (d : ℕ) : PolyRaw fun a => token (q a) (k a) d :=
  natAdd (natAdd (natMul (const 10) (hq.comp poly_unit)) (natMul (const 128) hk)) (const d)

private theorem poly_codes : PolyRaw fun p : Input => codes p.1.length p.2 := by
  apply PolyRaw.append
  · refine listFlatMap (h := fun p : Input => p.2) (f := fun p => block p.1.length) snd ?_
    have q : PolyRaw (fun p : Input × Cell => p.1.1.length) := fst.comp (fst.comp length)
    have x := poly_token q (snd.comp fst) 8
    have y := poly_token q (natMul q (snd.comp (snd.comp fst))) 8
    have z := poly_token q (natMul q (natMul q (snd.comp (snd.comp snd)))) 8
    exact cons (natSub (q.comp poly_capacity) (natAdd (natAdd x y) z))
      (cons x (cons y (singleton z)))
  · refine listFlatMap (h := fun p : Input => List.range p.1.length)
      (f := fun p => extra p.1.length) (fst.comp rangeLength) ?_
    have q : PolyRaw (fun p : Input × ℕ => p.1.1.length) := fst.comp (fst.comp length)
    have x : PolyRaw (fun p : Input × ℕ => p.2) := snd
    have y := natMul q x
    have z := natMul q y
    have c := q.comp poly_capacity
    exact cons (poly_token q x 9) (cons (poly_token q y 12) (cons (poly_token q z 3)
      (cons (natSub c (poly_token q x 8)) (cons (natSub c (poly_token q y 8))
        (singleton (natSub c (poly_token q z 8)))))))

private def size (p : Input) := capacity p.1.length * bins p.1.length p.2

private noncomputable def boundPoly : Polynomial ℕ :=
  let X := Polynomial.X
  let C := Polynomial.C (R := ℕ)
  (C 80 * (C 128 * (X * (X * X) + C 1)) + C 127) * (X + C 3 * X)

private theorem size_bound (p : Input) : size p ≤ boundPoly.eval (bitEncode p).length := by
  have h : p.1.length ≤ (bitEncode p).length ∧ p.2.length ≤ (bitEncode p).length := by
    rw [encode_prod, List.length_append, length_delimit]
    have := length_le_encode_list p.1
    have := length_le_encode_list p.2
    omega
  simp only [size, capacity, bins, unitSize, boundPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  gcongr <;> first | exact h.1 | exact h.2

private theorem poly_copies {f n : Input → ℕ} (hf : PolyRaw f) (hn : PolyRaw n)
    (h : ∀ p, n p ≤ size p) : PolyRaw fun p => List.replicate (n p) (f p) := by
  have hr := PolyRaw.range hn boundPoly fun p => le_trans (h p) (size_bound p)
  exact (listMap (f := fun p _ => f p) hr (fst.comp hf)).congr fun p => by simp [List.map_const']

private theorem poly_output : PolyRaw output := by
  have m : PolyRaw (fun p : Input => bins p.1.length p.2) :=
    natAdd (snd.comp length) (natMul (const 3) (fst.comp length))
  have n : PolyRaw size := natMul (fst.comp (length.comp poly_capacity)) m
  have padding := poly_copies (const 0) (natSub n (poly_codes.comp length))
    (fun _ => Nat.sub_le _ _)
  have terminal := poly_copies (natMul (const 2) n) n (fun _ => le_rfl)
  have costBound : PolyRaw (fun p => limit (size p)) :=
    natAdd (natAdd (natMul n (natSub (natMul (const 2) n) (const 1))) (natMul n n))
      (natMul n (natAdd (natMul (const 2) n) (const 1)))
  have starts := listMap (f := fun p => first (bins p.1.length p.2) (size p))
    (poly_codes.append padding)
    (natAdd (natSub (natSub (fst.comp n) (fst.comp m)) (const 1)) (natMul (fst.comp m) snd))
  exact pair n (pair (starts.append terminal) costBound)

/-- **SAT reduces to PARALLEL MACHINES WITH A SINGLE SERVER, unit setups, total completion time
(`P;S1|s_i=1|ΣC_i`).** The reduction is polynomial-time and preserves the decision on every bit
string.

For the underlying NP-hardness result: Brucker, Dhaenens-Flipo, Knust, Kravchenko and Werner
(2002), as recorded in the Brucker-Knust classification. -/
public theorem satDec_polyManyOneRed_singleServerUnitSetupTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec singleServerUnitSetupTotalCompletionDec := by
  obtain ⟨r, hr, hr'⟩ := ThreeDimensionalAssignment.satDec_reduction_zeroCostPermutations
  have p : PolyRaw (fun i : ThreeDimensionalAssignment.ThreeDimensionalAssignmentInstance =>
      i.2.2.2.1) := snd.comp (snd.comp (snd.comp fst))
  obtain ⟨v, hv, hv'⟩ := ((pair p (p.comp poly_cells)).comp poly_output)
  refine ⟨v ∘ r, hr.comp hv, fun s => ?_⟩
  obtain ⟨q, t, hq, he, h, _, hs⟩ := hr' s
  rw [Function.comp_apply, he, hv', Bool.eq_iff_iff, hs, output_iff hq h]
  simp only [Matching, zero_iff h]

end MetaMathlibExt.Complexity.NPComplete.SingleServerUnitSetupTotalCompletion
