/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysDefs

import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ColorToFourBin
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to the two-machine unit open shop with transportation delays

Use the four-item packing construction for three-colorability. The sum of the minimum
separations forces every job to cross the midpoint of the schedule with equality. After
identifying the two halves, the first machine and the time residue determine a bin.
Each bin has one backward step. The forward steps must exactly offset it.

For `2r` bins of capacity `B`, pad each item by `H = 2rB + 1`, more than the total
unpadded size. An item of size `a` advances by `r(H + a)` and each return job goes back
by `r(4H + B)`. Balancing a column therefore forces both four items and total size `B`.
Conversely, use each bin's partial sums for the starts on its column and fill the gaps
with jobs whose shifted positions agree in the two halves.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal
open UnitFlowShopTransportationDelays (UnitFlowShopTransportationDelaysInstance Job delay)
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open BitstringEncoding ComplexityTheory Finset

private abbrev Slot (N : ℕ) := Fin 2 × Fin N

-- Record the machine of the earlier operation on both sides of the midpoint.
private def Crosses {J : Type} (N : ℕ) (g : J → ℕ) : Prop :=
  ∃ x y : J ≃ Slot N, ∀ j, (x j).1 = (y j).1 ∧ (x j).2.val + g j = N + (y j).2.val

private def Fits {J : Type} (N : ℕ) (g : J → ℕ) : Prop :=
  ∃ u v : J → ℕ, Function.Injective u ∧ Function.Injective v ∧
    ∀ j, u j < 2 * N ∧ v j < 2 * N ∧ (u j + g j ≤ v j ∨ v j + g j ≤ u j)

private theorem fits_iff {i : UnitFlowShopTransportationDelaysInstance} {J : Type}
    (e : J ≃ Job i) {N : ℕ} {g : J → ℕ} (hk : i.2 = 2 * N)
    (hg : ∀ j, 1 + delay i (e j) = g j) :
    UnitOpenShopTransportationDelaysFeasible i ↔ Fits N g := by
  constructor
  · rintro ⟨σ, ⟨h, hd⟩, ht⟩
    refine ⟨σ 0 ∘ e, σ 1 ∘ e, (h.1 0).comp e.injective, (h.1 1).comp e.injective, fun j => ?_⟩
    have := ht 0 (e j)
    have := ht 1 (e j)
    have h' := hd (e j)
    simp only [Function.comp_apply, ← hg]
    omega
  · rintro ⟨u, v, hu, hv, h⟩
    let σ (m : Fin 2) (j : Job i) := if m = 0 then u (e.symm j) else v (e.symm j)
    have sep (j : Job i) : σ 0 j + 1 + delay i j ≤ σ 1 j ∨ σ 1 j + 1 + delay i j ≤ σ 0 j := by
      obtain ⟨j, rfl⟩ := e.surjective j
      simpa [σ, ← hg, Nat.add_assoc] using (h j).2.2
    refine ⟨σ, ⟨⟨?_, ?_, by simp [UnitFlowShopPrecedenceMakespan.Prec]⟩, sep⟩, ?_⟩
    · intro m
      fin_cases m
      · exact hu.comp e.symm.injective
      · exact hv.comp e.symm.injective
    · intro j m k hmk
      have hne : σ 0 j ≠ σ 1 j := by have := sep j; omega
      fin_cases m <;> fin_cases k
      · rfl
      · exact (hne hmk).elim
      · exact (hne hmk.symm).elim
      · rfl
    · intro m j
      have := h (e.symm j)
      unfold σ
      split <;> omega

-- Twice the distance from the center N - 1/2. Opposite slots t, N+t contribute 2N.
private def weight (N t : ℕ) := if t < N then 2 * N - (2 * t + 1) else 2 * t + 1 - 2 * N

private theorem weight_sum {J : Type} [Fintype J] {N : ℕ} (hc : Fintype.card J = 2 * N)
    (u : J → ℕ) (hu : Function.Injective u) (ht : ∀ j, u j < 2 * N) :
    ∑ j, weight N (u j) = N * (2 * N) := by
  let f : J → Fin (N + N) := fun j => ⟨u j, by have := ht j; omega⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ h => hu (congrArg Fin.val h), by simp [hc, two_mul]⟩
  rw [show (∑ j, weight N (u j)) = ∑ i : Fin (N + N), weight N i.val from
    (Equiv.ofBijective f hf).sum_comp (fun i => weight N i.val), Fin.sum_univ_add,
    ← sum_add_distrib]
  trans ∑ _ : Fin N, 2 * N
  · apply sum_congr rfl
    intro i _
    simp only [weight, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> omega
  · simp

private theorem crosses_of_fits {J : Type} [Fintype J] {N : ℕ} {g : J → ℕ}
    (hc : Fintype.card J = 2 * N) (hs : ∑ j, g j = N * (2 * N))
    (h : Fits N g) : Crosses N g := by
  obtain ⟨u, v, hu, hv, ht⟩ := h
  have hle (j : J) (_ : j ∈ univ) : 2 * g j ≤ weight N (u j) + weight N (v j) := by
    have := ht j
    unfold weight
    split_ifs <;> omega
  have eq := (sum_eq_sum_iff_of_le hle).mp (by
    rw [← mul_sum, hs, sum_add_distrib, weight_sum hc u hu (fun j => (ht j).1),
      weight_sum hc v hv (fun j => (ht j).2.1), two_mul])
  have sep (j : J) : (u j < N ∧ N ≤ v j ∧ u j + g j = v j) ∨
      (v j < N ∧ N ≤ u j ∧ v j + g j = u j) := by
    have := ht j
    have he := eq j (mem_univ _)
    unfold weight at he
    split_ifs at he <;> omega
  let dir (j : J) : Fin 2 := if u j < N then 0 else 1
  let x (j : J) : Slot N := (dir j, ⟨min (u j) (v j), by have := sep j; omega⟩)
  let y (j : J) : Slot N := (dir j, ⟨max (u j) (v j) - N, by have := ht j; omega⟩)
  have card : Fintype.card J = Fintype.card (Slot N) := by simp [hc, Slot]
  have inj (f : J → Slot N) (hf : ∀ j, (f j).1 = dir j)
      (he : (∀ j, (f j).2.val = min (u j) (v j)) ∨
        (∀ j, (f j).2.val = max (u j) (v j) - N)) : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, card⟩
    intro i j hij
    have hd := congrArg Prod.fst hij
    rw [hf, hf] at hd
    have ht' := congrArg (fun a : Slot N => a.2.val) hij
    have si := sep i
    have sj := sep j
    unfold dir at hd
    suffices u i = u j ∨ v i = v j from this.elim (@hu i j) (@hv i j)
    rcases he with he | he <;> have := he i <;> have := he j <;> split_ifs at hd <;> omega
  refine ⟨Equiv.ofBijective x (inj x (fun _ => rfl) (.inl fun _ => rfl)),
    Equiv.ofBijective y (inj y (fun _ => rfl) (.inr fun _ => rfl)), fun j => ⟨rfl, ?_⟩⟩
  change min (u j) (v j) + g j = N + (max (u j) (v j) - N)
  have := sep j
  omega

private theorem fits_of_crosses {J : Type} {N : ℕ} {g : J → ℕ} (h : Crosses N g) :
    Fits N g := by
  obtain ⟨x, y, h⟩ := h
  let u (m : Fin 2) (j : J) := if (x j).1 = m then (x j).2.val else N + (y j).2.val
  have inj (m) : Function.Injective (u m) := by
    intro i j hij
    have hi := (h i).1
    have hj := (h j).1
    unfold u at hij
    split_ifs at hij
    · exact x.injective (Prod.ext (by omega) (Fin.ext hij))
    · omega
    · omega
    · exact y.injective (Prod.ext (by omega) (Fin.ext (by omega)))
  refine ⟨u 0, u 1, inj 0, inj 1, fun j => ?_⟩
  have := (h j).2
  unfold u
  split_ifs <;> omega

-- An item moves forward by r times its padded size, a return job moves backward by
-- r * D, and a filler stays put. Each of the 2r columns has D + 1 available slots.
private abbrev Active (as : List ℕ) (p : ℕ) := Fin as.length ⊕ Fin p

private def gaps (as : List ℕ) (p r H N k : ℕ) : Active as p ⊕ Fin k → ℕ
  | .inl (.inl i) => N + r * (H + as.get i)
  | .inl (.inr _) => r
  | .inr _ => N

private def shop (as : List ℕ) (p r H N k : ℕ) : UnitFlowShopTransportationDelaysInstance :=
  (as.map (fun a => N + r * (H + a) - 1) ++ List.replicate p (r - 1) ++
    List.replicate k (N - 1), 2 * N)

private theorem shop_iff (as : List ℕ) (p r H N k : ℕ) (hr : 0 < r) (hn : 0 < N) :
    UnitOpenShopTransportationDelaysFeasible (shop as p r H N k) ↔
      Fits N (gaps as p r H N k) := by
  have len : as.length + p + k = (shop as p r H N k).1.length := by simp [shop, add_assoc]
  let e : Active as p ⊕ Fin k ≃ Job (shop as p r H N k) :=
    ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).trans (finCongr len)
  refine fits_iff e rfl ?_
  rintro ((i | i) | i)
  · change 1 + (shop as p r H N k).1[i.val]'(by omega) = N + r * (H + as.get i)
    simp [shop, i.isLt]
    omega
  · change 1 + (shop as p r H N k).1[as.length + i.val]'(by omega) = r
    simp [shop, i.isLt]
    omega
  · change 1 + (shop as p r H N k).1[as.length + p + i.val]'(by omega) = N
    simp [shop, List.getElem_append]
    split_ifs <;> omega

private theorem sum_get (as : List ℕ) : ∑ i, as.get i = as.sum := by
  rw [← Fin.sum_ofFn, List.ofFn_get]

private theorem separated {as : List ℕ} {p r B H D N k : ℕ}
    (hl : as.length = 4 * p) (hs : as.sum = p * B) (hd : D = 4 * H + B)
    (hn : N = r * D + r) (hk : 5 * p + k = 2 * N)
    (h : Fits N (gaps as p r H N k)) : Crosses N (gaps as p r H N k) := by
  refine crosses_of_fits ?_ ?_ h
  · simp only [Active, Fintype.card_sum, Fintype.card_fin, hl]
    omega
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [gaps, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, sum_get, hl, hs]
    rw [← hk, hn, hd]
    ring

private def column {N r : ℕ} (hr : 0 < r) (x : Slot N) : Slot r :=
  (x.1, ⟨x.2.val % r, Nat.mod_lt _ hr⟩)

private theorem pack_of_crosses {as : List ℕ} {p r B H D N k : ℕ} (hp : p = 2 * r)
    (hr : 0 < r) (hs : as.sum = p * B) (hh : H = p * B + 1) (hd : D = 4 * H + B)
    (hn : N = r * D + r) (h : Crosses N (gaps as p r H N k)) : ExactFourBin p B as := by
  obtain ⟨x, y, h⟩ := h
  have pos (i : Fin as.length) :
      (y (.inl (.inl i))).2.val = (x (.inl (.inl i))).2.val + r * (H + as.get i) := by
    have := (h (.inl (.inl i))).2
    simp only [gaps] at this
    omega
  have neg (b : Fin p) : (x (.inl (.inr b))).2.val = (y (.inl (.inr b))).2.val + r * D := by
    have := (h (.inl (.inr b))).2
    simp only [gaps] at this
    omega
  have stay (i : Fin k) : x (.inr i) = y (.inr i) := by
    have := (h (.inr i)).2
    simp only [gaps] at this
    exact Prod.ext (h _).1 (Fin.ext (by omega))
  have col (j) : column hr (x j) = column hr (y j) := by
    refine Prod.ext (h j).1 (Fin.ext ?_)
    change (x j).2.val % r = (y j).2.val % r
    rcases j with (i | b) | i
    · rw [pos, Nat.add_mul_mod_self_left]
    · rw [neg, Nat.add_mul_mod_self_left]
    · rw [stay]
  -- Every return ends at height zero. Thus their columns are all distinct.
  let f (b : Fin p) := column hr (y (.inl (.inr b)))
  have low (b : Fin p) : (f b).2.val = (y (.inl (.inr b))).2.val :=
    Nat.mod_eq_of_lt (by have := neg b; omega)
  have hf : Function.Injective f := by
    intro b c he
    have ht := (low b).symm.trans ((congrArg (fun z : Slot r => z.2.val) he).trans (low c))
    have hfst := congrArg Prod.fst he
    exact Sum.inr.inj (Sum.inl.inj (y.injective (Prod.ext hfst (Fin.ext ht))))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, by simp [Slot, hp]⟩)
  let bin (i : Fin as.length) := e.symm (column hr (x (.inl (.inl i))))
  have balance (b : Fin p) :
      ∑ i ∈ univ.filter (fun i => bin i = b), (H + as.get i) = D := by
    let t (s : Slot N) := if e.symm (column hr s) = b then s.2.val else 0
    have eq := (x.sum_comp t).trans (y.sum_comp t).symm
    have item (i : Fin as.length) : t (y (.inl (.inl i))) = t (x (.inl (.inl i))) +
        (if bin i = b then r * (H + as.get i) else 0) := by
      unfold t bin
      rw [← col, pos]
      split <;> simp
    have back (a : Fin p) : t (x (.inl (.inr a))) = t (y (.inl (.inr a))) +
        (if a = b then r * D else 0) := by
      have ha : e.symm (column hr (y (.inl (.inr a)))) = a := e.symm_apply_apply a
      unfold t
      rw [col, ha, neg]
      split <;> simp
    simp only [Fintype.sum_sum_type, item, back, stay, sum_add_distrib, sum_ite_eq',
      mem_univ, ite_true] at eq
    apply Nat.eq_of_mul_eq_mul_left hr
    rw [mul_sum, sum_filter]
    omega
  have sizes (b : Fin p) : (univ.filter fun i => bin i = b).card = 4 ∧
      ∑ i ∈ univ.filter (fun i => bin i = b), as.get i = B := by
    have eq := balance b
    rw [sum_add_distrib, sum_const, smul_eq_mul, hd] at eq
    have le := sum_le_univ_sum_of_nonneg (s := univ.filter fun i => bin i = b)
      (fun i => Nat.zero_le (as.get i))
    rw [sum_get, hs] at le
    have hB := Nat.mul_le_mul_right B (show 1 ≤ p by omega)
    let c := (univ.filter fun i => bin i = b).card
    change c * H + _ = 4 * H + B at eq
    have he : c = 4 := by
      rcases lt_trichotomy c 4 with lt | eq | gt
      · have := Nat.mul_le_mul_right H (show c ≤ 3 by omega)
        omega
      · exact eq
      · have := Nat.mul_le_mul_right H (show 5 ≤ c by omega)
        omega
    exact ⟨he, by rw [he] at eq; omega⟩
  exact ⟨bin, fun b => (sizes b).1, fun b => (sizes b).2⟩

private theorem enumerate_pack {as : List ℕ} {p B : ℕ} (h : ExactFourBin p B as) :
    ∃ e : Fin p × Fin 4 ≃ Fin as.length, ∀ b, ∑ i, as.get (e (b, i)) = B := by
  obtain ⟨bin, card, total⟩ := h
  let f (b : Fin p) : Fin 4 ≃ {i // bin i = b} := Fintype.equivOfCardEq
    (by rw [Fintype.card_fin, Fintype.card_subtype, card])
  refine ⟨((Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight f)).trans
    (Equiv.sigmaFiberEquiv bin), fun b => ?_⟩
  change ∑ i, as.get (f b i).val = B
  rw [(f b).sum_comp (fun i => as.get i.val), ← total b]
  exact (sum_subtype _ (by simp) _).symm

-- Complete a partial assignment to a bijection by filling the unused slots.
private theorem extend_slots {A : Type} [Fintype A] {N k : ℕ} (t : A → Slot N)
    (ht : Function.Injective t) (hk : Fintype.card A + k = 2 * N) :
    ∃ e : A ⊕ Fin k ≃ Slot N, ∀ a, e (.inl a) = t a := by
  classical
  let f := Equiv.ofInjective t ht
  let g : Fin k ≃ ↥(Set.range t)ᶜ := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_compl_set, ← Fintype.card_congr f]
    simp only [Slot, Fintype.card_prod, Fintype.card_fin]
    omega)
  exact ⟨(f.sumCongr g).trans (Equiv.sumCompl (· ∈ Set.range t)), fun _ => rfl⟩

private theorem crosses_of_pack {as : List ℕ} {p r B H D N k : ℕ}
    (hp : p = 2 * r) (hr : 0 < r) (hh : 0 < H) (hd : D = 4 * H + B)
    (hn : N = r * D + r) (hk : 5 * p + k = 2 * N) (h : ExactFourBin p B as) :
    Crosses N (gaps as p r H N k) := by
  obtain ⟨e, total⟩ := enumerate_pack h
  let c : Fin p ≃ Slot r := Fintype.equivOfCardEq (by simp [Slot, hp])
  let a (b : Fin p) (i : ℕ) := if h : i < 4 then as.get (e (b, ⟨i, h⟩)) else 0
  let height (b : Fin p) (i : ℕ) := ∑ j ∈ range i, (H + a b j)
  have step (b i) : height b (i + 1) = height b i + (H + a b i) := sum_range_succ _ i
  have mono (b) : StrictMono (height b) := strictMono_nat_of_lt_succ fun i => by
    rw [step]; omega
  have top (b) : height b 4 = D := by
    unfold height
    rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, hd, ← total b,
      sum_fin_eq_sum_range (fun i => as.get (e (b, i)))]
  let loc (b : Fin p) (i : Fin 5) : Slot N :=
    ((c b).1, ⟨(c b).2.val + r * height b i.val, by
      have := Nat.mul_le_mul_left r ((mono b).monotone (show i.val ≤ 4 by omega))
      rw [top] at this
      omega⟩)
  have col (b i) : column hr (loc b i) = c b := by
    refine Prod.ext rfl (Fin.ext ?_)
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (c b).2.isLt)
  have inj : Function.Injective (fun z : Fin p × Fin 5 => loc z.1 z.2) := by
    rintro ⟨b, i⟩ ⟨d, j⟩ (he : loc b i = loc d j)
    have hbd : b = d := c.injective (by rw [← col b i, ← col d j, he])
    subst d
    have he' := congrArg (fun s : Slot N => s.2.val) he
    change (c b).2.val + r * height b i.val = (c b).2.val + r * height b j.val at he'
    exact Prod.ext rfl (Fin.ext ((mono b).injective
      (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel he'))))
  obtain ⟨s, hs⟩ := extend_slots (k := k) _ inj (by
    simp only [Fintype.card_prod, Fintype.card_fin]; omega)
  -- Within each column cycle through the four items, then return to height zero.
  let idx : Active as p ≃ Fin p × Fin 5 :=
    ((e.symm.sumCongr (Equiv.prodUnique (Fin p) (Fin 1)).symm).trans
      (Equiv.prodSumDistrib _ _ _).symm).trans ((Equiv.refl _).prodCongr finSumFinEquiv)
  let rot : Equiv.Perm (Fin p × Fin 5) := (Equiv.refl _).prodCongr (finRotate 5)
  refine ⟨(idx.sumCongr (Equiv.refl _)).trans s,
    ((idx.trans rot).sumCongr (Equiv.refl _)).trans s, ?_⟩
  rintro ((j | b) | i)
  · obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective j
    have idxi : idx (.inl (e (b, i))) = (b, i.castSucc) := by
      change (fun z : Fin p × Fin 4 => (z.1, z.2.castSucc)) (e.symm (e (b, i))) = _
      rw [e.symm_apply_apply]
    have rot_i : ∀ i : Fin 4, finRotate 5 i.castSucc = i.succ := by decide
    change (s (.inl (idx (.inl (e (b, i)))))).1 = (s (.inl (rot (idx (.inl (e (b, i))))))).1 ∧ _
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, idxi, rot,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, rot_i, hs, gaps]
    refine ⟨rfl, ?_⟩
    change (c b).2.val + r * height b i.val + _ = N + ((c b).2.val + r * height b (i.val + 1))
    rw [step, show a b i.val = as.get (e (b, i)) by simp [a]]
    ring
  · have idxb : idx (.inr b) = (b, Fin.last 4) := rfl
    change (s (.inl (idx (.inr b)))).1 = (s (.inl (rot (idx (.inr b))))).1 ∧ _
    simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, idxb, rot,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, finRotate_last, hs, gaps]
    refine ⟨rfl, ?_⟩
    change (c b).2.val + r * height b 4 + r = N + ((c b).2.val + r * height b 0)
    rw [top, show height b 0 = 0 by simp [height]]
    omega
  · exact ⟨rfl, Nat.add_comm _ _⟩

private def buildShop (r B : ℕ) (as : List ℕ) : UnitFlowShopTransportationDelaysInstance :=
  let H := 2 * r * B + 1
  let N := r * (4 * H + B) + r
  shop as (2 * r) r H N (2 * N - 5 * (2 * r))

private theorem buildShop_iff {as : List ℕ} {r B : ℕ} (hr : 0 < r)
    (hl : as.length = 4 * (2 * r)) (hs : as.sum = 2 * r * B) :
    UnitOpenShopTransportationDelaysFeasible (buildShop r B as) ↔ ExactFourBin (2 * r) B as := by
  let H := 2 * r * B + 1
  let D := 4 * H + B
  let N := r * D + r
  have hD : 4 ≤ D := by unfold D H; omega
  have hk : 5 * (2 * r) + (2 * N - 5 * (2 * r)) = 2 * N := by
    have := Nat.mul_le_mul_left r hD
    unfold N
    omega
  unfold buildShop
  rw [shop_iff as (2 * r) r H N _ hr (by unfold N; omega)]
  exact ⟨fun h => pack_of_crosses (D := D) rfl hr hs rfl rfl rfl
    (separated hl hs rfl rfl hk h),
    fun h => fits_of_crosses (crosses_of_pack (D := D) rfl hr (by unfold H; omega)
      rfl rfl hk h)⟩

private abbrev Edges := List (ℕ × ℕ)
private abbrev Triple := ℕ × ℕ × ℕ

-- Count the coordinates of the coloring construction by summing arbitrary weights.
-- The grid coordinates occur twice, the edge coordinates three times.
private def score (f g h : ℕ → ℕ) (t : Triple) := f t.1 + g t.2.1 + h t.2.2

private theorem blocks (m n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (m * n), f i = ∑ e ∈ range m, ∑ v ∈ range n, f (e * n + v) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, sum_range_add, sum_range_succ, ih]

private theorem cycle_sum (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range m, f ((i + 1) % m) = ∑ i ∈ range m, f i := by
  cases m with
  | zero => simp
  | succ m =>
    rw [sum_range_succ, sum_range_succ' f, Nat.mod_self]
    congr 1
    exact sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ (mem_range.mp hi))]

private theorem mapped_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

private theorem grid_sum (n m : ℕ) (t : ℕ → ℕ → Triple) (w : Triple → ℕ) :
    (((List.range n).flatMap fun v => (List.range m).map (t v)).map w).sum =
      ∑ e ∈ range m, ∑ v ∈ range n, w (t v e) := by
  rw [sum_comm]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
      List.sum_append, ih, List.map_map, mapped_range, sum_range_succ]
    rfl

private theorem port_sum {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v)
    (z c : ℕ) (f g h a : ℕ → ℕ) :
    (∑ w ∈ range n, score f g h (if w = u then (z, z + c, a w)
      else if w = v then (z + 1, z + c, a w)
      else (z + 3 + dummyRank u v w, z + 3 + dummyRank u v w, a w))) =
      f z + f (z + 1) + 2 * g (z + c) +
        (∑ i ∈ range (n - 2), (f (z + 3 + i) + g (z + 3 + i))) + ∑ w ∈ range n, h (a w) := by
  let s := ((range n).erase u).erase v
  have mem (i) : i ∈ s ↔ i ≠ v ∧ i ≠ u ∧ i < n := by simp [s]
  have h₁ : u ∈ range n := mem_range.mpr hu
  have h₂ : v ∈ (range n).erase u := mem_erase.mpr ⟨hne.symm, mem_range.mpr hv⟩
  have maps : Set.MapsTo (dummyRank u v) s (range (n - 2)) := by
    intro i hi
    have := (mem i).mp hi
    apply mem_range.mpr
    unfold dummyRank
    split_ifs <;> omega
  have inj : Set.InjOn (dummyRank u v) s := by
    intro i hi j hj hij
    have := (mem i).mp hi
    have := (mem j).mp hj
    unfold dummyRank at hij
    split_ifs at hij <;> omega
  have onto := surjOn_of_injOn_of_card_le _ maps inj (by
    simp only [s, card_erase_of_mem h₂, card_erase_of_mem h₁, card_range]; omega)
  let b (w : ℕ) := if w = u then f z + g (z + c) else if w = v then f (z + 1) + g (z + c)
    else f (z + 3 + dummyRank u v w) + g (z + 3 + dummyRank u v w)
  have hb : ∑ w ∈ s, b w = ∑ i ∈ range (n - 2), (f (z + 3 + i) + g (z + 3 + i)) := by
    refine sum_of_injOn _ inj maps (fun i hi he => (he (onto hi)).elim) ?_
    intro i hi
    simp [b, (mem i).mp hi |>.1, (mem i).mp hi |>.2.1]
  trans ∑ w ∈ range n, (b w + h (a w))
  · apply sum_congr rfl
    intro w _
    unfold b
    split_ifs <;> rfl
  rw [sum_add_distrib, ← sum_erase_add _ b h₁, ← sum_erase_add _ b h₂, hb]
  simp [b, hne.symm]
  omega

private def gridVal (n e v c : ℕ) := 3 * (e * n + v) + c
private def edgeVal (n m e : ℕ) := 3 * n * m + e * (n + 1)

private theorem color_sum (n : ℕ) (es : Edges) (hn : 3 ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (c : ℕ) (f g h : ℕ → ℕ) :
    let m := es.length
    let w := score f g h
    ((freeTriples n m c).map w).sum + ((passTriples n m c).map w).sum +
      ((absorbTriples n m c).map w).sum + ((portTriples n es c).map w).sum +
      (∑ e ∈ range m, ∑ j ∈ range 3, g (edgeVal n m e + j)) =
    2 * (∑ i ∈ range (m * n), (f (3 * i + c) + g (3 * i + c) + h (3 * i + c))) +
      (∑ e ∈ range m, ∑ j ∈ range (n + 1),
        (f (edgeVal n m e + j) + g (edgeVal n m e + j) + h (edgeVal n m e + j))) +
      3 * ∑ e ∈ range m, g (edgeVal n m e + c) := by
  dsimp only
  have ha : ((absorbTriples n es.length c).map (score f g h)).sum =
      ∑ e ∈ range es.length, ∑ v ∈ range n,
        (f (gridVal n e v c) + g (gridVal n e v c) + h (gridVal n e v c)) := by
    rw [absorbTriples, grid_sum]
    simp only [score, sum_add_distrib, gridVal]
    rw [cycle_sum es.length (fun e => ∑ v ∈ range n, g (3 * (e * n + v) + c))]
  rw [ha, freeTriples, List.map_map, mapped_range, passTriples, grid_sum,
    portTriples, grid_sum, blocks es.length n, mul_sum, mul_sum]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun e hei => ?_
  have hi := mem_range.mp hei
  have hv := he es[e] (List.getElem_mem hi)
  rw [List.getD_eq_getElem _ _ hi]
  erw [port_sum hv.1 hv.2.1 hv.2.2 (edgeVal n es.length e) c f g h
    (fun v => gridVal n e v c)]
  have split (a : ℕ → ℕ) : ∑ i ∈ range (n + 1), a i =
      (∑ i ∈ range 3, a i) + ∑ i ∈ range (n - 2), a (3 + i) := by
    rw [← sum_range_add, show 3 + (n - 2) = n + 1 by omega]
  simp only [Function.comp_apply, score, gridVal, edgeVal, sum_add_distrib]
  rw [split (fun i => f (3 * n * es.length + e * (n + 1) + i)),
    split (fun i => g (3 * n * es.length + e * (n + 1) + i)), sum_range_succ _ n]
  simp only [sum_range_succ, sum_range_zero, zero_add, add_zero, add_assoc]
  omega

private theorem triple_sum (n : ℕ) (es : Edges) (hn : 3 ≤ n)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (f g h : ℕ → ℕ) :
    let F := fun i => f i + g i + h i
    ((colorTriples n es).map (fun t => score f g h t)).sum +
      (∑ i ∈ range (3 * n * es.length), F i) =
      3 * ∑ i ∈ range ((4 * n + 1) * es.length), F i := by
  let m := es.length
  have grid (a : ℕ → ℕ) : ∑ i ∈ range (3 * n * es.length), a i =
      (∑ i ∈ range (es.length * n), a (3 * i + 0)) +
      (∑ i ∈ range (es.length * n), a (3 * i + 1)) +
      (∑ i ∈ range (es.length * n), a (3 * i + 2)) := by
    rw [show 3 * n * es.length = es.length * n * 3 by ring, blocks]
    simp only [sum_range_succ, sum_range_zero, zero_add, sum_add_distrib, mul_comm _ 3]
  have extra : ∑ e ∈ range m, ∑ j ∈ range 3, g (edgeVal n m e + j) =
      (∑ e ∈ range m, g (edgeVal n m e + 0)) + (∑ e ∈ range m, g (edgeVal n m e + 1)) +
      (∑ e ∈ range m, g (edgeVal n m e + 2)) := by
    simp only [sum_range_succ, sum_range_zero, zero_add, sum_add_distrib]
  have h0 := color_sum n es hn he 0 f g h
  have h1 := color_sum n es hn he 1 f g h
  have h2 := color_sum n es hn he 2 f g h
  dsimp only at h0 h1 h2 ⊢
  change ((colorTriples n es).map (score f g h)).sum + _ = _
  simp only [colorTriples, List.map_append, List.sum_append]
  rw [show (4 * n + 1) * es.length = 3 * n * es.length + es.length * (n + 1) by ring,
    sum_range_add, blocks es.length (n + 1), grid]
  simp only [m, edgeVal, add_assoc] at extra h0 h1 h2 ⊢
  omega

private theorem count_coord (ts : List Triple) (q cut : ℕ) (coord : Triple → ℕ)
    (h : ∀ f : ℕ → ℕ, (ts.map (fun t => f (coord t))).sum + (∑ i ∈ range cut, f i) =
      3 * ∑ i ∈ range q, f i) :
    (∀ t ∈ ts, coord t < q) ∧
      ∀ i < q, (ts.filter (fun t => decide (coord t = i))).length = if i < cut then 2 else 3 := by
  have count (i : ℕ) : (ts.filter (fun t => decide (coord t = i))).length +
      (if i < cut then 1 else 0) = 3 * (if i < q then 1 else 0) := by
    have aux (l : List Triple) : (l.filter (fun t => decide (coord t = i))).length =
        (l.map fun t => if coord t = i then 1 else 0).sum := by
      induction l with
      | nil => rfl
      | cons t l ih => by_cases ht : coord t = i <;> simp [ht, ih, add_comm]
    rw [aux]
    simpa using h (fun x => if x = i then 1 else 0)
  constructor
  · intro t ht
    by_contra! bad
    have ht' : t ∈ ts.filter (fun x => decide (coord x = coord t)) :=
      List.mem_filter.mpr ⟨ht, by simp⟩
    have hp := List.length_pos_of_mem ht'
    have := count (coord t)
    split_ifs at this <;> omega
  · intro i hi
    have := count i
    split_ifs at * <;> omega

private theorem coloring_pack (n : ℕ) (es : Edges) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    let p := (9 * n + 3) * es.length
    let B := binTarget ((4 * n + 1) * es.length)
    (colorItems n es).length = 4 * p ∧ (colorItems n es).sum = p * B ∧
      ((edgeGraph n es).Colorable 3 ↔ ExactFourBin p B (colorItems n es)) := by
  let q := (4 * n + 1) * es.length
  let cut := 3 * n * es.length
  let p := (9 * n + 3) * es.length
  let ts := colorTriples n es
  have hq : 1 ≤ q := by unfold q; nlinarith
  have hc : cut ≤ q := by unfold q cut; nlinarith
  have hl : ts.length = p := by
    have eq := triple_sum n es hn he (fun _ => 1) (fun _ => 0) (fun _ => 0)
    simp [score, List.map_const', List.sum_replicate] at eq
    unfold ts p
    nlinarith
  have hp : ts.length = 3 * q - cut := by
    have : 3 * q = p + cut := by unfold p cut q; ring
    omega
  have hx := count_coord ts q cut Prod.fst (fun f => by
    simpa [score] using triple_sum n es hn he f (fun _ => 0) (fun _ => 0))
  have hy := count_coord ts q cut (·.2.1) (fun g => by
    simpa [score] using triple_sum n es hn he (fun _ => 0) g (fun _ => 0))
  have hz := count_coord ts q cut (·.2.2) (fun h => by
    simpa [score] using triple_sum n es hn he (fun _ => 0) (fun _ => 0) h)
  have wf : ∀ t ∈ ts, t.1 < q ∧ t.2.1 < q ∧ t.2.2 < q := fun t ht =>
    ⟨hx.1 t ht, hy.1 t ht, hz.1 t ht⟩
  have len := (fourBinItems_length_and_pos q cut ts hq hc hp).1
  have total := fourBinItems_sum q cut ts hq hc hp wf hx.2 hy.2 hz.2
  have correct := threeDM_iff_exactFourBin q cut ts hq wf hx.2 hy.2 hz.2
  rw [hl] at len total correct
  exact ⟨len, total, (colorable_iff_threeDM n es hn hm he).trans correct⟩

-- The framing and triple enumeration follow the private encoding argument in
-- ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets.
private abbrev GraphData := List Bool × Edges
private abbrev Tallies := List Bool × List (List Bool × List Bool)

private def frameStep : Option Bool → Bool → Option Bool × List Bool
  | some true, true => (some true, List.replicate 11 true ++ [false])
  | s, true => (s, List.replicate 5 true ++ [false])
  | some true, false => (some false, [true, false])
  | _, false => (some true, [false])

private def frameGraph := StreamScan.scan frameStep (fun _ => [])
private def tally (n : ℕ) := List.replicate n true
private def tallyEdge (e : ℕ × ℕ) := (tally e.1, tally e.2)

private theorem frameGraph_eq (n : ℕ) (es : Edges) :
    frameGraph none (encodeE n es) = bitEncode (tally n, es.map tallyEdge) := by
  have single (k : ℕ) (r : List Bool) (s : Option Bool) (hs : s ≠ some true) :
      frameGraph s (tally k ++ false :: r) =
        delimit (bitEncode (tally k)) ++ frameGraph (some true) r := by
    induction k with
    | zero => cases s with
      | none => rfl
      | some b => cases b <;> first | rfl | exact (hs rfl).elim
    | succ k ih =>
      rw [show tally (k + 1) = true :: tally k from List.replicate_succ, List.cons_append,
        PolyRaw.encode_cons, PolyRaw.encode_bool]
      cases s with
      | none => exact congrArg (fun l => (List.replicate 5 true ++ [false]) ++ l) ih
      | some b =>
        cases b
        · exact congrArg (fun l => (List.replicate 5 true ++ [false]) ++ l) ih
        · exact (hs rfl).elim
  have edge (u v : ℕ) (r : List Bool) :
      frameGraph (some true) (tally u ++ false :: (tally v ++ false :: r)) =
        delimit (bitEncode (tally u, tally v)) ++ frameGraph (some true) r := by
    rw [PolyRaw.encode_pair]
    induction u with
    | zero => exact congrArg (fun l => [true, false] ++ l) (single v r (some false) (by decide))
    | succ u ih =>
      rw [show tally (u + 1) = true :: tally u from List.replicate_succ, List.cons_append,
        PolyRaw.encode_cons, PolyRaw.encode_bool]
      exact congrArg (fun l => (List.replicate 11 true ++ [false]) ++ l) ih
  rw [encodeE_eq, PolyRaw.encode_pair, ← show tally n = List.replicate n true from rfl,
    single n (edgeBits es) none (by decide)]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, PolyRaw.encode_cons, ← ih]
    simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    exact edge e.1 e.2 _

private def readGraph (x : Tallies) : GraphData :=
  (x.1, x.2.map fun p => (p.1.length, p.2.length))

private theorem poly_readGraph : PolyRaw readGraph := by
  unfold readGraph
  refine PolyRaw.pair PolyRaw.fst (PolyRaw.listMap
    (f := fun _ (p : List Bool × List Bool) => (p.1.length, p.2.length)) PolyRaw.snd ?_)
  exact (PolyRaw.snd_fst.comp PolyRaw.length).pair (PolyRaw.snd_snd.comp PolyRaw.length)

private theorem poly_free (c : ℕ) :
    PolyRaw (fun g : GraphData => freeTriples g.1.length g.2.length c) := by
  unfold freeTriples
  refine PolyRaw.listMap (PolyRaw.snd.comp PolyRaw.rangeLength) ?_
  have n : PolyRaw (fun p : GraphData × ℕ => p.1.1.length) :=
    (PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.length
  have m : PolyRaw (fun p : GraphData × ℕ => p.1.2.length) :=
    (PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.length
  have base := (((PolyRaw.const 3).natMul n).natMul m).natAdd
    (PolyRaw.snd.natMul (n.natAdd (PolyRaw.const 1)))
  exact (base.natAdd (PolyRaw.const 2)).pair
    ((base.natAdd (PolyRaw.const c)).pair (base.natAdd n))

private theorem poly_grid (f : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ → Triple)
    (hf : ∀ {α : Type} [BitstringEncoding α] {n m v i a b : α → ℕ},
      PolyRaw n → PolyRaw m → PolyRaw v → PolyRaw i → PolyRaw a → PolyRaw b →
      PolyRaw (fun x => f (n x) (m x) (v x) (i x) (a x, b x))) :
    PolyRaw (fun g : GraphData => (List.range g.1.length).flatMap fun v =>
      (List.range g.2.length).map fun i => f g.1.length g.2.length v i (g.2.getD i (0, 0))) := by
  have h : PolyRaw (fun g : GraphData => (List.range g.1.length).flatMap fun v =>
      g.2.zipIdx.map fun e => f g.1.length g.2.length v e.2 e.1) := by
    refine PolyRaw.listFlatMap (PolyRaw.fst.comp PolyRaw.rangeLength) ?_
    refine PolyRaw.listMapIdx (PolyRaw.fst.comp PolyRaw.snd) ?_
    exact hf ((PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)).comp PolyRaw.length)
      ((PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.snd)).comp PolyRaw.length)
      (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd_snd (PolyRaw.snd_fst.comp PolyRaw.fst)
      (PolyRaw.snd_fst.comp PolyRaw.snd)
  refine h.congr fun g => ?_
  congr 1
  funext v
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi' : i < g.2.length := by simpa using hi
  simp [List.getElem?_eq_getElem hi']

private theorem poly_pass (c : ℕ) :
    PolyRaw (fun g : GraphData => passTriples g.1.length g.2.length c) := by
  apply poly_grid (fun n m v i _ => (gridVal n i v c, gridVal n i v c, edgeVal n m i + v))
  intro α inst n m v i a b hn hm hv hi _ _
  have j := ((PolyRaw.const 3).natMul ((hi.natMul hn).natAdd hv)).natAdd (PolyRaw.const c)
  have k := (((PolyRaw.const 3).natMul hn).natMul hm).natAdd
    (hi.natMul (hn.natAdd (PolyRaw.const 1)))
  exact j.pair (j.pair (k.natAdd hv))

private theorem poly_absorb (c : ℕ) :
    PolyRaw (fun g : GraphData => absorbTriples g.1.length g.2.length c) := by
  apply poly_grid (fun n m v i _ =>
    (gridVal n i v c, gridVal n ((i + 1) % m) v c, gridVal n i v c))
  intro α inst n m v i a b hn hm hv hi _ _
  have index {e : α → ℕ} (he : PolyRaw e) :=
    ((PolyRaw.const 3).natMul ((he.natMul hn).natAdd hv)).natAdd (PolyRaw.const c)
  have next : PolyRaw (fun x => (i x + 1) % m x) :=
    ((hi.natAdd (PolyRaw.const 1)).pair hm).comp BinaryNatArith.natMod_raw
  exact (index hi).pair ((index next).pair (index hi))

private theorem poly_port (c : ℕ) :
    PolyRaw (fun g : GraphData => portTriples g.1.length g.2 c) := by
  apply poly_grid (fun n m v i e =>
    let base := edgeVal n m i
    let z := gridVal n i v c
    let d := base + 3 + dummyRank e.1 e.2 v
    if v = e.1 then (base, base + c, z)
    else if v = e.2 then (base + 1, base + c, z)
    else (d, d, z))
  intro α inst n m v i a b hn hm hv hi ha hb
  have base := (((PolyRaw.const 3).natMul hn).natMul hm).natAdd
    (hi.natMul (hn.natAdd (PolyRaw.const 1)))
  have z := ((PolyRaw.const 3).natMul ((hi.natMul hn).natAdd hv)).natAdd (PolyRaw.const c)
  have lt {u : α → ℕ} (hu : PolyRaw u) : PolyRaw (fun x => if u x < v x then 1 else 0) := by
    simpa using ((hu.pair hv).comp PolyRaw.natLt).ite (PolyRaw.const 1) (PolyRaw.const 0)
  have d := (base.natAdd (PolyRaw.const 3)).natAdd ((hv.natSub (lt ha)).natSub (lt hb))
  have yz := (base.natAdd (PolyRaw.const c)).pair z
  have right := ((hv.pair hb).comp PolyRaw.natEq).ite
    ((base.natAdd (PolyRaw.const 1)).pair yz) (d.pair (d.pair z))
  simpa only [decide_eq_true_eq, dummyRank, edgeVal, gridVal] using
    ((hv.pair ha).comp PolyRaw.natEq).ite (base.pair yz) right

private theorem poly_triples :
    PolyRaw (fun g : GraphData => colorTriples g.1.length g.2) := by
  have colors {f : ℕ → GraphData → List Triple} (h : ∀ c, PolyRaw (f c)) :=
    ((h 0).append (h 1)).append (h 2)
  exact (((colors poly_free).append (colors poly_pass)).append
    (colors poly_absorb)).append (colors poly_port)

-- A binary number used as a loop bound must also be polynomially bounded in value.
private def Sized (f : GraphData → ℕ) : Prop :=
  PolyRaw f ∧ ∃ p : Polynomial ℕ, ∀ x, f x ≤ p.eval (bitEncode x).length

private theorem Sized.const (k : ℕ) : Sized (fun _ => k) :=
  ⟨PolyRaw.const _, Polynomial.C k, by simp⟩

private theorem Sized.add {f g} (a : Sized f) (b : Sized g) : Sized (fun x => f x + g x) := by
  obtain ⟨p, hp⟩ := a.2
  obtain ⟨q, hq⟩ := b.2
  exact ⟨a.1.natAdd b.1, p + q, fun x => by simpa using Nat.add_le_add (hp x) (hq x)⟩

private theorem Sized.mul {f g} (a : Sized f) (b : Sized g) : Sized (fun x => f x * g x) := by
  obtain ⟨p, hp⟩ := a.2
  obtain ⟨q, hq⟩ := b.2
  exact ⟨a.1.natMul b.1, p * q, fun x => by simpa using Nat.mul_le_mul (hp x) (hq x)⟩

private theorem Sized.sub {f g} (a : Sized f) (b : Sized g) : Sized (fun x => f x - g x) := by
  obtain ⟨p, hp⟩ := a.2
  exact ⟨a.1.natSub b.1, p, fun x => le_trans (Nat.sub_le _ _) (hp x)⟩

private theorem Sized.range {f} (a : Sized f) : PolyRaw (fun x => List.range (f x)) := by
  obtain ⟨p, hp⟩ := a.2
  exact a.1.range p hp

private theorem Sized.replicate {f g} (a : Sized f) (b : PolyRaw (α := GraphData) (β := ℕ) g) :
    PolyRaw (fun x => List.replicate (f x) (g x)) := by
  simpa only [List.map_const', List.length_range] using
    PolyRaw.listMap (f := fun x _ => g x) a.range (PolyRaw.fst.comp b)

private theorem sized_target {q} (a : Sized q) : Sized (fun x => binTarget (q x)) := by
  let c := Sized.const
  have r := (c 4).mul a
  have d := a.sub (c 1)
  have t := (c 85).mul ((c 9).mul ((r.mul r).mul r))
  simpa only [binTarget, binVal, pow_succ, pow_zero, one_mul] using
    (((t.add (d.mul ((c 9).mul (r.mul r)))).add (d.mul ((c 9).mul r))).add (d.mul (c 9))).add
      (c 5)

private theorem poly_value {α : Type} [BitstringEncoding α] {q a b c d e : α → ℕ}
    (hq : PolyRaw q) (ha : PolyRaw a) (hb : PolyRaw b) (hc : PolyRaw c) (hd : PolyRaw d)
    (he : PolyRaw e) : PolyRaw (fun x => binVal (q x) (a x) (b x) (c x) (d x) (e x)) := by
  have r := (PolyRaw.const 4).natMul hq
  have t := ha.natMul ((PolyRaw.const 9).natMul ((r.natMul r).natMul r))
  have s := t.natAdd (hb.natMul ((PolyRaw.const 9).natMul (r.natMul r)))
  simpa only [binVal, pow_succ, pow_zero, one_mul] using
    ((s.natAdd (hc.natMul ((PolyRaw.const 9).natMul r))).natAdd
      (hd.natMul (PolyRaw.const 9))).natAdd he

private theorem poly_copies {q cut : GraphData → ℕ} (hq : Sized q) (hc : PolyRaw cut)
    (a b : GraphData → ℕ → ℕ) (ha : PolyRaw (fun p : GraphData × ℕ => a p.1 p.2))
    (hb : PolyRaw (fun p : GraphData × ℕ => b p.1 p.2)) :
    PolyRaw (fun x => (List.range (q x)).flatMap fun i =>
      if i < cut x then [a x i, b x i] else [a x i, b x i, b x i]) := by
  refine PolyRaw.listFlatMap hq.range ?_
  have test := (PolyRaw.snd.pair (PolyRaw.fst.comp hc)).comp PolyRaw.natLt
  simpa only [decide_eq_true_eq] using
    test.ite (ha.cons hb.singleton) (ha.cons (hb.cons hb.singleton))

private theorem poly_items {q cut : GraphData → ℕ} {ts : GraphData → List Triple}
    (hq : Sized q) (hc : PolyRaw cut) (ht : PolyRaw ts) :
    PolyRaw (fun x => fourBinItems (q x) (cut x) (ts x)) := by
  let c := fun k => PolyRaw.const (α := GraphData × ℕ) (k : ℕ)
  have a : PolyRaw (fun p : GraphData × ℕ => q p.1) := PolyRaw.fst.comp hq.1
  have d := (a.natSub (c 1)).natSub PolyRaw.snd
  have hx : PolyRaw (fun x => xItems (q x) (cut x)) :=
    poly_copies hq hc _ _ (poly_value a (c 1) (c 0) (c 0) d (c 2))
      (poly_value a (c 1) (c 0) (c 0) d (c 1))
  have hy : PolyRaw (fun x => yItems (q x) (cut x)) :=
    poly_copies hq hc _ _ (poly_value a (c 4) (c 0) d (c 0) (c 2))
      (poly_value a (c 4) (c 0) d (c 0) (c 1))
  have hz : PolyRaw (fun x => zItems (q x) (cut x)) :=
    poly_copies hq hc _ _ (poly_value a (c 16) d (c 0) (c 0) (c 0))
      (poly_value a (c 16) d (c 0) (c 0) (c 2))
  refine ((hx.append hy).append hz).append (PolyRaw.listMap (f := fun x (t : Triple) =>
    binVal (q x) 64 t.2.2 t.2.1 t.1 1) ht ?_)
  exact poly_value (PolyRaw.fst.comp hq.1) (PolyRaw.const 64) (PolyRaw.snd_snd.comp PolyRaw.snd)
    (PolyRaw.snd_snd.comp PolyRaw.fst) PolyRaw.snd_fst (PolyRaw.const 1)

private theorem poly_build {r B : GraphData → ℕ} {as : GraphData → List ℕ}
    (hr : Sized r) (hb : Sized B) (ha : PolyRaw as) :
    PolyRaw (fun x => buildShop (r x) (B x) (as x)) := by
  let c := Sized.const
  have p := (c 2).mul hr
  have H := (p.mul hb).add (c 1)
  have N := (hr.mul (((c 4).mul H).add hb)).add hr
  have K := (c 2).mul N
  have k := K.sub ((c 5).mul p)
  have items := PolyRaw.listMap (f := fun x a =>
    (r x * (4 * (2 * r x * B x + 1) + B x) + r x) + r x * (2 * r x * B x + 1 + a) - 1) ha
    (((PolyRaw.fst.comp N.1).natAdd ((PolyRaw.fst.comp hr.1).natMul
      ((PolyRaw.fst.comp H.1).natAdd PolyRaw.snd))).natSub (PolyRaw.const 1))
  exact ((items.append (p.replicate (hr.1.natSub (PolyRaw.const 1)))).append
    (k.replicate (N.1.natSub (PolyRaw.const 1)))).pair K.1

-- Repeating all edges preserves colorability and gives an even number of bins.
private def graphShop (g : GraphData) : UnitFlowShopTransportationDelaysInstance :=
  let es := g.2 ++ g.2
  buildShop ((9 * g.1.length + 3) * g.2.length) (binTarget ((4 * g.1.length + 1) * es.length))
    (colorItems g.1.length es)

private theorem poly_graphShop : PolyRaw graphShop := by
  have n : Sized (fun g => g.1.length) := by
    refine ⟨PolyRaw.fst.comp PolyRaw.length, Polynomial.X, ?_⟩
    rintro ⟨a, b⟩
    have := PolyRaw.length_le_encode_list a
    simp only [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append, length_delimit]
    omega
  have m : Sized (fun g => g.2.length) := by
    refine ⟨PolyRaw.snd.comp PolyRaw.length, Polynomial.X, ?_⟩
    rintro ⟨a, b⟩
    have := PolyRaw.length_le_encode_list b
    simp only [Polynomial.eval_X, PolyRaw.encode_pair, List.length_append]
    omega
  have mm : Sized (fun g => (g.2 ++ g.2).length) := by simpa using m.add m
  let c := Sized.const
  have q := (((c 4).mul n).add (c 1)).mul mm
  have cut := ((c 3).mul n).mul mm
  have dup : PolyRaw (fun g : GraphData => (g.1, g.2 ++ g.2)) :=
    PolyRaw.fst.pair (PolyRaw.snd.append PolyRaw.snd)
  exact poly_build ((((c 9).mul n).add (c 3)).mul m) (sized_target q)
    (poly_items q cut.1 (dup.comp poly_triples))

private theorem graphShop_iff (n : ℕ) (es : Edges) (hn : 3 ≤ n) (hm : 1 ≤ es.length)
    (he : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    UnitOpenShopTransportationDelaysFeasible (graphShop (tally n, es)) ↔
      (edgeGraph n es).Colorable 3 := by
  have dup : edgeGraph n (es ++ es) = edgeGraph n es := by
    simp [edgeGraph]
  have bins := coloring_pack n (es ++ es) hn (by simp; omega) (by simpa using he)
  dsimp only at bins
  rw [dup, show (9 * n + 3) * (es ++ es).length = 2 * ((9 * n + 3) * es.length) by
    rw [List.length_append]; ring] at bins
  simp only [graphShop, tally, List.length_replicate]
  exact (buildShop_iff (by nlinarith) bins.1 bins.2.1).trans bins.2.2.symm

private theorem graph_reduction :
    ∃ F : List Bool → List Bool, IsPolyTime F ∧
      ∀ (n : ℕ) (es : Edges), 3 ≤ n → 1 ≤ es.length →
        (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
        col3Dec (encodeE n es) = unitOpenShopTransportationDelaysDec (F (encodeE n es)) := by
  classical
  obtain ⟨f, hf, henc⟩ := poly_readGraph.comp poly_graphShop
  refine ⟨f ∘ frameGraph none, (StreamScan.polyScan frameStep (fun _ => []) none).comp hf, ?_⟩
  intro n es hn hm he
  have read : readGraph (tally n, es.map tallyEdge) = (tally n, es) := by
    simp [readGraph, List.map_map, Function.comp_def, tallyEdge, tally]
  rw [Function.comp_apply, frameGraph_eq, henc, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [read, unitOpenShopTransportationDelaysDec, bitDecode_bitEncode]
  rw [decide_eq_true_eq, UnitFlowShopTransportationDelays.WellFormed, true_and,
    graphShop_iff n es hn hm he]
  exact and_iff_right fun e h => ⟨(he e h).1, (he e h).2.1⟩

/-- **SAT reduces to OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i|C_max`.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Yu (1996), Section 3.8, Theorem 2; Yu, Hoogeveen and
Lenstra (2004). -/
public theorem satDec_polyManyOneRed_unitOpenShopTransportationDelays :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitOpenShopTransportationDelaysDec := by
  obtain ⟨f, hf, correct⟩ := graph_reduction
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hf, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply]
  unfold reduceCol
  split
  · rename_i φ _
    have h := colGood_colSt φ
    apply correct _ _ h.three_le
    · rw [List.length_reverse]
      exact List.length_pos_of_mem h.palette.1
    · simpa only [List.mem_reverse] using h.em_lt
  · unfold noCol
    exact correct _ _ (by decide) (by decide) (by decide)

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelays
