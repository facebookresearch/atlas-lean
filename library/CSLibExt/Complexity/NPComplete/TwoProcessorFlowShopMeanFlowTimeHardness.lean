/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTimeDefs
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Logics.Propositional.CookReckhowProperties
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # SAT reduces to two-processor flow-shop mean flow time -/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime

open BitstringEncoding ComplexityTheory Cslib.Complexity Cslib.Complexity.Karp

-- A pair records the rank and the input weight. The gate jobs are represented by `none`.

private abbrev Pair := ℕ × ℕ
private abbrev Job := Option Pair

private def items : List ℕ → List Pair
  | [] => []
  | a :: w => (w.length + 1, a) :: (w.length + 1, 0) :: items w

private def wt (M : ℕ) (p : Pair) := 2 * M * p.1 + 2 * p.2
private def mass (M : ℕ) (s : List Pair) := (s.map (wt M)).sum
private def scale (w : List ℕ) := 2 * w.sum + 1
private def half (M : ℕ) (w : List ℕ) := M * w.length * (w.length + 1) + w.sum
private def delay (n X : ℕ) := (2 * n + 1) * X
private def base (X : ℕ) := 2 * X + 1
private def extra (n : ℕ) := 2 * n + 2
private def gates (k : ℕ) : List Job := List.replicate k none
private def stock (w : List ℕ) := (items w).map some ++ gates (extra w.length + 2)

private def fstTime (X : ℕ) : Job → ℕ
  | none => base X
  | some _ => base X + 2 * X

private def sndTime (M X D : ℕ) : Job → ℕ
  | none => base X + D
  | some p => base X - wt M p

private def tri (n : ℕ) := n * (n + 1) / 2
private def price : List ℕ → ℕ
  | [] => 0
  | a :: l => (l.length + 1) * a + price l

private def ideal (M : ℕ) (w : List ℕ) :=
  ((items w).map fun p => p.1 * wt M p).sum

private def budget (n X D I : ℕ) :=
  let k := extra n
  let N := 2 * n + k + 2
  (N + tri N) * base X + (tri (k + 2) + 3 * n) * D -
    (k * (2 * X) + I + (n + 1) * X)

private def shop (w : List ℕ) : FlowShopScheduling.FlowShopSchedulingInstance :=
  let M := scale w
  let X := half M w
  let D := delay w.length X
  (2, (stock w).map fun j => [fstTime X j, sndTime M X D j],
    budget w.length X D (ideal M w))

/-! ### Schedules in second-processor order -/

private def Fits (a b : Job → ℕ) : List Job → ℕ → ℕ → ℕ → Prop
  | [], _, _, _ => True
  | j :: l, u, v, K => ∃ t k, u + a j ≤ t ∧ v ≤ t ∧ t + b j + k ≤ K ∧
      Fits a b l (u + a j) (t + b j) k

private theorem total_work {ι : Type} (p a : ι → ℕ) (ha : ∀ i, 0 < a i)
    (sep : ∀ i j, i ≠ j → p i + a i ≤ p j ∨ p j + a j ≤ p i)
    (s : Finset ι) (T : ℕ) (ends : ∀ i ∈ s, p i + a i ≤ T) : ∑ i ∈ s, a i ≤ T := by
  classical
  induction s using Finset.strongInductionOn generalizing T with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    obtain ⟨i, hi, hm⟩ := s.exists_max_image (fun j => p j + a j) hs
    have h := ih (s.erase i) (Finset.erase_ssubset hi) (p i) (by
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      rcases sep j i hne with h | h
      · exact h
      · have := hm j hj
        have := ha j
        omega)
    rw [← Finset.add_sum_erase _ a hi]
    have := ends i hi
    omega

private theorem ordered_of_starts {ι : Type} (f : ι → Job) (a b : Job → ℕ) (p q : ι → ℕ)
    (ha : ∀ i, 0 < a (f i))
    (sep : ∀ i j, i ≠ j → p i + a (f i) ≤ p j ∨ p j + a (f j) ≤ p i)
    (prec : ∀ i, p i + a (f i) ≤ q i)
    (l : List ι) (hn : l.Nodup) (hs : l.Pairwise fun i j => q i + b (f i) ≤ q j)
    (s : Finset ι) (v K : ℕ) (hv : ∀ i ∈ l, v ≤ q i)
    (hd : ∀ i ∈ l, i ∉ s) (he : ∀ i ∈ s, p i + a (f i) ≤ v)
    (hk : (l.map fun i => q i + b (f i)).sum ≤ K) :
    Fits a b (l.map f) (∑ i ∈ s, a (f i)) v K := by
  classical
  induction l generalizing s v K with
  | nil => trivial
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hq, hs⟩ := List.pairwise_cons.mp hs
    have hni := hd i (by simp)
    have hl := hv i (by simp)
    have hw := total_work p (fun j => a (f j)) ha sep (insert i s) (q i) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact prec _
      · exact (he _ hj).trans hl)
    rw [Finset.sum_insert hni, add_comm] at hw
    refine ⟨q i, _, hw, hl, hk, ?_⟩
    rw [add_comm (∑ j ∈ s, a (f j)), ← Finset.sum_insert hni (f := fun j => a (f j))]
    refine ih hn hs _ _ _ hq ?_ ?_ le_rfl
    · intro j hj
      rw [Finset.mem_insert, not_or]
      exact ⟨by rintro rfl; contradiction, hd j (by simp [hj])⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (prec _).trans (Nat.le_add_right _ _)
      · exact (he _ hj).trans (hl.trans (Nat.le_add_right _ _))

private theorem starts_of_ordered {ι : Type} (f : ι → Job) (a b : Job → ℕ)
    (l : List ι) (hn : l.Nodup) (u v K : ℕ) (h : Fits a b (l.map f) u v K) :
    ∃ p q : ι → ℕ, (∀ i ∈ l, u ≤ p i ∧ v ≤ q i ∧ p i + a (f i) ≤ q i) ∧
      l.Pairwise (fun i j => p i + a (f i) ≤ p j ∧ q i + b (f i) ≤ q j) ∧
      (l.map fun i => q i + b (f i)).sum ≤ K := by
  classical
  induction l generalizing u v K with
  | nil => exact ⟨fun _ => 0, fun _ => 0, by simp⟩
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    obtain ⟨t, k, ht, hv, hk, h⟩ := h
    obtain ⟨p, q, hl, hs, hsum⟩ := ih hn _ _ k h
    let P := Function.update p i u
    let Q := Function.update q i t
    have hP (j) (hj : j ∈ l) : P j = p j := Function.update_of_ne (by rintro rfl; contradiction) _ _
    have hQ (j) (hj : j ∈ l) : Q j = q j := Function.update_of_ne (by rintro rfl; contradiction) _ _
    have hPi : P i = u := Function.update_self ..
    have hQi : Q i = t := Function.update_self ..
    refine ⟨P, Q, ?_, List.pairwise_cons.mpr ⟨?_, ?_⟩, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hPi, hQi]; exact ⟨le_rfl, hv, ht⟩
      rw [hP _ hj, hQ _ hj]
      have := hl _ hj
      omega
    · intro j hj
      rw [hPi, hQi, hP j hj, hQ j hj]
      exact ⟨(hl _ hj).1, (hl _ hj).2.1⟩
    · exact hs.imp_of_mem fun {i j} hi hj hij => by
        rw [hP i hi, hP j hj, hQ i hi, hQ j hj]; exact hij
    · rw [List.map_cons, List.sum_cons, hQi,
        List.map_congr_left (l := l) (f := fun j => Q j + b (f j))
          (g := fun j => q j + b (f j)) (fun j hj => by rw [hQ j hj])]
      omega

private theorem schedule_iff (a b : Job → ℕ) (l : List Job) (K : ℕ)
    (ha : ∀ j ∈ l, 0 < a j) (hb : ∀ j ∈ l, 0 < b j) :
    TwoProcessorFlowShopMeanFlowTimeFeasible (2, l.map fun j => [a j, b j], K) ↔
      ∃ t, t.Perm l ∧ Fits a b t 0 0 K := by
  classical
  let I : FlowShopScheduling.FlowShopSchedulingInstance := (2, l.map fun j => [a j, b j], K)
  let n := I.2.1.length
  have hn : n = l.length := List.length_map _
  let f (i : Fin n) := l.get (Fin.cast hn i)
  have hf (i) : f i ∈ l := List.get_mem ..
  have haf (i) := ha _ (hf i)
  have hbf (i) := hb _ (hf i)
  have hlist : (List.finRange n).map f = l := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, hn]
    · intro i hi hj
      simp [f]
  have hsum (t : List (Fin n)) (ht : t.Perm (List.finRange n)) (q : Fin n → ℕ) :
      (t.map fun i => q i + b (f i)).sum = ∑ i, (q i + b (f i)) := by
    rw [(ht.map _).sum_eq, ← List.ofFn_eq_map, List.sum_ofFn]
  have zero : NeZero I.1 := ⟨by change 2 ≠ 0; decide⟩
  have hlen (i : Fin n) : I.2.1.getD i.val [] = [a (f i), b (f i)] := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact List.getElem_map ..
  have ha0 (i : Fin n) : FlowShopScheduling.len I 0 i = a (f i) := by
    rw [FlowShopScheduling.len, hlen]; rfl
  have hb1 (i : Fin n) : FlowShopScheduling.len I 1 i = b (f i) := by
    rw [FlowShopScheduling.len, hlen]; rfl
  change TwoProcessorFlowShopMeanFlowTimeFeasible I ↔ _
  constructor
  · rintro ⟨σ, _, hs, hc, hk⟩
    let p : Fin n → ℕ := σ 0
    let q : Fin n → ℕ := σ 1
    let cmp (i j : Fin n) := decide (q i ≤ q j)
    let t := (List.finRange n).mergeSort cmp
    have ht : t.Perm (List.finRange n) := List.mergeSort_perm ..
    have hnodup := ht.nodup_iff.mpr (List.nodup_finRange _)
    have hsorted : t.Pairwise (fun i j => q i ≤ q j) := by
      simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort (le := cmp)
        (by simp only [cmp, decide_eq_true_eq]; exact fun _ _ _ => le_trans)
        (by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => le_total _ _)
        (List.finRange n)
    refine ⟨t.map f, (ht.map _).trans (by rw [hlist]), ?_⟩
    have ho : t.Pairwise (fun i j => q i + b (f i) ≤ q j) := by
      apply (hsorted.and (show t.Pairwise (· ≠ ·) from hnodup)).imp
      rintro i j ⟨hij, hne⟩
      have h := hs 1 i j hne
      rw [hb1, hb1] at h
      change q i + b (f i) ≤ q j ∨ q j + b (f j) ≤ q i at h
      have := hbf j
      omega
    have sep (i j) (hne : i ≠ j) := hs 0 i j hne
    simp only [ha0] at sep
    have prec (i) : p i + a (f i) ≤ q i := by
      rw [← ha0]; exact hc 0 (show 0 + 1 < 2 by decide) i
    have hbnd := hk 1 (show 1 + 1 = 2 by decide)
    simp only [hb1] at hbnd
    simpa using ordered_of_starts f a b p q haf sep prec t hnodup ho ∅ 0 K
      (by simp) (by simp) (by simp) (by rw [hsum _ ht]; exact hbnd)
  · rintro ⟨t, hperm, h⟩
    have h' : t.Perm ((List.finRange n).map f) := hlist.symm ▸ hperm
    have he := congrFun (congrFun (List.eq_map_comp_perm f) t) (List.finRange n)
    obtain ⟨r, rfl, hr⟩ := he.mpr h'
    obtain ⟨p, q, H, S, L⟩ := starts_of_ordered f a b r
      (hr.nodup_iff.mpr (List.nodup_finRange _)) 0 0 K h
    have mem (i) : i ∈ r := hr.mem_iff.mpr (List.mem_finRange _)
    have both (i j) (hij : i ≠ j) :
        (p i + a (f i) ≤ p j ∧ q i + b (f i) ≤ q j) ∨
        (p j + a (f j) ≤ p i ∧ q j + b (f j) ≤ q i) := by
      obtain ⟨u, hu⟩ := List.mem_iff_get.mp (mem i)
      obtain ⟨v, hv⟩ := List.mem_iff_get.mp (mem j)
      rcases lt_trichotomy u v with hlt | rfl | hlt
      · exact Or.inl (by simpa only [hu, hv] using S.rel_get_of_lt hlt)
      · exact absurd (hu.symm.trans hv) hij
      · exact Or.inr (by simpa only [hu, hv] using S.rel_get_of_lt hlt)
    let σ : Fin 2 → Fin n → ℕ := Fin.cases p (fun _ => q)
    refine ⟨σ, ?_, ?_, ?_, ?_⟩
    · intro m i j he
      by_contra hne
      have hsep := both i j hne
      have := haf i; have := haf j; have := hbf i; have := hbf j
      change Fin 2 at m
      fin_cases m
      · change p i = p j at he; omega
      · change q i = q j at he; omega
    · intro m i j hne
      change Fin 2 at m
      fin_cases m
      · change p i + FlowShopScheduling.len I 0 i ≤ p j ∨ p j + FlowShopScheduling.len I 0 j ≤ p i
        rw [ha0, ha0]; exact (both i j hne).imp And.left And.left
      · change q i + FlowShopScheduling.len I 1 i ≤ q j ∨ q j + FlowShopScheduling.len I 1 j ≤ q i
        rw [hb1, hb1]; exact (both i j hne).imp And.right And.right
    · intro m hm i
      change Fin 2 at m
      change m.val + 1 < 2 at hm
      have e : m = 0 := Fin.ext (by simp; omega)
      subst m
      rw [ha0]; exact (H i (mem i)).2.2
    · intro m hm
      change Fin 2 at m
      change m.val + 1 = 2 at hm
      have e : m = 1 := Fin.ext (by simp; omega)
      subst m
      rw [hsum _ hr] at L
      simp only [hb1]; exact L

/-! ### Size, total discount and budget of the constructed instance -/

private theorem mass_items (w : List ℕ) (M : ℕ) : mass M (items w) = 2 * half M w := by
  induction w with
  | nil => simp [mass, items, half]
  | cons a w ih =>
    simp only [items, mass, List.map_cons, List.sum_cons, wt, half, List.length_cons] at ih ⊢
    linarith

private theorem size_items (w : List ℕ) : (items w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp only [items, List.length_cons, ih]; omega

private theorem bounds_items (w : List ℕ) (p : Pair) (hp : p ∈ items w) :
    p.1 ≤ w.length ∧ p.2 ≤ w.sum := by
  induction w with
  | nil => simp [items] at hp
  | cons a w ih =>
    simp only [items, List.mem_cons] at hp
    simp only [List.length_cons, List.sum_cons]
    rcases hp with rfl | rfl | hp
    · simp
    · simp
    · have := ih hp; omega

private theorem twice_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold tri at *
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) by ring]
    omega

private theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + n + 1 := by
  have h := twice_tri (n + 1)
  have := twice_tri n
  linarith

private theorem budget_ok (w : List ℕ) (M X D : ℕ) (hx : X = half M w) :
    let n := w.length
    let k := extra n
    let N := 2 * n + k + 2
    let K := budget n X D (ideal M w)
    0 < K ∧ K + (k * (2 * X) + ideal M w + (n + 1) * X) =
      (N + tri N) * base X + (tri (k + 2) + 3 * n) * D := by
  have hi : ideal M w ≤ w.length * (2 * X) := by
    rw [hx, ← mass_items, mass, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun p hp => Nat.mul_le_mul_right _ (bounds_items w p hp).1
  dsimp only [budget, extra, base]
  have h := twice_tri (2 * w.length + (2 * w.length + 2) + 2)
  have ht : w.length ≤ tri (2 * w.length + (2 * w.length + 2) + 2) := by nlinarith
  generalize tri (2 * w.length + (2 * w.length + 2) + 2) = T at *
  have hlt : (2 * w.length + 2) * (2 * X) + ideal M w + (w.length + 1) * X <
      (2 * w.length + (2 * w.length + 2) + 2 + T) * (2 * X + 1) := by nlinarith
  omega

private theorem well_formed (w : List ℕ) : WellFormed (shop w) := by
  refine ⟨⟨show 0 < 2 by decide, ?_, (budget_ok w (scale w) _ _ rfl).1⟩, rfl⟩
  intro j hj
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hj
  rfl

/-! ### Completion costs and the first two gates -/

private theorem price_append (l r : List ℕ) :
    price (l ++ r) = price l + r.length * l.sum + price r := by
  induction l with
  | nil => simp [price]
  | cons a l ih =>
    simp only [List.cons_append, price, List.length_append, List.sum_cons, ih]
    ring

private theorem mass_append (M : ℕ) (l r : List Pair) :
    mass M (l ++ r) = mass M l + mass M r := by simp [mass]

private theorem mass_cons (M : ℕ) (j : Pair) (l : List Pair) :
    mass M (j :: l) = wt M j + mass M l := by simp [mass]

private def bill (M X D : ℕ) (l : List Job) :=
  l.length * base X + price (l.map (sndTime M X D))

private def discount (M : ℕ) : Job → ℕ
  | none => 0
  | some p => wt M p

private def fee : Job → ℕ
  | none => 1
  | some _ => 0

private def bonus (M : ℕ) (s : List Pair) := price (s.map (wt M))

private theorem bonus_append (M : ℕ) (p q : List Pair) :
    bonus M (p ++ q) = bonus M p + q.length * mass M p + bonus M q := by
  rw [bonus, List.map_append, price_append, List.length_map]; rfl

private theorem bill_identity (M X D : ℕ) (l : List Job)
    (h : ∀ j ∈ l, discount M j ≤ base X) :
    bill M X D l + price (l.map (discount M)) =
      (l.length + tri l.length) * base X + price (l.map fee) * D := by
  unfold bill
  induction l with
  | nil => simp [price, tri]
  | cons a l ih =>
    have ha : sndTime M X D a + discount M a = base X + fee a * D := by
      have := h a (by simp)
      cases a <;> simp [sndTime, discount, fee] at *
      omega
    specialize ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.length_cons, List.map_cons, price, List.length_map, tri_succ]
    linarith only [ih, congrArg (fun x => (l.length + 1) * x) ha]

private def layout (p q : List Pair) (r : List Job) :=
  p.map some ++ none :: (q.map some ++ none :: r)

private def ungate (l : List Job) := l.filterMap id
private def countG (l : List Job) := (l.map fee).sum

private theorem count_length (l : List Job) : l.length = (ungate l).length + countG l := by
  induction l with
  | nil => rfl
  | cons j l ih => cases j <;> simp [ungate, countG, fee] at * <;> omega

private theorem tail_bound (M : ℕ) (r : List Job) :
    price (r.map (discount M)) ≤ bonus M (ungate r) + countG r * mass M (ungate r) ∧
    tri (countG r) ≤ price (r.map fee) := by
  induction r with
  | nil => simp [countG, ungate, price, tri, bonus, mass]
  | cons j r ih =>
    have hl := count_length r
    rcases j with _ | a
    · have e : countG (none :: r) = countG r + 1 := by simp [countG, fee, add_comm]
      have u : ungate (none :: r) = ungate r := rfl
      rw [e, u, tri_succ]
      simp only [List.map_cons, price, discount, fee, List.length_map]
      constructor <;> nlinarith [ih.1, ih.2]
    · have e : countG (some a :: r) = countG r := by simp [countG, fee]
      have u : ungate (some a :: r) = a :: ungate r := rfl
      rw [e, u, mass_cons]
      unfold bonus at *
      simp only [List.map_cons, price, discount, fee, List.length_map]
      rw [hl]
      constructor <;> linarith [ih.1, ih.2]

private theorem gate_prices (M k : ℕ) :
    price ((gates k).map (discount M)) = 0 ∧ price ((gates k).map fee) = tri k ∧
    ungate (gates k) = [] ∧ countG (gates k) = k := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    have eg : gates (k + 1) = none :: gates k := List.replicate_succ ..
    have el : (gates k).length = k := List.length_replicate ..
    rw [eg, tri_succ]
    simp only [List.map_cons, price, List.length_map, el, discount, fee, ih.1, ih.2.1]
    simp [ungate, countG, gates, fee, add_comm, add_assoc, add_left_comm]

private theorem price_zero (n : ℕ) : price (List.replicate n 0) = 0 := by
  induction n <;> simp_all [price, List.replicate_succ]

private theorem layout_prices (M : ℕ) (p q : List Pair) (r : List Job) :
    price ((layout p q r).map (discount M)) =
      bonus M p + (q.length + r.length + 2) * mass M p +
        bonus M q + (r.length + 1) * mass M q + price (r.map (discount M)) ∧
    price ((layout p q r).map fee) =
      q.length + 2 * r.length + 3 + price (r.map fee) := by
  simp only [layout, List.map_append, List.map_map, List.map_cons, price_append, price,
    List.length_append, List.length_cons, List.length_map, Function.comp_def, discount,
    fee, bonus, mass, price_zero, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_replicate]
  constructor <;> ring

/-! ### Schedules from partitions -/

private def Ready (M X D : ℕ) : List Job → ℕ → Prop
  | [], _ => True
  | none :: t, y => Ready M X D t (y + D)
  | some p :: t, y => 2 * X + wt M p ≤ y ∧ Ready M X D t (y - (2 * X + wt M p))

private theorem ready_fits (M X D : ℕ) (l : List Job) (y u v : ℕ)
    (hv : u + base X + y ≤ v) (h : Ready M X D l y) :
    Fits (fstTime X) (sndTime M X D) l u v (l.length * v + price (l.map (sndTime M X D))) := by
  induction l generalizing y u v with
  | nil => trivial
  | cons j l ih =>
    let b := sndTime M X D j
    refine ⟨v, l.length * (v + b) + price (l.map (sndTime M X D)), ?_, le_rfl, ?_, ?_⟩
    · cases j with
      | none => simp only [fstTime]; omega
      | some p => rw [Ready] at h; simp only [fstTime]; omega
    · dsimp [b]; rw [List.map_cons, price, List.length_map]; exact le_of_eq (by ring)
    · cases j with
      | none => exact ih (y + D) _ _ (by simp only [fstTime, sndTime]; omega) h
      | some p =>
        refine ih (y - (2 * X + wt M p)) _ _ ?_ h.2
        have : 2 * X + wt M p ≤ y := h.1
        simp only [fstTime, sndTime, base] at *
        omega

private theorem ready_block (M X D : ℕ) (p : List Pair) (r : List Job) (y : ℕ)
    (hy : y = 2 * X * p.length + mass M p) (hr : Ready M X D r 0) :
    Ready M X D (p.map some ++ r) y := by
  induction p generalizing y with
  | nil =>
    have hz : y = 0 := by simpa [mass] using hy
    subst y
    exact hr
  | cons a p ih =>
    rw [List.length_cons, mass_cons, Nat.mul_succ] at hy
    rw [List.map_cons, List.cons_append, Ready]
    exact ⟨by omega, ih _ (by omega)⟩

private theorem choose_blocks (M : ℕ) {s w : List ℕ} (h : s.Sublist w) :
    ∃ p q : List Pair, (p ++ q).Perm (items w) ∧ p.length = w.length ∧ q.length = w.length ∧
      mass M p = M * w.length * (w.length + 1) + 2 * s.sum ∧
      bonus M p + bonus M q = ideal M w := by
  induction h with
  | slnil => exact ⟨[], [], .refl _, rfl, rfl, rfl, rfl⟩
  | @cons s w a h ih =>
    obtain ⟨p, q, hp, hpl, hql, hs, hi⟩ := ih
    refine ⟨(w.length + 1, 0) :: p, (w.length + 1, a) :: q, ?_,
      by simp [hpl], by simp [hql], ?_, ?_⟩
    · rw [items, List.cons_append]
      exact ((List.perm_middle.trans (hp.cons _)).cons _).trans (.swap ..)
    · rw [mass_cons, hs, List.length_cons, wt]; ring
    · simp only [bonus, ideal, items, List.map_cons, List.sum_cons, price, List.length_map,
        hpl, hql] at hi ⊢
      linarith
  | @cons_cons s w a h ih =>
    obtain ⟨p, q, hp, hpl, hql, hs, hi⟩ := ih
    refine ⟨(w.length + 1, a) :: p, (w.length + 1, 0) :: q, ?_,
      by simp [hpl], by simp [hql], ?_, ?_⟩
    · rw [items, List.cons_append]
      exact (List.perm_middle.trans (hp.cons _)).cons _
    · rw [mass_cons, hs, List.length_cons, List.sum_cons, wt]; ring
    · simp only [bonus, ideal, items, List.map_cons, List.sum_cons, price, List.length_map,
        hpl, hql] at hi ⊢
      linarith

private theorem stock_bound (w : List ℕ) (M X : ℕ) (hx : X = half M w) :
    ∀ j ∈ stock w, discount M j ≤ base X := by
  rintro (_ | p) hj
  · exact Nat.zero_le _
  have hp : p ∈ items w := by simpa [stock, gates] using hj
  have hw : wt M p ≤ mass M (items w) := List.le_sum_of_mem (List.mem_map_of_mem hp)
  rw [mass_items, ← hx] at hw
  exact hw.trans (Nat.le_succ _)

private theorem pack (w : List ℕ) (M X D : ℕ) (hx : X = half M w)
    (hd : D = delay w.length X) (h : Partition.PartitionFeasible w) :
    ∃ t, t.Perm (stock w) ∧
      Fits (fstTime X) (sndTime M X D) t 0 0 (budget w.length X D (ideal M w)) := by
  obtain ⟨s, hs, he⟩ := h
  obtain ⟨p, q, hp, pl, ql, pm, hi⟩ := choose_blocks M hs
  have hpm : mass M p = X := by rw [hx, half, pm, ← he, mul_comm 2]
  have hqm : mass M q = X := by
    have heq : mass M (p ++ q) = mass M (items w) := (hp.map _).sum_eq
    rw [mass_append, hpm, mass_items, ← hx] at heq
    omega
  let k := extra w.length
  let r := q.map some ++ gates k
  let t := layout [] p r
  have perm : t.Perm (stock w) := by
    have h1 : (p.map some ++ none :: r).Perm (none :: ((items w).map some ++ gates k)) := by
      apply List.perm_middle.trans
      apply List.Perm.cons
      rw [show r = q.map some ++ gates k from rfl, ← List.append_assoc, ← List.map_append]
      exact (hp.map some).append_right _
    apply (h1.cons none).trans
    rw [stock, show gates (extra w.length + 2) = none :: none :: gates k by
      rw [gates, List.replicate_succ, List.replicate_succ]; rfl]
    exact (List.perm_middle.trans (List.perm_middle.cons _)).symm
  refine ⟨t, perm, ?_⟩
  have hg (j z : ℕ) : Ready M X D (gates j) z := by
    induction j generalizing z with
    | zero => trivial
    | succ j ih => rw [gates, List.replicate_succ, Ready]; exact ih _
  have hr : Ready M X D r (0 + D) := ready_block _ _ _ q _ _
    (by rw [ql, hqm, hd, delay]; ring) (hg _ _)
  have ht : Ready M X D t 0 := ready_block _ _ _ p (none :: r) (0 + D)
    (by rw [pl, hpm, hd, delay]; ring) hr
  have id := bill_identity M X D t (fun j hj => stock_bound w M X hx j (perm.mem_iff.mp hj))
  have tg := gate_prices M k
  have rl : r.length = w.length + k := by simp [r, gates, ql]
  have rd : price (r.map (discount M)) = bonus M q + k * X := by
    simp only [r, List.map_append, price_append, List.map_map, Function.comp_def, discount,
      List.length_map, tg.1, add_zero, show (gates k).length = k from List.length_replicate ..]
    rw [← hqm]; rfl
  have rf : price (r.map fee) = tri k := by
    simp only [r, List.map_append, price_append, List.map_map, Function.comp_def, fee,
      List.map_const', price_zero, List.sum_replicate, smul_eq_mul, mul_zero, zero_add, tg.2.1]
  have tl : t.length = 2 * w.length + k + 2 := by
    simp only [t, layout, List.length_append, List.length_map, List.length_nil,
      List.length_cons, pl, rl]
    omega
  obtain ⟨hdisc, hfee⟩ := layout_prices M [] p r
  rw [rd, rl, pl, hpm, show mass M [] = 0 from rfl, show bonus M [] = 0 from rfl] at hdisc
  rw [rf, rl, pl] at hfee
  rw [tl, hdisc, hfee] at id
  have hb := (budget_ok w M X D hx).2
  change budget _ _ _ _ + (k * (2 * X) + ideal M w + (w.length + 1) * X) =
      _ + (tri (k + 2) + 3 * w.length) * D at hb
  rw [tri_succ (k + 1), tri_succ k] at hb
  have hcost : budget w.length X D (ideal M w) = bill M X D t := by
    dsimp only [k] at *
    linarith only [id, hb, hi]
  rw [hcost]
  have H := ready_fits M X D t 0 0 (base X) (by simp) ht
  obtain ⟨u, v, h1, _, h2, h3⟩ := H
  exact ⟨u, v, h1, Nat.zero_le _, h2, h3⟩

/-! ### Bounds on the discount for an arbitrary order of the items -/

private def squares : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) * (n + 1) + squares n

private def square (p : Pair) := p.1 * p.1
private def value (M : ℕ) (p : Pair) := p.1 * wt M p

private theorem rank_le (M : ℕ) (p : Pair) (h : 2 * p.2 ≤ M) (s : ℕ) :
    s * wt M p + M * square p ≤ value M p + M * (s * s) := by
  unfold value square wt
  rcases le_or_gt s p.1 with hs | hs
  · have a : M * (p.1 + s) ≤ 2 * M * p.1 + 2 * p.2 := by nlinarith
    have t := Nat.mul_le_mul_left (p.1 - s) a
    rw [Nat.sub_mul, Nat.sub_mul] at t
    have v := Nat.mul_le_mul_right (2 * M * p.1 + 2 * p.2) hs
    have u := Nat.mul_le_mul_right (M * (p.1 + s)) hs
    have h' : p.1 * (M * (p.1 + s)) + s * (2 * M * p.1 + 2 * p.2) ≤
        p.1 * (2 * M * p.1 + 2 * p.2) + s * (M * (p.1 + s)) := by omega
    linarith only [h']
  · have a : 2 * M * p.1 + 2 * p.2 ≤ M * (p.1 + s) := by nlinarith
    have t := Nat.mul_le_mul_left (s - p.1) a
    rw [Nat.sub_mul, Nat.sub_mul] at t
    have v := Nat.mul_le_mul_right (2 * M * p.1 + 2 * p.2) hs.le
    have u := Nat.mul_le_mul_right (M * (p.1 + s)) hs.le
    have h' : s * (2 * M * p.1 + 2 * p.2) + p.1 * (M * (p.1 + s)) ≤
        s * (M * (p.1 + s)) + p.1 * (2 * M * p.1 + 2 * p.2) := by omega
    linarith only [h']

private theorem block_bound (M : ℕ) (p : List Pair) (h : ∀ i ∈ p, 2 * i.2 ≤ M) :
    bonus M p + M * (p.map square).sum ≤ (p.map (value M)).sum + M * squares p.length := by
  induction p with
  | nil => simp [bonus, price, squares]
  | cons i p ih =>
    specialize ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [bonus, List.map_cons, price, List.length_map, List.length_cons, List.sum_cons,
      squares] at ih ⊢
    linarith only [ih, rank_le M i (h i (by simp)) (p.length + 1)]

private theorem bonus_bound (w : List ℕ) (M : ℕ) (hm : M = scale w) (s : List Pair)
    (hp : s.Perm (items w)) :
    bonus M s ≤ ideal M w + w.length * mass M (s.take w.length) := by
  have hs : ((items w).map square).sum = 2 * squares w.length := by
    clear hp hm
    induction w with
    | nil => rfl
    | cons a w ih =>
      simp only [items, List.map_cons, List.sum_cons, square, List.length_cons, squares] at ih ⊢
      omega
  let p := s.take w.length
  let q := s.drop w.length
  have hlen := hp.length_eq.trans (size_items w)
  have pl : p.length = w.length := by simp [p, hlen]; omega
  have ql : q.length = w.length := by simp [q, hlen]; omega
  have h' : (p ++ q).Perm (items w) := by simpa [p, q] using hp
  have hsmall (i) (hi : i ∈ p ++ q) : 2 * i.2 ≤ M := by
    have h := (bounds_items w _ (h'.mem_iff.mp hi)).2
    rw [hm, scale]; omega
  have a := block_bound M p fun i hi => hsmall i (List.mem_append_left _ hi)
  have b := block_bound M q fun i hi => hsmall i (List.mem_append_right _ hi)
  have e := (h'.map square).sum_eq.trans hs
  have f : ((p ++ q).map (value M)).sum = ideal M w := (h'.map _).sum_eq
  rw [List.map_append, List.sum_append] at e f
  rw [pl] at a
  rw [ql] at b
  have eg : bonus M s = bonus M p + w.length * mass M p + bonus M q := by
    rw [← ql, ← bonus_append]; simp [p, q]
  rw [eg]
  change _ ≤ _ + _ * mass M p
  linarith only [a, b, f, congrArg (M * ·) e]

/-! ### Lower bounds on completion times at and after a gate -/

private theorem basic_cost (a b : Job → ℕ) (l : List Job) (u v K : ℕ)
    (h : Fits a b l u v K) : l.length * v + price (l.map b) ≤ K := by
  induction l generalizing u v K with
  | nil => simp [price]
  | cons j l ih =>
    obtain ⟨t, k, _, hv, hk, h⟩ := h
    specialize ih _ _ k h
    rw [List.length_cons, List.map_cons, price, List.length_map]
    linarith only [ih, hk, Nat.mul_le_mul_left (l.length + 1) hv]

private theorem late_bound (a b : Job → ℕ) (l r : List Job) (u v K : ℕ)
    (h : Fits a b (l ++ none :: r) u v K) :
    (l ++ none :: r).length * v + price ((l ++ none :: r).map b) +
      (r.length + 1) * (u + (l.map a).sum + a none - (v + (l.map b).sum)) ≤ K := by
  induction l generalizing u v K with
  | nil =>
    obtain ⟨t, k, hu, hv, hk, h⟩ := h
    have hh := basic_cost _ _ _ _ _ k h
    simp only [List.nil_append, List.length_cons, List.map_cons, price, List.length_map,
      List.map_nil, List.sum_nil, add_zero]
    have ht : v + (u + a none - v) ≤ t := by omega
    linarith only [hh, hk, Nat.mul_le_mul_left (r.length + 1) ht]
  | cons j l ih =>
    obtain ⟨t, k, _, hv, hk, h⟩ := h
    specialize ih _ _ k h
    have ht : v + (u + (a j + (l.map a).sum) + a none - (v + (b j + (l.map b).sum))) ≤
        t + (u + a j + (l.map a).sum + a none - (t + b j + (l.map b).sum)) := by omega
    simp only [List.cons_append, List.length_cons, List.length_append, List.map_cons,
      List.sum_cons, price, List.length_map] at ih ⊢
    linarith only [ih, hk, Nat.mul_le_mul_left (r.length + 1) ht,
      Nat.mul_le_mul_left (l.length + 1) hv]

private theorem gate_wait (M X D K : ℕ) (l r : List Job)
    (h : Fits (fstTime X) (sndTime M X D) (l ++ none :: r) 0 0 K)
    (hw : ∀ j ∈ l, discount M j ≤ base X) :
    bill M X D (l ++ none :: r) + (r.length + 1) *
      (2 * X * (ungate l).length + mass M (ungate l) - countG l * D) ≤ K := by
  have hs : Fits (fstTime X) (sndTime M X D) (l ++ none :: r) 0 (base X) K := by
    cases l with
    | nil =>
      obtain ⟨t, k, ht, _, hk, h⟩ := h
      exact ⟨t, k, ht, by simpa [fstTime] using ht, hk, h⟩
    | cons j l =>
      obtain ⟨t, k, ht, _, hk, h⟩ := h
      exact ⟨t, k, ht, by cases j <;> simp [fstTime] at ht <;> omega, hk, h⟩
  have hi : (l.map (fstTime X)).sum + countG l * D =
      (l.map (sndTime M X D)).sum + 2 * X * (ungate l).length + mass M (ungate l) := by
    clear h hs
    induction l with
    | nil => simp [mass, countG, ungate]
    | cons j l ih =>
      specialize ih (fun i hi => hw i (List.mem_cons_of_mem _ hi))
      have hj := hw j (by simp)
      cases j with
      | none =>
        have eg : countG (none :: l) = 1 + countG l := rfl
        rw [eg, show ungate (none :: l) = ungate l from rfl]
        simp only [List.map_cons, List.sum_cons, fstTime, sndTime]
        linarith
      | some p =>
        have eg : countG (some p :: l) = 0 + countG l := rfl
        rw [eg, show ungate (some p :: l) = p :: ungate l from rfl, List.length_cons, mass_cons]
        simp only [List.map_cons, List.sum_cons, fstTime, sndTime, Nat.mul_succ, zero_add]
        change wt M p ≤ base X at hj
        omega
  have hl := late_bound _ _ l r _ _ K hs
  rw [show 0 + (l.map (fstTime X)).sum + fstTime X none - (base X + (l.map (sndTime M X D)).sum) =
      2 * X * (ungate l).length + mass M (ungate l) - countG l * D by rw [fstTime]; omega] at hl
  exact hl

private theorem split_gate (l : List Job) (h : 0 < countG l) :
    ∃ p : List Pair, ∃ r, l = p.map some ++ none :: r := by
  induction l with
  | nil => simp [countG] at h
  | cons j l ih =>
    cases j with
    | none => exact ⟨[], l, rfl⟩
    | some a =>
      obtain ⟨p, r, rfl⟩ := ih (by simpa [countG, fee] using h)
      exact ⟨a :: p, r, rfl⟩

private theorem ungate_cons (j : Job) (l : List Job) :
    ungate (j :: l) = j.toList ++ ungate l := by cases j <;> rfl

private theorem ungate_app (l r : List Job) : ungate (l ++ r) = ungate l ++ ungate r := by
  simp [ungate]

private theorem ungate_some (p : List Pair) : ungate (p.map some) = p := by
  induction p with
  | nil => rfl
  | cons i p ih => rw [List.map_cons, ungate_cons, ih]; rfl

private theorem countG_app (l r : List Job) : countG (l ++ r) = countG l + countG r := by
  simp [countG]

private theorem countG_some (p : List Pair) : countG (p.map some) = 0 := by
  simp [countG, Function.comp_def, fee, List.map_const']

private theorem countG_cons (j : Job) (l : List Job) : countG (j :: l) = fee j + countG l := rfl

/-! ### Partitions from schedules -/

private theorem score_le (w : List ℕ) (M X D : ℕ) (hm : M = scale w) (hx : X = half M w)
    (p q : List Pair) (r : List Job) (hk : countG r = extra w.length)
    (hp : (p ++ q ++ ungate r).Perm (items w))
    (E : ℕ) (h : bill M X D (layout p q r) + (extra w.length + 1) * E ≤
      budget w.length X D (ideal M w))
    (hw : ∀ j ∈ layout p q r, discount M j ≤ base X) :
    (extra w.length + 1) * E + w.length * D + (w.length + 1) * X ≤
      p.length * D + mass M p + (p.length + q.length) * D +
      mass M (p ++ q) + w.length * mass M ((p ++ q ++ ungate r).take w.length) := by
  have len := hp.length_eq.trans (size_items w)
  rw [List.length_append, List.length_append] at len
  have sum : mass M (p ++ q ++ ungate r) = 2 * X := by
    rw [hx, ← mass_items]; exact (hp.map _).sum_eq
  rw [mass_append, mass_append] at sum
  have rl := (count_length r).trans (by rw [hk])
  have nl : (layout p q r).length = 2 * w.length + extra w.length + 2 := by
    simp only [layout, List.length_append, List.length_cons, List.length_map]; omega
  obtain ⟨hd, hf⟩ := layout_prices M p q r
  obtain ⟨hr, ht⟩ := tail_bound M r
  rw [hk] at hr ht
  have he := bill_identity M X D _ hw
  rw [nl, hd, hf, rl] at he
  have hb := (budget_ok w M X D hx).2
  rw [tri_succ (extra w.length + 1), tri_succ (extra w.length)] at hb
  have ha := bonus_bound _ _ hm _ hp
  rw [bonus_append, bonus_append, mass_append] at ha
  rw [mass_append]
  linarith only [he, ha, hr, h, hb, Nat.mul_le_mul_right D ht,
    congrArg (· * D) len, congrArg (extra w.length * ·) sum]

private theorem equal_mass (n X D a t U V P E : ℕ) (hd : D = delay n X)
    (h1 : 2 * X * a + U ≤ E) (h2 : 2 * X * t + V ≤ E + D)
    (hv : V ≤ 2 * X) (hp : P ≤ 2 * X) (hpv : n ≤ t → P ≤ V)
    (h : (extra n + 1) * E + n * D + (n + 1) * X ≤ a * D + U + t * D + V + n * P) :
    V = X := by
  by_cases hz : X = 0
  · omega
  have hX : 0 < X := Nat.pos_of_ne_zero hz
  have hu : a * D + U ≤ (n + 1) * E := by
    rw [hd, delay]
    linarith only [Nat.mul_le_mul_left (n + 1) h1, Nat.zero_le (X * a), Nat.zero_le (n * U)]
  unfold extra at h
  have H : (n + 2) * E + n * D + (n + 1) * X ≤ t * D + V + n * P := by linarith only [h, hu]
  have hnt : n ≤ t := by
    by_contra! hlt
    have hd' : (n + 1) * X < D := by rw [hd, delay]; nlinarith
    linarith only [Nat.mul_le_mul_right D hlt, H, hv, Nat.mul_le_mul_left n hp, hd',
      Nat.zero_le ((n + 2) * E)]
  have hE : E = 0 := by
    have h3 := Nat.mul_le_mul_left (n + 1) h2
    rw [hd, delay] at H h3
    linarith only [H, h3, Nat.mul_le_mul_left n (hpv hnt), Nat.mul_le_mul_right X hnt,
      Nat.zero_le E]
  rw [hE, hd, delay] at h2
  have ht : n = t := by
    by_contra hne
    have hlt : n + 1 ≤ t := by omega
    nlinarith
  rw [← ht] at h2 H
  have hi := hpv hnt
  nlinarith

private theorem recover (w : List ℕ) (s r : List Pair) (hp : (s ++ r).Perm (items w))
    (h : mass (scale w) s = half (scale w) w) : Partition.PartitionFeasible w := by
  have ht : (s.map Prod.snd).Subperm ((items w).map Prod.snd) := by
    have he := hp.map Prod.snd
    rw [List.map_append] at he
    exact (List.sublist_append_left _ _).subperm.trans he.subperm
  have hf : ((items w).map Prod.snd).filter (· != 0) = w.filter (· != 0) := by
    clear h hp ht
    induction w with
    | nil => rfl
    | cons a w ih => simp [items, ih, List.filter_cons]
  have ht' := ht.filter (· != 0)
  rw [hf] at ht'
  obtain ⟨l, hl, hl'⟩ := ht'
  have he : l.sum = (s.map Prod.snd).sum := by
    have hz (u : List ℕ) : (u.filter (· != 0)).sum = u.sum := by
      induction u with
      | nil => rfl
      | cons a u ih => by_cases ha : a = 0 <;> simp [ha, ih]
    rw [hl.sum_eq, hz]
  have sub := hl'.trans List.filter_sublist
  have hle := sub.sum_le_sum (fun _ _ => Nat.zero_le _)
  refine ⟨l, sub, ?_⟩
  rw [mass, half] at h
  unfold wt at h
  rw [List.sum_map_add, List.sum_map_mul_left _ Prod.fst, List.sum_map_mul_left _ Prod.snd,
    ← he, mul_assoc, mul_left_comm 2, mul_assoc (scale w) w.length] at h
  have e := congrArg (· % scale w) h
  rw [Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
    Nat.mod_eq_of_lt (show 2 * l.sum < scale w by unfold scale; omega),
    Nat.mod_eq_of_lt (show w.sum < scale w by unfold scale; omega)] at e
  omega

private theorem unpack (w : List ℕ) (M X D : ℕ) (hm : M = scale w) (hx : X = half M w)
    (hd : D = delay w.length X) (t : List Job) (hp : t.Perm (stock w))
    (h : Fits (fstTime X) (sndTime M X D) t 0 0 (budget w.length X D (ideal M w))) :
    Partition.PartitionFeasible w := by
  have hg := gate_prices M (extra w.length + 2)
  have hc : countG t = extra w.length + 2 := by
    have hi : countG t = countG (stock w) := (hp.map fee).sum_eq
    rw [hi, stock, countG_app, countG_some, hg.2.2.2, zero_add]
  obtain ⟨p, u, rfl⟩ := split_gate t (by omega)
  rw [countG_app, countG_some, zero_add, countG_cons, fee] at hc
  obtain ⟨q, r, rfl⟩ := split_gate u (by omega)
  rw [countG_app, countG_some, zero_add, countG_cons, fee] at hc
  have hk : countG r = extra w.length := by omega
  change (layout p q r).Perm (stock w) at hp
  have hw (j) (hj : j ∈ layout p q r) := stock_bound _ _ _ hx j (hp.mem_iff.mp hj)
  have perm : (p ++ q ++ ungate r).Perm (items w) := by
    have hu : (ungate (layout p q r)).Perm (ungate (stock w)) := hp.filterMap id
    simpa only [layout, stock, ungate_app, ungate_some, ungate_cons, Option.toList_none,
      List.nil_append, List.append_assoc, hg.2.2.1, List.append_nil] using hu
  let g := extra w.length + 1
  let z := 2 * X * p.length + mass M p
  let y := 2 * X * (p.length + q.length) + mass M (p ++ q) - D
  have hr := count_length r
  have h1 := gate_wait M X D _ (p.map some) (q.map some ++ none :: r) h
    (fun j hj => hw j (List.mem_append_left _ hj))
  rw [ungate_some, countG_some, zero_mul, Nat.sub_zero] at h1
  have hl : bill M X D (layout p q r) + g * z ≤ budget w.length X D (ideal M w) := by
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right z ?_) _) h1
    simp only [g, List.length_append, List.length_cons]; omega
  let l := p.map some ++ none :: q.map some
  have he : l ++ none :: r = layout p q r := by simp [layout, l]
  have h2 := gate_wait M X D _ l r (by rw [he]; exact h :
      Fits (fstTime X) (sndTime M X D) (l ++ none :: r) 0 0 (budget w.length X D (ideal M w)))
    (fun j hj => hw j (he ▸ List.mem_append_left (none :: r) hj))
  have eu : ungate l = p ++ q := by simp [l, ungate_app, ungate_some, ungate_cons]
  have ec : countG l = 1 := by simp [l, countG_app, countG_some, countG_cons, fee]
  rw [he, eu, ec, one_mul, List.length_append] at h2
  have hu : bill M X D (layout p q r) + g * y ≤ budget w.length X D (ideal M w) := by
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right y ?_) _) h2
    unfold g; omega
  have hmax : bill M X D (layout p q r) + g * max z y ≤ budget w.length X D (ideal M w) := by
    rcases le_total z y with e | e
    · rwa [max_eq_right e]
    · rwa [max_eq_left e]
  have hb := score_le w M X D hm hx p q r hk perm _ hmax hw
  have hs : mass M (p ++ q ++ ungate r) = 2 * X := by
    rw [hx, ← mass_items]; exact (perm.map _).sum_eq
  have hmle {s t : List Pair} (st : s.Sublist t) : mass M s ≤ mass M t :=
    (st.map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have hv := equal_mass w.length X D p.length (p.length + q.length) (mass M p)
    (mass M (p ++ q)) _ (max z y) hd (le_max_left z y) (by unfold y; omega)
    ((hmle (List.sublist_append_left _ _)).trans hs.le)
    ((hmle (List.take_sublist _ _)).trans hs.le) (by
      intro ht
      rw [List.take_append_of_le_length (by rw [List.length_append]; exact ht)]
      exact hmle (List.take_sublist ..)) hb
  subst X M
  exact recover w _ _ perm hv

private theorem correct (w : List ℕ) :
    Partition.partitionDec (bitEncode w) =
      twoProcessorFlowShopMeanFlowTimeDec (bitEncode (shop w)) := by
  let M := scale w
  let X := half M w
  let D := delay w.length X
  have ha (j) (_ : j ∈ stock w) : 0 < fstTime X j := by cases j <;> simp [fstTime, base]
  have hb (j) (hj : j ∈ stock w) : 0 < sndTime M X D j := by
    cases j with
    | none => simp [sndTime, base]
    | some p =>
      have hp : p ∈ items w := by simpa [stock, gates] using hj
      have hw := List.le_sum_of_mem (List.mem_map_of_mem (f := wt M) hp)
      change wt M p ≤ mass M (items w) at hw
      rw [mass_items] at hw
      exact Nat.sub_pos_of_lt (Nat.lt_succ_of_le hw)
  rw [Bool.eq_iff_iff, Partition.partitionDec_bitEncode]
  simp only [twoProcessorFlowShopMeanFlowTimeDec, bitDecode_bitEncode, decide_eq_true_eq,
    well_formed, true_and]
  rw [shop, schedule_iff _ _ _ _ ha hb]
  exact ⟨pack w M X D rfl rfl, fun ⟨t, hp, h⟩ => unpack w M X D rfl rfl rfl t hp h⟩

/-! ### Polynomial-time construction on canonical encodings -/

open Computability Cslib.Complexity.PolynomialEncoding
open StreamScan FrameLoop BinaryNatArith

private abbrev Bits := List Bool

private def Emits {α β : Type} [BitstringEncoding β] (ctx : α → Bits) (f : α → β) : Prop :=
  ∃ g : Bits → β, IsPolyTime g ∧ ∀ z, g (ctx z) = f z

private def indexed {α : Type} (ctx : α → Bits) (z : α × ℕ) :=
  delimit (List.replicate z.2 false) ++ ctx z.1

section Emission

variable {α β γ δ : Type} [BitstringEncoding β] [BitstringEncoding γ] [BitstringEncoding δ]
  {ctx : α → Bits} {f : α → β} {g : α → γ} {a b : α → ℕ} {p q : α → Bits}

private theorem Emits.post (hf : Emits ctx f) {k : β → γ} (hk : IsPolyTime k) :
    Emits ctx (fun z => k (f z)) := by
  obtain ⟨F, hF, e⟩ := hf
  exact ⟨_, hF.comp hk, by simp [e]⟩

private theorem Emits.bin (hf : Emits ctx f) (hg : Emits ctx g) {k : β × γ → δ}
    (hk : IsPolyTime k) :
    Emits ctx (fun z => k (f z, g z)) := by
  obtain ⟨F, hF, e⟩ := hf
  obtain ⟨G, hG, e'⟩ := hg
  exact ⟨_, PolyTime.comp2 hF hG hk, by simp [e, e']⟩

private theorem Emits.lift (hf : Emits ctx f) : Emits (indexed ctx) (fun z => f z.1) := by
  obtain ⟨F, hF, e⟩ := hf
  exact ⟨_, polyAfterFrame.comp hF, by simp [indexed, e]⟩

private theorem constE (c : β) : Emits ctx (fun _ => c) := ⟨_, PolyTime.const c, fun _ => rfl⟩

private theorem Emits.add (ha : Emits ctx a) (hb : Emits ctx b) :
    Emits ctx (fun z => a z + b z) := ha.bin hb PolyTime.natAdd

private theorem Emits.mul (ha : Emits ctx a) (hb : Emits ctx b) :
    Emits ctx (fun z => a z * b z) := ha.bin hb isPolyTime_natMul

private theorem Emits.sub (ha : Emits ctx a) (hb : Emits ctx b) :
    Emits ctx (fun z => a z - b z) := ha.bin hb isPolyTime_natSub

private theorem Emits.triangle (ha : Emits ctx a) : Emits ctx (fun z => tri (a z)) :=
  (ha.mul (ha.add (constE 1))).post PolyTime.natHalf

private theorem Emits.append (hp : Emits ctx p) (hq : Emits ctx q) :
    Emits ctx (fun z => p z ++ q z) := hp.bin hq PolyTime.append

private theorem Emits.frame (hp : Emits ctx p) : Emits ctx (fun z => delimit (p z)) :=
  hp.post polyDelimit

private theorem Emits.nat (ha : Emits ctx a) : Emits ctx (fun z => bitEncode (a z)) :=
  ha.post PolyTime.natBits

private theorem Emits.elem (ha : Emits ctx a) : Emits ctx (fun z => delimit (bitEncode (a z))) :=
  ha.nat.frame

private theorem Emits.two (ha : Emits ctx a) (hb : Emits ctx b) :
    Emits ctx (fun z => delimit (bitEncode [a z, b z])) := by
  have hh := (ha.elem.append hb.elem).frame
  simpa only [DenseSAT.Converter.bitEncode_cons, PolyTime.bitEncode_nil, List.append_nil] using hh

private theorem emitRange {n : α → ℕ} {body : α × ℕ → Bits}
    (hn : Emits ctx (fun z => List.replicate (n z) false)) (hb : Emits (indexed ctx) body) :
    Emits ctx (fun z => (List.range (n z)).flatMap fun i => body (z, i)) := by
  obtain ⟨N, hN, en⟩ := hn
  obtain ⟨F, hF, ef⟩ := hb
  have h := polyTabulate hN (PolyTime.polyId (α := Bits))
    (f := fun i x => F (delimit i ++ x)) ((polyPack polyFirstFrame polyAfterFrame).comp hF)
  refine ⟨_, h, fun z => ?_⟩
  rw [en, List.length_replicate]
  exact congrArg (fun g => (List.range (n z)).flatMap g) (funext fun i => ef (z, i))

private theorem Emits.total {w : α → List ℕ} (hw : Emits ctx (fun z => bitEncode (w z))) :
    Emits ctx (fun z => (w z).sum) := by
  have ht := hw.post (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)
  have h (s : List ℕ) : firstFrame (Partition.reduceToSubsetSum (bitEncode s)) =
      encodeNat s.sum := by
    have e : Partition.reduceToSubsetSum (bitEncode s) =
        delimit (encodeNat s.sum) ++ bitEncode (s.map (· * 2)) := by
      rw [Partition.reduceToSubsetSum, bitDecode_bitEncode, DenseSAT.Converter.bitEncode_eq_flatMap
        (s.map (· * 2))]
      rfl
    rw [e, firstFrame_delimit]
  simpa only [Function.comp_apply, h, decode_encodeNat] using ht.post PolyTime.bitsNat

end Emission

private def src (w : List ℕ) := bitEncode w
private abbrev Pos := List ℕ × ℕ

private theorem emitLen : Emits src (fun w => List.replicate w.length false) := by
  have h : IsPolyTime (marks [false]) := polyBlocks _ _ _
  refine ⟨_, h, fun w => ?_⟩
  change marks [false] ((w.map encodeNat).map delimit).flatten = _
  rw [marks_frames, List.length_map, List.flatten_replicate_singleton]

private theorem emitEntry : Emits (indexed src) (fun z : Pos => z.1.getD z.2 0) := by
  have hi := polyFirstFrame.comp (PolyTime.length.comp PolyTime.natBits)
  refine ⟨_, (polyFrameAt hi polyAfterFrame).comp PolyTime.bitsNat, fun z => ?_⟩
  simp only [Function.comp_apply, indexed, afterFrame_delimit, firstFrame_delimit,
    List.length_replicate]
  change decodeNat (frameAt (encodeNat z.2) ((z.1.map encodeNat).map delimit).flatten) = _
  rw [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases z.1[z.2]? <;> simp [decode_encodeNat, show decodeNat [] = 0 from rfl]

private theorem emitSize : Emits src List.length := by
  simpa only [List.length_replicate] using emitLen.post PolyTime.length

private theorem emitSum : Emits src List.sum := by
  have h : Emits src (fun w => bitEncode w) := ⟨_, PolyTime.polyId, fun _ => rfl⟩
  exact h.total

private theorem emitM : Emits src scale := ((constE 2).mul emitSum).add (constE 1)

private theorem emitX : Emits src (fun w => half (scale w) w) :=
  ((emitM.mul emitSize).mul (emitSize.add (constE 1))).add emitSum

private theorem emitD : Emits src (fun w => delay w.length (half (scale w) w)) :=
  (((constE 2).mul emitSize).add (constE 1)).mul emitX

private theorem emitB : Emits src (fun w => base (half (scale w) w)) :=
  ((constE 2).mul emitX).add (constE 1)

private def rankAt (z : Pos) := z.1.length - z.2
private def firstAt (z : Pos) : Pair := (rankAt z, z.1.getD z.2 0)
private def secondAt (z : Pos) : Pair := (rankAt z, 0)

private theorem emitRank : Emits (indexed src) rankAt := by
  have hi : Emits (indexed src) (fun z => z.2) :=
    ⟨_, polyFirstFrame.comp PolyTime.length, by simp [indexed]⟩
  exact emitSize.lift.sub hi

private theorem emitWt : Emits (indexed src) (fun z => wt (scale z.1) (firstAt z)) ∧
    Emits (indexed src) (fun z => wt (scale z.1) (secondAt z)) := by
  have h := ((constE 2).mul emitM.lift).mul emitRank
  exact ⟨h.add ((constE 2).mul emitEntry), h.add ((constE 2).mul (constE 0))⟩

private theorem items_table (w : List ℕ) (f : Pair → Bits) :
    (items w).flatMap f = (List.range w.length).flatMap fun i =>
      f (firstAt (w, i)) ++ f (secondAt (w, i)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [items, List.flatMap_cons, List.flatMap_cons, ih, List.length_cons,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [firstAt, secondAt, rankAt, List.length_cons, Nat.sub_zero,
      Nat.succ_sub_succ_eq_sub, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.append_assoc]

private theorem emitItems {β : Type} [BitstringEncoding β] (f : List ℕ → Pair → β)
    (h₁ : Emits (indexed src) (fun z => delimit (bitEncode (f z.1 (firstAt z)))))
    (h₂ : Emits (indexed src) (fun z => delimit (bitEncode (f z.1 (secondAt z))))) :
    Emits src (fun w => bitEncode ((items w).map (f w))) := by
  have h := emitRange emitLen (h₁.append h₂)
  simpa only [DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map, Function.comp_def,
    items_table] using h

private theorem emitIdeal : Emits src (fun w => ideal (scale w) w) := by
  have h := emitItems (fun w => value (scale w)) (emitRank.mul emitWt.1).elem
    (emitRank.mul emitWt.2).elem
  exact h.total

private theorem emitBudget : Emits src (fun w => budget w.length (half (scale w) w)
    (delay w.length (half (scale w) w)) (ideal (scale w) w)) := by
  have hk : Emits src (fun w => extra w.length) := ((constE 2).mul emitSize).add (constE 2)
  have hn := (((constE 2).mul emitSize).add hk).add (constE 2)
  have h₁ := (hn.add hn.triangle).mul emitB
  have h₂ := (((hk.add (constE 2)).triangle).add ((constE 3).mul emitSize)).mul emitD
  have h₃ := ((hk.mul ((constE 2).mul emitX)).add emitIdeal).add
    ((emitSize.add (constE 1)).mul emitX)
  exact (h₁.add h₂).sub h₃

private theorem emitGates : Emits src (fun w => bitEncode ((gates (extra w.length + 2)).map
    fun j => [fstTime (half (scale w) w) j,
      sndTime (scale w) (half (scale w) w) (delay w.length (half (scale w) w)) j])) := by
  have hc : Emits src (fun w => List.replicate (extra w.length + 2) false) := by
    simpa only [extra, two_mul, List.replicate_add] using
      (((emitLen.append emitLen).append (constE (List.replicate 2 false))).append
        (constE (List.replicate 2 false)))
  have h := emitRange hc (emitB.two (emitB.add emitD)).lift
  have he (n : ℕ) (x : Bits) : (List.range n).flatMap (fun _ => x) =
      (List.replicate n x).flatten := by rw [List.flatMap_def, List.map_const', List.length_range]
  simpa only [gates, List.map_replicate, fstTime, sndTime, he,
    show ∀ n (x : List ℕ), bitEncode (List.replicate n x) =
      (List.replicate n (delimit (bitEncode x))).flatten from fun n x => by
        change (((List.replicate n x).map bitEncode).map delimit).flatten = _
        rw [List.map_replicate, List.map_replicate]] using h

private theorem emitShop : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    ∀ w : List ℕ, f (bitEncode w) = bitEncode (shop w) := by
  have ha := (emitB.add ((constE 2).mul emitX)).lift
  have hi := emitItems (fun w p => [fstTime (half (scale w) w) (some p),
    sndTime (scale w) (half (scale w) w) (delay w.length (half (scale w) w)) (some p)])
    (ha.two (emitB.lift.sub emitWt.1)) (ha.two (emitB.lift.sub emitWt.2))
  have h := ((constE 2).elem).append ((hi.append emitGates).frame.append emitBudget.nat)
  change Emits src (fun w => bitEncode (shop w))
  simpa only [shop, stock, List.map_append, List.map_map, Function.comp_def,
    PolyTime.bitEncode_pair, PolyTime.bitEncode_append] using h

/-- **SAT reduces to TWO-PROCESSOR FLOW-SHOP MEAN FLOW TIME.** The reduction is polynomial-time
and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS15], comment; Garey, Johnson
and Sethi (1976). -/
public theorem satDec_polyManyOneRed_twoProcessorFlowShopMeanFlowTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorFlowShopMeanFlowTimeDec := by
  obtain ⟨f, hf, he⟩ := emitShop
  apply (subsetSumDec_npHard _ SatVerifier.Machine.satDec_mem_NP).trans
  refine ⟨f ∘ Partition.reduceFromSubsetSum,
    Partition.HardnessMachine.isPolyTime_reduceFromSubsetSum.comp hf, fun x => ?_⟩
  rw [Partition.reduceFromSubsetSum_correct, Function.comp_apply, Partition.reduceFromSubsetSum]
  cases SSVerify.decodeSS x with
  | none => rw [he]; exact correct [1]
  | some p => rw [he]; exact correct (Partition.fromSubsetSum p.1 p.2)

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopMeanFlowTime
