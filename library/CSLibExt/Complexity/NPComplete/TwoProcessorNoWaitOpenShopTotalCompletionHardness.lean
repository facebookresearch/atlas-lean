/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletionDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.NumericalMatchingWithTargetSums
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.Karp.PartitionReductions
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# SAT reduces to two-machine no-wait open shop with a total completion bound

We reduce from numerical matching with target sums. The common part of the processing
lengths forces overlap in pairs. The two jobs of a pair must exchange machines at the
same time. Once the tags on their lengths match, the completion bound leaves no room
for idle time. The difference of the two machine clocks then records a numerical match
in each successive group of three pairs.

## References

The reduction is derived here. For the problem classification:

* W. Kubiak, C. Sriskandarajah and K. Zaras, *A note on the complexity of openshop scheduling
  problems*, INFOR 29 (1991), 284–294, doi:10.1080/03155986.1991.11732176, abstract
  (not read; unverified).
* P. Brucker and S. Knust, *Complexity results for scheduling problems*, University of Osnabrück,
  open-shop problems with no wait, `O2|no-wait|ΣC_i` (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion

open Finset
open OpenShopScheduling (OpenShopSchedulingInstance)
open NoWaitFlowShopScheduling (taskLength)
open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding

/-! ### Pairing the jobs by start time -/

private def apart {J : Type} (s a : J → ℕ) : Prop :=
  ∀ i j, i ≠ j → s i + a i ≤ s j ∨ s j + a j ≤ s i

private structure Plan {J : Type} (a b : J → ℕ) where
  s : J → ℕ
  t : J → ℕ
  left : apart s a
  right : apart t b
  move : ∀ j, s j + a j = t j ∨ t j + b j = s j

private abbrev shop (l : List (List ℕ)) (K : ℕ) : OpenShopSchedulingInstance := (2, l, K)

section Scheduling

variable {J : Type} {a b : J → ℕ} {p : ℕ}

private def Plan.start (P : Plan a b) (j : J) := min (P.s j) (P.t j)

private def Plan.done (P : Plan a b) (j : J) := P.start j + a j + b j

-- At every instant from start to completion, a job occupies one of the machines.
private theorem Plan.busy (P : Plan a b) (j : J) (u : ℕ) (h : P.start j ≤ u)
    (h' : u < P.done j) :
    (P.s j ≤ u ∧ u < P.s j + a j) ∨ (P.t j ≤ u ∧ u < P.t j + b j) := by
  unfold done start at h'
  unfold start at h
  rcases P.move j with h | h <;> omega

private theorem Plan.capacity (P : Plan a b) {i j k : J} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (h : P.start i ≤ P.start j) (h' : P.start j ≤ P.start k) :
    P.done i ≤ P.start k ∨ P.done j ≤ P.start k ∨ P.done k ≤ P.start k := by
  by_contra! hn
  have hi := P.busy i _ (h.trans h') hn.1
  have hj := P.busy j _ h' hn.2.1
  have hk := P.busy k _ le_rfl hn.2.2
  have l₁ := P.left _ _ ij
  have l₂ := P.left _ _ ik
  have l₃ := P.left _ _ jk
  have r₁ := P.right _ _ ij
  have r₂ := P.right _ _ ik
  have r₃ := P.right _ _ jk
  omega

private abbrev Order (p : ℕ) (J : Type) := (Fin p × Fin 2) ≃ J

private theorem pairSum [Fintype J] (e : Order p J) (f : J → ℕ) :
    ∑ j, f j = ∑ i : Fin p, (f (e (i, 0)) + f (e (i, 1))) := by
  rw [← e.sum_comp f, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]

private theorem baseline (p S : ℕ) :
    ∑ i : Fin p, 2 * S * (i.val + 1) = S * p * (p + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 * S * (i + 1))]
  induction p with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

private theorem sortedPairs [Fintype J] (P : Plan a b) (hc : Fintype.card J = 2 * p)
    {S : ℕ} (hs : 0 < S) (hjob : ∀ j, S ≤ a j + b j) :
    ∃ e : Order p J, ∀ i : Fin p, ∀ r : Fin 2, S * i.val ≤ P.start (e (i, r)) := by
  let f := (Fintype.equivFinOfCardEq hc).symm
  let g := (Tuple.sort (P.start ∘ f)).trans f
  have hm : Monotone (P.start ∘ g) := Tuple.monotone_sort (P.start ∘ f)
  have stride (i : Fin (2 * p)) (hi : i.val + 2 < 2 * p) :
      P.start (g i) + S ≤ P.start (g ⟨i.val + 2, hi⟩) := by
    let j : Fin (2 * p) := ⟨i.val + 1, by omega⟩
    let k : Fin (2 * p) := ⟨i.val + 2, hi⟩
    have hij : i < j := by simp [j, Fin.lt_def]
    have hjk : j < k := by simp [j, k, Fin.lt_def]
    have h₁ : P.start (g i) ≤ P.start (g j) := hm hij.le
    have h₂ : P.start (g j) ≤ P.start (g k) := hm hjk.le
    have h := P.capacity (g.injective.ne hij.ne) (g.injective.ne (hij.trans hjk).ne)
      (g.injective.ne hjk.ne) h₁ h₂
    have := hjob (g i)
    have := hjob (g j)
    have := hjob (g k)
    unfold Plan.done at h
    change _ ≤ P.start (g k)
    omega
  let idx : Fin p × Fin 2 → Fin (2 * p) := fun z => ⟨2 * z.1.val + z.2.val, by omega⟩
  have hb : Function.Bijective idx := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [mul_comm]⟩
    rintro ⟨i,r⟩ ⟨j,s⟩ h
    have := congrArg Fin.val h
    simp only [idx] at this
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  refine ⟨(Equiv.ofBijective idx hb).trans g, ?_⟩
  rintro ⟨i,hi⟩ r
  change S * i ≤ P.start (g ⟨2 * i + r.val, _⟩)
  induction i with
  | zero => simp
  | succ i ih =>
    have h := stride ⟨2 * i + r.val, by omega⟩ (by dsimp; omega)
    rw [Nat.mul_succ]
    refine ((Nat.add_le_add_right (ih (by omega)) S).trans h).trans_eq ?_
    congr 2
    exact Fin.ext (by dsimp; omega)

-- A single late start would consume more than the slack in the entire objective.
private theorem startWindow [Fintype J] (P : Plan a b) (hc : Fintype.card J = 2 * p)
    {S E : ℕ} (hs : 0 < S) (hjob : ∀ j, S ≤ a j + b j)
    (hcost : ∑ j, P.done j ≤ S * p * (p + 1) + E) :
    ∃ e : Order p J, ∀ i : Fin p, ∀ r : Fin 2,
      S * i.val ≤ P.start (e (i, r)) ∧ P.start (e (i, r)) ≤ S * i.val + E := by
  obtain ⟨e, he⟩ := sortedPairs P hc hs hjob
  let extra (i : Fin p) := P.done (e (i, 0)) + P.done (e (i, 1)) - 2 * S * (i.val + 1)
  have eq (i : Fin p) : 2 * S * (i.val + 1) + extra i =
      P.done (e (i, 0)) + P.done (e (i, 1)) := by
    apply Nat.add_sub_of_le
    have := he i 0
    have := he i 1
    have := hjob (e (i, 0))
    have := hjob (e (i, 1))
    unfold Plan.done
    rw [mul_add, mul_one, mul_assoc]
    omega
  rw [pairSum e, ← sum_congr rfl (fun i _ => eq i), sum_add_distrib, baseline] at hcost
  refine ⟨e, fun i r => ⟨he i r, ?_⟩⟩
  have hl := single_le_sum (f := extra) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h := eq i
  have := he i 0
  have := he i 1
  have := hjob (e (i, 0))
  have := hjob (e (i, 1))
  unfold Plan.done at h
  rw [mul_add, mul_one, mul_assoc] at h
  rcases show r = 0 ∨ r = 1 by omega with rfl | rfl <;> omega

/-! ### Simultaneous transfers and idle time -/

-- The two first operations overlap. The earlier transfer cannot use the other
-- machine while it is occupied, so both transfers must occur at the same instant.
private theorem synchronize (P : Plan a b) {E t : ℕ} (hl : ∀ j, E < a j ∧ E < b j)
    {x y : J} (hxy : x ≠ y) (hx : t ≤ P.start x ∧ P.start x ≤ t + E)
    (hy : t ≤ P.start y ∧ P.start y ≤ t + E) :
    (P.s x = P.start x ∧ P.t y = P.start y ∧ P.t x = P.s y) ∨
    (P.s y = P.start y ∧ P.t x = P.start x ∧ P.t y = P.s x) := by
  have := P.left _ _ hxy
  have := P.right _ _ hxy
  have := P.move x
  have := P.move y
  have := hl x
  have := hl y
  unfold Plan.start at *
  omega

private theorem orient (P : Plan a b) (e : Order p J) {E S : ℕ}
    (hl : ∀ j, E < a j ∧ E < b j)
    (hw : ∀ i : Fin p, ∀ r : Fin 2,
      S * i.val ≤ P.start (e (i, r)) ∧ P.start (e (i, r)) ≤ S * i.val + E) :
    ∃ d : Order p J, ∀ i : Fin p,
      let x := d (i, 0)
      let y := d (i, 1)
      S * i.val ≤ P.s x ∧ P.s x ≤ S * i.val + E ∧
      S * i.val ≤ P.t y ∧ P.t y ≤ S * i.val + E ∧
      P.s x + a x = P.t x ∧ P.t y + b y = P.s y ∧ P.t x = P.s y := by
  have h (i : Fin p) : ∃ f : Equiv.Perm (Fin 2),
      P.s (e (i, f 0)) = P.start (e (i, f 0)) ∧ P.t (e (i, f 1)) = P.start (e (i, f 1)) ∧
      P.t (e (i, f 0)) = P.s (e (i, f 1)) := by
    rcases synchronize P hl (e.injective.ne (by simp)) (hw i 0) (hw i 1) with h | h
    · exact ⟨Equiv.refl _, h⟩
    · exact ⟨Equiv.swap 0 1, by simpa using h⟩
  choose f hf using h
  let perm : Equiv.Perm (Fin p × Fin 2) :=
    { toFun := fun z => (z.1, f z.1 z.2)
      invFun := fun z => (z.1, (f z.1).symm z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  let d : Order p J := perm.trans e
  refine ⟨d, fun i => ?_⟩
  let x := d (i, 0)
  let y := d (i, 1)
  have hs : P.s x = P.start x ∧ P.t y = P.start y ∧ P.t x = P.s y := hf i
  have hx : S * i.val ≤ P.start x ∧ P.start x ≤ S * i.val + E := hw i (f i 0)
  have hy : S * i.val ≤ P.start y ∧ P.start y ≤ S * i.val + E := hw i (f i 1)
  rw [← hs.1] at hx
  rw [← hs.2.1] at hy
  refine ⟨hx.1, hx.2, hy.1, hy.2, ?_, ?_, hs.2.2⟩
  · have := P.move x
    have := hl x
    unfold Plan.start at hs
    change P.s x + a x = P.t x
    omega
  · have := P.move y
    have := hl y
    unfold Plan.start at hs
    change P.t y + b y = P.s y
    omega

private def enter (a b : J → ℕ) (e : Order p J) (i : Fin p) : ℤ :=
  (b (e (i, 1)) : ℤ) - a (e (i, 0))

private def leave (a b : J → ℕ) (e : Order p J) (i : Fin p) : ℤ :=
  (a (e (i, 1)) : ℤ) - b (e (i, 0))

private structure Chain (a b : J → ℕ) (A : ℕ) (e : Order p J) : Prop where
  balanced : ∀ i, a (e (i, 0)) + b (e (i, 0)) + a (e (i, 1)) + b (e (i, 1)) = 2 * A
  first : ∀ i, i.val = 0 → enter a b e i = 0
  link : ∀ i j, i.val + 1 = j.val → leave a b e i = enter a b e j

-- The total of the two machine clocks grows by at least the work in a pair.
-- Equality in the sum of completion times forces equality at every step.
private theorem tight {A : ℕ} (u v : Fin p → ℕ)
    (step : ∀ i j : Fin p, i.val + 1 = j.val → u i + v i + 2 * A ≤ u j + v j)
    (cost : ∑ i, (u i + v i + 2 * A) ≤ A * p * (p + 1)) :
    ∀ i, u i + v i = 2 * A * i.val := by
  have lo (i : Fin p) : 2 * A * i.val ≤ u i + v i := by
    rcases i with ⟨n, hn⟩
    induction n with
    | zero => simp
    | succ n ih =>
      change 2 * A * (n + 1) ≤ _
      rw [Nat.mul_succ]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans (step _ _ rfl)
  have h (i : Fin p) (_ : i ∈ univ) : 2 * A * (i.val + 1) ≤ u i + v i + 2 * A := by
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (lo i) _
  rw [← baseline] at cost
  intro i
  have hi := (sum_eq_sum_iff_of_le h).mp (le_antisymm (sum_le_sum h) cost) i (mem_univ i)
  rw [Nat.mul_succ] at hi
  omega

private theorem ofPlan [Fintype J] (P : Plan a b) (hc : Fintype.card J = 2 * p)
    {S E A : ℕ} (hs : 0 < S) (hjob : ∀ j, S ≤ a j + b j)
    (hl : ∀ j, E < a j ∧ E < b j ∧ E + a j < S)
    (hbal : ∀ x y, a x ≤ b y + E → b y ≤ a x + E → a x + b x + a y + b y = 2 * A)
    (hE : A * p * (p + 1) = S * p * (p + 1) + E)
    (hcost : ∑ j, P.done j ≤ A * p * (p + 1)) :
    ∃ e : Order p J, Chain a b A e ∧ ∀ i,
      a (e (i, 0)) ≤ b (e (i, 1)) + E ∧ b (e (i, 1)) ≤ a (e (i, 0)) + E := by
  obtain ⟨d, hd⟩ := startWindow P hc hs hjob (hcost.trans_eq hE)
  obtain ⟨e, he⟩ := orient P d (fun j => ⟨(hl j).1, (hl j).2.1⟩) hd
  let x (i : Fin p) := e (i, 0)
  let y (i : Fin p) := e (i, 1)
  let u (i : Fin p) := P.s (x i)
  let v (i : Fin p) := P.t (y i)
  have ht (i : Fin p) : S * i.val ≤ u i ∧ u i ≤ S * i.val + E ∧
      S * i.val ≤ v i ∧ v i ≤ S * i.val + E ∧ u i + a (x i) = P.t (x i) ∧
      v i + b (y i) = P.s (y i) ∧ P.t (x i) = P.s (y i) := he i
  have near (i : Fin p) : a (x i) ≤ b (y i) + E ∧ b (y i) ≤ a (x i) + E := by
    have := ht i
    omega
  have bal (i : Fin p) : a (x i) + b (x i) + a (y i) + b (y i) = 2 * A :=
    hbal _ _ (near i).1 (near i).2
  have next (i j : Fin p) (h : i.val + 1 = j.val) :
      P.s (y i) + a (y i) ≤ u j ∧ P.t (x i) + b (x i) ≤ v j := by
    have l : P.s (y i) + a (y i) ≤ u j ∨ u j + a (x j) ≤ P.s (y i) :=
      P.left _ _ (e.injective.ne (by simp))
    have r : P.t (x i) + b (x i) ≤ v j ∨ v j + b (y j) ≤ P.t (x i) :=
      P.right _ _ (e.injective.ne (by simp))
    have := ht i
    have hj := ht j
    rw [← h, Nat.mul_succ] at hj
    have := hl (x i)
    omega
  have step (i j : Fin p) (h : i.val + 1 = j.val) : u i + v i + 2 * A ≤ u j + v j := by
    have := next i j h
    have := ht i
    have := bal i
    omega
  have cost : ∑ i, (u i + v i + 2 * A) ≤ A * p * (p + 1) := by
    rw [pairSum e] at hcost
    refine le_trans (sum_le_sum fun i _ => ?_) hcost
    change u i + v i + 2 * A ≤ P.done (x i) + P.done (y i)
    have h := ht i
    have := bal i
    unfold Plan.done Plan.start
    unfold u v at h ⊢
    omega
  have eq := tight u v step cost
  refine ⟨e, ⟨bal, ?_, ?_⟩, near⟩
  · intro i hi
    have h := eq i
    rw [hi, mul_zero] at h
    have := ht i
    change (b (y i) : ℤ) - a (x i) = 0
    omega
  · intro i j hij
    have := ht i
    have := ht j
    have := next i j hij
    have := bal i
    have := eq i
    have h := eq j
    rw [← hij, Nat.mul_succ] at h
    change (a (y i) : ℤ) - b (x i) = (b (y j) : ℤ) - a (x j)
    omega

/-! ### Scheduling a chain without idle time -/

private def load (a : J → ℕ) (e : Order p J) (k : ℕ) :=
  ∑ i ∈ univ.filter (fun i : Fin p => i.val < k), (a (e (i, 0)) + a (e (i, 1)))

private theorem load_step (a : J → ℕ) (e : Order p J) (i : Fin p) :
    load a e (i.val + 1) = load a e i.val + a (e (i, 0)) + a (e (i, 1)) := by
  classical
  have h : univ.filter (fun j : Fin p => j.val < i.val + 1) =
      insert i (univ.filter (fun j : Fin p => j.val < i.val)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    omega
  unfold load
  rw [h, sum_insert (by simp)]
  omega

private theorem load_le (a : J → ℕ) (e : Order p J) (i j : Fin p) (h : i < j) :
    load a e i.val + a (e (i, 0)) + a (e (i, 1)) ≤ load a e j.val := by
  rw [← load_step]
  apply sum_le_sum_of_subset
  intro k hk
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  omega

private theorem chain_clocks {A : ℕ} {e : Order p J} (H : Chain a b A e) (i : Fin p) :
    load a e i.val + load b e i.val = 2 * A * i.val ∧
    load a e i.val + a (e (i, 0)) = load b e i.val + b (e (i, 1)) := by
  rcases i with ⟨n, hn⟩
  induction n with
  | zero =>
    have := H.first ⟨0, hn⟩ rfl
    unfold enter at this
    simp only [load, Nat.not_lt_zero, filter_false, sum_empty]
    omega
  | succ n ih =>
    let i : Fin p := ⟨n, by omega⟩
    let j : Fin p := ⟨n + 1, hn⟩
    have := H.balanced i
    have h := H.link i j rfl
    unfold leave enter at h
    have := ih i.isLt
    change load a e (i.val + 1) + load b e (i.val + 1) = 2 * A * (i.val + 1) ∧
      load a e (i.val + 1) + a (e (j, 0)) = load b e (i.val + 1) + b (e (j, 1))
    rw [load_step, load_step, Nat.mul_succ]
    dsimp only [i] at *
    omega

-- On each machine, process a whole pair consecutively, with the two machines
-- taking the jobs in opposite orders.
private def run (a : J → ℕ) (e : Order p J) (r : Fin 2) (j : J) : ℕ :=
  let i := (e.symm j).1
  load a e i.val + if (e.symm j).2 = r then 0 else a (e (i, r))

private theorem run_apart (a : J → ℕ) (e : Order p J) (r : Fin 2) : apart (run a e r) a := by
  have bounds (i : Fin p) (s : Fin 2) :
      load a e i.val ≤ run a e r (e (i, s)) ∧
      run a e r (e (i, s)) + a (e (i, s)) ≤ load a e i.val + a (e (i, 0)) + a (e (i, 1)) := by
    rcases show r = 0 ∨ r = 1 by omega with hr | hr <;>
      rcases show s = 0 ∨ s = 1 by omega with hs | hs <;> simp [run, hr, hs]
    omega
  intro x y hxy
  obtain ⟨⟨i,s⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨j,t⟩, rfl⟩ := e.surjective y
  rcases lt_trichotomy i j with h | rfl | h
  · exact Or.inl ((bounds i s).2.trans ((load_le a e i j h).trans (bounds j t).1))
  · have h : s ≠ t := by rintro rfl; exact hxy rfl
    rcases show r = s ∨ r = t by omega with rfl | rfl <;> simp [run, h, h.symm]
  · exact Or.inr ((bounds j t).2.trans ((load_le a e j i h).trans (bounds i s).1))

private theorem ofChain [Fintype J] {A : ℕ} {e : Order p J} (H : Chain a b A e) :
    ∃ P : Plan a b, ∑ j, P.done j ≤ A * p * (p + 1) := by
  let P : Plan a b :=
    { s := run a e 0
      t := run b e 1
      left := run_apart a e 0
      right := run_apart b e 1
      move := by
        intro x
        obtain ⟨⟨i,r⟩, rfl⟩ := e.surjective x
        have := (chain_clocks H i).2
        rcases show r = 0 ∨ r = 1 by omega with rfl | rfl <;> simp [run] <;> omega }
  refine ⟨P, ?_⟩
  rw [pairSum e, ← baseline]
  apply sum_le_sum
  intro i _
  have := H.balanced i
  have := chain_clocks H i
  rw [Nat.mul_succ]
  simp [Plan.done, Plan.start, P, run]
  omega

/-! ### Relating indexed jobs to the list encoding -/

private theorem plan_iff [Fintype J] {l : List (List ℕ)} (K : ℕ)
    (f : J ≃ Fin l.length) (hf : ∀ j, l.get (f j) = [a j, b j])
    (hp : ∀ j, 0 < a j ∧ 0 < b j) :
    TwoProcessorNoWaitOpenShopTotalCompletionFeasible (shop l K) ↔
      ∃ P : Plan a b, ∑ j, P.done j ≤ K := by
  have ha (j : J) : taskLength (shop l K) 0 (f j) = a j := by
    change (l.get (f j)).getD 0 0 = a j
    rw [hf]; rfl
  have hb (j : J) : taskLength (shop l K) 1 (f j) = b j := by
    change (l.get (f j)).getD 1 0 = b j
    rw [hf]; rfl
  have eq (P : Plan a b) (σ : Fin 2 → Fin l.length → ℕ)
      (hs : ∀ j, σ 0 (f j) = P.s j) (ht : ∀ j, σ 1 (f j) = P.t j) (j : J) :
      univ.sup (fun r : Fin 2 => σ r (f j) + taskLength (shop l K) r (f j)) = P.done j := by
    have := P.move j
    unfold Plan.done Plan.start
    rw [show (univ : Finset (Fin 2)) = {0, 1} by decide, Finset.sup_insert,
      Finset.sup_singleton, hs, ht, ha, hb]
    change max (P.s j + a j) (P.t j + b j) = _
    omega
  constructor
  · rintro ⟨σ, hs, hw, hc⟩
    have sep (r : Fin 2) : apart (fun j => σ r (f j)) (fun j => taskLength (shop l K) r (f j)) := by
      intro i j hij
      rcases lt_or_gt_of_ne ((hs.1 r).ne (f.injective.ne hij)) with h | h
      · exact Or.inl (hs.2.1 r _ _ h)
      · exact Or.inr (hs.2.1 r _ _ h)
    let P : Plan a b :=
      { s := fun j => σ 0 (f j)
        t := fun j => σ 1 (f j)
        left := by simpa only [ha] using sep 0
        right := by simpa only [hb] using sep 1
        move := by
          intro j
          obtain ⟨r, s, hrs, h⟩ := hw (f j)
          change Fin 2 at r s
          rcases show (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [ha] at h; exact Or.inl h.symm
          · rw [hb] at h; exact Or.inr h.symm }
    refine ⟨P, ?_⟩
    rw [← f.sum_comp] at hc
    simpa only [eq P σ (fun _ => rfl) (fun _ => rfl)] using hc
  · rintro ⟨P, hc⟩
    let σ : Fin 2 → Fin l.length → ℕ := fun r i => if r = 0 then P.s (f.symm i) else P.t (f.symm i)
    have hs (j : J) : σ 0 (f j) = P.s j := by simp [σ]
    have ht (j : J) : σ 1 (f j) = P.t j := by simp [σ]
    have sep (r : Fin 2) (i j : Fin l.length) (h : i ≠ j) (hle : σ r i ≤ σ r j) :
        σ r i < σ r j ∧ σ r i + taskLength (shop l K) r i ≤ σ r j := by
      obtain ⟨x, rfl⟩ := f.surjective i
      obtain ⟨y, rfl⟩ := f.surjective j
      have := hp x
      have := hp y
      have := P.left x y (ne_of_apply_ne f h)
      have := P.right x y (ne_of_apply_ne f h)
      rcases show r = 0 ∨ r = 1 by omega with rfl | rfl <;>
        simp only [hs, ht, ha, hb] at hle ⊢ <;> omega
    have cost : ∑ j, univ.sup (fun r : Fin 2 => σ r j + taskLength (shop l K) r j) ≤ K := by
      rw [← f.sum_comp]
      simpa only [eq P σ hs ht] using hc
    have move (i : Fin l.length) :
        ∃ r s : Fin 2, r ≠ s ∧ σ s i = σ r i + taskLength (shop l K) r i := by
      obtain ⟨j, rfl⟩ := f.surjective i
      rcases P.move j with h | h
      · exact ⟨0, 1, by decide, by rw [hs, ht, ha, h]⟩
      · exact ⟨1, 0, by decide, by rw [hs, ht, hb, h]⟩
    refine ⟨σ, ⟨?_, ?_, ?_, ?_⟩, move, cost⟩
    · intro r i j h
      exact Classical.byContradiction fun hij => (sep r i j hij h.le).1.ne h
    · exact fun r i j h => (sep r j i (ne_of_apply_ne (σ r) h.ne) h.le).2
    · intro i r s hrs
      obtain ⟨u, v, huv, h⟩ := move i
      change Fin 2 at r s
      rw [Set.disjoint_left]
      intro w hw hw'
      rw [Set.mem_Ico] at hw hw'
      rcases show (u = r ∧ v = s) ∨ (u = s ∧ v = r) by omega with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · intro r i
      refine le_trans (Finset.le_sup (f := fun r : Fin 2 => σ r i + taskLength (shop l K) r i)
        (mem_univ r)) (le_trans ?_ cost)
      exact single_le_sum (f := fun j => univ.sup (fun r : Fin 2 => σ r j +
        taskLength (shop l K) r j)) (fun _ _ => Nat.zero_le _) (mem_univ i)

end Scheduling

/-! ### The six families of jobs -/

-- Families 0 and 1 start a triple, 2 and 3 carry X and Y, and 4 and 5 finish it.
-- For a target z, the forward clock differences are 0, -2z, 2D + 2z, 0.
-- Equal target values may share a tag. The jobs themselves keep their indices.
private abbrev Job (n : ℕ) := Fin 6 × Fin n

private def durations (D H M : ℕ) (r : Fin 6) (v : ℕ) : ℕ × ℕ :=
  let h := (v + 1) * H
  let k := (D + v + 1) * H
  match r.val with
  | 0 => (M + h, M + v - h)
  | 1 => (M - (h + v), M + h)
  | 2 => (M + H + 2 * v, M - (H + D + 2 * v))
  | 3 => (M + D + 2 * v - H, M + H - 2 * v)
  | 4 => (M - (k + D + v), M + k)
  | _ => (M + k, M + D + v - k)

private structure Gadget (n : ℕ) where
  X : Fin n → ℕ
  Y : Fin n → ℕ
  Z : Fin n → ℕ
  D : ℕ
  H : ℕ
  Q : ℕ
  xbound : ∀ i, 0 < X i ∧ 4 * X i < D
  ybound : ∀ i, 0 < Y i ∧ 4 * Y i < D
  zbound : ∀ i, 0 < Z i ∧ 4 * Z i < D
  positive : 0 < D
  spacing : H = 10 * (2 * D * (3 * n) * (3 * n + 1) + D)
  scale : Q = (2 * D + 3) * H

namespace Gadget

variable {n : ℕ} (g : Gadget n)

-- `S` is a lower bound on each job's total length. The gap from the resulting
-- objective lower bound to the budget is `E`. It is smaller than every operation
-- and than the spacing `H` even after allowing for both tags' perturbations.
private def M := 10 * g.Q
private def E := 2 * g.D * (3 * n) * (3 * n + 1)
private def S := 2 * g.M - 2 * g.D

private def value (j : Job n) :=
  if j.1 = 2 then g.X j.2 else if j.1 = 3 then g.Y j.2 else g.Z j.2

private def a (j : Job n) := (durations g.D g.H g.M j.1 (g.value j)).1
private def b (j : Job n) := (durations g.D g.H g.M j.1 (g.value j)).2

private theorem bounds (v : ℕ) (hv : 4 * v < g.D) :
    0 < g.D ∧ g.H = 10 * (g.E + g.D) ∧ g.H ≤ g.Q ∧ g.M = 10 * g.Q ∧
    (v + 1) * g.H ≤ g.Q ∧ (g.D + v + 1) * g.H ≤ g.Q := by
  refine ⟨g.positive, g.spacing, ?_, rfl, ?_, ?_⟩
  · rw [g.scale]
    exact Nat.le_mul_of_pos_left _ (by omega)
  · rw [g.scale]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [g.scale]
    exact Nat.mul_le_mul_right _ (by omega)

private theorem limits (j : Job n) :
    g.S ≤ g.a j + g.b j ∧ g.E < g.a j ∧ g.E < g.b j ∧ g.E + g.a j < g.S := by
  have hv : 4 * g.value j < g.D := by
    unfold value
    split
    · exact (g.xbound _).2
    split
    · exact (g.ybound _).2
    · exact (g.zbound _).2
  have := g.bounds _ hv
  unfold a b S
  generalize g.value j = v at *
  generalize j.1 = r
  fin_cases r <;> simp [durations] <;> omega

private def tag (j : Job n) : ℤ :=
  match j.1.val with
  | 0 => ↑(g.Z j.2 + 1 : ℕ)
  | 1 => -↑(g.Z j.2 + 1 : ℕ)
  | 2 => 1
  | 3 => -1
  | 4 => -↑(g.D + g.Z j.2 + 1 : ℕ)
  | _ => ↑(g.D + g.Z j.2 + 1 : ℕ)

private theorem tag_bound (j : Job n) :
    let m := (g.M : ℤ)
    let t := g.tag j * g.H
    m + t - 2 * g.D ≤ g.a j ∧ (g.a j : ℤ) ≤ m + t + 2 * g.D ∧
    m - t - 2 * g.D ≤ g.b j ∧ (g.b j : ℤ) ≤ m - t + 2 * g.D := by
  rcases j with ⟨r, i⟩
  have := g.xbound i
  have := g.ybound i
  have := g.zbound i
  have := g.bounds _ (g.zbound i).2
  fin_cases r <;> simp only [a, b, durations, tag, value, Fin.isValue] <;>
    simp [neg_mul, -neg_add_rev] <;>
    simp only [← Int.natCast_one, ← Int.natCast_add] <;> omega

private theorem opposite (x y : Job n) (h : g.a x ≤ g.b y + g.E) (h' : g.b y ≤ g.a x + g.E) :
    g.tag x + g.tag y = 0 := by
  have := g.tag_bound x
  have := g.tag_bound y
  have := g.positive
  have he : g.H = 10 * (g.E + g.D) := g.spacing
  rcases lt_trichotomy (g.tag x + g.tag y) 0 with hl | hz | hr
  · have ht := mul_le_mul_of_nonneg_right (show g.tag x + g.tag y ≤ -1 by omega)
      (Int.natCast_nonneg g.H)
    rw [add_mul, neg_one_mul] at ht
    omega
  · exact hz
  · have ht := mul_le_mul_of_nonneg_right (show 1 ≤ g.tag x + g.tag y by omega)
      (Int.natCast_nonneg g.H)
    rw [add_mul, one_mul] at ht
    omega

/-! ### The possible transitions of the clock difference -/

-- Reversing a pair reverses its arrow and negates both endpoints.
private inductive Arc : Job n → Job n → ℤ → ℤ → Prop where
  | start (i j) (h : g.Z i = g.Z j) : Arc (0,i) (1,j) 0 (-2 * ↑(g.Z i))
  | startRev (i j) (h : g.Z i = g.Z j) : Arc (1,j) (0,i) (2 * ↑(g.Z i)) 0
  | item (i j) : Arc (2,i) (3,j) (-2 * (↑(g.X i) + ↑(g.Y j)))
      (2 * ↑g.D + 2 * (↑(g.X i) + ↑(g.Y j)))
  | itemRev (i j) : Arc (3,j) (2,i) (-2 * ↑g.D - 2 * (↑(g.X i) + ↑(g.Y j)))
      (2 * (↑(g.X i) + ↑(g.Y j)))
  | finish (i j) (h : g.Z i = g.Z j) : Arc (4,i) (5,j) (2 * ↑g.D + 2 * ↑(g.Z i)) 0
  | finishRev (i j) (h : g.Z i = g.Z j) : Arc (5,j) (4,i) 0 (-2 * ↑g.D - 2 * ↑(g.Z i))

private theorem arc_of_tag (x y : Job n) (h : g.tag x + g.tag y = 0) :
    ∃ u v, g.Arc x y u v := by
  rcases x with ⟨r, i⟩
  rcases y with ⟨s, j⟩
  have := g.zbound i
  have := g.zbound j
  fin_cases r <;> fin_cases s <;> simp [tag] at h <;> try omega
  · exact ⟨_, _, .start i j (by omega)⟩
  · exact ⟨_, _, .startRev j i (by omega)⟩
  · exact ⟨_, _, .item i j⟩
  · exact ⟨_, _, .itemRev j i⟩
  · exact ⟨_, _, .finish i j (by omega)⟩
  · exact ⟨_, _, .finishRev j i (by omega)⟩

private theorem arc_spec {x y : Job n} {u v : ℤ} (h : g.Arc x y u v) :
    g.a x + g.b x + g.a y + g.b y = 2 * (2 * g.M) ∧
    (g.b y : ℤ) - g.a x = u ∧ (g.a y : ℤ) - g.b x = v := by
  cases h with
  | start i j h | startRev i j h | finish i j h | finishRev i j h =>
    have := g.zbound i
    have := g.bounds _ (g.zbound i).2
    simp [a, b, value, durations, ← h]
    omega
  | item i j | itemRev i j =>
    have := g.xbound i
    have := g.ybound j
    have := g.bounds _ (g.xbound i).2
    simp [a, b, value, durations]
    omega

private theorem arc_of_near (x y : Job n) (h : g.a x ≤ g.b y + g.E) (h' : g.b y ≤ g.a x + g.E) :
    g.a x + g.b x + g.a y + g.b y = 2 * (2 * g.M) ∧
    g.Arc x y ((g.b y : ℤ) - g.a x) ((g.a y : ℤ) - g.b x) := by
  obtain ⟨u,v,ha⟩ := g.arc_of_tag x y (g.opposite x y h h')
  obtain ⟨hb,hu,hv⟩ := g.arc_spec ha
  rw [hu, hv]
  exact ⟨hb, ha⟩

-- Starting at zero forces a complete triple, even at the end of the schedule.
-- The first target job can occur first or last, depending on the orientation.
private theorem triple {a₀ a₁ b₀ b₁ c₀ c₁ : Job n} {u v w x y z : ℤ}
    (ha : g.Arc a₀ a₁ u v) (hb : g.Arc b₀ b₁ w x) (hc : g.Arc c₀ c₁ y z)
    (hu : u = 0) (hv : v = w) (hx : x = y) :
    z = 0 ∧ ∃ i j k, g.X i + g.Y j = g.Z k ∧
      (b₀ = (2, i) ∨ b₁ = (2, i)) ∧ (b₀ = (3, j) ∨ b₁ = (3, j)) ∧
      (a₀ = (0, k) ∨ c₁ = (0, k)) := by
  have range (d : Job n) := And.intro (g.xbound d.2) (And.intro (g.ybound d.2) (g.zbound d.2))
  have h₀ := range a₀
  have h₁ := range a₁
  have h₂ := range b₀
  have h₃ := range b₁
  have h₄ := range c₀
  have h₅ := range c₁
  cases ha <;> dsimp only at h₀ h₁ <;> try omega
  all_goals cases hb <;> dsimp only at h₂ h₃ <;> try omega
  all_goals cases hc <;> dsimp only at h₄ h₅ <;> try omega
  · exact ⟨rfl, _, _, _, by omega, Or.inl rfl, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨rfl, _, _, _, by omega, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩

private def slot (i : Fin n) (r : Fin 3) : Fin (3 * n) := ⟨3 * i.val + r.val, by omega⟩

private abbrev Layout (n : ℕ) := Order (3 * n) (Job n)

private def InBlock (e : Layout n) (i : Fin n) (j : Job n) : Prop :=
  ∃ r s, e (slot i r, s) = j

private theorem block_injective {e : Layout n} {r : Fin 6} {f : Fin n → Fin n}
    (h : ∀ i, InBlock e i (r, f i)) : Function.Injective f := by
  intro i j hij
  obtain ⟨k,s,hk⟩ := h i
  obtain ⟨l,t,hl⟩ := h j
  rw [hij, ← hl] at hk
  have := congrArg (fun z => z.1.val) (e.injective hk)
  simp only [slot] at this
  omega

private def Matches : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), ∀ i, g.X (σ i) + g.Y (τ i) = g.Z i

private theorem recover (e : Layout n) (h : Chain g.a g.b (2 * g.M) e)
    (arcs : ∀ i, g.Arc (e (i, 0)) (e (i, 1)) (enter g.a g.b e i) (leave g.a g.b e i)) :
    g.Matches := by
  have step (i : Fin n) (h0 : enter g.a g.b e (slot i 0) = 0) :=
    g.triple (arcs (slot i 0)) (arcs (slot i 1)) (arcs (slot i 2)) h0
      (h.link _ _ rfl) (h.link _ _ rfl)
  have zero (i : Fin n) : enter g.a g.b e (slot i 0) = 0 := by
    rcases i with ⟨m, hm⟩
    induction m with
    | zero => exact h.first _ rfl
    | succ m ih =>
      let i : Fin n := ⟨m, by omega⟩
      rw [← h.link (slot i 2) _ (by simp [i, slot]; omega)]
      exact (step i (ih i.isLt)).1
  choose x y z he hx hy hz using fun i => (step i (zero i)).2
  have xinj : Function.Injective x := by
    apply block_injective (e := e) (r := 2)
    intro i
    rcases hx i with h | h
    · exact ⟨1, 0, h⟩
    · exact ⟨1, 1, h⟩
  have yinj : Function.Injective y := by
    apply block_injective (e := e) (r := 3)
    intro i
    rcases hy i with h | h
    · exact ⟨1, 0, h⟩
    · exact ⟨1, 1, h⟩
  have zinj : Function.Injective z := by
    apply block_injective (e := e) (r := 0)
    intro i
    rcases hz i with h | h
    · exact ⟨0, 0, h⟩
    · exact ⟨2, 1, h⟩
  let σ := Equiv.ofBijective x (Finite.injective_iff_bijective.mp xinj)
  let τ := Equiv.ofBijective y (Finite.injective_iff_bijective.mp yinj)
  let ρ := Equiv.ofBijective z (Finite.injective_iff_bijective.mp zinj)
  refine ⟨ρ.symm.trans σ, ρ.symm.trans τ, fun i => ?_⟩
  have hi : g.X (σ (ρ.symm i)) + g.Y (τ (ρ.symm i)) = g.Z (ρ (ρ.symm i)) := he _
  rw [ρ.apply_symm_apply] at hi
  exact hi

private theorem sound (P : Plan g.a g.b)
    (hcost : ∑ j, P.done j ≤ 2 * g.M * (3 * n) * (3 * n + 1)) : g.Matches := by
  have hb := g.bounds 0 (by simpa using g.positive)
  have hc : Fintype.card (Job n) = 2 * (3 * n) := by simp [Job]; omega
  have he : 2 * g.M * (3 * n) * (3 * n + 1) = g.S * (3 * n) * (3 * n + 1) + g.E := by
    unfold E
    rw [← add_mul, ← add_mul, show g.S + 2 * g.D = 2 * g.M by unfold S; omega]
  obtain ⟨e, h, near⟩ := ofPlan P hc (S := g.S) (by unfold S; omega)
    (fun j => (g.limits j).1) (fun j => (g.limits j).2)
    (fun x y h h' => (g.arc_of_near x y h h').1) he hcost
  exact g.recover e h fun i => (g.arc_of_near _ _ (near i).1 (near i).2).2

/-! ### A matching gives a schedule -/

private theorem slot_surjective (k : Fin (3 * n)) : ∃ i r, slot (n := n) i r = k :=
  ⟨⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩, Fin.ext (by simp [slot]; omega)⟩

private theorem layout (σ τ : Equiv.Perm (Fin n)) :
    ∃ e : Layout n, ∀ i : Fin n,
      e (slot i 0, 0) = (0, i) ∧ e (slot i 0, 1) = (1, i) ∧
      e (slot i 1, 0) = (2, σ i) ∧ e (slot i 1, 1) = (3, τ i) ∧
      e (slot i 2, 0) = (4, i) ∧ e (slot i 2, 1) = (5, i) := by
  let perm (r : Fin 6) : Equiv.Perm (Fin n) :=
    if r = 2 then σ else if r = 3 then τ else Equiv.refl _
  let role (k : Fin (3 * n)) (s : Fin 2) : Fin 6 := ⟨2 * (k.val % 3) + s.val, by omega⟩
  let idx (k : Fin (3 * n)) : Fin n := ⟨k.val / 3, by omega⟩
  let f : Fin (3 * n) × Fin 2 → Job n := fun z =>
    (role z.1 z.2, perm (role z.1 z.2) (idx z.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Job]; omega⟩
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨hr, hi⟩ := h
    rw [hr] at hi
    have he := congrArg Fin.val ((perm _).injective hi)
    have hv := congrArg Fin.val hr
    simp only [idx, role] at he hv
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  refine ⟨Equiv.ofBijective f hf, fun i => ?_⟩
  have e (r : Fin 3) : idx (slot i r) = i := Fin.ext (by simp [idx, slot]; omega)
  have hr (r : Fin 3) (s : Fin 2) : role (slot i r) s = ⟨2 * r.val + s.val, by omega⟩ := by
    apply Fin.ext
    simp only [slot, role]
    omega
  simp only [Equiv.ofBijective_apply, f, e, hr]
  simp [perm]

private theorem complete (hm : g.Matches) :
    ∃ P : Plan g.a g.b, ∑ j, P.done j ≤ 2 * g.M * (3 * n) * (3 * n + 1) := by
  obtain ⟨σ, τ, h⟩ := hm
  obtain ⟨e, he⟩ := layout σ τ
  let good (k : Fin (3 * n)) :=
    g.a (e (k, 0)) + g.b (e (k, 0)) + g.a (e (k, 1)) + g.b (e (k, 1)) = 2 * (2 * g.M)
  let u := enter g.a g.b e
  let v := leave g.a g.b e
  have block (i : Fin n) :
      good (slot i 0) ∧ good (slot i 1) ∧ good (slot i 2) ∧
      u (slot i 0) = 0 ∧ v (slot i 0) = u (slot i 1) ∧
      v (slot i 1) = u (slot i 2) ∧ v (slot i 2) = 0 := by
    obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := he i
    have := g.arc_spec (.start i i rfl)
    have := g.arc_spec (.item (σ i) (τ i))
    have := g.arc_spec (.finish i i rfl)
    have := h i
    simp only [good, u, v, enter, leave, h₀, h₁, h₂, h₃, h₄, h₅]
    omega
  apply ofChain (e := e)
  constructor
  · intro k
    obtain ⟨i, r, rfl⟩ := slot_surjective k
    obtain ⟨h₀, h₁, h₂, _⟩ := block i
    rcases show r = 0 ∨ r = 1 ∨ r = 2 by omega with rfl | rfl | rfl <;> assumption
  · intro k hk
    obtain ⟨i, r, rfl⟩ := slot_surjective k
    have hr : r = 0 := by simp only [slot] at hk; omega
    rw [hr]
    exact (block i).2.2.2.1
  · intro k l hkl
    obtain ⟨i, r, rfl⟩ := slot_surjective k
    obtain ⟨j, s, rfl⟩ := slot_surjective l
    simp only [slot] at hkl
    obtain ⟨_, _, _, _, h₁, h₂, h₃⟩ := block i
    have h₀ := (block j).2.2.2.1
    change v (slot i r) = u (slot j s)
    rcases show (i = j ∧ r = 0 ∧ s = 1) ∨ (i = j ∧ r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 0)
        by omega with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h₁
    · exact h₂
    · exact h₃.trans h₀.symm

end Gadget

/-! ### The map on lists -/

open NumericalMatchingWithTargetSums (NumericalMatchingWithTargetSumsInstance
  numericalMatchingWithTargetSumsDec numericalMatchingWithTargetSums_npComplete)

private abbrev Input := NumericalMatchingWithTargetSumsInstance

private def scaleD (I : Input) := 4 * (1 + I.1.sum + I.2.1.sum + I.2.2.sum)
private def pairs (I : Input) := 3 * I.1.length
private def scaleH (I : Input) := 10 * (2 * scaleD I * pairs I * (pairs I + 1) + scaleD I)
private def scaleM (I : Input) := 10 * ((2 * scaleD I + 3) * scaleH I)
private def budget (I : Input) := 2 * scaleM I * pairs I * (pairs I + 1)

private def row (I : Input) (r : Fin 6) (v : ℕ) : List ℕ :=
  let t := durations (scaleD I) (scaleH I) (scaleM I) r v
  [t.1, t.2]

private def jobs (I : Input) : List (List ℕ) :=
  I.2.2.map (row I 0) ++ (I.2.2.map (row I 1) ++ (I.1.map (row I 2) ++
    (I.2.1.map (row I 3) ++ (I.2.2.map (row I 4) ++ I.2.2.map (row I 5)))))

private theorem wf_shop (I : Input) : WellFormed (shop (jobs I) (budget I)) := by
  refine ⟨rfl, ?_⟩
  intro j hj
  simp only [jobs, List.mem_append, List.mem_map] at hj
  rcases hj with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, rfl⟩ <;> rfl

private theorem entry_bound {l : List ℕ} {i : ℕ} (hi : i < l.length)
    (hl : ∀ a ∈ l, 0 < a) : 0 < l.getD i 0 ∧ l.getD i 0 ≤ l.sum := by
  rw [List.getD_eq_getElem _ _ hi]
  exact ⟨hl _ (List.getElem_mem hi), List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.getElem_mem hi)⟩

private def build (I : Input) (hw : NumericalMatchingWithTargetSums.WellFormed I) :
    Gadget I.1.length where
  X i := I.1.getD i 0
  Y i := I.2.1.getD i 0
  Z i := I.2.2.getD i 0
  D := scaleD I
  H := scaleH I
  Q := (2 * scaleD I + 3) * scaleH I
  xbound i := by
    have := entry_bound i.isLt hw.2.2.1
    unfold scaleD
    omega
  ybound i := by
    have := entry_bound (i := i.val) (by rw [hw.1]; exact i.isLt) hw.2.2.2.1
    unfold scaleD
    omega
  zbound i := by
    have := entry_bound (i := i.val) (by rw [hw.2.1]; exact i.isLt) hw.2.2.2.2
    unfold scaleD
    omega
  positive := by unfold scaleD; omega
  spacing := rfl
  scale := rfl

private theorem jobIndex (I : Input) (hw : NumericalMatchingWithTargetSums.WellFormed I) :
    ∃ f : Job I.1.length ≃ Fin (jobs I).length,
      ∀ j, (jobs I).get (f j) = [(build I hw).a j, (build I hw).b j] := by
  have len : (jobs I).length = 6 * I.1.length := by
    simp only [jobs, List.length_append, List.length_map, hw.1, hw.2.1]
    omega
  let idx (j : Job I.1.length) : Fin (jobs I).length :=
    ⟨j.1.val * I.1.length + j.2.val, by
      have h := Nat.mul_le_mul_right I.1.length j.1.isLt
      rw [Nat.succ_mul] at h
      omega⟩
  have hi : Function.Bijective idx := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Job, len]⟩
    rintro ⟨r,i⟩ ⟨s,j⟩ h
    have he := congrArg Fin.val h
    simp only [idx] at he
    have hd := congrArg (· / I.1.length) he
    simp only [mul_comm r.val I.1.length, mul_comm s.val I.1.length,
      Nat.mul_add_div (show 0 < I.1.length by omega), Nat.div_eq_of_lt i.isLt,
      Nat.div_eq_of_lt j.isLt, add_zero] at hd
    obtain rfl := Fin.ext hd
    exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  refine ⟨Equiv.ofBijective idx hi, ?_⟩
  rintro ⟨r,i⟩
  have hget : (jobs I).get (idx (r,i)) =
      (jobs I).getD (r.val * I.1.length + i.val) [] := by
    rw [List.getD_eq_getElem _ _ (idx (r,i)).isLt]
    rfl
  rw [Equiv.ofBijective_apply, hget]
  have hx := i.isLt
  have hy : i.val < I.2.1.length := by rw [hw.1]; exact hx
  have hz : i.val < I.2.2.length := by rw [hw.2.1]; exact hx
  have get (l : List ℕ) (hl : i.val < l.length) (k : ℕ) (hk : k = i.val) :
      l[k]? = some (l.getD i.val 0) := by
    rw [hk, List.getD_eq_getElem _ _ hl, List.getElem?_eq_getElem hl]
  rw [List.getD_eq_getElem?_getD]
  have hylen := hw.1
  have hzlen := hw.2.1
  fin_cases r <;>
    simp (disch := (try simp only [List.length_map]); omega) only
      [jobs, List.getElem?_append_left, List.getElem?_append_right] <;>
    simp (disch := (try simp only [List.length_map]); omega) only
      [List.getElem?_map, get _ hx, get _ hy, get _ hz, Option.map_some, Option.getD_some] <;>
    simp [Gadget.a, Gadget.b, Gadget.value, Gadget.M, build, row, scaleM]

private theorem shop_iff (I : Input) (hw : NumericalMatchingWithTargetSums.WellFormed I) :
    TwoProcessorNoWaitOpenShopTotalCompletionFeasible (shop (jobs I) (budget I)) ↔
      NumericalMatchingWithTargetSums.NumericalMatchingWithTargetSumsFeasible I := by
  let g := build I hw
  obtain ⟨f, hf⟩ := jobIndex I hw
  have hp (j : Job I.1.length) : 0 < g.a j ∧ 0 < g.b j := by
    have := g.limits j
    omega
  rw [plan_iff _ f hf hp]
  exact ⟨fun ⟨P, h⟩ => g.sound P h, g.complete⟩

-- Undecodable inputs, unequal lengths and zero entries all go to a zero-machine shop.
private def bad : OpenShopSchedulingInstance := (0, [], 0)

private def zeros (l : List ℕ) : List ℕ := l.flatMap fun x => if x = 0 then [x] else []

private def reduce (I : Input) : OpenShopSchedulingInstance :=
  if I.2.1.length = I.1.length then
    if I.2.2.length = I.1.length then
      if (zeros (I.1 ++ I.2.1 ++ I.2.2)).length = 0 then shop (jobs I) (budget I) else bad
    else bad
  else bad

private def reduceBits (x : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := Input) x).elim bad reduce)

private theorem zeros_iff (l : List ℕ) : (zeros l).length = 0 ↔ ∀ x ∈ l, 0 < x := by
  rw [List.length_eq_zero_iff, zeros, List.flatMap_eq_nil_iff]
  simp [Nat.pos_iff_ne_zero]

private theorem correct (x : List Bool) :
    numericalMatchingWithTargetSumsDec x =
      twoProcessorNoWaitOpenShopTotalCompletionDec (reduceBits x) := by
  have no : ¬WellFormed bad := by simp [WellFormed, bad]
  unfold reduceBits numericalMatchingWithTargetSumsDec twoProcessorNoWaitOpenShopTotalCompletionDec
  cases hx : bitDecode (α := Input) x with
  | none => simp [bitDecode_bitEncode, no]
  | some I =>
    simp only [Option.elim, bitDecode_bitEncode, decide_eq_decide]
    have hz : (zeros (I.1 ++ I.2.1 ++ I.2.2)).length = 0 ↔
        (∀ v ∈ I.1, 0 < v) ∧ (∀ v ∈ I.2.1, 0 < v) ∧ ∀ v ∈ I.2.2, 0 < v := by
      rw [zeros_iff]
      simp only [List.mem_append]
      grind
    unfold reduce
    split_ifs with hy ht hp
    · have hw : NumericalMatchingWithTargetSums.WellFormed I := ⟨hy, ht, hz.mp hp⟩
      rw [shop_iff I hw, and_iff_right hw, and_iff_right (wf_shop I)]
    · simp [NumericalMatchingWithTargetSums.WellFormed, no, hy, ht, mt hz.mpr hp]
    · simp [NumericalMatchingWithTargetSums.WellFormed, no, ht]
    · simp [NumericalMatchingWithTargetSums.WellFormed, no, hy]

/-! ### Polynomial time on the binary encoding -/

-- The first frame in the partition membership reduction already computes the binary sum.
private theorem polySum : PolyRaw (fun l : List ℕ => l.sum) :=
  ⟨fun x => FrameLoop.firstFrame (Partition.reduceToSubsetSum x),
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp FrameLoop.polyFirstFrame,
    fun l => by
      simp [Partition.reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS]⟩

private theorem polyD : PolyRaw scaleD := by
  have x : PolyRaw (fun I : Input => I.1.sum) := PolyRaw.fst.comp polySum
  have y : PolyRaw (fun I : Input => I.2.1.sum) := (PolyRaw.snd.comp PolyRaw.fst).comp polySum
  have z : PolyRaw (fun I : Input => I.2.2.sum) := (PolyRaw.snd.comp PolyRaw.snd).comp polySum
  exact (PolyRaw.const 4).natMul ((((PolyRaw.const 1).natAdd x).natAdd y).natAdd z)

private theorem polyPairs : PolyRaw pairs :=
  (PolyRaw.const 3).natMul (PolyRaw.fst.comp PolyRaw.length)

private theorem polyH : PolyRaw scaleH :=
  (PolyRaw.const 10).natMul (((((PolyRaw.const 2).natMul polyD).natMul polyPairs).natMul
    (polyPairs.natAdd (PolyRaw.const 1))).natAdd polyD)

private theorem polyM : PolyRaw scaleM :=
  (PolyRaw.const 10).natMul
    ((((PolyRaw.const 2).natMul polyD).natAdd (PolyRaw.const 3)).natMul polyH)

private theorem polyRow (r : Fin 6) : PolyRaw (fun p : Input × ℕ => row p.1 r p.2) := by
  have d : PolyRaw (fun p : Input × ℕ => scaleD p.1) := PolyRaw.fst.comp polyD
  have h : PolyRaw (fun p : Input × ℕ => scaleH p.1) := PolyRaw.fst.comp polyH
  have m : PolyRaw (fun p : Input × ℕ => scaleM p.1) := PolyRaw.fst.comp polyM
  have v : PolyRaw (fun p : Input × ℕ => p.2) := PolyRaw.snd
  have t := (v.natAdd (PolyRaw.const 1)).natMul h
  have k := ((d.natAdd v).natAdd (PolyRaw.const 1)).natMul h
  have w := (PolyRaw.const 2).natMul v
  have two {f g : Input × ℕ → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
      PolyRaw (fun p => [f p, g p]) := hf.cons hg.singleton
  fin_cases r
  · exact two (m.natAdd t) ((m.natAdd v).natSub t)
  · exact two (m.natSub (t.natAdd v)) (m.natAdd t)
  · exact two ((m.natAdd h).natAdd w) (m.natSub ((h.natAdd d).natAdd w))
  · exact two (((m.natAdd d).natAdd w).natSub h) ((m.natAdd h).natSub w)
  · exact two (m.natSub ((k.natAdd d).natAdd v)) (m.natAdd k)
  · exact two (m.natAdd k) (((m.natAdd d).natAdd v).natSub k)

private theorem polyShop : PolyRaw (fun I => shop (jobs I) (budget I)) := by
  have x : PolyRaw (fun I : Input => I.1) := PolyRaw.fst
  have y : PolyRaw (fun I : Input => I.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have z : PolyRaw (fun I : Input => I.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have rows (r : Fin 6) {f : Input → List ℕ} (hf : PolyRaw f) :
      PolyRaw (fun I => (f I).map (row I r)) :=
    PolyRaw.listMap (f := fun I => row I r) hf (polyRow r)
  have hj : PolyRaw jobs := (rows 0 z).append ((rows 1 z).append ((rows 2 x).append
    ((rows 3 y).append ((rows 4 z).append (rows 5 z)))))
  have hk : PolyRaw budget := (((PolyRaw.const 2).natMul polyM).natMul polyPairs).natMul
    (polyPairs.natAdd (PolyRaw.const 1))
  exact (PolyRaw.const 2).pair (hj.pair hk)

private theorem polyReduce : PolyRaw reduce := by
  have x : PolyRaw (fun I : Input => I.1) := PolyRaw.fst
  have y : PolyRaw (fun I : Input => I.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have z : PolyRaw (fun I : Input => I.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have nz : PolyRaw (fun I : Input => zeros (I.1 ++ I.2.1 ++ I.2.2)) := by
    have cond : PolyRaw (fun p : Input × ℕ => decide (p.2 = 0)) :=
      (PolyRaw.snd.pair (PolyRaw.const 0)).comp PolyRaw.natEq
    refine (PolyRaw.listFlatMap (f := fun _ v => if decide (v = 0) then [v] else [])
      ((x.append y).append z) (PolyRaw.ite cond PolyRaw.snd.singleton PolyRaw.nil)).congr ?_
    intro I
    simp [zeros]
  have guard {f g : Input → ℕ} {u : Input → OpenShopSchedulingInstance}
      (hf : PolyRaw f) (hg : PolyRaw g) (hu : PolyRaw u) :
      PolyRaw (fun I => if f I = g I then u I else bad) :=
    (PolyRaw.ite ((hf.pair hg).comp PolyRaw.natEq) hu (PolyRaw.const bad)).congr
      fun _ => by simp
  exact guard (y.comp PolyRaw.length) (x.comp PolyRaw.length)
    (guard (z.comp PolyRaw.length) (x.comp PolyRaw.length)
      (guard (nz.comp PolyRaw.length) (PolyRaw.const 0) polyShop))

private theorem polyReduceBits : IsPolyTime reduceBits := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat
  exact IsPolyTime.comp (PolyRaw.decodeElim (polyCanonical_prod hc (polyCanonical_prod hc hc))
    (FrameLoop.polyDecodable_prod hd (FrameLoop.polyDecodable_prod hd hd)) polyReduce bad)
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

/-- **SAT reduces to NO-WAIT OPEN SHOP `O2|no-wait|ΣC_i`.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Kubiak, Sriskandarajah and Zaras (1991), as recorded in the
Brucker-Knust classification of scheduling problems. -/
public theorem satDec_polyManyOneRed_twoProcessorNoWaitOpenShopTotalCompletion :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorNoWaitOpenShopTotalCompletionDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    (numericalMatchingWithTargetSums_npComplete.2 _
      Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP)
    ⟨reduceBits, polyReduceBits, correct⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitOpenShopTotalCompletion
