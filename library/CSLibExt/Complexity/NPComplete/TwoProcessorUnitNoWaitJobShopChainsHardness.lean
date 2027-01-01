/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP SCHEDULING WITH CHAINS is NP-complete

Source:
V. G. Timkovsky, "Is a unit-time job shop not easier than identical parallel machines?",
Discrete Applied Mathematics 85 (1998), 149-162, doi:10.1016/S0166-218X(98)00032-8
(`J2|chains, pᵢⱼ = 1, no-wait|C_max` is NP-hard in the strong sense);
P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität Osnabrück,
table "Job-shop problems with no-wait" (`J2|chains; pᵢⱼ = 1; no-wait|C_max`, minimal NP-hard,
credited to Timkovsky 1998);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS18] JOB-SHOP SCHEDULING (the
parent problem).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsDefs
public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChainsDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.BinaryCspEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to two-processor unit-time job-shop scheduling with chains, with or without waiting

This module proves `satDec_polyManyOneRed_twoProcessorUnitNoWaitJobShopChains`: SAT reduces to
two-processor unit-time no-wait job-shop scheduling with chains. The reduction, from 3-COLOR, is
derived here.

Every job of the instances it builds has a single task, so no job can wait and the job-shop
schedules of these instances are their no-wait schedules. The same map therefore also proves
`satDec_polyManyOneRed_twoProcessorUnitJobShopChains`, for `J2|chains; pᵢⱼ = 1|C_max`
(`CSLibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsDefs`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains

open JobShopScheduling (Task taskLength taskProcessor)
open TwoProcessorUnitJobShopChains (TwoProcessorUnitJobShopChainsFeasible)

/-! ### Jobs with a single task -/

section UnitShop

/-- The instance with deadline `D`, chain arcs `arcs` and `M` jobs of one unit task each, the task
of job `p` on processor `proc p`. -/
private def unitShop (M D : ℕ) (proc : ℕ → ℕ) (arcs : List (ℕ × ℕ)) :
    TwoProcessorUnitNoWaitJobShopChainsInstance :=
  ((2, (List.range M).map fun p => [(1, proc p)], D), arcs)

variable {M D : ℕ} {proc : ℕ → ℕ} {arcs : List (ℕ × ℕ)}

private theorem unitShop_length : (unitShop M D proc arcs).1.2.1.length = M := by
  simp [unitShop]

private theorem unitShop_get (j : Fin (unitShop M D proc arcs).1.2.1.length) :
    (unitShop M D proc arcs).1.2.1.get j = [(1, proc j)] := by
  have h : ∀ l, l = (List.range M).map (fun p => [(1, proc p)]) → ∀ j : Fin l.length,
      l.get j = [(1, proc j)] := by
    rintro _ rfl j
    simp
  exact h _ rfl j

private theorem unitShop_task (t : Task (unitShop M D proc arcs).1) :
    taskLength _ t = 1 ∧ taskProcessor _ t = proc t.1 ∧ t.2.val = 0 := by
  have hl : ((unitShop M D proc arcs).1.2.1.get t.1).length = 1 :=
    congrArg List.length (unitShop_get t.1)
  have h : ((unitShop M D proc arcs).1.2.1.get t.1).get t.2 = (1, proc t.1) := by
    have hm := List.get_mem ((unitShop M D proc arcs).1.2.1.get t.1) t.2
    generalize ((unitShop M D proc arcs).1.2.1.get t.1).get t.2 = a at hm ⊢
    rw [unitShop_get] at hm
    simpa using hm
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h, by have := t.2.isLt; omega⟩

/-- The jobs have a schedule exactly when they have start times below `D` that are distinct on each
processor and increase along the arcs. -/
private theorem unitShop_feasible_iff :
    TwoProcessorUnitNoWaitJobShopChainsFeasible (unitShop M D proc arcs) ↔
      ∃ s : ℕ → ℕ, (∀ p < M, s p < D) ∧
        (∀ p < M, ∀ q < M, proc p = proc q → s p = s q → p = q) ∧
          ∀ p < M, ∀ q < M, (p, q) ∈ arcs → s p < s q := by
  have hM : (unitShop M D proc arcs).1.2.1.length = M := unitShop_length
  constructor
  · rintro ⟨σ, hinj, -, -, hend, harc⟩
    let task (p : ℕ) (hp : p < M) : Task (unitShop M D proc arcs).1 :=
      ⟨⟨p, hp.trans_eq hM.symm⟩, ⟨0, by rw [unitShop_get]; simp⟩⟩
    have last (p : ℕ) (hp : p < M) :
        0 + 1 = ((unitShop M D proc arcs).1.2.1.get (task p hp).1).length := by
      rw [unitShop_get]
      rfl
    refine ⟨fun p => if hp : p < M then σ (task p hp) else 0, fun p hp => ?_,
      fun p hp q hq hpq hs => ?_, fun p hp q hq ha => ?_⟩
    · have h := hend (task p hp).1 (task p hp).2 (last p hp)
      rw [(unitShop_task _).1] at h
      simp only [hp, ↓reduceDIte]
      exact h
    · simp only [hp, hq, ↓reduceDIte] at hs
      have h := hinj (task p hp) (task q hq)
        (by rw [(unitShop_task _).2.1, (unitShop_task _).2.1]; exact hpq) hs
      exact congrArg (fun t => t.1.val) h
    · have h := harc (task p hp).1 (task q hq).1 ha (task p hp).2 (task q hq).2 (last p hp) rfl
      rw [(unitShop_task _).1] at h
      simp only [hp, hq, ↓reduceDIte]
      exact h
  · rintro ⟨s, hend, hinj, harc⟩
    refine ⟨fun t => s t.1, fun t u hp hs => ?_, fun t u _ h => ?_, fun j k k' h => ?_,
      fun j k _ => ?_, fun j j' ha k k' _ _ => ?_⟩
    · rw [(unitShop_task _).2.1, (unitShop_task _).2.1] at hp
      obtain ⟨⟨p, hp'⟩, k⟩ := t
      obtain ⟨⟨q, hq'⟩, l⟩ := u
      obtain rfl : p = q := hinj p (hp'.trans_eq hM) q (hq'.trans_eq hM) hp hs
      congr 1
      exact Fin.ext ((unitShop_task ⟨_, k⟩).2.2.trans (unitShop_task ⟨_, l⟩).2.2.symm)
    · rw [(unitShop_task _).1]
      exact h
    · have := (unitShop_task ⟨j, k'⟩).2.2
      dsimp only at this
      omega
    · rw [(unitShop_task _).1]
      exact hend _ (j.isLt.trans_eq hM)
    · rw [(unitShop_task _).1]
      exact harc _ (j.isLt.trans_eq hM) _ (j'.isLt.trans_eq hM) ha

/-- The jobs have one task each, so a job-shop schedule of them never waits between two tasks of a
job: it is a no-wait schedule. -/
private theorem unitShop_feasible_iff_noWait :
    TwoProcessorUnitJobShopChainsFeasible (unitShop M D proc arcs) ↔
      TwoProcessorUnitNoWaitJobShopChainsFeasible (unitShop M D proc arcs) := by
  constructor
  · rintro ⟨σ, h1, h2, -, h4, h5⟩
    refine ⟨σ, h1, h2, fun j k k' h => ?_, h4, h5⟩
    have := (unitShop_task ⟨j, k'⟩).2.2
    dsimp only at this
    omega
  · rintro ⟨σ, h1, h2, h3, h4, h5⟩
    exact ⟨σ, h1, h2, fun j k k' h => (h3 j k k' h).ge, h4, h5⟩

private theorem unitShop_wellFormed (hD : 0 < D) (hproc : ∀ p, 1 ≤ proc p ∧ proc p ≤ 2)
    (harcs : ∀ a ∈ arcs, a.2 = a.1 + 1 ∧ a.2 < M) : WellFormed (unitShop M D proc arcs) := by
  have hjob : ∀ job ∈ (unitShop M D proc arcs).1.2.1, ∃ p, job = [(1, proc p)] := by
    intro job hj
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hj
    exact ⟨p, rfl⟩
  have harc : ∀ {i k}, Arc (unitShop M D proc arcs) i k → i < k := fun h =>
    Fin.lt_def.mpr (by have := (harcs _ h).1; dsimp only at this; omega)
  refine ⟨⟨by simp [unitShop], ?_, ?_, ?_, hD⟩, rfl, ?_, fun a ha => ?_, fun a ha b hb h => ?_,
    fun a ha b hb h => ?_, fun j hj => ?_⟩
  · intro job hj
    obtain ⟨p, rfl⟩ := hjob job hj
    simp
  · intro job hj t ht
    obtain ⟨p, rfl⟩ := hjob job hj
    obtain rfl : t = (1, proc p) := by simpa using ht
    exact hproc p
  · intro job hj
    obtain ⟨p, rfl⟩ := hjob job hj
    simp
  · intro job hj t ht
    obtain ⟨p, rfl⟩ := hjob job hj
    simp_all
  · have := harcs a ha
    rw [unitShop_length]
    omega
  · have h₁ := harcs a ha
    have h₂ := harcs b hb
    exact Prod.ext h (by omega)
  · have h₁ := harcs a ha
    have h₂ := harcs b hb
    exact Prod.ext (by omega) h
  · have hlt : ∀ {i k}, Relation.TransGen (Arc (unitShop M D proc arcs)) i k → i < k := by
      intro i k h
      induction h with
      | single h => exact harc h
      | tail _ h ih => exact ih.trans (harc h)
    exact lt_irrefl j (hlt hj)

end UnitShop

/-! ### The vertex chains -/

/-- The number of jobs in a vertex chain: `2 n + 1` rounds of one block for each of the `m` edges,
a block being five segments of three jobs. -/
private def chainLen (n m : ℕ) : ℕ := (2 * n + 1) * m * 15

/-- The deadline: `3 n + 1` time slots for each segment of a vertex chain and two more segments. -/
private def deadline (n m : ℕ) : ℕ := (3 * n + 1) * ((2 * n + 1) * m * 5 + 2)

/-- Whether job `k` of the chain of vertex `w` is on processor `1`: the first job of a segment is,
and so is the second job of the middle segment of a block whose edge ends in `w`. The third job of
a segment never is. The edges are `E 0, …, E (m - 1)`. -/
private def onFirst (m : ℕ) (E : ℕ → ℕ × ℕ) (w k : ℕ) : Bool :=
  decide (k % 3 = 0) ||
    (decide (k % 15 = 7) && (decide (w = (E (k / 15 % m)).1) || decide (w = (E (k / 15 % m)).2)))

private theorem onFirst_iff {m : ℕ} {E : ℕ → ℕ × ℕ} {w k : ℕ} : onFirst m E w k ↔
    k % 3 = 0 ∨ k % 15 = 7 ∧ (w = (E (k / 15 % m)).1 ∨ w = (E (k / 15 % m)).2) := by
  simp [onFirst]

/-- Start times `f w k` for job `k` of the chain of vertex `w`: they meet the deadline, they are
distinct, they increase along the chains, and the jobs on processor `1` are the ones that start in
the first `n + 1` slots of a time segment, which has `3 n + 1` slots. -/
private def Fits (n m : ℕ) (E : ℕ → ℕ × ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  (∀ w < n, ∀ k < chainLen n m, f w k < deadline n m) ∧
  (∀ w < n, ∀ k < chainLen n m, ∀ w' < n, ∀ k' < chainLen n m,
    f w k = f w' k' → w = w' ∧ k = k') ∧
  (∀ w < n, ∀ k, k + 1 < chainLen n m → f w k < f w (k + 1)) ∧
  ∀ w < n, ∀ k < chainLen n m, f w k % (3 * n + 1) ≤ n ↔ onFirst m E w k

/-- A map that increases at each step grows by at least the number of steps. -/
private theorem gap {m : ℕ} {g : ℕ → ℕ} (h : ∀ i, i + 1 < m → g i < g (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < m) : g i + (j - i) ≤ g j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have := ih (by omega)
    have := h j hj
    omega

/-- Let `n` increasing maps send the numbers below `(2 n + 1) l` to numbers below `(2 n + 1) l + 2`.
In one of the `2 n + 1` rounds of length `l`, each map adds a constant, which is `0`, `1` or `2`. -/
private theorem steady_round {n l : ℕ} {G : ℕ → ℕ → ℕ} (hl : 0 < l)
    (hG : ∀ w < n, ∀ i, i + 1 < (2 * n + 1) * l → G w i < G w (i + 1))
    (hlt : ∀ w < n, ∀ i < (2 * n + 1) * l, G w i < (2 * n + 1) * l + 2) :
    ∃ r < 2 * n + 1, ∃ c : ℕ → ℕ, ∀ w < n, c w < 3 ∧
      ∀ i < l, G w (r * l + i) = r * l + i + c w := by
  have last {r} (hr : r < 2 * n + 1) : r * l + l ≤ (2 * n + 1) * l := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right l hr
  have low {w} (hw : w < n) {i} (hi : i < (2 * n + 1) * l) : i ≤ G w i := by
    have := gap (hG w hw) (Nat.zero_le i) hi
    omega
  have high {w} (hw : w < n) {i} (hi : i < (2 * n + 1) * l) : G w i ≤ i + 2 := by
    have := gap (hG w hw) (show i ≤ (2 * n + 1) * l - 1 by omega) (by omega)
    have := hlt w hw ((2 * n + 1) * l - 1) (by omega)
    omega
  obtain ⟨r, hr, h⟩ : ∃ r < 2 * n + 1, ∀ w < n,
      G w (r * l + (l - 1)) = G w (r * l) + (l - 1) := by
    by_contra! hno
    choose! W hW hne using hno
    have late {r} (hr : r < 2 * n + 1) :
        G (W r) (r * l) + (l - 1) < G (W r) (r * l + (l - 1)) := by
      have := last hr
      have := gap (hG _ (hW r hr)) (Nat.le_add_right (r * l) (l - 1)) (by omega)
      have := hne r hr
      omega
    obtain ⟨r, hr, r', hr', hrr, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (2 * n + 1)) (t := Finset.range n ×ˢ Finset.range 2)
      (f := fun r => (W r, G (W r) (r * l + (l - 1)) - (r * l + l))) (by simp; omega) (by
        intro r hr
        rw [Finset.mem_coe, Finset.mem_range] at hr
        have := last hr
        have := late hr
        have := low (hW r hr) (i := r * l) (by omega)
        have := high (hW r hr) (i := r * l + (l - 1)) (by omega)
        simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
        exact ⟨hW r hr, by omega⟩)
    rw [Finset.mem_range] at hr hr'
    wlog hlt' : r < r' generalizing r r'
    · exact this r' hr' r hr hrr.symm heq.symm (by omega)
    obtain ⟨hw, hd⟩ := Prod.mk.inj heq
    have h₁ := last hr'
    have h₂ := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hlt')
    rw [Nat.succ_mul] at h₂
    have h₃ := late hr
    have h₄ := late hr'
    rw [← hw] at h₄ hd
    have h₅ := low (hW r hr) (i := r * l) (by omega)
    have h₆ := gap (hG _ (hW r hr)) (show r * l + (l - 1) ≤ r' * l by omega) (by omega)
    omega
  have hrl := last hr
  refine ⟨r, hr, fun w => G w (r * l) - r * l, fun w hw => ⟨?_, fun i hi => ?_⟩⟩
  · have := high hw (i := r * l) (by omega)
    dsimp only
    omega
  · have := gap (hG w hw) (Nat.le_add_right (r * l) i) (by omega)
    have := gap (hG w hw) (show r * l + i ≤ r * l + (l - 1) by omega) (by omega)
    have := low hw (i := r * l) (by omega)
    have := h w hw
    dsimp only
    omega

/-- If some start times fit, then the graph without its loops has a 3-coloring. -/
private theorem color_of_fits {n m : ℕ} {E : ℕ → ℕ × ℕ} {f : ℕ → ℕ → ℕ}
    (hE : ∀ j < m, (E j).1 < n ∧ (E j).2 < n) (h : Fits n m E f) :
    ∃ c : ℕ → Fin 3, ∀ j < m, (E j).1 ≠ (E j).2 → c (E j).1 ≠ c (E j).2 := by
  obtain ⟨hlt, hinj, hmono, hlab⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ => 0, by simp⟩
  have hlen : chainLen n m = 3 * ((2 * n + 1) * (5 * m)) := by unfold chainLen; ring
  have hend : deadline n m = (3 * n + 1) * ((2 * n + 1) * (5 * m) + 2) := by unfold deadline; ring
  simp only [hlen, hend, onFirst_iff] at hlt hinj hmono hlab
  generalize hL : 3 * n + 1 = L at hlt hlab
  -- the time segment in which segment `i` of the chain of `w` starts
  let G (w i : ℕ) := f w (3 * i) / L
  have le {w} (hw : w < n) {k l} (hkl : k ≤ l) (hl : l < 3 * ((2 * n + 1) * (5 * m))) :
      f w k / L ≤ f w l / L :=
    Nat.div_le_div_right ((Nat.le_add_right _ _).trans (gap (hmono w hw) hkl hl))
  have lt {w} (hw : w < n) {i} (hi : i + 1 < (2 * n + 1) * (5 * m)) :
      f w (3 * i + 2) / L < G w (i + 1) := by
    have h₁ := Nat.div_add_mod (f w (3 * i + 2)) L
    have h₂ : L * G w (i + 1) + _ = _ := Nat.div_add_mod (f w (3 * i + 2 + 1)) L
    have h₃ := hmono w hw (3 * i + 2) (by omega)
    have h₄ := (hlab w hw (3 * i + 2) (by omega)).not.mpr (by omega)
    have h₅ := (hlab w hw (3 * i + 2 + 1) (by omega)).mpr (.inl (by omega))
    by_contra hc
    have := Nat.mul_le_mul_left L (Nat.le_of_not_lt hc)
    omega
  obtain ⟨r, hr, c, hc⟩ := steady_round (G := G) (show 0 < 5 * m by omega)
    (fun w hw i hi => (le hw (by omega) (by omega)).trans_lt (lt hw hi))
    fun w hw i hi => Nat.div_lt_of_lt_mul (hlt w hw _ (by omega))
  have hrm : r * (5 * m) + 5 * m ≤ (2 * n + 1) * (5 * m) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hr
  refine ⟨fun w => Fin.ofNat 3 (c w), fun j hj hne heq => ?_⟩
  obtain ⟨hu, hv⟩ := hE j hj
  replace heq : c (E j).1 = c (E j).2 := by
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (hc _ hu).1, Nat.mod_eq_of_lt (hc _ hv).1] using
      congrArg Fin.val heq
  have hblock : (3 * (r * (5 * m) + (5 * j + 2)) + 1) % 15 = 7 ∧
      (3 * (r * (5 * m) + (5 * j + 2)) + 1) / 15 % m = j := by
    rw [show 3 * (r * (5 * m) + (5 * j + 2)) + 1 = 15 * (m * r + j) + 7 by ring]
    refine ⟨by omega, ?_⟩
    rw [show (15 * (m * r + j) + 7) / 15 = m * r + j by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hj]
  -- `n + 2` jobs on processor `1` start in one time segment, which has room for `n + 1`
  let P (a : ℕ) : ℕ × ℕ :=
    if a < n then (a, 3 * (r * (5 * m) + (5 * j + 2 + c (E j).1 - c a)))
    else (if a = n then (E j).1 else (E j).2, 3 * (r * (5 * m) + (5 * j + 2)) + 1)
  have hP (a) : (P a).1 < n ∧ (P a).2 < 3 * ((2 * n + 1) * (5 * m)) ∧
      f (P a).1 (P a).2 / L = r * (5 * m) + (5 * j + 2) + c (E j).1 ∧
        f (P a).1 (P a).2 % L ≤ n := by
    have := (hc _ hu).1
    by_cases han : a < n
    · have := (hc a han).1
      simp only [P, han, ↓reduceIte]
      refine ⟨trivial, by omega, ?_, (hlab a han _ (by omega)).mpr (.inl (by omega))⟩
      change G a _ = _
      rw [(hc a han).2 _ (by omega)]
      omega
    · obtain ⟨hw, hcw, hmem⟩ : (P a).1 < n ∧ c (P a).1 = c (E j).1 ∧
          ((P a).1 = (E j).1 ∨ (P a).1 = (E j).2) := by
        simp only [P, han, ↓reduceIte]
        split_ifs <;> simp [hu, hv, heq]
      rw [show (P a).2 = 3 * (r * (5 * m) + (5 * j + 2)) + 1 by simp [P, han]]
      generalize (P a).1 = w at hw hcw hmem ⊢
      have h₁ : G w _ ≤ _ := le hw (Nat.le_add_right (3 * (r * (5 * m) + (5 * j + 2))) 1) (by omega)
      have h₂ := le hw (Nat.le_add_right (3 * (r * (5 * m) + (5 * j + 2)) + 1) 1) (by omega)
      have h₃ : f w (3 * (r * (5 * m) + (5 * j + 2)) + 1 + 1) / L <
          G w (r * (5 * m) + (5 * j + 2 + 1)) := lt hw (by omega)
      rw [(hc w hw).2 _ (by omega)] at h₁ h₃
      exact ⟨hw, by omega, by omega, (hlab w hw _ (by omega)).mpr
        (.inr ⟨hblock.1, by rwa [hblock.2]⟩)⟩
  obtain ⟨a, ha, b, hb, hab, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (n + 2)) (t := Finset.range (n + 1))
    (f := fun a => f (P a).1 (P a).2 % L) (by simp) (by
      intro a _
      have := (hP a).2.2.2
      simp only [Finset.coe_range, Set.mem_Iio]
      omega)
  obtain ⟨h₁, h₂, h₃, -⟩ := hP a
  obtain ⟨h₄, h₅, h₆, -⟩ := hP b
  have h := hinj _ h₁ _ h₂ _ h₄ _ h₅ (by
    rw [← Nat.div_add_mod (f (P a).1 (P a).2) L, h₃, he, ← h₆, Nat.div_add_mod])
  rw [Finset.mem_range] at ha hb
  simp only [P] at h
  split_ifs at h <;> omega

/-- If the graph without its loops has a 3-coloring, then some start times fit. -/
private theorem fits_of_color {n m : ℕ} {E : ℕ → ℕ × ℕ} {c : ℕ → Fin 3}
    (hc : ∀ j < m, (E j).1 ≠ (E j).2 → c (E j).1 ≠ c (E j).2) : ∃ f, Fits n m E f := by
  let slot (w k : ℕ) : ℕ :=
    if k % 3 = 0 then w else if onFirst m E w k then n
    else if k % 3 = 1 then n + 1 + w else 2 * n + 1 + w
  have slot_lt (w) (hw : w < n) (k) : slot w k < 3 * n + 1 := by
    dsimp only [slot]
    split_ifs <;> omega
  let f (w k : ℕ) : ℕ := (3 * n + 1) * (k / 3 + c w) + slot w k
  have hdiv (w) (hw : w < n) (k) : f w k / (3 * n + 1) = k / 3 + c w := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (slot_lt w hw k), Nat.add_zero]
  have hmod (w) (hw : w < n) (k) : f w k % (3 * n + 1) = slot w k := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (slot_lt w hw k)]
  have first_mod {w k} (h : onFirst m E w k) : k % 3 = 0 ∨ k % 15 = 7 :=
    (onFirst_iff.mp h).imp_right And.left
  refine ⟨f, fun w hw k hk => ?_, fun w hw k hk w' hw' k' hk' h => ?_, fun w hw k hk => ?_,
    fun w hw k hk => ?_⟩ <;> unfold chainLen at hk
  · have := Nat.mul_le_mul_left (3 * n + 1)
      (show k / 3 + c w + 1 ≤ (2 * n + 1) * m * 5 + 2 by omega)
    rw [Nat.mul_add_one] at this
    have := slot_lt w hw k
    dsimp only [f, deadline]
    omega
  · have h₁ := congrArg (· / (3 * n + 1)) h
    have h₂ := congrArg (· % (3 * n + 1)) h
    simp only [hdiv, hmod, hw, hw'] at h₁ h₂
    have key : w = w' ∧ k % 3 = k' % 3 ∨ (k % 15 = 7 ∧ onFirst m E w k) ∧
        k' % 15 = 7 ∧ onFirst m E w' k' := by
      have := @first_mod w k
      have := @first_mod w' k'
      dsimp only [slot] at h₂
      split_ifs at h₂ <;> grind
    rcases key with ⟨rfl, hk'⟩ | ⟨⟨hk₁, hf⟩, hk₂, hf'⟩
    · exact ⟨rfl, by omega⟩
    · have hcw : c w = c w' := Fin.ext (by omega)
      obtain rfl : k = k' := by omega
      have := hc (k / 15 % m) (Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at hk)))
      rw [onFirst_iff] at hf hf'
      grind
  · have h₁ := slot_lt w hw k
    dsimp only [f]
    by_cases h : (k + 1) % 3 = 0
    · have := Nat.mul_add_one (3 * n + 1) (k / 3 + c w)
      rw [show (k + 1) / 3 + c w = k / 3 + c w + 1 by omega]
      omega
    · rw [show (k + 1) / 3 + c w = k / 3 + c w by omega]
      have := @first_mod w (k + 1)
      dsimp only [slot]
      grind
  · rw [hmod w hw]
    have := onFirst_iff (m := m) (E := E) (w := w) (k := k)
    dsimp only [slot]
    grind

/-! ### The clock -/

/-- The number of jobs: `n` vertex chains and `deadline n m` jobs of the clock. -/
private def numJobs (n m : ℕ) : ℕ := n * chainLen n m + deadline n m

/-- The processor of job `p`. The vertex chains come first, in order, and then the clock, which is
on processor `2` in the first `n + 1` slots of a time segment and on processor `1` in the others. -/
private def proc (n m : ℕ) (E : ℕ → ℕ × ℕ) (p : ℕ) : ℕ :=
  if decide (p < n * chainLen n m) then
    if onFirst m E (p / chainLen n m) (p % chainLen n m) then 1 else 2
  else if decide (n < (p - n * chainLen n m) % (3 * n + 1)) then 1 else 2

/-- The arcs: job `p` precedes job `p + 1` unless a vertex chain ends in `p`. -/
private def arcs (n m : ℕ) : List (ℕ × ℕ) :=
  (List.range (numJobs n m)).flatMap fun p =>
    if decide (p + 1 < numJobs n m) && (decide (n * chainLen n m < p + 1) ||
      decide (0 < (p + 1) % chainLen n m)) then [(p, p + 1)] else []

private theorem mem_arcs {n m p q : ℕ} : (p, q) ∈ arcs n m ↔ q = p + 1 ∧ p + 1 < numJobs n m ∧
    (n * chainLen n m < p + 1 ∨ 0 < (p + 1) % chainLen n m) := by
  simp only [arcs, List.mem_flatMap, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨a, -, h⟩
    split_ifs at h with ha
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨rfl, ha⟩
    · simp at h
  · rintro ⟨rfl, h⟩
    exact ⟨p, by omega, by rw [ite_eq_left h]; exact List.mem_singleton_self _⟩

private theorem chain_index {n K w k : ℕ} (hw : w < n) (hk : k < K) :
    w * K + k < n * K ∧ (w * K + k) / K = w ∧ (w * K + k) % K = k := by
  have h := Nat.mul_le_mul_right K (Nat.succ_le_of_lt hw)
  rw [Nat.succ_mul] at h
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

private theorem proc_chain {n m : ℕ} {E : ℕ → ℕ × ℕ} {w k : ℕ} (hw : w < n)
    (hk : k < chainLen n m) :
    proc n m E (w * chainLen n m + k) = if onFirst m E w k then 1 else 2 := by
  obtain ⟨h₁, h₂, h₃⟩ := chain_index hw hk
  simp only [proc, h₁, h₂, h₃, decide_true, ↓reduceIte]

private theorem proc_clock {n m : ℕ} {E : ℕ → ℕ × ℕ} (t : ℕ) :
    proc n m E (n * chainLen n m + t) = if n < t % (3 * n + 1) then 1 else 2 := by
  simp [proc]

/-- The vertex chains and the clock have a schedule exactly when some start times fit. -/
private theorem feasible_iff_fits (n m : ℕ) (E : ℕ → ℕ × ℕ) :
    TwoProcessorUnitNoWaitJobShopChainsFeasible
      (unitShop (numJobs n m) (deadline n m) (proc n m E) (arcs n m)) ↔ ∃ f, Fits n m E f := by
  rw [unitShop_feasible_iff]
  have hM : numJobs n m = n * chainLen n m + deadline n m := rfl
  constructor
  · rintro ⟨s, hs, hinj, harc⟩
    have clock (t) (ht : t < deadline n m) : s (n * chainLen n m + t) = t := by
      have h := fun i (hi : i + 1 < deadline n m) =>
        harc (n * chainLen n m + i) (by omega) (n * chainLen n m + (i + 1)) (by omega)
          (mem_arcs.mpr ⟨rfl, by omega, by omega⟩)
      have h₁ := gap h (Nat.zero_le t) ht
      have h₂ := gap h (Nat.le_sub_one_of_lt ht) (by omega)
      have h₃ := hs (n * chainLen n m + (deadline n m - 1)) (by omega)
      omega
    have label (w) (hw : w < n) (k) (hk : k < chainLen n m) :
        s (w * chainLen n m + k) % (3 * n + 1) ≤ n ↔ onFirst m E w k := by
      have h := (chain_index hw hk).1
      have ht := hs (w * chainLen n m + k) (by omega)
      by_contra hne
      have := hinj (w * chainLen n m + k) (by omega)
        (n * chainLen n m + s (w * chainLen n m + k)) (by omega)
        (by rw [proc_clock, proc_chain hw hk]; grind) (clock _ ht).symm
      omega
    refine ⟨fun w k => s (w * chainLen n m + k), fun w hw k hk => ?_,
      fun w hw k hk w' hw' k' hk' h => ?_, fun w hw k hk => ?_, label⟩
    · have := (chain_index hw hk).1
      exact hs _ (by omega)
    · dsimp only at h
      obtain ⟨h₁, h₂, h₃⟩ := chain_index hw hk
      obtain ⟨h₁', h₂', h₃'⟩ := chain_index hw' hk'
      have := hinj _ (by omega) _ (by omega) (by
        have := label w hw k hk
        have := label w' hw' k' hk'
        rw [proc_chain hw hk, proc_chain hw' hk']
        grind) h
      exact ⟨by rw [← h₂, this, h₂'], by rw [← h₃, this, h₃']⟩
    · obtain ⟨h₁, h₂, h₃⟩ := chain_index hw hk
      exact harc _ (by omega) _ (by omega)
        (mem_arcs.mpr ⟨rfl, by omega, .inr (by rw [Nat.add_assoc, h₃]; omega)⟩)
  · rintro ⟨f, hf, hinj, hmono, hlab⟩
    let s (p : ℕ) : ℕ := if p < n * chainLen n m then f (p / chainLen n m) (p % chainLen n m)
      else p - n * chainLen n m
    have onChain {w k} (hw : w < n) (hk : k < chainLen n m) :
        s (w * chainLen n m + k) = f w k := by
      obtain ⟨h₁, h₂, h₃⟩ := chain_index hw hk
      simp only [s, h₁, h₂, h₃, ↓reduceIte]
    have onClock (t) : s (n * chainLen n m + t) = t := by simp [s]
    have cases (p) (hp : p < numJobs n m) :
        (∃ w < n, ∃ k < chainLen n m, p = w * chainLen n m + k) ∨
          ∃ t < deadline n m, p = n * chainLen n m + t := by
      by_cases h : p < n * chainLen n m
      · have hK : 0 < chainLen n m := Nat.pos_of_ne_zero (by rintro h'; simp [h'] at h)
        exact .inl ⟨_, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), _, Nat.mod_lt _ hK,
          (Nat.div_add_mod' _ _).symm⟩
      · exact .inr ⟨p - n * chainLen n m, by omega, by omega⟩
    refine ⟨s, fun p hp => ?_, fun p hp q hq hpq h => ?_, fun p hp q hq h => ?_⟩
    · rcases cases p hp with ⟨w, hw, k, hk, rfl⟩ | ⟨t, ht, rfl⟩
      · exact (onChain hw hk).trans_lt (hf w hw k hk)
      · exact (onClock t).trans_lt ht
    · rcases cases p hp with ⟨w, hw, k, hk, rfl⟩ | ⟨t, ht, rfl⟩ <;>
        rcases cases q hq with ⟨w', hw', k', hk', rfl⟩ | ⟨t', ht', rfl⟩
      · rw [onChain hw hk, onChain hw' hk'] at h
        obtain ⟨rfl, rfl⟩ := hinj w hw k hk w' hw' k' hk' h
        rfl
      · rw [onChain hw hk, onClock] at h
        have := hlab w hw k hk
        rw [proc_chain hw hk, proc_clock] at hpq
        grind
      · rw [onChain hw' hk', onClock] at h
        have := hlab w' hw' k' hk'
        rw [proc_chain hw' hk', proc_clock] at hpq
        grind
      · rw [onClock, onClock] at h
        rw [h]
    · obtain ⟨rfl, hlt, hne⟩ := mem_arcs.mp h
      rcases cases p hp with ⟨w, hw, k, hk, rfl⟩ | ⟨t, ht, rfl⟩
      · by_cases hk' : k + 1 < chainLen n m
        · rw [Nat.add_assoc, onChain hw hk, onChain hw hk']
          exact hmono w hw k hk'
        · have h' := Nat.mul_le_mul_right (chainLen n m) (Nat.succ_le_of_lt hw)
          have h₀ : (w * chainLen n m + k + 1) % chainLen n m = 0 := by
            rw [Nat.add_assoc, show k + 1 = chainLen n m by omega, ← Nat.succ_mul,
              Nat.mul_mod_left]
          rw [Nat.succ_mul] at h'
          omega
      · rw [Nat.add_assoc, onClock, onClock]
        omega

/-! ### The instance of a graph -/

/-- The instance of the graph with vertices `0, …, n - 1` and edge list `es`. -/
private def shop (n : ℕ) (es : List (ℕ × ℕ)) : TwoProcessorUnitNoWaitJobShopChainsInstance :=
  unitShop (numJobs n es.length) (deadline n es.length)
    (proc n es.length fun j => es.getD j (0, 0)) (arcs n es.length)

private theorem shop_wellFormed (n : ℕ) (es : List (ℕ × ℕ)) : WellFormed (shop n es) := by
  refine unitShop_wellFormed (Nat.mul_pos (by omega) (by omega)) (fun p => ?_) fun a ha => ?_
  · unfold proc
    split_ifs <;> omega
  · obtain ⟨h₁, h₂, -⟩ := mem_arcs.mp ha
    exact ⟨h₁, h₁ ▸ h₂⟩

/-- The instance of a loopless graph is feasible exactly when the graph has a 3-coloring. -/
private theorem shop_feasible_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    TwoProcessorUnitNoWaitJobShopChainsFeasible (shop n es) ↔
      ∃ c : ℕ → Fin 3, ∀ e ∈ es, c e.1 ≠ c e.2 := by
  have hget {j : ℕ} (hj : j < es.length) : es.getD j (0, 0) = es[j] :=
    List.getD_eq_getElem _ _ hj
  refine (feasible_iff_fits _ _ _).trans ⟨fun ⟨f, hf⟩ => ?_, fun ⟨c, hc⟩ => ?_⟩
  · obtain ⟨c, hc⟩ := color_of_fits (fun j hj => by
      rw [hget hj]
      exact ⟨(hb _ (es.getElem_mem hj)).1, (hb _ (es.getElem_mem hj)).2.1⟩) hf
    refine ⟨c, fun e he => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    simpa only [hget hj] using hc j hj (by rw [hget hj]; exact (hb _ he).2.2)
  · exact fits_of_color (c := c) fun j hj _ => by
      simpa only [hget hj] using hc _ (es.getElem_mem hj)

/-- The same holds for job-shop schedules, which may wait between the tasks of a job. -/
private theorem shop_jobShopFeasible_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    TwoProcessorUnitJobShopChainsFeasible (shop n es) ↔
      ∃ c : ℕ → Fin 3, ∀ e ∈ es, c e.1 ≠ c e.2 := by
  rw [← shop_feasible_iff hb]
  exact unitShop_feasible_iff_noWait

/-! ### The reduction takes polynomial time -/

section Polynomial

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (firstFrame_delimit polyFirstFrame)

variable {α : Type} [BitstringEncoding α]

private theorem poly_lt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) :=
  (hf.pair hg).comp .natLt

private theorem poly_eq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) :=
  (hf.pair hg).comp .natEq

private theorem poly_mod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a :=
  (hf.pair hg).comp BinaryNatArith.natMod_raw

private theorem poly_getD {es : α → List (ℕ × ℕ)} {j : α → ℕ} (hes : PolyRaw es)
    (hj : PolyRaw j) : PolyRaw fun a => (es a).getD (j a) (0, 0) := by
  obtain ⟨F, hF, h⟩ := ((hes.pair hj).comp .dropTakeOne).append (.const [(0, 0)])
  refine ⟨_, hF.comp polyFirstFrame, fun a => ?_⟩
  simp only [Function.comp_apply, h, List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases (es a).drop (j a) <;> simp [PolyRaw.encode_cons, firstFrame_delimit]

private theorem poly_chainLen {n m : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) :
    PolyRaw fun a => chainLen (n a) (m a) :=
  ((((PolyRaw.const 2).natMul hn).natAdd (.const 1)).natMul hm).natMul (.const 15)

private theorem poly_deadline {n m : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) :
    PolyRaw fun a => deadline (n a) (m a) :=
  (((PolyRaw.const 3).natMul hn).natAdd (.const 1)).natMul
    (((((PolyRaw.const 2).natMul hn).natAdd (.const 1)).natMul hm |>.natMul (.const 5)).natAdd
      (.const 2))

private theorem poly_numJobs {n m : α → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) :
    PolyRaw fun a => numJobs (n a) (m a) :=
  (hn.natMul (poly_chainLen hn hm)).natAdd (poly_deadline hn hm)

private theorem poly_onFirst {m w k : α → ℕ} {es : α → List (ℕ × ℕ)} (hm : PolyRaw m)
    (hes : PolyRaw es) (hw : PolyRaw w) (hk : PolyRaw k) :
    PolyRaw fun a => onFirst (m a) (fun j => (es a).getD j (0, 0)) (w a) (k a) := by
  have he := poly_getD hes (poly_mod (hk.natDiv (.const 15)) hm)
  exact .boolOp (· || ·) (poly_eq (poly_mod hk (.const 3)) (.const 0))
    (.boolOp (· && ·) (poly_eq (poly_mod hk (.const 15)) (.const 7))
      (.boolOp (· || ·) (poly_eq hw (he.comp .fst)) (poly_eq hw (he.comp .snd))))

private theorem poly_proc {n m p : α → ℕ} {es : α → List (ℕ × ℕ)} (hn : PolyRaw n)
    (hm : PolyRaw m) (hes : PolyRaw es) (hp : PolyRaw p) :
    PolyRaw fun a => proc (n a) (m a) (fun j => (es a).getD j (0, 0)) (p a) := by
  have hK := poly_chainLen hn hm
  have hN := hn.natMul hK
  exact (poly_lt hp hN).ite
    ((poly_onFirst hm hes (hp.natDiv hK) (poly_mod hp hK)).ite (.const 1) (.const 2))
    ((poly_lt hn (poly_mod (hp.natSub hN) (((PolyRaw.const 3).natMul hn).natAdd (.const 1)))).ite
      (.const 1) (.const 2))

private theorem poly_shop {n : α → ℕ} {es : α → List (ℕ × ℕ)} (hn : PolyRaw n) (hes : PolyRaw es)
    (hle : ∀ a, n a ≤ (bitEncode a).length ∧ (es a).length ≤ (bitEncode a).length) :
    PolyRaw fun a => shop (n a) (es a) := by
  have hm := hes.comp .length
  have hrange : PolyRaw fun a => List.range (numJobs (n a) (es a).length) := by
    refine .range (poly_numJobs hn hm)
      (.X * ((2 * .X + 1) * .X * 15) + (3 * .X + 1) * ((2 * .X + 1) * .X * 5 + 2)) fun a => ?_
    obtain ⟨h₁, h₂⟩ := hle a
    simp only [numJobs, chainLen, deadline, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    gcongr
  have hn' : PolyRaw fun q : α × ℕ => n q.1 := PolyRaw.fst.comp hn
  have hes' : PolyRaw fun q : α × ℕ => es q.1 := PolyRaw.fst.comp hes
  have hm' := hes'.comp .length
  have hp : PolyRaw fun q : α × ℕ => q.2 := .snd
  have hp' := hp.comp .succ
  have hK := poly_chainLen hn' hm'
  exact ((PolyRaw.const 2).pair (.pair
    (.listMap (f := fun a p => [(1, proc (n a) (es a).length (fun j => (es a).getD j (0, 0)) p)])
      hrange (.singleton ((PolyRaw.const 1).pair (poly_proc hn' hm' hes' hp))))
    (poly_deadline hn hm))).pair
    (.listFlatMap (f := fun a p => if decide (p + 1 < numJobs (n a) (es a).length) &&
      (decide (n a * chainLen (n a) (es a).length < p + 1) ||
        decide (0 < (p + 1) % chainLen (n a) (es a).length)) then [(p, p + 1)] else []) hrange
      (.ite (.boolOp (· && ·) (poly_lt hp' (poly_numJobs hn' hm'))
        (.boolOp (· || ·) (poly_lt (hn'.natMul hK) hp') (poly_lt (.const 0) (poly_mod hp' hK))))
        (.singleton (hp.pair hp')) .nil))

end Polynomial

open BitstringEncoding BinaryCsp Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding in
/-- Through 3-COLOR, SAT reduces to every problem `D` that accepts the instance of a loopless graph
exactly when the graph has a 3-coloring. -/
private theorem satReduction {D : MetaMathlibExt.ComplexityTheory.DecisionProblem}
    (hD : ∀ {n : ℕ} {es : List (ℕ × ℕ)}, (∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) →
      (D (bitEncode (shop n es)) = true ↔ ∃ c : ℕ → Fin 3, ∀ e ∈ es, c e.1 ≠ c e.2)) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec D := by
  -- `reduceCsp` writes a graph as a list with an entry for each vertex and one for each edge
  obtain ⟨F, hF, hFe⟩ := poly_shop (α := BinaryCspInstance) (n := fun i => i.1.length)
    (es := fun i => i.2.map fun e => (e.1, e.2.1)) (PolyRaw.fst.comp .length)
    (.listMap .snd ((PolyRaw.snd.comp .fst).pair ((PolyRaw.snd.comp .snd).comp .fst))) fun i => by
      have h₁ := PolyRaw.length_le_encode_list i.1
      have h₂ := PolyRaw.length_le_encode_list i.2
      rw [PolyRaw.encode_prod, List.length_append, length_delimit, List.length_map]
      omega
  refine ⟨F ∘ reduceCsp ∘ reduceCol, (isPolyTime_reduceCol.comp isPolyTime_reduceCsp).comp hF,
    fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hshop : F (reduceCsp (encodeE n es)) = bitEncode (shop n es) := by
    simp [reduceCsp, decodeE_encodeE, hFe, cspOfGraph, Function.comp_def]
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, hx, hshop,
    Bool.eq_iff_iff, col3Dec_encodeE_eq_true, colorable_iff_exists_colProper hb,
    and_iff_right fun e he => ⟨(hb e he).1, (hb e he).2.1⟩]
  exact (hD hb).symm

open BitstringEncoding in
/-- **SAT reduces to TWO-PROCESSOR UNIT-TIME NO-WAIT JOB-SHOP SCHEDULING WITH CHAINS.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (1998); Brucker and Knust's classification
(`J2|chains; pᵢⱼ = 1; no-wait|C_max`). -/
public theorem satDec_polyManyOneRed_twoProcessorUnitNoWaitJobShopChains :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorUnitNoWaitJobShopChainsDec :=
  satReduction fun hb => by
    simp only [twoProcessorUnitNoWaitJobShopChainsDec, bitDecode_bitEncode, decide_eq_true_eq,
      shop_wellFormed, true_and, shop_feasible_iff hb]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitNoWaitJobShopChains

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChains

open TwoProcessorUnitNoWaitJobShopChains (satReduction shop_wellFormed shop_jobShopFeasible_iff)

open BitstringEncoding in
/-- **SAT reduces to JOB SHOP J2|chains;p_ij=1|Cmax.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker and Knust's classification (`J2|chains; pᵢⱼ =
1|C_max`, strongly NP-hard), citing Timkovsky (1985). -/
public theorem satDec_polyManyOneRed_twoProcessorUnitJobShopChains :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorUnitJobShopChainsDec :=
  satReduction fun hb => by
    simp only [twoProcessorUnitJobShopChainsDec, bitDecode_bitEncode, decide_eq_true_eq,
      shop_wellFormed, true_and, shop_jobShopFeasible_iff hb]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChains
