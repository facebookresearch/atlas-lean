/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessorsDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingSatDecPolyManyOneRedPrecedenceConstrainedScheduling
import CSLibExt.Complexity.NPComplete.PrecedenceConstrainedSchedulingTotalCompletionHardness
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to CONCURRENT TASK SCHEDULING ON THREE PROCESSORS

This module proves `satDec_polyManyOneRed_concurrentTaskSchedulingThreeProcessors`: SAT has a
polynomial-time many-one reduction to CONCURRENT TASK SCHEDULING ON THREE PROCESSORS. The problem,
its encoding and its sources are those of
`CSLibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessorsDefs`. The reduction is
derived here, from the library's reduction from SAT to PRECEDENCE CONSTRAINED SCHEDULING.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open ResourceConstrainedScheduling (Task req running)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance PrecedenceFeasible)
open PrecedenceConstrainedScheduling (PrecedenceConstrainedSchedulingInstance)
open PrecedenceConstrainedSchedulingTotalCompletion (cap compress)

/-! ### The instance -/

-- An instance with `n` unit tasks, `m` processors and deadline `d` (`m` and `d` capped at `n`)
-- becomes an instance over the steps `0, …, T - 1`, `T = d L`, `L = m + n`: `d` blocks of `L`
-- steps, each with `m` phase steps followed by `n` gap steps. Tasks `0, …, T - 1` form a chain,
-- of degree `2` at phase steps and `1` at gap steps. Task `T + 2 t` (degree `1`) stands for task
-- `t`; task `T + 2 t + 1` (degree `2`) comes after it and before the successors of `t`. The last
-- `d n - n` tasks have degree `2` and no constraints.

private def hor (n m d : ℕ) : ℕ := d * (m + n)

private def tot (n m d : ℕ) : ℕ := hor n m d + n + d * n

private def degF (n m d x : ℕ) : ℕ :=
  if x < hor n m d then (if x % (m + n) < m then 2 else 1)
  else if x < hor n m d + 2 * n ∧ (x - hor n m d) % 2 = 0 then 1 else 2

private def relF (n m d : ℕ) (P : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  (decide (x < y) && decide (y < hor n m d)) ||
    (decide (hor n m d ≤ x) && decide (hor n m d ≤ y) && decide (x < hor n m d + 2 * n) &&
      decide (y < hor n m d + 2 * n) &&
      (decide (((x - hor n m d) / 2, (y - hor n m d) / 2) ∈ P) ||
        (decide ((x - hor n m d) % 2 = 0) && decide (y = x + 1))))

private def build (n m d : ℕ) (P : List (ℕ × ℕ)) : PrecedenceResourceSchedulingInstance :=
  ((3, 1, [3], (List.range (tot n m d)).map (fun x => [degF n m d x]), hor n m d),
    (List.range (tot n m d)).flatMap fun x => (List.range (tot n m d)).flatMap fun y =>
      if relF n m d P x y then [(x, y)] else [])

private def toCTS (i : PrecedenceConstrainedSchedulingInstance) :
    PrecedenceResourceSchedulingInstance :=
  build i.1.length (min i.2.1 i.1.length) (cap i) i.2.2.1

/-! ### Reading the instance -/

private theorem degF_pos (n m d x : ℕ) : 1 ≤ degF n m d x := by
  unfold degF
  split_ifs <;> omega

private theorem degF_le (n m d x : ℕ) : degF n m d x ≤ 2 := by
  unfold degF
  split_ifs <;> omega

private theorem relF_iff {n m d : ℕ} {P : List (ℕ × ℕ)} {x y : ℕ} :
    relF n m d P x y = true ↔ (x < y ∧ y < hor n m d) ∨
      (hor n m d ≤ x ∧ hor n m d ≤ y ∧ x < hor n m d + 2 * n ∧ y < hor n m d + 2 * n ∧
        ((((x - hor n m d) / 2, (y - hor n m d) / 2) ∈ P) ∨
          ((x - hor n m d) % 2 = 0 ∧ y = x + 1))) := by
  simp [relF, and_assoc]

private theorem length_build (n m d : ℕ) (P : List (ℕ × ℕ)) :
    (build n m d P).1.2.2.2.1.length = tot n m d := by
  simp [build]

private theorem req_build {n m d : ℕ} {P : List (ℕ × ℕ)} (x : Task (build n m d P).1) :
    req (build n m d P).1 x 0 = degF n m d x := by
  have hx : (x : ℕ) < tot n m d := lt_of_lt_of_eq x.isLt (length_build n m d P)
  simp [req, build, hx]

private theorem mem_build {n m d : ℕ} {P : List (ℕ × ℕ)} {x y : ℕ} :
    (x, y) ∈ (build n m d P).2 ↔ x < tot n m d ∧ y < tot n m d ∧ relF n m d P x y = true := by
  simp only [build, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    split_ifs at h with hr
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨ha, hb, hr⟩
    · simp at h
  · rintro ⟨hx, hy, hr⟩
    exact ⟨x, hx, y, hy, by simp [hr]⟩

-- A schedule of `Fin k`, extended by `0` to `ℕ`.
private def sExt {k : ℕ} (σ : Fin k → ℕ) (x : ℕ) : ℕ := if h : x < k then σ ⟨x, h⟩ else 0

private theorem sum_running {k : ℕ} (σ : Fin k → ℕ) (g : ℕ → ℕ) (u : ℕ) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin k => σ t ≤ u ∧ u < σ t + 1), g t =
      ∑ x ∈ (Finset.range k).filter (fun x => sExt σ x = u), g x := by
  rw [Finset.sum_filter, Finset.sum_filter,
    ← Fin.sum_univ_eq_sum_range (fun x => if sExt σ x = u then g x else 0)]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : sExt σ t = σ t := by simp [sExt, t.isLt]
  rw [ht]
  by_cases h : σ t = u
  · simp [h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

private theorem card_running {k : ℕ} (σ : Fin k → ℕ) (u : ℕ) :
    (Finset.univ.filter (fun t : Fin k => σ t ≤ u ∧ u < σ t + 1)).card =
      ((Finset.range k).filter (fun x => sExt σ x = u)).card := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact sum_running σ (fun _ => 1) u

private def FeasN (n m d : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  ∃ s : ℕ → ℕ, (∀ x < tot n m d, s x < hor n m d) ∧
    (∀ x y, x < tot n m d → y < tot n m d → relF n m d P x y = true → s x < s y) ∧
    ∀ u, ∑ x ∈ (Finset.range (tot n m d)).filter (fun x => s x = u), degF n m d x ≤ 3

private theorem feasible_build_iff (n m d : ℕ) (P : List (ℕ × ℕ)) :
    PrecedenceFeasible (build n m d P) ↔ FeasN n m d P := by
  classical
  have hlen := length_build n m d P
  have hreq (σ : Task (build n m d P).1 → ℕ) (u : ℕ) :
      ∑ t ∈ running (build n m d P).1 σ u, req (build n m d P).1 t 0 =
        ∑ x ∈ (Finset.range (tot n m d)).filter (fun x => sExt σ x = u), degF n m d x := by
    rw [← hlen, ← sum_running]
    exact Finset.sum_congr rfl fun t _ => req_build t
  constructor
  · rintro ⟨σ, hdl, -, hprec, hres⟩
    refine ⟨sExt σ, fun x hx => ?_, fun x y hx hy hr => ?_, fun u => ?_⟩
    · have hx' : x < (build n m d P).1.2.2.2.1.length := by rw [hlen]; exact hx
      have := hdl ⟨x, hx'⟩
      simp only [sExt, hx', ↓reduceDIte]
      change _ + 1 ≤ hor n m d at this
      omega
    · have hx' : x < (build n m d P).1.2.2.2.1.length := by rw [hlen]; exact hx
      have hy' : y < (build n m d P).1.2.2.2.1.length := by rw [hlen]; exact hy
      have := hprec ⟨x, hx'⟩ ⟨y, hy'⟩ (mem_build.2 ⟨hx, hy, hr⟩)
      simp only [sExt, hx', hy', ↓reduceDIte]
      omega
    · have := hres u 0 Nat.one_pos
      rw [hreq] at this
      exact this
  · rintro ⟨s, hD, hP, hR⟩
    set σ : Task (build n m d P).1 → ℕ := fun t => s t with hσ
    have hfil (u : ℕ) : (Finset.range (build n m d P).1.2.2.2.1.length).filter
        (fun x => sExt σ x = u) =
        (Finset.range (build n m d P).1.2.2.2.1.length).filter (fun x => s x = u) :=
      Finset.filter_congr fun x hx => by
        simp [sExt, hσ, Finset.mem_range.1 hx]
    have hR' (u : ℕ) : ∑ x ∈ (Finset.range (build n m d P).1.2.2.2.1.length).filter
        (fun x => s x = u), degF n m d x ≤ 3 := by
      rw [hlen]
      exact hR u
    refine ⟨σ, fun t => ?_, fun u => ?_, fun t t' h => ?_, fun u k hk => ?_⟩
    · exact hD t (lt_of_lt_of_eq t.isLt hlen)
    · change (running (build n m d P).1 σ u).card ≤ 3
      rw [running, card_running, hfil]
      refine le_trans ?_ (hR' u)
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x _ => degF_pos n m d x
    · obtain ⟨hx, hy, hr⟩ := mem_build.1 h
      exact hP t t' hx hy hr
    · obtain rfl : k = 0 := by change k < 1 at hk; omega
      have h := hreq σ u
      rw [← hlen] at h
      rw [h, hfil]
      exact hR' u

private theorem wellFormed_build {n m d : ℕ} {P : List (ℕ × ℕ)} (hT : 0 < hor n m d)
    (hirr : ∀ t < n, (t, t) ∉ P)
    (htr : ∀ a b c, a < n → b < n → c < n → (a, b) ∈ P → (b, c) ∈ P → (a, c) ∈ P) :
    WellFormed (build n m d P) := by
  have hrel {x y : ℕ} (h : relF n m d P x y = true) := relF_iff.1 h
  have hrel' {x y : ℕ} (h : hor n m d ≤ x ∧ hor n m d ≤ y ∧ x < hor n m d + 2 * n ∧
      y < hor n m d + 2 * n ∧ ((((x - hor n m d) / 2, (y - hor n m d) / 2) ∈ P) ∨
        ((x - hor n m d) % 2 = 0 ∧ y = x + 1))) : relF n m d P x y = true :=
    relF_iff.2 (Or.inr h)
  refine ⟨⟨⟨Nat.succ_pos 2, Nat.one_pos, rfl, fun b hb => ?_, ?_, hT⟩, fun p hp => ?_, ?_⟩, rfl,
    rfl, rfl, fun t => ?_⟩
  · change b ∈ [3] at hb
    rw [List.mem_singleton] at hb
    omega
  · intro row hrow
    simp only [build, List.mem_map, List.mem_range] at hrow
    obtain ⟨x, -, rfl⟩ := hrow
    refine ⟨rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := by change k < 1 at hk; omega
    have := degF_le n m d x
    change [degF n m d x].getD 0 0 ≤ [3].getD 0 0
    simp only [List.getD_cons_zero]
    omega
  · obtain ⟨x, y⟩ := p
    rw [length_build]
    exact ⟨(mem_build.1 hp).1, (mem_build.1 hp).2.1⟩
  · refine { irrefl := fun x h => ?_, trans := fun x y z hxy hyz => ?_ }
    · rcases hrel (mem_build.1 h).2.2 with h | ⟨h1, -, h3, -, h | h⟩
      · omega
      · exact hirr _ (by omega) h
      · omega
    · change ((x : ℕ), (z : ℕ)) ∈ (build n m d P).2
      have hxy' := (mem_build.1 hxy).2.2
      have hyz' := (mem_build.1 hyz).2.2
      refine mem_build.2 ⟨(mem_build.1 hxy).1, (mem_build.1 hyz).2.1, ?_⟩
      rcases hrel hxy' with h | ⟨h1, h2, h3, h4, h⟩ <;>
        rcases hrel hyz' with h' | ⟨h1', h2', h3', h4', h'⟩
      · exact relF_iff.2 (Or.inl ⟨by omega, h'.2⟩)
      · omega
      · omega
      · refine hrel' ⟨h1, h2', h3, h4', ?_⟩
        have hb : (y : ℕ) - hor n m d < 2 * n := by omega
        rcases h with h | ⟨he, hs⟩ <;> rcases h' with h' | ⟨he', hs'⟩
        · exact Or.inl (htr _ _ _ (by omega) (Nat.div_lt_of_lt_mul hb) (by omega) h h')
        · left
          rw [show ((z : ℕ) - hor n m d) / 2 = ((y : ℕ) - hor n m d) / 2 by omega]
          exact h
        · left
          rw [show ((x : ℕ) - hor n m d) / 2 = ((y : ℕ) - hor n m d) / 2 by omega]
          exact h'
        · omega
  · rw [req_build]
    have h1 := degF_pos n m d t
    have h2 := degF_le n m d t
    omega

/-! ### Arithmetic of blocks -/

private theorem block_lt {L a b r r' : ℕ} (hr : r < L) (h : a < b) : a * L + r < b * L + r' := by
  have : (a + 1) * L ≤ b * L := Nat.mul_le_mul_right L h
  rw [Nat.succ_mul] at this
  omega

private theorem block_eq {L a b r r' : ℕ} (hr : r < L) (hr' : r' < L)
    (h : a * L + r = b * L + r') : a = b ∧ r = r' := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact absurd h (block_lt (r' := r') hr hab).ne
  · exact ⟨rfl, by omega⟩
  · exact absurd h (block_lt (r' := r) hr' hab).ne'

private theorem block_le {L a b r : ℕ} (hr : r < L) (h : a < b) : a * L + r < b * L :=
  by simpa using block_lt (r' := 0) hr h

/-! ### From a schedule of the image to slots of the tasks -/

-- The counting argument, with the sizes as variables: the `d n` movable tasks of degree `2` fill
-- the `d n` gap steps, so each task standing for an original task runs at its own phase step.
private theorem slots_core {n m d L T N : ℕ} {P : List (ℕ × ℕ)} (hL : L = m + n)
    (hT : T = d * L) (hN : N = T + n + d * n) {deg s : ℕ → ℕ}
    (dskel : ∀ j < T, deg j = if j % L < m then 2 else 1)
    (da : ∀ t < n, deg (T + 2 * t) = 1) (db : ∀ t < n, deg (T + 2 * t + 1) = 2)
    (df : ∀ x, T + 2 * n ≤ x → deg x = 2) (dpos : ∀ x, 1 ≤ deg x)
    (hD : ∀ x < N, s x < T) (hchain : ∀ j, j + 1 < T → s j < s (j + 1))
    (hab : ∀ t < n, T + 2 * t + 1 < N → s (T + 2 * t) < s (T + 2 * t + 1))
    (hba : ∀ t t', t < n → t' < n → (t, t') ∈ P → T + 2 * t + 1 < N → T + 2 * t' < N →
      s (T + 2 * t + 1) < s (T + 2 * t'))
    (hR : ∀ u, ∑ x ∈ (Finset.range N).filter (fun x => s x = u), deg x ≤ 3) :
    ∃ τ : ℕ → ℕ, (∀ t < n, τ t < d) ∧
      (∀ k, ((Finset.range n).filter fun t => τ t = k).card ≤ m) ∧
      ∀ t t', t < n → t' < n → (t, t') ∈ P → τ t < τ t' := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 0, fun t ht => absurd ht (Nat.not_lt_zero _), fun k => by simp,
      fun t _ ht => absurd ht (Nat.not_lt_zero _)⟩
  have hsT := hD T (by omega)
  have hd1 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0, Nat.zero_mul] at hT
      omega
    · exact h0
  have hdn : n ≤ d * n := Nat.le_mul_of_pos_left n hd1
  have hL0 : 0 < L := by omega
  -- Sums over tasks running at one step.
  have hsub (u : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, x < N ∧ s x = u) : ∑ x ∈ S, deg x ≤ 3 :=
    le_trans (Finset.sum_le_sum_of_subset fun x hx =>
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (hS x hx).1, (hS x hx).2⟩) (hR u)
  have h2 (x y : ℕ) (hxy : x ≠ y) (hx : x < N) (hy : y < N) (hs : s x = s y) :
      deg x + deg y ≤ 3 := by
    have := hsub (s x) {x, y} (by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ⟨hx, rfl⟩
      · exact ⟨hy, hs.symm⟩)
    rwa [Finset.sum_pair hxy] at this
  have h3 (x y z : ℕ) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x < N) (hy : y < N)
      (hz : z < N) (hs1 : s x = s y) (hs2 : s x = s z) : deg x + deg y + deg z ≤ 3 := by
    have := hsub (s x) {x, y, z} (by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact ⟨hx, rfl⟩
      · exact ⟨hy, hs1.symm⟩
      · exact ⟨hz, hs2.symm⟩)
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz] at this
    omega
  -- The chain runs task `j` at step `j`.
  have hlow : ∀ j, j < T → j ≤ s j := by
    intro j
    induction j with
    | zero => exact fun _ => Nat.zero_le _
    | succ j ih =>
      intro hj
      have := hchain j hj
      have := ih (by omega)
      omega
  have hhigh : ∀ k j, j + k + 1 = T → s j ≤ j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have := hD j (by omega)
      omega
    | succ k ih =>
      intro j hj
      have := hchain j (by omega)
      have := ih (j + 1) (by omega)
      omega
  have hskel (j : ℕ) (hj : j < T) : s j = j :=
    le_antisymm (hhigh (T - j - 1) j (by omega)) (hlow j hj)
  -- The movable tasks of degree `2`, and the gap steps.
  set M := (Finset.range n).image (fun t => T + 2 * t + 1) ∪ Finset.Ico (T + 2 * n) N with hMdef
  set B := (Finset.range T).filter (fun u => m ≤ u % L) with hBdef
  have hM (x : ℕ) (hx : x ∈ M) : x < N ∧ T ≤ x ∧ deg x = 2 ∧ ∀ t < n, x ≠ T + 2 * t := by
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at ht
      exact ⟨by omega, by omega, db t ht, fun t' _ => by omega⟩
    · rw [Finset.mem_Ico] at hx
      exact ⟨hx.2, by omega, df x hx.1, fun t' ht' => by omega⟩
  have hcardM : M.card = d * n := by
    have hn' : n ≤ d * n := Nat.le_mul_of_pos_left n hd1
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b h => by
      omega), Finset.card_range, Nat.card_Ico]
    · omega
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
      rw [Finset.mem_range] at ht
      rw [Finset.mem_Ico] at hx'
      omega
  have hcardB : B.card ≤ d * n := by
    have hsubB : B ⊆ (Finset.range d ×ˢ Finset.range n).image
        (fun p => p.1 * L + m + p.2) := by
      intro u hu
      rw [Finset.mem_filter, Finset.mem_range] at hu
      rw [Finset.mem_image]
      have e := Nat.div_add_mod' u L
      have hlt := Nat.mod_lt u hL0
      refine ⟨(u / L, u % L - m), ?_, by simp only; omega⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      refine ⟨Nat.div_lt_of_lt_mul ?_, by simp only; omega⟩
      rw [Nat.mul_comm, ← hT]
      exact hu.1
    refine (Finset.card_le_card hsubB).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  -- Each movable task of degree `2` runs at a gap step, one per gap step.
  have hMB (x : ℕ) (hx : x ∈ M) : s x ∈ B := by
    obtain ⟨hxN, hxT, hdx, -⟩ := hM x hx
    have hsx := hD x hxN
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hsx, ?_⟩
    by_contra hlt
    push Not at hlt
    have hu := hskel (s x) hsx
    have := h2 (s x) x (by omega) (by omega) hxN hu
    rw [dskel _ hsx, ite_eq_left hlt, hdx] at this
    omega
  have hMinj : Set.InjOn s M := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨hxN, hxT, hdx, -⟩ := hM x hx
    obtain ⟨hyN, hyT, hdy, -⟩ := hM y hy
    have hsx := hD x hxN
    have hu := hskel (s x) hsx
    have := h3 (s x) x y (by omega) (by omega) hne (by omega) hxN hyN hu (hu.trans hxy)
    rw [hdx, hdy] at this
    have := dpos (s x)
    omega
  have himage : M.image s = B := by
    refine Finset.eq_of_subset_of_card_le (fun u hu => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      exact hMB x hx
    · rw [Finset.card_image_of_injOn hMinj, hcardM]
      exact hcardB
  -- So the tasks standing for original tasks run at phase steps, one per phase step.
  have hphase (t : ℕ) (ht : t < n) : s (T + 2 * t) % L < m := by
    by_contra hge
    push Not at hge
    have hxN : T + 2 * t < N := by omega
    have hsx := hD _ hxN
    have huB : s (T + 2 * t) ∈ B := Finset.mem_filter.2 ⟨Finset.mem_range.2 hsx, hge⟩
    rw [← himage] at huB
    obtain ⟨y, hy, hyu⟩ := Finset.mem_image.1 huB
    obtain ⟨hyN, hyT, hdy, hyne⟩ := hM y hy
    have hu := hskel _ hsx
    have := h3 (s (T + 2 * t)) (T + 2 * t) y (by omega) (by omega) (hyne t ht).symm (by omega)
      hxN hyN hu (hu.trans hyu.symm)
    rw [da t ht, hdy] at this
    have := dpos (s (T + 2 * t))
    omega
  have hainj (t t' : ℕ) (ht : t < n) (ht' : t' < n) (h : s (T + 2 * t) = s (T + 2 * t')) :
      t = t' := by
    by_contra hne
    have hxN : T + 2 * t < N := by omega
    have hyN : T + 2 * t' < N := by omega
    have hsx := hD _ hxN
    have hu := hskel _ hsx
    have := h3 (s (T + 2 * t)) (T + 2 * t) (T + 2 * t') (by omega) (by omega) (by omega)
      (by omega) hxN hyN hu (hu.trans h)
    rw [dskel _ hsx, ite_eq_left (hphase t ht), da t ht, da t' ht'] at this
    omega
  refine ⟨fun t => s (T + 2 * t) / L, fun t ht => ?_, fun k => ?_, fun t t' ht ht' h => ?_⟩
  · have := hD _ (show T + 2 * t < N by omega)
    have hlt : s (T + 2 * t) < L * d := by
      rw [Nat.mul_comm L d, ← hT]
      exact this
    exact Nat.div_lt_of_lt_mul hlt
  · refine le_trans (Finset.card_le_card_of_injOn (fun t => s (T + 2 * t))
      (t := Finset.Ico (k * L) (k * L + m)) (fun t ht => ?_) (fun t ht t' ht' h => ?_)) ?_
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
      have e := Nat.div_add_mod' (s (T + 2 * t)) L
      have := hphase t ht.1
      have hk : s (T + 2 * t) / L = k := ht.2
      rw [hk] at e
      change s (T + 2 * t) ∈ (Finset.Ico (k * L) (k * L + m) : Set ℕ)
      rw [Finset.mem_coe, Finset.mem_Ico]
      omega
    · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ht'
      exact hainj t t' ht.1 ht'.1 h
    · rw [Nat.card_Ico]
      omega
  · have h1 := hab t ht (by omega)
    have h2' := hba t t' ht ht' h (by omega) (by omega)
    have hbB := hMB (T + 2 * t + 1) (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨t, Finset.mem_range.2 ht, rfl⟩))
    rw [Finset.mem_filter] at hbB
    have hph := hphase t' ht'
    have e1 := Nat.div_add_mod' (s (T + 2 * t + 1)) L
    have e2 := Nat.div_add_mod' (s (T + 2 * t')) L
    have hle : s (T + 2 * t) / L ≤ s (T + 2 * t + 1) / L := Nat.div_le_div_right h1.le
    have hlt : s (T + 2 * t + 1) / L < s (T + 2 * t') / L := by
      by_contra hc
      push Not at hc
      have hle2 : s (T + 2 * t + 1) / L ≤ s (T + 2 * t') / L := Nat.div_le_div_right h2'.le
      have heq : s (T + 2 * t + 1) / L = s (T + 2 * t') / L := le_antisymm hle2 hc
      rw [heq] at e1
      omega
    change s (T + 2 * t) / L < s (T + 2 * t') / L
    omega

private theorem slots_of_feasN {n m d : ℕ} {P : List (ℕ × ℕ)} (h : FeasN n m d P) :
    ∃ τ : ℕ → ℕ, (∀ t < n, τ t < d) ∧
      (∀ k, ((Finset.range n).filter fun t => τ t = k).card ≤ m) ∧
      ∀ t t', t < n → t' < n → (t, t') ∈ P → τ t < τ t' := by
  obtain ⟨s, hD, hP, hR⟩ := h
  have hN : tot n m d = hor n m d + n + d * n := rfl
  refine slots_core (L := m + n) (T := hor n m d) rfl rfl hN (fun j hj => ?_) (fun t ht => ?_)
    (fun t ht => ?_) (fun x hx => ?_) (degF_pos n m d) hD (fun j hj => ?_) (fun t ht => ?_)
    (fun t t' ht ht' h => ?_) hR
  · simp only [degF, ite_eq_left hj]
  · unfold degF
    rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
  · unfold degF
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · unfold degF
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · exact hP j (j + 1) (by omega) (by omega) (relF_iff.2 (Or.inl ⟨by omega, hj⟩))
  · intro hN'
    exact hP _ _ (by omega) hN' (relF_iff.2 (Or.inr ⟨by omega, by omega, by omega,
      by omega, Or.inr ⟨by omega, rfl⟩⟩))
  · intro hN1 hN2
    refine hP _ _ hN1 hN2 (relF_iff.2 (Or.inr ⟨by omega, by omega, by omega,
      by omega, Or.inl ?_⟩))
    rw [show (hor n m d + 2 * t + 1 - hor n m d) / 2 = t by omega,
      show (hor n m d + 2 * t' - hor n m d) / 2 = t' by omega]
    exact h

/-! ### From slots of the tasks to a schedule of the image -/

-- The number of earlier tasks in the slot of task `t`.
private def rankOf (τ : ℕ → ℕ) (t : ℕ) : ℕ := ((Finset.range t).filter fun t' => τ t' = τ t).card

private theorem rankOf_lt {τ : ℕ → ℕ} {n m t : ℕ} (ht : t < n)
    (hcap : ∀ k, ((Finset.range n).filter fun t => τ t = k).card ≤ m) : rankOf τ t < m := by
  classical
  have hsub : insert t ((Finset.range t).filter fun t' => τ t' = τ t) ⊆
      (Finset.range n).filter fun t' => τ t' = τ t := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hx
    rw [Finset.mem_filter, Finset.mem_range]
    rcases hx with rfl | ⟨h1, h2⟩
    · exact ⟨ht, rfl⟩
    · exact ⟨by omega, h2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp)] at h1
  have h2 := hcap (τ t)
  unfold rankOf
  omega

private theorem rankOf_mono {τ : ℕ → ℕ} {t t' : ℕ} (h : t < t') (he : τ t = τ t') :
    rankOf τ t < rankOf τ t' := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (fun x hx => ?_)).2 ⟨t, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2.trans he⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨h, he⟩
  · simp

private theorem rankOf_inj {τ : ℕ → ℕ} {t t' : ℕ} (he : τ t = τ t')
    (hr : rankOf τ t = rankOf τ t') : t = t' := by
  rcases lt_trichotomy t t' with h | h | h
  · exact absurd hr (rankOf_mono h he).ne
  · exact h
  · exact absurd hr (rankOf_mono h he.symm).ne'

-- At most one task besides `u` among tasks of total degree at most `3` with `u`.
private theorem sum_le_of_unique {R : Finset ℕ} {deg : ℕ → ℕ} {u : ℕ}
    (huniq : ∀ x ∈ R, x ≠ u → ∀ y ∈ R, y ≠ u → x = y) (hdu : deg u ≤ 2)
    (hpair : ∀ x ∈ R, x ≠ u → deg u + deg x ≤ 3) : ∑ x ∈ R, deg x ≤ 3 := by
  classical
  by_cases hR : ∃ x ∈ R, x ≠ u
  · obtain ⟨x, hx, hxu⟩ := hR
    have hsub : R ⊆ {u, x} := fun y hy => by
      by_cases hyu : y = u
      · simp [hyu]
      · simp [huniq y hy hyu x hx hxu]
    calc ∑ y ∈ R, deg y ≤ ∑ y ∈ {u, x}, deg y := Finset.sum_le_sum_of_subset hsub
      _ = deg u + deg x := Finset.sum_pair (Ne.symm hxu)
      _ ≤ 3 := hpair x hx hxu
  · push Not at hR
    have hsub : R ⊆ {u} := fun y hy => by simp [hR y hy]
    calc ∑ y ∈ R, deg y ≤ ∑ y ∈ {u}, deg y := Finset.sum_le_sum_of_subset hsub
      _ = deg u := Finset.sum_singleton _ _
      _ ≤ 3 := by omega

-- The schedule, with the sizes as variables: the task standing for task `t` runs at the phase
-- step of its slot given by its rank in the slot, the task after it at the gap step of that slot
-- given by `t`, and the other tasks of degree `2` at the remaining gap steps.
private theorem sched_core {n m d L T N : ℕ} (hL : L = m + n) (hT : T = d * L)
    (hN : N = T + n + d * n) {deg : ℕ → ℕ}
    (dskel : ∀ j < T, deg j = if j % L < m then 2 else 1)
    (da : ∀ t < n, deg (T + 2 * t) = 1) (db : ∀ t < n, deg (T + 2 * t + 1) = 2)
    (df : ∀ x, T + 2 * n ≤ x → deg x = 2) (τ : ℕ → ℕ) (hd : ∀ t < n, τ t < d)
    (hcap : ∀ k, ((Finset.range n).filter fun t => τ t = k).card ≤ m) :
    ∃ s : ℕ → ℕ, (∀ x < N, s x < T) ∧ (∀ j < T, s j = j) ∧
      (∀ t < n, τ t * L ≤ s (T + 2 * t) ∧ s (T + 2 * t) < s (T + 2 * t + 1) ∧
        s (T + 2 * t + 1) < (τ t + 1) * L) ∧
      ∀ u, ∑ x ∈ (Finset.range N).filter (fun x => s x = u), deg x ≤ 3 := by
  classical
  have hdle (x : ℕ) : deg x ≤ 2 := by
    rcases Nat.lt_or_ge x T with h1 | h1
    · rw [dskel x h1]
      split_ifs <;> omega
    rcases Nat.lt_or_ge x (T + 2 * n) with h2 | h2
    · obtain ⟨t, ht, rfl | rfl⟩ : ∃ t < n, x = T + 2 * t ∨ x = T + 2 * t + 1 :=
        ⟨(x - T) / 2, by omega, by omega⟩
      · rw [da t ht]
        omega
      · rw [db t ht]
    · rw [df x h2]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun x => x, fun x hx => by change x < T; omega, fun j _ => rfl,
      fun t ht => absurd ht (Nat.not_lt_zero _), fun u => ?_⟩
    refine sum_le_of_unique (u := u) (fun x hx hxu => ?_) (hdle u) (fun x hx hxu => ?_)
    · exact absurd (Finset.mem_filter.1 hx).2 hxu
    · exact absurd (Finset.mem_filter.1 hx).2 hxu
  have hd1 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) (hd 0 hn)
  have hdn : n ≤ d * n := Nat.le_mul_of_pos_left n hd1
  have hL0 : 0 < L := by omega
  have hTL (k : ℕ) (hk : k < d) : (k + 1) * L ≤ T := by
    rw [hT]
    exact Nat.mul_le_mul_right L hk
  -- The steps of the tasks standing for original tasks and of the tasks after them.
  set astep : ℕ → ℕ := fun t => τ t * L + rankOf τ t with hastep
  set bstep : ℕ → ℕ := fun t => τ t * L + (m + t) with hbstep
  have hrankL (t : ℕ) (ht : t < n) : rankOf τ t < L := by
    have := rankOf_lt ht hcap
    omega
  -- The gap steps, those taken by the tasks after original tasks, and the free ones.
  set B := (Finset.range T).filter (fun u => m ≤ u % L) with hB
  have hmemB (k j : ℕ) (hk : k < d) (hj : j < n) : k * L + (m + j) ∈ B := by
    rw [hB, Finset.mem_filter, Finset.mem_range, Nat.mul_add_mod_of_lt (by omega)]
    exact ⟨lt_of_lt_of_le (block_le (by omega) (Nat.lt_succ_self k)) (hTL k hk), by omega⟩
  have hcardB : B.card = d * n := by
    have hBe : B = (Finset.range d ×ˢ Finset.range n).image (fun p => p.1 * L + (m + p.2)) := by
      ext u
      constructor
      · intro hu
        rw [hB, Finset.mem_filter, Finset.mem_range] at hu
        rw [Finset.mem_image]
        have e := Nat.div_add_mod' u L
        have hlt := Nat.mod_lt u hL0
        refine ⟨(u / L, u % L - m), ?_, by simp only; omega⟩
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨Nat.div_lt_of_lt_mul ?_, by simp only; omega⟩
        rw [Nat.mul_comm, ← hT]
        exact hu.1
      · intro hu
        obtain ⟨⟨k, j⟩, hkj, rfl⟩ := Finset.mem_image.1 hu
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hkj
        exact hmemB k j hkj.1 hkj.2
    rw [hBe, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
      Finset.card_range]
    rintro ⟨k, j⟩ hkj ⟨k', j'⟩ hkj' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hkj hkj'
    obtain ⟨rfl, h2⟩ := block_eq (by omega) (by omega) h
    simp only [Prod.mk.injEq, true_and]
    omega
  set U := (Finset.range n).image bstep with hU
  have hbinj (t t' : ℕ) (h : bstep t = bstep t') (ht : t < n) (ht' : t' < n) : t = t' := by
    have := (block_eq (L := L) (by omega) (by omega) h).2
    omega
  have hUB : U ⊆ B := fun u hu => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_range] at ht
    exact hmemB _ _ (hd t ht) ht
  have hcardU : U.card = n := by
    rw [hU, Finset.card_image_of_injOn (fun t ht t' ht' h => hbinj t t' h
      (Finset.mem_range.1 ht) (Finset.mem_range.1 ht')), Finset.card_range]
  set F := B \ U with hF
  have hcardF : F.card = d * n - n := by rw [hF, Finset.card_sdiff_of_subset hUB, hcardB, hcardU]
  set fstep : ℕ → ℕ := fun e => if h : e < F.card then F.orderEmbOfFin rfl ⟨e, h⟩ else 0
    with hfstep
  have hfmem (e : ℕ) (he : e < F.card) : fstep e ∈ F := by
    simp only [hfstep, he, ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem F rfl _
  have hfinj (e e' : ℕ) (he : e < F.card) (he' : e' < F.card) (h : fstep e = fstep e') :
      e = e' := by
    simp only [hfstep, he, he', ↓reduceDIte] at h
    exact congrArg Fin.val ((F.orderEmbOfFin rfl).injective h)
  -- The schedule.
  set s : ℕ → ℕ := fun x => if x < T then x else if x < T + 2 * n then
    (if (x - T) % 2 = 0 then astep ((x - T) / 2) else bstep ((x - T) / 2))
    else fstep (x - (T + 2 * n)) with hs
  have s_skel (j : ℕ) (hj : j < T) : s j = j := by simp only [hs, hj, ↓reduceIte]
  have s_a (t : ℕ) (ht : t < n) : s (T + 2 * t) = astep t := by
    simp only [hs]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      show (T + 2 * t - T) / 2 = t by omega]
  have s_b (t : ℕ) (ht : t < n) : s (T + 2 * t + 1) = bstep t := by
    simp only [hs]
    rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      show (T + 2 * t + 1 - T) / 2 = t by omega]
  have s_f (x : ℕ) (hx : T + 2 * n ≤ x) : s x = fstep (x - (T + 2 * n)) := by
    simp only [hs]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hcls (x : ℕ) (h1 : T ≤ x) (h2 : x < T + 2 * n) :
      ∃ t < n, x = T + 2 * t ∨ x = T + 2 * t + 1 := ⟨(x - T) / 2, by omega, by omega⟩
  have ha_lt (t : ℕ) (ht : t < n) : astep t < (τ t + 1) * L :=
    block_le (hrankL t ht) (Nat.lt_succ_self _)
  have hb_lt (t : ℕ) (ht : t < n) : bstep t < (τ t + 1) * L :=
    block_le (by omega) (Nat.lt_succ_self _)
  have hf_mem (x : ℕ) (hx : x < N) (h2 : T + 2 * n ≤ x) : s x ∈ F := by
    rw [s_f x h2]
    exact hfmem _ (by rw [hcardF]; omega)
  have hsN (x : ℕ) (hx : x < N) : s x < T := by
    rcases Nat.lt_or_ge x T with h1 | h1
    · rw [s_skel x h1]
      exact h1
    rcases Nat.lt_or_ge x (T + 2 * n) with h2 | h2
    · obtain ⟨t, ht, rfl | rfl⟩ := hcls x h1 h2
      · rw [s_a t ht]
        exact lt_of_lt_of_le (ha_lt t ht) (hTL _ (hd t ht))
      · rw [s_b t ht]
        exact lt_of_lt_of_le (hb_lt t ht) (hTL _ (hd t ht))
    · have := hf_mem x hx h2
      rw [hF, Finset.mem_sdiff, hB, Finset.mem_filter, Finset.mem_range] at this
      exact this.1.1
  -- Which tasks run at phase steps.
  have hgap (x : ℕ) (hx : x < N) (h1 : T ≤ x) (hg : m ≤ s x % L) :
      (∃ t < n, x = T + 2 * t + 1) ∨ T + 2 * n ≤ x := by
    rcases Nat.lt_or_ge x (T + 2 * n) with h2 | h2
    · obtain ⟨t, ht, rfl | rfl⟩ := hcls x h1 h2
      · rw [s_a t ht, hastep, Nat.mul_add_mod_of_lt (hrankL t ht)] at hg
        have := rankOf_lt ht hcap
        omega
      · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr h2
  have hphase (x : ℕ) (hx : x < N) (h1 : T ≤ x) (hp : s x % L < m) :
      ∃ t < n, x = T + 2 * t := by
    rcases Nat.lt_or_ge x (T + 2 * n) with h2 | h2
    · obtain ⟨t, ht, rfl | rfl⟩ := hcls x h1 h2
      · exact ⟨t, ht, rfl⟩
      · rw [s_b t ht, hbstep, Nat.mul_add_mod_of_lt (by omega)] at hp
        omega
    · have := hf_mem x hx h2
      rw [hF, Finset.mem_sdiff, hB, Finset.mem_filter] at this
      omega
  refine ⟨s, hsN, s_skel, fun t ht => ⟨?_, ?_, ?_⟩, fun u => ?_⟩
  · rw [s_a t ht]
    exact Nat.le_add_right _ _
  · rw [s_a t ht, s_b t ht, hastep, hbstep]
    have := rankOf_lt ht hcap
    simp only
    omega
  · rw [s_b t ht]
    exact hb_lt t ht
  have hT' (x : ℕ) (hx : x ∈ (Finset.range N).filter (fun x => s x = u)) (hxu : x ≠ u) :
      x < N ∧ T ≤ x ∧ s x = u := by
    rw [Finset.mem_filter, Finset.mem_range] at hx
    refine ⟨hx.1, ?_, hx.2⟩
    by_contra h
    push Not at h
    rw [s_skel x h] at hx
    exact hxu hx.2
  refine sum_le_of_unique (u := u) (fun x hx hxu y hy hyu => ?_) (hdle u) (fun x hx hxu => ?_)
  · obtain ⟨hxN, hxT, hxu'⟩ := hT' x hx hxu
    obtain ⟨hyN, hyT, hyu'⟩ := hT' y hy hyu
    by_cases hp : u % L < m
    · obtain ⟨t, ht, rfl⟩ := hphase x hxN hxT (hxu' ▸ hp)
      obtain ⟨t', ht', rfl⟩ := hphase y hyN hyT (hyu' ▸ hp)
      rw [s_a t ht] at hxu'
      rw [s_a t' ht'] at hyu'
      obtain ⟨h1, h2⟩ := block_eq (hrankL t ht) (hrankL t' ht') (hxu'.trans hyu'.symm)
      rw [rankOf_inj h1 h2]
    · push Not at hp
      rcases hgap x hxN hxT (hxu' ▸ hp) with ⟨t, ht, rfl⟩ | hx2 <;>
        rcases hgap y hyN hyT (hyu' ▸ hp) with ⟨t', ht', rfl⟩ | hy2
      · rw [s_b t ht] at hxu'
        rw [s_b t' ht'] at hyu'
        rw [hbinj t t' (hxu'.trans hyu'.symm) ht ht']
      · have := hf_mem y hyN hy2
        rw [hyu', ← hxu', s_b t ht, hF, Finset.mem_sdiff] at this
        exact absurd (Finset.mem_image.2 ⟨t, Finset.mem_range.2 ht, rfl⟩) this.2
      · have := hf_mem x hxN hx2
        rw [hxu', ← hyu', s_b t' ht', hF, Finset.mem_sdiff] at this
        exact absurd (Finset.mem_image.2 ⟨t', Finset.mem_range.2 ht', rfl⟩) this.2
      · rw [s_f x hx2] at hxu'
        rw [s_f y hy2] at hyu'
        have := hfinj _ _ (by rw [hcardF]; omega) (by rw [hcardF]; omega)
          (hxu'.trans hyu'.symm)
        omega
  · obtain ⟨hxN, hxT, hxu'⟩ := hT' x hx hxu
    have hu : u < T := hxu' ▸ hsN x hxN
    by_cases hp : u % L < m
    · obtain ⟨t, ht, rfl⟩ := hphase x hxN hxT (hxu' ▸ hp)
      rw [dskel u hu, ite_eq_left hp, da t ht]
    · rw [dskel u hu, ite_eq_right hp]
      have := hdle x
      omega

private theorem feasN_of_slots {n m d : ℕ} {P : List (ℕ × ℕ)} (τ : ℕ → ℕ)
    (hd : ∀ t < n, τ t < d)
    (hcap : ∀ k, ((Finset.range n).filter fun t => τ t = k).card ≤ m)
    (hprec : ∀ t t', t < n → t' < n → (t, t') ∈ P → τ t < τ t') : FeasN n m d P := by
  obtain ⟨s, hsN, hskel, hblk, hR⟩ := sched_core (L := m + n) (T := hor n m d)
    (N := tot n m d) rfl rfl rfl (deg := degF n m d) (fun j hj => by
      simp only [degF, ite_eq_left hj]) (fun t ht => by
      unfold degF
      rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]) (fun t ht => by
      unfold degF
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]) (fun x hx => by
      unfold degF
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]) τ hd hcap
  refine ⟨s, hsN, fun x y hx hy hr => ?_, hR⟩
  rcases relF_iff.1 hr with ⟨hxy, hyT⟩ | ⟨h1, h2, h3, h4, h⟩
  · rw [hskel x (by omega), hskel y hyT]
    exact hxy
  obtain ⟨t, ht, hxt⟩ : ∃ t < n, x = hor n m d + 2 * t ∨ x = hor n m d + 2 * t + 1 :=
    ⟨(x - hor n m d) / 2, by omega, by omega⟩
  obtain ⟨t', ht', hyt⟩ : ∃ t' < n, y = hor n m d + 2 * t' ∨ y = hor n m d + 2 * t' + 1 :=
    ⟨(y - hor n m d) / 2, by omega, by omega⟩
  have ex : (x - hor n m d) / 2 = t := by omega
  have ey : (y - hor n m d) / 2 = t' := by omega
  obtain ⟨ha1, ha2, ha3⟩ := hblk t ht
  obtain ⟨hb1, hb2, hb3⟩ := hblk t' ht'
  rcases h with h | ⟨he, rfl⟩
  · rw [ex, ey] at h
    have hlt := hprec t t' ht ht' h
    have : (τ t + 1) * (m + n) ≤ τ t' * (m + n) := Nat.mul_le_mul_right _ hlt
    rcases hxt with rfl | rfl <;> rcases hyt with rfl | rfl <;> omega
  · rcases hxt with rfl | rfl
    · exact ha2
    · omega

/-! ### Slots of PRECEDENCE CONSTRAINED SCHEDULING -/

private theorem slots_of_feasible {i : PrecedenceConstrainedSchedulingInstance}
    (hw : PrecedenceConstrainedScheduling.WellFormed i)
    (hf : PrecedenceConstrainedScheduling.PrecedenceConstrainedSchedulingFeasible i) :
    ∃ τ : ℕ → ℕ, (∀ t < i.1.length, τ t < cap i) ∧
      (∀ k, ((Finset.range i.1.length).filter fun t => τ t = k).card ≤ i.2.1) ∧
      ∀ t t', t < i.1.length → t' < i.1.length → (t, t') ∈ i.2.2.1 → τ t < τ t' := by
  classical
  obtain ⟨σ, hcap, hdl, hprec⟩ := compress hw.1 hf
  have hunit (t : PrecedenceConstrainedScheduling.Task i) :
      PrecedenceConstrainedScheduling.taskLength i t = 1 := hw.1 _ (List.get_mem _ t)
  refine ⟨sExt σ, fun t ht => ?_, fun k => ?_, fun t t' ht ht' h => ?_⟩
  · have := hdl ⟨t, ht⟩
    simp only [sExt, ht, ↓reduceDIte]
    omega
  · have h := hcap k
    simp only [PrecedenceConstrainedScheduling.running, hunit] at h
    rwa [card_running] at h
  · have := hprec ⟨t, ht⟩ ⟨t', ht'⟩ h
    simp only [sExt, ht, ht', ↓reduceDIte]
    omega

private theorem feasible_of_slots {i : PrecedenceConstrainedSchedulingInstance}
    (hw : PrecedenceConstrainedScheduling.WellFormed i) (τ : ℕ → ℕ)
    (hd : ∀ t < i.1.length, τ t < cap i)
    (hcap : ∀ k, ((Finset.range i.1.length).filter fun t => τ t = k).card ≤ i.2.1)
    (hprec : ∀ t t', t < i.1.length → t' < i.1.length → (t, t') ∈ i.2.2.1 → τ t < τ t') :
    PrecedenceConstrainedScheduling.PrecedenceConstrainedSchedulingFeasible i := by
  classical
  have hunit (t : PrecedenceConstrainedScheduling.Task i) :
      PrecedenceConstrainedScheduling.taskLength i t = 1 := hw.1 _ (List.get_mem _ t)
  refine ⟨fun t => τ t, fun u => ?_, fun t => ?_, fun t t' h => ?_⟩
  · simp only [PrecedenceConstrainedScheduling.running, hunit]
    have hfe : (Finset.range i.1.length).filter (fun x =>
        sExt (fun t : PrecedenceConstrainedScheduling.Task i => τ t) x = u) =
        (Finset.range i.1.length).filter (fun x => τ x = u) :=
      Finset.filter_congr fun x hx => by simp [sExt, Finset.mem_range.1 hx]
    rw [card_running, hfe]
    exact hcap u
  · rw [hunit]
    change τ t + 1 ≤ i.2.2.2
    have := hd t t.isLt
    have : cap i ≤ i.2.2.2 := min_le_left _ _
    omega
  · rw [hunit]
    exact hprec t t' t.isLt t'.isLt h

private theorem toCTS_iff {i : PrecedenceConstrainedSchedulingInstance}
    (h : i.2.1 = 0 ∨ (PrecedenceConstrainedScheduling.WellFormed i ∧ i.2.1 ≤ i.1.length)) :
    (WellFormed (toCTS i) ∧ PrecedenceFeasible (toCTS i)) ↔
      (PrecedenceConstrainedScheduling.WellFormed i ∧
        PrecedenceConstrainedScheduling.PrecedenceConstrainedSchedulingFeasible i) := by
  classical
  rcases h with h0 | ⟨hw, hm⟩
  · refine ⟨fun ⟨hwf, hf⟩ => ?_, fun ⟨hw, _⟩ => absurd hw.2.1 (by omega)⟩
    exfalso
    have hT : 0 < hor i.1.length (min i.2.1 i.1.length) (cap i) := hwf.1.1.2.2.2.2.2
    have hn : 0 < i.1.length := by
      refine Nat.pos_of_ne_zero fun hn => ?_
      simp [hor, cap, hn] at hT
    obtain ⟨τ, -, hcap, -⟩ := slots_of_feasN ((feasible_build_iff _ _ _ _).1 hf)
    have hpos : 0 < ((Finset.range i.1.length).filter fun t => τ t = τ 0).card :=
      Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, rfl⟩⟩
    have := hcap (τ 0)
    rw [h0, Nat.zero_min] at this
    omega
  · have hn : 0 < i.1.length := lt_of_lt_of_le hw.2.1 hm
    have hc : 0 < cap i := lt_min hw.2.2.2.2 hn
    have hT : 0 < hor i.1.length (min i.2.1 i.1.length) (cap i) :=
      Nat.mul_pos hc (by omega)
    have hord := hw.2.2.2.1
    have hwf : WellFormed (toCTS i) := wellFormed_build hT
      (fun t ht h => hord.irrefl (⟨t, ht⟩ : PrecedenceConstrainedScheduling.Task i) h)
      (fun a b c ha hb hc h1 h2 => hord.trans (⟨a, ha⟩ : PrecedenceConstrainedScheduling.Task i)
        ⟨b, hb⟩ ⟨c, hc⟩ h1 h2)
    rw [and_iff_right hwf, and_iff_right hw, toCTS, feasible_build_iff]
    constructor
    · intro hf
      obtain ⟨τ, hd, hcap, hprec⟩ := slots_of_feasN hf
      exact feasible_of_slots hw τ hd (fun k => (hcap k).trans (min_le_left _ _)) hprec
    · intro hf
      obtain ⟨τ, hd, hcap, hprec⟩ := slots_of_feasible hw hf
      refine feasN_of_slots τ hd (fun k => le_min (hcap k) ?_) hprec
      exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

/-! ### Polynomial time -/

section Poly

open BinaryNatGcd (lt2 le2 eq2 mod2)

variable {C : Type} [BitstringEncoding C]

private theorem polyMin {f g : C → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun c => min (f c) (g c)) :=
  (PolyRaw.ite (lt2 hf hg) hf hg).congr fun c => by
    simp only [min_def, decide_eq_true_eq]
    split_ifs <;> omega

private theorem polyDegF {n m d x : C → ℕ} (hn : PolyRaw n) (hm : PolyRaw m) (hd : PolyRaw d)
    (hx : PolyRaw x) : PolyRaw (fun c => degF (n c) (m c) (d c) (x c)) := by
  have hL := PolyRaw.natAdd hm hn
  have hT := PolyRaw.natMul hd hL
  have hT2 := PolyRaw.natAdd hT (PolyRaw.natMul (PolyRaw.const 2) hn)
  have hu := PolyRaw.natSub hx hT
  refine (PolyRaw.ite (lt2 hx hT)
    (PolyRaw.ite (lt2 (mod2 hx hL) hm) (PolyRaw.const 2) (PolyRaw.const 1))
    (PolyRaw.ite (PolyRaw.boolOp and (lt2 hx hT2)
      (eq2 (mod2 hu (PolyRaw.const 2)) (PolyRaw.const 0)))
      (PolyRaw.const 1) (PolyRaw.const 2))).congr fun c => ?_
  simp only [degF, hor]
  by_cases h1 : x c < d c * (m c + n c) <;> by_cases h2 : x c % (m c + n c) < m c <;>
    by_cases h3 : x c < d c * (m c + n c) + 2 * n c <;>
    by_cases h4 : (x c - d c * (m c + n c)) % 2 = 0 <;> simp [h1, h2, h3, h4]

private theorem polyRelF {n m d x y : C → ℕ} {P : C → List (ℕ × ℕ)} (hn : PolyRaw n)
    (hm : PolyRaw m) (hd : PolyRaw d) (hP : PolyRaw P) (hx : PolyRaw x) (hy : PolyRaw y) :
    PolyRaw (fun c => relF (n c) (m c) (d c) (P c) (x c) (y c)) := by
  have hT : PolyRaw (fun c => hor (n c) (m c) (d c)) := PolyRaw.natMul hd (PolyRaw.natAdd hm hn)
  have hT2 : PolyRaw (fun c => hor (n c) (m c) (d c) + 2 * n c) :=
    PolyRaw.natAdd hT (PolyRaw.natMul (PolyRaw.const 2) hn)
  have hu : PolyRaw (fun c => x c - hor (n c) (m c) (d c)) := PolyRaw.natSub hx hT
  have hv : PolyRaw (fun c => y c - hor (n c) (m c) (d c)) := PolyRaw.natSub hy hT
  have hq := PolyRaw.pair (PolyRaw.natDiv hu (PolyRaw.const 2))
    (PolyRaw.natDiv hv (PolyRaw.const 2))
  exact (PolyRaw.boolOp or (PolyRaw.boolOp and (lt2 hx hy) (lt2 hy hT))
    (PolyRaw.boolOp and (PolyRaw.boolOp and (PolyRaw.boolOp and (PolyRaw.boolOp and
      (le2 hT hx) (le2 hT hy)) (lt2 hx hT2)) (lt2 hy hT2))
      (PolyRaw.boolOp or (PolyRaw.decide_mem hq hP) (PolyRaw.boolOp and
        (eq2 (mod2 hu (PolyRaw.const 2)) (PolyRaw.const 0))
        (eq2 hy (PolyRaw.comp hx PolyRaw.succ)))))).congr fun _ => rfl

end Poly

private theorem polyN : PolyRaw (fun i : PrecedenceConstrainedSchedulingInstance => i.1.length) :=
  PolyRaw.comp PolyRaw.fst PolyRaw.length

private theorem polyM :
    PolyRaw (fun i : PrecedenceConstrainedSchedulingInstance => min i.2.1 i.1.length) := by
  have hrest : PolyRaw (fun i : PrecedenceConstrainedSchedulingInstance => i.2) := PolyRaw.snd
  exact polyMin (PolyRaw.comp hrest PolyRaw.fst) polyN

private theorem polyD : PolyRaw (fun i : PrecedenceConstrainedSchedulingInstance => cap i) := by
  have hrest : PolyRaw (fun i : PrecedenceConstrainedSchedulingInstance => i.2) := PolyRaw.snd
  exact (polyMin (PolyRaw.comp hrest PolyRaw.snd_snd) polyN).congr fun _ => rfl

private theorem polyP : PolyRaw (fun i : PrecedenceConstrainedSchedulingInstance => i.2.2.1) := by
  have hrest : PolyRaw (fun i : PrecedenceConstrainedSchedulingInstance => i.2) := PolyRaw.snd
  have h := PolyRaw.comp hrest PolyRaw.snd_fst
  exact h

private theorem polyHor : PolyRaw (fun i : PrecedenceConstrainedSchedulingInstance =>
    hor i.1.length (min i.2.1 i.1.length) (cap i)) :=
  PolyRaw.natMul polyD (PolyRaw.natAdd polyM polyN)

private theorem polyRange : PolyRaw (fun i : PrecedenceConstrainedSchedulingInstance =>
    List.range (tot i.1.length (min i.2.1 i.1.length) (cap i))) := by
  have htot : PolyRaw (fun i : PrecedenceConstrainedSchedulingInstance =>
      tot i.1.length (min i.2.1 i.1.length) (cap i)) :=
    PolyRaw.natAdd (PolyRaw.natAdd polyHor polyN) (PolyRaw.natMul polyD polyN)
  refine PolyRaw.range htot (3 * Polynomial.X ^ 2 + Polynomial.X) fun i => ?_
  have h1 : i.1.length ≤ (bitEncode i).length := by
    have := PolyRaw.length_le_encode_list i.1
    rw [show bitEncode i = delimit (bitEncode i.1) ++ bitEncode i.2 from rfl,
      List.length_append, length_delimit]
    omega
  have h3 : cap i ≤ i.1.length := min_le_right _ _
  have h4 : cap i * (min i.2.1 i.1.length + i.1.length) ≤
      i.1.length * (i.1.length + i.1.length) :=
    Nat.mul_le_mul h3 (Nat.add_le_add_right (min_le_right _ _) _)
  have h5 : cap i * i.1.length ≤ i.1.length * i.1.length := Nat.mul_le_mul_right _ h3
  have h6 : i.1.length * i.1.length ≤ (bitEncode i).length * (bitEncode i).length :=
    Nat.mul_le_mul h1 h1
  have h7 : tot i.1.length (min i.2.1 i.1.length) (cap i) ≤
      3 * (i.1.length * i.1.length) + i.1.length := by
    unfold tot hor
    nlinarith
  have h8 : (3 * Polynomial.X ^ 2 + Polynomial.X : Polynomial ℕ).eval (bitEncode i).length =
      3 * ((bitEncode i).length * (bitEncode i).length) + (bitEncode i).length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    ring
  rw [h8]
  omega

-- The rows of degrees and the listed pairs of the image.
private def rowsOf (i : PrecedenceConstrainedSchedulingInstance) : List (List ℕ) :=
  (List.range (tot i.1.length (min i.2.1 i.1.length) (cap i))).map
    fun x => [degF i.1.length (min i.2.1 i.1.length) (cap i) x]

private def pairsOf (i : PrecedenceConstrainedSchedulingInstance) : List (ℕ × ℕ) :=
  (List.range (tot i.1.length (min i.2.1 i.1.length) (cap i))).flatMap fun x =>
    (List.range (tot i.1.length (min i.2.1 i.1.length) (cap i))).flatMap fun y =>
      if relF i.1.length (min i.2.1 i.1.length) (cap i) i.2.2.1 x y then [(x, y)] else []

private theorem polyRows : PolyRaw rowsOf := by
  have hn := PolyRaw.comp (f := fun p : PrecedenceConstrainedSchedulingInstance × ℕ => p.1)
    (g := fun i : PrecedenceConstrainedSchedulingInstance => i.1.length) PolyRaw.fst polyN
  have hm := PolyRaw.comp (f := fun p : PrecedenceConstrainedSchedulingInstance × ℕ => p.1)
    (g := fun i : PrecedenceConstrainedSchedulingInstance => min i.2.1 i.1.length) PolyRaw.fst
    polyM
  have hd := PolyRaw.comp (f := fun p : PrecedenceConstrainedSchedulingInstance × ℕ => p.1)
    (g := fun i : PrecedenceConstrainedSchedulingInstance => cap i) PolyRaw.fst polyD
  have hx : PolyRaw (fun p : PrecedenceConstrainedSchedulingInstance × ℕ => p.2) := PolyRaw.snd
  have h := PolyRaw.listMap
    (f := fun (i : PrecedenceConstrainedSchedulingInstance) (x : ℕ) =>
      [degF i.1.length (min i.2.1 i.1.length) (cap i) x]) polyRange
    (PolyRaw.singleton (polyDegF hn hm hd hx))
  exact h

private theorem polyPairs : PolyRaw pairsOf := by
  have hI := PolyRaw.comp
    (f := fun q : (PrecedenceConstrainedSchedulingInstance × ℕ) × ℕ => q.1)
    (g := fun p : PrecedenceConstrainedSchedulingInstance × ℕ => p.1) PolyRaw.fst PolyRaw.fst
  have hn := PolyRaw.comp
    (f := fun q : (PrecedenceConstrainedSchedulingInstance × ℕ) × ℕ => q.1.1)
    (g := fun i : PrecedenceConstrainedSchedulingInstance => i.1.length) hI polyN
  have hm := PolyRaw.comp
    (f := fun q : (PrecedenceConstrainedSchedulingInstance × ℕ) × ℕ => q.1.1)
    (g := fun i : PrecedenceConstrainedSchedulingInstance => min i.2.1 i.1.length) hI polyM
  have hd := PolyRaw.comp
    (f := fun q : (PrecedenceConstrainedSchedulingInstance × ℕ) × ℕ => q.1.1)
    (g := fun i : PrecedenceConstrainedSchedulingInstance => cap i) hI polyD
  have hP := PolyRaw.comp
    (f := fun q : (PrecedenceConstrainedSchedulingInstance × ℕ) × ℕ => q.1.1)
    (g := fun i : PrecedenceConstrainedSchedulingInstance => i.2.2.1) hI polyP
  have hX := PolyRaw.comp
    (f := fun q : (PrecedenceConstrainedSchedulingInstance × ℕ) × ℕ => q.1)
    (g := fun p : PrecedenceConstrainedSchedulingInstance × ℕ => p.2) PolyRaw.fst PolyRaw.snd
  have hY : PolyRaw (fun q : (PrecedenceConstrainedSchedulingInstance × ℕ) × ℕ => q.2) :=
    PolyRaw.snd
  have hcase := PolyRaw.ite (polyRelF hn hm hd hP hX hY)
    (PolyRaw.singleton (PolyRaw.pair hX hY)) (PolyRaw.nil (β := ℕ × ℕ))
  have hR1 := PolyRaw.comp (f := fun q : PrecedenceConstrainedSchedulingInstance × ℕ => q.1)
    (g := fun i : PrecedenceConstrainedSchedulingInstance =>
      List.range (tot i.1.length (min i.2.1 i.1.length) (cap i))) PolyRaw.fst polyRange
  have hinner := PolyRaw.listFlatMap
    (h := fun q : PrecedenceConstrainedSchedulingInstance × ℕ =>
      List.range (tot q.1.1.length (min q.1.2.1 q.1.1.length) (cap q.1)))
    (f := fun q y => if relF q.1.1.length (min q.1.2.1 q.1.1.length) (cap q.1) q.1.2.2.1 q.2 y
      then [(q.2, y)] else []) hR1 hcase
  have h := PolyRaw.listFlatMap
    (h := fun i : PrecedenceConstrainedSchedulingInstance =>
      List.range (tot i.1.length (min i.2.1 i.1.length) (cap i)))
    (f := fun i x =>
      (List.range (tot i.1.length (min i.2.1 i.1.length) (cap i))).flatMap fun y =>
        if relF i.1.length (min i.2.1 i.1.length) (cap i) i.2.2.1 x y then [(x, y)] else [])
    polyRange hinner
  exact h

private theorem polyToCTS : PolyRaw toCTS :=
  (PolyRaw.pair (PolyRaw.pair (PolyRaw.const 3) (PolyRaw.pair (PolyRaw.const 1)
    (PolyRaw.pair (PolyRaw.const [3]) (PolyRaw.pair polyRows polyHor)))) polyPairs).congr
    fun _ => rfl

/-- **SAT reduces to CONCURRENT TASK SCHEDULING ON THREE PROCESSORS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Lloyd (1981); Garey and Johnson (1979), [SS9] (every degree
`1`), [SS10]. -/
public theorem satDec_polyManyOneRed_concurrentTaskSchedulingThreeProcessors :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec concurrentTaskSchedulingThreeProcessorsDec := by
  classical
  have hc : PolyCanonical PrecedenceConstrainedSchedulingInstance :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat) (polyCanonical_prod
      polyCanonical_nat (polyCanonical_prod (polyCanonical_list (polyCanonical_prod
        polyCanonical_nat polyCanonical_nat)) polyCanonical_nat))
  have hd : PolyDecodable PrecedenceConstrainedSchedulingInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat) (polyDecodable_prod
      polyDecodable_nat (polyDecodable_prod (polyDecodable_list (polyDecodable_prod
        polyDecodable_nat polyDecodable_nat)) polyDecodable_nat))
  obtain ⟨f, hf, hfx⟩ := PrecedenceConstrainedScheduling.exists_polyManyOneRed_shape
  refine ⟨fun x => bitEncode ((bitDecode (α := PrecedenceConstrainedSchedulingInstance)
      (f x)).elim (toCTS ([], 0, [], 0)) toCTS),
    hf.comp ((PolyRaw.decodeElim hc hd polyToCTS _).comp polyEncode), fun x => ?_⟩
  obtain ⟨hsat, i, hi, hshape⟩ := hfx x
  change Cslib.CookLevin.satDec x = concurrentTaskSchedulingThreeProcessorsDec
    (bitEncode ((bitDecode (α := PrecedenceConstrainedSchedulingInstance) (f x)).elim
      (toCTS ([], 0, [], 0)) toCTS))
  rw [hsat, hi, bitDecode_bitEncode, Option.elim_some]
  simp only [PrecedenceConstrainedScheduling.precedenceConstrainedSchedulingDec,
    concurrentTaskSchedulingThreeProcessorsDec, bitDecode_bitEncode]
  exact decide_eq_decide.mpr (toCTS_iff hshape).symm

end MetaMathlibExt.Complexity.NPComplete.ConcurrentTaskSchedulingThreeProcessors
