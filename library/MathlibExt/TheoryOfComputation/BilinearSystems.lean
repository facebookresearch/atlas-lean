/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BilinearGrowth
public import Mathlib.Topology.Order.LiminfLimsup

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Bilinear systems, their combinations, and their growth rate

This module proves `BilinearSystemsWanted.bilinear_systems_growth_rate`: the coefficient
description of a bilinear system on `ℝ^d`, the finiteness of its sets of combinations, the
characterizations of nonnegativity, rationality and production of the zero vector, and, in the
positive setting, the convergence of the roots `rootEntry S n` to the growth rate.

For a positive growth rate, the convergence is proved with linear patterns: a near-optimal
bracketing is cut into `d` contexts of comparable size; following a heaviest coordinate path through
them, some coordinate repeats, which yields a context whose diagonal entry grows at nearly the top
rate. Iterating that context and contracting two-leaf subtrees gives large entries for every number
of leaves.

## References

* Vuong Bui, *Growth of bilinear maps III: Decidability*, §1,
  <https://arxiv.org/abs/2201.09850v3>.
* Vuong Bui, *Growth of bilinear maps*, <https://arxiv.org/abs/2005.09540>.
-/

@[expose] public section

set_option autoImplicit false

namespace BilinearSystemsWanted

open BilinearGrowth Filter Topology

/-- The coefficient `c_{ijk}` of the bilinear operation of `S` in the standard coordinate basis:
coordinate `k` of the product of the `i`-th and `j`-th basis vectors. -/
noncomputable def coefficient {ι : Type*} [Fintype ι] [DecidableEq ι] (S : System ι)
    (i j k : ι) : ℝ :=
  S.mul (Pi.single i 1) (Pi.single j 1) k

/-- The vectors obtained by evaluating the bracketings of exactly `n` copies of the starting
vector of `S`. -/
def combinations {ι : Type*} [Fintype ι] (S : System ι) (n : ℕ) : Set (ι → ℝ) :=
  {v | ∃ t : BinaryTree Unit, t.numLeaves = n ∧ S.eval t = v}

/-- Every coefficient of the operation of `S` and every entry of its starting vector is a
rational number. -/
def RationalData {ι : Type*} [Fintype ι] [DecidableEq ι] (S : System ι) : Prop :=
  (∀ i j k, ∃ q : ℚ, coefficient S i j k = (q : ℝ)) ∧ (∀ k, ∃ q : ℚ, S.seed k = (q : ℝ))

/-! ### Contexts: bracketings with one marked leaf -/

/-- A bracketing with one marked leaf (the hole). -/
private inductive Ctx where
  | hole : Ctx
  | left : Ctx → BinaryTree Unit → Ctx
  | right : BinaryTree Unit → Ctx → Ctx

/-- Put a bracketing into the hole of a context. -/
private def cplug : Ctx → BinaryTree Unit → BinaryTree Unit
  | .hole, t => t
  | .left c r, t => .node () (cplug c t) r
  | .right l c, t => .node () l (cplug c t)

/-- Put a context into the hole of a context. -/
private def ccomp : Ctx → Ctx → Ctx
  | .hole, c' => c'
  | .left c r, c' => .left (ccomp c c') r
  | .right l c, c' => .right l (ccomp c c')

/-- The number of internal nodes of a context. -/
private def cnodes : Ctx → ℕ
  | .hole => 0
  | .left c r => cnodes c + r.numNodes + 1
  | .right l c => l.numNodes + cnodes c + 1

/-- The consecutive composition `cs a ∘ cs (a + 1) ∘ ⋯ ∘ cs (a + m - 1)`. -/
private def seg (cs : ℕ → Ctx) : ℕ → ℕ → Ctx
  | _, 0 => .hole
  | a, m + 1 => ccomp (cs a) (seg cs (a + 1) m)

/-- The `q`-fold composition of a context with itself. -/
private def cpow (c : Ctx) : ℕ → Ctx
  | 0 => .hole
  | q + 1 => ccomp c (cpow c q)

private theorem cplug_ccomp (c c' : Ctx) (t : BinaryTree Unit) :
    cplug (ccomp c c') t = cplug c (cplug c' t) := by
  induction c with
  | hole => rfl
  | left c r ih => simp [ccomp, cplug, ih]
  | right l c ih => simp [ccomp, cplug, ih]

private theorem ccomp_assoc (c c' c'' : Ctx) :
    ccomp (ccomp c c') c'' = ccomp c (ccomp c' c'') := by
  induction c with
  | hole => rfl
  | left c r ih => simp [ccomp, ih]
  | right l c ih => simp [ccomp, ih]

private theorem numNodes_cplug (c : Ctx) (t : BinaryTree Unit) :
    (cplug c t).numNodes = cnodes c + t.numNodes := by
  induction c with
  | hole => simp [cplug, cnodes]
  | left c r ih => simp only [cplug, cnodes, BinaryTree.numNodes, ih]; omega
  | right l c ih => simp only [cplug, cnodes, BinaryTree.numNodes, ih]; omega

private theorem cnodes_ccomp (c c' : Ctx) : cnodes (ccomp c c') = cnodes c + cnodes c' := by
  induction c with
  | hole => simp [ccomp, cnodes]
  | left c r ih => simp only [ccomp, cnodes, ih]; omega
  | right l c ih => simp only [ccomp, cnodes, ih]; omega

private theorem seg_add (cs : ℕ → Ctx) (m n : ℕ) :
    ∀ a, seg cs a (m + n) = ccomp (seg cs a m) (seg cs (a + m) n) := by
  induction m with
  | zero => intro a; simp [seg, ccomp]
  | succ m ih =>
    intro a
    rw [Nat.succ_add, seg, ih, seg, ccomp_assoc, show a + 1 + m = a + (m + 1) by omega]

private theorem seg_shift (cs : ℕ → Ctx) (m : ℕ) :
    ∀ a, seg cs (a + 1) m = seg (fun s => cs (s + 1)) a m := by
  induction m with
  | zero => intro a; rfl
  | succ m ih => intro a; simp only [seg, ih]

private theorem cnodes_seg_ge (cs : ℕ → Ctx) (a m : ℕ) (hm : 0 < m) :
    cnodes (cs a) ≤ cnodes (seg cs a m) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hm
  rw [zero_add, seg, cnodes_ccomp]
  omega

private theorem cnodes_cpow (c : Ctx) (q : ℕ) : cnodes (cpow c q) = q * cnodes c := by
  induction q with
  | zero => simp [cpow, cnodes]
  | succ q ih => rw [cpow, cnodes_ccomp, ih]; ring

/-- Every bracketing contains a subtree whose size is in a prescribed window. -/
private theorem exists_subtree (t : BinaryTree Unit) (m : ℕ) (hm : m ≤ t.numNodes) :
    ∃ c u, t = cplug c u ∧ m ≤ u.numNodes ∧ u.numNodes ≤ 2 * m + 1 := by
  induction t with
  | nil => exact ⟨.hole, .nil, rfl, hm, by simp⟩
  | node v l r hl hr =>
    by_cases h : (BinaryTree.node v l r).numNodes ≤ 2 * m + 1
    · exact ⟨.hole, _, rfl, hm, h⟩
    · simp only [BinaryTree.numNodes] at h
      cases v
      by_cases hlm : m ≤ l.numNodes
      · obtain ⟨c, u, rfl, hu⟩ := hl hlm
        exact ⟨.left c r, u, rfl, hu⟩
      · obtain ⟨c, u, rfl, hu⟩ := hr (by omega)
        exact ⟨.right l c, u, rfl, hu⟩

/-- A bracketing with `n` internal nodes splits into a context and a subtree such that, for each
part, its number `m` of internal nodes plus one is at least a quarter of `n + 1`, i.e.
`4 * (m + 1) ≥ n + 1`. -/
private theorem exists_split (t : BinaryTree Unit) :
    ∃ c u, t = cplug c u ∧ t.numNodes + 1 ≤ 4 * (cnodes c + 1) ∧
      t.numNodes + 1 ≤ 4 * (u.numNodes + 1) := by
  obtain ⟨c, u, rfl, h1, h2⟩ := exists_subtree t (t.numNodes / 4) (Nat.div_le_self _ _)
  refine ⟨c, u, rfl, ?_, ?_⟩ <;> rw [numNodes_cplug] at h1 h2 ⊢ <;> omega

/-- A bracketing splits into `j` consecutive contexts of comparable size and a subtree. -/
private theorem exists_decomp (j : ℕ) :
    ∀ t : BinaryTree Unit, ∃ (cs : ℕ → Ctx) (u : BinaryTree Unit),
      t = cplug (seg cs 0 j) u ∧ (∀ s < j, t.numNodes + 1 ≤ 4 ^ j * (cnodes (cs s) + 1)) ∧
      t.numNodes + 1 ≤ 4 ^ j * (u.numNodes + 1) := by
  induction j with
  | zero => intro t; exact ⟨fun _ => .hole, t, rfl, fun s hs => absurd hs (by omega), by simp⟩
  | succ j ih =>
    intro t
    obtain ⟨c, u₁, rfl, hc, hu₁⟩ := exists_split t
    obtain ⟨cs, u, rfl, hcs, hu⟩ := ih u₁
    refine ⟨fun s => if s = 0 then c else cs (s - 1), u, ?_, ?_, ?_⟩
    · rw [seg, seg_shift, cplug_ccomp]
      simp
    · intro s hs
      have h4 : 4 ≤ 4 ^ (j + 1) := by
        calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rcases s with _ | s
      · simp only [↓reduceIte]
        exact hc.trans (Nat.mul_le_mul_right _ h4)
      · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        calc _ ≤ 4 * ((cplug (seg cs 0 j) u).numNodes + 1) := hu₁
          _ ≤ 4 * (4 ^ j * (cnodes (cs s) + 1)) := Nat.mul_le_mul_left _ (hcs s (by omega))
          _ = _ := by ring
    · calc _ ≤ 4 * ((cplug (seg cs 0 j) u).numNodes + 1) := hu₁
        _ ≤ 4 * (4 ^ j * (u.numNodes + 1)) := Nat.mul_le_mul_left _ hu
        _ = _ := by ring

/-- Every bracketing with an internal node contains a two-leaf subtree. -/
private theorem exists_cherry (t : BinaryTree Unit) (ht : t ≠ .nil) :
    ∃ c, t = cplug c (.node () .nil .nil) := by
  induction t with
  | nil => exact absurd rfl ht
  | node v l r hl hr =>
    cases v
    by_cases hl0 : l = .nil
    · by_cases hr0 : r = .nil
      · subst hl0 hr0
        exact ⟨.hole, rfl⟩
      · obtain ⟨c, rfl⟩ := hr hr0
        exact ⟨.right l c, rfl⟩
    · obtain ⟨c, rfl⟩ := hl hl0
      exact ⟨.left c r, rfl⟩

/-! ### Linear maps of contexts and their entries -/

section Entries

variable {ι : Type*} [DecidableEq ι]

/-- The entry in row `k` and column `j` of a linear map on coordinate space. -/
private noncomputable def ent (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (k j : ι) : ℝ :=
  A (Pi.single j 1) k

private theorem apply_eq_sum [Fintype ι] (A : (ι → ℝ) →L[ℝ] (ι → ℝ)) (v : ι → ℝ) (k : ι) :
    A v k = ∑ j, ent A k j * v j := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  simp only [map_sum, Finset.sum_apply, ent]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show Pi.single j (v j) = v j • (Pi.single j 1 : ι → ℝ) by
    rw [← Pi.single_smul', smul_eq_mul, mul_one], map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem exists_apply_le [Fintype ι] [Nonempty ι] (A : (ι → ℝ) →L[ℝ] (ι → ℝ))
    (v : ι → ℝ) (k : ι) :
    ∃ j, A v k ≤ (Fintype.card ι : ℝ) * (ent A k j * v j) := by
  obtain ⟨j, hj⟩ := Finite.exists_max (fun j => ent A k j * v j)
  refine ⟨j, ?_⟩
  rw [apply_eq_sum]
  calc ∑ j', ent A k j' * v j' ≤ ∑ _j' : ι, ent A k j * v j :=
        Finset.sum_le_sum fun j' _ => hj j'
    _ = _ := by simp

private theorem ent_nonneg {A : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hA : ∀ v, 0 ≤ v → 0 ≤ A v)
    (k j : ι) : 0 ≤ ent A k j :=
  hA _ (Pi.single_nonneg.2 zero_le_one) k

private theorem ent_mul_le [Finite ι] {A : (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hA : ∀ v, 0 ≤ v → 0 ≤ A v) {v : ι → ℝ} (hv : 0 ≤ v) (k j : ι) : ent A k j * v j ≤ A v k := by
  have := Fintype.ofFinite ι
  rw [apply_eq_sum]
  exact Finset.single_le_sum (f := fun j => ent A k j * v j)
    (fun j' _ => mul_nonneg (ent_nonneg hA k j') (hv j')) (Finset.mem_univ j)

private theorem ent_comp_ge [Finite ι] {A B : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hA : ∀ v, 0 ≤ v → 0 ≤ A v)
    (hB : ∀ v, 0 ≤ v → 0 ≤ B v) (i k j : ι) :
    ent A i k * ent B k j ≤ ent (A.comp B) i j :=
  ent_mul_le hA (hB _ (Pi.single_nonneg.2 zero_le_one)) i k

end Entries

section Contexts

variable {ι : Type*} [Fintype ι]

/-- The linear map obtained by evaluating a context with a variable vector at its hole. -/
private noncomputable def ceval (S : System ι) : Ctx → (ι → ℝ) →L[ℝ] (ι → ℝ)
  | .hole => ContinuousLinearMap.id ℝ _
  | .left c r => (S.mul.flip (S.eval r)).comp (ceval S c)
  | .right l c => (S.mul (S.eval l)).comp (ceval S c)

variable (S : System ι)

private theorem eval_cplug (c : Ctx) (t : BinaryTree Unit) :
    S.eval (cplug c t) = ceval S c (S.eval t) := by
  induction c with
  | hole => rfl
  | left c r ih => simp [cplug, ceval, System.eval, ih]
  | right l c ih => simp [cplug, ceval, System.eval, ih]

private theorem ceval_ccomp (c c' : Ctx) (v : ι → ℝ) :
    ceval S (ccomp c c') v = ceval S c (ceval S c' v) := by
  induction c with
  | hole => rfl
  | left c r ih => simp [ccomp, ceval, ih]
  | right l c ih => simp [ccomp, ceval, ih]

private theorem ceval_nonneg (hS : S.IsNonnegative) (c : Ctx) :
    ∀ v, 0 ≤ v → 0 ≤ ceval S c v := by
  induction c with
  | hole => exact fun v hv => hv
  | left c r ih =>
    intro v hv
    simpa [ceval] using hS.2 _ _ (ih v hv) (S.eval_nonneg hS r)
  | right l c ih =>
    intro v hv
    simpa [ceval] using hS.2 _ _ (S.eval_nonneg hS l) (ih v hv)

private theorem ceval_mono (hS : S.IsNonnegative) (c : Ctx) {v w : ι → ℝ} (h : v ≤ w) :
    ceval S c v ≤ ceval S c w := by
  have := ceval_nonneg S hS c (w - v) (sub_nonneg.2 h)
  rwa [map_sub, sub_nonneg] at this

/-- For a nonnegative system, following a heaviest coordinate through consecutive contexts loses at
most a factor of the dimension at each step. -/
private theorem chain [DecidableEq ι] [Nonempty ι] (hS : S.IsNonnegative) (cs : ℕ → Ctx)
    (v : ι → ℝ) (m : ℕ) :
    ∀ (a : ℕ) (i : ι), ∃ k : ℕ → ι, k a = i ∧
      ceval S (seg cs a m) v i ≤ (Fintype.card ι : ℝ) ^ m *
        ((∏ t ∈ Finset.range m, ent (ceval S (cs (a + t))) (k (a + t)) (k (a + t + 1))) *
          v (k (a + m))) := by
  induction m with
  | zero => intro a i; exact ⟨fun _ => i, rfl, by simp [seg, ceval]⟩
  | succ m ih =>
    intro a i
    obtain ⟨j, hj⟩ := exists_apply_le (ceval S (cs a)) (ceval S (seg cs (a + 1) m) v) i
    obtain ⟨k, hk, hkle⟩ := ih (a + 1) j
    refine ⟨Function.update k a i, Function.update_self _ _ _, ?_⟩
    have hupd : ∀ s, a < s → Function.update k a i s = k s :=
      fun s hs => Function.update_of_ne (by omega) _ _
    have hprod : (∏ t ∈ Finset.range (m + 1), ent (ceval S (cs (a + t)))
        (Function.update k a i (a + t)) (Function.update k a i (a + t + 1))) =
        (∏ t ∈ Finset.range m, ent (ceval S (cs (a + 1 + t))) (k (a + 1 + t))
          (k (a + 1 + t + 1))) * ent (ceval S (cs a)) i j := by
      rw [Finset.prod_range_succ']
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        rw [hupd _ (by omega), hupd _ (by omega), show a + (t + 1) = a + 1 + t by omega]
      · rw [add_zero, Function.update_self, hupd _ (by omega), hk]
    rw [hprod, hupd _ (by omega), show a + (m + 1) = a + 1 + m by omega, seg, ceval_ccomp]
    have h0 : 0 ≤ ent (ceval S (cs a)) i j := ent_nonneg (ceval_nonneg S hS _) i j
    calc _ ≤ (Fintype.card ι : ℝ) * (ent (ceval S (cs a)) i j *
          ceval S (seg cs (a + 1) m) v j) := hj
      _ ≤ (Fintype.card ι : ℝ) * (ent (ceval S (cs a)) i j * ((Fintype.card ι : ℝ) ^ m *
          ((∏ t ∈ Finset.range m, ent (ceval S (cs (a + 1 + t))) (k (a + 1 + t))
            (k (a + 1 + t + 1))) * v (k (a + 1 + m))))) := by
        gcongr
      _ = _ := by ring

/-- For a nonnegative system, a product of entries along a coordinate path is at most the entry of
the composition. -/
private theorem prod_le_ent [DecidableEq ι] (hS : S.IsNonnegative) (cs : ℕ → Ctx) (k : ℕ → ι)
    (m : ℕ) :
    ∀ a, ∏ t ∈ Finset.range m, ent (ceval S (cs (a + t))) (k (a + t)) (k (a + t + 1)) ≤
      ent (ceval S (seg cs a m)) (k a) (k (a + m)) := by
  induction m with
  | zero => intro a; simp [seg, ceval, ent]
  | succ m ih =>
    intro a
    rw [Finset.prod_range_succ', add_zero]
    have h1 := ih (a + 1)
    have h0 : 0 ≤ ent (ceval S (cs a)) (k a) (k (a + 1)) :=
      ent_nonneg (ceval_nonneg S hS _) _ _
    have h2 : (∏ t ∈ Finset.range m, ent (ceval S (cs (a + (t + 1)))) (k (a + (t + 1)))
        (k (a + (t + 1) + 1))) = ∏ t ∈ Finset.range m, ent (ceval S (cs (a + 1 + t)))
          (k (a + 1 + t)) (k (a + 1 + t + 1)) :=
      Finset.prod_congr rfl fun t _ => by rw [show a + (t + 1) = a + 1 + t by omega]
    rw [h2]
    calc _ ≤ ent (ceval S (seg cs (a + 1) m)) (k (a + 1)) (k (a + 1 + m)) *
          ent (ceval S (cs a)) (k a) (k (a + 1)) := by gcongr
      _ = ent (ceval S (cs a)) (k a) (k (a + 1)) *
          ent (ceval S (seg cs (a + 1) m)) (k (a + 1)) (k (a + 1 + m)) := mul_comm _ _
      _ ≤ ent ((ceval S (cs a)).comp (ceval S (seg cs (a + 1) m))) (k a) (k (a + 1 + m)) :=
        ent_comp_ge (ceval_nonneg S hS _) (ceval_nonneg S hS _) _ _ _
      _ = _ := by
        rw [show a + 1 + m = a + (m + 1) by omega]
        simp only [ent, seg, ceval_ccomp, ContinuousLinearMap.comp_apply]

private theorem pow_mul_le_ceval_cpow [DecidableEq ι] (hS : S.IsNonnegative) (c : Ctx) (k : ι)
    {v : ι → ℝ} (hv : 0 ≤ v) (q : ℕ) : ent (ceval S c) k k ^ q * v k ≤ ceval S (cpow c q) v k := by
  induction q with
  | zero => simp [cpow, ceval]
  | succ q ih =>
    rw [cpow, ceval_ccomp, pow_succ', mul_assoc]
    calc _ ≤ ent (ceval S c) k k * ceval S (cpow c q) v k :=
          mul_le_mul_of_nonneg_left ih (ent_nonneg (ceval_nonneg S hS c) k k)
      _ ≤ _ := ent_mul_le (ceval_nonneg S hS c) (ceval_nonneg S hS _ v hv) k k

end Contexts

/-! ### Growth estimates -/

section Growth

variable {ι : Type*} [Fintype ι] [Nonempty ι] (S : System ι)

private theorem eval_le_largestEntry (t : BinaryTree Unit) (i : ι) :
    S.eval t i ≤ S.largestEntry t.numNodes :=
  Finset.le_max' _ _ (S.mem_entries_iff.mpr ⟨t, t.numLeaves_eq_numNodes_succ, i, rfl⟩)

private theorem exists_eval_eq_largestEntry (n : ℕ) :
    ∃ t : BinaryTree Unit, t.numNodes = n ∧ ∃ i, S.eval t i = S.largestEntry n := by
  obtain ⟨t, ht, i, hi⟩ := S.mem_entries_iff.mp
    (show S.largestEntry n ∈ S.entries n from Finset.max'_mem _ _)
  exact ⟨t, by rw [BinaryTree.numLeaves_eq_numNodes_succ] at ht; omega, i, hi⟩

private theorem rootEntry_nonneg (hS : S.IsNonnegative) (n : ℕ) : 0 ≤ S.rootEntry n :=
  Real.rpow_nonneg (S.largestEntry_nonneg hS n) _

private theorem bddAbove_rootEntry (hS : S.IsNonnegative) : BddAbove (Set.range S.rootEntry) := by
  obtain ⟨b, hb⟩ := S.exists_rootEntry_bound
  exact ⟨b, by rintro _ ⟨n, rfl⟩; exact hb n⟩

/-- For a nonnegative system with strictly positive seed, contracting a two-leaf subtree loses at
most a constant factor. -/
private theorem largestEntry_succ_le (hS : S.IsNonnegative) {σ : ℝ} (hσ : 0 < σ)
    (hσs : ∀ i, σ ≤ S.seed i) (n : ℕ) :
    S.largestEntry (n + 1) ≤ max 1 (‖S.mul S.seed S.seed‖ / σ) * S.largestEntry n := by
  obtain ⟨t, ht, i, hi⟩ := exists_eval_eq_largestEntry S (n + 1)
  have hne : t ≠ .nil := by rintro rfl; simp at ht
  obtain ⟨c, rfl⟩ := exists_cherry t hne
  set μ := ‖S.mul S.seed S.seed‖ / σ with hμdef
  have hμ : 0 ≤ μ := by positivity
  have hle : S.mul S.seed S.seed ≤ μ • S.seed := fun j => by
    have h1 : S.mul S.seed S.seed j ≤ ‖S.mul S.seed S.seed‖ :=
      (Real.le_norm_self _).trans (norm_le_pi_norm (S.mul S.seed S.seed) j)
    have h2 : ‖S.mul S.seed S.seed‖ = μ * σ := by rw [hμdef, div_mul_cancel₀ _ hσ.ne']
    rw [Pi.smul_apply, smul_eq_mul]
    nlinarith [hσs j]
  have hn : (cplug c .nil).numNodes = n := by
    rw [numNodes_cplug] at ht ⊢
    simp only [BinaryTree.numNodes] at ht ⊢
    omega
  rw [← hi, eval_cplug]
  calc ceval S c (S.mul S.seed S.seed) i ≤ ceval S c (μ • S.seed) i := ceval_mono S hS c hle i
    _ = μ * S.eval (cplug c .nil) i := by rw [map_smul, eval_cplug]; rfl
    _ ≤ μ * S.largestEntry n := by
      rw [← hn]; exact mul_le_mul_of_nonneg_left (eval_le_largestEntry S _ i) hμ
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (S.largestEntry_nonneg hS n)

private theorem largestEntry_add_le (hS : S.IsNonnegative) {σ : ℝ} (hσ : 0 < σ)
    (hσs : ∀ i, σ ≤ S.seed i) (n δ : ℕ) :
    S.largestEntry (n + δ) ≤ max 1 (‖S.mul S.seed S.seed‖ / σ) ^ δ * S.largestEntry n := by
  induction δ with
  | zero => simp
  | succ δ ih =>
    rw [← add_assoc, pow_succ, mul_comm (_ ^ δ), mul_assoc]
    exact (largestEntry_succ_le S hS hσ hσs _).trans
      (mul_le_mul_of_nonneg_left ih (zero_le_one.trans (le_max_left _ _)))

/-- For a nonnegative system with strictly positive seed, a context with at least one internal node
and a large diagonal entry gives large entries for every number of leaves. -/
private theorem exists_const_mul_pow_le [DecidableEq ι] (hS : S.IsNonnegative) {σ : ℝ} (hσ : 0 < σ)
    (hσs : ∀ i, σ ≤ S.seed i) (c : Ctx) (hc : 1 ≤ cnodes c) (k : ι) {ρ : ℝ} (hρ : 0 < ρ)
    (hD : ρ ^ cnodes c ≤ ent (ceval S c) k k) :
    ∃ c₁ > 0, ∀ M : ℕ, c₁ * ρ ^ (M + 1) ≤ S.largestEntry M := by
  set n₂ := cnodes c
  set μ := max 1 (‖S.mul S.seed S.seed‖ / σ)
  have hμ : 1 ≤ μ := le_max_left _ _
  have hμ0 : 0 < μ ^ n₂ := pow_pos (zero_lt_one.trans_le hμ) _
  have hmin : 0 < min 1 (ρ ^ n₂) := lt_min zero_lt_one (pow_pos hρ _)
  refine ⟨σ * min 1 (ρ ^ n₂) / (μ ^ n₂ * ρ), by positivity, fun M => ?_⟩
  set q := M / n₂ + 1
  have hq1 : M < n₂ * q := Nat.lt_mul_div_succ M (by omega)
  have hq2 : n₂ * q ≤ M + n₂ := by
    have := Nat.div_mul_le_self M n₂
    simp only [q, mul_add, mul_one]
    rw [mul_comm]
    omega
  obtain ⟨δ, hδ⟩ := Nat.exists_eq_add_of_le hq1.le
  have hδn : δ ≤ n₂ := by omega
  have hbig : σ * ρ ^ (n₂ * q) ≤ S.largestEntry (M + δ) := by
    have hnodes : (cplug (cpow c q) .nil).numNodes = M + δ := by
      rw [numNodes_cplug, cnodes_cpow, BinaryTree.numNodes, add_zero, ← hδ, mul_comm]
    rw [← hnodes]
    refine le_trans ?_ (eval_le_largestEntry S _ k)
    rw [eval_cplug]
    calc σ * ρ ^ (n₂ * q) = (ρ ^ n₂) ^ q * σ := by rw [← pow_mul]; ring
      _ ≤ ent (ceval S c) k k ^ q * S.seed k :=
        mul_le_mul (pow_le_pow_left₀ (pow_nonneg hρ.le _) hD q) (hσs k) hσ.le
          (pow_nonneg (ent_nonneg (ceval_nonneg S hS c) k k) q)
      _ ≤ _ := pow_mul_le_ceval_cpow S hS c k hS.1 q
  have hsmall : S.largestEntry (M + δ) ≤ μ ^ n₂ * S.largestEntry M :=
    (largestEntry_add_le S hS hσ hσs M δ).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hμ hδn) (S.largestEntry_nonneg hS M))
  have hpow : min 1 (ρ ^ n₂) * ρ ^ M ≤ ρ ^ (n₂ * q) := by
    rcases le_or_gt 1 ρ with h | h
    · calc _ ≤ 1 * ρ ^ M := by gcongr; exact min_le_left _ _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ h hq1.le
    · calc _ ≤ ρ ^ n₂ * ρ ^ M := by gcongr; exact min_le_right _ _
        _ = ρ ^ (M + n₂) := by rw [← pow_add, add_comm]
        _ ≤ _ := pow_le_pow_of_le_one hρ.le h.le hq2
  have key : μ ^ n₂ * (σ * min 1 (ρ ^ n₂) / (μ ^ n₂ * ρ) * ρ ^ (M + 1)) =
      σ * (min 1 (ρ ^ n₂) * ρ ^ M) := by
    field_simp
    ring
  refine le_of_mul_le_mul_left ?_ hμ0
  rw [key]
  calc _ ≤ σ * ρ ^ (n₂ * q) := by gcongr
    _ ≤ _ := hbig.trans hsmall

private theorem eventually_lt_rootEntry {c₁ ρ r : ℝ} (hc₁ : 0 < c₁) (hρ : 0 < ρ)
    (h : ∀ M : ℕ, c₁ * ρ ^ (M + 1) ≤ S.largestEntry M) (hr : r < ρ) :
    ∀ᶠ M in atTop, r < S.rootEntry M := by
  have h1 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun M : ℕ => c₁ ^ ((M + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
    have := (Real.continuousAt_const_rpow hc₁.ne' (b := 0)).tendsto.comp h1
    rwa [Real.rpow_zero] at this
  filter_upwards [h2.eventually (Ioi_mem_nhds ((div_lt_one hρ).2 hr))] with M hM
  have hM' : r < c₁ ^ ((M + 1 : ℕ) : ℝ)⁻¹ * ρ := (div_lt_iff₀ hρ).1 hM
  refine hM'.trans_le ?_
  unfold System.rootEntry
  calc c₁ ^ ((M + 1 : ℕ) : ℝ)⁻¹ * ρ = (c₁ * ρ ^ (M + 1)) ^ ((M + 1 : ℕ) : ℝ)⁻¹ := by
        rw [Real.mul_rpow hc₁.le (by positivity), Real.pow_rpow_inv_natCast hρ.le (by omega)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) (h M) (by positivity)

/-- In the positive setting, for each `0 ≤ r < growthRate` there is a nonempty context, of size
`m` say, with a diagonal entry greater than `r ^ m`. -/
private theorem exists_pattern [DecidableEq ι] (hS : S.IsPositive) {σ : ℝ} (hσ : 0 < σ)
    (hσs : ∀ i, σ ≤ S.seed i) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < S.growthRate) :
    ∃ (c : Ctx) (k : ι) (ρ : ℝ), r < ρ ∧ 1 ≤ cnodes c ∧ ρ ^ cnodes c ≤ ent (ceval S c) k k := by
  have hN := hS.1
  set R := S.growthRate with hRdef
  set d := Fintype.card ι with hd
  have hd0 : 0 < d := Fintype.card_pos
  have hbdd := bddAbove_rootEntry S hN
  set ρ := (r + R) / 2 with hρdef
  have hρr : r < ρ := by linarith
  have hρR : ρ < R := by linarith
  have hρ : 0 < ρ := by linarith
  have hR : 0 < R := by linarith
  set Γ : ℕ := 2 * 4 ^ d with hΓ
  -- choose the perturbation `ε`
  have hlim : Tendsto (fun ε : ℝ => ((R - ε) / (R + ε)) ^ Γ * (R + ε)) (𝓝 0) (𝓝 R) := by
    have h : Tendsto (fun ε : ℝ => ((R - ε) / (R + ε)) ^ Γ * (R + ε)) (𝓝 0)
        (𝓝 (((R - 0) / (R + 0)) ^ Γ * (R + 0))) :=
      (((tendsto_const_nhds.sub tendsto_id).div (tendsto_const_nhds.add tendsto_id)
        (by simp only [add_zero]; exact hR.ne')).pow Γ).mul
        (tendsto_const_nhds.add tendsto_id)
    simpa [div_self hR.ne'] using h
  obtain ⟨ε, ⟨hεf, hεR⟩, hε0⟩ : ∃ ε : ℝ,
      (ρ < ((R - ε) / (R + ε)) ^ Γ * (R + ε) ∧ ε < R) ∧ ε ∈ Set.Ioi 0 := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ρ < ((R - ε) / (R + ε)) ^ Γ * (R + ε) ∧ ε < R :=
      (hlim.eventually (Ioi_mem_nhds hρR)).and (Iio_mem_nhds hR)
    exact ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have hε : 0 < ε := hε0
  set x := R - ε with hxdef
  set y := R + ε with hydef
  have hx : 0 < x := by linarith
  have hy : 0 < y := by linarith
  set θ := x / y with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := (div_le_one hy).2 (by linarith)
  have hθx : x = θ * y := by rw [hθdef, div_mul_cancel₀ _ hy.ne']
  set w := θ ^ Γ * y with hwdef
  have hw : ρ < w := hεf
  -- an upper bound on all largest entries
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ n, S.largestEntry n ≤ K * y ^ (n + 1) := by
    have hev : ∀ᶠ n in atTop, S.rootEntry n < y :=
      eventually_lt_of_limsup_lt (f := atTop) (u := S.rootEntry) (show S.growthRate < y by linarith)
        hbdd.isBoundedUnder_of_range
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
    have hsum0 : 0 ≤ ∑ n ∈ Finset.range N₀, S.largestEntry n / y ^ (n + 1) :=
      Finset.sum_nonneg fun n _ => div_nonneg (S.largestEntry_nonneg hN n) (by positivity)
    refine ⟨1 + ∑ n ∈ Finset.range N₀, S.largestEntry n / y ^ (n + 1), by linarith, fun n => ?_⟩
    rcases lt_or_ge n N₀ with hn | hn
    · have h1 : S.largestEntry n / y ^ (n + 1) ≤
          ∑ n ∈ Finset.range N₀, S.largestEntry n / y ^ (n + 1) :=
        Finset.single_le_sum (f := fun n => S.largestEntry n / y ^ (n + 1))
          (fun m _ => div_nonneg (S.largestEntry_nonneg hN m) (by positivity))
          (Finset.mem_range.2 hn)
      have h2 : S.largestEntry n = S.largestEntry n / y ^ (n + 1) * y ^ (n + 1) := by
        rw [div_mul_cancel₀ _ (by positivity)]
      rw [h2]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · have h1 := hN₀ n hn
      have h2 : S.largestEntry n < y ^ (n + 1) := by
        unfold System.rootEntry at h1
        have := (Real.rpow_inv_lt_iff_of_pos (S.largestEntry_nonneg hN n) hy.le
          (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).1 h1
        rwa [Real.rpow_natCast] at this
      have : 0 ≤ y ^ (n + 1) := by positivity
      nlinarith
  set A : ℝ := (d : ℝ) ^ d * K ^ 2 * y with hAdef
  have hA : 0 < A := by positivity
  have ha : 0 < σ / A := by positivity
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ m ≥ m₀, (ρ / w) ^ m ≤ σ / A := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hρ.le (by linarith))
      ((div_lt_one (by linarith)).2 hw)
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (this.eventually (Iio_mem_nhds ha))
    exact ⟨m₀, fun m hm => (hm₀ m hm).le⟩
  -- a near-optimal bracketing
  have hfreq : ∃ᶠ n in atTop, x < S.rootEntry n :=
    frequently_lt_of_lt_limsup (isCoboundedUnder_le_of_le atTop (rootEntry_nonneg S hN))
      (by linarith : x < R)
  obtain ⟨N, hxN, hNbig⟩ :=
    (hfreq.and_eventually (eventually_ge_atTop (4 ^ d * (m₀ + 2)))).exists
  have hGN : x ^ (N + 1) < S.largestEntry N := by
    unfold System.rootEntry at hxN
    have := (Real.lt_rpow_inv_iff_of_pos hx.le (S.largestEntry_nonneg hN N)
      (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))).1 hxN
    rwa [Real.rpow_natCast] at this
  obtain ⟨T, hT, i, hi⟩ := exists_eval_eq_largestEntry S N
  obtain ⟨cs, u, hTu, hcs, -⟩ := exists_decomp d T
  simp only [hT] at hcs
  obtain ⟨k, hk0, hchain⟩ := chain S hN cs (S.eval u) d 0 i
  simp only [zero_add] at hchain
  obtain ⟨p, q, hpq, hkpq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (d + 1) => k j) (by simp [hd])
  obtain ⟨a, b, hab, hbd, hkab⟩ : ∃ a b : ℕ, a < b ∧ b ≤ d ∧ k a = k b := by
    rcases lt_or_gt_of_ne (fun h => hpq (Fin.ext h)) with h | h
    · exact ⟨p, q, h, Nat.lt_succ_iff.1 q.2, hkpq⟩
    · exact ⟨q, p, h, Nat.lt_succ_iff.1 p.2, hkpq.symm⟩
  set X := seg cs 0 a with hX
  set Y := seg cs a (b - a) with hY
  set Z := seg cs b (d - b) with hZ
  have hsplit : seg cs 0 d = ccomp X (ccomp Y Z) := by
    have h1 : seg cs 0 d = ccomp (seg cs 0 a) (seg cs a (d - a)) := by
      have := seg_add cs a (d - a) 0
      rwa [zero_add, Nat.add_sub_cancel' (by omega : a ≤ d)] at this
    have h2 : seg cs a (d - a) = ccomp (seg cs a (b - a)) (seg cs b (d - b)) := by
      have := seg_add cs (b - a) (d - b) a
      rwa [Nat.add_sub_cancel' hab.le, show b - a + (d - b) = d - a by omega] at this
    rw [h1, h2]
  set F : ℕ → ℝ := fun t => ent (ceval S (cs t)) (k t) (k (t + 1)) with hF
  have hFnn : ∀ t, 0 ≤ F t := fun t => ent_nonneg (ceval_nonneg S hN _) _ _
  have hprod : ∏ t ∈ Finset.range d, F t = (∏ t ∈ Finset.range a, F t) *
      ((∏ t ∈ Finset.range (b - a), F (a + t)) * ∏ t ∈ Finset.range (d - b), F (b + t)) := by
    have e : d = a + ((b - a) + (d - b)) := by omega
    conv_lhs => rw [e]
    rw [Finset.prod_range_add, Finset.prod_range_add]
    congr 2
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← add_assoc, Nat.add_sub_cancel' hab.le]
  have hP1 : ∏ t ∈ Finset.range a, F t ≤ ent (ceval S X) i (k a) := by
    have := prod_le_ent S hN cs k a 0
    simp only [zero_add, hk0] at this
    exact this
  have hP2 : ∏ t ∈ Finset.range (b - a), F (a + t) ≤ ent (ceval S Y) (k a) (k a) := by
    have := prod_le_ent S hN cs k (b - a) a
    rwa [Nat.add_sub_cancel' hab.le, ← hkab] at this
  have hP3 : ∏ t ∈ Finset.range (d - b), F (b + t) ≤ ent (ceval S Z) (k b) (k d) := by
    have := prod_le_ent S hN cs k (d - b) b
    rwa [Nat.add_sub_cancel' hbd] at this
  have hu0 : 0 ≤ S.eval u := S.eval_nonneg hN u
  have htail : ent (ceval S Z) (k b) (k d) * S.eval u (k d) ≤ ceval S Z (S.eval u) (k b) :=
    ent_mul_le (ceval_nonneg S hN Z) hu0 _ _
  have hXb : ent (ceval S X) i (k a) * σ ≤ S.largestEntry (cnodes X) := by
    calc _ ≤ ent (ceval S X) i (k a) * S.seed (k a) :=
          mul_le_mul_of_nonneg_left (hσs _) (ent_nonneg (ceval_nonneg S hN X) _ _)
      _ ≤ ceval S X S.seed i := ent_mul_le (ceval_nonneg S hN X) hN.1 _ _
      _ = S.eval (cplug X .nil) i := by rw [eval_cplug]; rfl
      _ ≤ _ := by
        have := eval_le_largestEntry S (cplug X .nil) i
        rwa [numNodes_cplug, BinaryTree.numNodes, add_zero] at this
  have hZb : ceval S Z (S.eval u) (k b) ≤ S.largestEntry (cnodes Z + u.numNodes) := by
    rw [← eval_cplug, ← numNodes_cplug]
    exact eval_le_largestEntry S _ _
  set n₂ := cnodes Y with hn₂
  set P := cnodes X with hPdef
  set Q := cnodes Z + u.numNodes with hQdef
  have hNsum : N = P + n₂ + Q := by
    rw [← hT, hTu, numNodes_cplug, hsplit, cnodes_ccomp, cnodes_ccomp]
    omega
  -- size of the middle context
  have hn₂a : cnodes (cs a) ≤ n₂ := cnodes_seg_ge cs a (b - a) (by omega)
  have hca := hcs a (by omega)
  have h4 : 0 < 4 ^ d := by positivity
  have hn₂big : m₀ + 2 ≤ n₂ := by
    have : 4 ^ d * (m₀ + 2) < 4 ^ d * (n₂ + 1) := by
      calc 4 ^ d * (m₀ + 2) < N + 1 := by omega
        _ ≤ 4 ^ d * (cnodes (cs a) + 1) := hca
        _ ≤ 4 ^ d * (n₂ + 1) := Nat.mul_le_mul_left _ (by omega)
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  have hNΓ : N + 1 ≤ Γ * n₂ := by
    calc N + 1 ≤ 4 ^ d * (cnodes (cs a) + 1) := hca
      _ ≤ 4 ^ d * (2 * n₂) := Nat.mul_le_mul_left _ (by omega)
      _ = Γ * n₂ := by rw [hΓ]; ring
  -- the main estimate
  set D := ent (ceval S Y) (k a) (k a) with hDdef
  have hD0 : 0 ≤ D := ent_nonneg (ceval_nonneg S hN Y) _ _
  have hentX0 : 0 ≤ ent (ceval S X) i (k a) := ent_nonneg (ceval_nonneg S hN X) _ _
  have hZ0 : 0 ≤ ceval S Z (S.eval u) (k b) := ceval_nonneg S hN Z _ hu0 _
  have hGle : S.largestEntry N ≤ (d : ℝ) ^ d *
      (ent (ceval S X) i (k a) * (D * ceval S Z (S.eval u) (k b))) := by
    rw [← hi, hTu, eval_cplug, hsplit, ceval_ccomp, ceval_ccomp]
    have hc := hchain
    rw [hsplit, ceval_ccomp, ceval_ccomp, hprod] at hc
    refine hc.trans ?_
    have hdd : (0 : ℝ) ≤ (d : ℝ) ^ d := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hdd
    have hp1 : 0 ≤ ∏ t ∈ Finset.range a, F t := Finset.prod_nonneg fun t _ => hFnn t
    have hp2 : 0 ≤ ∏ t ∈ Finset.range (b - a), F (a + t) := Finset.prod_nonneg fun t _ => hFnn _
    have hp3 : 0 ≤ ∏ t ∈ Finset.range (d - b), F (b + t) := Finset.prod_nonneg fun t _ => hFnn _
    have hu1 : 0 ≤ S.eval u (k d) := hu0 _
    calc (∏ t ∈ Finset.range a, F t) * ((∏ t ∈ Finset.range (b - a), F (a + t)) *
          ∏ t ∈ Finset.range (d - b), F (b + t)) * S.eval u (k d) =
        (∏ t ∈ Finset.range a, F t) * ((∏ t ∈ Finset.range (b - a), F (a + t)) *
          ((∏ t ∈ Finset.range (d - b), F (b + t)) * S.eval u (k d))) := by ring
      _ ≤ ent (ceval S X) i (k a) * (D * (ent (ceval S Z) (k b) (k d) * S.eval u (k d))) :=
        mul_le_mul hP1 (mul_le_mul hP2 (mul_le_mul_of_nonneg_right hP3 hu1)
          (mul_nonneg hp3 hu1) hD0) (mul_nonneg hp2 (mul_nonneg hp3 hu1)) hentX0
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail hD0) hentX0
  have hXK : S.largestEntry P ≤ K * y ^ (P + 1) := hK P
  have hZK : S.largestEntry Q ≤ K * y ^ (Q + 1) := hK Q
  have hmain : σ * x ^ (N + 1) ≤ (d : ℝ) ^ d * K ^ 2 * D * y ^ (P + Q + 2) := by
    have hdd : (0 : ℝ) ≤ (d : ℝ) ^ d := by positivity
    calc σ * x ^ (N + 1) ≤ σ * S.largestEntry N := by gcongr
      _ ≤ σ * ((d : ℝ) ^ d * (ent (ceval S X) i (k a) * (D * ceval S Z (S.eval u) (k b)))) := by
        gcongr
      _ = (d : ℝ) ^ d * ((ent (ceval S X) i (k a) * σ) * (D * ceval S Z (S.eval u) (k b))) := by
        ring
      _ ≤ (d : ℝ) ^ d * ((K * y ^ (P + 1)) * (D * (K * y ^ (Q + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hXb.trans hXK)
          (mul_le_mul_of_nonneg_left (hZb.trans hZK) hD0) (mul_nonneg hD0 hZ0) (by positivity)) hdd
      _ = _ := by ring
  -- rewrite in terms of `θ` and cancel the common power of `y`
  have hθN : σ * (θ ^ (N + 1) * y ^ n₂) ≤ A * D := by
    have hexp : N + 1 = (P + Q + 1) + n₂ := by omega
    have hpos : 0 < y ^ (P + Q + 1) := by positivity
    refine le_of_mul_le_mul_right ?_ hpos
    calc σ * (θ ^ (N + 1) * y ^ n₂) * y ^ (P + Q + 1) = σ * x ^ (N + 1) := by
          rw [hθx, mul_pow, hexp, pow_add y]; ring
      _ ≤ _ := hmain
      _ = A * D * y ^ (P + Q + 1) := by rw [hAdef]; ring
  have hwn : σ * w ^ n₂ ≤ A * D := by
    refine le_trans ?_ hθN
    rw [hwdef, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hθ0 hθ1 hNΓ) (by positivity)) hσ.le
  refine ⟨Y, k a, ρ, hρr, by omega, ?_⟩
  have hw0 : 0 < w := by linarith
  calc ρ ^ n₂ = (ρ / w) ^ n₂ * w ^ n₂ := by rw [← mul_pow, div_mul_cancel₀ _ hw0.ne']
    _ ≤ σ / A * w ^ n₂ := by gcongr; exact hm₀ n₂ (by omega)
    _ ≤ D := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hA]
      linarith

private theorem tendsto_rootEntry (hS : S.IsPositive) :
    Tendsto S.rootEntry atTop (𝓝 S.growthRate) := by
  classical
  have hN := hS.1
  have hbdd := bddAbove_rootEntry S hN
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min S.seed
  have hσ : 0 < S.seed i₀ := hS.2 i₀
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr =>
    eventually_lt_of_limsup_lt hr hbdd.isBoundedUnder_of_range⟩
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact Eventually.of_forall fun n => hr0.trans_le (rootEntry_nonneg S hN n)
  · obtain ⟨c, k, ρ, hrρ, hc, hD⟩ := exists_pattern S hS hσ hi₀ hr0 hr
    have hρ : 0 < ρ := by linarith
    obtain ⟨c₁, hc₁, h⟩ := exists_const_mul_pow_le S hN hσ hi₀ c hc k hρ hD
    exact eventually_lt_rootEntry S hc₁ hρ h hrρ

end Growth

/-! ### The coefficient description -/

private theorem mul_apply_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (S : System ι)
    (x y : ι → ℝ) (k : ι) :
    S.mul x y k = ∑ i, ∑ j, coefficient S i j k * x i * y j := by
  rw [apply_eq_sum (S.mul x)]
  have h : ∀ j, ent (S.mul x) k j = ∑ i, coefficient S i j k * x i := fun j => by
    change S.mul.flip (Pi.single j 1) x k = _
    rw [apply_eq_sum]
    rfl
  simp_rw [h, Finset.sum_mul]
  exact Finset.sum_comm

/-- **Bilinear systems, their combinations, and their growth rate.** For a bilinear system `S`
on `ℝ^d` with `d > 0`, the operation is the coefficient sum
`(x · y)_k = ∑_{i,j} c_{ijk} x_i y_j`. For every `n`, the combinations of `n + 1` copies of the
starting vector form a finite nonempty set, every bracketing with `n + 1` leaves has `n`
internal nodes, and `largestEntry S n` is the greatest of their entries. The operation preserves
nonnegativity, with a nonnegative starting vector, exactly when all coefficients and the
starting vector are nonnegative. The data are rational exactly when there are rational
coefficients and a rational starting vector representing them. `S` can produce the zero vector
exactly when some combination of a positive number of starting vectors is zero. In the
nonnegative setting the roots `rootEntry S n` are bounded above and the growth rate is
nonnegative; in the positive setting the roots converge to the growth rate.

Source: Vuong Bui, "Growth of bilinear maps III: Decidability", Theoretical Computer Science
1056 (2025), article 115515, doi:10.1016/j.tcs.2025.115515; arXiv:2201.09850v3, Section 1,
https://arxiv.org/abs/2201.09850v3. -/
public theorem bilinear_systems_growth_rate {d : ℕ} [NeZero d] (S : System (Fin d)) :
    (∀ (x y : Fin d → ℝ) (k : Fin d),
      S.mul x y k = ∑ i : Fin d, ∑ j : Fin d, coefficient S i j k * x i * y j) ∧
    (∀ n : ℕ,
      (combinations S (n + 1)).Finite ∧ (combinations S (n + 1)).Nonempty ∧
      (∀ t : BinaryTree Unit, t.numLeaves = n + 1 → t.numNodes = n) ∧
      IsGreatest (↑(S.entries n) : Set ℝ) (S.largestEntry n)) ∧
    (S.IsNonnegative ↔ (∀ i j k, 0 ≤ coefficient S i j k) ∧ ∀ k, 0 ≤ S.seed k) ∧
    (RationalData S ↔
      ∃ (c : Fin d → Fin d → Fin d → ℚ) (s : Fin d → ℚ),
        (∀ i j k, coefficient S i j k = (c i j k : ℝ)) ∧ (∀ k, S.seed k = (s k : ℝ))) ∧
    (S.CanProduceZero ↔ ∃ n : ℕ, 0 < n ∧ (0 : Fin d → ℝ) ∈ combinations S n) ∧
    (S.IsNonnegative →
      BddAbove (Set.range S.rootEntry) ∧ 0 ≤ S.growthRate ∧
      (S.IsPositive → Filter.Tendsto S.rootEntry Filter.atTop (nhds S.growthRate))) := by
  refine ⟨mul_apply_eq_sum S, fun n => ⟨?_, ?_, ?_, ?_⟩, ⟨fun hS => ⟨fun i j k => ?_,
    fun k => hS.1 k⟩, fun ⟨h1, h2⟩ => ⟨fun k => h2 k, fun x y hx hy k => ?_⟩⟩,
    ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨c, s, hc, hs⟩ => ⟨fun i j k => ⟨c i j k, hc i j k⟩,
    fun k => ⟨s k, hs k⟩⟩⟩, ⟨fun ⟨t, ht⟩ => ⟨t.numLeaves, t.numLeaves_pos, t, rfl, ht⟩,
    fun ⟨_, _, t, _, ht⟩ => ⟨t, ht⟩⟩, fun hS => ⟨bddAbove_rootEntry S hS, ?_,
    tendsto_rootEntry S⟩⟩
  · refine ((BinaryTree.treesOfNumNodesEq n).finite_toSet.image S.eval).subset ?_
    rintro v ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    rw [Finset.mem_coe, BinaryTree.mem_treesOfNumNodesEq]
    rw [BinaryTree.numLeaves_eq_numNodes_succ] at ht
    omega
  · obtain ⟨t, ht, -⟩ := S.mem_entries_iff.mp
      (show S.largestEntry n ∈ S.entries n from Finset.max'_mem _ _)
    exact ⟨_, t, ht, rfl⟩
  · intro t ht
    rw [BinaryTree.numLeaves_eq_numNodes_succ] at ht
    omega
  · exact ⟨Finset.max'_mem _ _, fun a ha => Finset.le_max' _ _ ha⟩
  · exact hS.2 _ _ (Pi.single_nonneg.2 zero_le_one) (Pi.single_nonneg.2 zero_le_one) k
  · rw [mul_apply_eq_sum]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (h1 i j k) (hx i)) (hy j)
  · choose c hc using h1
    choose s hs using h2
    exact ⟨c, s, hc, hs⟩
  · exact le_limsup_of_frequently_le (Frequently.of_forall fun n => rootEntry_nonneg S hS n)
      (bddAbove_rootEntry S hS).isBoundedUnder_of_range

end BilinearSystemsWanted
