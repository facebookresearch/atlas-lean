/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.SeparationQuotient.Basic

/-!
# Local identities in connected topological groups (Kourovka Notebook Problem 2.48)

A word that takes only the value `1` near the identity of a connected topological group may still
take other values on the whole group. The proposition `localIdentityIsGlobal` denies this, and
`localIdentityIsGlobal_refuted` refutes it. The stronger statement
`exists_pathConnectedSpace_pow_four_eq_one_nhds_one` gives a path-connected Hausdorff topological
group in which the word `x ^ 4` is trivial on a neighbourhood of `1` but not everywhere.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 2.48 (V. P. Platonov; question of N. Aronszajn) (not read;
unverified). UnsolvedMath record UM-00700121 (`KOU-2.48`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

A word `f` in `k` variables is an element of `FreeGroup (Fin k)`, evaluated by `FreeGroup.lift`.
Topological groups are Hausdorff, which weakens the refuted claim.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocalIdentityConnectedGroupKourovka2Problem48Wanted

/-- **Kourovka Problem 2.48 (local identities in connected topological groups).** The proposition
that whenever $G$ is a connected Hausdorff topological group, $f$ is a word in $k$ variables (an
element of the free group of rank $k$), and there is a neighbourhood $U$ of $1$ in $G$ with
$f(u_1, \dots, u_k) = 1$ for all $u_1, \dots, u_k \in U$, then $f(g_1, \dots, g_k) = 1$ for all
$g_1, \dots, g_k \in G$.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 2.48 (V. P. Platonov; question of N. Aronszajn) (not read;
unverified). -/
def localIdentityIsGlobal : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [ConnectedSpace G] (k : ℕ) (f : FreeGroup (Fin k)),
    (∃ U ∈ nhds (1 : G), ∀ u : Fin k → G, (∀ i, u i ∈ U) → FreeGroup.lift u f = 1) →
      ∀ g : Fin k → G, FreeGroup.lift g f = 1

open Finsupp (single single_add single_zero mapDomain mapDomain_add mapDomain_comp mapDomain_id
  mapDomain_single)
open MeasureTheory Set

/-! ### Products of commuting pairs of involutions -/

private theorem prod_pairs_eq_one {K I : Type*} [Group K] (a : I → K) (i₀ : I)
    (hsq : ∀ i, a i * a i = 1) (n : ℕ) : ∀ L : List (I × I), L.length = n →
      (L.map fun p ↦ a p.1 * a p.2).Pairwise Commute → (∀ p ∈ L, Commute (a p.1) (a p.2)) →
      (∀ i, i ≠ i₀ →
        (L.map fun p ↦ (single p.1 (1 : ZMod 2) + single p.2 1 : I →₀ ZMod 2)).sum i = 0) →
      (L.map fun p ↦ a p.1 * a p.2).prod = 1 := by
  classical
  have two (i j : I) : (single i (1 : ZMod 2) j) + single i 1 j = 0 := CharTwo.add_self_eq_zero _
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hc hp hs
  match L with
  | [] => simp
  | (r, s) :: L =>
    -- If `r` is not the neutral index, another pair contains `r`: merge the two pairs.
    have key (r s : I) (hr : r ≠ i₀) (hrs : r ≠ s)
        (hc : (((r, s) :: L).map fun p ↦ a p.1 * a p.2).Pairwise Commute)
        (hp : ∀ p ∈ (r, s) :: L, Commute (a p.1) (a p.2))
        (hs : ∀ i, i ≠ i₀ → (((r, s) :: L).map fun p ↦
          (single p.1 (1 : ZMod 2) + single p.2 1 : I →₀ ZMod 2)).sum i = 0) :
        (((r, s) :: L).map fun p ↦ a p.1 * a p.2).prod = 1 := by
      have hex : ∃ p ∈ L, p.1 = r ∨ p.2 = r := by
        by_contra! hcon
        have h0 (L' : List (I × I)) (hL' : ∀ p ∈ L', p.1 ≠ r ∧ p.2 ≠ r) :
            (L'.map fun p ↦ (single p.1 (1 : ZMod 2) + single p.2 1 : I →₀ ZMod 2)).sum r = 0 := by
          induction L' with
          | nil => simp
          | cons q L' ihL =>
            have hq := hL' q (by simp)
            simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
            rw [ihL fun p hp ↦ hL' p (by simp [hp])]
            simp [hq.1, hq.2]
        have h1 := hs r hr
        simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, h0 L hcon] at h1
        simp [hrs.symm] at h1
      obtain ⟨p, hpL, hpr⟩ := hex
      obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hpL
      have hperm : ((r, s) :: (L₁ ++ p :: L₂)).Perm ((r, s) :: p :: (L₁ ++ L₂)) :=
        List.Perm.cons _ List.perm_middle
      have hc' := (hperm.map fun p ↦ a p.1 * a p.2).pairwise hc fun h ↦ h.symm
      rw [List.Perm.prod_eq' (hperm.map _) hc]
      obtain ⟨t, ht, ht', hrt⟩ : ∃ t, a p.1 * a p.2 = a r * a t ∧
          (single p.1 (1 : ZMod 2) + single p.2 1 : I →₀ ZMod 2) = single r 1 + single t 1 ∧
          Commute (a r) (a t) := by
        have h := hp p (by simp)
        rcases hpr with rfl | rfl
        · exact ⟨p.2, rfl, rfl, h⟩
        · exact ⟨p.1, h, add_comm _ _, h.symm⟩
      have crs : a r * a s = a s * a r := hp (r, s) (by simp)
      simp only [List.map_cons, List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hc'
      obtain ⟨⟨c1, c2⟩, c3, c4⟩ := hc'
      have m1 : a r * a s * (a p.1 * a p.2) = a s * a t := by
        rw [ht, crs, mul_assoc, ← mul_assoc (a r), hsq, one_mul]
      have m2 : a p.1 * a p.2 * (a r * a s) = a t * a s := by
        rw [ht, hrt.eq, mul_assoc, ← mul_assoc (a r), hsq, one_mul]
      have := ih ((s, t) :: (L₁ ++ L₂)).length (by rw [← hn]; simp) ((s, t) :: (L₁ ++ L₂)) rfl
        (by
          simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun x hx ↦ ?_, c4⟩
          rw [← m1]
          exact (c2 x hx).mul_left (c3 x hx))
        (by
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · change a s * a t = a t * a s
            rw [← m1, ← m2]
            exact c1
          · refine hp q ?_
            simp only [List.mem_append, List.mem_cons] at hq ⊢
            tauto)
        (by
          intro i hi
          have h2 := hs i hi
          rw [(hperm.map fun p ↦
            (single p.1 (1 : ZMod 2) + single p.2 1 : I →₀ ZMod 2)).sum_eq] at h2
          simp only [List.map_cons, List.sum_cons, ht'] at h2 ⊢
          simp only [Finsupp.add_apply] at h2 ⊢
          linear_combination h2 - two r i)
      simp only [List.map_cons, List.prod_cons] at this ⊢
      rw [← mul_assoc, m1]
      exact this
    by_cases hrs : r = s
    · subst hrs
      simp only [List.map_cons, List.prod_cons, hsq, one_mul]
      refine ih L.length (by rw [← hn]; simp) L rfl (List.pairwise_cons.1 hc).2
        (fun p h ↦ hp p (by simp [h])) fun i hi ↦ ?_
      have := hs i hi
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply] at this
      rw [two, zero_add] at this
      exact this
    · by_cases hr : r = i₀
      · have crs : a r * a s = a s * a r := hp (r, s) (by simp)
        have := key s r (fun h ↦ hrs (hr.trans h.symm)) (Ne.symm hrs)
          (by simpa only [List.map_cons, crs] using hc)
          (by
            intro p h
            rcases List.mem_cons.1 h with rfl | h
            · exact crs.symm
            · exact hp p (by simp [h]))
          (by
            intro i hi
            have := hs i hi
            simp only [List.map_cons, List.sum_cons] at this ⊢
            rwa [add_comm (single s _)])
        simpa only [List.map_cons, crs] using this
      · exact key r s hr hrs hc hp hs

/-! ### Functions to `ZMod 2` and the size of their supports -/

private abbrev Vec : Type := ℝ → ZMod 2

private theorem zmod_add_self (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x

private theorem vec_add_self (m : Vec) : m + m = 0 := funext fun _ ↦ zmod_add_self _

private noncomputable def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

private instance instIsProbabilityMeasureUnitMeasure : IsProbabilityMeasure unitMeasure :=
  ⟨by simp [unitMeasure]⟩

-- The outer Lebesgue measure of the part of the support in `[0, 1]`.
private noncomputable def size (q : Vec) : ℝ := unitMeasure.real (Function.support q)

private theorem size_nonneg (q : Vec) : 0 ≤ size q := measureReal_nonneg

private theorem size_mono {p q : Vec} (h : ∀ ω, q ω = 0 → p ω = 0) : size p ≤ size q :=
  measureReal_mono fun _ hω h' ↦ hω (h _ h')

private theorem size_le_add {p q r : Vec} (h : ∀ ω, q ω = 0 → r ω = 0 → p ω = 0) :
    size p ≤ size q + size r := by
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [mem_union, Function.mem_support, not_or, not_not] at hc
  exact hω (h ω hc.1 hc.2)

private theorem size_add_le (p q : Vec) : size (p + q) ≤ size p + size q :=
  size_le_add fun ω h h' ↦ by simp [h, h']

private theorem size_zero : size 0 = 0 := by simp [size]

private theorem size_one : size 1 = 1 := by simp [size, Function.support_one]

-- The indicator function of `[0, size q - 1 / 2)`.
private noncomputable def threshold (q : Vec) : Vec :=
  fun ω ↦ if 0 ≤ ω ∧ ω + 1 / 2 < size q then 1 else 0

private theorem threshold_eq_zero {q : Vec} (h : size q ≤ 1 / 2) : threshold q = 0 :=
  funext fun _ ↦ ite_eq_right fun h' ↦ by linarith [h'.1, h'.2]

private theorem threshold_zero : threshold 0 = 0 :=
  threshold_eq_zero (by rw [size_zero]; norm_num)

private theorem size_threshold_one : size (threshold 1) = 1 / 2 := by
  have h : Function.support (threshold 1) = Ico 0 (1 / 2) := by
    ext ω
    simp only [Function.mem_support, threshold, size_one, mem_Ico]
    by_cases h : 0 ≤ ω ∧ ω + 1 / 2 < 1
    · rw [ite_eq_left h]
      exact iff_of_true one_ne_zero ⟨h.1, by linarith [h.2]⟩
    · rw [ite_eq_right h]
      exact iff_of_false (by simp) fun h' ↦ h ⟨h'.1, by linarith [h'.2]⟩
  rw [size, h, measureReal_def, unitMeasure, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.2 (show Ico (0 : ℝ) (1 / 2) ⊆ Icc 0 1 from
      fun ω h ↦ ⟨h.1, by linarith [h.2]⟩)]
  simp

private theorem size_threshold_add_le (p q : Vec) :
    size (threshold p + threshold q) ≤ size (p + q) := by
  wlog h : size p ≤ size q generalizing p q
  · rw [add_comm (threshold p), add_comm p]
    exact this q p (le_of_not_ge h)
  have h1 : size q ≤ size (p + q) + size p := size_le_add fun ω a b ↦ by
    simpa only [Pi.add_apply, b, zero_add] using a
  have h2 (a b : ℝ) (h : a ≤ b) : unitMeasure.real (Ico a b) ≤ b - a := by
    have : unitMeasure.real (Ico a b) ≤ volume.real (Ico a b) :=
      ENNReal.toReal_mono (by simp) (Measure.restrict_apply_le _ _)
    simpa [h] using this
  refine (measureReal_mono (s₂ := Ico (size p - 1 / 2) (size q - 1 / 2)) fun ω hω ↦ ?_).trans
    ((h2 _ _ (by linarith)).trans (by linarith))
  replace hω : threshold p ω + threshold q ω ≠ 0 := hω
  by_cases hp : 0 ≤ ω ∧ ω + 1 / 2 < size p
  · have a : threshold p ω = 1 := ite_eq_left hp
    have b : threshold q ω = 1 := ite_eq_left ⟨hp.1, hp.2.trans_le h⟩
    exact absurd (by rw [a, b, zmod_add_self]) hω
  · have a : threshold p ω = 0 := ite_eq_right hp
    by_cases hq : 0 ≤ ω ∧ ω + 1 / 2 < size q
    · have := not_and.1 hp hq.1
      constructor <;> linarith [hq.2]
    · have b : threshold q ω = 0 := ite_eq_right hq
      exact absurd (by rw [a, b, add_zero]) hω

/-! ### Permutations at one point of the real line -/

-- For `r ≠ s`, exactly one of `o r s` and `o s r` is `1`.
private def Tournament : Type := {o : Vec → Vec → ZMod 2 // ∀ r s, r ≠ s → o r s + o s r = 1}

private theorem nonempty_tournament : Nonempty Tournament := by
  classical
  let _ : LinearOrder Vec := linearOrderOfSTO WellOrderingRel
  refine ⟨⟨fun r s ↦ if r < s then 1 else 0, fun r s h ↦ ?_⟩⟩
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, h.not_gt]

-- The set permuted at each point of the real line.
private abbrev Point : Type := Tournament × (Vec →₀ ZMod 2) × ZMod 2

-- The central correction in `genAt`; it is additive in the finitely supported function.
private noncomputable def crossing (ω : ℝ) (o : Tournament) (q : Vec) : (Vec →₀ ZMod 2) →+ ZMod 2 :=
  Finsupp.liftAddHom fun r ↦ AddMonoidHom.mulRight (threshold (r + q) ω * o.1 r q)

private theorem crossing_single (ω : ℝ) (o : Tournament) (q r : Vec) (x : ZMod 2) :
    crossing ω o q (single r x) = x * (threshold (r + q) ω * o.1 r q) := by
  simp [crossing]

-- A central permutation.
private def cenAt (x : ZMod 2) : Equiv.Perm Point where
  toFun y := (y.1, y.2.1, y.2.2 + x)
  invFun y := (y.1, y.2.1, y.2.2 + x)
  left_inv y := by ext <;> simp [add_assoc, zmod_add_self]
  right_inv y := by ext <;> simp [add_assoc, zmod_add_self]

-- The generator attached to `q`; `genAt ω 1 q` is an involution.
private noncomputable def genAt (ω : ℝ) (x : ZMod 2) (q : Vec) : Equiv.Perm Point :=
  Function.Involutive.toPerm
    (fun y ↦ (y.1, y.2.1 + single q x, y.2.2 + x * crossing ω y.1 q y.2.1)) (by
      rintro ⟨o, b, z⟩
      have h : single q x + single q x = (0 : Vec →₀ ZMod 2) := by
        rw [← single_add, zmod_add_self, single_zero]
      simp only [add_assoc, h, add_zero, map_add, crossing_single, vec_add_self,
        congrFun threshold_zero ω, Pi.zero_apply, zero_mul, mul_zero, zmod_add_self])

-- The translation by `q`, which permutes the generators.
private noncomputable def translateAt (q : Vec) : Equiv.Perm Point :=
  Function.Involutive.toPerm
    (fun y ↦ (⟨fun r s ↦ y.1.1 (r + q) (s + q), fun r s h ↦ y.1.2 _ _ (by simpa using h)⟩,
      y.2.1.mapDomain (· + q), y.2.2)) (by
      rintro ⟨o, b, z⟩
      have h : ((· + q) ∘ (· + q) : Vec → Vec) = id := by
        ext1 x
        simp [add_assoc, vec_add_self]
      refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ rfl)
      · funext r s
        change o.1 (r + q + q) (s + q + q) = o.1 r s
        rw [add_assoc, add_assoc, vec_add_self, add_zero, add_zero]
      · change (b.mapDomain (· + q)).mapDomain (· + q) = b
        rw [← mapDomain_comp, h, mapDomain_id])

private theorem cenAt_apply (x : ZMod 2) (y : Point) : cenAt x y = (y.1, y.2.1, y.2.2 + x) := rfl

private theorem genAt_apply (ω : ℝ) (x : ZMod 2) (q : Vec) (y : Point) :
    genAt ω x q y = (y.1, y.2.1 + single q x, y.2.2 + x * crossing ω y.1 q y.2.1) := rfl

private theorem cenAt_zero : cenAt 0 = 1 := by ext1 y; simp [cenAt_apply]

private theorem genAt_zero (ω : ℝ) (q : Vec) : genAt ω 0 q = 1 := by ext1 y; simp [genAt_apply]

private theorem genAt_mul (ω : ℝ) (x x' : ZMod 2) (q : Vec) :
    genAt ω x q * genAt ω x' q = genAt ω (x + x') q := by
  ext1 y
  simp only [Equiv.Perm.mul_apply, genAt_apply, map_add, crossing_single, vec_add_self,
    congrFun threshold_zero ω, Pi.zero_apply, single_add]
  ext <;> simp [add_mul, add_comm, add_left_comm]

private theorem genAt_comm (ω : ℝ) (x x' : ZMod 2) (q q' : Vec) :
    genAt ω x q * genAt ω x' q' =
      cenAt (x * x' * threshold (q + q') ω) * (genAt ω x' q' * genAt ω x q) := by
  ext1 y
  simp only [Equiv.Perm.mul_apply, cenAt_apply, genAt_apply, map_add, crossing_single]
  refine Prod.ext rfl (Prod.ext (add_right_comm _ _ _) ?_)
  simp only
  by_cases h : q = q'
  · subst h
    simp only [vec_add_self, congrFun threshold_zero ω, Pi.zero_apply]
    ring
  · have h2 : y.1.1 q q' = 1 + y.1.1 q' q := by
      linear_combination y.1.2 q q' h - zmod_add_self (y.1.1 q' q)
    rw [h2, add_comm q' q]
    linear_combination -zmod_add_self (x * x' * threshold (q + q') ω)

private theorem translateAt_mul (q q' : Vec) :
    translateAt q * translateAt q' = translateAt (q + q') := by
  ext1 y
  refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ rfl)
  · funext r s
    change y.1.1 (r + q + q') (s + q + q') = y.1.1 (r + (q + q')) (s + (q + q'))
    rw [add_assoc, add_assoc]
  · change (y.2.1.mapDomain _).mapDomain _ = y.2.1.mapDomain _
    rw [← mapDomain_comp]
    congr 1
    funext r
    simp only [Function.comp]
    abel

private theorem translateAt_mul_genAt (ω : ℝ) (x : ZMod 2) (p q : Vec) :
    translateAt q * genAt ω x p = genAt ω x (p + q) * translateAt q := by
  ext1 y
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change (y.2.1 + single p x).mapDomain (· + q) = y.2.1.mapDomain _ + single (p + q) x
    rw [mapDomain_add, mapDomain_single]
  · change y.2.2 + x * crossing ω y.1 p y.2.1 =
      y.2.2 + x * crossing ω (translateAt q y).1 (p + q) (y.2.1.mapDomain (· + q))
    congr 2
    generalize y.2.1 = b
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, mapDomain_add, map_add, hf, hg]
    | single r z =>
      have h1 : r + q + (p + q) = r + p := by rw [add_add_add_comm, vec_add_self, add_zero]
      have h2 (r : Vec) : r + q + q = r := by rw [add_assoc, vec_add_self, add_zero]
      have h3 : (translateAt q y).1.1 (r + q) (p + q) = y.1.1 r p := by
        change y.1.1 (r + q + q) (p + q + q) = _
        rw [h2, h2]
      rw [mapDomain_single, crossing_single, crossing_single, h1, h3]

/-! ### The ambient group, its generators and their relations -/

-- Families of permutations indexed by the real line.
private abbrev Amb : Type := ℝ → Equiv.Perm Point

private def cen (S : Vec) : Amb := fun ω ↦ cenAt (S ω)

-- The index `none` stands for the identity.
private noncomputable def gen (c : Vec) (i : Option Vec) : Amb :=
  fun ω ↦ i.elim 1 (genAt ω (c ω))

private noncomputable def translate (q : Vec) : Amb := fun _ ↦ translateAt q

-- The commutator form of the generators, see `gen_comm`.
private noncomputable def form : Option Vec → Option Vec → Vec
  | some p, some q => threshold (p + q)
  | _, _ => 0

private theorem form_none (i : Option Vec) : form i none = 0 := by cases i <;> rfl

private theorem form_comm (i j : Option Vec) : form i j = form j i := by
  cases i <;> cases j <;> simp [form, add_comm]

private theorem cen_add (S S' : Vec) : cen (S + S') = cen S * cen S' := by
  ext1 ω; ext1 y
  simp only [Pi.mul_apply, Equiv.Perm.mul_apply, cen, cenAt_apply, Pi.add_apply]
  rw [add_assoc, add_comm (S ω)]

private theorem cen_zero : cen 0 = 1 := funext fun _ ↦ cenAt_zero

private theorem cen_mul_self (S : Vec) : cen S * cen S = 1 := by
  rw [← cen_add, vec_add_self, cen_zero]

private theorem cen_comm_cen (S S' : Vec) : Commute (cen S) (cen S') := by
  rw [Commute, SemiconjBy, ← cen_add, ← cen_add, add_comm]

private theorem cen_comm_gen (S c : Vec) (i : Option Vec) : Commute (cen S) (gen c i) := by
  cases i with
  | none => exact Commute.one_right _
  | some q =>
    ext1 ω; ext1 y
    exact Prod.ext rfl (Prod.ext rfl (add_right_comm _ _ _))

private theorem cen_comm_translate (S q : Vec) : Commute (cen S) (translate q) := rfl

private theorem gen_zero (i : Option Vec) : gen 0 i = 1 := by
  cases i with
  | none => rfl
  | some q => exact funext fun ω ↦ genAt_zero ω q

private theorem gen_add (c d : Vec) (i : Option Vec) : gen c i * gen d i = gen (c + d) i := by
  cases i with
  | none => exact one_mul 1
  | some q => exact funext fun ω ↦ genAt_mul ω _ _ q

private theorem gen_mul_self (c : Vec) (i : Option Vec) : gen c i * gen c i = 1 := by
  rw [gen_add, vec_add_self, gen_zero]

private theorem gen_comm (c d : Vec) (i j : Option Vec) :
    gen c i * gen d j = cen (c * d * form i j) * (gen d j * gen c i) := by
  cases i with
  | none =>
    change 1 * gen d j = cen (c * d * 0) * (gen d j * 1)
    rw [mul_zero, cen_zero, one_mul, one_mul, mul_one]
  | some p =>
    cases j with
    | none =>
      change gen c (some p) * 1 = cen (c * d * 0) * (1 * gen c (some p))
      rw [mul_zero, cen_zero, one_mul, one_mul, mul_one]
    | some q => exact funext fun ω ↦ genAt_comm ω _ _ p q

private theorem translate_add (p q : Vec) : translate p * translate q = translate (p + q) :=
  funext fun _ ↦ translateAt_mul p q

private theorem translate_zero : translate 0 = 1 := by
  have := translate_add 0 0
  rw [add_zero] at this
  exact mul_eq_left.1 this

private theorem translate_mul_self (q : Vec) : translate q * translate q = 1 := by
  rw [translate_add, vec_add_self, translate_zero]

private theorem translate_mul_gen (q c : Vec) (i : Option Vec) :
    translate q * gen c i = gen c (i.map (· + q)) * translate q := by
  cases i with
  | none => exact (mul_one _).trans (one_mul _).symm
  | some p => exact funext fun ω ↦ translateAt_mul_genAt ω _ p q

private theorem conj_mul {g : Amb} (hg : g * g = 1) (h k : Amb) :
    g * (h * k) * g = g * h * g * (g * k * g) := by
  simp only [mul_assoc]
  rw [← mul_assoc g g, hg, one_mul]

private theorem gen_conj_gen (d c : Vec) (k i : Option Vec) :
    gen d k * gen c i * gen d k = cen (d * c * form k i) * gen c i := by
  rw [gen_comm, mul_assoc (cen _), mul_assoc (gen c i), gen_mul_self, mul_one]

private theorem translate_conj_gen (p c : Vec) (i : Option Vec) :
    translate p * gen c i * translate p = gen c (i.map (· + p)) := by
  rw [translate_mul_gen, mul_assoc, translate_mul_self, mul_one]

private theorem translate_conj_cen (p S : Vec) : translate p * cen S * translate p = cen S := by
  rw [← (cen_comm_translate S p).eq, mul_assoc, translate_mul_self, mul_one]

/-! ### Pairs of generators -/

-- A coefficient with two generators having that coefficient.
private abbrev GenPair : Type := Vec × Option Vec × Option Vec

private noncomputable def el (b : GenPair) : Amb := gen b.1 b.2.1 * gen b.1 b.2.2

-- The square of the cost of `el b`.
private noncomputable def weight : GenPair → ℝ
  | (_, some p, some q) => 2 * size (p + q)
  | (c, _, _) => size c

private def GenPair.shift (q : Vec) (b : GenPair) : GenPair :=
  (b.1, b.2.1.map (· + q), b.2.2.map (· + q))

-- The commutator of `el b` and `el b'`, see `el_mul_el`.
private noncomputable def bracket (b b' : GenPair) : Vec :=
  b.1 * b'.1 * (form b.2.1 b'.2.1 + form b.2.2 b'.2.1 + (form b.2.1 b'.2.2 + form b.2.2 b'.2.2))

private theorem weight_nonneg (b : GenPair) : 0 ≤ weight b := by
  obtain ⟨c, _ | p, _ | q⟩ := b
  all_goals first | exact size_nonneg _ | exact mul_nonneg zero_le_two (size_nonneg _)

private theorem weight_swap (c : Vec) (i j : Option Vec) : weight (c, i, j) = weight (c, j, i) := by
  cases i <;> cases j <;> simp [weight, add_comm]

private theorem weight_shift (q : Vec) (b : GenPair) : weight (b.shift q) = weight b := by
  obtain ⟨c, _ | p, _ | r⟩ := b
  all_goals try rfl
  change 2 * size (p + q + (r + q)) = 2 * size (p + r)
  rw [add_add_add_comm, vec_add_self, add_zero]

private theorem bracket_comm (b b' : GenPair) : bracket b b' = bracket b' b := by
  simp only [bracket, form_comm b.2.1, form_comm b.2.2]
  ring

private theorem size_bracket_le_left (b b' : GenPair) : size (bracket b b') ≤ weight b := by
  have h0 (c d e : Vec) : size (c * d * e) ≤ size c :=
    size_mono fun ω h ↦ by simp only [Pi.mul_apply, h, zero_mul]
  obtain ⟨c, _ | p, _ | q⟩ := b
  · exact h0 _ _ _
  · exact h0 _ _ _
  · exact h0 _ _ _
  · have h1 (k : Option Vec) : size (form (some p) k + form (some q) k) ≤ size (p + q) := by
      cases k with
      | none => simpa [form_none, size_zero] using size_nonneg (p + q)
      | some r =>
        refine (size_threshold_add_le _ _).trans_eq ?_
        rw [add_add_add_comm, vec_add_self, add_zero]
    refine (size_le_add fun ω h h' ↦ ?_).trans
      ((add_le_add (h1 b'.2.1) (h1 b'.2.2)).trans_eq (two_mul _).symm)
    simp only [bracket, Pi.mul_apply, Pi.add_apply] at h h' ⊢
    rw [h, h', add_zero, mul_zero]

private theorem size_bracket_le (b b' : GenPair) :
    size (bracket b b') ≤ √(weight b) * √(weight b') := by
  have h1 := size_bracket_le_left b b'
  have h2 := size_bracket_le_left b' b
  rw [bracket_comm] at h2
  have h3 := size_nonneg (bracket b b')
  rw [← Real.sqrt_mul (weight_nonneg b)]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

private theorem gen_mul_el (c : Vec) (i : Option Vec) (b : GenPair) :
    gen c i * el b = cen (c * b.1 * (form i b.2.1 + form i b.2.2)) * (el b * gen c i) := by
  rw [el, ← mul_assoc, gen_comm c b.1 i, mul_assoc (cen _), mul_assoc (gen _ _),
    gen_comm c b.1 i, mul_add, cen_add, ← mul_assoc (gen _ _) (cen _), ← (cen_comm_gen _ _ _).eq]
  simp only [mul_assoc]

private theorem el_mul_el (b b' : GenPair) :
    el b * el b' = cen (bracket b b') * (el b' * el b) := by
  have h : bracket b b' = b.1 * b'.1 * (form b.2.2 b'.2.1 + form b.2.2 b'.2.2) +
      b.1 * b'.1 * (form b.2.1 b'.2.1 + form b.2.1 b'.2.2) := by
    rw [bracket]
    ring
  rw [h, cen_add]
  nth_rw 1 [el]
  rw [mul_assoc, gen_mul_el, ← mul_assoc, ← (cen_comm_gen _ _ _).eq, mul_assoc (cen _),
    ← mul_assoc (gen _ _), gen_mul_el]
  simp only [el, mul_assoc]

private theorem cen_comm_el (S : Vec) (b : GenPair) : Commute (cen S) (el b) :=
  (cen_comm_gen _ _ _).mul_right (cen_comm_gen _ _ _)

private theorem translate_mul_el (q : Vec) (b : GenPair) :
    translate q * el b = el (b.shift q) * translate q := by
  rw [el, ← mul_assoc, translate_mul_gen, mul_assoc, translate_mul_gen, ← mul_assoc]
  rfl

private theorem translate_mul_prod_el (q : Vec) (L : List GenPair) :
    translate q * (L.map el).prod = ((L.map (GenPair.shift q)).map el).prod * translate q := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, translate_mul_el]
    rw [mul_assoc, ih, mul_assoc]

private theorem cen_comm_prod_el (S : Vec) (L : List GenPair) :
    Commute (cen S) (L.map el).prod :=
  Commute.list_prod_right _ _ fun x hx ↦ by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    exact cen_comm_el S b

/-! ### The cost of an element -/

-- `Cost g r`: the element `g` is a product of basic elements of total cost at most `r`.
private inductive Cost : Amb → ℝ → Prop
  | one : Cost 1 0
  | of_cen (S : Vec) : Cost (cen S) √(size S)
  | of_el (b : GenPair) : Cost (el b) √(weight b)
  | of_translate (q : Vec) : Cost (translate q) √(size q)
  | mul {g h : Amb} {r s : ℝ} : Cost g r → Cost h s → Cost (g * h) (r + s)
  | mono {g : Amb} {r s : ℝ} : Cost g r → r ≤ s → Cost g s

private theorem Cost.nonneg {g : Amb} {r : ℝ} (h : Cost g r) : 0 ≤ r := by
  induction h with
  | one => exact le_rfl
  | mul _ _ h h' => exact add_nonneg h h'
  | mono _ h h' => exact h'.trans h
  | _ => exact Real.sqrt_nonneg _

private theorem Cost.of_gen (c : Vec) (i : Option Vec) : Cost (gen c i) √(size c) := by
  have h := Cost.of_el (c, i, none)
  rw [weight_swap] at h
  exact mul_one (gen c i) ▸ h

private theorem Cost.inv {g : Amb} {r : ℝ} (h : Cost g r) : Cost g⁻¹ r := by
  induction h with
  | one => simpa using Cost.one
  | of_cen S =>
    rw [inv_eq_of_mul_eq_one_left (cen_mul_self S)]
    exact .of_cen S
  | of_el b =>
    obtain ⟨c, i, j⟩ := b
    rw [weight_swap, el, mul_inv_rev, inv_eq_of_mul_eq_one_left (gen_mul_self _ _),
      inv_eq_of_mul_eq_one_left (gen_mul_self _ _)]
    exact .of_el (c, j, i)
  | of_translate q =>
    rw [inv_eq_of_mul_eq_one_left (translate_mul_self q)]
    exact .of_translate q
  | mul _ _ h h' =>
    rw [mul_inv_rev, add_comm]
    exact h'.mul h
  | mono _ h h' => exact h'.mono h

private theorem Cost.conj_cen {g : Amb} {r : ℝ} (h : Cost g r) (S : Vec) :
    Cost (cen S * g * cen S) (3 * r) := by
  have hc : Commute (cen S) g := by
    induction h with
    | one => exact Commute.one_right _
    | of_cen S' => exact cen_comm_cen _ _
    | of_el b => exact cen_comm_el _ _
    | of_translate q => exact cen_comm_translate _ _
    | mul _ _ h h' => exact h.mul_right h'
    | mono _ _ h => exact h
  rw [hc.eq, mul_assoc, cen_mul_self, mul_one]
  exact h.mono (by linarith [h.nonneg])

private theorem Cost.conj_gen {g : Amb} {r : ℝ} (h : Cost g r) (d : Vec) (k : Option Vec) :
    Cost (gen d k * g * gen d k) (3 * r) := by
  induction h with
  | one => simpa [gen_mul_self] using Cost.one
  | of_cen S =>
    rw [← (cen_comm_gen S d k).eq, mul_assoc, gen_mul_self, mul_one]
    exact (Cost.of_cen S).mono (by linarith [Real.sqrt_nonneg (size S)])
  | of_el b =>
    have h1 : size (d * b.1 * (form k b.2.1 + form k b.2.2)) ≤ weight b := by
      have := size_bracket_le_left b (d, k, none)
      simp only [bracket, form_none, add_zero] at this
      rwa [mul_comm d, form_comm k, form_comm k]
    rw [gen_mul_el, mul_assoc (cen _), mul_assoc (el b), gen_mul_self, mul_one]
    exact ((Cost.of_cen _).mul (.of_el b)).mono
      (by linarith [Real.sqrt_le_sqrt h1, Real.sqrt_nonneg (weight b)])
  | of_translate q =>
    cases k with
    | none =>
      change Cost (1 * translate q * 1) _
      rw [one_mul, mul_one]
      exact (Cost.of_translate q).mono (by linarith [Real.sqrt_nonneg (size q)])
    | some p =>
      have h1 : √(weight (d, some p, some (p + q))) ≤ 2 * √(size q) := by
        change √(2 * size (p + (p + q))) ≤ _
        rw [← add_assoc, vec_add_self, zero_add, Real.sqrt_mul zero_le_two]
        have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left] <;> norm_num
        exact mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      rw [mul_assoc, translate_mul_gen, ← mul_assoc]
      exact ((Cost.of_el (d, some p, some (p + q))).mul (.of_translate q)).mono (by linarith)
  | mul _ _ h h' =>
    rw [conj_mul (gen_mul_self d k), mul_add]
    exact h.mul h'
  | mono _ h h' => exact h'.mono (by linarith)

private theorem Cost.conj_translate {g : Amb} {r : ℝ} (h : Cost g r) (p : Vec) :
    Cost (translate p * g * translate p) (3 * r) := by
  refine Cost.mono (r := r) ?_ (by linarith [h.nonneg])
  induction h with
  | one => simpa [translate_mul_self] using Cost.one
  | of_cen S =>
    rw [translate_conj_cen]
    exact .of_cen S
  | of_el b =>
    rw [translate_mul_el, mul_assoc, translate_mul_self, mul_one, ← weight_shift p]
    exact .of_el _
  | of_translate q =>
    rw [translate_add, translate_add, add_right_comm, vec_add_self, zero_add]
    exact .of_translate q
  | mul _ _ h h' =>
    rw [conj_mul (translate_mul_self p)]
    exact h.mul h'
  | mono _ h h' => exact h'.mono h

private theorem sqrt_size_add_le (p q : Vec) : √(size (p + q)) ≤ √(size p) + √(size q) := by
  have hp := Real.sqrt_nonneg (size p)
  have hq := Real.sqrt_nonneg (size q)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [size_add_le p q, Real.sq_sqrt (size_nonneg p), Real.sq_sqrt (size_nonneg q)]

private theorem Cost.exists_eq {g : Amb} {r : ℝ} (h : Cost g r) :
    ∃ (S : Vec) (L : List GenPair) (q : Vec), g = cen S * (L.map el).prod * translate q ∧
      √(size S) + (L.map fun b ↦ √(weight b)).sum + √(size q) ≤ r := by
  induction h with
  | one => exact ⟨0, [], 0, by simp [cen_zero, translate_zero], by simp [size_zero]⟩
  | of_cen S => exact ⟨S, [], 0, by simp [translate_zero], by simp [size_zero]⟩
  | of_el b => exact ⟨0, [b], 0, by simp [cen_zero, translate_zero], by simp [size_zero]⟩
  | of_translate q => exact ⟨0, [], q, by simp [cen_zero], by simp [size_zero]⟩
  | mono _ h h' =>
    obtain ⟨S, L, q, e, h2⟩ := h'
    exact ⟨S, L, q, e, h2.trans h⟩
  | mul _ _ h h' =>
    obtain ⟨S, L, q, rfl, h⟩ := h
    obtain ⟨S', L', q', rfl, h'⟩ := h'
    refine ⟨S + S', L ++ L'.map (GenPair.shift q), q + q', ?_, ?_⟩
    · rw [cen_add, List.map_append, List.prod_append, ← translate_add]
      have h1 := (cen_comm_prod_el S' L).eq
      have h2 := (cen_comm_translate S' q).eq
      have h3 := translate_mul_prod_el q L'
      calc _ = cen S * (L.map el).prod * (translate q * cen S') * (L'.map el).prod *
            translate q' := by simp only [mul_assoc]
        _ = cen S * ((L.map el).prod * cen S') * (translate q * (L'.map el).prod) *
            translate q' := by
            rw [← h2]
            simp only [mul_assoc]
        _ = _ := by
            rw [← h1, h3]
            simp only [mul_assoc]
    · have h1 : (L'.map (GenPair.shift q)).map (fun b ↦ √(weight b)) =
          L'.map fun b ↦ √(weight b) := by
        rw [List.map_map]
        exact List.map_congr_left fun b _ ↦ congrArg Real.sqrt (weight_shift q b)
      rw [List.map_append, List.sum_append, h1]
      linarith [sqrt_size_add_le S S', sqrt_size_add_le q q']

/-! ### Central elements of small cost -/

private theorem sum_sqrt_weight_nonneg (L : List GenPair) :
    0 ≤ (L.map fun b ↦ √(weight b)).sum :=
  List.sum_nonneg fun x hx ↦ by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    exact Real.sqrt_nonneg _

private theorem sqrt_weight_le_sum {b : GenPair} {L : List GenPair} (h : b ∈ L) :
    √(weight b) ≤ (L.map fun b ↦ √(weight b)).sum :=
  List.single_le_sum (fun x hx ↦ by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    exact Real.sqrt_nonneg _) _ (List.mem_map_of_mem h)

private theorem measure_not_commute_le (b : GenPair) (L : List GenPair) :
    unitMeasure.real {ω | ∃ b' ∈ L, ¬ Commute (el b ω) (el b' ω)} ≤
      √(weight b) * (L.map fun b ↦ √(weight b)).sum := by
  induction L with
  | nil => simp
  | cons b' L ih =>
    refine (measureReal_mono (s₂ := Function.support (bracket b b') ∪
      {ω | ∃ b' ∈ L, ¬ Commute (el b ω) (el b' ω)}) ?_).trans
      ((measureReal_union_le _ _).trans ?_)
    · rintro ω ⟨x, hx, h⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · refine Or.inl fun h' ↦ h ?_
        have h2 := congrFun (el_mul_el b x) ω
        simp only [Pi.mul_apply, cen, h', cenAt_zero, one_mul] at h2
        exact h2
      · exact Or.inr ⟨x, hx, h⟩
    · rw [List.map_cons, List.sum_cons, mul_add]
      exact add_le_add (size_bracket_le b b') ih

private theorem measure_not_pairwise_commute_le (L : List GenPair) :
    unitMeasure.real {ω | ¬ (L.map fun b ↦ el b ω).Pairwise Commute} ≤
      (L.map fun b ↦ √(weight b)).sum ^ 2 / 2 := by
  induction L with
  | nil => simp
  | cons b L ih =>
    refine (measureReal_mono (s₂ := {ω | ∃ b' ∈ L, ¬ Commute (el b ω) (el b' ω)} ∪
      {ω | ¬ (L.map fun b ↦ el b ω).Pairwise Commute}) ?_).trans
      ((measureReal_union_le _ _).trans ?_)
    · intro ω h
      by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and, not_not] at hc
      refine h (List.pairwise_cons.2 ⟨fun x hx ↦ ?_, hc.2⟩)
      obtain ⟨b', hb, rfl⟩ := List.mem_map.1 hx
      exact hc.1 b' hb
    · rw [List.map_cons, List.sum_cons]
      nlinarith [measure_not_commute_le b L, sq_nonneg √(weight b)]

-- The two generators of `b` at the point `ω`.
private noncomputable def pairAt (ω : ℝ) (b : GenPair) : Option Vec × Option Vec :=
  if b.1 ω = 0 then (none, none) else b.2

private theorem el_apply (ω : ℝ) (b : GenPair) :
    el b ω = gen 1 (pairAt ω b).1 ω * gen 1 (pairAt ω b).2 ω := by
  have h0 (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
    revert x
    decide
  obtain ⟨c, i, j⟩ := b
  by_cases h : c ω = 0
  · have h1 (i : Option Vec) : gen c i ω = 1 := by
      cases i with
      | none => rfl
      | some q => exact (congrArg (genAt ω · q) h).trans (genAt_zero ω q)
    rw [pairAt, ite_eq_left h, el, Pi.mul_apply, h1, h1]
    rfl
  · have h1 (i : Option Vec) : gen c i ω = gen 1 i ω := by
      cases i with
      | none => rfl
      | some q => exact congrArg (genAt ω · q) (h0 _ h)
    rw [pairAt, ite_eq_right h, el, Pi.mul_apply, h1, h1]

-- The basis vector of a generator; the identity `none` gives zero.
private noncomputable def coord (i : Option Vec) : Vec →₀ ZMod 2 := i.elim 0 (single · 1)

private theorem coord_apply (i : Option Vec) (m : Vec) :
    coord i m = (single i (1 : ZMod 2) : Option Vec →₀ ZMod 2) (some m) := by
  classical
  cases i with
  | none => simp [coord]
  | some q => simp only [coord, Option.elim_some, Finsupp.single_apply, Option.some_inj]

private theorem prod_el_apply_fst (ω : ℝ) (L : List GenPair) (y : Point) :
    ((L.map fun b ↦ el b ω).prod y).2.1 =
      y.2.1 + (L.map fun b ↦ coord (pairAt ω b).1 + coord (pairAt ω b).2).sum := by
  have h (i : Option Vec) (y : Point) : (gen 1 i ω y).2.1 = y.2.1 + coord i := by
    cases i with
    | none => exact (add_zero _).symm
    | some q => rfl
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, el_apply, Equiv.Perm.mul_apply, h, h,
      ih, List.map_cons, List.sum_cons]
    abel

private theorem Cost.size_le {S : Vec} {r : ℝ} (h : Cost (cen S) r) (hr : r < 1) :
    size S ≤ r ^ 2 := by
  obtain ⟨S', L, q, e, hle⟩ := h.exists_eq
  obtain ⟨o⟩ := nonempty_tournament
  have s0 := Real.sqrt_nonneg (size S')
  have s1 := Real.sqrt_nonneg (size q)
  have s2 := sum_sqrt_weight_nonneg L
  have e' (ω : ℝ) : cen S ω = cen S' ω * (L.map fun b ↦ el b ω).prod * translateAt q := by
    rw [e, Pi.mul_apply, Pi.mul_apply, Pi.list_prod_apply, List.map_map]
    rfl
  have e2 (ω : ℝ) (y : Point) : y.2.1 = y.2.1.mapDomain (· + q) +
      (L.map fun b ↦ coord (pairAt ω b).1 + coord (pairAt ω b).2).sum := by
    have h1 := congrArg (fun f : Equiv.Perm Point ↦ (f y).2.1) (e' ω)
    change y.2.1 = ((L.map fun b ↦ el b ω).prod (translateAt q y)).2.1 at h1
    rw [prod_el_apply_fst] at h1
    exact h1
  have hsum (ω : ℝ) :
      (L.map fun b ↦ coord (pairAt ω b).1 + coord (pairAt ω b).2).sum = 0 := by
    simpa using (e2 ω (o, 0, 0)).symm
  have hq : q = 0 := by
    have h1 := e2 0 (o, single 0 1, 0)
    rw [hsum, add_zero, mapDomain_single, zero_add] at h1
    exact ((Finsupp.single_left_inj one_ne_zero).1 h1).symm
  subst hq
  have key : size (S + S') ≤ (L.map fun b ↦ √(weight b)).sum ^ 2 / 2 := by
    refine le_trans (measureReal_mono
      (s₂ := {ω | ¬ (L.map fun b ↦ el b ω).Pairwise Commute}) fun ω hω hc ↦ hω ?_)
      (measure_not_pairwise_commute_le L)
    have hprod : (L.map fun b ↦ el b ω).prod = 1 := by
      have := prod_pairs_eq_one (fun i ↦ gen 1 i ω) none
        (fun i ↦ congrFun (gen_mul_self 1 i) ω) _ (L.map (pairAt ω)) rfl
        (by simpa only [List.map_map, Function.comp_def, ← el_apply] using hc)
        (by
          intro p hp
          obtain ⟨⟨c, i, j⟩, hb, rfl⟩ := List.mem_map.1 hp
          have hw : √(weight (c, i, j)) < 1 :=
            (sqrt_weight_le_sum hb).trans_lt (by linarith)
          rw [Real.sqrt_lt' one_pos] at hw
          have hij : form i j = 0 := by
            cases i with
            | none => cases j <;> rfl
            | some r =>
              cases j with
              | none => rfl
              | some s => exact threshold_eq_zero (by change 2 * size (r + s) < _ at hw; linarith)
          have hcomm : Commute (gen 1 i ω) (gen 1 j ω) := by
            have := congrFun (gen_comm 1 1 i j) ω
            rwa [hij, mul_zero, cen_zero, one_mul] at this
          by_cases h : c ω = 0
          · rw [pairAt, ite_eq_left h]
            exact Commute.refl _
          · rwa [pairAt, ite_eq_right h])
        (by
          rintro (_ | m) hi
          · exact absurd rfl hi
          · have h1 := DFunLike.congr_fun (hsum ω) m
            rw [Finsupp.coe_zero, Pi.zero_apply] at h1
            rw [← h1, List.map_map]
            clear * -
            induction L with
            | nil => simp
            | cons b L ih =>
              simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, coord_apply,
                Function.comp])
      simpa only [List.map_map, Function.comp_def, ← el_apply] using this
    have h3 := e' ω
    rw [hprod, mul_one, show translateAt 0 = 1 from congrFun translate_zero ω, mul_one] at h3
    have h4 := congrArg (fun f : Equiv.Perm Point ↦ (f (o, 0, 0)).2.2) h3
    change 0 + S ω = 0 + S' ω at h4
    rw [zero_add, zero_add] at h4
    rw [Pi.add_apply, h4, zmod_add_self]
  have h5 : size S ≤ size (S + S') + size S' := size_le_add fun ω a b ↦ by
    simpa only [Pi.add_apply, b, add_zero] using a
  nlinarith [Real.sq_sqrt (size_nonneg S')]

/-! ### Fourth powers -/

-- Properties of products of generators, relative to the translation by `q`.
private structure Good (q : Vec) (u : Amb) : Prop where
  sq : ∃ R, u * u = cen R
  comm : Commute u (translate q * u * translate q)
  comm_gen : ∀ c i, ∃ D, u * gen c i = cen D * (gen c i * u)

private theorem Good.one (q : Vec) : Good q 1 where
  sq := ⟨0, by rw [cen_zero, one_mul]⟩
  comm := Commute.one_left _
  comm_gen c i := ⟨0, by rw [cen_zero, one_mul, one_mul, mul_one]⟩

private theorem Good.gen_mul {q : Vec} (hq : threshold q = 0) {u : Amb} (h : Good q u) (c : Vec)
    (i : Option Vec) : Good q (gen c i * u) where
  sq := by
    obtain ⟨R, hR⟩ := h.sq
    obtain ⟨D, hD⟩ := h.comm_gen c i
    refine ⟨D + R, ?_⟩
    rw [mul_assoc, ← mul_assoc u, hD, mul_assoc (cen D), ← mul_assoc (gen c i),
      ← (cen_comm_gen D c i).eq, mul_assoc (cen D), mul_assoc (gen c i) u u,
      ← mul_assoc (gen c i) (gen c i), gen_mul_self, one_mul, hR, cen_add]
  comm := by
    obtain ⟨D, hD⟩ := h.comm_gen c (i.map (· + q))
    have hcomm : Commute (gen c i) (gen c (i.map (· + q))) := by
      have h0 : form i (i.map (· + q)) = 0 := by
        cases i with
        | none => rfl
        | some p =>
          change threshold (p + (p + q)) = 0
          rw [← add_assoc, vec_add_self, zero_add, hq]
      have := gen_comm c c i (i.map (· + q))
      rwa [h0, mul_zero, cen_zero, one_mul] at this
    have hD' : translate q * u * translate q * gen c i =
        cen D * (gen c i * (translate q * u * translate q)) := by
      have h1 : translate q * gen c (i.map (· + q)) * translate q = gen c i := by
        rw [← translate_conj_gen, ← mul_assoc, ← mul_assoc, translate_mul_self, one_mul, mul_assoc,
          translate_mul_self, mul_one]
      have h2 := congrArg (fun x ↦ translate q * x * translate q) hD
      beta_reduce at h2
      have h3 := conj_mul (translate_mul_self q)
      rwa [h3, h3, h3, translate_conj_cen, h1] at h2
    have hu := h.comm
    have h1 := (cen_comm_gen D c i).eq
    have h2 := (cen_comm_gen D c (i.map (· + q))).eq
    rw [conj_mul (translate_mul_self q), translate_conj_gen]
    generalize translate q * u * translate q = u' at *
    generalize gen c (i.map (· + q)) = a' at *
    generalize gen c i = a at *
    calc a * u * (a' * u') = a * (u * a') * u' := by group
      _ = a * cen D * a' * (u * u') := by rw [hD]; group
      _ = cen D * (a * a') * (u * u') := by rw [← h1]; group
      _ = cen D * a' * (a * u') * u := by rw [hcomm.eq, hu.eq]; group
      _ = a' * (cen D * (a * u')) * u := by rw [h2]; group
      _ = a' * u' * (a * u) := by rw [← hD']; group
  comm_gen d j := by
    obtain ⟨D, hD⟩ := h.comm_gen d j
    refine ⟨D + c * d * form i j, ?_⟩
    rw [mul_assoc, hD, ← mul_assoc (gen c i), ← (cen_comm_gen D c i).eq, mul_assoc (cen D),
      ← mul_assoc (gen c i), gen_comm c d i j, cen_add]
    simp only [mul_assoc]

private theorem Good.prod {q : Vec} (hq : threshold q = 0) (L : List GenPair) :
    Good q (L.map el).prod := by
  induction L with
  | nil => exact .one q
  | cons b L ih =>
    rw [List.map_cons, List.prod_cons, el, mul_assoc]
    exact (ih.gen_mul hq _ _).gen_mul hq _ _

private theorem Cost.pow_four {g : Amb} {r : ℝ} (h : Cost g r) (hr : r < 1 / 2) : g ^ 4 = 1 := by
  obtain ⟨S, L, q, e, hle⟩ := h.exists_eq
  have hq : √(size q) < 1 / 2 := by
    linarith [Real.sqrt_nonneg (size S), sum_sqrt_weight_nonneg L]
  rw [Real.sqrt_lt' (by norm_num)] at hq
  obtain ⟨⟨R, h1⟩, h2, -⟩ := Good.prod (threshold_eq_zero (by linarith) : threshold q = 0) L
  have hS := (cen_comm_prod_el S L).eq
  generalize (L.map el).prod = u at *
  have e1 : g * g = u * (translate q * u * translate q) := by
    calc g * g = cen S * u * (translate q * (cen S * u) * translate q) := by rw [e]; group
      _ = u * (cen S * cen S) * (translate q * u * translate q) := by
        rw [conj_mul (translate_mul_self q), translate_conj_cen, hS]
        group
      _ = _ := by rw [cen_mul_self, mul_one]
  have e2 : translate q * u * translate q * (translate q * u * translate q) = cen R := by
    rw [← conj_mul (translate_mul_self q), h1, translate_conj_cen]
  calc g ^ 4 = g * g * (g * g) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = u * (translate q * u * translate q * u) * (translate q * u * translate q) := by
      rw [e1]
      group
    _ = u * u * (translate q * u * translate q * (translate q * u * translate q)) := by
      rw [← h2.eq]
      group
    _ = 1 := by rw [h1, e2, cen_mul_self]

private theorem gen_mul_translate_pow_four :
    (gen 1 (some 0) * translate 1) ^ 4 = cen (threshold 1) := by
  have h : gen 1 (some 0) * translate 1 * (gen 1 (some 0) * translate 1) =
      gen 1 (some 0) * gen 1 (some 1) := by
    have := translate_conj_gen 1 1 (some 0)
    rw [Option.map_some, zero_add] at this
    rw [← this]
    group
  calc (gen 1 (some 0) * translate 1) ^ 4 =
        gen 1 (some 0) * translate 1 * (gen 1 (some 0) * translate 1) *
          (gen 1 (some 0) * translate 1 * (gen 1 (some 0) * translate 1)) := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = gen 1 (some 0) * gen 1 (some 1) * gen 1 (some 0) * gen 1 (some 1) := by rw [h]; group
    _ = cen (threshold (0 + 1)) := by
        rw [gen_conj_gen, mul_assoc, gen_mul_self, mul_one, one_mul, one_mul]
        rfl
    _ = _ := by rw [zero_add]

/-! ### The topological group -/

-- The abstract group underlying the counterexample.
private noncomputable def ambGroup : Subgroup Amb :=
  Subgroup.closure (range cen ∪ range (Function.uncurry gen) ∪ range translate)

private theorem cen_mem (S : Vec) : cen S ∈ ambGroup :=
  Subgroup.subset_closure (.inl (.inl ⟨S, rfl⟩))

private theorem gen_mem (c : Vec) (i : Option Vec) : gen c i ∈ ambGroup :=
  Subgroup.subset_closure (.inl (.inr ⟨(c, i), rfl⟩))

private theorem translate_mem (q : Vec) : translate q ∈ ambGroup :=
  Subgroup.subset_closure (.inr ⟨q, rfl⟩)

private theorem exists_conj_cost_le {g : Amb} (hg : g ∈ ambGroup) : ∃ C : ℝ, 0 < C ∧ ∀ h r,
    Cost h r → Cost (g * h * g⁻¹) (C * r) ∧ Cost (g⁻¹ * h * g) (C * r) := by
  have key (g : Amb) (h1 : g * g = 1) (h2 : ∀ h r, Cost h r → Cost (g * h * g) (3 * r)) :
      ∃ C : ℝ, 0 < C ∧ ∀ h r, Cost h r →
        Cost (g * h * g⁻¹) (C * r) ∧ Cost (g⁻¹ * h * g) (C * r) := by
    rw [inv_eq_of_mul_eq_one_left h1]
    exact ⟨3, by norm_num, fun h r hN ↦ ⟨h2 h r hN, h2 h r hN⟩⟩
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with (⟨S, rfl⟩ | ⟨⟨c, i⟩, rfl⟩) | ⟨q, rfl⟩
    · exact key _ (cen_mul_self S) fun h r hN ↦ hN.conj_cen S
    · exact key _ (gen_mul_self c i) fun h r hN ↦ hN.conj_gen c i
    · exact key _ (translate_mul_self q) fun h r hN ↦ hN.conj_translate q
  | one => exact ⟨1, one_pos, fun h r hN ↦ by simpa using hN⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C, hC, h1⟩ := hx
    obtain ⟨C', hC', h2⟩ := hy
    refine ⟨C * C', mul_pos hC hC', fun h r hN ↦ ⟨?_, ?_⟩⟩
    · convert (h1 _ _ (h2 h r hN).1).1 using 1
      · group
      · ring
    · convert (h2 _ _ (h1 h r hN).2).2 using 1
      · group
      · ring
  | inv x _ hx =>
    obtain ⟨C, hC, h1⟩ := hx
    refine ⟨C, hC, fun h r hN ↦ ?_⟩
    rw [inv_inv]
    exact (h1 h r hN).symm

-- These sets form the neighbourhood basis of `1`.
private def costBall (ε : ℝ) : Set ambGroup := {g | ∃ r < ε, Cost g r}

@[instance_reducible]
private noncomputable def costBasis : GroupFilterBasis ambGroup where
  sets := {s | ∃ ε > 0, s = costBall ε}
  nonempty := ⟨costBall 1, 1, one_pos, rfl⟩
  inter_sets := by
    rintro _ _ ⟨ε, hε, rfl⟩ ⟨δ, hδ, rfl⟩
    exact ⟨_, ⟨min ε δ, lt_min hε hδ, rfl⟩, fun g ⟨r, hr, h⟩ ↦
      ⟨⟨r, hr.trans_le (min_le_left _ _), h⟩, ⟨r, hr.trans_le (min_le_right _ _), h⟩⟩⟩
  one' := by
    rintro _ ⟨ε, hε, rfl⟩
    exact ⟨0, hε, .one⟩
  mul' := by
    rintro _ ⟨ε, hε, rfl⟩
    refine ⟨_, ⟨ε / 2, half_pos hε, rfl⟩, ?_⟩
    rintro _ ⟨g, ⟨r, hr, h⟩, g', ⟨r', hr', h'⟩, rfl⟩
    exact ⟨r + r', by linarith, h.mul h'⟩
  inv' := by
    rintro _ ⟨ε, hε, rfl⟩
    exact ⟨_, ⟨ε, hε, rfl⟩, fun g ⟨r, hr, h⟩ ↦ ⟨r, hr, h.inv⟩⟩
  conj' := by
    rintro x _ ⟨ε, hε, rfl⟩
    obtain ⟨C, hC, h1⟩ := exists_conj_cost_le x.2
    exact ⟨_, ⟨ε / C, div_pos hε hC, rfl⟩, fun g ⟨r, hr, h⟩ ↦
      ⟨C * r, by rwa [lt_div_iff₀' hC] at hr, (h1 _ _ h).1⟩⟩

private noncomputable instance instTopologicalSpaceAmbGroup : TopologicalSpace ambGroup :=
  costBasis.topology

private instance instIsTopologicalGroupAmbGroup : IsTopologicalGroup ambGroup :=
  costBasis.isTopologicalGroup

private theorem costBall_mem_nhds {ε : ℝ} (hε : 0 < ε) : costBall ε ∈ nhds (1 : ambGroup) :=
  costBasis.nhds_one_hasBasis.mem_of_mem (i := costBall ε) ⟨ε, hε, rfl⟩

private theorem exists_costBall_subset {U : Set ambGroup} (h : U ∈ nhds (1 : ambGroup)) :
    ∃ ε > 0, costBall ε ⊆ U := by
  obtain ⟨_, ⟨ε, hε, rfl⟩, h⟩ := costBasis.nhds_one_hasBasis.mem_iff.1 h
  exact ⟨ε, hε, h⟩

/-! ### Paths -/

-- For `t > 0` this deletes the part of `c` on `[t, 1]`; for `t ≤ 0` it is zero.
private noncomputable def cut (t : ℝ) (c : Vec) : Vec :=
  fun ω ↦ if t ≤ 0 ∨ 0 ≤ ω ∧ ω ≤ 1 ∧ t ≤ ω then 0 else c ω

private theorem cut_zero (c : Vec) : cut 0 c = 0 := funext fun _ ↦ ite_eq_left (.inl le_rfl)

private theorem cut_two (c : Vec) : cut 2 c = c :=
  funext fun ω ↦ ite_eq_right (by rintro (h | ⟨-, h, h'⟩) <;> linarith)

private theorem size_cut_add_cut_le (s t : ℝ) (c : Vec) : size (cut s c + cut t c) ≤ |t - s| := by
  wlog h : s ≤ t generalizing s t
  · rw [add_comm, abs_sub_comm]
    exact this t s (le_of_not_ge h)
  have key : size (cut s c + cut t c) ≤ volume.real (Icc s t) := by
    rw [size, measureReal_def, unitMeasure, Measure.restrict_apply' measurableSet_Icc]
    refine ENNReal.toReal_mono (by simp) (measure_mono fun ω ⟨h1, h2, h3⟩ ↦ ?_)
    by_contra hc
    refine h1 ?_
    rw [Pi.add_apply]
    rcases not_and_or.1 hc with h4 | h4
    · have a : cut s c ω = c ω := ite_eq_right (by rintro (h | ⟨-, -, h⟩) <;> linarith)
      have b : cut t c ω = c ω := ite_eq_right (by rintro (h | ⟨-, -, h⟩) <;> linarith)
      rw [a, b, zmod_add_self]
    · have a : cut s c ω = 0 := ite_eq_left (.inr ⟨h2, h3, by linarith⟩)
      have b : cut t c ω = 0 := ite_eq_left (.inr ⟨h2, h3, by linarith⟩)
      rw [a, b, add_zero]
  rw [Real.volume_real_Icc_of_le h] at key
  exact key.trans (le_abs_self _)

private theorem mem_pathComponentOne (F : Vec → Amb) (hF : ∀ p q, F p * F q = F (p + q))
    (hm : ∀ p, F p ∈ ambGroup) (hN : ∀ p, Cost (F p) √(size p)) (c : Vec) :
    (⟨F c, hm c⟩ : ambGroup) ∈ Subgroup.pathComponentOne ambGroup := by
  have h0 : F 0 = 1 := by
    have := hF 0 0
    rw [add_zero] at this
    exact mul_eq_left.1 this
  have hinv (p : Vec) : (F p)⁻¹ = F p :=
    inv_eq_of_mul_eq_one_left (by rw [hF, vec_add_self, h0])
  let γ : ℝ → ambGroup := fun t ↦ ⟨F (cut t c), hm _⟩
  have hγ : Continuous γ := by
    refine continuous_iff_continuousAt.2 fun s ↦ ?_
    have h1 : Filter.Tendsto (fun t ↦ (γ s)⁻¹ * γ t) (nhds s) (nhds 1) := by
      intro U hU
      obtain ⟨ε, hε, hU⟩ := exists_costBall_subset hU
      refine Filter.mem_map.2 (Filter.mem_of_superset
        (Metric.ball_mem_nhds s (by positivity : 0 < ε ^ 2)) fun t ht ↦ hU ⟨√|t - s|, ?_, ?_⟩)
      · rw [Real.sqrt_lt' hε]
        simpa [Real.dist_eq] using ht
      · change Cost ((F (cut s c))⁻¹ * F (cut t c)) _
        rw [hinv, hF]
        exact (hN _).mono (Real.sqrt_le_sqrt (size_cut_add_cut_le s t c))
    have h2 := h1.const_mul (γ s)
    simp only [mul_inv_cancel_left, mul_one] at h2
    exact h2
  have h1 : γ 0 = 1 := Subtype.ext (by change F (cut 0 c) = 1; rw [cut_zero, h0])
  have h2 : γ 2 = ⟨F c, hm c⟩ := Subtype.ext (by change F (cut 2 c) = F c; rw [cut_two])
  have h3 := ((PathConnectedSpace.joined (0 : ℝ) 2).map hγ)
  rwa [h1, h2] at h3

private instance instPathConnectedSpaceAmbGroup : PathConnectedSpace ambGroup := by
  have key (g : ambGroup) : g ∈ Subgroup.pathComponentOne ambGroup := by
    obtain ⟨g, hg⟩ := g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with (⟨S, rfl⟩ | ⟨⟨c, i⟩, rfl⟩) | ⟨q, rfl⟩
      · exact mem_pathComponentOne cen (fun p q ↦ (cen_add p q).symm) cen_mem Cost.of_cen S
      · exact mem_pathComponentOne (gen · i) (fun p q ↦ gen_add p q i) (gen_mem · i)
          (Cost.of_gen · i) c
      · exact mem_pathComponentOne translate translate_add translate_mem Cost.of_translate q
    | one => exact one_mem _
    | mul x y hx hy h1 h2 => exact mul_mem h1 h2
    | inv x hx h => exact inv_mem h
  exact ⟨⟨1⟩, fun x y ↦ (Joined.symm (key x)).trans (key y)⟩

/-! ### The local identity `x ^ 4 = 1` -/

/-- **A path-connected group in which $x^4 = 1$ holds near $1$ but not everywhere.** There is a
path-connected Hausdorff topological group $G$ such that $u^4 = 1$ for all $u$ in some neighbourhood
of $1$, while $g^4 \ne 1$ for some $g \in G$. This statement is derived here. -/
theorem exists_pathConnectedSpace_pow_four_eq_one_nhds_one :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsTopologicalGroup G ∧ T2Space G ∧
      PathConnectedSpace G ∧ (∃ U ∈ nhds (1 : G), ∀ u ∈ U, u ^ 4 = 1) ∧ ∃ g : G, g ^ 4 ≠ 1 := by
  refine ⟨SeparationQuotient ambGroup, inferInstance, inferInstance, inferInstance, inferInstance,
    SeparationQuotient.surjective_mk.pathConnectedSpace SeparationQuotient.continuous_mk,
    ⟨SeparationQuotient.mk '' costBall (1 / 2),
      SeparationQuotient.isOpenMap_mk.image_mem_nhds (costBall_mem_nhds (by norm_num)), ?_⟩, ?_⟩
  · rintro _ ⟨g, ⟨r, hr, h⟩, rfl⟩
    rw [← SeparationQuotient.mk_pow, show g ^ 4 = 1 from Subtype.ext (h.pow_four hr),
      SeparationQuotient.mk_one]
  · let x : ambGroup := ⟨gen 1 (some 0), gen_mem _ _⟩ * ⟨translate 1, translate_mem _⟩
    refine ⟨SeparationQuotient.mk x, fun h ↦ ?_⟩
    rw [← SeparationQuotient.mk_pow, ← SeparationQuotient.mk_one, SeparationQuotient.mk_eq_mk] at h
    obtain ⟨r, hr, h1⟩ : x ^ 4 ∈ costBall (1 / 2) :=
      mem_of_mem_nhds (h.nhds_eq ▸ costBall_mem_nhds (by norm_num))
    have h2 : ((x ^ 4 : ambGroup) : Amb) = cen (threshold 1) := gen_mul_translate_pow_four
    rw [h2] at h1
    have h3 := h1.size_le (by linarith)
    rw [size_threshold_one] at h3
    nlinarith [h1.nonneg]

/-- **Local identities of connected groups need not be global.** There are $G$, $k$, $f$ and $U$
such that $G$ is a connected Hausdorff topological group, $f$ is a word in $k$ variables (an element
of the free group of rank $k$), and $U$ is a neighbourhood of $1$ in $G$ with
$f(u_1, \dots, u_k) = 1$ for all $u_1, \dots, u_k \in U$, while $f(g_1, \dots, g_k) \ne 1$ for some
$g_1, \dots, g_k \in G$; Kourovka Problem 2.48 has a negative answer.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Problem 2.48 (V. P. Platonov; question of N. Aronszajn) (not read;
unverified); resolution: I. N. Zyabrev and E. A. Reznichenko, On identities in connected topological
groups, preprint, arXiv:2406.05203 (2024), Abstract: a path-connected Hausdorff topological group in
which, for an odd n ≥ 665, the identity x^n = e holds in a neighbourhood of the identity but not in
the whole group, https://arxiv.org/abs/2406.05203. -/
public theorem localIdentityIsGlobal_refuted : ¬ localIdentityIsGlobal := by
  intro h
  obtain ⟨G, _, _, _, _, _, ⟨U, hU, h1⟩, g, hg⟩ :=
    exists_pathConnectedSpace_pow_four_eq_one_nhds_one
  refine hg ?_
  have h2 := h G 1 (FreeGroup.of 0 ^ 4) ⟨U, hU, fun u hu ↦ by
    rw [map_pow, FreeGroup.lift_apply_of]
    exact h1 _ (hu 0)⟩ fun _ ↦ g
  rwa [map_pow, FreeGroup.lift_apply_of] at h2

end MathlibExt.GroupTheory.LocalIdentityConnectedGroupKourovka2Problem48Wanted
