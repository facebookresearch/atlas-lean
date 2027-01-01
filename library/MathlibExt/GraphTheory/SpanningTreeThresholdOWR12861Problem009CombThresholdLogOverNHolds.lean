/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Combinatorics.BinomialPowerBounds
import MathlibExt.Combinatorics.SetFamily.SpreadLemma
import MathlibExt.Combinatorics.SimpleGraph.RandomGraphNoIsolated
import MathlibExt.Probability.Distributions.SetBernoulliCount
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Threshold for a spanning comb

We prove
`MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009Wanted.combThresholdLogOverN_holds`.
The lower bound uses isolated vertices. The upper bound applies the spread lemma to uniformly
relabeled combs in independent copies of the random graph.

The comb conjecture was posed by E. Lubetzky (with J. Kahn and N. Wormald) in Combinatorics,
Oberwolfach Reports 11 (2014), no. 1, pp. 42-43.

Dataset attribution: `ulamai/UnsolvedMath` v1.8.0,
record `UM-30002461` (`OWR-12861-009`), CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009Wanted

open Filter Topology unitInterval

/-- The edge probability `p_c(n) = c log n / n`, clamped to `[0, 1]` (only large `n` matter); at
`n = 0` it is `0`, since `Real.log 0 = 0` and division by zero gives `0`. -/
noncomputable def logEdgeProb (c : ℝ) (n : ℕ) : I :=
  Set.projIcc 0 1 zero_le_one (c * Real.log n / n)

/-- The comb `Comb_n` on `n = k²` vertices `(i, j)`, `i, j < k`: the spine is the path
`(0, 0), (1, 0), …, (k - 1, 0)` and the tooth at `i` is the path `(i, 0), (i, 1), …, (i, k - 1)`,
so `k` disjoint `k`-vertex paths hang from the `k` vertices of the spine. -/
def comb (k : ℕ) : SimpleGraph (Fin k × Fin k) :=
  SimpleGraph.fromRel fun a b =>
    (a.2.val = 0 ∧ b.2.val = 0 ∧ a.1.val + 1 = b.1.val) ∨ (a.1 = b.1 ∧ a.2.val + 1 = b.2.val)

/-- Part (a), the Comb Conjecture: the threshold for `G(n, p)`, `n = k²`, to contain a spanning
comb has order `log n / n`: for some `0 < c ≤ C` the probability tends to `0` at
`p = c log n / n` and to `1` at `p = C log n / n`. -/
def combThresholdLogOverN : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
    Tendsto (fun k : ℕ => (SimpleGraph.binomialRandom (Fin (k * k)) (logEdgeProb c (k * k))).real
      {G | (comb k).IsContained G}) atTop (𝓝 0) ∧
    Tendsto (fun k : ℕ => (SimpleGraph.binomialRandom (Fin (k * k)) (logEdgeProb C (k * k))).real
      {G | (comb k).IsContained G}) atTop (𝓝 1)

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

private abbrev Board (k : ℕ) := Fin k × Fin k

private def level {k : ℕ} (a : Board k) : ℕ := a.1.val + a.2.val

private lemma comb_adj_iff {k : ℕ} {a b : Board k} :
    (comb k).Adj a b ↔
      (a.2.val = 0 ∧ b.2.val = 0 ∧ a.1.val + 1 = b.1.val) ∨
      (a.1 = b.1 ∧ a.2.val + 1 = b.2.val) ∨
      (b.2.val = 0 ∧ a.2.val = 0 ∧ b.1.val + 1 = a.1.val) ∨
      (b.1 = a.1 ∧ b.2.val + 1 = a.2.val) := by
  rw [comb, SimpleGraph.fromRel_adj]
  constructor
  · intro h
    tauto
  · intro h
    refine ⟨?_, by tauto⟩
    rintro rfl
    simp at h

private lemma level_ne_of_adj {k : ℕ} {a b : Board k} (h : (comb k).Adj a b) :
    level a ≠ level b := by
  rw [comb_adj_iff] at h
  rcases h with h | h | h | h
  all_goals
    rcases h with ⟨h₁, h₂⟩
    simp only [level, h₁] at *
    omega

private lemma parent_unique {k : ℕ} {a b c : Board k}
    (hab : (comb k).Adj a c) (hbc : (comb k).Adj b c)
    (ha : level a < level c) (hb : level b < level c) : a = b := by
  rw [comb_adj_iff] at hab hbc
  apply Prod.ext <;> apply Fin.ext
  all_goals
    rcases hab with h | h | h | h <;> rcases hbc with h' | h' | h' | h'
    all_goals
      simp only [level] at ha hb
      try simp only [Fin.ext_iff] at h h'
      omega

private def direction {k : ℕ} (a b : Board k) : Fin 4 :=
  if a.1.val < b.1.val then 0 else if b.1.val < a.1.val then 1
  else if a.2.val < b.2.val then 2 else 3

private lemma direction_inj {k : ℕ} {a b c : Board k}
    (hb : (comb k).Adj a b) (hc : (comb k).Adj a c)
    (h : direction a b = direction a c) : b = c := by
  rw [comb_adj_iff] at hb hc
  apply Prod.ext <;> apply Fin.ext
  all_goals
    rcases hb with h₁ | h₁ | h₁ | h₁ <;> rcases hc with h₂ | h₂ | h₂ | h₂
    all_goals
      try simp only [Fin.ext_iff] at h₁ h₂
      simp only [direction] at h
      split_ifs at h <;> norm_num at h <;> omega

open scoped Classical in
private noncomputable def copyEdges {k : ℕ} {V : Type*} (e : V ≃ Board k) :
    Finset (Sym2 V) :=
  (comb k).edgeFinset.map e.symm.toEmbedding.sym2Map

private lemma mem_copyEdges {k : ℕ} {V : Type*} (e : V ≃ Board k) (z : Sym2 V) :
    z ∈ copyEdges e ↔ z.map e ∈ (comb k).edgeSet := by
  classical
  rw [copyEdges, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [Function.Embedding.sym2Map, Sym2.map_map, Function.comp_def] using
      (SimpleGraph.mem_edgeFinset.mp hx)
  · intro hz
    refine ⟨z.map e, SimpleGraph.mem_edgeFinset.mpr hz, ?_⟩
    change (z.map e).map e.symm = z
    simp [Sym2.map_map]

private noncomputable def ends {k : ℕ} {V : Type*} (e : V ≃ Board k) (z : Sym2 V) :
    V × V :=
  if level (e z.out.1) < level (e z.out.2) then z.out else z.out.swap

private lemma mk_ends {k : ℕ} {V : Type*} (e : V ≃ Board k) (z : Sym2 V) :
    s((ends e z).1, (ends e z).2) = z := by
  unfold ends
  split_ifs <;> simp [Sym2.eq_swap, Sym2.mk_fst_out_snd_out]

private lemma adj_of_ends {k : ℕ} {V : Type*} (e f : V ≃ Board k) {z : Sym2 V}
    (hz : z ∈ copyEdges f) : (comb k).Adj (f (ends e z).1) (f (ends e z).2) := by
  have h := (mem_copyEdges f z).mp hz
  rw [← mk_ends e z, Sym2.map_mk, SimpleGraph.mem_edgeSet] at h
  exact h

private lemma level_ends_lt {k : ℕ} {V : Type*} (e : V ≃ Board k) {z : Sym2 V}
    (hz : z ∈ copyEdges e) : level (e (ends e z).1) < level (e (ends e z).2) := by
  have h := level_ne_of_adj (adj_of_ends e e hz)
  unfold ends at h ⊢
  split_ifs at h ⊢ with he
  · exact he
  · exact lt_of_le_of_ne (le_of_not_gt he) h

private lemma ends_injOn {k : ℕ} {V : Type*} (e : V ≃ Board k) :
    Set.InjOn (fun z ↦ (ends e z).2) (copyEdges e : Set (Sym2 V)) := by
  intro z hz w hw h
  have hz' := adj_of_ends e e hz
  have hw' := adj_of_ends e e hw
  have hlz := level_ends_lt e hz
  have hlw := level_ends_lt e hw
  change (ends e z).2 = (ends e w).2 at h
  rw [h] at hz' hlz
  have hs := e.injective (parent_unique hz' hw' hlz hlw)
  rw [← mk_ends e z, ← mk_ends e w, hs, h]

private lemma card_copyEdges_le {k : ℕ} {V : Type*} (e : V ≃ Board k) :
    (copyEdges e).card ≤ k * k := by
  classical
  let instLocal1 : Fintype V := Fintype.ofEquiv (Board k) e.symm
  rw [← Finset.card_image_of_injOn (ends_injOn e)]
  simpa [Fintype.card_congr e, Board] using
    (Finset.card_le_univ ((copyEdges e).image (fun z ↦ (ends e z).2)))

open scoped Classical in
private lemma relabelings_bound {k : ℕ} (S : Finset (Sym2 (Fin (k * k)))) :
    Nonempty {e : Fin (k * k) ≃ Board k // S ⊆ copyEdges e} →
    ∃ v ≤ 2 * S.card, v ≤ k * k ∧
      Fintype.card {e : Fin (k * k) ≃ Board k // S ⊆ copyEdges e} ≤
        (k * k) ^ (v - S.card) * 4 ^ S.card * (k * k - v).factorial ∧ S.card ≤ v := by
  intro hB
  let V := Fin (k * k)
  let B := {e : V ≃ Board k // S ⊆ copyEdges e}
  -- A valid relabeling orients the required edges away from their roots.
  let e₀ : B := hB.some
  let source (z : Sym2 V) := (ends e₀.1 z).1
  let target (z : Sym2 V) := (ends e₀.1 z).2
  let T := S.image target
  let A := S.image source ∪ T
  let R := A \ T
  have hT : T.card = S.card :=
    Finset.card_image_of_injOn (fun _ hx _ hy hxy ↦
      ends_injOn e₀.1 (e₀.2 hx) (e₀.2 hy) hxy)
  have hTA : T ⊆ A := Finset.subset_union_right
  have hR : R.card = A.card - S.card := by
    rw [Finset.card_sdiff_of_subset hTA, hT]
  have hA : A.card ≤ 2 * S.card := by
    calc A.card ≤ (S.image source).card + T.card := Finset.card_union_le _ _
      _ ≤ _ := by rw [hT, two_mul]; exact Nat.add_le_add_right Finset.card_image_le _
  have hv : A.card ≤ k * k := by simpa [V] using Finset.card_le_univ A
  refine ⟨A.card, hA, hv, ?_, hT ▸ Finset.card_le_card hTA⟩
  let Code := (R → Board k) × (S → Fin 4)
  let encode (f : B) : Code :=
    (fun r ↦ f.1 r, fun z ↦ direction (f.1 (source z)) (f.1 (target z)))
  -- The root images and the directions along the edges fix all the endpoint images.
  have agree (f g : B) (h : encode f = encode g) {x : V} (hx : x ∈ A) :
      f.1 x = g.1 x := by
    induction x using (measure fun x : V ↦ level (e₀.1 x)).wf.induction with
    | h x ih =>
      by_cases hxt : x ∈ T
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hxt
        have hs : source z ∈ A :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
        have he := ih (source z) (level_ends_lt e₀.1 (e₀.2 hz)) hs
        have hd := congrFun (congrArg Prod.snd h) (⟨z, hz⟩ : S)
        change direction (f.1 (source z)) (f.1 (target z)) =
          direction (g.1 (source z)) (g.1 (target z)) at hd
        have hf := adj_of_ends e₀.1 f.1 (f.2 hz)
        have hg := adj_of_ends e₀.1 g.1 (g.2 hz)
        rw [← he] at hg hd
        exact direction_inj hf hg hd
      · exact congrFun (congrArg Prod.fst h) (⟨x, Finset.mem_sdiff.mpr ⟨hx, hxt⟩⟩ : R)
  -- Once the endpoint images agree, only a permutation of the other vertices is left.
  let code (f : B) : Set.range encode := ⟨encode f, ⟨f, rfl⟩⟩
  let rep (c : Set.range encode) : B := c.2.choose
  have hrep (f : B) : encode (rep (code f)) = encode f := (code f).2.choose_spec
  let fix (f : B) : {t : Equiv.Perm V // ∀ x : (A : Set V), t x = x} :=
    ⟨f.1.trans (rep (code f)).1.symm, fun x ↦
      (rep (code f)).1.symm_apply_eq.mpr (agree f _ (hrep f).symm x.2)⟩
  let restriction := Equiv.Set.compl (Equiv.refl (A : Set V))
  have hi : Function.Injective (fun f : B ↦ (encode f, restriction (fix f))) := by
    intro f g h
    have hc : code f = code g := Subtype.ext (congrArg Prod.fst h)
    have hp := congrArg Subtype.val (restriction.injective (congrArg Prod.snd h))
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have hpx := Equiv.congr_fun hp x
    change (rep (code f)).1.symm (f.1 x) = (rep (code g)).1.symm (g.1 x) at hpx
    rw [hc] at hpx
    exact (rep (code g)).1.symm.injective hpx
  have hc := Fintype.card_le_of_injective _ hi
  have hcompl : Fintype.card ↥((A : Set V)ᶜ) = k * k - A.card := by
    change Fintype.card {x : V // x ∉ A} = _
    rw [Fintype.card_subtype_compl (· ∈ A), Fintype.card_coe]
    exact congrArg (· - A.card) (Fintype.card_fin (k * k))
  simpa only [Code, Board, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm,
    Fintype.card_fin, Fintype.card_coe, hR, hcompl] using hc

private lemma factorial_ratio_bound {n v : ℕ} (hv : v ≤ n) :
    (n : ℝ) ^ v * (n - v).factorial ≤ Real.exp v * n.factorial := by
  by_cases h : v = 0
  · simp [h]
  have hp : 0 < (v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hchoose := Nat.div_pow_le_choose hv
  rw [div_pow, div_le_iff₀ (pow_pos hp _)] at hchoose
  have hpow := Real.pow_div_factorial_le_exp (x := (v : ℝ)) hp.le v
  rw [div_le_iff₀ (by positivity)] at hpow
  have hfac : ((n - v).factorial : ℝ) * (v.factorial : ℝ) * n.choose v = n.factorial := by
    exact_mod_cast (by
      rw [mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.factorial_mul_descFactorial hv] :
        (n - v).factorial * v.factorial * n.choose v = n.factorial)
  calc
    (n : ℝ) ^ v * (n - v).factorial ≤
        (n.choose v * (v : ℝ) ^ v) * (n - v).factorial :=
      mul_le_mul_of_nonneg_right hchoose (by positivity)
    _ ≤ (n.choose v * (Real.exp v * v.factorial)) * (n - v).factorial :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = _ := by rw [← hfac]; ring

private noncomputable def spreadConstant : ℝ := 4 * Real.exp 2

open scoped Classical in
private lemma relabeling_fraction {k : ℕ} (hk : 0 < k)
    (S : Finset (Sym2 (Fin (k * k)))) :
    (Nat.card {e : Fin (k * k) ≃ Board k // S ⊆ copyEdges e} : ℝ) /
      (k * k).factorial ≤ (spreadConstant / ((k * k : ℕ) : ℝ)) ^ S.card := by
  let n := k * k
  let B := {e : Fin n ≃ Board k // S ⊆ copyEdges e}
  rw [Nat.card_eq_fintype_card]
  change (Fintype.card B : ℝ) / n.factorial ≤ _
  by_cases hB : Nonempty B
  swap
  · let instLocal2 : IsEmpty B := not_nonempty_iff.mp hB
    rw [Fintype.card_of_isEmpty, Nat.cast_zero, zero_div]
    exact pow_nonneg (div_nonneg (by unfold spreadConstant; positivity) (by positivity)) _
  obtain ⟨v, hv, hvn, hc, hm⟩ := relabelings_bound S hB
  change Fintype.card B ≤ n ^ (v - S.card) * 4 ^ S.card * (n-v).factorial at hc
  have hn : (0 : ℝ) < n := by dsimp [n]; positivity
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hc' : (Fintype.card B : ℝ) ≤
      (n : ℝ) ^ (v - S.card) * 4 ^ S.card * (n-v).factorial := by exact_mod_cast hc
  have he : Real.exp (v : ℝ) ≤ Real.exp 2 ^ S.card := by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by exact_mod_cast (Nat.mul_comm 2 S.card ▸ hv))
  have hsplit : (n : ℝ) ^ v = (n : ℝ) ^ (v - S.card) * (n : ℝ) ^ S.card := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  calc
    (Fintype.card B : ℝ) / n.factorial ≤
        ((n : ℝ) ^ (v - S.card) * 4 ^ S.card * (n-v).factorial) / n.factorial :=
      div_le_div_of_nonneg_right hc' hfac.le
    _ = (4 / (n : ℝ)) ^ S.card * ((n : ℝ) ^ v * (n-v).factorial / n.factorial) := by
      rw [hsplit, div_pow]
      field_simp
    _ ≤ (4 / (n : ℝ)) ^ S.card * Real.exp (v : ℝ) :=
      mul_le_mul_of_nonneg_left
        ((div_le_iff₀ hfac).mpr (factorial_ratio_bound hvn)) (by positivity)
    _ ≤ (4 / (n : ℝ)) ^ S.card * Real.exp 2 ^ S.card :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; unfold spreadConstant; ring

open scoped Classical in
private lemma uniform_image_mass {A X : Type*} [Fintype A] [Nonempty A]
    (f : A → X) (P : X → Prop) :
    (((PMF.uniformFintype A).map f).toOuterMeasure {x | P x}).toReal =
      (Nat.card {a // P (f a)} : ℝ) / Fintype.card A := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_uniformFintype_apply, ENNReal.toReal_div]
  simp only [Set.preimage_ofPred_eq, ENNReal.toReal_natCast, ← Nat.card_eq_fintype_card]
  have hcard : Nat.card ↥({a : A | P (f a)} : Set A) = Nat.card {a : A // P (f a)} :=
    Nat.card_congr (Equiv.subtypeEquivProp (by funext a; simp only [Set.mem_ofPred_eq]))
  rw [hcard]

open scoped Classical in
private noncomputable def slice {ι E : Type*} [Fintype E]
    (S : Finset (Σ _ : ι, E)) (i : ι) : Finset E :=
  Finset.univ.filter (fun x ↦ (⟨i, x⟩ : Σ _ : ι, E) ∈ S)

open scoped Classical in
private lemma slice_sigma {ι E : Type*} [Fintype E] (S : Finset (Σ _ : ι, E))
    (f : ι → Finset E) [Fintype ι] :
    S ⊆ Finset.univ.sigma f ↔ ∀ i, slice S i ⊆ f i := by
  simp only [Finset.subset_iff, Finset.mem_sigma, Finset.mem_univ, true_and, slice,
    Finset.mem_filter]
  exact ⟨fun h i x hx ↦ h hx, fun h ⟨i, x⟩ hx ↦ h i hx⟩

open scoped Classical in
private lemma joint_containment {E A : Type*} [Finite E] [Fintype A] [Nonempty A]
    (f : A → Finset E) (d m : ℕ) (R : ℝ) (hR : 1 < R)
    (hsz : ∀ a, (f a).card ≤ d)
    (hs : ∀ S : Finset E, (Nat.card {a // S ⊆ f a} : ℝ) / Fintype.card A ≤
      (1 / R) ^ S.card)
    (hdm : 2 ≤ m * d) (p : I) (hp : 134217728 * Real.log (m * d : ℕ) / R ≤ (p : ℝ)) :
    (9 / 10 : ℝ) ≤
      (setBernoulli (Set.univ : Set E) p).real {s | ∃ a, (f a : Set E) ⊆ s} ^ m := by
  let instLocal3 : Fintype E := Fintype.ofFinite E
  let H := Σ _ : Fin m, E
  let g (a : Fin m → A) : Finset H := Finset.univ.sigma (fun i ↦ f (a i))
  let F := Finset.univ.image g
  have hsize : ∀ B ∈ F, B.card ≤ m * d := by
    intro B hB
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hB
    change (Finset.univ.sigma (fun i ↦ f (a i))).card ≤ _
    rw [Finset.card_sigma]
    simpa using (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦ hsz (a i))
  have hspread : ((PMF.uniformFintype (Fin m → A)).map g).IsSpread R := by
    intro S
    rw [uniform_image_mass]
    let Eqs : {a : Fin m → A // S ⊆ g a} ≃ (∀ i : Fin m, {a : A // slice S i ⊆ f a}) :=
      { toFun := fun a i ↦ ⟨a.1 i, (slice_sigma S _).mp a.2 i⟩
        invFun := fun a ↦ ⟨fun i ↦ (a i).1, (slice_sigma S _).mpr (fun i ↦ (a i).2)⟩
        left_inv := fun a ↦ rfl
        right_inv := fun a ↦ rfl }
    have hsum : ∑ i : Fin m, (slice S i).card = S.card := by
      rw [← Finset.card_sigma]
      congr 1
      ext x
      rcases x with ⟨i, x⟩
      simp [slice]
    have hcard : (Fintype.card (Fin m → A) : ℝ) = ∏ _ : Fin m, (Fintype.card A : ℝ) := by
      simp
    rw [Nat.card_congr Eqs, Nat.card_pi, Nat.cast_prod, hcard, ← Finset.prod_div_distrib, ← hsum,
      ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun i _ ↦ hs (slice S i))
  have hsupport : ((PMF.uniformFintype (Fin m → A)).map g).support ⊆ (F : Set (Finset H)) := by
    rw [PMF.support_map]
    rintro B ⟨a, -, rfl⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
  have h := Finset.spread_containment_of_le F (m * d) R hdm hR hsize
    ⟨_, hspread, hsupport⟩ p hp
  let sections (s : Set H) (i : Fin m) : Set E := {x | (⟨i, x⟩ : H) ∈ s}
  let D : Set (Set E) := {s | ∃ a, (f a : Set E) ⊆ s}
  have hevents : {s | ∃ B ∈ F, (B : Set H) ⊆ s} =
      sections ⁻¹' Set.univ.pi (fun _ ↦ D) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, D, F, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨B, ⟨a, rfl⟩, hB⟩ i
      exact ⟨a i, fun x hx ↦ hB (Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hx⟩)⟩
    · intro ha
      choose a ha using ha
      refine ⟨g a, ⟨a, rfl⟩, ?_⟩
      rintro ⟨i, x⟩ hx
      exact ha i (Finset.mem_sigma.mp hx).2
  have hmap : (setBernoulli (Set.univ : Set H) p).map sections =
      Measure.pi (fun _ : Fin m ↦ setBernoulli (Set.univ : Set E) p) := by
    have hpS (s : Set E) : setBernoulli (Set.univ : Set E) p {s} =
        ∏ x : E, bernoulliMeasure True False p {(x ∈ s)} := by
      rw [setBernoulli_apply', Measure.infinitePi_eq_pi]
      have he : (fun f : E → Prop ↦ {i | f i}) ⁻¹' {s} = {fun x ↦ x ∈ s} := by
        ext f
        simp [Set.ext_iff, funext_iff]
      rw [he, Measure.pi_singleton]
      simp
    apply Measure.ext_of_singleton
    intro s
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      setBernoulli_apply', Measure.infinitePi_eq_pi, Measure.pi_singleton]
    have he : (fun f : H → Prop ↦ {i | f i}) ⁻¹' (sections ⁻¹' {s}) =
        {fun z : H ↦ z.2 ∈ s z.1} := by
      ext f
      change sections {z | f z} = s ↔ f = (fun z : H ↦ z.2 ∈ s z.1)
      constructor
      · intro hfs
        funext z
        rcases z with ⟨i, x⟩
        exact congrArg (fun t : Fin m → Set E ↦ x ∈ t i) hfs
      · rintro rfl
        rfl
    rw [he, Measure.pi_singleton, Fintype.prod_sigma]
    simp only [Set.mem_univ, hpS]
  rw [hevents, ← map_measureReal_apply Measurable.of_discrete
    (Set.toFinite _).measurableSet, hmap, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod] at h
  simpa [D, measureReal_def] using h

private lemma binomial_eq_map_univ {V : Type*} [Finite V] (p : I) :
    SimpleGraph.binomialRandom V p =
      (setBernoulli (Set.univ : Set (Sym2 V)) p).map SimpleGraph.fromEdgeSet := by
  rw [SimpleGraph.binomialRandom_eq_map, ← Set.univ_inter (Sym2.diagSetᶜ : Set (Sym2 V)),
    ← map_inter_setBernoulli, Measure.map_map SimpleGraph.measurable_fromEdgeSet
      Measurable.of_discrete]
  congr 1
  funext S
  ext u v
  simp [SimpleGraph.fromEdgeSet_adj]

private lemma contains_fromEdgeSet_iff {k : ℕ} (S : Set (Sym2 (Fin (k * k)))) :
    (comb k).IsContained (SimpleGraph.fromEdgeSet S) ↔
      ∃ e : Fin (k * k) ≃ Board k, (copyEdges e : Set (Sym2 (Fin (k * k)))) ⊆ S := by
  rw [SimpleGraph.isContained_iff_exists_le_comap]
  constructor
  · rintro ⟨f, hf⟩
    let e := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩)
    refine ⟨e.symm, ?_⟩
    intro z hz
    induction z using Sym2.inductionOn with
    | _ a b =>
      have hab := (mem_copyEdges e.symm _).mp hz
      have h := hf (((comb k).mem_edgeSet).mp hab)
      change (SimpleGraph.fromEdgeSet S).Adj (e (e.symm a)) (e (e.symm b)) at h
      simpa only [Equiv.apply_symm_apply] using ((SimpleGraph.fromEdgeSet_adj S).mp h).1
  · rintro ⟨e, he⟩
    refine ⟨e.symm.toEmbedding, fun a b hab ↦ ?_⟩
    change (SimpleGraph.fromEdgeSet S).Adj (e.symm a) (e.symm b)
    apply (SimpleGraph.fromEdgeSet_adj S).mpr
    refine ⟨he ((mem_copyEdges e _).mpr ?_), e.symm.injective.ne hab.ne⟩
    rw [Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ((comb k).mem_edgeSet).mpr hab

private lemma measurable_graph_event {V : Type*} [Finite V] (D : Set (SimpleGraph V)) :
    MeasurableSet D := by
  rw [← SimpleGraph.edgeSet_injective.preimage_image D]
  exact (Set.toFinite _).measurableSet.preimage SimpleGraph.measurable_edgeSet

private lemma prob_comb_eq {k : ℕ} (p : I) :
    (SimpleGraph.binomialRandom (Fin (k * k)) p).real {G | (comb k).IsContained G} =
      (setBernoulli (Set.univ : Set (Sym2 (Fin (k * k)))) p).real
        {S | ∃ e : Fin (k * k) ≃ Board k, (copyEdges e : Set _) ⊆ S} := by
  rw [binomial_eq_map_univ, map_measureReal_apply SimpleGraph.measurable_fromEdgeSet
    (measurable_graph_event _)]
  congr 1
  ext S
  exact contains_fromEdgeSet_iff S

private lemma eventually_logEdgeProb (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ n : ℕ in atTop, (logEdgeProb c n : ℝ) = c * Real.log n / n := by
  have h : Tendsto (fun n : ℕ ↦ c * Real.log n / n) atTop (𝓝 0) := by
    have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def, mul_div_assoc] using hlog.const_mul c
  filter_upwards [h.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 1] with n hn hn'
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn'
  rw [logEdgeProb, Set.projIcc_of_mem _ ⟨by positivity, hn⟩]

set_option maxHeartbeats 800000 in
-- Elaborating the joint bound synthesizes finite types of edge sets and relabelings.
private lemma tendsto_comb_upper :
    Tendsto (fun k : ℕ ↦ (SimpleGraph.binomialRandom (Fin (k * k))
      (logEdgeProb (2 * 134217728 * spreadConstant) (k * k))).real
        {G | (comb k).IsContained G}) atTop (𝓝 1) := by
  classical
  let C := 2 * 134217728 * spreadConstant
  have hK : 0 < spreadConstant := by unfold spreadConstant; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hk₂ : Tendsto (fun k : ℕ ↦ k * k) atTop atTop := by
    simpa [pow_two] using (tendsto_pow_atTop (α := ℕ) (n := 2) (by decide))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases ha0 : a < 0
    · exact Eventually.of_forall fun _ ↦ ha0.trans_le measureReal_nonneg
    have ham : Tendsto (fun m : ℕ ↦ a ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_not_gt ha0) ha
    obtain ⟨m, hm⟩ := (ham.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 9/10))).exists
    have hm₁ : 1 ≤ m := by
      by_contra! hm₁
      have h0 : m = 0 := by omega
      norm_num [h0] at hm
    have hnR : ∀ᶠ k : ℕ in atTop, spreadConstant < ((k * k : ℕ) : ℝ) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hk₂).eventually_gt_atTop spreadConstant
    filter_upwards [hnR, hk₂.eventually_ge_atTop (max m 2),
      hk₂.eventually (eventually_logEdgeProb C hC), eventually_gt_atTop 0]
      with k hkR hkn hp hk
    let n := k * k
    let R := (n : ℝ) / spreadConstant
    have hR : 1 < R := (lt_div_iff₀ hK).mpr (by simpa only [one_mul] using hkR)
    have hn : (0 : ℝ) < n := hK.trans hkR
    have hmn : m ≤ n := (le_max_left _ _).trans hkn
    have hn₂ : 2 ≤ n := (le_max_right _ _).trans hkn
    let instLocal4 : Nonempty (Fin n ≃ Board k) := ⟨finProdFinEquiv.symm⟩
    have hsize : 2 ≤ m * n := hn₂.trans (by simpa using Nat.mul_le_mul_right n hm₁)
    have hs (S : Finset (Sym2 (Fin n))) :
        (Nat.card {e : Fin n ≃ Board k // S ⊆ copyEdges e} : ℝ) /
          Fintype.card (Fin n ≃ Board k) ≤ (1 / R) ^ S.card := by
      rw [Fintype.card_equiv finProdFinEquiv.symm, Fintype.card_fin]
      simpa only [R, one_div, inv_div] using relabeling_fraction hk S
    have hlog : Real.log (m * n : ℕ) ≤ 2 * Real.log (n : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by positivity) hn.ne']
      have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have h := Real.log_le_log (by positivity : (0 : ℝ) < m) hmn'
      linarith
    have hprob : 134217728 * Real.log (m * n : ℕ) / R ≤
        (logEdgeProb C n : ℝ) := by
      rw [hp]
      calc
        _ ≤ 134217728 * (2 * Real.log (n : ℝ)) / R :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity)
        _ = C * Real.log (n : ℝ) / n := by
          dsimp only [R, C]
          field_simp [hn.ne', hK.ne']
    have hsz (e : Fin n ≃ Board k) : (copyEdges e).card ≤ n := card_copyEdges_le e
    have hj := joint_containment (E := Sym2 (Fin n)) (A := Fin n ≃ Board k)
      copyEdges n m R hR hsz hs hsize (logEdgeProb C n) hprob
    rw [prob_comb_eq]
    apply lt_of_not_ge
    intro hcontra
    exact (not_le_of_gt hm) (hj.trans (pow_le_pow_left₀ measureReal_nonneg hcontra m))
  · intro a ha
    exact Eventually.of_forall fun _ ↦ measureReal_le_one.trans_lt ha

open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset

open scoped Classical in
private noncomputable def pairIndexWitness {n : ℕ} (e : Pair n) :
    {z : Sym2 (Fin n) // z.toFinset = e.1} :=
  Classical.indefiniteDescription _ (by
    obtain ⟨u, v, -, he⟩ := Finset.card_eq_two.mp e.2
    exact ⟨s(u, v), (Sym2.toFinset_mk_eq).trans he.symm⟩)

private noncomputable def pairIndex {n : ℕ} (e : Pair n) : Sym2 (Fin n) :=
  (pairIndexWitness e).1

private lemma pairIndex_toFinset {n : ℕ} (e : Pair n) : (pairIndex e).toFinset = e.1 :=
  (pairIndexWitness e).2

private lemma pairIndex_injective {n : ℕ} : Function.Injective (@pairIndex n) := by
  intro x y h
  apply Subtype.ext
  rw [← pairIndex_toFinset x, h, pairIndex_toFinset y]

private lemma pairIndex_pair {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    pairIndex (⟨{u, v}, Finset.card_pair h⟩ : Pair n) = s(u, v) := by
  have he : (pairIndex (⟨{u, v}, Finset.card_pair h⟩ : Pair n)).toFinset = {u, v} :=
    pairIndex_toFinset _
  apply Sym2.eq_of_ne_mem h
  · simp [← Sym2.mem_toFinset, he]
  · simp [← Sym2.mem_toFinset, he]
  · exact Sym2.mem_mk_left _ _
  · exact Sym2.mem_mk_right _ _

open scoped Classical in
private lemma pairGraph_map {n : ℕ} (p : I) :
    (randomSubsetLaw (fun _ : Pair n ↦ p)).map pairGraph =
      SimpleGraph.binomialRandom (Fin n) p := by
  let take (S : Set (Sym2 (Fin n))) (e : Pair n) : Bool := decide (pairIndex e ∈ S)
  have htake : (setBernoulli (Set.univ : Set (Sym2 (Fin n))) p).map take =
      randomSubsetLaw (fun _ : Pair n ↦ p) := by
    rw [setBernoulli_eq_map, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      randomSubsetLaw, ← Measure.infinitePi_eq_pi]
    let cast (f : Pair n → Prop) (i : Pair n) : Bool := decide (f i)
    let select (f : Sym2 (Fin n) → Prop) (i : Pair n) := f (pairIndex i)
    change (Measure.infinitePi (fun _ : Sym2 (Fin n) ↦ bernoulliMeasure True False p)).map
      (cast ∘ select) = _
    rw [← Measure.map_map (g := cast) (f := select) Measurable.of_discrete Measurable.of_discrete]
    rw [Measure.map_infinitePi_infinitePi_of_inj pairIndex_injective]
    rw [Measure.infinitePi_map_pi (f := fun (_ : Pair n) (b : Prop) ↦ (decide b : Bool))
      _ (fun _ ↦ Measurable.of_discrete)]
    congr 1
    funext i
    rw [map_bernoulliMeasure' _ _ Measurable.of_discrete]
    simp
  rw [← htake, binomial_eq_map_univ, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1
  funext S
  ext u v
  rw [Function.comp_apply, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨by simpa [take, pairIndex_pair h] using hh, h⟩
  · rintro ⟨hm, h⟩
    exact ⟨h, by simpa [take, pairIndex_pair h] using hm⟩

private noncomputable def uniformUnit : Measure ℝ :=
  volume.restrict (Set.Icc 0 1)

private lemma uniformUnit_probability : IsProbabilityMeasure uniformUnit := by
  refine ⟨?_⟩
  simp [uniformUnit, Real.volume_Icc]

open scoped Classical in
private lemma map_uniformUnit_coin (p : I) :
    uniformUnit.map (fun x : ℝ ↦ decide (x ≤ (p : ℝ))) = bernoulliMeasure true false p := by
  let instLocal5 : IsProbabilityMeasure uniformUnit := uniformUnit_probability
  let coin (x : ℝ) : Bool := decide (x ≤ (p : ℝ))
  have hm : Measurable coin :=
    (Measurable.of_discrete (f := fun b : Prop ↦ decide b)).comp
      (measurableSet_Iic (a := (p : ℝ))).mem
  have ht : coin ⁻¹' {true} = Set.Iic (p : ℝ) := by ext; simp [coin]
  have hf : coin ⁻¹' {false} = (Set.Iic (p : ℝ))ᶜ := by ext; simp [coin]
  have hmass : uniformUnit.real (Set.Iic (p : ℝ)) = p := by
    rw [uniformUnit, measureReal_restrict_apply measurableSet_Iic]
    have he : Set.Iic (p : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (p : ℝ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans p.2.2⟩⟩
    rw [he, Real.volume_real_Icc, sub_zero, max_eq_left p.2.1]
  apply Measure.ext_of_measureReal_singleton
  intro b
  cases b
  · rw [map_measureReal_apply hm (measurableSet_singleton _), hf,
      probReal_compl_eq_one_sub measurableSet_Iic, hmass]
    exact (bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp)
      (by simp)).symm
  · rw [map_measureReal_apply hm (measurableSet_singleton _), ht, hmass]
    exact (bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp)
      (by simp)).symm

open scoped Classical in
private lemma randomSubsetLaw_mono {E : Type*} [Fintype E] (p q : I) (hpq : p ≤ q)
    (D : Set (E → Bool)) (hD : ∀ ⦃x y : E → Bool⦄, (∀ e, x e = true → y e = true) →
      x ∈ D → y ∈ D) :
    (randomSubsetLaw (fun _ : E ↦ p)).real D ≤ (randomSubsetLaw (fun _ : E ↦ q)).real D := by
  let instLocal6 : IsProbabilityMeasure uniformUnit := uniformUnit_probability
  let cut (r : I) (x : E → ℝ) (e : E) : Bool := decide (x e ≤ (r : ℝ))
  have hm (r : I) : Measurable (fun x : ℝ ↦ (decide (x ≤ (r : ℝ)) : Bool)) :=
    (Measurable.of_discrete (f := fun b : Prop ↦ decide b)).comp
      (measurableSet_Iic (a := (r : ℝ))).mem
  have hcut (r : I) : Measurable (cut r) :=
    measurable_pi_iff.mpr fun e ↦ (hm r).comp (measurable_pi_apply e)
  have hmap (r : I) : (Measure.pi (fun _ : E ↦ uniformUnit)).map (cut r) =
      randomSubsetLaw (fun _ : E ↦ r) := by
    change (Measure.pi (fun _ : E ↦ uniformUnit)).map
        (fun (x : E → ℝ) e ↦ (decide (x e ≤ (r : ℝ)) : Bool)) = _
    rw [Measure.pi_map_pi (fun _ ↦ (hm r).aemeasurable), randomSubsetLaw]
    simp_rw [map_uniformUnit_coin]
  rw [← hmap p, ← hmap q, map_measureReal_apply (hcut p) (Set.toFinite D).measurableSet,
    map_measureReal_apply (hcut q) (Set.toFinite D).measurableSet]
  refine measureReal_mono (fun x hx ↦ hD (fun e he ↦ ?_) hx)
  have hx' : x e ≤ (p : ℝ) := of_decide_eq_true he
  exact decide_eq_true (hx'.trans hpq)

private lemma comb_exists_adj {k : ℕ} (hk : 2 ≤ k) (a : Board k) :
    ∃ b, (comb k).Adj a b := by
  by_cases h : a.2.val = 0
  · refine ⟨(a.1, ⟨1, by omega⟩), comb_adj_iff.mpr (Or.inr (Or.inl ⟨rfl, ?_⟩))⟩
    change a.2.val + 1 = 1
    omega
  · refine ⟨(a.1, ⟨a.2.val - 1, by omega⟩), comb_adj_iff.mpr (Or.inr (Or.inr
      (Or.inr ⟨rfl, ?_⟩)))⟩
    change a.2.val - 1 + 1 = a.2.val
    omega

private lemma contained_has_no_isolated {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph (Fin (k * k))} (h : (comb k).IsContained G) :
    ∀ v, ∃ w, G.Adj v w := by
  obtain ⟨f, hf⟩ := SimpleGraph.isContained_iff_exists_le_comap.mp h
  have hb := (Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, by simp⟩
  intro v
  obtain ⟨a, rfl⟩ := hb.2 v
  obtain ⟨b, hab⟩ := comb_exists_adj hk a
  exact ⟨f b, hf hab⟩

open MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices in
open MathlibExt.Combinatorics.SimpleGraph.RandomGraphConnectivityWanted in
private lemma tendsto_comb_lower :
    Tendsto (fun k : ℕ ↦ (SimpleGraph.binomialRandom (Fin (k * k))
      (logEdgeProb (1 / 2) (k * k))).real {G | (comb k).IsContained G}) atTop (𝓝 0) := by
  let D (n : ℕ) : Set (Pair n → Bool) := {ω | ∀ v, ∃ w, (pairGraph ω).Adj v w}
  have hD (n : ℕ) (x y : Pair n → Bool) (h : ∀ e, x e = true → y e = true)
      (hx : x ∈ D n) : y ∈ D n := by
    intro v
    obtain ⟨w, hne, hw⟩ := hx v
    exact ⟨w, hne, h _ hw⟩
  have hk₂ : Tendsto (fun k : ℕ ↦ k * k) atTop atTop := by
    simpa [pow_two] using (tendsto_pow_atTop (α := ℕ) (n := 2) (by decide))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ ↦ ha.trans_le measureReal_nonneg
  · intro a ha
    let c := -Real.log (|Real.log a| + 1)
    have hc : Real.exp (-Real.exp (-c)) < a := by
      rw [← Real.exp_log ha]
      have hc' : Real.exp (-c) = |Real.log a| + 1 := by
        dsimp only [c]
        rw [neg_neg, Real.exp_log (by positivity)]
      rw [hc', Real.exp_lt_exp]
      have instLocal7 := neg_abs_le (Real.log a)
      linarith
    obtain ⟨q, hq⟩ := exists_prob_eventually_eq c
    have hq' := tendsto_mul_sub_log_of_eventually_eq c (fun n ↦ (q n : ℝ)) hq
    have hno := tendsto_measureReal_no_isolated c q hq'
    have hpq : ∀ᶠ n : ℕ in atTop, logEdgeProb (1 / 2) n ≤ q n := by
      filter_upwards [eventually_logEdgeProb (1 / 2) (by norm_num), hq,
        (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
          (-2 * c)] with n hp hqn hn
      change (logEdgeProb (1 / 2) n : ℝ) ≤ (q n : ℝ)
      rw [hp, hqn]
      change -2 * c ≤ Real.log (n : ℝ) at hn
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    filter_upwards [eventually_ge_atTop 2, hk₂.eventually hpq,
      hk₂.eventually ((tendsto_order.mp hno).2 a hc)] with k hk hp hlt
    rw [← pairGraph_map, map_measureReal_apply Measurable.of_discrete (measurable_graph_event _)]
    have hsub : pairGraph ⁻¹' {G | (comb k).IsContained G} ⊆ D (k * k) :=
      fun _ hω ↦ contained_has_no_isolated hk hω
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt
      ((randomSubsetLaw_mono _ _ hp _ (fun {x y} ↦ hD _ x y)).trans_lt hlt)

/--
Resolved true: Kahn, Lubetzky and Wormald proved that `G(n, (2 + ε) log n / n)` contains `Comb_n`
with high probability (Theorem 3 in the source), and below `log n / n` the random graph is
disconnected with high probability, so it contains no spanning tree. Source: E. Lubetzky (with J.
Kahn and N. Wormald), in Combinatorics, Oberwolfach Reports 11 (2014), no. 1, pp. 42-43, DOI
10.4171/OWR/2014/01; resolution: J. Kahn, E. Lubetzky and N. Wormald, Cycle factors and renewal
theory, Comm. Pure Appl. Math. 70 (2017), arXiv:1401.2707, abstract ('we confirm the Comb
Conjecture'), stated in the source as Theorem 3: G(n, (2 + ε) log n / n) contains Comb_n w.h.p., so
its threshold is at p ≍ log n / n (lower bound by connectivity), https://arxiv.org/abs/1401.2707.
-/
public theorem combThresholdLogOverN_holds : combThresholdLogOverN := by
  refine ⟨1 / 2, 2 * 134217728 * spreadConstant, by norm_num, ?_,
    tendsto_comb_lower, tendsto_comb_upper⟩
  have h := Real.add_one_le_exp (2 : ℝ)
  unfold spreadConstant
  linarith

end MathlibExt.GraphTheory.SpanningTreeThresholdOWR12861Problem009Wanted
